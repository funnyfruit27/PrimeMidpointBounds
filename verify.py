"""Compile the pinned source tree with Lean, using only the packages from Lake."""
from pathlib import Path
from concurrent.futures import ThreadPoolExecutor, as_completed
import os, sys, hashlib, json, subprocess, re, time, shutil, argparse, tempfile, urllib.request

ROOT = Path(__file__).resolve().parent
os.chdir(ROOT)
LOCK = json.loads(Path('lake-manifest.json').read_text('utf8'))
UP = json.loads(Path('upstream.json').read_text('utf8'))
MATHLIB = 'fc4f59e577feb1a4956671bc04ac18aaaf8cd842'
CORE = ['Midpoint.' + f for f in (
    'Foundations', 'Model', 'Windows', 'Fourier', 'Costs', 'Count',
    'Intervals', 'Reflection', 'Mass', 'Transfer')]
GRH_MANIFEST = 'f9fd0cff6a4f62cd0f7e6e7b016a44e71b1a06a47cebf313e190457f6b0dc56f'
VOLUME = 'goldbach-work-dep-lib-v1.1.0.7z.002'
URL = UP['repository'] + '/releases/download/dep-lib-v1.1.0/' + VOLUME
AXIOMS = {'propext','Classical.choice','Quot.sound'}

def check(b, reason):
    if not b:
        raise SystemExit(reason)

def sha(data):
    return hashlib.sha256(data).hexdigest()

def packages():
    v = subprocess.check_output(['lean','--version'], encoding='utf8').strip()
    check('version 4.36.0,' in v, 'Expected Lean 4.36.0, found '+v)
    print(v, flush=True)
    paths = []
    for item in LOCK['packages']:
        name = item['name']
        path = Path('.lake/packages')/name
        check((path/'.git').exists(), 'Missing '+name+'. Run lake exe cache get first.')
        rev = subprocess.check_output(['git','-C',str(path),'rev-parse','HEAD'], encoding='utf8').strip()
        check(rev==item['rev'], 'Package revision mismatch for '+name)
        lib = path/'.lake/build/lib/lean'
        if name=='mathlib':
            check(rev==MATHLIB and (lib/'Mathlib.olean').is_file(), 'Check Mathlib and run lake exe cache get.')
            print('Mathlib '+rev, flush=True)
        if lib.is_dir():
            paths.append(lib.resolve())
    return paths

def upstream():
    modules = []
    for path, oid in UP['blobs'].items():
        f = Path(path.removeprefix('lean/'))
        data = f.read_bytes()
        check(hashlib.sha1(b'blob '+str(len(data)).encode()+b'\0'+data).hexdigest()==oid,
              'Upstream blob mismatch: '+str(f))
        modules.append('.'.join(f.with_suffix('').parts))
    print('Verified '+str(len(modules))+' pinned sources at '+UP['revision'], flush=True)
    return modules

def source(name):
    return Path(*name.split('.')).with_suffix('.lean')

def report(name, src, log):
    rows = re.findall(r"'([^']+)' (?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)",log)
    expected = re.findall(r'^#print axioms ([\w.]+)',src,re.M)
    check([n for n,_ in rows] == expected, name+': axiom report missing or out of order')
    for n, used in rows:
        check({s.strip() for s in used.split(',') if s.strip()} <= AXIOMS, n+' uses '+used)
    if rows:
        print(log.strip(),flush=True)
    return len(rows)

def compile_one(n, out, paths, external=False, root=ROOT):
    start = time.monotonic()
    f = source(n)
    body = (root/f).read_text('utf8')
    check(not re.search(r'\b(sorry|admit|axiom|unsafe|native_decide|run_tac)\b',body), 'Review '+n)
    target = out/f.with_suffix('.olean')
    target.parent.mkdir(parents=True,exist_ok=True)
    args = ['lean','-j4','--tstack=65536','-DmaxHeartbeats=4000000']
    if not external:
        args += ['-DautoImplicit=false']
    args += ['-R','.', '-o',str(target),str(f)]
    env = {**os.environ,'LEAN_PATH':os.pathsep.join(map(str,[out,*paths]))}
    res = subprocess.run(args,cwd=root,env=env,stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
    log = res.stdout.decode('utf8',errors='replace')
    target.with_suffix('.log').write_bytes(res.stdout)
    if res.returncode or not target.is_file() or 'sorry' in log or (not external and 'warning:' in log):
        raise RuntimeError(n+' failed\n'+log)
    print('OK',n,'%.1fs'%(time.monotonic()-start),flush=True)
    return report(n,body,log)

def build_sources(out,paths,names,jobs):
    pinned = set(upstream())
    names = names + sorted(pinned)
    pending = {n:set(re.findall(r'^(?:public )?import (?:all )?([\w.]+)',source(n).read_text('utf8'),re.M)) & set(names) for n in names}
    done = set()
    with ThreadPoolExecutor(jobs) as pool:
        running = {}
        while pending or running:
            while len(running)<jobs:
                ready = [n for n,deps in pending.items() if deps<=done]
                if not ready:
                    break
                n = max(ready,key=lambda k: source(k).stat().st_size)
                del pending[n]
                running[pool.submit(compile_one,n,out,paths,n in pinned)] = n
            check(running,'Unresolved upstream imports')
            f = next(as_completed(running))
            f.result()
            done.add(running.pop(f))


def platform_files():
    for file, oid in UP['platform'].items():
        data = (Path('platform') / file).read_bytes()
        check(hashlib.sha1(b'blob '+str(len(data)).encode()+b'\0'+data).hexdigest()==oid,
              'Platform blob mismatch: '+file)
    m = Path('grh-sha256.json').read_bytes()
    check(sha(m)==GRH_MANIFEST, 'GRH manifest mismatch')
    return json.loads(m)

def check_objects(path, hashes):
    actual = {p.relative_to(path).as_posix() for p in path.rglob('*') if p.is_file()}
    check(actual==set(hashes) and len(actual)==803, 'GRH cache file list mismatch: '+str(path))
    for name, digest in hashes.items():
        check(sha((path/name).read_bytes())==digest, 'Bad GRH object: '+name)
    print('Verified SHA-256 of 803 platform objects (dep-lib-v1.1.0)', flush=True)

def platform_lib(volume):
    hashes = platform_files()
    lib = ROOT/'.lake/grh'
    if lib.is_dir() and volume is None:
        check_objects(lib, hashes)
        return lib
    check(not lib.exists(), 'Move the existing .lake/grh aside before extracting a new copy.')
    with tempfile.TemporaryDirectory(dir=ROOT/'.lake') as td:
        tmp = Path(td)
        if volume is None:
            volume = tmp/VOLUME
            print('Downloading '+URL+' (1920504950 bytes)', flush=True)
            req = urllib.request.Request(URL, headers={'User-Agent':'PrimeMidpointBounds'})
            try:
                with urllib.request.urlopen(req, timeout=180) as r, volume.open('xb') as f:
                    shutil.copyfileobj(r, f, length=1024*1024)
            except OSError as error:
                raise SystemExit('Download failed. Get '+URL+' and pass --grh-volume FILE. '+str(error))
        check(volume.is_file(), 'Missing volume: '+str(volume))
        subprocess.run([sys.executable, 'restore_grh.py', str(volume), str(tmp/'objects')], check=True)
        check_objects(tmp/'objects', hashes)
        (tmp/'objects').rename(lib)
    return lib

def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--jobs', type=int, default=1, help='parallel Lean processes (default 1)')
    ap.add_argument('--with-platform', action='store_true',
                    help='also check the GRH application (downloads the official volume unless cached)')
    ap.add_argument('--grh-volume', type=Path, help='local .7z.002 file for the optional first run')
    args = ap.parse_args()
    check(args.jobs>0, 'Use at least one job.')
    check(not args.grh_volume or args.with_platform, 'Add --with-platform to use --grh-volume.')
    # The compiler emits Unicode on every platform, including Windows.
    if hasattr(sys.stdout, 'reconfigure'):
        sys.stdout.reconfigure(encoding='utf8')
    libs = packages()
    if args.with_platform:
        grh = platform_lib(args.grh_volume)
    with tempfile.TemporaryDirectory(dir=ROOT/'.lake',prefix='verify-') as temp:
        out = Path(temp).resolve()
        build_sources(out, libs, CORE, args.jobs)
        count = compile_one('Midpoint', out, libs)
        check(count==60, 'Missing core audits.')
        print('PASS core: 60 axiom checks', flush=True)
        if args.with_platform:
            paths = [*libs,grh]
            # Fresh outputs come first, so both entry modules shadow the cached copies.
            for n in ('Statements','Main'):
                compile_one(n, out, paths, True, ROOT/'platform')
            check(compile_one('SquareRoot', out, paths)==5, 'Missing GRH application audits.')
            print('PASS platform: 5 additional axiom checks', flush=True)
    print('PASS. Allowed axioms: propext, Classical.choice, Quot.sound', flush=True)

if __name__=='__main__':
    main()
