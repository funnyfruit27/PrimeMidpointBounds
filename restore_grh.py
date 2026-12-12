"""Extract only the grh_show_term library of the official v1.1.0 cache.
Invoked by verify.py with the archive volume and a new output directory.
The header and all the needed packed data are entirely within volume 2.
All fixed offsets and decoder settings are specific to the SHA-256 below.
"""
from pathlib import Path
import struct,lzma,zlib,hashlib,time,sys,json
if not __debug__: raise RuntimeError('Run without Python -O')
if len(sys.argv)!=3: raise SystemExit("Use verify.py --with-platform to prepare the GRH modules.")
source=Path(sys.argv[1])
out=Path(sys.argv[2])
expected='6be3b6cd51f89240c417296f9e81197a715e010e8dc50d8189cf09445c7b1779'
dig=hashlib.sha256()
with source.open('rb') as h:
    while w:=h.read(4*1024**2):dig.update(w)
    assert dig.hexdigest()==expected and h.tell()==1920504950
    h.seek(1919284667)
    packed=h.read(1220242)
x=lzma.LZMADecompressor(format=lzma.FORMAT_RAW,filters=[{'id':lzma.FILTER_LZMA1,'dict_size':1048576,'lc':3,'lp':0,'pb':2}]).decompress(packed,max_length=42358050)
assert len(x)==42358050 and zlib.crc32(x)==0xe33bda61
print('Official volume and archive directory verified.',flush=True)
def us(b):
 t=b[0];c=128;z=0
 for i in range(8):
    if t&c==0:return z + (t&(c-1))*(256**i),b[i+1:]
    z+=b[1+i]*256**i
    c>>=1
 return z,b[9:]
ps=[];r=x[6:]
for i in range(8):
 a,r=us(r);ps.append(a)
d=r.index(bytes.fromhex('020601000c'))+5
r=r[d:]
un=[]
for i in range(8):a,r=us(r);un.append(a)
r=memoryview(r)[3:]
counts=[]
for i in range(5):
 a,r=us(r);counts.append(a)
assert r[0]==9
r=r[1:]
sizes=[]
for i,k in enumerate(counts):
 lo=sum(counts[:i])
 for j in range(k-1):
    n,r=us(r); sizes.append(n)
 sizes.append(un[i if i<4 else 7]-sum(sizes[lo:]))
assert r[:2].hex()=='0a01'
checks=struct.unpack('<%dI'%len(sizes),r[2:2+4*len(sizes)])
r=r[2+4*len(sizes):]
assert r[:3].hex()=='000005'
num,r=us(r[3:])
props={}
while r[0]:
 tag=r[0]
 k,r=us(r[1:])
 props[tag]=r[:k]
 r=r[k:]
assert props[17][0]==0
names=bytes(props[17][1:]).decode('utf-16le').split('\0')[:-1]
assert len(names)==num
fs=[n for i,n in enumerate(names) if not props[14][i//8] & (128>>(i%8))]
assert len(fs)==len(sizes)
path='Migrated/lsernau/grh-lean/grh_show_term/.lake/build/lib/lean/'
a=[i for i,f in enumerate(fs) if f.startswith(path) and (f.endswith('.olean') or f.endswith('.ir'))]

# This is the third solid block. Do not write unrelated modules or the Challenge module.
dest={i:fs[i][len(path):] for i in a if fs[i]!=path+'Challenge.olean'}
assert len(dest)==803 and min(dest.keys())>=sum(counts[:2]) and max(dest.keys())<sum(counts[:3])
root=out.resolve()
for name in dest.values():
    assert name in {'Main.olean','Statements.olean'} or name.startswith(('Lib/','New/'))
    assert name.endswith('.olean') and (out/name).resolve().is_relative_to(root)
    assert not (out/name).exists(), name
assert sorted((fs[i],sizes[i]) for i in dest if fs[i]==path+'Main.olean')==[(path+'Main.olean',9888)]
start=32+sum(ps[:2])-1992294400
assert start>0
dec=lzma.LZMADecompressor(format=lzma.FORMAT_RAW,filters=[{'id':lzma.FILTER_LZMA2,'dict_size':1<<28}])
i=sum(counts[:2])
pos=0
crc=0
done=0
count=0
log={}
t0=time.time()
stream=None
with source.open('rb') as f:
    f.seek(start)
    while i <= a[-1]:
        if dec.needs_input:
            data=f.read(1024*1024)
            assert data and f.tell()<=start+ps[2]
        else:data=b''
        block=memoryview(dec.decompress(data,max_length=8*1024**2))
        while len(block)>0 and i<=a[-1]:
            m=min(len(block),sizes[i]-pos)
            if i in dest:
                if pos==0:
                    target=out/dest[i]
                    target.parent.mkdir(parents=True,exist_ok=True)
                    stream=target.open('xb')
                    filehash=hashlib.sha256()
                stream.write(block[:m])
                filehash.update(block[:m])
                crc=zlib.crc32(block[:m],crc)
            pos+=m
            block=block[m:]
            done+=m
            if done//(2**30)>count:
                count=done//(2**30)
                print(count,'GiB decoded',round(time.time()-t0,1),'s',flush=True)
            if pos==sizes[i]:
                if i in dest:
                    stream.close()
                    assert crc==checks[i],fs[i]
                    log[dest[i]]=filehash.hexdigest()
                i+=1
                pos=0
                crc=0
assert len(log)==803
assert log==json.loads(Path(__file__).with_name('grh-sha256.json').read_text('utf8'))
print('Checked',len(log),'GRH objects.',flush=True)
