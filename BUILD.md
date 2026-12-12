# Prime midpoint bounds in Lean 4

[中文说明](README.md) · [Li–Liu discussion](https://github.com/CGandGameEngineLearner/goldbach-proofs/discussions/7462) · [Build transcript](verification.txt)

Assume global Dirichlet GRH. For prime $p$, count positive offsets $p/16<h<p/8$ for which $p-h$ and $p+h$ are both prime. For all sufficiently large integers $X$, at most $C\sqrt X(\log X)^8$ numbers $N=2p$ in $[X,2X)$ have fewer than $N/(1024\log^2 N)$ such offsets. Equality passes the test.

Every sufficiently large passing $2p$ has normalized central mass at least $1/640$ and strictly above the small-mass cutoff. This implication alone uses no GRH. The [combined theorem](Midpoint/Transfer.lean) also gives bounds for the mixed-character gap and parity imbalance. For all sufficiently large integers $Y$ and all integers $K\sqrt Y(\log Y)^9\le H<Y$, there are at least $H/(8\log Y)$ passing prime centers in $(Y,Y+H]$, for some fixed $K\ge1$. See [interval_count](Midpoint/Intervals.lean).

An infinite sparse exceptional set remains possible. The estimate does not settle the pointwise Li–Liu spectral multiplicity problem. The original local zero hypothesis for a single modulus does not supply the global input used in the counting argument.

## Core proof

Use Git, [Elan](https://lean-lang.org/install/manual/) and Python 3.10+ with the standard library. A short checkout path helps on Windows. Use `python3` in place of `python` if needed.

~~~sh
git clone https://github.com/funnyfruit27/PrimeMidpointBounds.git
cd PrimeMidpointBounds
lake exe cache get
python verify.py
~~~

The [toolchain](lean-toolchain) selects Lean 4.36.0. [Lake](lake-manifest.json) pins [Mathlib](https://github.com/leanprover-community/mathlib4/tree/fc4f59e577feb1a4956671bc04ac18aaaf8cd842) and its dependencies. Keep the manifest at the checked-in revisions. The first Lake invocation needs network access for missing packages. With the dependencies in place, the core check runs offline.

[verify.py](verify.py) checks the Lean version, package revisions and the Git blob IDs of ten included [upstream sources](upstream.json). It compiles these and the ten `Midpoint/` modules into a fresh temporary directory using only that directory and the dependency libraries on `LEAN_PATH`. It then builds [Midpoint.lean](Midpoint.lean) and checks its 60 `#print axioms` outputs. The allowed axioms are `propext`, `Classical.choice` and `Quot.sound`. The GRH assumption is an ordinary argument of the relevant core theorems. Read their types as well as the axiom lists.

The default is one Lean process. Use `python verify.py --jobs 2` with sufficient memory. A successful run prints `PASS core: 60 axiom checks`. The script rejects proof placeholders, missing audit output and warnings in the new modules. The original pinned sources can emit deprecation warnings.

## Optional platform application

~~~sh
python verify.py --with-platform
~~~

This includes the full core check. The extra step compiles [Statements.lean](platform/Statements.lean) and [Main.lean](platform/Main.lean) over the platform's prebuilt libraries, then checks [SquareRoot.lean](SquareRoot.lean). Five additional axiom reports cover `LFunction_eq_zero_re` and the platform applications. Expect `PASS platform: 5 additional axiom checks`.

On the first run without an existing cache this option downloads [volume 2 of dep-lib-v1.1.0](https://github.com/CGandGameEngineLearner/goldbach-proofs/releases/download/dep-lib-v1.1.0/goldbach-work-dep-lib-v1.1.0.7z.002) from the [official release](https://github.com/CGandGameEngineLearner/goldbach-proofs/releases/tag/dep-lib-v1.1.0). Allow at least 5 GB of additional disk space for the download and extraction. Only that exact volume is supported. Its byte length is `1920504950` and SHA-256 is `6be3b6cd51f89240c417296f9e81197a715e010e8dc50d8189cf09445c7b1779`.

The [extractor](restore_grh.py) checks the volume digest before decoding. Its archive header and required solid block fit entirely in volume 2. It checks CRCs and the [individual hashes](grh-sha256.json) and writes 803 `.olean` files to `.lake/grh`. No `Challenge` module is loaded. The check verifies all 803 hashes on later runs. Fresh outputs for `Statements` and `Main` precede the cache on the search path.

For a first run with an already downloaded volume, use the following command from the repository root, adjusting the path as appropriate.

~~~sh
python verify.py --with-platform --grh-volume ../goldbach-work-dep-lib-v1.1.0.7z.002
~~~

An existing `.lake/grh` needs no volume argument. The recorded check used the hash-verified object cache. It did not rebuild the underlying GRH library or Mathlib from scratch. The core check is independent of the GRH object cache. As with any precompiled dependency, verifying hashes identifies the objects used and still requires trusting their producer.

## Reading the sources

| File | What to check |
| --- | --- |
| [Model](Midpoint/Model.lean), [Windows](Midpoint/Windows.lean) | Rational model, short offsets, masks and exact failure predicate |
| [Fourier](Midpoint/Fourier.lean) | Uniform twisted sums, orthogonality and integrated Abel remainder |
| [Costs](Midpoint/Costs.lean) | Parameter choice, pointwise plus integrated bound and a limitation of this particular estimate |
| [Count](Midpoint/Count.lean) | Dual test supported on failures and the square-root exceptional-set bound |
| [Intervals](Midpoint/Intervals.lean) | A uniform lower count of passing prime centers |
| [Reflection](Midpoint/Reflection.lean), [Mass](Midpoint/Mass.lean), [Transfer](Midpoint/Transfer.lean) | Parity, mixed correlations, normalized central mass and joint consequences |

The formalization and exposition were developed with OpenAI Codex. See [NOTICE](NOTICE) for source attribution.
