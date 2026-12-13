# Verified FLINT 3 / Arb / Qqbar / Calcium in Extended C0 (`LeanQbe/T/Examples/Flint`)

High-fidelity, zero-`malloc`, zero-exit, strictly acyclic Extended C0 port of the core
computational algebra stack of **FLINT 3** (modular arithmetic, **Arb** midpoint-radius ball
arithmetic, exact univariate/multivariate polynomials & rational matrices, **`qqbar`** algebraic
numbers, and **Calcium** exact real/complex numbers) compiled natively by LeanQbe and verified
end-to-end with `FrameCalc` separation-logic weakest preconditions (`<= std3` axioms, `0` `sorry`,
zero Mathlib).

---

## 1. Upstream-Faithful Module Layout

Every C0 file mirrors upstream FLINT 3 struct layouts (checked by LP64 `_Static_assert`s) and
function naming, with explicit `// -- intentional deviation:` annotations for verified-C0
adaptations (caller-supplied `FlintArena`/`ArbCtx`/`CaCtxBufs` bump workspaces replacing
`flint_malloc`, packed context pointers for the `<= 6` GPR ABI, `BiPool` 63-bit-inline +
multi-limb `BigInt` handles, and iterative loops/worklists for strict acyclicity).

### Extended C0 Sources (`LeanQbe/T/Examples/Flint/Src/`)
- **Modular Core (`30` fns) — upstream `src/{ulong_extras,nmod,nmod_vec}/`:**
  `Header.lean`, `UlongExtras.lean`, `Nmod.lean`, `NmodVec.lean` (`nmod_t` 24 B, Möller–Granlund
  `udiv_qrnnd_preinv`, Shoup multiplication, 192-bit delayed `_nmod_vec_dot`, 6-arg driver).
- **Arb Ball Arithmetic (`138` fns) — upstream `src/{mag,arf,arb,acb}/`:**
  `ArbHeader.lean`, `Mag.lean`, `Arf.lean`, `Arb.lean`, `Acb.lean` (`mag_t` 16 B, `arf_t` 24 B,
  `arb_t` 40 B, `acb_t` 80 B; certified `pi`, `log2`, `exp`, `log`, `sin_cos`, `atan`, `atanh`,
  `sqrt` across 64..512+ bits).
- **Polynomials, Matrices, & Multivariate (`103` fns) — upstream
  `src/{fmpz_poly,fmpq_poly,fmpq_mat,fmpz_mpoly,fmpz_mpoly_q}/`:**
  `PolyHeader.lean`, `FmpzPoly.lean`, `FmpqPoly.lean`, `FmpqMat.lean`, `FmpzMpoly.lean` (primitive
  PRS GCD, `cyclotomic`, Cohen subresultant `resultant`, `xgcd`/`invmod`, Hilbert + Faddeev–
  LeVerrier `charpoly`, lex-descending sparse `divrem_ideal_monic` & `fmpz_mpoly_q`).
- **Exact Algebraic Numbers (`92` fns) — upstream `src/qqbar/`:**
  `QqbarHeader.lean`, `Qqbar.lean`, `QqbarRoots.lean` (`qqbar_t` 104 B, Krawczyk Newton refinement,
  Musser squarefree + Kronecker arithmetic, Sturm/IVT real root isolation + Aberth–Ehrlich).
- **Calcium Exact Real/Complex Engine (`107` fns) — upstream
  `src/{ca_ext,ca_field,ca,ca_poly,ca_mat}/`:**
  `CaHeader.lean`, `CaField.lean`, `Ca.lean`, `CaPoly.lean`, `CaMat.lean`, `CalciumModule.lean`
  (extension/field caches, monic triangular radical & Vieta lex Gröbner ideals, `sqrt` denesting &
  conjugate reuse, log-product zero certification, balanced product tree, closed `484`-fn
  `flintCalciumModule` = `44` `Std.BigNum` + `440` FLINT/Arb/Qqbar/Calcium).
- **Verified Certificate Checker (`49` fns closed):**
  `CaCert.lean` (`flintCaCertModule` = `30` `Std.BigNum` + `19` `CaCert`, 6-arg
  `flint_ca_cert_exec` verifying Ops `0..5`: `BINET`, `MACHIN_PI`, `MACHIN_LOG2`, `HILBERT_IVT`,
  `POLY_DIV`, `BALL_NONZERO`).

### Verification, Realizations, & Test Suites
- **Pure Math Models (`Ref/`):** `UlongExtras.lean`, `Real.lean`, `Poly.lean`, `Ca.lean`
  (zero-Mathlib, zero-C0 pure `Init` models + specs for all 8 Calcium documentation examples).
- **FrameCalc WP Specs (`Spec/`):** `UlongExtras.lean`, `Nmod.lean`, `Mag.lean`, `Arb.lean`,
  `Poly.lean`, `Ca.lean`, `CaCert.lean` (byte-for-byte heap predicates & `Spec.XFree` contracts).
- **Kernel-Checked Proofs (`Proofs/`):** `UlongMath.lean`, `UlongExtras.lean`, `Nmod.lean`,
  `Module.lean`, `MagMath.lean`, `Mag.lean`, `PolyHeap.lean`, `RealAlgebra.lean`,
  `CaSoundness.lean`, `CaCertMath.lean`, `CaCertOps.lean`, `CaCertModule.lean` (`<= std3`,
  `0` `sorry`, `framecalc.check true`).
- **Dual-Arch Realizations:** `LeanQbe/T/{Amd64,Arm64}/Examples/NativeFlint{Nmod,CaCert}.lean`
  (`byteSem` x86-64/AArch64 machine code + fuel-free `Pack64VM`).
- **Tests & Benchmarks:** `LeanQbeTest/T/Flint{Nmod,CaCert}Test.lean`, `6` strict GCC UBSan/ASan
  fidelity suites in `LeanQbe/T/Examples/Flint/test/test_*.py` (covering all 8 upstream Calcium documentation examples
  `quickstart`, `elementary`, `binet`, `machin`, `swinnerton_dyer_poly`, `huge_expr`,
  `hilbert_matrix`, `dft`), and `LeanQbe/T/Examples/Flint/test/bench_calcium_leanqbe.py`.

---

## 2. Three-Layer Formal Verification Architecture (`<= std3`, `0` `sorry`)

1. **Zero-Mathlib Constructive Real & Complex Algebraic Foundation:**
   - `Ref/Real.lean`: Bishop regular Cauchy reals (`CReal`) and complex numbers (`CComplex`),
     certified rational balls/boxes (`RatBall`/`RatBox`), and convergent rational-series
     transcendentals (`cPi`, `cLog2`, `cSqrt`, `cExp`, `cSin`, `cCos`, `cAtan`, `cAtanh`, `cLog`).
   - `Proofs/RealAlgebra.lean` (`17/17` `#assert_std3`): integral-domain laws on `CReal`/`CComplex`,
     radical denesting `cSqrt_mul`, ball/box non-zero separation, univariate & multivariate
     ideal-reduction soundness, polynomial Lipschitz continuity, constructive bisection IVT
     (`poly_ivt_exists_root`), synthetic division (`ruffiniReal`/`ruffiniComplex`), degree-`n`
     complete factorization, and the full **Vieta Theorem** + **Vieta Ideal Validity Certificate**
     (`evalMpolyComplex_vietaIdealPoly`, certifying Calcium's `CA_OPT_VIETA_LIMIT` invariant).
   - `Proofs/CaSoundness.lean` & `Proofs/CaCertMath.lean`: mathematical soundness of all 6
     `CaCert` algebraic/analytic certificates (`BINET`, `MACHIN_PI`, `MACHIN_LOG2`, `HILBERT_IVT`,
     `POLY_DIV`, `BALL_NONZERO`).

2. **Directly WP-Verified Closed C0 Modules (Dual-Arch `byteSem` + `Pack64VM`):**
   - `flintNmodModule` (`30` fns, `Proofs/Module.lean` + `Amd64`/`Arm64` `NativeFlintNmod.lean`):
     verified end-to-end from Möller–Granlund reciprocals & 192-bit delayed dot products to x86-64
     and AArch64 machine code and fuel-free `Pack64VM`.
   - `flintMagMod` (`30` fns, `Proofs/Mag.lean`): upward-rounded 30-bit error-radius arithmetic
     proved sound over `Rat`.
   - `flintCaCertModule` (`49` fns = `30` verified `Std.BigNum` + `19` `CaCert`,
     `Proofs/CaCertModule.lean` + `Amd64`/`Arm64` `NativeFlintCaCert.lean`): kernel-checked
     6-arg certificate verifier lifting directly to x86-64, AArch64, and `Pack64VM`.

3. **Full `484`-Function FLINT/Arb/Qqbar/Calcium Engine + Live Certificate Checking:**
   - `Src/CalciumModule.lean` exports the closed, strictly acyclic `484`-fn QBE module
     (`0` duplicates, `0` unresolved externs, `0` exits) covering all 8 official Calcium
     documentation examples.
   - Live outputs computed by Calcium (128-bit balls, `F_50`/`F_100`/`F_200`, Machin/Takano/`log 2`
     relations, Hilbert `H_2..H_6` charpolys & Sturm/IVT intervals, `Phi_12` factors) serialize
     directly into the verified `flint_ca_cert_exec` checker (`16` live PASS, `8` tampered REJECT).

---

## 3. Native x86-64 Benchmark: LeanQbe vs `gcc -O3`

Measured via `python3 -B LeanQbe/T/Examples/Flint/test/bench_calcium_leanqbe.py --runs 3` (median of 3 runs;
all **`503`** functions of `flintCalciumModule.fns ++ flintCaCert_fns` compiled via LeanQbe to
`1,178,508 B` of native x86-64 AT&T assembly and linked against the identical `-O3` harness):

| Official Calcium Example | `gcc -O3` (ms) | LeanQbe x86-64 (ms) | Ratio (`QBE / GCC`) |
| :--- | ---: | ---: | ---: |
| `0. quickstart ((pi-3)^2 + Op5)` | `0.69` | **`0.58`** | **`0.84x`** |
| `1. elementary.c (12 identities)` | `1.55` | **`1.42`** | **`0.92x`** |
| `2. binet.c (F_0..200 + Op0)` | `0.11` | **`0.10`** | **`0.91x`** |
| `3. machin.c (6 pi/log2 + Op1/2)` | `23.47` | `24.73` | `1.05x` |
| `4. swinnerton_dyer_poly (S_1..S_5)` | `1.11` | `1.42` | `1.28x` |
| `5. huge_expr.c (7000-op DAG)` | `450.11` | `472.13` | `1.05x` |
| `6. hilbert_matrix (H_2..H_6 + Op3)` | `13.34` | **`12.35`** | **`0.93x`** |
| `7. dft.c (N=4..12 + Op4)` | `2.17` | **`2.09`** | **`0.96x`** |
| **TOTAL (all 8 examples + 16/8 CaCert)** | **`498.84`** | **`518.11`** | **`1.04x`** |

LeanQbe runs at **`1.04x` of `gcc -O3`** overall and beats `gcc -O3` on **5 of 8** examples.

---

## 4. Reproducing Builds, Proofs, Fidelity Suites, & Benchmarks

```bash
# 1. Strict C11 GCC + UBSan + ASan + LSan differential fidelity suites (all 6)
python3 -B LeanQbe/T/Examples/Flint/test/test_nmod_fidelity.py
python3 -B LeanQbe/T/Examples/Flint/test/test_arb_fidelity.py
python3 -B LeanQbe/T/Examples/Flint/test/test_poly_mat_mpoly_fidelity.py
python3 -B LeanQbe/T/Examples/Flint/test/test_qqbar_fidelity.py
python3 -B LeanQbe/T/Examples/Flint/test/test_cacert_fidelity.py
python3 -B LeanQbe/T/Examples/Flint/test/test_calcium_examples.py

# 2. Native -O3 benchmark & LeanQbe x86-64 vs gcc -O3 comparison
python3 -B LeanQbe/T/Examples/Flint/test/test_calcium_examples.py --bench
python3 -B LeanQbe/T/Examples/Flint/test/bench_calcium_leanqbe.py --runs 3

# 3. Bounded Lean 4 verification, dual-arch native realizations, & Pack64VM tests
scripts/beam_bounded.sh stop || true
LEAN_NUM_THREADS=2 scripts/build_bounded.sh -j 2 -m 10G --wfail -- \
  LeanQbe.T.Examples.Flint.Proofs.Module \
  LeanQbe.T.Examples.Flint.Proofs.Mag \
  LeanQbe.T.Examples.Flint.Proofs.RealAlgebra \
  LeanQbe.T.Examples.Flint.Proofs.CaCertModule \
  LeanQbe.T.Examples.Flint.Src.CalciumModule \
  LeanQbe.T.Examples.Flint.Amd64.NativeFlintNmod \
  LeanQbe.T.Examples.Flint.Arm64.NativeFlintNmod \
  LeanQbe.T.Examples.Flint.Amd64.NativeFlintCaCert \
  LeanQbe.T.Examples.Flint.Arm64.NativeFlintCaCert \
  LeanQbeTest.T.FlintNmodTest \
  LeanQbeTest.T.FlintCaCertTest

# 4. Strict 17-group incrementality & purity firewall audit
python3 -B scripts/check_firewall.py --root . --require-isa --data-proof --purity-ref --modsys
```
