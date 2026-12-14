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
- **Exact Algebraic Numbers (`90` fns) — upstream `src/qqbar/`:**
  `QqbarHeader.lean`, `Qqbar.lean` (`75` fns), `QqbarRoots.lean` (`15` fns) (`qqbar_t` 104 B,
  Krawczyk Newton refinement, Musser squarefree + Kronecker arithmetic, Sturm/IVT real root
  isolation + Aberth–Ehrlich).
- **Calcium Exact Real/Complex Engine (`110` fns) — upstream
  `src/{ca_ext,ca_field,ca,ca_poly,ca_mat}/`:**
  `CaHeader.lean`, `CaField.lean` (`32` fns), `Ca.lean` (`57` fns), `CaPoly.lean` (`8` fns),
  `CaMat.lean` (`13` fns), `CalciumModule.lean` (extension/field caches, monic triangular radical
  & Vieta lex Gröbner ideals with homogeneous Vieta rescaling, `sqrt` denesting & conjugate reuse,
  certified log-product zero test, balanced product tree, closed `491`-fn `flintCalciumModule` =
  `40` `Std.BigNum` + `451` FLINT/Arb/Qqbar/Calcium).
- **Verified Multivariate Gröbner Bases & Hilbert Nullstellensatz (`11` fns / `94` fns closed):**
  `Groebner.lean` (`flintGroebnerMod` = `40` `Std.BigNum` + `43` `FmpzMpoly` + `11` `Groebner`:
  proof-carrying ideal-membership & Rabinowitsch Nullstellensatz checkers, non-monic `ℚ`-scaled
  pseudo-division `fmpz_mpoly_divrem_ideal_q`, and bounded Buchberger `fmpz_mpoly_buchberger`).
- **Verified Certificate Checker (`49` fns closed):**
  `CaCert.lean` (`flintCaCertModule` = `30` `Std.BigNum` + `19` `CaCert`, 6-arg
  `flint_ca_cert_exec` verifying Ops `0..5`: `BINET`, `MACHIN_PI`, `MACHIN_LOG2`, `HILBERT_IVT`,
  `POLY_DIV`, `BALL_NONZERO`).

### Verification, Realizations, & Test Suites
- **Pure Math Models (`Ref/`):** `UlongExtras.lean`, `Real.lean`, `Poly.lean`, `Ca.lean`,
  `Groebner.lean` (zero-Mathlib, zero-C0 pure `Init` models + specs for all 8 Calcium
  documentation examples + multivariate ideals, Gröbner bases, and Nullstellensatz).
- **FrameCalc WP Specs (`Spec/`):** `UlongExtras.lean`, `Nmod.lean`, `Mag.lean`, `Arf.lean`,
  `ArbFull.lean`, `AcbFull.lean`, `FmpzPolyFull.lean`, `FmpqPolyFull.lean`, `FmpqMatFull.lean`,
  `FmpzMpolyFull.lean`, `QqbarFull.lean`, `QqbarRootsFull.lean`, `CaDeps.lean`, `CaFull.lean`,
  `CaCert.lean`, `Groebner.lean` (`Spec.XFree` contracts).
- **Kernel-Checked Proofs (`Proofs/`):** Full closed `ModuleOk` & `QbeUnit` certificates (`<= std3`,
  `0` `sorry`, `framecalc.check true`):
  - `flintNmodUnit` (`30` fns), `flintCaCertUnit` (`49` fns), `flintArfUnit` (`102` fns)
  - `flintQqbarMod_ok` / `flintQqbarUnit` (`289` fns), `flintQqbarRootsMod_ok` (`326` fns)
  - `flintCalciumMod_ok` / `flintCalciumUnit` (`491` fns, `0` externs, `0` exits) + unconditional
    top-level headlines `flintCalcium_ctx_init_sound`, `flintCalcium_ca_check_is_zero_sound`,
    `flintCalcium_ca_check_equal_sound`, `flintCalcium_ca_sqrt_sound`, `flintCalcium_ca_conj_sound`,
    `flintCalcium_ca_mat_det_sound` (`Proofs/CaAudit.lean`)
  - `flintGroebnerMod_ok` / `flintGroebnerUnit` (`94` fns, `0` externs, `0` exits) +
    `flintGroebner_ideal_mem_sound`, `flintGroebner_nullstellensatz_sound`,
    `flintGroebner_divrem_ideal_q_sound`, `flintGroebner_buchberger_sound` (with Buchberger's
    Criterion proving `rc = 1 → IsGroebnerBasis OutGs nv`).
  - `Proofs/RurCert.lean` (`63/63` `#assert_std3`, `<= std3`, `0` `sorry`): formal Rational
    Univariate Representation (RUR) root-certificate soundness (`rur_check_root_sound`),
    zero-dimensional elimination finiteness (`finiteness_of_univariate_elim`), and Rouillier
    Bézout RUR completeness (`rur_completeness_of_ideal_mem` / `rur_completeness_of_rouillier_xgcd`)
    over `CReal`.
- **Dual-Arch Realizations (Strategy A co-located):**
  `LeanQbe/T/Examples/Flint/{Amd64,Arm64}/NativeFlint{Nmod,CaCert,Arf,Qqbar}.lean`
  (`byteSem` x86-64/AArch64 machine code + fuel-free `Pack64VM`).
- **Tests & Benchmarks:** `LeanQbeTest/T/Flint{Nmod,CaCert}Test.lean`, strict GCC UBSan/ASan/LSan
  suites in `LeanQbe/T/Examples/Flint/test/` (`test_nmod_fidelity.py`, `test_arb_fidelity.py`,
  `test_poly_mat_mpoly_fidelity.py`, `test_qqbar_fidelity.py`, `test_cacert_fidelity.py`,
  `test_calcium_examples.py`, `test_groebner.py`, `test_cas_applications.py`,
  `curve_intersect/run_curve_intersect_demo.py`), plus LeanQbe x86-64 benchmarks
  `bench_calcium_leanqbe.py` and `bench_qqbar_leanqbe.py`.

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
   - `Proofs/RurCert.lean` (`63/63` `#assert_std3`, `<= std3`, `0` `sorry`): pure mathematical
     soundness, zero-dimensional finiteness, and Rouillier Bézout completeness over `CReal` for
     RUR root certificates (`rur_check_root_sound`, `finiteness_of_univariate_elim`,
     `rur_completeness_of_ideal_mem`, `rur_sound_and_complete`). **Trust Boundary:** this module
     proves that any RUR root certificate passing IVT-bracket + modular divisibility + inequality
     sign checks denotes an exact real solution (lifting untrusted Buchberger/RUR computation out
     of the soundness TCB once checked); C11 RUR solvers/checkers remain unverified until connected
     to a LeanQbe Extended C0 verified RUR checker.

2. **Directly WP-Verified Closed C0 Modules (Dual-Arch `byteSem` + `Pack64VM`):**
   - `flintNmodModule` (`30` fns, `Proofs/Module.lean` + `Amd64`/`Arm64` `NativeFlintNmod.lean`):
     verified end-to-end from Möller–Granlund reciprocals & 192-bit delayed dot products to x86-64
     and AArch64 machine code and fuel-free `Pack64VM`.
   - `flintMagMod` (`30` fns, `Proofs/Mag.lean`): upward-rounded 30-bit error-radius arithmetic
     proved sound over `Rat`.
   - `flintCaCertModule` (`49` fns = `30` verified `Std.BigNum` + `19` `CaCert`,
     `Proofs/CaCertModule.lean` + `Amd64`/`Arm64` `NativeFlintCaCert.lean`): kernel-checked
     6-arg certificate verifier lifting directly to x86-64, AArch64, and `Pack64VM`.

3. **Full `491`-Function Verified FLINT/Arb/Qqbar/Calcium Engine + `94`-Function Verified Gröbner/Nullstellensatz:**
   - `Src/CalciumModule.lean` + `Proofs/CalciumUnit.lean` exports the closed, strictly acyclic
     `491`-fn QBE module (`0` duplicates, `0` unresolved externs, `0` exits) with unconditional
     `flintCalciumMod_ok : ModuleOk flintCalciumModEnv flintCalciumModule` (`<= std3`, `0` `sorry`)
     covering all 8 official Calcium documentation examples plus exact complex conjugation,
     principal `sqrt`, Vieta fields, and all-`n` complex matrix determinants.
   - `Src/Groebner.lean` + `Proofs/GroebnerModule.lean` exports the closed `94`-fn verified
     multivariate Gröbner basis & Hilbert Nullstellensatz module (`flintGroebnerMod_ok`,
     Buchberger's Criterion `IsGroebnerBasis`).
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
  LeanQbe.T.Examples.Flint.Proofs.RurCert \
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
