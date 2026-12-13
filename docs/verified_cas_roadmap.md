# Verified Computer Algebra on LeanQBE: Long-Term Roadmap (FLINT 3, Arb, Calcium)

This document defines the architecture, targeted LeanQBE/Kraken extensions, and phased implementation roadmap for a **formally verified, native-performance, high-fidelity port** of the core algebraic, real/complex ball-arithmetic, and exact symbolic-number engines of **FLINT 3** (including **Arb**, **Antic**, and **Calcium**) on top of LeanQBE.

---

## 1. Landscape Study: FLINT 3, Arb, Calcium, and Related Systems

### 1.1 The Unified FLINT 3 Stack (FLINT + Arb + Antic + Calcium)
Starting in FLINT 3.0, Fredrik Johansson and the FLINT team unified four previously separate C libraries into a single coherent architecture:

1. **FLINT core (`ulong_extras`, `nmod`, `fmpz`, `fmpq`, `nmod_poly`, `fmpz_poly`, `fmpq_poly`, `fmpz_mpoly`, `fq`, `*_mat`):**
   - **`nmod` (`nmod_t = { n, ninv, norm }`):** Single-word modular arithmetic using **Möller–Granlund 2-by-1 precomputed reciprocal inverses** (`udiv_qrnnd_preinv`) and **Harvey/Shoup 2-mul lazy butterflies**, eliminating hardware division from inner loops.
   - **`fmpz`:** Hybrid immediate-or-pointer arbitrary-precision integers (62/63-bit inline fast path with promotion to multi-limb arrays — directly analogous to LeanQBE's verified [`Std/BigNum/Src/BigInt.lean`](../LeanQbe/T/Std/BigNum/Src/BigInt.lean)).
   - **Polynomials & Matrices:** Algorithm ladders switching across classical, Karatsuba, Toom–Cook, Kronecker substitution, **NTT** (`nmod_poly`), **AVX2/NEON `double`-based 50-bit prime `fft_small`** (FLINT 3's flagship `2×–5×` speedup), Johnson's heap multiplication (`fmpz_mpoly`), multimodular CRT/Hensel GCD, Strassen/blocked matrix multiplication, fraction-free Bareiss, and Dixon `p`-adic lifting.
   - **`gr` (Generic Rings):** Parent-element runtime polymorphism (`gr_ctx_t` method table + headerless `gr_ptr` elements) with explicit status codes (`GR_SUCCESS`, `GR_DOMAIN`, `GR_UNABLE`) and three-valued predicates (`T_TRUE`, `T_FALSE`, `T_UNKNOWN`), enabling generic `gr_poly`, `gr_series`, and `gr_mat` over any ring or inexact domain.
2. **Arb (`mag`, `arf`, `arb`, `acb`, `arb_poly`, `acb_poly`, `arb_mat`, `acb_mat`):**
   - **Midpoint-radius ball arithmetic:** decouples arbitrary-precision dyadic midpoints (`arf_t = sign · mant · 2^exp`) from cheap 30-bit upward-rounded error radii (`mag_t`), eliminating the `2×` arbitrary-precision endpoint penalty of traditional inf-sup interval libraries (MPFI).
   - **Rigorous transcendentals & special functions:** argument reduction + Taylor/hypergeometric series + **binary splitting** + **bit-burst** evaluation + rigorous derivative/remainder enclosures (`exp`, `log`, `sin_cos`, `atan`, `pi`, `gamma`, `zeta`, polynomial/matrix/ODE enclosures).
3. **Antic & Calcium (`nf`, `qqbar`, `ca_ext`, `ca_field`, `ca`):**
   - **`qqbar_t`:** Canonical algebraic numbers $\alpha \in \overline{\mathbb{Q}}$ represented by an irreducible primitive minimal polynomial $P \in \mathbb{Z}[x]$ paired with an isolating complex ball (`acb_t`), giving complete decidable equality, ordering, and resultant/factorization-backed field arithmetic.
   - **`ca_t`:** Exact real and complex numbers dynamically represented inside multivariate extension fields $\mathbb{Q}(a_1, \dots, a_n)$ (`fmpz_mpoly_q_t` rational functions over `ca_ext_t` algebraic/transcendental generators), combining **Arb ball arithmetic** (fast certification of $x \ne 0$ and inequalities) with **Gröbner basis ideal reduction** and `qqbar` fallback (certification of $x = 0$).

### 1.2 Related Verified CAS & Rigorous Numerics Projects
| Project | Core Approach | Strengths | Lessons for LeanQBE CAS |
| :--- | :--- | :--- | :--- |
| **Flocq + CoqInterval** (Rocq/Coq) | Verified IEEE/dyadic floats + interval/Taylor-model tactics inside Coq's kernel (`vm_compute`/`native_compute`). | Gold-standard formalization of directed rounding and real transcendental enclosures. | Kernel reduction hits a performance wall at high precision; LeanQBE's verified native `byteSem` JIT + `FastInterp` executes the *same* verified ball algorithms `100×–10,000×` faster! |
| **CoqEAL** (Rocq/Coq) | Proof-oriented abstract algebra (MathComp) refined to efficient executable structures (Karatsuba, Bareiss, Smith/Hermite normal forms). | Clean separation of mathematical spec vs. algorithmic refinement. | Mirrors LeanQBE's strict `Ref/` (pure math) vs. `Src/` (C0/C0++) vs. `Proofs/` (FrameCalc WP) firewall (`[P-Ref]`, `[P-Spec]`). |
| **CakeML** (HOL4) | End-to-end verified compiler + bignum runtime to machine code. | Zero-gap machine-code trust chain. | LeanQBE already achieves dual-arch (`x86-64` & `AArch64`) host-free `byteSem` machine-code soundness grounded in Intel XED / Arm XML, plus pure-Lean `Pack64VM`. |
| **msolve / Singular / FLINT** | High-speed C/C++ F4 Gröbner bases, rational univariate representation, LLL, factorization. | State-of-the-art heuristic search and sparse linear algebra. | Perfect match for LeanQBE's **Paradigm C (Wasm-SFI untrusted solver + verified C0 checker)**: run complex F4 / factorization / LLL / Calcium relation discovery inside a formally isolated Wasm32 sandbox (`0` solver WP LOC) and certify results with a small verified C0 checker! |

---

## 2. Verification Strategy: Three Complementary Paradigms

Rather than forcing every CAS algorithm into one mold, LeanQBE's verification stack lets us pick the optimal assurance/speed/proof-effort point per subsystem:

1. **Paradigm A — Directly Verified Native C0 / C0++ Libraries (`<= std3`, `byteSem` + `FastInterp`):**
   Used for foundational arithmetic and deterministic core algorithms where direct verification is clean and yields reusable, composable building blocks:
   - `nmod`, `nmod_poly` (classical, Karatsuba, Harvey–Shoup NTT, `divrem`, `gcd`/`xgcd`), `nmod_mat`, `fq_nmod`.
   - `fmpz` / `fmpq` upgrades on `Std/BigNum` (Knuth Algorithm D division, Karatsuba/Toom-3/NTT-CRT multiplication, Lehmer/Half-GCD, multi-mod CRT).
   - **Arb** (`mag`, `arf`, `arb`, `acb`, elementary & transcendental ball enclosures, `arb_poly`, `arb_mat`).
   - Verified **certificate checkers** for Gröbner/Nullstellensatz/Positivstellensatz, polynomial GCD/factorization/Rabin irreducibility, LLL, and Calcium `qqbar`/`ca` identities.
2. **Paradigm C — Wasm-SFI Sandboxed Untrusted CAS Solvers + Verified C0 Checkers (`0` solver WP LOC):**
   Used for heuristic-heavy search engines (following `Arisca/WasmFull` and `GrindCheckers/LinarithDirect`):
   - Multivariate **Buchberger / F4 Gröbner & cofactor** engines (`ℤ[x]`, `ℚ[x]`, `𝔽ₚ[x]`, `ℤ/2^w[x]`).
   - **SDP / SOS / Putinar Positivstellensatz** witness generators + rational Cholesky rounding.
   - **Cantor–Zassenhaus / Berlekamp / Zassenhaus** polynomial factorization and **LLL/BKZ** lattice reduction.
   - **Calcium `ca_field`** symbolic relation discovery and ideal reduction.
   Every untrusted guest runs inside `LeanQbe/T/Wasm/` SFI isolation (TOCTOU-free against untouched host inputs), and the verified Paradigm-A C0 checker validates the exact algebraic/interval witness.
3. **Unified Execution (`runExec` + `FastInterp` + `.kernelOnly`):**
   Every verified module produces a `ModuleOk` -> `QbeUnit` -> `NativeProc` + `FastInterp` `Verified6` + dual-arch `byteSem` `@[native_realization]`, runnable from Lean 4 tactics (`tier1/`) under `.auto` (native W^X JIT with `.interp` fallback), `.interpOnly`, `.kernelOnly` (`0` extra axioms), and `probeExec` (`0` axioms for witness search).

---

## 3. Carefully Selected LeanQBE, Kraken, and C0 Extensions

LeanQBE already provides `c0_umul128` (`OpCode.umulw 64`), `c0_addc64`/`c0_subb64` (`addc`/`subb`), `c0_clz64`/`c0_ctz64`/`c0_popcnt64`, `Std/BigNum` (`44`-fn verified `BigInt`/`BigRat`/`QDelta`), `Std/Alloc`, `Std/Containers`, `C0/Cpp` templates + closed-world function pointers (`FnPtrLower`), `VexSimd0`/`NeonSimd0`, and `FastInterp` `Pack64VM` macro-kernels.

To achieve **true native FLINT 3 / Arb performance and fidelity** without hacks, we plan six minimal, high-leverage compiler/ISA extensions (introduced incrementally only when needed by a wave):

| # | Extension | Layer | Mathematical / Performance Motivation |
| :-: | :--- | :--- | :--- |
| **E1** | **Expose `c0_fshl64` / `c0_fshr64` in C0** | `Frontend/C0` (`c0.h`, `Lower.lean`) | `OpCode.fshl`/`fshr` already exist in `Ops.lean` and Amd64/Arm64 ISel (`SHLD`/`SHRD`/`EXTR`), but are not yet wired into C0. Unlocks 1-insn cross-limb shifts for `mpn_lshift`/`mpn_rshift`, `arf` normalization, and `mag` rounding. |
| **E2** | **128-by-64 unsigned division `OpCode.udivw`** (`(hi, lo) / d -> (q, r)` for `hi < d`) | `Ops.lean`, Amd64 (`DIV r64`), Arm64 (Möller–Granlund lowering), `C0` (`c0_udiv128`) | Single-instruction `DIV` on x86-64 for `nmod_init` reciprocal setup and Knuth D quotient estimation; clean Möller–Granlund lowering on AArch64. *(Note: `Flint.Nmod` already avoids divisions in inner loops via pure-`umulw` Möller–Granlund!)* |
| **E3** | **Exact IEEE-754 `f64` SIMD FMA (`v4f64` AVX2 / `v2f64` NEON `ffma`) & directed rounding** | `Ops.lean`, `Amd64/IselVec`, `Arm64/IselVec`, `Kraken` (`vfmadd231pd`/`FMLAV`) | Unlocks FLINT 3's **Daniel Schultz `fft_small`** (50-bit prime `double`-FMA FFT at `2×–5×` GMP speed) and vectorized `mag`/`arf` fast-paths, proved sound over exact integer-valued `f64` (`|x| < 2^53`). |
| **E4** | **Dual-carry-chain `adcx`/`adox` + `mulx` ISel peephole** | `Amd64/Isel*`, `Arm64/Isel*` (`ADCS`/`UMLAL`) | Brings multi-limb `mpn_addmul_1` / `fmpz_mul` / `arf_mul` inner loops within `1.0×–1.1×` of hand-written GMP/FLINT assembly (building on `FiatCrypto/P256/P256ADX.lean`). |
| **E5** | **Fuel-stratified `ModuleSccOk` for `NativeProc` / `qbe_realize`** | `T/Module.lean`, `Native/Portable.lean`, `Amd64`/`Arm64` `Realize` | Allows FLINT 3's recursive `gr_ctx_t` ring towers (e.g., `gr_poly(gr_mat(arb))`) via `FnPtrLower` closed-world dispatch while preserving total termination and `<= std3` soundness. *(Iterative stacks suffice for Waves 1–4!)* |
| **E6** | **FastInterp `Pack64` CAS stdlib kernels (`opcode 130`)** | `FastInterp/Pack64StdKernel.lean` | Optional verified macro-kernels for Harvey–Shoup NTT butterflies and `nmod_vec_dot` so even pure-bytecode `Pack64VM` runs algebraic workloads near native speed. |

---

## 4. Phased Multi-Wave Implementation Roadmap

Every wave ships as small, self-contained PRs satisfying all LeanQBE invariants: `<= std3`, `0` `sorry`, `0` `unsafe`/`@[extern]` in Tier-0, `set_option framecalc.check true`, `< 2,500` LOC/file, `<= 450` LOC/decl, `<= 100` cols, `0/17` firewall leaks (`[J1]` Tier-0 vs `tier1/`), dual-arch `byteSem` realization, `FastInterp` `Verified6`, and C99/UBSan differential + performance benchmarks.

### Wave 1 — FLINT Core Word-Modular & Univariate Polynomial Engine (`LeanQbe/T/Examples/Flint/`)
All modules under `LeanQbe/T/Examples/Flint/` mirror upstream `flintlib/flint`'s `src/` module layout (`UlongExtras`, `Nmod`, `NmodVec`, `NmodPoly`, `NmodMat`, `FqNmod`, `Mag`, `Arf`, `Arb`, `Acb`, `Fmpz`, `Fmpq`, `FmpzPoly`, `FmpzMpoly`, `Gr`, `Qqbar`, `Ca`), preserving exact upstream struct/type/function names (`nmod_t { n, ninv, norm }`, `n_preinvert_limb_prenorm`, `n_ll_mod_preinv`, `n_mulmod2_preinv`, `n_mulmod_precomp_shoup`, `n_mulmod_shoup`, `n_gcd`, `n_gcdinv`, `nmod_init`, `nmod_add`, `nmod_sub`, `nmod_neg`, `nmod_mul`, `nmod_pow_ui`, `_nmod_vec_add`, `_nmod_vec_sub`, `_nmod_vec_scalar_mul_nmod_shoup`, `_nmod_vec_dot`, etc.) so upstream FLINT developers can read, review, and cross-test every file directly. Any unavoidable deviation (e.g., `c0_umul128` portable 128-bit widening, caller-supplied workspace buffers instead of `flint_malloc`, or acyclic iterative worklists) is explicitly documented in inline C0 comments and a deviation ledger, and validated by automated differential **fidelity testing** (`LeanQbe/T/Examples/Flint/test/`).

- **PR 1.1 (`Flint/Src/{Header,UlongExtras,Nmod,NmodVec}.lean` — THIS PR):** High-fidelity FLINT `ulong_extras` + `nmod` + `nmod_vec`:
  - `nmod_t { ulong n; ulong ninv; ulong norm; }` (24 bytes, exact LP64 layout).
  - `ulong_extras`: `n_preinvert_limb_prenorm` (Möller–Granlund exact reciprocal), `flint_udiv_qrnnd_preinv` (Möller–Granlund Algorithm 4, division-free), `n_ll_mod_preinv`, `n_mulmod2_preinv`, `n_mulmod_precomp_shoup`, `n_mulmod_shoup`, `n_powmod2_ui_preinv`, `n_gcd`, `n_gcdinv`.
  - `nmod`: `nmod_init`, `nmod_add`, `nmod_sub`, `nmod_neg`, `nmod_mul`, `nmod_pow_ui`.
  - `nmod_vec`: `_nmod_vec_add`, `_nmod_vec_sub`, `_nmod_vec_scalar_mul_nmod_shoup`, `_nmod_vec_dot` (exact 3-limb 192-bit delayed-reduction accumulator matching upstream `_nmod_vec_dot`!).
  - Closed `ModuleOk`, `QbeUnit`, `InterpRealization`, `NativeProc`, `FastInterp` `Verified6`, closed dual-arch x86-64 / AArch64 `byteSem` realizations, and C99/UBSan differential fidelity tests (`LeanQbe/T/Examples/Flint/test/`).
- **PR 1.2 (`Flint/Src/NmodPoly.lean`):** Dense univariate polynomials (`nmod_poly` — `src/nmod_poly/`):
  - Classical + Karatsuba + **iterative Cooley–Tukey / Gentleman–Sande Harvey–Shoup NTT** (`_nmod_poly_mul`, `_nmod_poly_mullow`, `_nmod_poly_sqr`).
  - `_nmod_poly_divrem_basecase`, `_nmod_poly_inv_series_newton`, `_nmod_poly_divrem_newton_n_preinv`, `_nmod_poly_gcd`, `_nmod_poly_xgcd`, `_nmod_poly_powmod_ui_binexp`, `_nmod_poly_derivative`.
  - **Verified polynomial GCD & Rabin irreducibility certificate checker** (`x^{p^d} ≡ x mod f`, `gcd(f, x^{p^{d/q}} - x) = 1`).
- **PR 1.3 (`Flint/Src/{FqNmod,NmodMat}.lean`):**
  - Finite extension fields `𝔽_{p^d} = 𝔽ₚ[x]/(f)` (`src/fq_nmod/`) and dense modular matrices (`src/nmod_mat/`: blocked/Strassen `_nmod_mat_mul`, PLUQ/RREF, rank, det, linear solve).

### Wave 2 — Arb Verified Ball Arithmetic (`LeanQbe/T/Examples/Flint/Src/{Mag,Arf,Arb,Acb}.lean`)
- **PR 2.1 (`Mag` — `src/mag/`):** High-fidelity `mag_t` (`30`-bit mantissa + `fmpz`/inline exponent) with upward-rounded `mag_add`, `mag_sub_lower`, `mag_mul`, `mag_div`, `mag_sqrt`, `mag_pow_ui`, `mag_geom_series`, proved exact upper bounds over `ℚ_{\ge 0}` (using **E1** `c0_fshl64`/`c0_fshr64`).
- **PR 2.2 (`Arf` — `src/arf/`):** Arbitrary-precision dyadic floating-point `arf_t` (`sign · mant · 2^exp`) over `Std/BigNum` limbs with exact directed rounding (`ARF_RND_{DOWN,UP,FLOOR,CEIL,NEAR}`), `arf_add`, `arf_sub`, `arf_mul`, `arf_div`, `arf_sqrt`.
- **PR 2.3 (`Arb` & `Acb` — `src/arb/`, `src/acb/`):** Real balls `arb_t = (mid : arf_t, rad : mag_t)` and rectangular complex balls `acb_t = (real, imag : arb_t)` with the **Fundamental Inclusion Theorem** over exact Cauchy/Dedekind reals (`Flint/Ref/Real.lean`, zero Mathlib deps, lifting cleanly to any ordered complete field): `arb_{add,sub,mul,div,inv,sqrt,pow_ui,overlaps,contains_zero,gt,lt}` and `acb_*`.
- **PR 2.4 (`ArbTrans`, `ArbPoly`, `ArbMat`):** Rigorous elementary & transcendental functions (`arb_exp`, `arb_log`, `arb_sin_cos`, `arb_atan`, `arb_const_pi` via iterative binary splitting Chudnovsky, `arb_const_log2`) + `arb_poly` (Taylor composition, rigorous root refinement via Newton/Krawczyk) + `arb_mat` (verified interval linear system solver).

### Wave 3 — FLINT Multi-Precision Integer/Rational & Multivariate Algebra (`Std/BigNum/` + `Flint/Src/{Fmpz,Fmpq,FmpzPoly,FmpzMat,FmpzMpoly}.lean`)
- **PR 3.1 (`Std/BigNum/` + `Fmpz`/`Fmpq`):** Upgrade verified limb engine using Wave-1 Möller–Granlund reciprocals + **E1**/**E2**/**E4**:
  - Knuth Algorithm D `mpn_divrem`, Karatsuba + Toom-3 + multi-prime NTT–CRT `fmpz_mul`, Lehmer/Half-GCD (`fmpz_gcd`), and `fmpz_comb` multi-modulus CRT (`fmpz_multi_mod_ui` / `fmpz_multi_CRT_ui`).
- **PR 3.2 (`FmpzPoly`, `FmpqPoly`, `FmpzMat`, `FmpqMat`):**
  - `src/fmpz_poly/` / `src/fmpq_poly/` (Kronecker + NTT-CRT mul, subresultant PRS, resultant, discriminant, modular GCD & Zassenhaus factorization checker).
  - `src/fmpz_mat/` / `src/fmpq_mat/` (fraction-free Bareiss, Dixon `p`-adic solve + verified `A·X = d·B` check, LLL certificate checker).
- **PR 3.3 (`FmpzMpoly`, `FmpzMpolyQ`, & Positivstellensatz):**
  - Arbitrary-arity sparse `ℤ[x₁,…,xₙ]` and cleared-denominator `ℚ[x₁,…,xₙ]` extending `GrindCheckers/CommRing` (`CRP2`) and `Field`: ideal membership, Nullstellensatz, and **Stengle/Putinar Positivstellensatz (SOS)** verified checker.
  - **E3** (`v4f64`/`v2f64` AVX2/NEON `ffma`) enabling verified FLINT 3 `fft_small` (`src/fft_small/`) for `fmpz` / `fmpz_poly`.

### Wave 4 — Wasm-SFI Sandboxed Untrusted CAS Solvers (`Flint/Wasm/`)
- Freestanding `wasm32-unknown-unknown` C++20 solver suite (`0` WASI, iterative worklists for `OrderAcyclic`, `BinaryProv` kernel `.wasm → WModule` provenance, TOCTOU-free C0 host wrapper):
  1. Sparse multivariate **Gröbner / F4** cofactor generator (`ℤ[x]`, `ℚ[x]`, `𝔽ₚ[x]`, `ℤ/2^w[x]`).
  2. **Cantor–Zassenhaus + Hensel + Zassenhaus** factorization & Rabin certificate emitter.
  3. **SOS / SDP + rational Cholesky** Positivstellensatz witness synthesizer & **LLL** reduction emitter.

### Wave 5 — FLINT 3 Generic Rings (`gr`), Antic (`nf`), and Calcium (`qqbar`, `ca`)
- **PR 5.1 (`Flint/Src/Gr.lean` — `src/gr/`, `src/gr_poly/`, `src/gr_series/`, `src/gr_mat/`):** FLINT 3 generic ring architecture (`gr_ctx_t`, `GR_SUCCESS/DOMAIN/UNABLE`, `truth_t`) using C++0 template monomorphization for hot rings and `FnPtrLower` (+ **E5** stratified `ModuleSccOk`) for runtime-polymorphic towers.
- **PR 5.2 (`Flint/Src/Qqbar.lean` — `src/qqbar/`):** Exact algebraic numbers `qqbar_t = (poly, enclosure)` with verified root isolation (Sturm–Habicht + Arb Krawczyk/Rouché), resultant arithmetic, and decidable `=` / `<` on $\overline{\mathbb{Q}}$.
- **PR 5.3 (`Flint/Src/Ca.lean` — `src/ca/`, `src/ca_ext/`, `src/ca_field/`):** Exact real/complex numbers `ca_t` in dynamic extension fields $\mathbb{Q}(a_1, \dots, a_n)$: Wasm-SFI untrusted Calcium relation-discovery/simplifier paired with a verified C0 algebraic-ideal + Arb-enclosure checker.

### Wave 6 — Lean 4 Tactics & `CheckCoreExt` / `Sundance` Integration (`tier1/CasTactic/`)
- `flint_nmod`, `flint_poly`, `flint_gcd`, `flint_factor`, `flint_ring` tactics backed by `runExec` (`.auto` native `byteSem` JIT, `.interpOnly`, `.kernelOnly`).
- `arb_bound` / `arb_interval` tactic for automatic verified real & transcendental inequalities (CoqInterval capability at native machine speed).
- `calcium_decide` tactic for exact algebraic and symbolic real/complex identities & inequalities.
- `CheckCoreExt` sub-checker opcode (`0x008x`) bridging `Sundance` nonlinear `NRA`/`NIA`/`ZMod` obligations into the verified CAS checkers.
