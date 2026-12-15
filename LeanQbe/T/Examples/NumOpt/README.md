# Verified Numerical Optimization (`LeanQbe.T.Examples.NumOpt`)

Machine-checked **convex** (`BWEN` / Weighted Box-Asymmetric Elastic Net / LASSO / NNLS / Elitist
`L_{1,2}` / Group LASSO / Sparse-Group LASSO) and **exact combinatorial `ℓ₀`** (cardinality-capped,
exact-cardinality, regularization-path, and Best-`M` diverse Rashomon pool) solvers and *a
posteriori* Fenchel-duality certifiers compiled from dual-compiled C0++/C++17 headers to closed
host-free x86-64 `byteSem` `CodeImage`s via `LeanQbe.T` (`<= std3`, `0` Mathlib, `0` `sorry`).

---

## 1. Architecture & Directory Layout

Every verified specification, C0 kernel, weakest-precondition (WP) proof, compiled x86-64
realization, C++ sanitizer test, and reproducible benchmark harness lives under one co-located home:

```text
LeanQbe/T/Examples/NumOpt/
├── Hub.lean                  # Subsystem hub (`LeanQbe.T.Examples.NumOpt.Hub`, arch-free)
├── Claims.lean               # Arch-free presentation facade (`<= std3`, `0` ISA imports)
├── Interval/                 # Reusable IEEE-754 <-> Q directed-rounding & SIMD-f64 kit
│   ├── iv64.h                # Branchless outward-rounded f64 interval primitives (C0++/C++17)
│   ├── Float64Rat.lean       # Exact rational semantics of IEEE-754 binary64 bit patterns
│   ├── Float64ModelBridge*.lean  # RN-even / nextUp / nextDn / Higham dot-product error bounds
│   └── Iv64.lean, Iv64Norm.lean, VecF64LoopKit.lean
├── Spec/                     # Mathematical specifications (`Init`-only, `0` Mathlib, `<= std3`)
│   ├── RatKit.lean, Wire.lean, WireCsc.lean, WireShard.lean, MixedPrecCert.lean, RateGuard.lean
│   ├── ArchimedeanField.lean, ArchimedeanGrind.lean, ArchimedeanLifts.lean  # Q^p -> R^p lifts
│   ├── Convex/               # BwenDuality, BwenConvergence, DualGapTermination, GapSafeScreen,
│   │                         # Tier2BlockBase, Tier2BlockConvergence, Tier2DualGapTermination,
│   │                         # CoerciveSublevel
│   ├── L0/                   # L0BnbDuality, L0Completeness, L0CardDuality, L0CardCompleteness,
│   │                         # L0CardTreeBound, L0RscAndCoercive, L0Path, L0TopMPool,
│   │                         # L0El0psScreen, L0El0psTricks, L0ObbtSoundness, L0ParallelBnb
│   └── Spectral/             # SpectralCond (SPC1/SPC2), RashomonUq (RUQ1), VarProShift (SHF1)
├── Src/                      # Dual-compiled C0++/C++17 sources & elaborated IR (`0` tests here)
│   ├── HeaderElab.lean       # C0 header search dirs (`Interval/`, `Src/c0/`, `Src/Stage1Untrusted/c0/`)
│   ├── c0/                   # VERIFIED Stage-2 C0 headers ONLY:
│   │   ├── bwen_checker.h, bwen_csc_checker.h, bwen_dual_shard{,_avx512}.h,
│   │   ├── bwen_verified_solver.h, bwen_l0_verified_solver.h, bwen_l0_card_solver.h,
│   │   ├── bwen_l0_card_checker{,_avx512}.h, bwen_spectral_cond.h,
│   │   └── bwen_rashomon_uq_checker.h, bwen_varpro_shift_apply.h
│   ├── Convex/               # Checker, CscChecker, DualShard{,Avx512}, VerifiedSolver
│   ├── L0/                   # L0VerifiedSolver, L0CardSolver, L0CardChecker{,Avx512}
│   ├── Spectral/             # SpectralCond, RashomonUq, VarProShift
│   └── Stage1Untrusted/      # Explicitly isolated UNTRUSTED Stage-1 proposal kernels:
│       ├── c0/               # bwen_solver{,_accel,_f32}.h, bwen_f32_warmstart.h, bwen_csc.h,
│       │                     # bwen_l0_card_fast*.h, bwen_l0_card_par{,_verify}.h, bwen_shard.h,
│       │                     # bwen_mixed_prec.h, bwen_l0_bnb.h, bwen_l0_checker.h
│       └── Solver.lean, MixedPrecF32.lean, CscSolver.lean, L0CardFast{,F32}.lean
├── Proofs/                   # Modular C0 WP proofs (`Common`, `Tactics`, `PrimalResMath`)
│   ├── Convex/               # Checker/*, Solver/*, DualGap/*, Csc/*, DualShard{,Avx512}/*
│   ├── L0/                   # L0Solver/*, L0Card/*, L0CardChecker{,Avx512}/*
│   └── Spectral/             # SpectralCond/*, RashomonUq/*, VarProShift/*
├── Proc.lean + Proc/*.lean   # Arch-free `QbeUnit` / `NativeProc` bundles (Convex, Csc, DualGap,
│                             # Tier2, Coercive, DualShard{,Avx512}, L0, L0Card,
│                             # L0CardChecker{,Avx512}, SpectralCond, RashomonUq, VarProShift)
├── Amd64/                    # Closed host-free x86-64 `byteSem` realizations & Stage-1 images
│   ├── Claims.lean           # Unified universal `Eventually byteStep1` `Wp` x86-64 facade (12 imgs)
│   ├── Checker{,Img}.lean, Solver{,Img}.lean, DualGap.lean, Tier2Conv.lean, Coercive.lean
│   ├── CscChecker{,Img}.lean, DualShard{,Avx512}{,Img}.lean
│   ├── L0Solver{,Img}.lean, L0CardSolver{,Img}.lean, L0CardChecker{,Avx512}{,Img}.lean
│   ├── SpectralCond{,Img}.lean, RashomonUq{,Img}.lean, VarProShift{,Img}.lean
│   ├── Convex/, Csc/, DualShard*/, L0*/, L0Card*/, SpectralCond/, RashomonUq/, VarProShift/
│   └── Stage1/               # Pre-compiled untrusted Stage-1 W^X JIT images:
│                             # Stage1Img, Stage1Avx512Img, Stage1F32Img, Stage1CscImg,
│                             # Stage1L0CardImg, Stage1L0CardF32Img
├── test/                     # Standalone C++17 ASan + UBSan + -Werror test suite (18 targets)
│   ├── test_*.cpp            # Dense, CSC, DualShard (AVX2 & AVX-512), f32 warm-start, mixed-prec,
│   │                         # L0 BnB, L0Card fast/par/verified, L0C1 (AVX2 & AVX-512), SpectralCond,
│   │                         # RUQ1 checker, VarPro SHF1 applier, & EBIC/VarPro UQ
│   └── run_tests.sh          # One-command ASan+UBSan+-Werror test runner
└── bench/                    # Reproducible benchmarks (`0` multi-MB data blobs in git)
    ├── SPECTRAL_CATALOG.md   # 16-band EM spectral catalog & primary-source DOIs
    ├── bwen_rashomon_uq.h, bwen_varpro_shift.h  # Untrusted #10 EBIC/Boltzmann & opt-in #6 VarPro
    ├── fetch_spectral_datasets.py  # Offline Voigt synthetic-catalog benchmark generator -> `.cache/`
    ├── bench_bwen.cpp, bench_l0_card_288.cpp, bench_noisy_topm.cpp
    ├── generate_charts.py    # Zero-dependency SVG chart generator
    ├── reproduce_all.sh      # One-command test + benchmark + DualShard/L0C1 JIT verify runner
    └── gpu_vulkan/           # Archived standalone optional C/Vulkan prototype (outside Tier-1)
```

Thin Tier-1 W^X JIT entrypoints live in:
- [tier1/Tier1/Host/NumOptX64.lean](../../../../tier1/Tier1/Host/NumOptX64.lean) — unified static
  `@[native_realization]` shim for all 9 verified NumOpt x86-64 images (`bwenCheckerImg`,
  `bwenVerifiedSolverImg`, `bwenCscCheckerImg`, `bwenDualShardImg`, `bwenDualShardAvx512Img`,
  `bwenL0VerifiedSolverImg`, `bwenL0CardSolverImg`, `bwenL0CardCheckerImg`, and
  `bwenL0CardCheckerAvx512Img`).
- [tier1/Examples/NativeNumOpt.lean](../../../../tier1/Examples/NativeNumOpt.lean) — arch-free
  `.interp` tactics, zero-concurrency-axiom `DualShard` & `L0C1` `O(1)` kernel bridges, & showcase.
- [tier1/Examples/NativeNumOptX64.lean](../../../../tier1/Examples/NativeNumOptX64.lean) — unified
  x86-64 W^X JIT showcase (`17` attested theorems across Convex, `100×500` LASSO, adversarial
  warm-start rollback, 2-way multi-shard `bwenDualShardImg` with `0` concurrency axioms, `ℓ₀` BnB,
  `ℓ₀`-Card/Path/Rashomon, live `Stage1L0CardImg -> L0C1 -> bwenL0CardCheckerImg` attestation, and
  live multi-thread sharded parallel BnB `l0_card_par_l0c1_beers_law_attested` via `runExecBatch`
  with `0` concurrency axioms, plus hostile rejection/impossibility tests).
- [tier1/Bench/NumOpt/](../../../../tier1/Bench/NumOpt/) — `numopt_bench`, `numopt_live_bench`,
  `l0_card_bench`, and `bwen_ref.cpp` (including pre-compiled untrusted Stage-1 W^X images
  [Amd64/Stage1/Stage1Img.lean](Amd64/Stage1/Stage1Img.lean),
  [Amd64/Stage1/Stage1Avx512Img.lean](Amd64/Stage1/Stage1Avx512Img.lean),
  [Amd64/Stage1/Stage1F32Img.lean](Amd64/Stage1/Stage1F32Img.lean),
  [Amd64/Stage1/Stage1CscImg.lean](Amd64/Stage1/Stage1CscImg.lean),
  [Amd64/Stage1/Stage1L0CardImg.lean](Amd64/Stage1/Stage1L0CardImg.lean), and
  [Amd64/Stage1/Stage1L0CardF32Img.lean](Amd64/Stage1/Stage1L0CardF32Img.lean)).

### Two-Stage Verified Architecture

1. **Untrusted Stage-1 Proposals (`Src/Stage1Untrusted/`)**: Aggressive heuristics — Celer working
   sets, Anderson acceleration, persistent Gram matrices, sparse CSC, sharded multi-thread
   execution, mixed-precision `f32`/`bf16`, and AVX2/FMA Branch-and-Bound with strong branching and
   LRU Gram caching — produce candidate primal/dual vectors or top-`M` warm pools. Any bug or
   adversarial corruption in Stage 1 cannot compromise soundness.
2. **Verified Stage-2 Checkers & Safeguarded Solvers (`Src/c0/`, `Proofs/`, `Amd64/`)**: Every
   certified exit (`rc = 1`) is backed by outward-rounded IEEE-754 interval arithmetic (`iv64.h`),
   a kernel-verified WP proof, and a closed x86-64 `CodeImage` realization (`byteSem`, `abiClean`,
   `<= std3`). When a warm-start proposal is poisoned (`NaN`, `±1e200`, or box-infeasible),
   `bwen_verified_solver.h` rolls back cleanly via its monotone `P_hi <= P_lo` safeguard.

---

## 2. Verified Theorem Inventory

All `650` registered Tier-0 & Amd64 headline theorems are machine-checked under `<= std3`
(`propext`, `Classical.choice`, `Quot.sound`), with `0` Mathlib dependencies and `0` `sorry`, and
are listed in [scripts/headlines.d/numopt.txt](../../../../scripts/headlines.d/numopt.txt).

| Domain | Key Modules | Headline Guarantees |
|---|---|---|
| **Unified Universal `Eventually byteStep1` `Wp` Facades** | [Claims.lean](Claims.lean), [Amd64/Claims.lean](Amd64/Claims.lean) | Unified arch-free & closed x86-64 presentation facades exposing both `img.Spec byteSem` and unfolded **`Eventually (byteStep1 img baseAddr)`** total-correctness `Wp` theorems over EVERY `[ArchimedeanField R]` across all `12` verified x86-64 `CodeImage`s (`solver_wp_*`, `l0_wp_*`, `l0_card_wp_*`, `checker_wp_*`, `csc_checker_wp_*`, `dual_shard{,_avx512}_*`, `l0c1_checker{,_avx512}_*`, `spectral_{apply,cond}_*`, `rashomon_uq_*`, `varpro_shift_*`). |
| **IEEE-754 ↔ ℚ Interval Kit** | [Interval/Float64Rat.lean](Interval/Float64Rat.lean), [Interval/Float64ModelBridge.lean](Interval/Float64ModelBridge.lean), [Interval/Iv64.lean](Interval/Iv64.lean), [Interval/Iv64Norm.lean](Interval/Iv64Norm.lean) | Exact `f64ValRat`, sound `nextUp`/`nextDn` directed rounding, Higham `ν/(1-2ν)` dot/norm interval enclosure, vectorized 256-bit `v4f64` & 512-bit `v8f64` loop kits. |
| **Dense Convex Checker & Solver (`BWN1`)** | [Proc/Convex.lean](Proc/Convex.lean), [Amd64/Checker.lean](Amd64/Checker.lean), [Amd64/Solver.lean](Amd64/Solver.lean) | `bwen_checker_duality_sound`, `bwen_vsolv_duality_sound_arena`, `bwen_vsolv_code_convergence_arena` (`ρ_min > 0` geometric rate), `bwen_vsolv_rho0_convergence_arena` (`O(1/K)` reciprocal rate), certified Gap-Safe `screen[0..p)` soundness over `[ArchimedeanField R]`, closed x86-64 `bwenCheckerReal` (`39` fns) & `bwenVerifiedSolverReal` (`58` fns). |
| **Dual-Gap Finite Termination (Tier-1 & Tier-2)** | [Spec/Convex/DualGapTermination.lean](Spec/Convex/DualGapTermination.lean), [Spec/Convex/Tier2DualGapTermination.lean](Spec/Convex/Tier2DualGapTermination.lean), [Proc/DualGap.lean](Proc/DualGap.lean), [Proc/Tier2.lean](Proc/Tier2.lean), [Amd64/DualGap.lean](Amd64/DualGap.lean), [Amd64/Tier2Conv.lean](Amd64/Tier2Conv.lean) | `bwenVerifiedSolverX64_total_certified_archimedean` (Tier-1 `BWEN`) & `bwenVerifiedSolverX64_tier2_total_certified_archimedean` (Tier-2 `ELITIST_L12` / `GROUP_SGL` / heterogeneous mixes): `hRun`-free guaranteed halting + `obs.rc = 1#64` + sharp primal distance `ρ_min * ‖βOut - β*‖₂² ≤ 2 * tol`. |
| **Unconstrained / Coercive Sublevel Convergence** | [Spec/Convex/CoerciveSublevel.lean](Spec/Convex/CoerciveSublevel.lean), [Proc/Coercive.lean](Proc/Coercive.lean), [Amd64/Coercive.lean](Amd64/Coercive.lean) | Automatic `BoxFeas β*` and coercive sublevel discharge for wide-box and literal `[-∞, +∞]^p` Elastic Net and LASSO (`bwenVerifiedSolverX64_coercive_*`, `solver_coercive_{enet,lasso}_wp_archimedean`). |
| **1-Pass Fused & Multi-Core Sharded Checkers (`bwenDualShardImg`, `bwenDualShardAvx512Img`)** | [Proc/DualShard.lean](Proc/DualShard.lean), [Proc/DualShardAvx512.lean](Proc/DualShardAvx512.lean), [Amd64/DualShard.lean](Amd64/DualShard.lean), [Amd64/DualShardAvx512.lean](Amd64/DualShardAvx512.lean) | 1-pass fused 4-col AVX2 (`44` fns, `3` exports) & EVEX-512 `v8f64` (`48` fns, 32 doubles/iter) single-call and `T`-shard `WireShard` worker + reducer checkers (`bwen_dual_shard{,_avx512}_reduce_sound`, `0` concurrency axioms). |
| **Sparse CSC (`BWN2`) & Mixed Precision (`BWF1` `f32`)** | [Proc/Csc.lean](Proc/Csc.lean), [Amd64/CscChecker.lean](Amd64/CscChecker.lean), [Spec/WireShard.lean](Spec/WireShard.lean), [Spec/MixedPrecCert.lean](Spec/MixedPrecCert.lean) | `bwen_csc_checker_duality_sound`, `bwenCscCheckerX64_duality_sound` (`33` fns), exact `fcvt_s_to_d_exact` (`vcvtps2pd` `f32 → f64` powering `Stage1F32Img` & `Stage1L0CardF32Img`), sharded and mixed-precision weak duality. |
| **Exact `ℓ₀` BnB Solver & `CR-2` Relaxed Completeness** | [Spec/L0/L0BnbDuality.lean](Spec/L0/L0BnbDuality.lean), [Spec/L0/L0Completeness.lean](Spec/L0/L0Completeness.lean), [Spec/L0/L0RscAndCoercive.lean](Spec/L0/L0RscAndCoercive.lean), [Proc/L0.lean](Proc/L0.lean), [Amd64/L0Solver.lean](Amd64/L0Solver.lean) | `55`-fn `bwenL0VerifiedSolverImg` (`leaf_iters ≤ 2³²`): `bwenL0VerifiedSolverX64_wp_global_opt_archimedean` across `ρ > 0`, `ρ = 0` finite-box `O(1/K)`, and `ρ = 0` Pure BSS RSC `O(log(1/tol))`, plus coercive unbounded `[-∞, +∞]^p` (`bwenL0VerifiedSolverX64_wp_coercive_unbounded_archimedean`). |
| **Exact `ℓ₀`-Card / Path / Rashomon & `CR-1`/`CR-3` (`p ≤ 16,384` & Pure BSS `ρ = 0`)** | [Spec/L0/L0CardDuality.lean](Spec/L0/L0CardDuality.lean), [Spec/L0/L0CardTreeBound.lean](Spec/L0/L0CardTreeBound.lean), [Spec/L0/L0Path.lean](Spec/L0/L0Path.lean), [Spec/L0/L0TopMPool.lean](Spec/L0/L0TopMPool.lean), [Proc/L0Card.lean](Proc/L0Card.lean), [Amd64/L0CardSolver.lean](Amd64/L0CardSolver.lean) | `55`-fn `bwenL0CardSolverImg` (`p ≤ 16,384`, `leaf_iters ≤ 2³²`): polynomial `2·binomSum(p,K)-1` & root-screened `p_surv` BnB termination (`CR-1`), `CR-3` relaxed completeness & Pure BSS `ρ = 0` RSC (`bwenL0CardSolverX64_wp_global_opt_archimedean`, `bwenL0CardSolverX64_wp_unbounded_rsc_pure_bss_archimedean`), path (`q = 1..Q`), and Top-`M` Rashomon optimality. |
| **Batched `B_tile = 16` `EL0PS-1+2+4` + `#4` Nonneg OBBT + Sharded Parallel BnB `L0C1` Checkers** | [Spec/L0/L0El0psScreen.lean](Spec/L0/L0El0psScreen.lean), [Spec/L0/L0El0psTricks.lean](Spec/L0/L0El0psTricks.lean), [Spec/L0/L0ObbtSoundness.lean](Spec/L0/L0ObbtSoundness.lean), [Spec/L0/L0ParallelBnb.lean](Spec/L0/L0ParallelBnb.lean), [Proofs/L0/L0CardChecker/ParBridge.lean](Proofs/L0/L0CardChecker/ParBridge.lean), [Proc/L0CardChecker.lean](Proc/L0CardChecker.lean), [Amd64/L0CardChecker.lean](Amd64/L0CardChecker.lean), [Amd64/L0CardCheckerAvx512.lean](Amd64/L0CardCheckerAvx512.lean) | `38` `EL0PS-1..4` + `21` Nonnegative OBBT (`BoxSublevelRefines`) + `25` Tier-0 Parallel BnB (`L0ParallelBnb`) soundness theorems + closed AVX2 (`48` fns) & EVEX-512 (`50` fns) 1-pass `B_tile = 16` sharded `L0C1` checkers (`L0C1_FLAG_SHARD_DEFER`, `L0C1_FLAG_SHARD_INIT`, verbatim `OP_FRONTIER_DEFER` tag `16`) with zero-concurrency-axiom parallel frontier-forest & recursive straggler re-split DAG `Eventually (byteStep1 ...)` `Wp` theorems (`bwenL0CardChecker{,Avx512}X64_frontier_forest_wp_archimedean`, `bwenL0CardChecker{,Avx512}X64_resplit_dag_sound`) over `[ArchimedeanField R]`. |
| **Opt-In Verified Spectral Conditioning (`SPC1`/`SPC2`), `RUQ1` UQ, & `SHF1` VarPro** | [Spec/Spectral/SpectralCond.lean](Spec/Spectral/SpectralCond.lean), [Spec/Spectral/RashomonUq.lean](Spec/Spectral/RashomonUq.lean), [Spec/Spectral/VarProShift.lean](Spec/Spectral/VarProShift.lean), [Amd64/SpectralCond.lean](Amd64/SpectralCond.lean), [Amd64/RashomonUq.lean](Amd64/RashomonUq.lean), [Amd64/VarProShift.lean](Amd64/VarProShift.lean) | Three standalone opt-in verified x86-64 `CodeImage`s (`0` edits to exact-data solvers/checkers): `bwenSpectralCondImg` (`40` fns, `SPC1`/`SPC2` banded Cholesky + AR(q) + weighted-OLS filter with E2E `DualShard`/`L0C1` chaining), `bwenRashomonUqImg` (`24` fns, `RUQ1` pure-C0 `iv_ln`/`iv_exp_neg` `EBIC_γ` + Boltzmann PIPs + global Rashomon tail mass over `[OrderedExpLogField R]`), and `bwenVarProShiftImg` (`21` fns, `SHF1` 1D wavelength-shift applier with affine reproduction, linear nonnegativity, & E2E chaining). |
| **`ℚ^p → R^p` Archimedean Density & Primal Distance** | [Spec/ArchimedeanField.lean](Spec/ArchimedeanField.lean), [Spec/ArchimedeanLifts.lean](Spec/ArchimedeanLifts.lean) | Lifts `BwenProblem`, `UnifiedProb`, `L0BwenProb`, `CardFeas`, `MinEffectFeas`, `L0C1Feas`, and Top-`M` Rashomon certificates from `ℚ^p` to **any** `[ArchimedeanField R]` (e.g. `ℝ`, `CReal`, `ℚ`), plus sharp `ρ_min * ‖βOut - β*‖₂² ≤ 2 * tol` primal-distance bounds. |
| **Tier-1 Attested W^X JIT Showcase (`0` Concurrency Axioms)** | [tier1/Examples/NativeNumOptX64.lean](../../../../tier1/Examples/NativeNumOptX64.lean) | `17` concrete attested x86-64 theorems (`<= std3 + _native_obs`), including 2-way parallel multi-shard `bwen_lasso_multishard_2way_certified` (`0` concurrency axioms), live `Stage1L0CardImg -> L0C1 -> bwenL0CardCheckerImg` `l0_card_l0c1_checker_beers_law_attested`, and live concurrent multi-thread parallel BnB frontier-forest `l0_card_par_l0c1_beers_law_attested` (`runExecBatch`, `1 + 2 = 3 _native_obs`, `0` concurrency axioms), plus hostile rejection & non-vacuity impossibility theorems (`0` obs axioms). |

---

## 3. Trust Boundary & Explicit Non-Claims

1. **Tier-0 Proof Trust Base (`<= std3`)**: Lean 4 kernel + `LeanQbe.T` QBE/Kraken x86-64 `byteSem`
   semantics (`LeanQbe/T/Amd64/`). Zero `sorry`, zero `axiom`, zero `native_decide`, zero
   `@[extern]`/`@[implemented_by]` in Tier-0 or NumOpt Tier-1 code (the legacy Vulkan FFI carveout
   has been completely removed from `J1_ALLOWED_ATTR_EXACT`).
2. **Tier-1 Attested Execution (`<= std3 + _native_obs`)**: When running compiled images on host
   x86-64 via `LeanQbe.Attest.runExec`, soundness additionally relies on the host CPU faithful
   execution of the pinned `CodeImage` bytes under the System V AMD64 ABI (`_native_obs` axiom).
3. **Explicit Non-Claims**:
   - **Untrusted Stage-1 headers (`Src/Stage1Untrusted/`)** (`bwen_solver.h`, `bwen_csc.h`,
     `bwen_l0_card_fast.h`, `bwen_shard.h`, `bwen_mixed_prec.h`, `bwen_l0_bnb.h`, `bwen_l0_checker.h`)
     are **not** formally proved in Lean (except C0 IR elaboration/`fns_wf` for `Solver`, `CscSolver`,
     and `L0CardFast` used by benchmark drivers). Any output from Stage 1 is untrusted until
     checked by a verified Stage-2 `CodeImage`.
   - **Benchmarks (`bench/`) and optional Vulkan prototype (`bench/gpu_vulkan/`)** are empirical
     drivers and archived C/Vulkan code outside the Lean TCB and outside Tier-1.
   - **Host floating-point environment**: `iv64.h` assumes IEEE-754 binary64 round-to-nearest-even
     (default MXCSR/FPCR mode, no flush-to-zero / denormals-are-zero) and no `-ffast-math`.
   - **`Amd64/` `CodeImage` Axiom-Audit Guardrail**: Every `Amd64/*` realization is checked at
     compile time via `#assert_std3` under `--wfail`. Do **not** invoke offline `audit_axioms` on
     raw `Amd64` `CodeImage` realizations (`bwen*Real`, `bwen*X64_spec`), as `collectAxioms` walks
     large compiled machine-code proof terms (`> 45 min`); run `audit_axioms --strict-std3` on the
     `Spec`, `Interval`, and `Proc` headlines instead.

---

## 4. Build, Audit, Test, & Reproduce Commands

### Root Lean Build (`--wfail`)
```bash
# Build the arch-free NumOpt hub and unified x86-64 presentation facade (all 12 verified CodeImages)
unset LAKE_CACHE_DIR
bash scripts/build_bounded.sh --stop-beam -j 4 -m 24G --wfail -- \
  LeanQbe.T.Examples.NumOpt.Hub \
  LeanQbe.T.Examples.NumOpt.Claims \
  LeanQbe.T.Examples.NumOpt.Amd64.Claims
```

### Tier-1 W^X JIT Showcase & Benchmark Build
```bash
(cd tier1 && lake build --wfail \
  Tier1HostNumOptX64 Examples.NativeNumOpt Examples.NativeNumOptX64 \
  numopt_bench l0_card_bench)
```

### Axiom Audit & Static Firewall Gates
```bash
# Strict firewall, hub sync, and README/headlines consistency
python3 -B scripts/sync_hubs.py --strict --check
python3 -B scripts/check_firewall.py --root . --require-isa --data-proof --purity-ref --modsys
python3 -B scripts/check_readme_claims.py --verify-headlines

# Root Tier-0 axiom audit on Spec / Interval / Proc headlines (safe: excludes raw Amd64 CodeImages)
{ echo 'GROUP numopt_tier0 STD3'; grep -vE 'NumOpt\.Amd64\.|Amd64\.AsmV2\.' scripts/headlines.d/numopt.txt; } > /tmp/numopt_tier0_headlines.txt
timeout 180s lake env .lake/build/bin/audit_axioms --strict-std3 /tmp/numopt_tier0_headlines.txt

# Tier-1 attested x86-64 axiom audit (`<= std3 + _native_obs`)
(cd tier1 && grep -E '^(GROUP|Examples\.NativeNumOptX64)' \
  ../scripts/headlines.d/tier1/tier1_host_x64.txt > /tmp/numopt_tier1_headlines.txt && \
  timeout 180s lake env ../.lake/build/bin/audit_axioms --allow-attest-obs /tmp/numopt_tier1_headlines.txt)
```

### C++17 ASan + UBSan + `-Werror` Unit Tests
```bash
bash LeanQbe/T/Examples/NumOpt/test/run_tests.sh
```

### Reproducible Benchmarks & SVG Charts
```bash
# Quick end-to-end smoke (< 1 min; offline Voigt synthetic-catalog generator + Stage-2 DualShard & L0C1 JIT verification)
bash LeanQbe/T/Examples/NumOpt/bench/reproduce_all.sh --quick

# Full multi-band synthetic catalog mirror + C++ benchmarks + W^X JIT verification + SVG charts
bash LeanQbe/T/Examples/NumOpt/bench/reproduce_all.sh --full
```

### DevRez Genoa (`8994f3810`) & `EL0PS-1+2+4` (`cb57f4e1d`) Highlights

- **Live EVEX-512 Silicon Parity:** All `13` verified LeanQbe EVEX-512 `zmm` opcodes passed
  **`92/92` bit-exact lanes** against both `<math.h> fma()` and Intel XED `ByteSem` on DevRez
  AMD EPYC 9B14 (`192`-core Genoa); `bwenStage1Avx512Img` beat GCC 15.2 `-O3 -march=x86-64-v4` on
  full real `gisette` (`6k×4955`, `227 MB`: `2,206.2 ms vs 2,295.3 ms`, `1.040×`), and
  `bwenL0CardChecker{,Avx512}Img` ran **`1.03×–1.16×` faster than GCC 15.2 `-v4`** on `9/9` `L0C1`
  proof trees.
- **Convex & Exact `ℓ₀` Wins:** On the `65`-dataset convex portfolio (`65/65` Stage-2 certified),
  `ours` beat `adelie` (`4.87×`), `celer` (`5.06×`), `skglm` (`6.51×`), `HiGHS QP` (`521×`), and
  `OSQP` (`624×`), and was the **only solver to converge & certify** on full `E2006-tfidf`
  (`16.1k×150.3k`, `20M` nnz) at `r = 0.01` (`24.97 s`) and `path50`. Across `182` `ℓ₀` tasks,
  `bwen_l0_fast` reached `Δ_primal ≤ 1%` on `100.0%` (`33.6%` certified `≤ 1e-4` vs `0.0%` for all
  5 upstream solvers). Adding verified `EL0PS-1+2+4` (`cb57f4e1d`) collapsed open hard-task gaps
  **`15.7×`** (`253.1% → 16.1%`, `359×` on `gisette`), cut Frontier BnB nodes **`-19.2%`**, and
  shrank `L0C1` proof trees **`-38.0%`** (up to `4.48×` faster on `FPbase M=10 CD`).
- **Provenance Caveats:** (a) Genoa `s3a_jit_stage1` `f32` `1.12×–2.93×` used the `m = 1`
  non-`PROPOSAL_ONLY` comparator (real production `f32` win is `1.38×` hybrid `f32 → f64` on
  out-of-L3 `> 512 MB` matrices); (b) Genoa dense `C1..C6` ran raw `tol = 1e-10` (below the
  float64 Rump floor on `C4`/`C5`, diagnosed & fixed by `C-T2` `eff_tol`, with `L15_sgl_overlap`
  uncertified at raw `1e-10` under the iter cap); (c) 8-wide EVEX-512 vs 4-wide AVX2 exhibits
  expected `1`-ULP (`~1e-16`) horizontal FMA-tree differences on `7` `DualShard` cases and `4/9`
  `L0C1` proof trees (all `cert = 1`); (d) `fetch_spectral_datasets.py` is an offline Voigt
  synthetic-catalog generator (primary empirical DOIs live in `bench/SPECTRAL_CATALOG.md`).

For full benchmark provenance tables, hardware PMU/NUMA scaling, and per-tier breakdowns, see
[docs/benchmark_provenance.md](../../../../docs/benchmark_provenance.md) and
[bench/SPECTRAL_CATALOG.md](bench/SPECTRAL_CATALOG.md).
