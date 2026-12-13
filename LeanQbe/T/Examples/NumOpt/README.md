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
├── Interval/                 # Reusable IEEE-754 <-> Q directed-rounding & SIMD-f64 kit
│   ├── iv64.h                # Branchless outward-rounded f64 interval primitives (C0++/C++17)
│   ├── Float64Rat.lean       # Exact rational semantics of IEEE-754 binary64 bit patterns
│   ├── Float64ModelBridge*.lean  # RN-even / nextUp / nextDn / Higham dot-product error bounds
│   └── Iv64.lean, Iv64Norm.lean, VecF64LoopKit.lean
├── Spec/                     # Mathematical specifications (`Init`-only, `0` Mathlib, `<= std3`)
│   ├── RatKit.lean, Wire.lean, WireCsc.lean, WireShard.lean, MixedPrecCert.lean, RateGuard.lean
│   ├── ArchimedeanField.lean, ArchimedeanLifts.lean  # Q^p -> R^p lifts & sharp primal distance
│   ├── Convex/               # BwenDuality, BwenConvergence, DualGapTermination,
│   │                         # Tier2BlockBase, Tier2BlockConvergence, CoerciveSublevel
│   └── L0/                   # L0BnbDuality, L0Completeness, L0CardDuality, L0Path, L0TopMPool
├── Src/                      # Dual-compiled C0++/C++17 sources & elaborated IR (`0` tests here)
│   ├── HeaderElab.lean       # C0 header search dirs (`Interval/`, `Src/c0/`, `Src/Stage1Untrusted/c0/`)
│   ├── c0/                   # VERIFIED Stage-2 C0 headers ONLY:
│   │   ├── bwen_checker.h, bwen_csc_checker.h, bwen_verified_solver.h
│   │   └── bwen_l0_verified_solver.h, bwen_l0_card_solver.h
│   ├── Convex/               # Checker.lean, CscChecker.lean, VerifiedSolver.lean
│   ├── L0/                   # L0VerifiedSolver.lean, L0CardSolver.lean
│   └── Stage1Untrusted/      # Explicitly isolated UNTRUSTED Stage-1 proposal kernels:
│       ├── c0/               # bwen_solver{,_accel}.h, bwen_csc.h, bwen_l0_card_fast{,_accel}.h,
│       │                     # bwen_shard.h, bwen_mixed_prec.h, bwen_l0_bnb.h, bwen_l0_checker.h
│       └── Solver.lean, CscSolver.lean, L0CardFast.lean
├── Proofs/                   # Modular C0 WP proofs (`Common`, `Tactics`, `PrimalResMath`)
│   ├── Convex/               # Checker/*, Solver/*, DualGap/*, Csc/*
│   └── L0/                   # L0Solver/*, L0Card/*
├── Proc.lean + Proc/*.lean   # Arch-free `QbeUnit` / `NativeProc` bundles (Convex, Csc, DualGap,
│                             # Tier2, Coercive, L0, L0Card)
├── Amd64/                    # Closed host-free x86-64 `byteSem` realizations & Stage-1 images
│   ├── Checker{,Img}.lean, Solver{,Img}.lean, DualGap.lean, Tier2Conv.lean, Coercive.lean
│   ├── CscChecker{,Img}.lean, L0Solver{,Img}.lean, L0CardSolver{,Img}.lean
│   ├── Convex/, Csc/, L0/, L0Card/   # Coalesced cert & `AsmV2.ImageCheck` shards
│   └── Stage1/               # Pre-compiled untrusted Stage-1 W^X JIT images for benchmarks
├── test/                     # Standalone C++17 ASan + UBSan + -Werror test suite (8 targets)
│   ├── test_*.cpp            # Dense, CSC, shard, mixed-prec, L0 BnB, L0Card fast & verified
│   └── run_tests.sh          # One-command ASan+UBSan+-Werror test runner
└── bench/                    # Reproducible benchmarks (`0` multi-MB data blobs in git)
    ├── SPECTRAL_CATALOG.md   # 16-band EM spectral catalog & primary-source DOIs
    ├── fetch_spectral_datasets.py  # Deterministic fetcher/synthesizer into gitignored `.cache/`
    ├── bench_bwen.cpp, bench_l0_card_288.cpp, bench_noisy_topm.cpp
    ├── generate_charts.py    # Zero-dependency SVG chart generator
    ├── reproduce_all.sh      # One-command end-to-end test + benchmark + chart runner
    └── gpu_vulkan/           # Archived standalone optional C/Vulkan prototype (outside Tier-1)
```

Thin Tier-1 W^X JIT entrypoints live in:
- [tier1/Tier1/Host/NumOptX64.lean](../../../../tier1/Tier1/Host/NumOptX64.lean) — unified static
  `@[native_realization]` shim for all 5 verified NumOpt x86-64 images (imports lean `Tier1.Host`).
- [tier1/Examples/NativeNumOpt.lean](../../../../tier1/Examples/NativeNumOpt.lean) — arch-free
  `.interp` tactics & showcase.
- [tier1/Examples/NativeNumOptX64.lean](../../../../tier1/Examples/NativeNumOptX64.lean) — unified
  x86-64 W^X JIT showcase (`14` attested theorems across Convex, `100×500` LASSO, adversarial
  warm-start rollback, `ℓ₀` BnB, and `ℓ₀`-Card/Path/Rashomon, plus hostile rejection/impossibility
  tests).
- [tier1/Bench/NumOpt/](../../../../tier1/Bench/NumOpt/) — `numopt_bench`, `numopt_live_bench`,
  `l0_card_bench`, and `bwen_ref.cpp`.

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

All Tier-0 theorems are machine-checked under `<= std3` (`propext`, `Classical.choice`, `Quot.sound`),
with `0` Mathlib dependencies and `0` `sorry`, and are listed in
[scripts/headlines.d/numopt.txt](../../../../scripts/headlines.d/numopt.txt).

| Domain | Key Modules | Headline Guarantees |
|---|---|---|
| **IEEE-754 ↔ ℚ Interval Kit** | [Interval/Float64Rat.lean](Interval/Float64Rat.lean), [Interval/Float64ModelBridge.lean](Interval/Float64ModelBridge.lean), [Interval/Iv64.lean](Interval/Iv64.lean), [Interval/Iv64Norm.lean](Interval/Iv64Norm.lean) | Exact `f64ValRat`, sound `nextUp`/`nextDn` directed rounding, Higham `ν/(1-2ν)` dot/norm interval enclosure, vectorized 256-bit `f64` loop kit. |
| **Dense Convex Checker & Solver (`BWN1`)** | [Proc/Convex.lean](Proc/Convex.lean), [Amd64/Checker.lean](Amd64/Checker.lean), [Amd64/Solver.lean](Amd64/Solver.lean) | `bwen_checker_duality_sound`, `bwen_vsolv_duality_sound`, `bwen_vsolv_code_convergence_sound` (`ρ_min > 0` geometric rate), `bwen_vsolv_rho0_convergence_sound` (`O(1/K)` reciprocal rate), closed x86-64 `bwenCheckerReal` (`39` fns) & `bwenVerifiedSolverReal` (`55` fns). |
| **Dual-Gap Finite Termination** | [Spec/Convex/DualGapTermination.lean](Spec/Convex/DualGapTermination.lean), [Proc/DualGap.lean](Proc/DualGap.lean), [Amd64/DualGap.lean](Amd64/DualGap.lean) | `bwen_vsolv_dual_gap_termination_{sound,rho,box}` and `bwenVerifiedSolverX64_dual_gap_termination`: guarantees certified exit `obs.rc = 1#64` within an explicit finite iteration budget. |
| **Tier-2 Block Convergence (`Elitist` / `Group-SGL`)** | [Spec/Convex/Tier2BlockConvergence.lean](Spec/Convex/Tier2BlockConvergence.lean), [Proc/Tier2.lean](Proc/Tier2.lean), [Amd64/Tier2Conv.lean](Amd64/Tier2Conv.lean) | `perturbed_tier2_block_cycle_contraction`, `bwen_vsolv_tier2_block_convergence_sound`, `bwenVerifiedSolverX64_tier2_block_convergence` on the exact same `55`-fn `bwenVerifiedSolverImg`. |
| **Unconstrained / Coercive Sublevel Convergence** | [Spec/Convex/CoerciveSublevel.lean](Spec/Convex/CoerciveSublevel.lean), [Proc/Coercive.lean](Proc/Coercive.lean), [Amd64/Coercive.lean](Amd64/Coercive.lean) | Automatic `BoxFeas β*` and coercive sublevel discharge for wide-box and literal `[-∞, +∞]^p` Elastic Net and LASSO (`bwenVerifiedSolverX64_coercive_*`, `bwenVerifiedSolverX64_unbounded_cert_*`). |
| **Sparse CSC (`BWN2`), Sharded, & Mixed Precision** | [Proc/Csc.lean](Proc/Csc.lean), [Amd64/CscChecker.lean](Amd64/CscChecker.lean), [Spec/WireShard.lean](Spec/WireShard.lean), [Spec/MixedPrecCert.lean](Spec/MixedPrecCert.lean) | `bwen_csc_checker_duality_sound`, `bwenCscCheckerX64_duality_sound` (`33` fns), exact `fcvt_s_to_d_exact` (`f32 → f64`), sharded and mixed-precision weak duality. |
| **Exact `ℓ₀` BnB Solver** | [Spec/L0/L0BnbDuality.lean](Spec/L0/L0BnbDuality.lean), [Spec/L0/L0Completeness.lean](Spec/L0/L0Completeness.lean), [Proc/L0.lean](Proc/L0.lean), [Amd64/L0Solver.lean](Amd64/L0Solver.lean) | `l0_vsolv_global_opt_sound`, `l0_vsolv_global_opt_complete`, `bwenL0VerifiedSolverX64_global_opt_{sound,complete}` (`53` fns, certified global `ℓ₀` optimality + completeness). |
| **Exact `ℓ₀`-Card / Path / Best-`M` Rashomon** | [Spec/L0/L0CardDuality.lean](Spec/L0/L0CardDuality.lean), [Spec/L0/L0Path.lean](Spec/L0/L0Path.lean), [Spec/L0/L0TopMPool.lean](Spec/L0/L0TopMPool.lean), [Proc/L0Card.lean](Proc/L0Card.lean), [Amd64/L0CardSolver.lean](Amd64/L0CardSolver.lean) | `bwenL0CardSolverX64_global_opt_sound` (`‖β‖₀ ≤ K` / `= K`, including pure BSS `λ₀ = 0`), `bwenL0CardPathX64_sound` (`q = 1..Q` globally optimal + `tol`-monotone path), `bwenL0CardSolverX64_topm_rashomon_sound` (`52` fns, `2` exports, single-pass Best-`M` Rashomon optimality + completeness), plus Cluster-Max and min-effect theory. |
| **`ℚ^p → R^p` Archimedean Density & Primal Distance** | [Spec/ArchimedeanField.lean](Spec/ArchimedeanField.lean), [Spec/ArchimedeanLifts.lean](Spec/ArchimedeanLifts.lean) | Lifts `BwenProblem`, `UnifiedProb`, `L0BwenProb`, `CardFeas`, `MinEffectFeas`, and Top-`M` Rashomon certificates from `ℚ^p` to **any** `[ArchimedeanField R]` (e.g. `ℝ`), plus sharp `ρ_min * ‖βOut - β*‖₂² ≤ 2 * tol` primal-distance bounds (`29/29` `#assert_std3`). |
| **Tier-1 Attested W^X JIT Showcase** | [tier1/Examples/NativeNumOptX64.lean](../../../../tier1/Examples/NativeNumOptX64.lean) | `14` concrete attested x86-64 theorems (`<= std3 + 1 _native_obs`) + hostile rejection & non-vacuity impossibility theorems (`0` obs axioms). |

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
# Build the arch-free NumOpt hub and all verified x86-64 realizations
bash scripts/build_bounded.sh --stop-beam -j 8 -m 24G --wfail -- \
  LeanQbe.T.Examples.NumOpt.Hub \
  LeanQbe.T.Examples.NumOpt.Amd64.Checker \
  LeanQbe.T.Examples.NumOpt.Amd64.Solver \
  LeanQbe.T.Examples.NumOpt.Amd64.DualGap \
  LeanQbe.T.Examples.NumOpt.Amd64.Tier2Conv \
  LeanQbe.T.Examples.NumOpt.Amd64.Coercive \
  LeanQbe.T.Examples.NumOpt.Amd64.CscChecker \
  LeanQbe.T.Examples.NumOpt.Amd64.L0Solver \
  LeanQbe.T.Examples.NumOpt.Amd64.L0CardSolver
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
# Quick end-to-end smoke (< 1 min; uses offline deterministic Beer-Lambert synthesis into bench/.cache/)
bash LeanQbe/T/Examples/NumOpt/bench/reproduce_all.sh --quick

# Full multi-band spectral benchmark suite
bash LeanQbe/T/Examples/NumOpt/bench/reproduce_all.sh --full
```

For recorded benchmark headline tables (65-dataset convex suite, 288-task EM spectral `L0Card`
head-to-head, 270-instance multi-noise Rashomon ROC, and live LeanQbe W^X JIT vs `g++ -O3`), see
[docs/benchmark_provenance.md](../../../../docs/benchmark_provenance.md) and
[bench/SPECTRAL_CATALOG.md](bench/SPECTRAL_CATALOG.md).
