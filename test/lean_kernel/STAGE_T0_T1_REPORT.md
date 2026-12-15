# LeanKernel Stage T0 + T1 + T2 + T3 Swapped-Toolchain Report

- Smoke gate (`build_swapped_toolchain.sh --mode smoke`): **PASS** (17.46s)

## Stage T0 — Hostile Kernel Rejection Gate

| Check | Status | Detail |
| --- | --- | --- |
| `T0-1_sorry_std3_reject` | PASS | sorryAx rejected |
| `T0-2_fvar_false_reject` | PASS | open FVar False rejected |
| `T0-3_forged_bad_rfl_olean` | PASS | swap rc=1, shadow rc=1, paranoid rc=1 |
| `T0-4_forged_fuel0_out_of_fuel` | PASS | swap rc=1, hook_hits=0, rejects=1 |
| `T0-5_tampered_runSafeLqb0_env_pinned` | PASS | rc=1 (rejected), hook_hits=0, err_env_unpinned=1 (unconfounded valid smokeProg) |
| `T0-6_legacy_lqb0_magic_reject` | PASS | elab rc=1, swap_tc forged rc=1, hits=0, rejects=1 |
| `T0-9_forged_wrong_hook_rhs` | PASS | swap rc=1 hits=1; shadow rc=1 matches=1 |
| `T0-7_hostile_c_mpz_and_bad_hints` | PASS | 4 malformed LkMpz + def_bad_hints(3ULL) rejected |
| `T0-8_corner_nat_zero_bignat_nonground_multilimb` | PASS | swap rc=0 hits=2 (0.44s); shadow matches=2 (0.49s) |
| `T0-10_workbuf_growth_70kb_gmp_import` | PASS | rc=0 hits=1 buf_grows=1 (0.44s) |

## Stage T1 — Positive Replay & Differential Matrix (`CoreVM`)

| Case | Mode | Fresh | Time (s) | `add_decl` | `hook_hits` | `hook_rejects` | `shadow_matches` | Notes |
| --- | --- | --- | --- | --- | --- | --- | --- | --- |
| `T1-1_shadow_differential_T1TrigShadow` | `shadow` | `False` | 0.48 | 2 | 0 | 0 | 1 |  |
| `T1-1b_shadow_LkS1HookTest` | `shadow` | `False` | 3.594 | 106 | 0 | 0 | 3 | LeanQbeTest.T.LkS1HookTest (structural lk_ro_expr_eq + is_def_eq) |
| `T1-2_FromRB64_LkS1HookTest` | `swap` | `False` | 3.246 | 106 | 3 | 0 | 0 | baseline 3.592s (1.11x) |
| `T1-3_Init_Prelude` | `swap` | `True` | 0.297 | 2006 | 0 | 0 | 0 | Init.Prelude |
| `T1-4_Init_Data_Nat_Basic` | `swap` | `False` | 0.213 | 481 | 0 | 0 | 0 | Init.Data.Nat.Basic |
| `T1-5_Std_Data_HashMap_Basic` | `swap` | `False` | 0.212 | 90 | 0 | 0 | 0 | Std.Data.HashMap.Basic |
| `T1-6_Lean_Data_Name` | `swap` | `False` | 0.234 | 140 | 0 | 0 | 0 | Lean.Data.Name |
| `T1-7_LeanQbe_Accel_Lqb0` | `swap` | `False` | 0.44 | 219 | 0 | 0 | 0 | LeanQbe.T.Examples.LeanKernel.Accel.Lqb0 |
| `T1-8_LeanQbe_Hook_Cert` | `swap` | `False` | 3.465 | 150 | 0 | 0 | 0 | LeanQbe.T.Examples.LeanKernel.Accel.Hook.Cert |

## Stage T2 — Mode-V Zero-SFI Native JIT & Proof-Gated `runSafeLqb0Wp`

| Check | Status | Detail |
| --- | --- | --- |
| `T2-1_wp_sorry_reject` | PASS | valid+oob wp_jit_hits=0 rejects=2; forged_oob rc=1 hits=0 rejects=1 |
| `T2-2_wp_custom_axiom_and_std3_pins_reject` | PASS | badAx wp_jit_hits=0 rejects=2; illTypedH rc=1 hits=0; WP_PINS_OK base=582 wp=588 (shadowed propext:False rejected) |
| `T2-3_wp_contradictory_lctx_false_elim_oob` | PASS | valid_stuck rc=0 wp_jit_hits=0 (no crash); forged_ok rc=1 wp_jit_hits=0 (rejected, no crash) |
| `T2-4_wp_forged_wrong_rhs_genuine_proof` | PASS | swap rc=1 wp_jit_hits=1; shadow rc=1 wp_shadow_matches=1 |
| `T2-5_wp_positive_progCopyXor_and_loop_shadow_parity` | PASS | swap rc=0 wp_jit_hits=3 cache_hits=1 wp_jit_us=1 (1.70s); shadow wp_shadow_matches=3 (2.13s); #assert_std3 OK |
| `T2-6_wp_live_compute_benchmark` | PASS | 1k: up=11.936s vm=1.175s (8672us) jit=1.378s (2us); 50k: up=TIMEOUT (>15s) vm=1.092s (8545us) jit=1.251s (110us, sub-ms); 10M: vm=1.802s (668.6ms) jit=1.323s (19.1ms, 35.1x exec) |

### Stage T2 Live Compute Benchmark (`benchLoopMod` with Closed `<= std3` `CallSafeWithin` Proof)

| Workload | `LQB0` Ops | Upstream `leanchecker` | Stage T1 `CoreVM` (wall / `eval_ro`) | Stage T2 Mode-V JIT (wall / native exec) | Mode-V JIT vs CoreVM |
| --- | --- | --- | --- | --- | --- |
| `1k` (1,000 iters) | 6,008 | 11.936s | 1.175s / 8.672 ms | 1.378s / 0.002 ms (2 µs) | **4336.0x** |
| `50k` (50,000 iters) | 300,008 | TIMEOUT (>15s) | 1.092s / 8.545 ms | 1.251s / 0.110 ms (110 µs) | **77.7x** |
| `10m` (10,000,000 iters) | 60,000,008 | infeasible (est. days) | 1.802s / 668.554 ms | 1.323s / 19.051 ms (19051 µs) | **35.1x** |

> Note: `eval_ro` includes `lk_hook_eval_ro`'s fixed ~12 ms `EnvPinned` scan per call, so steady-state compute throughput is best measured at `10m` (where `EnvPinned` is <0.5% of `eval_ro`). Wall-clock times include full `leanchecker` `.olean` loading (~2.5–3.0 s).

## Stage T3 — Full Verified LeanQbe ELF64 Kernel (`full-shadow` + `full-swap`, Zero `PrintC`)

- Total declarations verified across real `Init` + `Std` + `Lean` + `LeanQbe` libraries: **4,662 decls** (**5,058 `ConstantInfo`s**, **0 mismatches**, **0 live-object leaks**, **0 upstream `type_checker` calls** in `full-swap`).

| Case | Module | Fresh | Decls | `ConstantInfo`s | `full-shadow` (s) | `full-swap` (s) | Mismatches | Upstream TC Calls (`full-swap`) |
| --- | --- | --- | --- | --- | --- | --- | --- | --- |
| `T3-1_Init_Prelude` | `Init.Prelude` | `True` | 2,006 | 2,291 | 0.941 | 0.636 | 0 | 0 |
| `T3-2_Init_Data_Nat_Basic` | `Init.Data.Nat.Basic` | `False` | 481 | 481 | 0.387 | 0.313 | 0 | 0 |
| `T3-3_Init_Data_List_Basic` | `Init.Data.List.Basic` | `False` | 730 | 768 | 0.645 | 0.45 | 0 | 0 |
| `T3-4_Std_Data_HashMap_Basic` | `Std.Data.HashMap.Basic` | `False` | 90 | 94 | 0.249 | 0.23 | 0 | 0 |
| `T3-5_Lean_Data_Name` | `Lean.Data.Name` | `False` | 140 | 144 | 0.277 | 0.26 | 0 | 0 |
| `T3-6_Lean_Expr` | `Lean.Expr` | `False` | 846 | 886 | 0.591 | 0.5 | 0 | 0 |
| `T3-7a_LeanQbe_Accel_Lqb0` | `LeanQbe.T.Examples.LeanKernel.Accel.Lqb0` | `False` | 219 | 244 | 0.505 | 0.468 | 0 | 0 |
| `T3-7b_LeanQbe_Accel_Hook_Cert` | `LeanQbe.T.Examples.LeanKernel.Accel.Hook.Cert` | `False` | 150 | 150 | 10.491 | 7.938 | 0 | 0 |

### Stage T3-8 — Full Verified ELF64 Kernel + Mode-V Zero-SFI Native Execution (`--mode full-swap`)

- `T3-8_full_swap_mode_v_e2e`: **PASS** — hostile(sorry/badAx/illTypedH/falseCtx/wrongRhs/forgedQuot) ALL REJECTED (rc>0, exact ex_tag) + T2PositiveWp PASS + T3-8b CoreVM LkS1HookTest PASS (hits=3, 6.53s, up_tc=0, leaks=0); benchLoopMod full-swap: 1k=1.252s (2us), 50k=1.263s (121us), 10M=1.247s (17.074ms, 60M ops, up_tc=0)

### Stage T3-9 — Negative / Rejection Differential Parity (`full-shadow` + `full-swap`)

- `T3-9_negative_rejection_differential_parity`: **PASS** — 19/19 invalid/hostile decls rejected with 100% upstream parity & exact Kernel.Exception variant match (tags 0,1,2,3,4,5,6,9,10,11,12; up_tc=0, leaks=0 in full-swap)
