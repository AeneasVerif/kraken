# LeanKernel Stage T0 + T1 + T2 Swapped-Toolchain Report

- Smoke gate (`build_swapped_toolchain.sh --mode smoke`): **PASS** (22.05s)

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
| `T0-8_corner_nat_zero_bignat_nonground_multilimb` | PASS | swap rc=0 hits=2 (1.85s); shadow matches=2 (2.12s) |
| `T0-10_workbuf_growth_70kb_gmp_import` | PASS | rc=0 hits=1 buf_grows=1 (2.06s) |

## Stage T1 — Positive Replay & Differential Matrix (`CoreVM`)

| Case | Mode | Fresh | Time (s) | `add_decl` | `hook_hits` | `hook_rejects` | `shadow_matches` | Notes |
| --- | --- | --- | --- | --- | --- | --- | --- | --- |
| `T1-1_shadow_differential_T1TrigShadow` | `shadow` | `False` | 2.078 | 2 | 0 | 0 | 1 |  |
| `T1-1b_shadow_LkS1HookTest` | `shadow` | `False` | 6.699 | 104 | 0 | 0 | 3 | LeanQbeTest.T.LkS1HookTest (structural lk_ro_expr_eq + is_def_eq) |
| `T1-2_FromRB64_LkS1HookTest` | `swap` | `False` | 4.884 | 104 | 3 | 0 | 0 | baseline 5.621s (1.15x) |
| `T1-3_Init_Prelude` | `swap` | `True` | 1.554 | 2005 | 0 | 0 | 0 | Init.Prelude |
| `T1-4_Init_Data_Nat_Basic` | `swap` | `False` | 1.582 | 479 | 0 | 0 | 0 | Init.Data.Nat.Basic |
| `T1-5_Std_Data_HashMap_Basic` | `swap` | `False` | 1.615 | 90 | 0 | 0 | 0 | Std.Data.HashMap.Basic |
| `T1-6_Lean_Data_Name` | `swap` | `False` | 1.787 | 67 | 0 | 0 | 0 | Lean.Data.Name |
| `T1-7_LeanQbe_Accel_Lqb0` | `swap` | `False` | 1.724 | 219 | 0 | 0 | 0 | LeanQbe.T.Examples.LeanKernel.Accel.Lqb0 |
| `T1-8_LeanQbe_Hook_Cert` | `swap` | `False` | 7.089 | 150 | 0 | 0 | 0 | LeanQbe.T.Examples.LeanKernel.Accel.Hook.Cert |

## Stage T2 — Mode-V Zero-SFI Native JIT & Proof-Gated `runSafeLqb0Wp`

| Check | Status | Detail |
| --- | --- | --- |
| `T2-1_wp_sorry_reject` | PASS | valid+oob wp_jit_hits=0 rejects=2; forged_oob rc=1 hits=0 rejects=1 |
| `T2-2_wp_custom_axiom_and_std3_pins_reject` | PASS | badAx wp_jit_hits=0 rejects=2; illTypedH rc=1 hits=0; WP_PINS_OK base=579 wp=585 (shadowed propext:False rejected) |
| `T2-3_wp_contradictory_lctx_false_elim_oob` | PASS | valid_stuck rc=0 wp_jit_hits=0 (no crash); forged_ok rc=1 wp_jit_hits=0 (rejected, no crash) |
| `T2-4_wp_forged_wrong_rhs_genuine_proof` | PASS | swap rc=1 wp_jit_hits=1; shadow rc=1 wp_shadow_matches=1 |
| `T2-5_wp_positive_progCopyXor_and_loop_shadow_parity` | PASS | swap rc=0 wp_jit_hits=3 cache_hits=1 wp_jit_us=1 (3.35s); shadow wp_shadow_matches=3 (3.36s); #assert_std3 OK |
| `T2-6_wp_live_compute_benchmark` | PASS | 1k: up=13.042s vm=2.584s (12831us) jit=2.677s (2us); 50k: up=TIMEOUT (>15s) vm=2.817s (19860us) jit=2.878s (97us, sub-ms); 10M: vm=4.932s (2390.7ms) jit=2.882s (19.2ms, 124.4x exec) |

### Stage T2 Live Compute Benchmark (`benchLoopMod` with Closed `<= std3` `CallSafeWithin` Proof)

| Workload | `LQB0` Ops | Upstream `leanchecker` | Stage T1 `CoreVM` (wall / `eval_ro`) | Stage T2 Mode-V JIT (wall / native exec) | Mode-V JIT vs CoreVM |
| --- | --- | --- | --- | --- | --- |
| `1k` (1,000 iters) | 6,008 | 13.042s | 2.584s / 12.831 ms | 2.677s / 0.002 ms (2 µs) | **6415.5x** |
| `50k` (50,000 iters) | 300,008 | TIMEOUT (>15s) | 2.817s / 19.860 ms | 2.878s / 0.097 ms (97 µs) | **204.7x** |
| `10m` (10,000,000 iters) | 60,000,008 | infeasible (est. days) | 4.932s / 2390.715 ms | 2.882s / 19.218 ms (19218 µs) | **124.4x** |

> Note: `eval_ro` includes `lk_hook_eval_ro`'s fixed ~12 ms `EnvPinned` scan per call, so steady-state compute throughput is best measured at `10m` (where `EnvPinned` is <0.5% of `eval_ro`). Wall-clock times include full `leanchecker` `.olean` loading (~2.5–3.0 s).
