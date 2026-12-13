# LeanKernel Stage T0 + T1 + T2 Swapped-Toolchain Report

- Smoke gate (`build_swapped_toolchain.sh --mode smoke`): **PASS** (22.24s)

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
| `T0-8_corner_nat_zero_bignat_nonground_multilimb` | PASS | swap rc=0 hits=2 (1.91s); shadow matches=2 (1.88s) |
| `T0-10_workbuf_growth_70kb_gmp_import` | PASS | rc=0 hits=1 buf_grows=1 (1.89s) |

## Stage T1 — Positive Replay & Differential Matrix (`CoreVM`)

| Case | Mode | Fresh | Time (s) | `add_decl` | `hook_hits` | `hook_rejects` | `shadow_matches` | Notes |
| --- | --- | --- | --- | --- | --- | --- | --- | --- |
| `T1-1_shadow_differential_T1TrigShadow` | `shadow` | `False` | 1.998 | 2 | 0 | 0 | 1 |  |
| `T1-1b_shadow_LkS1HookTest` | `shadow` | `False` | 5.785 | 104 | 0 | 0 | 3 | LeanQbeTest.T.LkS1HookTest (structural lk_ro_expr_eq + is_def_eq) |
| `T1-2_FromRB64_LkS1HookTest` | `swap` | `False` | 4.817 | 104 | 3 | 0 | 0 | baseline 5.636s (1.17x) |
| `T1-3_Init_Prelude` | `swap` | `True` | 1.489 | 2005 | 0 | 0 | 0 | Init.Prelude |
| `T1-4_Init_Data_Nat_Basic` | `swap` | `False` | 1.332 | 479 | 0 | 0 | 0 | Init.Data.Nat.Basic |
| `T1-5_Std_Data_HashMap_Basic` | `swap` | `False` | 1.307 | 90 | 0 | 0 | 0 | Std.Data.HashMap.Basic |
| `T1-6_Lean_Data_Name` | `swap` | `False` | 1.561 | 67 | 0 | 0 | 0 | Lean.Data.Name |
| `T1-7_LeanQbe_Accel_Lqb0` | `swap` | `False` | 1.613 | 219 | 0 | 0 | 0 | LeanQbe.T.Examples.LeanKernel.Accel.Lqb0 |
| `T1-8_LeanQbe_Hook_Cert` | `swap` | `False` | 4.862 | 150 | 0 | 0 | 0 | LeanQbe.T.Examples.LeanKernel.Accel.Hook.Cert |

## Stage T2 — Mode-V Zero-SFI Native JIT & Proof-Gated `runSafeLqb0Wp`

| Check | Status | Detail |
| --- | --- | --- |
| `T2-1_wp_sorry_reject` | PASS | valid+oob wp_jit_hits=0 rejects=2; forged_oob rc=1 hits=0 rejects=1 |
| `T2-2_wp_custom_axiom_and_std3_pins_reject` | PASS | badAx wp_jit_hits=0 rejects=2; illTypedH rc=1 hits=0; WP_PINS_OK base=579 wp=585 (shadowed propext:False rejected) |
| `T2-3_wp_contradictory_lctx_false_elim_oob` | PASS | valid_stuck rc=0 wp_jit_hits=0 (no crash); forged_ok rc=1 wp_jit_hits=0 (rejected, no crash) |
| `T2-4_wp_forged_wrong_rhs_genuine_proof` | PASS | swap rc=1 wp_jit_hits=1; shadow rc=1 wp_shadow_matches=1 |
| `T2-5_wp_positive_progCopyXor_and_loop_shadow_parity` | PASS | swap rc=0 wp_jit_hits=3 cache_hits=1 wp_jit_us=1 (3.21s); shadow wp_shadow_matches=3 (3.31s); #assert_std3 OK |
| `T2-6_wp_live_compute_benchmark` | PASS | 1k: up=13.304s vm=2.469s (5930us) jit=2.54s (3us); 50k: up=TIMEOUT (>15s) vm=2.582s (9836us) jit=2.663s (133us, sub-ms); 10M: vm=3.686s (1070.7ms) jit=2.806s (17.2ms, 62.1x exec) |

### Stage T2 Live Compute Benchmark (`benchLoopMod` with Closed `<= std3` `CallSafeWithin` Proof)

| Workload | `LQB0` Ops | Upstream `leanchecker` | Stage T1 `CoreVM` (wall / `eval_ro`) | Stage T2 Mode-V JIT (wall / native exec) | Mode-V JIT vs CoreVM |
| --- | --- | --- | --- | --- | --- |
| `1k` (1,000 iters) | 6,008 | 13.304s | 2.469s / 5.930 ms | 2.54s / 0.003 ms (3 µs) | **1976.7x** |
| `50k` (50,000 iters) | 300,008 | TIMEOUT (>15s) | 2.582s / 9.836 ms | 2.663s / 0.133 ms (133 µs) | **74.0x** |
| `10m` (10,000,000 iters) | 60,000,008 | infeasible (est. days) | 3.686s / 1070.700 ms | 2.806s / 17.236 ms (17236 µs) | **62.1x** |

> Note: `eval_ro` includes `lk_hook_eval_ro`'s fixed ~12 ms `EnvPinned` scan per call, so steady-state compute throughput is best measured at `10m` (where `EnvPinned` is <0.5% of `eval_ro`). Wall-clock times include full `leanchecker` `.olean` loading (~2.5–3.0 s).
