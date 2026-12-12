# LeanKernel Stage T0 + T1 Swapped-Toolchain Report

- Smoke gate (`build_swapped_toolchain.sh --mode smoke`): **PASS** (19.63s)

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
| `T0-8_corner_nat_zero_bignat_nonground_multilimb` | PASS | swap rc=0 hits=2 (1.84s); shadow matches=2 (1.83s) |
| `T0-10_workbuf_growth_70kb_gmp_import` | PASS | rc=0 hits=1 buf_grows=1 (1.84s) |

## Stage T1 — Positive Replay & Differential Matrix

| Case | Mode | Fresh | Time (s) | `add_decl` | `hook_hits` | `hook_rejects` | `shadow_matches` | Notes |
| --- | --- | --- | --- | --- | --- | --- | --- | --- |
| `T1-1_shadow_differential_T1TrigShadow` | `shadow` | `False` | 1.839 | 2 | 0 | 0 | 1 |  |
| `T1-1b_shadow_LkS1HookTest` | `shadow` | `False` | 6.169 | 104 | 0 | 0 | 3 | LeanQbeTest.T.LkS1HookTest (structural lk_ro_expr_eq + is_def_eq) |
| `T1-2_FromRB64_LkS1HookTest` | `swap` | `False` | 6.816 | 104 | 3 | 0 | 0 | baseline 7.007s (1.03x) |
| `T1-3_Init_Prelude` | `swap` | `True` | 1.88 | 2005 | 0 | 0 | 0 | Init.Prelude |
| `T1-4_Init_Data_Nat_Basic` | `swap` | `False` | 1.596 | 479 | 0 | 0 | 0 | Init.Data.Nat.Basic |
| `T1-5_Std_Data_HashMap_Basic` | `swap` | `False` | 1.349 | 90 | 0 | 0 | 0 | Std.Data.HashMap.Basic |
| `T1-6_Lean_Data_Name` | `swap` | `False` | 1.434 | 67 | 0 | 0 | 0 | Lean.Data.Name |
| `T1-7_LeanQbe_Accel_Lqb0` | `swap` | `False` | 1.564 | 240 | 0 | 0 | 0 | LeanQbe.T.Examples.LeanKernel.Accel.Lqb0 |
| `T1-8_LeanQbe_Hook_Cert` | `swap` | `False` | 12.857 | 86 | 0 | 0 | 0 | LeanQbe.T.Examples.LeanKernel.Accel.Hook.Cert |
