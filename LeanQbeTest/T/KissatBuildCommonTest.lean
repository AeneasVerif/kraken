/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import LeanQbe.T.Examples.Kissat.Src.InlPolicy
import LeanQbe.T.Examples.Kissat.Build.Common.CertParamCommon
import LeanQbe.T.FlatLemmas
import LeanQbeTest.T.KissatOracleSegs
import LeanQbe.T.Native.Std3Guard
meta import LeanQbeTest.T.KissatOracleSegs
meta import LeanQbeTest.T.Common.AxiomAudit
meta import LeanQbe.T.CopyWiden

/-!
# Leaf Guard & Axiom Audit for `Src.InlPolicy` and `Build.Common.CertParamCommon`

Verifies:
1. `Src.InlPolicy` parity guards (`418` live fns in `Src.Full.kissatFns`, `151` live PGO
   overrides, Step-13 `OPT-9` Arm B + Tier A/B + Wave-10 `PR-R55-1` / `PR-R69-3` budgets,
   `singleSiteMax = 0` on `kissatInlChunkPolicy`, and `<= std3` axioms).
2. `#print axioms` on every public theorem in `Build.Common.CertParamCommon` (`<= std3`,
   `0` unsafe, `0` legacy `Full*`/`PatchModule`/`Solver` imports in transitive closure).
-/

set_option autoImplicit false

section

namespace LeanQbeTest.T.KissatBuildCommonTest

open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Src.Full
open LeanQbe.T.Examples.Kissat.Src.InlPolicy
open LeanQbe.T.Examples.Kissat.Build.Common.CertParamCommon
open LeanQbeTest.T.KissatOracleSegs

-- `Src.InlPolicy` configuration & Step-13 OPT-9 Arm B + Tier A/B sanity guards
example : kissatModule.fns.length = 418 := by t_kernel_rfl
#guard kissatSegSpecs.length == 41
#guard (kissatSegSpecs.foldl (fun acc s => acc + s.2.2.length) 0) == 418
example : kissatPgoOverrides.length = 151 := rfl
example : kissatInlPolicy.leafMax = 75 := rfl
example : kissatInlPolicy.singleSiteMax = 0 := rfl
example : kissatInlPolicy.maxCallerSize = 2800 := rfl
example : kissatInlPolicy.maxCalleeCalls = 2 := rfl
example : kissatInlPolicy.maxCalleeLoops = some 1 := rfl
example : kissatInlPolicy.maxTotalDup = 1500 := rfl
example : kissatInlPolicy.requireLoopSite = false := rfl
example : kissatInlPolicy.maxCallerCalls = 24 := rfl
example : kissatInlPolicy.keepOutOfLine =
  [ "kissat_assign_unit", "kissat_assign_at_level", "kissat_tiers_init", "kissat_push_watch_slow"
  , "kissat_push_watch", "kissat_push_heap", "kissat_pop_heap", "kissat_bubble_down"
  , "kissat_set_watermark", "kissat_flush_delayed_slow", "kissat_flush_delayed_watches"
  , "kissat_propagate_ignore_hot", "kissat_reset_analyzed", "kitten_init"
  , "kitten_flip_literal", "kissat_forward_mark_removed_clause", "kissat_walk_break_value"
  , "kissat_walk_flip_literal", "kissat_next_lit", "f64u_msb64", "f64u_add_slow"
  , "f64u_round_pack", "kissat_bump_variable", "kissat_move_to_front", "kissat_analyze_reason"
  , "kissat_shrink_lower_literal", "kissat_propagate_watch_overflow", "f64u_add"
  , "kissat_sort_u32", "kissat_add_ticks", "kissat_rescale_scores_impl", "kissat_rescale_scores"
  , "kissat_decision_rate_init", "kissat_decision_rate_update", "kissat_update_smooth"
  , "kissat_scale_delta", "kissat_scale_delta_probe", "kissat_walk_fit_cbval" ] := rfl
example : kissatInlChunkPolicy.singleSiteMax = 0 := rfl
example : kissatInlChunkPolicy.maxTotalDup = 0 := rfl
example : kissatInlChunkPolicy.requireLoopSite = false := rfl

-- Step-13 Tier A, Tier B, OPT-9 Arm B, W3-X64-INLINE-GPR, and Wave-6 P3 spot checks
example : kissatPgoBudget "kissat_analyze_reason" = 0 := rfl
example : kissatPgoBudget "kissat_bump_variable" = 0 := rfl
example : kissatPgoBudget "kissat_move_to_front" = 0 := rfl
example : kissatPgoBudget "f64u_round_pack" = 0 := rfl
example : kissatPgoBudget "kissat_add_ticks" = 0 := rfl
example : kissatPgoBudget "kissat_propagate_watch_overflow" = 0 := rfl
example : kissatPgoBudget "kissat_sort_u32" = 0 := rfl
example : kissatPgoBudget "kissat_rescale_scores" = 0 := rfl
example : kissatPgoBudget "kissat_rescale_scores_impl" = 0 := rfl
example : kissatPgoBudget "kissat_decision_rate_init" = 0 := rfl
example : kissatPgoBudget "kissat_mark_added_literal" = 70 := rfl
example : kissatPgoBudget "kissat_bump_score_increment" = 25 := rfl
example : kissatPgoBudget "kissat_analyze" = 35 := rfl
example : kissatPgoBudget "kissat_sweep_schedule_inner" = 125 := rfl
example : kissatPgoBudget "kissat_minimize_mark" = 45 := rfl
example : kissatPgoBudget "kissat_shrink_lower_literal" = 0 := rfl
example : kissatPgoBudget "kissat_forward_scan_literal" = 260 := rfl
example : kissatPgoBudget "kissat_update_target_and_best_phases" = 95 := rfl
example : kissatPgoBudget "kissat_assign_unit" = 0 := rfl
example : kissatPgoBudget "kissat_tiers_init" = 0 := rfl
example : kissatPgoBudget "kitten_init" = 0 := rfl
example : kissatPgoBudget "kissat_next_lit" = 0 := rfl
example : kissatPgoBudget "f64u_add" = 0 := rfl
example : kissatPgoBudget "f64u_msb64" = 0 := rfl
example : kissatPgoBudget "kissat_reset_analyzed" = 0 := rfl
example : kissatPgoBudget "kissat_assign_at_level" = 0 := rfl
example : kissatPgoBudget "kissat_set_watermark" = 0 := rfl
example : kissatPgoBudget "kissat_forward_mark_removed_clause" = 0 := rfl
example : kissatPgoBudget "kissat_walk_break_value" = 0 := rfl
example : kissatPgoBudget "unlisted_cold_fn" = 15 := rfl

-- `Src.InlPolicy` public guard theorems
abbrev ax_inl_overrides_live := @kissatPgoOverrides_live
abbrev ax_inl_overrides_nodup := @kissatPgoOverrides_nodup
abbrev ax_inl_budget_eq := @kissatPgoBudget_eq_of_mem
abbrev ax_inl_ne_default_live := @kissatPgoBudget_ne_default_live
abbrev ax_inl_kool_live := @kissatInlPolicy_keepOutOfLine_live
abbrev ax_inl_kool_zero := @kissatInlPolicy_keepOutOfLine_zero
abbrev ax_inl_chunk_singleSite := @kissatInlChunkPolicy_singleSiteMax
abbrev ax_inl_chunk_maxDup := @kissatInlChunkPolicy_maxTotalDup
abbrev ax_inl_chunk_reqLoop := @kissatInlChunkPolicy_requireLoopSite
abbrev ax_inl_chunk_parity := @kissatInlChunkPolicy_parity

-- `Build.Common.CertParamCommon` public theorems (`FnSpec`-level & `EntryFnPack`)
abbrev ax_solve_fnspec := @solve_bytes_unsat_of_fnspec
abbrev ax_correct_fnspec := @unsat_correct_of_fnspec
abbrev ax_nv_fnspec := @unsat_nonvacuous_of_fnspec
abbrev ax_run_fnspec := @run_unsat_of_fnspec
abbrev ax_entry_pack_mono := @EntryFnPack.mono
abbrev ax_entry_pack_abi := @EntryFnPack.ofAbi
abbrev ax_entry_pack_compile := @EntryFnPack.ofCompile
abbrev ax_entry_pack_solve := @EntryFnPack.solve
abbrev ax_entry_pack_correct := @EntryFnPack.correct
abbrev ax_entry_pack_nv := @EntryFnPack.nv
abbrev ax_entry_pack_run := @EntryFnPack.run

-- `Build.Common.CertParamCommon` closed-host `LinkedCert` & `optInlinePolicy` theorems
abbrev ax_run_entry_cert := @run_unsat_entry_of_cert
abbrev ax_run_maxB_cert := @run_unsat_maxB_of_cert
abbrev ax_mod_fnspec_abi := @module_fnspec_of_abi
abbrev ax_mod_fnspec_compile := @module_fnspec_of_compile
abbrev ax_mod_fnspec_maxB_compile := @module_fnspec_of_compile_maxB
abbrev ax_solve_abi := @solve_bytes_unsat_of_abi
abbrev ax_correct_abi := @unsat_correct_of_abi
abbrev ax_nv_abi := @unsat_nonvacuous_of_abi
abbrev ax_run_abi := @run_unsat_of_abi
abbrev ax_solve_entry_abi := @solve_bytes_unsat_entry_of_abi
abbrev ax_nv_entry_abi := @unsat_nonvacuous_entry_of_abi
abbrev ax_run_entry_abi := @run_unsat_entry_of_abi
abbrev ax_solve_maxB_abi := @solve_bytes_unsat_maxB_of_abi
abbrev ax_nv_maxB_abi := @unsat_nonvacuous_maxB_of_abi
abbrev ax_run_maxB_abi := @run_unsat_maxB_of_abi
abbrev ax_solve_compile_maxB := @solve_bytes_unsat_of_compile_maxB
abbrev ax_nv_compile_maxB := @unsat_nonvacuous_of_compile_maxB
abbrev ax_run_compile_maxB := @run_unsat_of_compile_maxB

#assert_std3 ax_inl_overrides_live
#assert_std3 ax_inl_overrides_nodup
#assert_std3 ax_inl_budget_eq
#eval LeanQbeTest.T.Common.AxiomAudit.checkDeclsStd3 [
  ``ax_inl_ne_default_live, ``ax_inl_kool_live, ``ax_inl_kool_zero, ``ax_inl_chunk_singleSite,
  ``ax_inl_chunk_maxDup, ``ax_inl_chunk_reqLoop, ``ax_inl_chunk_parity, ``ax_solve_fnspec,
  ``ax_correct_fnspec, ``ax_nv_fnspec, ``ax_run_fnspec, ``ax_entry_pack_mono,
  ``ax_entry_pack_abi, ``ax_entry_pack_compile, ``ax_entry_pack_solve, ``ax_entry_pack_correct,
  ``ax_entry_pack_nv, ``ax_entry_pack_run, ``ax_run_entry_cert, ``ax_run_maxB_cert,
  ``ax_mod_fnspec_abi, ``ax_mod_fnspec_compile, ``ax_mod_fnspec_maxB_compile, ``ax_solve_abi,
  ``ax_correct_abi, ``ax_nv_abi, ``ax_run_abi, ``ax_solve_entry_abi, ``ax_nv_entry_abi,
  ``ax_run_entry_abi, ``ax_solve_maxB_abi, ``ax_nv_maxB_abi, ``ax_run_maxB_abi,
  ``ax_solve_compile_maxB, ``ax_nv_compile_maxB, ``ax_run_compile_maxB]

end LeanQbeTest.T.KissatBuildCommonTest
