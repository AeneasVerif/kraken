/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Src.Backtrack
public import LeanQbe.T.Examples.Kissat.Spec.Heap
public import LeanQbe.T.Examples.Kissat.Spec.Backtrack
public import LeanQbe.T.Examples.Kissat.Proofs.Backtrack.Basic
public import LeanQbe.T.Examples.Kissat.Proofs.Backtrack.Deps
public import LeanQbe.T.Logic.CanonicalEnv
public import LeanQbe.T.Examples.Kissat.Proofs.Lib.SubsystemCert
public import LeanQbe.T.Examples.Kissat.Spec.Arena
public import LeanQbe.T.Examples.Kissat.Spec.Watch
public import LeanQbe.T.Examples.Kissat.Spec.Collect
public import LeanQbe.T.Examples.Kissat.Src.Collect
public import LeanQbe.T.Examples.Kissat.Proofs.Collect.Deps
public import LeanQbe.T.Examples.Kissat.Spec.Clause
public import LeanQbe.T.Examples.Kissat.Spec.Limits
public import LeanQbe.T.Examples.Kissat.Spec.Dense
public import LeanQbe.T.Examples.Kissat.Spec.Congruence
public import LeanQbe.T.Examples.Kissat.Src.Congruence
public import LeanQbe.T.Examples.Kissat.Proofs.Congruence.Deps
public import LeanQbe.T.Examples.Kissat.Src.Dimacs
public import LeanQbe.T.Examples.Kissat.Spec.Dimacs
public import LeanQbe.T.Examples.Kissat.Spec.Backbone
public import LeanQbe.T.Examples.Kissat.Spec.Forward
public import LeanQbe.T.Examples.Kissat.Src.Forward
public import LeanQbe.T.Examples.Kissat.Proofs.Forward.Deps
public import LeanQbe.T.Examples.Kissat.Src.Internal
public import LeanQbe.T.Examples.Kissat.Spec.Float64
public import LeanQbe.T.Examples.Kissat.Spec.Tiers
public import LeanQbe.T.Examples.Kissat.Spec.Internal
public import LeanQbe.T.Examples.Kissat.Proofs.Internal.Basic
public import LeanQbe.T.Examples.Kissat.Proofs.Internal.InitHelpers
public import LeanQbe.T.Examples.Kissat.Src.Limits
public import LeanQbe.T.Examples.Kissat.Proofs.Limits.Basic
public import LeanQbe.T.Examples.Kissat.Src.Restart
public import LeanQbe.T.Examples.Kissat.Spec.Decide
public import LeanQbe.T.Examples.Kissat.Spec.Restart
public import LeanQbe.T.Examples.Kissat.Proofs.Restart.Deps
import LeanQbe.T.Examples.Kissat.Proofs.Backtrack.kissat_deactivate_variable
import LeanQbe.T.Examples.Kissat.Proofs.Backtrack.kissat_assign_at_level
import LeanQbe.T.Examples.Kissat.Proofs.Backtrack.kissat_assign
import LeanQbe.T.Examples.Kissat.Proofs.Backtrack.kissat_update_target_and_best_phases
import LeanQbe.T.Examples.Kissat.Proofs.Backtrack.kissat_backtrack_without_updating_phases
import LeanQbe.T.Examples.Kissat.Proofs.Backtrack.kissat_backtrack
import LeanQbe.T.Examples.Kissat.Proofs.Backtrack.kissat_backtrack_after_conflict
import LeanQbe.T.Examples.Kissat.Proofs.Collect.kissat_collect_lit_rank
import LeanQbe.T.Examples.Kissat.Proofs.Collect.kissat_flush_binary_watches_range
import LeanQbe.T.Examples.Kissat.Proofs.Collect.kissat_rewatch_clauses_range
import LeanQbe.T.Examples.Kissat.Proofs.Collect.kissat_rewatch_arena_impl
import LeanQbe.T.Examples.Kissat.Proofs.Collect.kissat_watch_large_clauses
import LeanQbe.T.Examples.Kissat.Proofs.Collect.kissat_flush_large_connected
import LeanQbe.T.Examples.Kissat.Proofs.Collect.kissat_flush_large_watches_dedup
import LeanQbe.T.Examples.Kissat.Proofs.Collect.kissat_flush_elim_large_clauses
import LeanQbe.T.Examples.Kissat.Proofs.Collect.kissat_flush_binary_watches_impl
import LeanQbe.T.Examples.Kissat.Proofs.Collect.kissat_flush_binary_watches
import LeanQbe.T.Examples.Kissat.Proofs.Collect.kissat_sparse_sweep_clause
import LeanQbe.T.Examples.Kissat.Proofs.Collect.kissat_rewatch_arena
import LeanQbe.T.Examples.Kissat.Proofs.Collect.kissat_move_redundant_pass2
import LeanQbe.T.Examples.Kissat.Proofs.Collect.kissat_move_redundant_buffered
import LeanQbe.T.Examples.Kissat.Proofs.Collect.kissat_move_redundant_clauses_to_end
import LeanQbe.T.Examples.Kissat.Proofs.Collect.kissat_sparse_collect_impl
import LeanQbe.T.Examples.Kissat.Proofs.Collect.kissat_mark_reason_clauses_impl
import LeanQbe.T.Examples.Kissat.Proofs.Collect.kissat_sparse_collect_reduce
import LeanQbe.T.Examples.Kissat.Proofs.Collect.kissat_sparse_collect
import LeanQbe.T.Examples.Kissat.Proofs.Collect.kissat_dense_collect
import LeanQbe.T.Examples.Kissat.Proofs.Collect.kissat_mark_reason_clauses
import LeanQbe.T.Examples.Kissat.Proofs.Lib.CertTactics
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Examples.Kissat.Proofs.Congruence.kissat_congruence_find
import LeanQbe.T.Examples.Kissat.Proofs.Congruence.kissat_congruence_merge
import LeanQbe.T.Examples.Kissat.Proofs.Congruence.kissat_congruence_mark_trail
import LeanQbe.T.Examples.Kissat.Proofs.Congruence.kissat_congruence_unit_fold
import LeanQbe.T.Examples.Kissat.Proofs.Congruence.kissat_congruence_enqueue_var
import LeanQbe.T.Examples.Kissat.Proofs.Congruence.kissat_congruence_equiv_fold
import LeanQbe.T.Examples.Kissat.Proofs.Congruence.kissat_congruence_eval_equiv
import LeanQbe.T.Examples.Kissat.Proofs.Congruence.kissat_congruence_emit_xor
import LeanQbe.T.Examples.Kissat.Proofs.Congruence.kissat_congruence_has_clause_k
import LeanQbe.T.Examples.Kissat.Proofs.Congruence.kissat_congruence_emit_xor4
import LeanQbe.T.Examples.Kissat.Proofs.Congruence.kissat_congruence_extract_xor_k
import LeanQbe.T.Examples.Kissat.Proofs.Congruence.kissat_congruence_try_xor_ite
import LeanQbe.T.Examples.Kissat.Proofs.Congruence.kissat_congruence_count_binaries
import LeanQbe.T.Examples.Kissat.Proofs.Congruence.kissat_congruence_match_binary
import LeanQbe.T.Examples.Kissat.Proofs.Congruence.kissat_congruence_sift_lex_pairs
import LeanQbe.T.Examples.Kissat.Proofs.Congruence.kissat_congruence_sort_lex_pairs
import LeanQbe.T.Examples.Kissat.Proofs.Congruence.kissat_congruence_extract_binaries
import LeanQbe.T.Examples.Kissat.Proofs.Congruence.kissat_congruence_find_units_equivs
import LeanQbe.T.Examples.Kissat.Proofs.Congruence.kissat_congruence_extract_and_clause
import LeanQbe.T.Examples.Kissat.Proofs.Congruence.kissat_congruence_extract_gates
import LeanQbe.T.Examples.Kissat.Proofs.Congruence.kissat_congruence_match_and
import LeanQbe.T.Examples.Kissat.Proofs.Congruence.kissat_congruence_match_xor
import LeanQbe.T.Examples.Kissat.Proofs.Congruence.kissat_congruence_ht_remove
import LeanQbe.T.Examples.Kissat.Proofs.Congruence.kissat_congruence_eval_gate
import LeanQbe.T.Examples.Kissat.Proofs.Congruence.kissat_congruence_worklist_extract
import LeanQbe.T.Examples.Kissat.Proofs.Congruence.kissat_congruence_worklist_merge
import LeanQbe.T.Examples.Kissat.Proofs.Congruence.kissat_congruence_sift_pairs
import LeanQbe.T.Examples.Kissat.Proofs.Congruence.kissat_congruence_sort_pairs
import LeanQbe.T.Examples.Kissat.Proofs.Congruence.kissat_congruence_forward_subsume
import LeanQbe.T.Examples.Kissat.Proofs.Congruence.kissat_congruence_u64_sift
import LeanQbe.T.Examples.Kissat.Proofs.Congruence.kissat_congruence_u64_sort
import LeanQbe.T.Examples.Kissat.Proofs.Congruence.kissat_congruence_bsearch_u64
import LeanQbe.T.Examples.Kissat.Proofs.Congruence.kissat_congruence_copy_condbin
import LeanQbe.T.Examples.Kissat.Proofs.Congruence.kissat_congruence_extract_condeq
import LeanQbe.T.Examples.Kissat.Proofs.Congruence.kissat_congruence_merge_condeq
import LeanQbe.T.Examples.Kissat.Proofs.Congruence.kissat_congruence_extract_ites
import LeanQbe.T.Examples.Kissat.Proofs.Congruence.kissat_cong_save_clear_bins
import LeanQbe.T.Examples.Kissat.Proofs.Congruence.kissat_cong_restore_bins
import LeanQbe.T.Examples.Kissat.Proofs.Congruence.kissat_congruence
import LeanQbe.T.Examples.Kissat.Proofs.Dimacs.kissat_is_ws
import LeanQbe.T.Examples.Kissat.Proofs.Dimacs.kissat_is_digit
import LeanQbe.T.Examples.Kissat.Proofs.Dimacs.kissat_skip_ws_comments
import LeanQbe.T.Examples.Kissat.Proofs.Dimacs.kissat_skip_ws1
import LeanQbe.T.Examples.Kissat.Proofs.Dimacs.kissat_read_nat
import LeanQbe.T.Examples.Kissat.Proofs.Dimacs.kissat_parse_header
import LeanQbe.T.Examples.Kissat.Proofs.Dimacs.kissat_next_lit
import LeanQbe.T.Examples.Kissat.Proofs.Dimacs.kissat_check_model
import LeanQbe.T.Examples.Kissat.Proofs.Dimacs.kissat_skip_clause
import LeanQbe.T.Examples.Kissat.Proofs.Forward.kissat_remove_duplicated_binaries
import LeanQbe.T.Examples.Kissat.Proofs.Forward.kissat_forward_flush_large
import LeanQbe.T.Examples.Kissat.Proofs.Forward.kissat_forward_reconnect_irredundant
import LeanQbe.T.Examples.Kissat.Proofs.Forward.kissat_forward_scan_literal
import LeanQbe.T.Examples.Kissat.Proofs.Forward.kissat_forward_check_clause
import LeanQbe.T.Examples.Kissat.Proofs.Forward.kissat_forward_connect_subsumer
import LeanQbe.T.Examples.Kissat.Proofs.Forward.kissat_forward_collect_and_sort
import LeanQbe.T.Examples.Kissat.Proofs.Forward.kissat_forward_subsume_during_elimination
import LeanQbe.T.Examples.Kissat.Proofs.Internal.kissat_zero_tables_part1
import LeanQbe.T.Examples.Kissat.Proofs.Internal.kissat_zero_tables_part2
import LeanQbe.T.Examples.Kissat.Proofs.Internal.kissat_fixed_bytes
import LeanQbe.T.Examples.Kissat.Proofs.Internal.kissat_init_ptrs
import LeanQbe.T.Examples.Kissat.Proofs.Internal.kissat_init_header
import LeanQbe.T.Examples.Kissat.Proofs.Internal.kissat_calc_max_vars
import LeanQbe.T.Examples.Kissat.Proofs.Internal.kissat_calc_extend_cap
import LeanQbe.T.Examples.Kissat.Proofs.Internal.kissat_calc_scratch_cap
import LeanQbe.T.Examples.Kissat.Proofs.Internal.kissat_init_arenas
import LeanQbe.T.Examples.Kissat.Proofs.Internal.kissat_init_state_impl
import LeanQbe.T.Examples.Kissat.Proofs.Internal.kissat_init_state
import LeanQbe.T.Examples.Kissat.Proofs.Internal.kissat_init_workspace
import LeanQbe.T.Examples.Kissat.Proofs.Internal.kissat_init_fresh_variable
import LeanQbe.T.Examples.Kissat.Proofs.Internal.kissat_classify
import LeanQbe.T.Examples.Kissat.Proofs.Limits.kissat_isqrt
import LeanQbe.T.Examples.Kissat.Proofs.Limits.kissat_ilog10
import LeanQbe.T.Examples.Kissat.Proofs.Limits.kissat_tick_reluctant
import LeanQbe.T.Examples.Kissat.Proofs.Limits.kissat_scale_delta_probe
import LeanQbe.T.Examples.Kissat.Proofs.Limits.kissat_update_smooth
import LeanQbe.T.Examples.Kissat.Proofs.Limits.kissat_scale_delta
import LeanQbe.T.Examples.Kissat.Proofs.Limits.kissat_fill_u64
import LeanQbe.T.Examples.Kissat.Proofs.Limits.kissat_sort_u32
import LeanQbe.T.Examples.Kissat.Proofs.Limits.kissat_max_u64
import LeanQbe.T.Examples.Kissat.Proofs.Limits.kissat_elim_delta_ticks
import LeanQbe.T.Examples.Kissat.Proofs.Limits.kissat_lcg_next
import LeanQbe.T.Examples.Kissat.Proofs.Limits.kissat_ext_get64
import LeanQbe.T.Examples.Kissat.Proofs.Limits.kissat_ext_set64
import LeanQbe.T.Examples.Kissat.Proofs.Limits.kissat_dec_clause_count
import LeanQbe.T.Examples.Kissat.Proofs.Limits.kissat_mark_added_literal
import LeanQbe.T.Examples.Kissat.Proofs.Limits.kissat_mode_state_init
import LeanQbe.T.Examples.Kissat.Proofs.Limits.kissat_swap_averages
import LeanQbe.T.Examples.Kissat.Proofs.Restart.kissat_restarting
import LeanQbe.T.Examples.Kissat.Proofs.Restart.kissat_restart
import LeanQbe.T.Examples.Kissat.Proofs.Restart.kissat_switch_search_mode

/-!
# Coalesced Kissat `SegCert` Aggregator Batch 4 (`Proofs.SegCertBatch4`)

Coalesces `FullLeaf`-only `SegCert` subsystem hubs preserving exact
`LeanQbe.T.Examples.Kissat.Proofs.<Sub>` namespaces and `deps`/`specs_sigs`/`cert`
declarations verbatim (`0` `Proof.*` imports, `0` `public section`,
`framecalc.check = true`).

Subsystems: `Backtrack`, `Collect`, `Congruence`, `Dimacs`, `Forward`, `Internal`, `Limits`,
  `Restart`.
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Kissat.Proofs.Backtrack

open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Proofs.Lib
open LeanQbe.T.Examples.Kissat.Src.Backtrack
open LeanQbe.T.Examples.Kissat.Spec.Heap
open LeanQbe.T.Examples.Kissat.Spec.Backtrack

/-- Canonical upstream dependency table (`Spec.Heap.specs` for `kissat_push_heap`). -/
@[expose] public def deps : List SpecEntry := Spec.Heap.specs

public theorem specs_nodup : (Spec.Backtrack.specs.map SpecEntry.name).Nodup := by decide

public theorem specs_noExit : Spec.Backtrack.specs.all SpecEntry.noExit = true := rfl

public theorem specs_sigs :
    Spec.Backtrack.specs.map SpecEntry.sig = Src.Backtrack.fns.map Fn.sig := by
  decide

/-- Canonical `FrameCalc` segment certificate for `Kissat.Src.Backtrack.fns`. -/
public theorem cert : SegCert deps Src.Backtrack.fns Spec.Backtrack.specs := by
  intro Γ hdeps hrows
  have hUp : Γ.Has "kissat_bubble_up" Spec.Heap.bubbleUpSpec :=
    SpecTable.has_at hdeps 0 rfl (by xfree)
  have hDown : Γ.Has "kissat_bubble_down" Spec.Heap.bubbleDownSpec :=
    SpecTable.has_at hdeps 1 rfl (fun _ _ _ _ _ h => h)
  have hPush := SpecTable.has_at hdeps 2 rfl (fun _ _ _ _ _ h => h)
  have hDeact : Γ.Has "kissat_deactivate_variable" kissatDeactivateVariableSpec :=
    SpecTable.has_at hrows 0 rfl (by xfree)
  have hAssignAt : Γ.Has "kissat_assign_at_level" assignAtLevelSpec :=
    SpecTable.has_at hrows 1 rfl (by xfree)
  have hSave : Γ.Has "kissat_update_target_and_best_phases" updateTargetAndBestPhasesSpec :=
    SpecTable.has_at hrows 3 rfl (by xfree)
  have hBtRaw : Γ.Has "kissat_backtrack_without_updating_phases"
      backtrackWithoutUpdatingPhasesSpec :=
    SpecTable.has_at hrows 4 rfl (by xfree)
  unfold Src.Backtrack.fns Spec.Backtrack.specs
  exact ⟨SpecEntry.Impl.of (kissat_deactivate_variable_wp Γ hUp hDown),
         SpecEntry.Impl.of (kissat_assign_at_level_wp Γ hDeact),
         SpecEntry.Impl.of (kissat_assign_wp Γ hAssignAt),
         SpecEntry.Impl.of (kissat_update_target_and_best_phases_wp Γ),
         SpecEntry.Impl.of (kissat_backtrack_without_updating_phases_wp Γ hPush),
         SpecEntry.Impl.of (kissat_backtrack_wp Γ hSave hBtRaw),
         SpecEntry.Impl.of (kissat_backtrack_after_conflict_wp Γ hSave hBtRaw),
         ⟨⟩⟩

@[expose] public def subsysCert : SubsystemCert :=
  ⟨Src.Backtrack.fns, Spec.Backtrack.specs, deps, specs_sigs, specs_noExit, cert⟩

end LeanQbe.T.Examples.Kissat.Proofs.Backtrack

namespace LeanQbe.T.Examples.Kissat.Proofs.Collect

open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Proofs.Lib
open LeanQbe.T.Examples.Kissat.Spec.Arena
open LeanQbe.T.Examples.Kissat.Spec.Backtrack
open LeanQbe.T.Examples.Kissat.Spec.Watch
open LeanQbe.T.Examples.Kissat.Spec.Collect
open LeanQbe.T.Examples.Kissat.Src.Collect

/-! ## 1. External Dependencies, Table Metadata & `Spec.XFree` Coverage -/

/-- Canonical upstream specification table covering all external callees of `Src.Collect.fns`. -/
@[expose] public def deps : List SpecEntry :=
  Spec.Arena.specs ++ Spec.Backtrack.specs ++ Spec.Watch.specs

public theorem specs_length : Spec.Collect.specs.length = 21 := rfl

public theorem specs_sigs :
    Spec.Collect.specs.map SpecEntry.sig = Src.Collect.fns.map Fn.sig := rfl

public theorem specs_nodup : (Spec.Collect.specs.map SpecEntry.name).Nodup := by decide

public theorem specs_noExit : Spec.Collect.specs.all SpecEntry.noExit = true := rfl

/-- Upward-only `SegCert` covering all `21` functions in `Src.Collect.fns`. -/
public theorem cert : SegCert deps Src.Collect.fns Spec.Collect.specs := by
  intro Γ hDeps hOwn
  have hAr : Γ.Sat Spec.Arena.specs := hDeps.left.left
  have hBk : Γ.Sat Spec.Backtrack.specs := hDeps.left.right
  have hWt : Γ.Sat Spec.Watch.specs := hDeps.right
  have hNext := SpecTable.has_at hAr 0 rfl (fun _ _ _ _ _ h => h)
  have hAssign : Γ.Has "kissat_assign_at_level" assignAtLevelSpec :=
    SpecTable.has_at hBk 1 rfl assignAtLevelSpec_xfree
  have hBt : Γ.Has "kissat_backtrack" backtrackSpec :=
    SpecTable.has_at hBk 5 rfl backtrackSpec_xfree
  have hDefragImpl : Γ.Has "kissat_defrag_vectors_impl" defragVectorsImplSpec :=
    SpecTable.has_at hWt 2 rfl defragVectorsImplSpec_xfree
  have hPushImpl : Γ.Has "kissat_push_watch_impl" pushWatchImplSpec :=
    SpecTable.has_at hWt 4 rfl pushWatchImplSpec_xfree
  have hDefrag : Γ.Has "kissat_defrag_vectors" defragVectorsSpec :=
    SpecTable.has_at hWt 5 rfl defragVectorsSpec_xfree
  have hPush : Γ.Has "kissat_push_watch" pushWatchSpec :=
    SpecTable.has_at hWt 6 rfl pushWatchSpec_xfree
  have hPop : Γ.Has "kissat_pop_watch" popWatchSpec :=
    SpecTable.has_at hWt 7 rfl popWatchSpec_xfree
  have hFactorFlush : Γ.Has "kissat_factor_flush_large" factorFlushLargeSpec :=
    SpecTable.has_at hWt 16 rfl (by unfold factorFlushLargeSpec; xfree)
  have hRank : Γ.Has "kissat_collect_lit_rank" collectLitRankSpec :=
    SpecTable.has_at hOwn 0 rfl collectLitRankSpec_xfree
  have hFlushRange : Γ.Has "kissat_flush_binary_watches_range" flushBinaryWatchesRangeSpec :=
    SpecTable.has_at hOwn 1 rfl flushBinaryWatchesRangeSpec_xfree
  have hRewRange : Γ.Has "kissat_rewatch_clauses_range" rewatchClausesRangeSpec :=
    SpecTable.has_at hOwn 2 rfl rewatchClausesRangeSpec_xfree
  have hRewImpl : Γ.Has "kissat_rewatch_arena_impl" rewatchArenaImplSpec :=
    SpecTable.has_at hOwn 3 rfl rewatchArenaImplSpec_xfree
  have hFlushImpl : Γ.Has "kissat_flush_binary_watches_impl" flushBinaryWatchesImplSpec :=
    SpecTable.has_at hOwn 8 rfl flushBinaryWatchesImplSpec_xfree
  have hSweep : Γ.Has "kissat_sparse_sweep_clause" sparseSweepClauseSpec :=
    SpecTable.has_at hOwn 10 rfl (by xfree)
  have hPass2 : Γ.Has "kissat_move_redundant_pass2" movePass2Spec :=
    SpecTable.has_at hOwn 12 rfl (by xfree)
  have hBuf : Γ.Has "kissat_move_redundant_buffered" moveBufSpec :=
    SpecTable.has_at hOwn 13 rfl (by xfree)
  have hMoveEnd : Γ.Has "kissat_move_redundant_clauses_to_end" moveEndSpec :=
    SpecTable.has_at hOwn 14 rfl (by xfree)
  have hSparseImpl : Γ.Has "kissat_sparse_collect_impl" sparseCollectImplSpec :=
    SpecTable.has_at hOwn 15 rfl (by xfree)
  have hMarkImpl : Γ.Has "kissat_mark_reason_clauses_impl" markReasonsSpec :=
    SpecTable.has_at hOwn 16 rfl (by xfree)
  simp only [Src.Collect.fns, Spec.Collect.specs]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    trivial⟩
  · exact ⟨⟨rfl, rfl, rfl⟩, kissat_collect_lit_rank_wp Γ⟩
  · exact ⟨⟨rfl, rfl, rfl⟩, kissat_flush_binary_watches_range_wp Γ hDefragImpl⟩
  · exact ⟨⟨rfl, rfl, rfl⟩, kissat_rewatch_clauses_range_wp Γ hRank hPushImpl⟩
  · exact ⟨⟨rfl, rfl, rfl⟩, kissat_rewatch_arena_impl_wp Γ hRewRange⟩
  · exact ⟨⟨rfl, rfl, rfl⟩, kissat_watch_large_clauses_wp Γ hNext hRank hPushImpl⟩
  · exact ⟨⟨rfl, rfl, rfl⟩, kissat_flush_large_connected_wp Γ hFactorFlush⟩
  · exact ⟨⟨rfl, rfl, rfl⟩, kissat_flush_large_watches_dedup_wp Γ hDefragImpl⟩
  · exact ⟨⟨rfl, rfl, rfl⟩, kissat_flush_elim_large_clauses_wp Γ hNext⟩
  · exact ⟨⟨rfl, rfl, rfl⟩, kissat_flush_binary_watches_impl_wp Γ hDefrag⟩
  · exact ⟨⟨rfl, rfl, rfl⟩, kissat_flush_binary_watches_wp Γ hFlushImpl⟩
  · exact ⟨⟨rfl, rfl, rfl⟩, kissat_sparse_sweep_clause_wp Γ hBt hAssign hPush hPop⟩
  · exact ⟨⟨rfl, rfl, rfl⟩, kissat_rewatch_arena_wp Γ hRewImpl⟩
  · exact ⟨⟨rfl, rfl, rfl⟩, kissat_move_redundant_pass2_wp Γ⟩
  · exact ⟨⟨rfl, rfl, rfl⟩, kissat_move_redundant_buffered_wp Γ hPass2⟩
  · exact ⟨⟨rfl, rfl, rfl⟩, kissat_move_redundant_clauses_to_end_wp Γ hBuf⟩
  · exact ⟨⟨rfl, rfl, rfl⟩,
      kissat_sparse_collect_impl_wp Γ hFlushRange hNext hSweep hMoveEnd hRewRange⟩
  · exact ⟨⟨rfl, rfl, rfl⟩, kissat_mark_reason_clauses_impl_wp Γ⟩
  · exact ⟨⟨rfl, rfl, rfl⟩, kissat_sparse_collect_reduce_wp Γ hSparseImpl⟩
  · exact ⟨⟨rfl, rfl, rfl⟩, kissat_sparse_collect_wp Γ hSparseImpl⟩
  · exact ⟨⟨rfl, rfl, rfl⟩, kissat_dense_collect_wp Γ hNext⟩
  · exact ⟨⟨rfl, rfl, rfl⟩, kissat_mark_reason_clauses_wp Γ hMarkImpl⟩

@[expose] public def subsysCert : SubsystemCert :=
  ⟨Src.Collect.fns, Spec.Collect.specs, deps, specs_sigs, specs_noExit, cert⟩

end LeanQbe.T.Examples.Kissat.Proofs.Collect

namespace LeanQbe.T.Examples.Kissat.Proofs.Congruence

open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Proofs.Lib
open LeanQbe.T.Examples.Kissat.Spec.Congruence
open LeanQbe.T.Examples.Kissat.Src.Congruence

/-- Upstream specification table covering all external callees of `Src.Congruence`. -/
@[expose] public def deps : List SpecEntry :=
  Spec.Arena.specs ++ Spec.Clause.specs ++ Spec.Collect.specs ++ Spec.Limits.specs ++
    Spec.Watch.specs ++ Spec.Dense.specs

public theorem specs_sigs :
    Spec.Congruence.specs.map SpecEntry.sig = Src.Congruence.fns.map Fn.sig := by
  decide

public theorem specs_nodup :
    (Spec.Congruence.specs.map SpecEntry.name).Nodup := by
  decide

public theorem specs_noExit :
    Spec.Congruence.specs.all SpecEntry.noExit = true := rfl

/-- Canonical upward-only `39`-function segment certificate for `Kissat.Src.Congruence`. -/
public theorem cert : SegCert deps Src.Congruence.fns Spec.Congruence.specs := by
  intro Γ hDeps hOwn
  have hArena : Γ.Sat Spec.Arena.specs := by sat_proj hDeps
  have hClause : Γ.Sat Spec.Clause.specs := by sat_proj hDeps
  have hCollect : Γ.Sat Spec.Collect.specs := by sat_proj hDeps
  have hLimits : Γ.Sat Spec.Limits.specs := by sat_proj hDeps
  have hWatch : Γ.Sat Spec.Watch.specs := by sat_proj hDeps
  have hDense : Γ.Sat Spec.Dense.specs := by sat_proj hDeps
  have hNext : Γ.Has "kissat_arena_next" Spec.Arena.arenaNextSpec :=
    SpecTable.has_at hArena 0 rfl (by xfree)
  have hAddUnit : Γ.Has "kissat_assign_unit" Spec.Clause.assignUnitSpec :=
    SpecTable.has_at hClause 4 rfl (by xfree)
  have hAddBin : Γ.Has "kissat_new_binary_clause" Spec.Clause.addBinTopSpec :=
    SpecTable.has_at hClause 3 rfl (by xfree)
  have hFlush : Γ.Has "kissat_flush_binary_watches" Spec.Collect.flushBinaryWatchesSpec :=
    SpecTable.has_at hCollect 9 rfl (by xfree)
  have hSort : Γ.Has "kissat_sort_u32" Spec.Limits.sortU32Spec :=
    SpecTable.has_at hLimits 7 rfl (by xfree)
  have hHasBin : Γ.Has "kissat_has_binary" Spec.Watch.hasBinarySpec :=
    SpecTable.has_at hWatch 9 rfl (by xfree)
  have hWatchPush : Γ.Has "kissat_push_watch" Spec.Watch.pushWatchSpec :=
    SpecTable.has_at hWatch 6 rfl (by xfree)
  have hDefrag : Γ.Has "kissat_defrag_vectors" Spec.Watch.defragVectorsSpec :=
    SpecTable.has_at hWatch 5 rfl (by xfree)
  have hSortBin : Γ.Has "kissat_sort_binary_watches" Spec.Watch.sortBinaryWatchesSpec :=
    SpecTable.has_at hWatch 13 rfl (by xfree)
  have hDenseProp : Γ.Has "kissat_dense_propagate" Spec.Dense.densePropagateSpec :=
    SpecTable.has_at hDense 8 rfl (by xfree)
  have hFind : Γ.Has "kissat_congruence_find" congFindSpec :=
    SpecTable.has_at hOwn 0 rfl congFindSpec_xfree
  have hMerge : Γ.Has "kissat_congruence_merge" congMergeSpec :=
    SpecTable.has_at hOwn 1 rfl congMergeSpec_xfree
  have hMark : Γ.Has "kissat_congruence_mark_trail" congMarkTrailSpec :=
    SpecTable.has_at hOwn 2 rfl congMarkTrailSpec_xfree
  have hUnit : Γ.Has "kissat_congruence_unit_fold" congUnitFoldSpec :=
    SpecTable.has_at hOwn 3 rfl congUnitFoldSpec_xfree
  have hEnq : Γ.Has "kissat_congruence_enqueue_var" congEnqVarSpec :=
    SpecTable.has_at hOwn 4 rfl congEnqVarSpec_xfree
  have hEquiv : Γ.Has "kissat_congruence_equiv_fold" congEquivFoldSpec :=
    SpecTable.has_at hOwn 5 rfl congEquivFoldSpec_xfree
  have hEvalEquiv : Γ.Has "kissat_congruence_eval_equiv" congEvalEquivSpec :=
    SpecTable.has_at hOwn 6 rfl congEvalEquivSpec_xfree
  have hEmitXor : Γ.Has "kissat_congruence_emit_xor" congEmitXorSpec :=
    SpecTable.has_at hOwn 7 rfl congEmitXorSpec_xfree
  have hHasClK : Γ.Has "kissat_congruence_has_clause_k" congHasClauseKSpec :=
    SpecTable.has_at hOwn 8 rfl congHasClauseKSpec_xfree
  have hEmitXor4 : Γ.Has "kissat_congruence_emit_xor4" congEmitXor4Spec :=
    SpecTable.has_at hOwn 9 rfl congEmitXor4Spec_xfree
  have hExtractXorK : Γ.Has "kissat_congruence_extract_xor_k" congExtractXorKSpec :=
    SpecTable.has_at hOwn 10 rfl congExtractXorKSpec_xfree
  have hTryXorIte : Γ.Has "kissat_congruence_try_xor_ite" congTryXorIteSpec :=
    SpecTable.has_at hOwn 11 rfl congTryXorIteSpec_xfree
  have hCountBins : Γ.Has "kissat_congruence_count_binaries" congCountBinsSpec :=
    SpecTable.has_at hOwn 12 rfl congCountBinsSpec_xfree
  have hMatchBin : Γ.Has "kissat_congruence_match_binary" congMatchBinarySpec :=
    SpecTable.has_at hOwn 13 rfl congMatchBinarySpec_xfree
  have hSiftLex : Γ.Has "kissat_congruence_sift_lex_pairs" congSiftLexPairsSpec :=
    SpecTable.has_at hOwn 14 rfl congSiftLexPairsSpec_xfree
  have hSortLex : Γ.Has "kissat_congruence_sort_lex_pairs" congSortLexPairsSpec :=
    SpecTable.has_at hOwn 15 rfl congSortLexPairsSpec_xfree
  have hBin : Γ.Has "kissat_congruence_extract_binaries" congExtractBinariesSpec :=
    SpecTable.has_at hOwn 16 rfl congExtractBinariesSpec_xfree
  have hUnits : Γ.Has "kissat_congruence_find_units_equivs" congFindUnitsEquivsSpec :=
    SpecTable.has_at hOwn 17 rfl congFindUnitsEquivsSpec_xfree
  have hExtAnd : Γ.Has "kissat_congruence_extract_and_clause" congExtractAndClauseSpec :=
    SpecTable.has_at hOwn 18 rfl congExtractAndClauseSpec_xfree
  have hFid : Γ.Has "kissat_congruence_extract_gates" congExtractGatesSpec :=
    SpecTable.has_at hOwn 19 rfl congExtractGatesSpec_xfree
  have hAndMatch : Γ.Has "kissat_congruence_match_and" congMatchAndSpec :=
    SpecTable.has_at hOwn 20 rfl congMatchAndSpec_xfree
  have hXorMatch : Γ.Has "kissat_congruence_match_xor" congMatchXorSpec :=
    SpecTable.has_at hOwn 21 rfl congMatchXorSpec_xfree
  have hHtRemove : Γ.Has "kissat_congruence_ht_remove" congHtRemoveSpec :=
    SpecTable.has_at hOwn 22 rfl congHtRemoveSpec_xfree
  have hEval : Γ.Has "kissat_congruence_eval_gate" congEvalGateSpec :=
    SpecTable.has_at hOwn 23 rfl congEvalGateSpec_xfree
  have hWorkExt : Γ.Has "kissat_congruence_worklist_extract" congWorklistExtractSpec :=
    SpecTable.has_at hOwn 24 rfl congWorklistExtractSpec_xfree
  have hWorkMrg : Γ.Has "kissat_congruence_worklist_merge" congWorklistMergeSpec :=
    SpecTable.has_at hOwn 25 rfl congWorklistMergeSpec_xfree
  have hSiftPairs : Γ.Has "kissat_congruence_sift_pairs" congSiftPairsSpec :=
    SpecTable.has_at hOwn 26 rfl congSiftPairsSpec_xfree
  have hSortPairs : Γ.Has "kissat_congruence_sort_pairs" congSortPairsSpec :=
    SpecTable.has_at hOwn 27 rfl congSortPairsSpec_xfree
  have hFwd : Γ.Has "kissat_congruence_forward_subsume" congFwdSubsumeSpec :=
    SpecTable.has_at hOwn 28 rfl congFwdSubsumeSpec_xfree
  have hU64Sift : Γ.Has "kissat_congruence_u64_sift" congU64SiftSpec :=
    SpecTable.has_at hOwn 29 rfl congU64SiftSpec_xfree
  have hU64Sort : Γ.Has "kissat_congruence_u64_sort" congU64SortSpec :=
    SpecTable.has_at hOwn 30 rfl congU64SortSpec_xfree
  have hBsearch : Γ.Has "kissat_congruence_bsearch_u64" congBsearchU64Spec :=
    SpecTable.has_at hOwn 31 rfl congBsearchU64Spec_xfree
  have hCopy : Γ.Has "kissat_congruence_copy_condbin" congCopyCondbinSpec :=
    SpecTable.has_at hOwn 32 rfl congCopyCondbinSpec_xfree
  have hEx : Γ.Has "kissat_congruence_extract_condeq" congExtractCondeqSpec :=
    SpecTable.has_at hOwn 33 rfl congExtractCondeqSpec_xfree
  have hMergeCondeq : Γ.Has "kissat_congruence_merge_condeq" congMergeCondeqSpec :=
    SpecTable.has_at hOwn 34 rfl congMergeCondeqSpec_xfree
  have hIte : Γ.Has "kissat_congruence_extract_ites" congExtractItesSpec :=
    SpecTable.has_at hOwn 35 rfl congExtractItesSpec_xfree
  have hSave : Γ.Has "kissat_cong_save_clear_bins" congSaveClearBinsSpec :=
    SpecTable.has_at hOwn 36 rfl congSaveClearBinsSpec_xfree
  have hRestore : Γ.Has "kissat_cong_restore_bins" congRestoreBinsSpec :=
    SpecTable.has_at hOwn 37 rfl congRestoreBinsSpec_xfree
  unfold Src.Congruence.fns Spec.Congruence.specs
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    trivial⟩
  · exact SpecEntry.Impl.of (kissat_congruence_find_wp Γ)
  · exact SpecEntry.Impl.of (kissat_congruence_merge_wp Γ hFind hAddBin)
  · exact SpecEntry.Impl.of (kissat_congruence_mark_trail_wp Γ hFind)
  · exact SpecEntry.Impl.of (kissat_congruence_unit_fold_wp Γ hAddUnit hDenseProp hMark)
  · exact SpecEntry.Impl.of (kissat_congruence_enqueue_var_wp Γ)
  · exact SpecEntry.Impl.of (kissat_congruence_equiv_fold_wp Γ hFind hMerge hUnit hAddUnit hMark)
  · exact SpecEntry.Impl.of (kissat_congruence_eval_equiv_wp Γ hFind hEquiv hEnq)
  · exact SpecEntry.Impl.of (kissat_congruence_emit_xor_wp Γ)
  · exact SpecEntry.Impl.of (kissat_congruence_has_clause_k_wp Γ)
  · exact SpecEntry.Impl.of (kissat_congruence_emit_xor4_wp Γ)
  · exact SpecEntry.Impl.of (kissat_congruence_extract_xor_k_wp Γ hHasClK hEmitXor4 hSort)
  · exact SpecEntry.Impl.of (kissat_congruence_try_xor_ite_wp Γ hHasClK hEmitXor)
  · exact SpecEntry.Impl.of (kissat_congruence_count_binaries_wp Γ)
  · exact SpecEntry.Impl.of (kissat_congruence_match_binary_wp Γ hHasBin)
  · exact SpecEntry.Impl.of (kissat_congruence_sift_lex_pairs_wp Γ)
  · exact SpecEntry.Impl.of (kissat_congruence_sort_lex_pairs_wp Γ hSiftLex)
  · exact SpecEntry.Impl.of
      (kissat_congruence_extract_binaries_wp Γ hCountBins hNext hMatchBin hHasBin hSortBin
        hSortLex hAddBin)
  · exact SpecEntry.Impl.of
      (kissat_congruence_find_units_equivs_wp Γ hAddUnit hUnit hSort hEvalEquiv)
  · exact SpecEntry.Impl.of (@kissat_congruence_extract_and_clause_wp Γ)
  · exact SpecEntry.Impl.of
      (@kissat_congruence_extract_gates_wp Γ hNext hCountBins hExtAnd hTryXorIte hExtractXorK)
  · exact SpecEntry.Impl.of (kissat_congruence_match_and_wp Γ hFind)
  · exact SpecEntry.Impl.of (@kissat_congruence_match_xor_wp Γ hFind hSort)
  · exact SpecEntry.Impl.of (kissat_congruence_ht_remove_wp Γ)
  · exact SpecEntry.Impl.of
      (kissat_congruence_eval_gate_wp Γ hSort hUnit hEvalEquiv hHtRemove hAndMatch hXorMatch
        hAddBin hDenseProp)
  · exact SpecEntry.Impl.of (kissat_congruence_worklist_extract_wp Γ hEval)
  · exact SpecEntry.Impl.of (kissat_congruence_worklist_merge_wp Γ hFind hEval)
  · exact SpecEntry.Impl.of (kissat_congruence_sift_pairs_wp Γ)
  · exact SpecEntry.Impl.of (kissat_congruence_sort_pairs_wp Γ hSiftPairs)
  · exact SpecEntry.Impl.of
      (kissat_congruence_forward_subsume_wp Γ hNext hAddUnit hFind hSortPairs hWatchPush hDenseProp)
  · exact SpecEntry.Impl.of (kissat_congruence_u64_sift_wp Γ)
  · exact SpecEntry.Impl.of (kissat_congruence_u64_sort_wp Γ hU64Sift)
  · exact SpecEntry.Impl.of (kissat_congruence_bsearch_u64_wp Γ)
  · exact SpecEntry.Impl.of (kissat_congruence_copy_condbin_wp Γ hU64Sort)
  · exact SpecEntry.Impl.of (kissat_congruence_extract_condeq_wp Γ hBsearch hU64Sort)
  · exact SpecEntry.Impl.of (kissat_congruence_merge_condeq_wp Γ)
  · exact SpecEntry.Impl.of
      (kissat_congruence_extract_ites_wp Γ hNext hWatchPush hCopy hEx hMergeCondeq)
  · exact SpecEntry.Impl.of (kissat_cong_save_clear_bins_wp Γ)
  · exact SpecEntry.Impl.of (kissat_cong_restore_bins_wp Γ hAddUnit hWatchPush)
  · exact SpecEntry.Impl.of
      (kissat_congruence_wp Γ hFind hBin hUnits hIte hFid hWorkExt hWorkMrg hSave hRestore hFwd
        hDenseProp hNext hWatchPush hDefrag hFlush)

@[expose] public def subsysCert : SubsystemCert :=
  ⟨Src.Congruence.fns, Spec.Congruence.specs, deps, specs_sigs, specs_noExit, cert⟩

end LeanQbe.T.Examples.Kissat.Proofs.Congruence

namespace LeanQbe.T.Examples.Kissat.Proofs.Dimacs

open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Proofs.Lib
open LeanQbe.T.Examples.Kissat.Src.Dimacs
open LeanQbe.T.Examples.Kissat.Spec.Dimacs

public theorem specs_sigs :
    Spec.Dimacs.specs.map SpecEntry.sig = Src.Dimacs.fns.map Fn.sig := rfl

/-- Canonical segment certificate for `Kissat.Src.Dimacs` (`9` functions, `deps = []`). -/
public theorem cert :
    SegCert ([] : List SpecEntry) Src.Dimacs.fns Spec.Dimacs.specs := fun Γ _ hSat => by
  have hWs : Γ.Has "kissat_is_ws" kissatIsWsSpec :=
    SpecTable.has_at hSat 0 rfl (by xfree)
  have hDig : Γ.Has "kissat_is_digit" kissatIsDigitSpec :=
    SpecTable.has_at hSat 1 rfl (by xfree)
  have hSkip := SpecTable.has_at hSat 2 rfl (fun _ _ _ _ _ h => h)
  have hWs1 : Γ.Has "kissat_skip_ws1" kissatSkipWs1Spec :=
    SpecTable.has_at hSat 3 rfl (by xfree)
  have hNat : Γ.Has "kissat_read_nat" kissatReadNatSpec :=
    SpecTable.has_at hSat 4 rfl (by xfree)
  have hHdr := SpecTable.has_at hSat 5 rfl (fun _ _ _ _ _ h => h)
  have hLit : Γ.Has "kissat_next_lit" kissatNextLitSpec :=
    SpecTable.has_at hSat 6 rfl (fun _ _ _ _ _ h => h)
  refine ⟨⟨⟨rfl, rfl, rfl⟩, kissat_is_ws_wp Γ⟩,
    ⟨⟨rfl, rfl, rfl⟩, kissat_is_digit_wp Γ⟩,
    ⟨⟨rfl, rfl, rfl⟩, kissat_skip_ws_comments_wp Γ hWs⟩,
    ⟨⟨rfl, rfl, rfl⟩, kissat_skip_ws1_wp Γ hWs⟩,
    ⟨⟨rfl, rfl, rfl⟩, kissat_read_nat_wp Γ hDig hWs⟩,
    ⟨⟨rfl, rfl, rfl⟩, kissat_parse_header_wp Γ hSkip hWs1 hNat⟩,
    ⟨⟨rfl, rfl, rfl⟩, kissat_next_lit_wp Γ hSkip hNat⟩,
    ⟨⟨rfl, rfl, rfl⟩, kissat_check_model_wp Γ hHdr hLit hSkip⟩,
    ⟨⟨rfl, rfl, rfl⟩, kissat_skip_clause_wp Γ hLit⟩, trivial⟩

public theorem specs_noExit : Spec.Dimacs.specs.all SpecEntry.noExit = true := rfl

@[expose] public def subsysCert : SubsystemCert :=
  ⟨Src.Dimacs.fns, Spec.Dimacs.specs, [], specs_sigs, specs_noExit, cert⟩

end LeanQbe.T.Examples.Kissat.Proofs.Dimacs

namespace LeanQbe.T.Examples.Kissat.Proofs.Forward

open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Proofs.Lib
open LeanQbe.T.Examples.Kissat.Src.Forward

/-- Small-footprint upstream specification table covering all `extern` callees of `Src.Forward`. -/
@[expose] public def deps : List SpecEntry :=
  Spec.Arena.specs ++ Spec.Clause.specs ++ Spec.Dense.specs ++ Spec.Limits.specs ++
    Spec.Backbone.specs ++
    [ ⟨"kissat_factor_flush_large", [i64], [], Spec.Watch.factorFlushLargeSpec, true⟩
    , ⟨"kissat_push_watch", [i64, i32, i32, i32, i32], [.bool], pushWatchSpec, true⟩
    , ⟨"kissat_unwatch_large", [i64, i32, i32], [], unwatchLargeSpec, true⟩
    , ⟨"kissat_flush_binary_watches", [i64], [], flushBinaryWatchesSpec, true⟩ ]

public theorem specs_sigs :
    Spec.Forward.specs.map SpecEntry.sig = Src.Forward.fns.map Fn.sig := rfl

public theorem specs_noExit :
    Spec.Forward.specs.all SpecEntry.noExit = true := rfl

public theorem cert : SegCert deps Src.Forward.fns Spec.Forward.specs := by
  intro Γ hDeps hOwn
  have hAr : Γ.Sat Spec.Arena.specs := by sat_proj hDeps
  have hCl : Γ.Sat Spec.Clause.specs := by sat_proj hDeps
  have hDn : Γ.Sat Spec.Dense.specs := by sat_proj hDeps
  have hLim : Γ.Sat Spec.Limits.specs := by sat_proj hDeps
  have hExt := hDeps.right
  have hNext := SpecTable.has_at hAr 0 rfl (fun _ _ _ _ _ h => h)
  have hUnit : Γ.Has "kissat_assign_unit" Spec.Clause.assignUnitSpec :=
    SpecTable.has_at hCl 4 rfl (by xfree)
  have hAddBin : Γ.Has "kissat_new_binary_clause" Spec.Clause.addBinTopSpec :=
    SpecTable.has_at hCl 3 rfl (by xfree)
  have hFlushU : Γ.Has "kissat_dense_flush_units" Spec.Dense.denseFlushUnitsSpec :=
    SpecTable.has_at hDn 9 rfl (by xfree)
  have hMarkRem : Γ.Has "kissat_forward_mark_removed_clause"
      Spec.Dense.forwardMarkRemovedClauseSpec :=
    SpecTable.has_at hDn 10 rfl (by xfree)
  have hDec : Γ.Has "kissat_dec_clause_count" Spec.Limits.decClauseCountSpec :=
    SpecTable.has_at hLim 13 rfl (by xfree)
  have hMarkAdd : Γ.Has "kissat_mark_added_literal" Spec.Limits.markAddedLiteralSpec :=
    SpecTable.has_at hLim 14 rfl (by xfree)
  have hFactorFlush : Γ.Has "kissat_factor_flush_large" Spec.Watch.factorFlushLargeSpec :=
    SpecTable.has_at hExt 0 rfl (by unfold Spec.Watch.factorFlushLargeSpec; xfree)
  have hPush : Γ.Has "kissat_push_watch" pushWatchSpec :=
    SpecTable.has_at hExt 1 rfl pushWatchSpec_xfree
  have hDedup : Γ.Has "kissat_remove_duplicated_binaries"
      Spec.Forward.removeDuplicatedBinariesSpec :=
    SpecTable.has_at hOwn 0 rfl (by xfree)
  have hFlushL : Γ.Has "kissat_forward_flush_large" Spec.Forward.forwardFlushLargeSpec :=
    SpecTable.has_at hOwn 1 rfl (by xfree)
  have hRec : Γ.Has "kissat_forward_reconnect_irredundant"
      Spec.Forward.forwardReconnectIrredundantSpec :=
    SpecTable.has_at hOwn 2 rfl (by xfree)
  have hScan : Γ.Has "kissat_forward_scan_literal" Spec.Forward.forwardScanLiteralSpec :=
    SpecTable.has_at hOwn 3 rfl (by xfree)
  have hChk : Γ.Has "kissat_forward_check_clause" Spec.Forward.forwardCheckClauseSpec :=
    SpecTable.has_at hOwn 4 rfl (by xfree)
  have hConn : Γ.Has "kissat_forward_connect_subsumer" Spec.Forward.forwardConnectSubsumerSpec :=
    SpecTable.has_at hOwn 5 rfl (by xfree)
  have hCol : Γ.Has "kissat_forward_collect_and_sort" Spec.Forward.forwardCollectAndSortSpec :=
    SpecTable.has_at hOwn 6 rfl (by xfree)
  simp only [Src.Forward.fns, Spec.Forward.specs]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, trivial⟩
  · exact ⟨⟨rfl, rfl, rfl⟩, kissat_remove_duplicated_binaries_wp Γ hUnit⟩
  · exact ⟨⟨rfl, rfl, rfl⟩, kissat_forward_flush_large_wp Γ hFactorFlush⟩
  · exact ⟨⟨rfl, rfl, rfl⟩,
      kissat_forward_reconnect_irredundant_wp Γ hFlushL hNext hMarkRem hDec hPush⟩
  · exact ⟨⟨rfl, rfl, rfl⟩, kissat_forward_scan_literal_wp Γ hMarkRem hDec⟩
  · exact ⟨⟨rfl, rfl, rfl⟩,
      kissat_forward_check_clause_wp Γ hScan hMarkRem hDec hMarkAdd hUnit hFlushU hAddBin⟩
  · exact ⟨⟨rfl, rfl, rfl⟩, kissat_forward_connect_subsumer_wp Γ hPush⟩
  · exact ⟨⟨rfl, rfl, rfl⟩, kissat_forward_collect_and_sort_wp Γ hNext hMarkRem hDec⟩
  · exact ⟨⟨rfl, rfl, rfl⟩,
      kissat_forward_subsume_during_elimination_wp Γ hRec hDedup hFlushU hCol hFlushL hChk hConn
        hNext⟩

@[expose] public def subsysCert : SubsystemCert :=
  ⟨Src.Forward.fns, Spec.Forward.specs, deps, specs_sigs, specs_noExit, cert⟩

end LeanQbe.T.Examples.Kissat.Proofs.Forward

namespace LeanQbe.T.Examples.Kissat.Proofs.Internal

open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Proofs.Lib
open LeanQbe.T.Examples.Kissat.Src.Internal
open LeanQbe.T.Examples.Kissat.Spec.Internal

@[expose] public def deps : List SpecEntry :=
  Spec.Dimacs.specs ++ Spec.Float64.specs ++ Spec.Heap.specs ++ Spec.Limits.specs ++
    Spec.Tiers.specs

public theorem specs_nodup : (Spec.Internal.specs.map SpecEntry.name).Nodup := by decide

public theorem fullSpecs_nodup : (Spec.Internal.fullSpecs.map SpecEntry.name).Nodup := by decide

public theorem specs_noExit : Spec.Internal.specs.all SpecEntry.noExit = true := rfl

public theorem fullSpecs_noExit : Spec.Internal.fullSpecs.all SpecEntry.noExit = true := rfl

public theorem specs_sigs :
    Spec.Internal.specs.map SpecEntry.sig = Src.Internal.fns.map Fn.sig := by
  decide

public theorem fullSpecs_sigs :
    Spec.Internal.fullSpecs.map SpecEntry.sig = Src.Internal.fns.map Fn.sig := by
  decide

public theorem cert : SegCert deps Src.Internal.fns Spec.Internal.specs := by
  intro Γ hdeps hrows
  have hDimacs := hdeps.left.left.left.left
  have hFloat := hdeps.left.left.left.right
  have hHeap := hdeps.left.left.right
  have hLimits := hdeps.left.right
  have hTiers := hdeps.right
  have hHdr := SpecTable.has_at hDimacs 5 rfl (fun _ _ _ _ _ h => h)
  have hInv : Γ.Has "f64u_inv_u64" Spec.Float64.f64uInvU64Spec :=
    SpecTable.has_at hFloat 7 rfl (by xfree)
  have hSub : Γ.Has "f64u_sub" Spec.Float64.f64uSubSpec :=
    SpecTable.has_at hFloat 4 rfl (by xfree)
  have hWmGet : Γ.Has "kissat_get_watermark4" Spec.Float64.getWatermark4Spec :=
    SpecTable.has_at hFloat 14 rfl (by xfree)
  have hWmSet : Γ.Has "kissat_set_watermark4" Spec.Float64.setWatermark4Spec :=
    SpecTable.has_at hFloat 15 rfl (by xfree)
  have hPush := SpecTable.has_at hHeap 2 rfl (fun _ _ _ _ _ h => h)
  have hMark : Γ.Has "kissat_mark_added_literal" Spec.Limits.markAddedLiteralSpec :=
    SpecTable.has_at hLimits 14 rfl (by xfree)
  have hTiersInit : Γ.Has "kissat_tiers_init" Spec.Tiers.tiersInitSpec :=
    SpecTable.has_at hTiers 0 rfl (by xfree)
  have hZt1 : Γ.Has "kissat_zero_tables_part1" kissatZeroTables1Spec :=
    SpecTable.has_at hrows 0 rfl (by xfree)
  have hZt2 : Γ.Has "kissat_zero_tables_part2" kissatZeroTables2Spec :=
    SpecTable.has_at hrows 1 rfl (by xfree)
  have hFixed : Γ.Has "kissat_fixed_bytes" kissatFixedBytesSpec :=
    SpecTable.has_at hrows 2 rfl (by xfree)
  have hPtrs : Γ.Has "kissat_init_ptrs" kissatInitPtrsSpec :=
    SpecTable.has_at hrows 3 rfl (by xfree)
  have hInitHdr : Γ.Has "kissat_init_header" kissatInitHeaderSpec :=
    SpecTable.has_at hrows 4 rfl (by xfree)
  have hMaxV : Γ.Has "kissat_calc_max_vars" kissatCalcMaxVarsSpec :=
    SpecTable.has_at hrows 5 rfl (by xfree)
  have hExt : Γ.Has "kissat_calc_extend_cap" kissatCalcExtendCapSpec :=
    SpecTable.has_at hrows 6 rfl (by xfree)
  have hScr : Γ.Has "kissat_calc_scratch_cap" kissatCalcScratchCapSpec :=
    SpecTable.has_at hrows 7 rfl (by xfree)
  have hArenas : Γ.Has "kissat_init_arenas" kissatInitArenasSpec :=
    SpecTable.has_at hrows 8 rfl (by xfree)
  have hImpl : Γ.Has "kissat_init_state_impl" kissatInitStateImplSpec :=
    SpecTable.has_at hrows 9 rfl (by xfree)
  have hInitState : Γ.Has "kissat_init_state" kissatInitStateSpec :=
    SpecTable.has_at hrows 10 rfl (by xfree)
  exact ⟨SpecEntry.Impl.of (kissat_zero_tables_part1_wp Γ),
         SpecEntry.Impl.of (kissat_zero_tables_part2_wp Γ),
         SpecEntry.Impl.of (kissat_fixed_bytes_wp Γ),
         SpecEntry.Impl.of (kissat_init_ptrs_wp Γ),
         SpecEntry.Impl.of (kissat_init_header_wp Γ),
         SpecEntry.Impl.of (kissat_calc_max_vars_wp Γ hFixed),
         SpecEntry.Impl.of (kissat_calc_extend_cap_wp Γ),
         SpecEntry.Impl.of (kissat_calc_scratch_cap_wp Γ),
         SpecEntry.Impl.of (kissat_init_arenas_wp Γ hPtrs),
         SpecEntry.Impl.of (kissat_init_state_impl_wp Γ
           hHdr hFixed hMaxV hExt hScr hArenas hInitHdr hZt1 hZt2),
         SpecEntry.Impl.of (kissat_init_state_wp Γ hImpl),
         SpecEntry.Impl.of (kissat_init_workspace_wp Γ hInitState hTiersInit),
         SpecEntry.Impl.of (kissat_init_fresh_variable_wp Γ hInv hSub hMark hPush),
         SpecEntry.Impl.of (kissat_classify_wp Γ hWmGet hWmSet),
         ⟨⟩⟩

@[expose] public def subsysCert : SubsystemCert :=
  ⟨Src.Internal.fns, Spec.Internal.specs, deps, specs_sigs, specs_noExit, cert⟩

/-- Full-array segmented soundness certificate for `Src.Internal` (`Spec.Internal.fullSpecs`). -/
public theorem fullCert : SegCert deps Src.Internal.fns Spec.Internal.fullSpecs := by
  intro Γ hdeps hrows
  have hDimacs := hdeps.left.left.left.left
  have hFloat := hdeps.left.left.left.right
  have hHeap := hdeps.left.left.right
  have hLimits := hdeps.left.right
  have hTiers := hdeps.right
  have hHdr := SpecTable.has_at hDimacs 5 rfl (fun _ _ _ _ _ h => h)
  have hInv : Γ.Has "f64u_inv_u64" Spec.Float64.f64uInvU64Spec :=
    SpecTable.has_at hFloat 7 rfl (by xfree)
  have hSub : Γ.Has "f64u_sub" Spec.Float64.f64uSubSpec :=
    SpecTable.has_at hFloat 4 rfl (by xfree)
  have hWmGet : Γ.Has "kissat_get_watermark4" Spec.Float64.getWatermark4Spec :=
    SpecTable.has_at hFloat 14 rfl (by xfree)
  have hWmSet : Γ.Has "kissat_set_watermark4" Spec.Float64.setWatermark4Spec :=
    SpecTable.has_at hFloat 15 rfl (by xfree)
  have hPush := SpecTable.has_at hHeap 2 rfl (fun _ _ _ _ _ h => h)
  have hMark : Γ.Has "kissat_mark_added_literal" Spec.Limits.markAddedLiteralSpec :=
    SpecTable.has_at hLimits 14 rfl (by xfree)
  have hTiersInit : Γ.Has "kissat_tiers_init" Spec.Tiers.tiersInitSpec :=
    SpecTable.has_at hTiers 0 rfl (by xfree)
  have hZt1 : Γ.Has "kissat_zero_tables_part1" kissatZeroTables1Spec :=
    SpecTable.has_at hrows 0 rfl (by xfree)
  have hZt2 : Γ.Has "kissat_zero_tables_part2" kissatZeroTables2Spec :=
    SpecTable.has_at hrows 1 rfl (by xfree)
  have hFixed : Γ.Has "kissat_fixed_bytes" kissatFixedBytesSpec :=
    SpecTable.has_at hrows 2 rfl (by xfree)
  have hPtrs : Γ.Has "kissat_init_ptrs" kissatInitPtrsSpec :=
    SpecTable.has_at hrows 3 rfl (by xfree)
  have hInitHdr : Γ.Has "kissat_init_header" kissatInitHeaderSpec :=
    SpecTable.has_at hrows 4 rfl (by xfree)
  have hMaxV : Γ.Has "kissat_calc_max_vars" kissatCalcMaxVarsSpec :=
    SpecTable.has_at hrows 5 rfl (by xfree)
  have hExt : Γ.Has "kissat_calc_extend_cap" kissatCalcExtendCapSpec :=
    SpecTable.has_at hrows 6 rfl (by xfree)
  have hScr : Γ.Has "kissat_calc_scratch_cap" kissatCalcScratchCapSpec :=
    SpecTable.has_at hrows 7 rfl (by xfree)
  have hArenas : Γ.Has "kissat_init_arenas" kissatInitArenasSpec :=
    SpecTable.has_at hrows 8 rfl (by xfree)
  have hImpl : Γ.Has "kissat_init_state_impl" kissatInitStateImplSpec :=
    SpecTable.has_at hrows 9 rfl (by xfree)
  have hInitState : Γ.Has "kissat_init_state" kissatInitStateSpec :=
    SpecTable.has_at hrows 10 rfl (by xfree)
  exact ⟨SpecEntry.Impl.of (kissat_zero_tables_part1_wp Γ),
         SpecEntry.Impl.of (kissat_zero_tables_part2_wp Γ),
         SpecEntry.Impl.of (kissat_fixed_bytes_wp Γ),
         SpecEntry.Impl.of (kissat_init_ptrs_wp Γ),
         SpecEntry.Impl.of (kissat_init_header_wp Γ),
         SpecEntry.Impl.of (kissat_calc_max_vars_wp Γ hFixed),
         SpecEntry.Impl.of (kissat_calc_extend_cap_wp Γ),
         SpecEntry.Impl.of (kissat_calc_scratch_cap_wp Γ),
         SpecEntry.Impl.of (kissat_init_arenas_wp Γ hPtrs),
         SpecEntry.Impl.of (kissat_init_state_impl_wp Γ
           hHdr hFixed hMaxV hExt hScr hArenas hInitHdr hZt1 hZt2),
         SpecEntry.Impl.of (kissat_init_state_wp Γ hImpl),
         SpecEntry.Impl.of (kissat_init_workspace_full_wp Γ hInitState hTiersInit),
         SpecEntry.Impl.of (kissat_init_fresh_variable_wp Γ hInv hSub hMark hPush),
         SpecEntry.Impl.of (kissat_classify_wp Γ hWmGet hWmSet),
         ⟨⟩⟩

@[expose] public def fullSubsysCert : SubsystemCert :=
  ⟨Src.Internal.fns, Spec.Internal.fullSpecs, deps, fullSpecs_sigs, fullSpecs_noExit,
    fullCert⟩

end LeanQbe.T.Examples.Kissat.Proofs.Internal

namespace LeanQbe.T.Examples.Kissat.Proofs.Limits

open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Proofs.Lib
open LeanQbe.T.Examples.Kissat.Src.Limits
open LeanQbe.T.Examples.Kissat.Spec.Limits

public theorem specs_nodup : (Spec.Limits.specs.map SpecEntry.name).Nodup := by decide

public theorem specs_noExit : Spec.Limits.specs.all SpecEntry.noExit = true := rfl

public theorem specs_sigs :
    Spec.Limits.specs.map SpecEntry.sig = Src.Limits.fns.map Fn.sig := by
  decide

public theorem cert : SegCert Spec.Float64.specs Src.Limits.fns Spec.Limits.specs := by
  intro Γ hdeps hrows
  have hFromU64 : Γ.Has "f64u_from_u64" Spec.Float64.f64uFromU64Spec :=
    SpecTable.has_at hdeps 8 rfl (by xfree)
  have hAdd : Γ.Has "f64u_add" Spec.Float64.f64uAddSpec :=
    SpecTable.has_at hdeps 3 rfl (by xfree)
  have hSub : Γ.Has "f64u_sub" Spec.Float64.f64uSubSpec :=
    SpecTable.has_at hdeps 4 rfl (by xfree)
  have hMul : Γ.Has "f64u_mul" Spec.Float64.f64uMulSpec := SpecTable.has_at hdeps 5 rfl (by xfree)
  have hToU64 : Γ.Has "f64u_to_u64" Spec.Float64.f64uToU64Spec :=
    SpecTable.has_at hdeps 9 rfl (by xfree)
  have hLog10 : Γ.Has "f64u_log10_u64" Spec.Float64.f64uLog10U64Spec :=
    SpecTable.has_at hdeps 12 rfl (by xfree)
  have hMax : Γ.Has "kissat_max_u64" maxU64Spec := SpecTable.has_at hrows 8 rfl (by xfree)
  have hGet64 : Γ.Has "kissat_ext_get64" extGet64Spec := SpecTable.has_at hrows 11 rfl (by xfree)
  have hSet64 : Γ.Has "kissat_ext_set64" extSet64Spec := SpecTable.has_at hrows 12 rfl (by xfree)
  have hInit : Γ.Has "kissat_mode_state_init" modeStateInitSpec :=
    SpecTable.has_at hrows 15 rfl (by xfree)
  exact ⟨SpecEntry.Impl.of (kissat_isqrt_wp Γ),
         SpecEntry.Impl.of (kissat_ilog10_wp Γ),
         SpecEntry.Impl.of (kissat_tick_reluctant_wp Γ),
         SpecEntry.Impl.of (kissat_scale_delta_probe_wp Γ hLog10 hSub hMul hAdd hFromU64 hToU64),
         SpecEntry.Impl.of (kissat_update_smooth_wp Γ hFromU64 hSub hMul hAdd),
         SpecEntry.Impl.of (kissat_scale_delta_wp Γ hLog10 hSub hMul hAdd hFromU64 hToU64),
         SpecEntry.Impl.of (kissat_fill_u64_wp Γ),
         SpecEntry.Impl.of (kissat_sort_u32_wp Γ),
         SpecEntry.Impl.of (kissat_max_u64_wp Γ),
         SpecEntry.Impl.of (kissat_elim_delta_ticks_wp Γ hMax),
         SpecEntry.Impl.of (kissat_lcg_next_wp Γ),
         SpecEntry.Impl.of (kissat_ext_get64_wp Γ),
         SpecEntry.Impl.of (kissat_ext_set64_wp Γ),
         SpecEntry.Impl.of (kissat_dec_clause_count_wp Γ),
         SpecEntry.Impl.of (kissat_mark_added_literal_wp Γ hGet64 hSet64),
         SpecEntry.Impl.of (kissat_mode_state_init_wp Γ hGet64 hSet64),
         SpecEntry.Impl.of (kissat_swap_averages_wp Γ hInit hGet64 hSet64),
         ⟨⟩⟩

@[expose] public def subsysCert : SubsystemCert :=
  ⟨Src.Limits.fns, Spec.Limits.specs, Spec.Float64.specs, specs_sigs, specs_noExit, cert⟩

end LeanQbe.T.Examples.Kissat.Proofs.Limits

namespace LeanQbe.T.Examples.Kissat.Proofs.Restart

open LeanQbe.T
open LeanQbe.T.Examples.Kissat
open LeanQbe.T.Examples.Kissat.Proofs.Lib
open LeanQbe.T.Examples.Kissat.Spec.Float64
open LeanQbe.T.Examples.Kissat.Spec.Limits
open LeanQbe.T.Examples.Kissat.Spec.Heap
open LeanQbe.T.Examples.Kissat.Spec.Tiers
open LeanQbe.T.Examples.Kissat.Spec.Decide
open LeanQbe.T.Examples.Kissat.Spec.Restart

/-- Canonical upstream dependency table for `Src.Restart.fns`. -/
@[expose] public def deps : List SpecEntry :=
  Spec.Float64.specs ++ Spec.Limits.specs ++ Spec.Heap.specs ++ Spec.Tiers.specs ++
    Spec.Decide.specs ++ [⟨"kissat_backtrack", [i64, i64], [], backtrackSpec, true⟩]

public theorem specs_nodup : (Spec.Restart.specs.map SpecEntry.name).Nodup := by decide

public theorem specs_noExit : Spec.Restart.specs.all SpecEntry.noExit = true := rfl

public theorem specs_sigs :
    Spec.Restart.specs.map SpecEntry.sig = Src.Restart.fns.map Fn.sig := rfl

/-- Canonical `FrameCalc` segment certificate for `Kissat.Src.Restart` (`3` functions). -/
public theorem cert : SegCert deps Src.Restart.fns Spec.Restart.specs := by
  intro Γ hDeps _
  have hFl : Γ.Sat Spec.Float64.specs := by sat_proj hDeps
  have hLi : Γ.Sat Spec.Limits.specs := by sat_proj hDeps
  have hHe : Γ.Sat Spec.Heap.specs := by sat_proj hDeps
  have hTi : Γ.Sat Spec.Tiers.specs := by sat_proj hDeps
  have hDe : Γ.Sat Spec.Decide.specs := by sat_proj hDeps
  have hSub : Γ.Has "f64u_sub" Spec.Float64.f64uSubSpec := SpecTable.has_at hFl 4 rfl (by xfree)
  have hMul : Γ.Has "f64u_mul" Spec.Float64.f64uMulSpec := SpecTable.has_at hFl 5 rfl (by xfree)
  have hLog : Γ.Has "f64u_log10_u64" Spec.Float64.f64uLog10U64Spec :=
    SpecTable.has_at hFl 12 rfl (by xfree)
  have hTo : Γ.Has "f64u_to_u64" Spec.Float64.f64uToU64Spec := SpecTable.has_at hFl 9 rfl (by xfree)
  have hWm4Get : Γ.Has "kissat_get_watermark4" Spec.Float64.getWatermark4Spec :=
    SpecTable.has_at hFl 14 rfl (by xfree)
  have hWm4Set : Γ.Has "kissat_set_watermark4" Spec.Float64.setWatermark4Spec :=
    SpecTable.has_at hFl 15 rfl (by xfree)
  have hNlog : Γ.Has "kissat_nlogpown" Spec.Float64.kissatNlogpownSpec :=
    SpecTable.has_at hFl 13 rfl (by xfree)
  have hIlog : Γ.Has "kissat_ilog10" ilog10Spec := SpecTable.has_at hLi 1 rfl (by xfree)
  have hGet64 : Γ.Has "kissat_ext_get64" extGet64Spec := SpecTable.has_at hLi 11 rfl (by xfree)
  have hSet64 : Γ.Has "kissat_ext_set64" extSet64Spec := SpecTable.has_at hLi 12 rfl (by xfree)
  have hEmaSwap : Γ.Has "kissat_swap_averages" swapAveragesSpec :=
    SpecTable.has_at hLi 16 rfl (by xfree)
  have hHeapUp : Γ.Has "kissat_bubble_up" Spec.Heap.bubbleUpSpec :=
    SpecTable.has_at hHe 0 rfl (by xfree)
  have hHeapDown : Γ.Has "kissat_bubble_down" Spec.Heap.bubbleDownSpec :=
    SpecTable.has_at hHe 1 rfl (fun _ _ _ _ _ h => h)
  have hHeapPush := SpecTable.has_at hHe 2 rfl (fun _ _ _ _ _ h => h)
  have hSync : Γ.Has "kissat_sync_tier_limits" Spec.Tiers.syncTierLimitsSpec :=
    SpecTable.has_at hTi 3 rfl (by xfree)
  have hDrInit : Γ.Has "kissat_decision_rate_init" Spec.Tiers.decisionRateInitSpec :=
    SpecTable.has_at hTi 15 rfl (by xfree)
  have hNextDec : Γ.Has "kissat_next_decision_variable" nextDecVarSpec :=
    SpecTable.has_at hDe 0 rfl (by xfree)
  have hRandLvl : Γ.Has "kissat_next_random_decision_level" randecVarLvlSpec :=
    SpecTable.has_at hDe 1 rfl (by xfree)
  have hBack : Γ.Has "kissat_backtrack" backtrackSpec :=
    SpecTable.has_at hDeps.right 0 rfl backtrackSpec_xfree
  exact
    ⟨ SpecEntry.Impl.of (kissat_restarting_wp Γ hSub hMul hIlog)
    , SpecEntry.Impl.of (kissat_restart_wp Γ hRandLvl hNextDec hBack)
    , SpecEntry.Impl.of (kissat_switch_search_mode_wp Γ hWm4Get hWm4Set hHeapUp hHeapDown
        hHeapPush hNlog hTo hSync hEmaSwap hDrInit hIlog hGet64 hSet64 hLog hMul)
    , trivial ⟩

@[expose] public def subsysCert : SubsystemCert :=
  ⟨Src.Restart.fns, Spec.Restart.specs, deps, specs_sigs, specs_noExit, cert⟩

end LeanQbe.T.Examples.Kissat.Proofs.Restart
