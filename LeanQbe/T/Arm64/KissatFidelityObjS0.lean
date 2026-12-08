/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.MainCertSegApi
public import LeanQbe.T.Arm64.TargLemmas
public import LeanQbe.T.Examples.Kissat.Build.Oracle.Arm64.Float64
public import LeanQbe.T.Examples.Kissat.Build.Arm64.Float64
public import LeanQbe.T.Examples.Kissat.Build.Arm64.Float64.F64uMul
public import LeanQbe.T.Examples.Kissat.Build.Arm64.Float64.F64uDiv
public import LeanQbe.T.Examples.Kissat.Build.Arm64.Float64.F64uInvU64
public import LeanQbe.T.Examples.Kissat.Build.Arm64.Float64.F64uLog10U64
public import LeanQbe.T.Examples.Kissat.Build.Oracle.Arm64.Dimacs
public import LeanQbe.T.Examples.Kissat.Build.Arm64.Dimacs
public import LeanQbe.T.Examples.Kissat.Build.Arm64.Dimacs.KissatParseHeader
public import LeanQbe.T.Examples.Kissat.Build.Oracle.Arm64.Limits
public import LeanQbe.T.Examples.Kissat.Build.Arm64.Limits
public import LeanQbe.T.Examples.Kissat.Build.Arm64.Limits.KissatScaleDeltaProbe
public import LeanQbe.T.Examples.Kissat.Build.Arm64.Limits.KissatUpdateSmooth
public import LeanQbe.T.Examples.Kissat.Build.Arm64.Limits.KissatModeStateInit
public import LeanQbe.T.Examples.Kissat.Build.Arm64.Limits.KissatSwapAverages
public import LeanQbe.T.Examples.Kissat.Build.Oracle.Arm64.Arena
public import LeanQbe.T.Examples.Kissat.Build.Arm64.Arena
public import LeanQbe.T.Examples.Kissat.Build.Oracle.Arm64.Watch
public import LeanQbe.T.Examples.Kissat.Build.Arm64.Watch
public import LeanQbe.T.Examples.Kissat.Build.Arm64.Watch.KissatVectorRadixSort
public import LeanQbe.T.Examples.Kissat.Build.Arm64.Watch.KissatDefragVectorsImpl
public import LeanQbe.T.Examples.Kissat.Build.Arm64.Watch.KissatPushWatchSlow
public import LeanQbe.T.Examples.Kissat.Build.Arm64.Watch.KissatPushWatchImpl
public import LeanQbe.T.Examples.Kissat.Build.Arm64.Watch.KissatPushWatch
public import LeanQbe.T.Examples.Kissat.Build.Arm64.Watch.KissatUnwatchLarge
public import LeanQbe.T.Examples.Kissat.Build.Arm64.Watch.KissatDeleteBinary
public import LeanQbe.T.Examples.Kissat.Build.Arm64.Watch.KissatPrioritizeBinaries
public import LeanQbe.T.Examples.Kissat.Build.Arm64.Watch.KissatSortBinaryWatches
public import LeanQbe.T.Examples.Kissat.Build.Arm64.Watch.KissatHasTernary
public import LeanQbe.T.Examples.Kissat.Build.Oracle.Arm64.Heap
public import LeanQbe.T.Examples.Kissat.Build.Arm64.Heap
public import LeanQbe.T.Examples.Kissat.Build.Oracle.Arm64.Backtrack
public import LeanQbe.T.Examples.Kissat.Build.Arm64.Backtrack
public import LeanQbe.T.Examples.Kissat.Build.Arm64.Backtrack.KissatDeactivateVariable
public import LeanQbe.T.Examples.Kissat.Build.Arm64.Backtrack.KissatBacktrack
public import LeanQbe.T.Examples.Kissat.Build.Arm64.Backtrack.KissatBacktrackAfterConflict
public import LeanQbe.T.Examples.Kissat.Build.Oracle.Arm64.Clause
public import LeanQbe.T.Examples.Kissat.Build.Arm64.Clause
public import LeanQbe.T.Examples.Kissat.Build.Arm64.Clause.KissatNewClause
public import LeanQbe.T.Examples.Kissat.Build.Oracle.Arm64.Tiers
public import LeanQbe.T.Examples.Kissat.Build.Arm64.Tiers
public import LeanQbe.T.Examples.Kissat.Build.Arm64.Tiers.KissatDecisionRateUpdate
public import LeanQbe.T.Examples.Kissat.Build.Oracle.Arm64.Bump
public import LeanQbe.T.Examples.Kissat.Build.Arm64.Bump
public import LeanQbe.T.Examples.Kissat.Build.Arm64.Bump.KissatSortBumpQueue
public import LeanQbe.T.Examples.Kissat.Build.Arm64.Bump.KissatBumpAnalyzed
public import LeanQbe.T.Examples.Kissat.Build.Oracle.Arm64.Internal
public import LeanQbe.T.Examples.Kissat.Build.Arm64.Internal
public import LeanQbe.T.Examples.Kissat.Build.Arm64.Internal.KissatZeroTablesPart1
public import LeanQbe.T.Examples.Kissat.Build.Arm64.Internal.KissatZeroTablesPart2
public import LeanQbe.T.Examples.Kissat.Build.Arm64.Internal.KissatInitHeader
public import LeanQbe.T.Examples.Kissat.Build.Arm64.Internal.KissatInitStateImpl
public import LeanQbe.T.Examples.Kissat.Build.Oracle.Arm64.PropSearch
public import LeanQbe.T.Examples.Kissat.Build.Arm64.PropSearch
public import LeanQbe.T.Examples.Kissat.Build.Arm64.PropSearch.KissatPropagateIgnoreHot
public import LeanQbe.T.Examples.Kissat.Build.Arm64.PropSearch.KissatSearchPropagate
public import LeanQbe.T.Examples.Kissat.Build.Arm64.PropSearch.KissatPropagateBeyondConflicts
public import LeanQbe.T.Examples.Kissat.Build.Oracle.Arm64.Parse
public import LeanQbe.T.Examples.Kissat.Build.Arm64.Parse
public import LeanQbe.T.Examples.Kissat.Build.Arm64.Parse.KissatParseClause
import LeanQbe.T.FlatLemmas

/-!
# Kissat Hint-Equality Shard `S0` for `Arm64.KissatFidelityObj`
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Arm64.KissatFidelityObjS0

open LeanQbe.T LeanQbe.T.Arm64
open LeanQbe.T.Examples.Kissat.Build
open LeanQbe.T.Examples.Kissat.Build.Arm64

private theorem chunksHints_append {T : Target} {lt : LegalTarget} {exits : List Sym}
    {nX : Nat} :
    ∀ (cs₁ cs₂ : List (CompiledChunk T lt exits nX)),
      chunksHints (cs₁ ++ cs₂) = chunksHints cs₁ ++ chunksHints cs₂
  | [], _ => rfl
  | c :: cs₁, cs₂ => by
    show c.hints ++ chunksHints (cs₁ ++ cs₂) = (c.hints ++ chunksHints cs₁) ++ chunksHints cs₂
    rw [chunksHints_append cs₁ cs₂, List.append_assoc]

private theorem chunksHints_allChunks_nil {T : Target} {lt : LegalTarget} {exits : List Sym}
    {nX maxB : Nat} :
    chunksHints (SegChunks.allChunks ([] : List (SegChunks T lt exits nX maxB))) = [] := rfl

private theorem chunksHints_allChunks_cons {T : Target} {lt : LegalTarget} {exits : List Sym}
    {nX maxB : Nat} (s : SegChunks T lt exits nX maxB)
    (ss : List (SegChunks T lt exits nX maxB)) :
    chunksHints (SegChunks.allChunks (s :: ss)) =
      chunksHints s.chunks ++ chunksHints (SegChunks.allChunks ss) := by
  change chunksHints (s.chunks ++ SegChunks.allChunks ss) = _
  exact chunksHints_append s.chunks (SegChunks.allChunks ss)

private theorem hints_singleton_eq {T : Target} {lt : LegalTarget} {exits : List Sym}
    {nX maxB : Nat} {a : List T.Hints} {s : SegChunks T lt exits nX maxB}
    (ha : a = chunksHints s.chunks) :
    a = chunksHints (SegChunks.allChunks [s]) := by
  rw [chunksHints_allChunks_cons, chunksHints_allChunks_nil, List.append_nil, ha]

private theorem hints_cons_eq {T : Target} {lt : LegalTarget} {exits : List Sym}
    {nX maxB : Nat} {a b : List T.Hints} {s : SegChunks T lt exits nX maxB}
    {ss : List (SegChunks T lt exits nX maxB)}
    (ha : a = chunksHints s.chunks)
    (hb : b = chunksHints (SegChunks.allChunks ss)) :
    a ++ b = chunksHints (SegChunks.allChunks (s :: ss)) := by
  rw [chunksHints_allChunks_cons, ha, hb]

private theorem hints_append_allChunks {T : Target} {lt : LegalTarget} {exits : List Sym}
    {nX maxB : Nat} {a b : List T.Hints} {ss₁ ss₂ : List (SegChunks T lt exits nX maxB)}
    (ha : a = chunksHints (SegChunks.allChunks ss₁))
    (hb : b = chunksHints (SegChunks.allChunks ss₂)) :
    a ++ b = chunksHints (SegChunks.allChunks (ss₁ ++ ss₂)) := by
  rw [SegChunks.allChunks_append, chunksHints_append, ha, hb]

private theorem h_Float64_0 :
    [Oracle.Arm64.Float64.hint_f64u_msb64, Oracle.Arm64.Float64.hint_f64u_round_pack,
      Oracle.Arm64.Float64.hint_f64u_add_slow, Oracle.Arm64.Float64.hint_f64u_add,
      Oracle.Arm64.Float64.hint_f64u_sub] =
      chunksHints Arm64.Float64.cert.part0.chunks := by
  t_kernel_rfl

private theorem h_Float64_1 :
    [Oracle.Arm64.Float64.hint_f64u_mul] =
      chunksHints Arm64.Float64.F64uMul.cert.chunks := by
  t_kernel_rfl

private theorem h_Float64_2 :
    [Oracle.Arm64.Float64.hint_f64u_div] =
      chunksHints Arm64.Float64.F64uDiv.cert.chunks := by
  t_kernel_rfl

private theorem h_Float64_3 :
    [Oracle.Arm64.Float64.hint_f64u_inv_u64] =
      chunksHints Arm64.Float64.F64uInvU64.cert.chunks := by
  t_kernel_rfl

private theorem h_Float64_4 :
    [Oracle.Arm64.Float64.hint_f64u_from_u64, Oracle.Arm64.Float64.hint_f64u_to_u64,
      Oracle.Arm64.Float64.hint_u64_mul128, Oracle.Arm64.Float64.hint_f64s_add] =
      chunksHints Arm64.Float64.cert.part1.chunks := by
  t_kernel_rfl

private theorem h_Float64_5 :
    [Oracle.Arm64.Float64.hint_f64u_log10_u64] =
      chunksHints Arm64.Float64.F64uLog10U64.cert.chunks := by
  t_kernel_rfl

private theorem h_Float64_6 :
    [Oracle.Arm64.Float64.hint_kissat_nlogpown, Oracle.Arm64.Float64.hint_kissat_get_watermark4,
      Oracle.Arm64.Float64.hint_kissat_set_watermark4] =
      chunksHints Arm64.Float64.cert.part2.chunks := by
  t_kernel_rfl

theorem h_sub_Float64 :
    Oracle.Arm64.Float64.hints =
      chunksHints (SegChunks.allChunks
      [Arm64.Float64.cert.part0, Arm64.Float64.F64uMul.cert, Arm64.Float64.F64uDiv.cert,
        Arm64.Float64.F64uInvU64.cert, Arm64.Float64.cert.part1,
        Arm64.Float64.F64uLog10U64.cert, Arm64.Float64.cert.part2]) := by
  change
    [Oracle.Arm64.Float64.hint_f64u_msb64, Oracle.Arm64.Float64.hint_f64u_round_pack,
      Oracle.Arm64.Float64.hint_f64u_add_slow, Oracle.Arm64.Float64.hint_f64u_add,
      Oracle.Arm64.Float64.hint_f64u_sub] ++
    ([Oracle.Arm64.Float64.hint_f64u_mul] ++
    ([Oracle.Arm64.Float64.hint_f64u_div] ++
    ([Oracle.Arm64.Float64.hint_f64u_inv_u64] ++
    ([Oracle.Arm64.Float64.hint_f64u_from_u64, Oracle.Arm64.Float64.hint_f64u_to_u64,
      Oracle.Arm64.Float64.hint_u64_mul128, Oracle.Arm64.Float64.hint_f64s_add] ++
    ([Oracle.Arm64.Float64.hint_f64u_log10_u64] ++
    [Oracle.Arm64.Float64.hint_kissat_nlogpown,
      Oracle.Arm64.Float64.hint_kissat_get_watermark4,
      Oracle.Arm64.Float64.hint_kissat_set_watermark4]
    ))))) = _
  refine hints_cons_eq (T := armTarget) ?_ ?_
  · exact h_Float64_0
  refine hints_cons_eq (T := armTarget) ?_ ?_
  · exact h_Float64_1
  refine hints_cons_eq (T := armTarget) ?_ ?_
  · exact h_Float64_2
  refine hints_cons_eq (T := armTarget) ?_ ?_
  · exact h_Float64_3
  refine hints_cons_eq (T := armTarget) ?_ ?_
  · exact h_Float64_4
  refine hints_cons_eq (T := armTarget) ?_ ?_
  · exact h_Float64_5
  exact hints_singleton_eq (T := armTarget) h_Float64_6

private theorem h_Dimacs_0 :
    [Oracle.Arm64.Dimacs.hint_kissat_is_ws, Oracle.Arm64.Dimacs.hint_kissat_is_digit,
      Oracle.Arm64.Dimacs.hint_kissat_skip_ws_comments,
      Oracle.Arm64.Dimacs.hint_kissat_skip_ws1, Oracle.Arm64.Dimacs.hint_kissat_read_nat] =
      chunksHints Arm64.Dimacs.cert.part0.chunks := by
  t_kernel_rfl

private theorem h_Dimacs_1 :
    [Oracle.Arm64.Dimacs.hint_kissat_parse_header] =
      chunksHints Arm64.Dimacs.KissatParseHeader.cert.chunks := by
  t_kernel_rfl

private theorem h_Dimacs_2 :
    [Oracle.Arm64.Dimacs.hint_kissat_next_lit, Oracle.Arm64.Dimacs.hint_kissat_check_model,
      Oracle.Arm64.Dimacs.hint_kissat_skip_clause] =
      chunksHints Arm64.Dimacs.cert.part1.chunks := by
  t_kernel_rfl

theorem h_sub_Dimacs :
    Oracle.Arm64.Dimacs.hints =
      chunksHints (SegChunks.allChunks
      [Arm64.Dimacs.cert.part0, Arm64.Dimacs.KissatParseHeader.cert,
        Arm64.Dimacs.cert.part1]) := by
  change
    [Oracle.Arm64.Dimacs.hint_kissat_is_ws, Oracle.Arm64.Dimacs.hint_kissat_is_digit,
      Oracle.Arm64.Dimacs.hint_kissat_skip_ws_comments,
      Oracle.Arm64.Dimacs.hint_kissat_skip_ws1, Oracle.Arm64.Dimacs.hint_kissat_read_nat] ++
    ([Oracle.Arm64.Dimacs.hint_kissat_parse_header] ++
    [Oracle.Arm64.Dimacs.hint_kissat_next_lit, Oracle.Arm64.Dimacs.hint_kissat_check_model,
      Oracle.Arm64.Dimacs.hint_kissat_skip_clause]
    ) = _
  refine hints_cons_eq (T := armTarget) ?_ ?_
  · exact h_Dimacs_0
  refine hints_cons_eq (T := armTarget) ?_ ?_
  · exact h_Dimacs_1
  exact hints_singleton_eq (T := armTarget) h_Dimacs_2

private theorem h_Limits_0 :
    [Oracle.Arm64.Limits.hint_kissat_isqrt, Oracle.Arm64.Limits.hint_kissat_ilog10,
      Oracle.Arm64.Limits.hint_kissat_tick_reluctant] =
      chunksHints Arm64.Limits.cert.part0.chunks := by
  t_kernel_rfl

private theorem h_Limits_1 :
    [Oracle.Arm64.Limits.hint_kissat_scale_delta_probe] =
      chunksHints Arm64.Limits.KissatScaleDeltaProbe.cert.chunks := by
  t_kernel_rfl

private theorem h_Limits_2 :
    [Oracle.Arm64.Limits.hint_kissat_update_smooth] =
      chunksHints Arm64.Limits.KissatUpdateSmooth.cert.chunks := by
  t_kernel_rfl

private theorem h_Limits_3 :
    [Oracle.Arm64.Limits.hint_kissat_scale_delta, Oracle.Arm64.Limits.hint_kissat_fill_u64,
      Oracle.Arm64.Limits.hint_kissat_sort_u32, Oracle.Arm64.Limits.hint_kissat_max_u64,
      Oracle.Arm64.Limits.hint_kissat_elim_delta_ticks,
      Oracle.Arm64.Limits.hint_kissat_lcg_next, Oracle.Arm64.Limits.hint_kissat_ext_get64,
      Oracle.Arm64.Limits.hint_kissat_ext_set64,
      Oracle.Arm64.Limits.hint_kissat_dec_clause_count,
      Oracle.Arm64.Limits.hint_kissat_mark_added_literal] =
      chunksHints Arm64.Limits.cert.part1.chunks := by
  t_kernel_rfl

private theorem h_Limits_4 :
    [Oracle.Arm64.Limits.hint_kissat_mode_state_init] =
      chunksHints Arm64.Limits.KissatModeStateInit.cert.chunks := by
  t_kernel_rfl

private theorem h_Limits_5 :
    [Oracle.Arm64.Limits.hint_kissat_swap_averages] =
      chunksHints Arm64.Limits.KissatSwapAverages.cert.chunks := by
  t_kernel_rfl

theorem h_sub_Limits :
    Oracle.Arm64.Limits.hints =
      chunksHints (SegChunks.allChunks
      [Arm64.Limits.cert.part0, Arm64.Limits.KissatScaleDeltaProbe.cert,
        Arm64.Limits.KissatUpdateSmooth.cert, Arm64.Limits.cert.part1,
        Arm64.Limits.KissatModeStateInit.cert, Arm64.Limits.KissatSwapAverages.cert]) := by
  change
    [Oracle.Arm64.Limits.hint_kissat_isqrt, Oracle.Arm64.Limits.hint_kissat_ilog10,
      Oracle.Arm64.Limits.hint_kissat_tick_reluctant] ++
    ([Oracle.Arm64.Limits.hint_kissat_scale_delta_probe] ++
    ([Oracle.Arm64.Limits.hint_kissat_update_smooth] ++
    ([Oracle.Arm64.Limits.hint_kissat_scale_delta, Oracle.Arm64.Limits.hint_kissat_fill_u64,
      Oracle.Arm64.Limits.hint_kissat_sort_u32, Oracle.Arm64.Limits.hint_kissat_max_u64,
      Oracle.Arm64.Limits.hint_kissat_elim_delta_ticks,
      Oracle.Arm64.Limits.hint_kissat_lcg_next, Oracle.Arm64.Limits.hint_kissat_ext_get64,
      Oracle.Arm64.Limits.hint_kissat_ext_set64,
      Oracle.Arm64.Limits.hint_kissat_dec_clause_count,
      Oracle.Arm64.Limits.hint_kissat_mark_added_literal] ++
    ([Oracle.Arm64.Limits.hint_kissat_mode_state_init] ++
    [Oracle.Arm64.Limits.hint_kissat_swap_averages]
    )))) = _
  refine hints_cons_eq (T := armTarget) ?_ ?_
  · exact h_Limits_0
  refine hints_cons_eq (T := armTarget) ?_ ?_
  · exact h_Limits_1
  refine hints_cons_eq (T := armTarget) ?_ ?_
  · exact h_Limits_2
  refine hints_cons_eq (T := armTarget) ?_ ?_
  · exact h_Limits_3
  refine hints_cons_eq (T := armTarget) ?_ ?_
  · exact h_Limits_4
  exact hints_singleton_eq (T := armTarget) h_Limits_5

theorem h_sub_Arena :
    Oracle.Arm64.Arena.hints =
      chunksHints Arm64.Arena.cert.chunks := by
  t_kernel_rfl

private theorem h_Watch_0 :
    [Oracle.Arm64.Watch.hint_kissat_vector_sift] =
      chunksHints Arm64.Watch.cert.part0.chunks := by
  t_kernel_rfl

private theorem h_Watch_1 :
    [Oracle.Arm64.Watch.hint_kissat_vector_radix_sort] =
      chunksHints Arm64.Watch.KissatVectorRadixSort.cert.chunks := by
  t_kernel_rfl

private theorem h_Watch_2 :
    [Oracle.Arm64.Watch.hint_kissat_defrag_vectors_impl] =
      chunksHints Arm64.Watch.KissatDefragVectorsImpl.cert.chunks := by
  t_kernel_rfl

private theorem h_Watch_3 :
    [Oracle.Arm64.Watch.hint_kissat_push_watch_slow] =
      chunksHints Arm64.Watch.KissatPushWatchSlow.cert.chunks := by
  t_kernel_rfl

private theorem h_Watch_4 :
    [Oracle.Arm64.Watch.hint_kissat_push_watch_impl] =
      chunksHints Arm64.Watch.KissatPushWatchImpl.cert.chunks := by
  t_kernel_rfl

private theorem h_Watch_5 :
    [Oracle.Arm64.Watch.hint_kissat_defrag_vectors] =
      chunksHints Arm64.Watch.cert.part1.chunks := by
  t_kernel_rfl

private theorem h_Watch_6 :
    [Oracle.Arm64.Watch.hint_kissat_push_watch] =
      chunksHints Arm64.Watch.KissatPushWatch.cert.chunks := by
  t_kernel_rfl

private theorem h_Watch_7 :
    [Oracle.Arm64.Watch.hint_kissat_pop_watch] =
      chunksHints Arm64.Watch.cert.part2.chunks := by
  t_kernel_rfl

private theorem h_Watch_8 :
    [Oracle.Arm64.Watch.hint_kissat_unwatch_large] =
      chunksHints Arm64.Watch.KissatUnwatchLarge.cert.chunks := by
  t_kernel_rfl

private theorem h_Watch_9 :
    [Oracle.Arm64.Watch.hint_kissat_has_binary,
      Oracle.Arm64.Watch.hint_kissat_remove_binary_watch] =
      chunksHints Arm64.Watch.cert.part3.chunks := by
  t_kernel_rfl

private theorem h_Watch_10 :
    [Oracle.Arm64.Watch.hint_kissat_delete_binary] =
      chunksHints Arm64.Watch.KissatDeleteBinary.cert.chunks := by
  t_kernel_rfl

private theorem h_Watch_11 :
    [Oracle.Arm64.Watch.hint_kissat_prioritize_binaries] =
      chunksHints Arm64.Watch.KissatPrioritizeBinaries.cert.chunks := by
  t_kernel_rfl

private theorem h_Watch_12 :
    [Oracle.Arm64.Watch.hint_kissat_sort_binary_watches] =
      chunksHints Arm64.Watch.KissatSortBinaryWatches.cert.chunks := by
  t_kernel_rfl

private theorem h_Watch_13 :
    [Oracle.Arm64.Watch.hint_kissat_has_ternary] =
      chunksHints Arm64.Watch.KissatHasTernary.cert.chunks := by
  t_kernel_rfl

private theorem h_Watch_14 :
    [Oracle.Arm64.Watch.hint_kissat_factor_unwatch_large,
      Oracle.Arm64.Watch.hint_kissat_factor_flush_large] =
      chunksHints Arm64.Watch.cert.part4.chunks := by
  t_kernel_rfl

theorem h_sub_Watch :
    Oracle.Arm64.Watch.hints =
      chunksHints (SegChunks.allChunks
      [Arm64.Watch.cert.part0, Arm64.Watch.KissatVectorRadixSort.cert,
        Arm64.Watch.KissatDefragVectorsImpl.cert, Arm64.Watch.KissatPushWatchSlow.cert,
        Arm64.Watch.KissatPushWatchImpl.cert, Arm64.Watch.cert.part1,
        Arm64.Watch.KissatPushWatch.cert, Arm64.Watch.cert.part2,
        Arm64.Watch.KissatUnwatchLarge.cert, Arm64.Watch.cert.part3,
        Arm64.Watch.KissatDeleteBinary.cert, Arm64.Watch.KissatPrioritizeBinaries.cert,
        Arm64.Watch.KissatSortBinaryWatches.cert, Arm64.Watch.KissatHasTernary.cert,
        Arm64.Watch.cert.part4]) := by
  change
    [Oracle.Arm64.Watch.hint_kissat_vector_sift] ++
    ([Oracle.Arm64.Watch.hint_kissat_vector_radix_sort] ++
    ([Oracle.Arm64.Watch.hint_kissat_defrag_vectors_impl] ++
    ([Oracle.Arm64.Watch.hint_kissat_push_watch_slow] ++
    ([Oracle.Arm64.Watch.hint_kissat_push_watch_impl] ++
    ([Oracle.Arm64.Watch.hint_kissat_defrag_vectors] ++
    ([Oracle.Arm64.Watch.hint_kissat_push_watch] ++
    ([Oracle.Arm64.Watch.hint_kissat_pop_watch] ++
    ([Oracle.Arm64.Watch.hint_kissat_unwatch_large] ++
    ([Oracle.Arm64.Watch.hint_kissat_has_binary,
      Oracle.Arm64.Watch.hint_kissat_remove_binary_watch] ++
    ([Oracle.Arm64.Watch.hint_kissat_delete_binary] ++
    ([Oracle.Arm64.Watch.hint_kissat_prioritize_binaries] ++
    ([Oracle.Arm64.Watch.hint_kissat_sort_binary_watches] ++
    ([Oracle.Arm64.Watch.hint_kissat_has_ternary] ++
    [Oracle.Arm64.Watch.hint_kissat_factor_unwatch_large,
      Oracle.Arm64.Watch.hint_kissat_factor_flush_large]
    ))))))))))))) = _
  refine hints_cons_eq (T := armTarget) ?_ ?_
  · exact h_Watch_0
  refine hints_cons_eq (T := armTarget) ?_ ?_
  · exact h_Watch_1
  refine hints_cons_eq (T := armTarget) ?_ ?_
  · exact h_Watch_2
  refine hints_cons_eq (T := armTarget) ?_ ?_
  · exact h_Watch_3
  refine hints_cons_eq (T := armTarget) ?_ ?_
  · exact h_Watch_4
  refine hints_cons_eq (T := armTarget) ?_ ?_
  · exact h_Watch_5
  refine hints_cons_eq (T := armTarget) ?_ ?_
  · exact h_Watch_6
  refine hints_cons_eq (T := armTarget) ?_ ?_
  · exact h_Watch_7
  refine hints_cons_eq (T := armTarget) ?_ ?_
  · exact h_Watch_8
  refine hints_cons_eq (T := armTarget) ?_ ?_
  · exact h_Watch_9
  refine hints_cons_eq (T := armTarget) ?_ ?_
  · exact h_Watch_10
  refine hints_cons_eq (T := armTarget) ?_ ?_
  · exact h_Watch_11
  refine hints_cons_eq (T := armTarget) ?_ ?_
  · exact h_Watch_12
  refine hints_cons_eq (T := armTarget) ?_ ?_
  · exact h_Watch_13
  exact hints_singleton_eq (T := armTarget) h_Watch_14

theorem h_sub_Heap :
    Oracle.Arm64.Heap.hints =
      chunksHints Arm64.Heap.cert.chunks := by
  t_kernel_rfl

private theorem h_Backtrack_0 :
    [Oracle.Arm64.Backtrack.hint_kissat_deactivate_variable] =
      chunksHints Arm64.Backtrack.KissatDeactivateVariable.cert.chunks := by
  t_kernel_rfl

private theorem h_Backtrack_1 :
    [Oracle.Arm64.Backtrack.hint_kissat_assign_at_level,
      Oracle.Arm64.Backtrack.hint_kissat_assign,
      Oracle.Arm64.Backtrack.hint_kissat_update_target_and_best_phases,
      Oracle.Arm64.Backtrack.hint_kissat_backtrack_without_updating_phases] =
      chunksHints Arm64.Backtrack.cert.part0.chunks := by
  t_kernel_rfl

private theorem h_Backtrack_2 :
    [Oracle.Arm64.Backtrack.hint_kissat_backtrack] =
      chunksHints Arm64.Backtrack.KissatBacktrack.cert.chunks := by
  t_kernel_rfl

private theorem h_Backtrack_3 :
    [Oracle.Arm64.Backtrack.hint_kissat_backtrack_after_conflict] =
      chunksHints Arm64.Backtrack.KissatBacktrackAfterConflict.cert.chunks := by
  t_kernel_rfl

theorem h_sub_Backtrack :
    Oracle.Arm64.Backtrack.hints =
      chunksHints (SegChunks.allChunks
      [Arm64.Backtrack.KissatDeactivateVariable.cert, Arm64.Backtrack.cert.part0,
        Arm64.Backtrack.KissatBacktrack.cert,
        Arm64.Backtrack.KissatBacktrackAfterConflict.cert]) := by
  change
    [Oracle.Arm64.Backtrack.hint_kissat_deactivate_variable] ++
    ([Oracle.Arm64.Backtrack.hint_kissat_assign_at_level,
      Oracle.Arm64.Backtrack.hint_kissat_assign,
      Oracle.Arm64.Backtrack.hint_kissat_update_target_and_best_phases,
      Oracle.Arm64.Backtrack.hint_kissat_backtrack_without_updating_phases] ++
    ([Oracle.Arm64.Backtrack.hint_kissat_backtrack] ++
    [Oracle.Arm64.Backtrack.hint_kissat_backtrack_after_conflict]
    )) = _
  refine hints_cons_eq (T := armTarget) ?_ ?_
  · exact h_Backtrack_0
  refine hints_cons_eq (T := armTarget) ?_ ?_
  · exact h_Backtrack_1
  refine hints_cons_eq (T := armTarget) ?_ ?_
  · exact h_Backtrack_2
  exact hints_singleton_eq (T := armTarget) h_Backtrack_3

private theorem h_Clause_0 :
    [Oracle.Arm64.Clause.hint_kissat_new_clause] =
      chunksHints Arm64.Clause.KissatNewClause.cert.chunks := by
  t_kernel_rfl

private theorem h_Clause_1 :
    [Oracle.Arm64.Clause.hint_kissat_new_binary_clause_impl,
      Oracle.Arm64.Clause.hint_kissat_new_binary_clause_raw,
      Oracle.Arm64.Clause.hint_kissat_new_binary_clause,
      Oracle.Arm64.Clause.hint_kissat_assign_unit] =
      chunksHints Arm64.Clause.cert.part0.chunks := by
  t_kernel_rfl

theorem h_sub_Clause :
    Oracle.Arm64.Clause.hints =
      chunksHints (SegChunks.allChunks
      [Arm64.Clause.KissatNewClause.cert, Arm64.Clause.cert.part0]) := by
  change
    [Oracle.Arm64.Clause.hint_kissat_new_clause] ++
    [Oracle.Arm64.Clause.hint_kissat_new_binary_clause_impl,
      Oracle.Arm64.Clause.hint_kissat_new_binary_clause_raw,
      Oracle.Arm64.Clause.hint_kissat_new_binary_clause,
      Oracle.Arm64.Clause.hint_kissat_assign_unit] = _
  refine hints_cons_eq (T := armTarget) ?_ ?_
  · exact h_Clause_0
  exact hints_singleton_eq (T := armTarget) h_Clause_1

private theorem h_Tiers_0 :
    [Oracle.Arm64.Tiers.hint_kissat_tiers_init,
      Oracle.Arm64.Tiers.hint_kissat_tiers_ensure_init,
      Oracle.Arm64.Tiers.hint_kissat_add_ticks, Oracle.Arm64.Tiers.hint_kissat_sync_tier_limits,
      Oracle.Arm64.Tiers.hint_kissat_compute_tier_limits_mode,
      Oracle.Arm64.Tiers.hint_kissat_compute_and_set_tier_limits,
      Oracle.Arm64.Tiers.hint_kissat_update_tier_limits,
      Oracle.Arm64.Tiers.hint_kissat_record_glue_used,
      Oracle.Arm64.Tiers.hint_kissat_get_tier1_limit,
      Oracle.Arm64.Tiers.hint_kissat_get_tier2_limit, Oracle.Arm64.Tiers.hint_kissat_delaying,
      Oracle.Arm64.Tiers.hint_kissat_bump_delay, Oracle.Arm64.Tiers.hint_kissat_reduce_delay,
      Oracle.Arm64.Tiers.hint_kissat_get_watermark,
      Oracle.Arm64.Tiers.hint_kissat_set_watermark,
      Oracle.Arm64.Tiers.hint_kissat_decision_rate_init] =
      chunksHints Arm64.Tiers.cert.part0.chunks := by
  t_kernel_rfl

private theorem h_Tiers_1 :
    [Oracle.Arm64.Tiers.hint_kissat_decision_rate_update] =
      chunksHints Arm64.Tiers.KissatDecisionRateUpdate.cert.chunks := by
  t_kernel_rfl

private theorem h_Tiers_2 :
    [Oracle.Arm64.Tiers.hint_kissat_decision_rate_allow] =
      chunksHints Arm64.Tiers.cert.part1.chunks := by
  t_kernel_rfl

theorem h_sub_Tiers :
    Oracle.Arm64.Tiers.hints =
      chunksHints (SegChunks.allChunks
      [Arm64.Tiers.cert.part0, Arm64.Tiers.KissatDecisionRateUpdate.cert,
        Arm64.Tiers.cert.part1]) := by
  change
    [Oracle.Arm64.Tiers.hint_kissat_tiers_init,
      Oracle.Arm64.Tiers.hint_kissat_tiers_ensure_init,
      Oracle.Arm64.Tiers.hint_kissat_add_ticks,
      Oracle.Arm64.Tiers.hint_kissat_sync_tier_limits,
      Oracle.Arm64.Tiers.hint_kissat_compute_tier_limits_mode,
      Oracle.Arm64.Tiers.hint_kissat_compute_and_set_tier_limits,
      Oracle.Arm64.Tiers.hint_kissat_update_tier_limits,
      Oracle.Arm64.Tiers.hint_kissat_record_glue_used,
      Oracle.Arm64.Tiers.hint_kissat_get_tier1_limit,
      Oracle.Arm64.Tiers.hint_kissat_get_tier2_limit,
      Oracle.Arm64.Tiers.hint_kissat_delaying, Oracle.Arm64.Tiers.hint_kissat_bump_delay,
      Oracle.Arm64.Tiers.hint_kissat_reduce_delay,
      Oracle.Arm64.Tiers.hint_kissat_get_watermark,
      Oracle.Arm64.Tiers.hint_kissat_set_watermark,
      Oracle.Arm64.Tiers.hint_kissat_decision_rate_init] ++
    ([Oracle.Arm64.Tiers.hint_kissat_decision_rate_update] ++
    [Oracle.Arm64.Tiers.hint_kissat_decision_rate_allow]
    ) = _
  refine hints_cons_eq (T := armTarget) ?_ ?_
  · exact h_Tiers_0
  refine hints_cons_eq (T := armTarget) ?_ ?_
  · exact h_Tiers_1
  exact hints_singleton_eq (T := armTarget) h_Tiers_2

private theorem h_Bump_0 :
    [Oracle.Arm64.Bump.hint_kissat_rescale_scores_impl,
      Oracle.Arm64.Bump.hint_kissat_rescale_scores, Oracle.Arm64.Bump.hint_kissat_bump_variable,
      Oracle.Arm64.Bump.hint_kissat_bump_score_increment,
      Oracle.Arm64.Bump.hint_kissat_reassign_queue_stamps,
      Oracle.Arm64.Bump.hint_kissat_move_to_front,
      Oracle.Arm64.Bump.hint_kissat_bump_queue_sift] =
      chunksHints Arm64.Bump.cert.part0.chunks := by
  t_kernel_rfl

private theorem h_Bump_1 :
    [Oracle.Arm64.Bump.hint_kissat_sort_bump_queue] =
      chunksHints Arm64.Bump.KissatSortBumpQueue.cert.chunks := by
  t_kernel_rfl

private theorem h_Bump_2 :
    [Oracle.Arm64.Bump.hint_kissat_bump_analyzed] =
      chunksHints Arm64.Bump.KissatBumpAnalyzed.cert.chunks := by
  t_kernel_rfl

theorem h_sub_Bump :
    Oracle.Arm64.Bump.hints =
      chunksHints (SegChunks.allChunks
      [Arm64.Bump.cert.part0, Arm64.Bump.KissatSortBumpQueue.cert,
        Arm64.Bump.KissatBumpAnalyzed.cert]) := by
  change
    [Oracle.Arm64.Bump.hint_kissat_rescale_scores_impl,
      Oracle.Arm64.Bump.hint_kissat_rescale_scores,
      Oracle.Arm64.Bump.hint_kissat_bump_variable,
      Oracle.Arm64.Bump.hint_kissat_bump_score_increment,
      Oracle.Arm64.Bump.hint_kissat_reassign_queue_stamps,
      Oracle.Arm64.Bump.hint_kissat_move_to_front,
      Oracle.Arm64.Bump.hint_kissat_bump_queue_sift] ++
    ([Oracle.Arm64.Bump.hint_kissat_sort_bump_queue] ++
    [Oracle.Arm64.Bump.hint_kissat_bump_analyzed]
    ) = _
  refine hints_cons_eq (T := armTarget) ?_ ?_
  · exact h_Bump_0
  refine hints_cons_eq (T := armTarget) ?_ ?_
  · exact h_Bump_1
  exact hints_singleton_eq (T := armTarget) h_Bump_2

private theorem h_Internal_0 :
    [Oracle.Arm64.Internal.hint_kissat_zero_tables_part1] =
      chunksHints Arm64.Internal.KissatZeroTablesPart1.cert.chunks := by
  t_kernel_rfl

private theorem h_Internal_1 :
    [Oracle.Arm64.Internal.hint_kissat_zero_tables_part2] =
      chunksHints Arm64.Internal.KissatZeroTablesPart2.cert.chunks := by
  t_kernel_rfl

private theorem h_Internal_2 :
    [Oracle.Arm64.Internal.hint_kissat_fixed_bytes, Oracle.Arm64.Internal.hint_kissat_init_ptrs] =
      chunksHints Arm64.Internal.cert.part0.chunks := by
  t_kernel_rfl

private theorem h_Internal_3 :
    [Oracle.Arm64.Internal.hint_kissat_init_header] =
      chunksHints Arm64.Internal.KissatInitHeader.cert.chunks := by
  t_kernel_rfl

private theorem h_Internal_4 :
    [Oracle.Arm64.Internal.hint_kissat_calc_max_vars,
      Oracle.Arm64.Internal.hint_kissat_calc_extend_cap,
      Oracle.Arm64.Internal.hint_kissat_calc_scratch_cap,
      Oracle.Arm64.Internal.hint_kissat_init_arenas] =
      chunksHints Arm64.Internal.cert.part1.chunks := by
  t_kernel_rfl

private theorem h_Internal_5 :
    [Oracle.Arm64.Internal.hint_kissat_init_state_impl] =
      chunksHints Arm64.Internal.KissatInitStateImpl.cert.chunks := by
  t_kernel_rfl

private theorem h_Internal_6 :
    [Oracle.Arm64.Internal.hint_kissat_init_state,
      Oracle.Arm64.Internal.hint_kissat_init_workspace,
      Oracle.Arm64.Internal.hint_kissat_init_fresh_variable,
      Oracle.Arm64.Internal.hint_kissat_classify] =
      chunksHints Arm64.Internal.cert.part2.chunks := by
  t_kernel_rfl

theorem h_sub_Internal :
    Oracle.Arm64.Internal.hints =
      chunksHints (SegChunks.allChunks
      [Arm64.Internal.KissatZeroTablesPart1.cert, Arm64.Internal.KissatZeroTablesPart2.cert,
        Arm64.Internal.cert.part0, Arm64.Internal.KissatInitHeader.cert,
        Arm64.Internal.cert.part1, Arm64.Internal.KissatInitStateImpl.cert,
        Arm64.Internal.cert.part2]) := by
  change
    [Oracle.Arm64.Internal.hint_kissat_zero_tables_part1] ++
    ([Oracle.Arm64.Internal.hint_kissat_zero_tables_part2] ++
    ([Oracle.Arm64.Internal.hint_kissat_fixed_bytes,
      Oracle.Arm64.Internal.hint_kissat_init_ptrs] ++
    ([Oracle.Arm64.Internal.hint_kissat_init_header] ++
    ([Oracle.Arm64.Internal.hint_kissat_calc_max_vars,
      Oracle.Arm64.Internal.hint_kissat_calc_extend_cap,
      Oracle.Arm64.Internal.hint_kissat_calc_scratch_cap,
      Oracle.Arm64.Internal.hint_kissat_init_arenas] ++
    ([Oracle.Arm64.Internal.hint_kissat_init_state_impl] ++
    [Oracle.Arm64.Internal.hint_kissat_init_state,
      Oracle.Arm64.Internal.hint_kissat_init_workspace,
      Oracle.Arm64.Internal.hint_kissat_init_fresh_variable,
      Oracle.Arm64.Internal.hint_kissat_classify]
    ))))) = _
  refine hints_cons_eq (T := armTarget) ?_ ?_
  · exact h_Internal_0
  refine hints_cons_eq (T := armTarget) ?_ ?_
  · exact h_Internal_1
  refine hints_cons_eq (T := armTarget) ?_ ?_
  · exact h_Internal_2
  refine hints_cons_eq (T := armTarget) ?_ ?_
  · exact h_Internal_3
  refine hints_cons_eq (T := armTarget) ?_ ?_
  · exact h_Internal_4
  refine hints_cons_eq (T := armTarget) ?_ ?_
  · exact h_Internal_5
  exact hints_singleton_eq (T := armTarget) h_Internal_6

private theorem h_PropSearch_0 :
    [Oracle.Arm64.PropSearch.hint_kissat_propagate_watch_overflow,
      Oracle.Arm64.PropSearch.hint_kissat_flush_delayed_slow,
      Oracle.Arm64.PropSearch.hint_kissat_flush_delayed_watches] =
      chunksHints Arm64.PropSearch.cert.part0.chunks := by
  t_kernel_rfl

private theorem h_PropSearch_1 :
    [Oracle.Arm64.PropSearch.hint_kissat_propagate_ignore_hot] =
      chunksHints Arm64.PropSearch.KissatPropagateIgnoreHot.cert.chunks := by
  t_kernel_rfl

private theorem h_PropSearch_2 :
    [Oracle.Arm64.PropSearch.hint_kissat_propagate_ignore] =
      chunksHints Arm64.PropSearch.cert.part1.chunks := by
  t_kernel_rfl

private theorem h_PropSearch_3 :
    [Oracle.Arm64.PropSearch.hint_kissat_search_propagate] =
      chunksHints Arm64.PropSearch.KissatSearchPropagate.cert.chunks := by
  t_kernel_rfl

private theorem h_PropSearch_4 :
    [Oracle.Arm64.PropSearch.hint_kissat_flush_trail] =
      chunksHints Arm64.PropSearch.cert.part2.chunks := by
  t_kernel_rfl

private theorem h_PropSearch_5 :
    [Oracle.Arm64.PropSearch.hint_kissat_propagate_beyond_conflicts] =
      chunksHints Arm64.PropSearch.KissatPropagateBeyondConflicts.cert.chunks := by
  t_kernel_rfl

theorem h_sub_PropSearch :
    Oracle.Arm64.PropSearch.hints =
      chunksHints (SegChunks.allChunks
      [Arm64.PropSearch.cert.part0, Arm64.PropSearch.KissatPropagateIgnoreHot.cert,
        Arm64.PropSearch.cert.part1, Arm64.PropSearch.KissatSearchPropagate.cert,
        Arm64.PropSearch.cert.part2, Arm64.PropSearch.KissatPropagateBeyondConflicts.cert]) := by
  change
    [Oracle.Arm64.PropSearch.hint_kissat_propagate_watch_overflow,
      Oracle.Arm64.PropSearch.hint_kissat_flush_delayed_slow,
      Oracle.Arm64.PropSearch.hint_kissat_flush_delayed_watches] ++
    ([Oracle.Arm64.PropSearch.hint_kissat_propagate_ignore_hot] ++
    ([Oracle.Arm64.PropSearch.hint_kissat_propagate_ignore] ++
    ([Oracle.Arm64.PropSearch.hint_kissat_search_propagate] ++
    ([Oracle.Arm64.PropSearch.hint_kissat_flush_trail] ++
    [Oracle.Arm64.PropSearch.hint_kissat_propagate_beyond_conflicts]
    )))) = _
  refine hints_cons_eq (T := armTarget) ?_ ?_
  · exact h_PropSearch_0
  refine hints_cons_eq (T := armTarget) ?_ ?_
  · exact h_PropSearch_1
  refine hints_cons_eq (T := armTarget) ?_ ?_
  · exact h_PropSearch_2
  refine hints_cons_eq (T := armTarget) ?_ ?_
  · exact h_PropSearch_3
  refine hints_cons_eq (T := armTarget) ?_ ?_
  · exact h_PropSearch_4
  exact hints_singleton_eq (T := armTarget) h_PropSearch_5

private theorem h_Parse_0 :
    [Oracle.Arm64.Parse.hint_kissat_activate_literal] =
      chunksHints Arm64.Parse.cert.part0.chunks := by
  t_kernel_rfl

private theorem h_Parse_1 :
    [Oracle.Arm64.Parse.hint_kissat_parse_clause] =
      chunksHints Arm64.Parse.KissatParseClause.cert.chunks := by
  t_kernel_rfl

private theorem h_Parse_2 :
    [Oracle.Arm64.Parse.hint_kissat_tumble_finish,
      Oracle.Arm64.Parse.hint_kissat_parse_dimacs_body_impl,
      Oracle.Arm64.Parse.hint_kissat_parse_dimacs_body] =
      chunksHints Arm64.Parse.cert.part1.chunks := by
  t_kernel_rfl

theorem h_sub_Parse :
    Oracle.Arm64.Parse.hints =
      chunksHints (SegChunks.allChunks
      [Arm64.Parse.cert.part0, Arm64.Parse.KissatParseClause.cert, Arm64.Parse.cert.part1]) := by
  change
    [Oracle.Arm64.Parse.hint_kissat_activate_literal] ++
    ([Oracle.Arm64.Parse.hint_kissat_parse_clause] ++
    [Oracle.Arm64.Parse.hint_kissat_tumble_finish,
      Oracle.Arm64.Parse.hint_kissat_parse_dimacs_body_impl,
      Oracle.Arm64.Parse.hint_kissat_parse_dimacs_body]
    ) = _
  refine hints_cons_eq (T := armTarget) ?_ ?_
  · exact h_Parse_0
  refine hints_cons_eq (T := armTarget) ?_ ?_
  · exact h_Parse_1
  exact hints_singleton_eq (T := armTarget) h_Parse_2

end LeanQbe.T.Arm64.KissatFidelityObjS0
