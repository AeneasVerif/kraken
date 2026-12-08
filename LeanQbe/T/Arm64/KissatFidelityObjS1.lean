/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.MainCertSegApi
public import LeanQbe.T.Arm64.TargLemmas
public import LeanQbe.T.Examples.Kissat.Build.Oracle.Arm64.Collect
public import LeanQbe.T.Examples.Kissat.Build.Arm64.Collect
public import LeanQbe.T.Examples.Kissat.Build.Arm64.Collect.KissatFlushBinaryWatchesRange
public import LeanQbe.T.Examples.Kissat.Build.Arm64.Collect.KissatRewatchClausesRange
public import LeanQbe.T.Examples.Kissat.Build.Arm64.Collect.KissatWatchLargeClauses
public import LeanQbe.T.Examples.Kissat.Build.Arm64.Collect.KissatFlushLargeWatchesDedup
public import LeanQbe.T.Examples.Kissat.Build.Arm64.Collect.KissatFlushBinaryWatchesImpl
public import LeanQbe.T.Examples.Kissat.Build.Arm64.Collect.KissatSparseSweepClause
public import LeanQbe.T.Examples.Kissat.Build.Arm64.Collect.KissatMoveRedundantBuffered
public import LeanQbe.T.Examples.Kissat.Build.Arm64.Collect.KissatSparseCollectImpl
public import LeanQbe.T.Examples.Kissat.Build.Arm64.Collect.KissatDenseCollect
public import LeanQbe.T.Examples.Kissat.Build.Oracle.Arm64.Compact
public import LeanQbe.T.Examples.Kissat.Build.Arm64.Compact
public import LeanQbe.T.Examples.Kissat.Build.Arm64.Compact.KissatCompactBinaries
public import LeanQbe.T.Examples.Kissat.Build.Arm64.Compact.KissatCompactArena
public import LeanQbe.T.Examples.Kissat.Build.Arm64.Compact.KissatCompactVariables
public import LeanQbe.T.Examples.Kissat.Build.Arm64.Compact.KissatCompactQueue
public import LeanQbe.T.Examples.Kissat.Build.Arm64.Compact.KissatCompact
public import LeanQbe.T.Examples.Kissat.Build.Oracle.Arm64.Reduce
public import LeanQbe.T.Examples.Kissat.Build.Arm64.Reduce
public import LeanQbe.T.Examples.Kissat.Build.Arm64.Reduce.KissatSortReducibles
public import LeanQbe.T.Examples.Kissat.Build.Arm64.Reduce.KissatReduce
public import LeanQbe.T.Examples.Kissat.Build.Oracle.Arm64.Deduce
public import LeanQbe.T.Examples.Kissat.Build.Arm64.Deduce
public import LeanQbe.T.Examples.Kissat.Build.Arm64.Deduce.KissatAnalyzeReason
public import LeanQbe.T.Examples.Kissat.Build.Arm64.Deduce.KissatLargeOnTheFlyStrengthen
public import LeanQbe.T.Examples.Kissat.Build.Arm64.Deduce.KissatDeduceFirstUipClause
public import LeanQbe.T.Examples.Kissat.Build.Oracle.Arm64.Minimize
public import LeanQbe.T.Examples.Kissat.Build.Arm64.Minimize
public import LeanQbe.T.Examples.Kissat.Build.Arm64.Minimize.KissatSortDeducedClause
public import LeanQbe.T.Examples.Kissat.Build.Arm64.Minimize.KissatShrinkBlock
public import LeanQbe.T.Examples.Kissat.Build.Arm64.Minimize.KissatShrinkAndMinimizeImpl
public import LeanQbe.T.Examples.Kissat.Build.Oracle.Arm64.Learn
public import LeanQbe.T.Examples.Kissat.Build.Arm64.Learn
public import LeanQbe.T.Examples.Kissat.Build.Arm64.Learn.KissatOneLiteralOnConflictLevel
public import LeanQbe.T.Examples.Kissat.Build.Arm64.Learn.KissatLearnClause
public import LeanQbe.T.Examples.Kissat.Build.Oracle.Arm64.Analyze
public import LeanQbe.T.Examples.Kissat.Build.Arm64.Analyze
public import LeanQbe.T.Examples.Kissat.Build.Arm64.Analyze.KissatAnalyzeFailedLiteral
public import LeanQbe.T.Examples.Kissat.Build.Arm64.Analyze.KissatAnalyzeReasonSideLiterals
public import LeanQbe.T.Examples.Kissat.Build.Oracle.Arm64.Decide
public import LeanQbe.T.Examples.Kissat.Build.Arm64.Decide
public import LeanQbe.T.Examples.Kissat.Build.Arm64.Decide.KissatDecide
public import LeanQbe.T.Examples.Kissat.Build.Oracle.Arm64.Restart
public import LeanQbe.T.Examples.Kissat.Build.Arm64.Restart
public import LeanQbe.T.Examples.Kissat.Build.Arm64.Restart.KissatSwitchSearchMode
public import LeanQbe.T.Examples.Kissat.Build.Oracle.Arm64.Extend
public import LeanQbe.T.Examples.Kissat.Build.Arm64.Extend
public import LeanQbe.T.Examples.Kissat.Build.Arm64.Extend.KissatUnpermuteModel
public import LeanQbe.T.Examples.Kissat.Build.Oracle.Arm64.Lucky
public import LeanQbe.T.Examples.Kissat.Build.Arm64.Lucky
public import LeanQbe.T.Examples.Kissat.Build.Arm64.Lucky.KissatLuckyOrder
public import LeanQbe.T.Examples.Kissat.Build.Arm64.Lucky.KissatLuckyPolar
import LeanQbe.T.FlatLemmas

/-!
# Kissat Hint-Equality Shard `S1` for `Arm64.KissatFidelityObj`
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Arm64.KissatFidelityObjS1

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

private theorem h_Collect_0 :
    [Oracle.Arm64.Collect.hint_kissat_collect_lit_rank] =
      chunksHints Arm64.Collect.cert.part0.chunks := by
  t_kernel_rfl

private theorem h_Collect_1 :
    [Oracle.Arm64.Collect.hint_kissat_flush_binary_watches_range] =
      chunksHints Arm64.Collect.KissatFlushBinaryWatchesRange.cert.chunks := by
  t_kernel_rfl

private theorem h_Collect_2 :
    [Oracle.Arm64.Collect.hint_kissat_rewatch_clauses_range] =
      chunksHints Arm64.Collect.KissatRewatchClausesRange.cert.chunks := by
  t_kernel_rfl

private theorem h_Collect_3 :
    [Oracle.Arm64.Collect.hint_kissat_rewatch_arena_impl] =
      chunksHints Arm64.Collect.cert.part1.chunks := by
  t_kernel_rfl

private theorem h_Collect_4 :
    [Oracle.Arm64.Collect.hint_kissat_watch_large_clauses] =
      chunksHints Arm64.Collect.KissatWatchLargeClauses.cert.chunks := by
  t_kernel_rfl

private theorem h_Collect_5 :
    [Oracle.Arm64.Collect.hint_kissat_flush_large_connected] =
      chunksHints Arm64.Collect.cert.part2.chunks := by
  t_kernel_rfl

private theorem h_Collect_6 :
    [Oracle.Arm64.Collect.hint_kissat_flush_large_watches_dedup] =
      chunksHints Arm64.Collect.KissatFlushLargeWatchesDedup.cert.chunks := by
  t_kernel_rfl

private theorem h_Collect_7 :
    [Oracle.Arm64.Collect.hint_kissat_flush_elim_large_clauses] =
      chunksHints Arm64.Collect.cert.part3.chunks := by
  t_kernel_rfl

private theorem h_Collect_8 :
    [Oracle.Arm64.Collect.hint_kissat_flush_binary_watches_impl] =
      chunksHints Arm64.Collect.KissatFlushBinaryWatchesImpl.cert.chunks := by
  t_kernel_rfl

private theorem h_Collect_9 :
    [Oracle.Arm64.Collect.hint_kissat_flush_binary_watches] =
      chunksHints Arm64.Collect.cert.part4.chunks := by
  t_kernel_rfl

private theorem h_Collect_10 :
    [Oracle.Arm64.Collect.hint_kissat_sparse_sweep_clause] =
      chunksHints Arm64.Collect.KissatSparseSweepClause.cert.chunks := by
  t_kernel_rfl

private theorem h_Collect_11 :
    [Oracle.Arm64.Collect.hint_kissat_rewatch_arena,
      Oracle.Arm64.Collect.hint_kissat_move_redundant_pass2] =
      chunksHints Arm64.Collect.cert.part5.chunks := by
  t_kernel_rfl

private theorem h_Collect_12 :
    [Oracle.Arm64.Collect.hint_kissat_move_redundant_buffered] =
      chunksHints Arm64.Collect.KissatMoveRedundantBuffered.cert.chunks := by
  t_kernel_rfl

private theorem h_Collect_13 :
    [Oracle.Arm64.Collect.hint_kissat_move_redundant_clauses_to_end] =
      chunksHints Arm64.Collect.cert.part6.chunks := by
  t_kernel_rfl

private theorem h_Collect_14 :
    [Oracle.Arm64.Collect.hint_kissat_sparse_collect_impl] =
      chunksHints Arm64.Collect.KissatSparseCollectImpl.cert.chunks := by
  t_kernel_rfl

private theorem h_Collect_15 :
    [Oracle.Arm64.Collect.hint_kissat_mark_reason_clauses_impl,
      Oracle.Arm64.Collect.hint_kissat_sparse_collect_reduce,
      Oracle.Arm64.Collect.hint_kissat_sparse_collect] =
      chunksHints Arm64.Collect.cert.part7.chunks := by
  t_kernel_rfl

private theorem h_Collect_16 :
    [Oracle.Arm64.Collect.hint_kissat_dense_collect] =
      chunksHints Arm64.Collect.KissatDenseCollect.cert.chunks := by
  t_kernel_rfl

private theorem h_Collect_17 :
    [Oracle.Arm64.Collect.hint_kissat_mark_reason_clauses] =
      chunksHints Arm64.Collect.cert.part8.chunks := by
  t_kernel_rfl

theorem h_sub_Collect :
    Oracle.Arm64.Collect.hints =
      chunksHints (SegChunks.allChunks
      [Arm64.Collect.cert.part0, Arm64.Collect.KissatFlushBinaryWatchesRange.cert,
        Arm64.Collect.KissatRewatchClausesRange.cert, Arm64.Collect.cert.part1,
        Arm64.Collect.KissatWatchLargeClauses.cert, Arm64.Collect.cert.part2,
        Arm64.Collect.KissatFlushLargeWatchesDedup.cert, Arm64.Collect.cert.part3,
        Arm64.Collect.KissatFlushBinaryWatchesImpl.cert, Arm64.Collect.cert.part4,
        Arm64.Collect.KissatSparseSweepClause.cert, Arm64.Collect.cert.part5,
        Arm64.Collect.KissatMoveRedundantBuffered.cert, Arm64.Collect.cert.part6,
        Arm64.Collect.KissatSparseCollectImpl.cert, Arm64.Collect.cert.part7,
        Arm64.Collect.KissatDenseCollect.cert, Arm64.Collect.cert.part8]) := by
  change
    [Oracle.Arm64.Collect.hint_kissat_collect_lit_rank] ++
    ([Oracle.Arm64.Collect.hint_kissat_flush_binary_watches_range] ++
    ([Oracle.Arm64.Collect.hint_kissat_rewatch_clauses_range] ++
    ([Oracle.Arm64.Collect.hint_kissat_rewatch_arena_impl] ++
    ([Oracle.Arm64.Collect.hint_kissat_watch_large_clauses] ++
    ([Oracle.Arm64.Collect.hint_kissat_flush_large_connected] ++
    ([Oracle.Arm64.Collect.hint_kissat_flush_large_watches_dedup] ++
    ([Oracle.Arm64.Collect.hint_kissat_flush_elim_large_clauses] ++
    ([Oracle.Arm64.Collect.hint_kissat_flush_binary_watches_impl] ++
    ([Oracle.Arm64.Collect.hint_kissat_flush_binary_watches] ++
    ([Oracle.Arm64.Collect.hint_kissat_sparse_sweep_clause] ++
    ([Oracle.Arm64.Collect.hint_kissat_rewatch_arena,
      Oracle.Arm64.Collect.hint_kissat_move_redundant_pass2] ++
    ([Oracle.Arm64.Collect.hint_kissat_move_redundant_buffered] ++
    ([Oracle.Arm64.Collect.hint_kissat_move_redundant_clauses_to_end] ++
    ([Oracle.Arm64.Collect.hint_kissat_sparse_collect_impl] ++
    ([Oracle.Arm64.Collect.hint_kissat_mark_reason_clauses_impl,
      Oracle.Arm64.Collect.hint_kissat_sparse_collect_reduce,
      Oracle.Arm64.Collect.hint_kissat_sparse_collect] ++
    ([Oracle.Arm64.Collect.hint_kissat_dense_collect] ++
    [Oracle.Arm64.Collect.hint_kissat_mark_reason_clauses]
    )))))))))))))))) = _
  refine hints_cons_eq (T := armTarget) ?_ ?_
  · exact h_Collect_0
  refine hints_cons_eq (T := armTarget) ?_ ?_
  · exact h_Collect_1
  refine hints_cons_eq (T := armTarget) ?_ ?_
  · exact h_Collect_2
  refine hints_cons_eq (T := armTarget) ?_ ?_
  · exact h_Collect_3
  refine hints_cons_eq (T := armTarget) ?_ ?_
  · exact h_Collect_4
  refine hints_cons_eq (T := armTarget) ?_ ?_
  · exact h_Collect_5
  refine hints_cons_eq (T := armTarget) ?_ ?_
  · exact h_Collect_6
  refine hints_cons_eq (T := armTarget) ?_ ?_
  · exact h_Collect_7
  refine hints_cons_eq (T := armTarget) ?_ ?_
  · exact h_Collect_8
  refine hints_cons_eq (T := armTarget) ?_ ?_
  · exact h_Collect_9
  refine hints_cons_eq (T := armTarget) ?_ ?_
  · exact h_Collect_10
  refine hints_cons_eq (T := armTarget) ?_ ?_
  · exact h_Collect_11
  refine hints_cons_eq (T := armTarget) ?_ ?_
  · exact h_Collect_12
  refine hints_cons_eq (T := armTarget) ?_ ?_
  · exact h_Collect_13
  refine hints_cons_eq (T := armTarget) ?_ ?_
  · exact h_Collect_14
  refine hints_cons_eq (T := armTarget) ?_ ?_
  · exact h_Collect_15
  refine hints_cons_eq (T := armTarget) ?_ ?_
  · exact h_Collect_16
  exact hints_singleton_eq (T := armTarget) h_Collect_17

private theorem h_Compact_0 :
    [Oracle.Arm64.Compact.hint_kissat_compacting,
      Oracle.Arm64.Compact.hint_kissat_compact_flush_trail,
      Oracle.Arm64.Compact.hint_kissat_compact_assign_map,
      Oracle.Arm64.Compact.hint_kissat_compact_record_extend] =
      chunksHints Arm64.Compact.cert.part0.chunks := by
  t_kernel_rfl

private theorem h_Compact_1 :
    [Oracle.Arm64.Compact.hint_kissat_compact_binaries] =
      chunksHints Arm64.Compact.KissatCompactBinaries.cert.chunks := by
  t_kernel_rfl

private theorem h_Compact_2 :
    [Oracle.Arm64.Compact.hint_kissat_compact_arena] =
      chunksHints Arm64.Compact.KissatCompactArena.cert.chunks := by
  t_kernel_rfl

private theorem h_Compact_3 :
    [Oracle.Arm64.Compact.hint_kissat_compact_variables] =
      chunksHints Arm64.Compact.KissatCompactVariables.cert.chunks := by
  t_kernel_rfl

private theorem h_Compact_4 :
    [Oracle.Arm64.Compact.hint_kissat_compact_queue_sift] =
      chunksHints Arm64.Compact.cert.part1.chunks := by
  t_kernel_rfl

private theorem h_Compact_5 :
    [Oracle.Arm64.Compact.hint_kissat_compact_queue] =
      chunksHints Arm64.Compact.KissatCompactQueue.cert.chunks := by
  t_kernel_rfl

private theorem h_Compact_6 :
    [Oracle.Arm64.Compact.hint_kissat_compact_heap] =
      chunksHints Arm64.Compact.cert.part2.chunks := by
  t_kernel_rfl

private theorem h_Compact_7 :
    [Oracle.Arm64.Compact.hint_kissat_compact] =
      chunksHints Arm64.Compact.KissatCompact.cert.chunks := by
  t_kernel_rfl

theorem h_sub_Compact :
    Oracle.Arm64.Compact.hints =
      chunksHints (SegChunks.allChunks
      [Arm64.Compact.cert.part0, Arm64.Compact.KissatCompactBinaries.cert,
        Arm64.Compact.KissatCompactArena.cert, Arm64.Compact.KissatCompactVariables.cert,
        Arm64.Compact.cert.part1, Arm64.Compact.KissatCompactQueue.cert,
        Arm64.Compact.cert.part2, Arm64.Compact.KissatCompact.cert]) := by
  change
    [Oracle.Arm64.Compact.hint_kissat_compacting,
      Oracle.Arm64.Compact.hint_kissat_compact_flush_trail,
      Oracle.Arm64.Compact.hint_kissat_compact_assign_map,
      Oracle.Arm64.Compact.hint_kissat_compact_record_extend] ++
    ([Oracle.Arm64.Compact.hint_kissat_compact_binaries] ++
    ([Oracle.Arm64.Compact.hint_kissat_compact_arena] ++
    ([Oracle.Arm64.Compact.hint_kissat_compact_variables] ++
    ([Oracle.Arm64.Compact.hint_kissat_compact_queue_sift] ++
    ([Oracle.Arm64.Compact.hint_kissat_compact_queue] ++
    ([Oracle.Arm64.Compact.hint_kissat_compact_heap] ++
    [Oracle.Arm64.Compact.hint_kissat_compact]
    )))))) = _
  refine hints_cons_eq (T := armTarget) ?_ ?_
  · exact h_Compact_0
  refine hints_cons_eq (T := armTarget) ?_ ?_
  · exact h_Compact_1
  refine hints_cons_eq (T := armTarget) ?_ ?_
  · exact h_Compact_2
  refine hints_cons_eq (T := armTarget) ?_ ?_
  · exact h_Compact_3
  refine hints_cons_eq (T := armTarget) ?_ ?_
  · exact h_Compact_4
  refine hints_cons_eq (T := armTarget) ?_ ?_
  · exact h_Compact_5
  refine hints_cons_eq (T := armTarget) ?_ ?_
  · exact h_Compact_6
  exact hints_singleton_eq (T := armTarget) h_Compact_7

private theorem h_Reduce_0 :
    [Oracle.Arm64.Reduce.hint_kissat_reducible_less,
      Oracle.Arm64.Reduce.hint_kissat_reducible_sift] =
      chunksHints Arm64.Reduce.cert.part0.chunks := by
  t_kernel_rfl

private theorem h_Reduce_1 :
    [Oracle.Arm64.Reduce.hint_kissat_sort_reducibles] =
      chunksHints Arm64.Reduce.KissatSortReducibles.cert.chunks := by
  t_kernel_rfl

private theorem h_Reduce_2 :
    [Oracle.Arm64.Reduce.hint_kissat_reduce] =
      chunksHints Arm64.Reduce.KissatReduce.cert.chunks := by
  t_kernel_rfl

private theorem h_Reduce_3 :
    [Oracle.Arm64.Reduce.hint_kissat_reduce_purge] =
      chunksHints Arm64.Reduce.cert.part1.chunks := by
  t_kernel_rfl

theorem h_sub_Reduce :
    Oracle.Arm64.Reduce.hints =
      chunksHints (SegChunks.allChunks
      [Arm64.Reduce.cert.part0, Arm64.Reduce.KissatSortReducibles.cert,
        Arm64.Reduce.KissatReduce.cert, Arm64.Reduce.cert.part1]) := by
  change
    [Oracle.Arm64.Reduce.hint_kissat_reducible_less,
      Oracle.Arm64.Reduce.hint_kissat_reducible_sift] ++
    ([Oracle.Arm64.Reduce.hint_kissat_sort_reducibles] ++
    ([Oracle.Arm64.Reduce.hint_kissat_reduce] ++
    [Oracle.Arm64.Reduce.hint_kissat_reduce_purge]
    )) = _
  refine hints_cons_eq (T := armTarget) ?_ ?_
  · exact h_Reduce_0
  refine hints_cons_eq (T := armTarget) ?_ ?_
  · exact h_Reduce_1
  refine hints_cons_eq (T := armTarget) ?_ ?_
  · exact h_Reduce_2
  exact hints_singleton_eq (T := armTarget) h_Reduce_3

private theorem h_Deduce_0 :
    [Oracle.Arm64.Deduce.hint_kissat_analyze_literal] =
      chunksHints Arm64.Deduce.cert.part0.chunks := by
  t_kernel_rfl

private theorem h_Deduce_1 :
    [Oracle.Arm64.Deduce.hint_kissat_analyze_reason] =
      chunksHints Arm64.Deduce.KissatAnalyzeReason.cert.chunks := by
  t_kernel_rfl

private theorem h_Deduce_2 :
    [Oracle.Arm64.Deduce.hint_kissat_reset_analyzed] =
      chunksHints Arm64.Deduce.cert.part1.chunks := by
  t_kernel_rfl

private theorem h_Deduce_3 :
    [Oracle.Arm64.Deduce.hint_kissat_large_on_the_fly_strengthen] =
      chunksHints Arm64.Deduce.KissatLargeOnTheFlyStrengthen.cert.chunks := by
  t_kernel_rfl

private theorem h_Deduce_4 :
    [Oracle.Arm64.Deduce.hint_kissat_binary_on_the_fly_strengthen,
      Oracle.Arm64.Deduce.hint_kissat_on_the_fly_subsume] =
      chunksHints Arm64.Deduce.cert.part2.chunks := by
  t_kernel_rfl

private theorem h_Deduce_5 :
    [Oracle.Arm64.Deduce.hint_kissat_deduce_first_uip_clause] =
      chunksHints Arm64.Deduce.KissatDeduceFirstUipClause.cert.chunks := by
  t_kernel_rfl

theorem h_sub_Deduce :
    Oracle.Arm64.Deduce.hints =
      chunksHints (SegChunks.allChunks
      [Arm64.Deduce.cert.part0, Arm64.Deduce.KissatAnalyzeReason.cert,
        Arm64.Deduce.cert.part1, Arm64.Deduce.KissatLargeOnTheFlyStrengthen.cert,
        Arm64.Deduce.cert.part2, Arm64.Deduce.KissatDeduceFirstUipClause.cert]) := by
  change
    [Oracle.Arm64.Deduce.hint_kissat_analyze_literal] ++
    ([Oracle.Arm64.Deduce.hint_kissat_analyze_reason] ++
    ([Oracle.Arm64.Deduce.hint_kissat_reset_analyzed] ++
    ([Oracle.Arm64.Deduce.hint_kissat_large_on_the_fly_strengthen] ++
    ([Oracle.Arm64.Deduce.hint_kissat_binary_on_the_fly_strengthen,
      Oracle.Arm64.Deduce.hint_kissat_on_the_fly_subsume] ++
    [Oracle.Arm64.Deduce.hint_kissat_deduce_first_uip_clause]
    )))) = _
  refine hints_cons_eq (T := armTarget) ?_ ?_
  · exact h_Deduce_0
  refine hints_cons_eq (T := armTarget) ?_ ?_
  · exact h_Deduce_1
  refine hints_cons_eq (T := armTarget) ?_ ?_
  · exact h_Deduce_2
  refine hints_cons_eq (T := armTarget) ?_ ?_
  · exact h_Deduce_3
  refine hints_cons_eq (T := armTarget) ?_ ?_
  · exact h_Deduce_4
  exact hints_singleton_eq (T := armTarget) h_Deduce_5

private theorem h_Minimize_0 :
    [Oracle.Arm64.Minimize.hint_kissat_minimize_mark] =
      chunksHints Arm64.Minimize.cert.part0.chunks := by
  t_kernel_rfl

private theorem h_Minimize_1 :
    [Oracle.Arm64.Minimize.hint_kissat_sort_deduced_clause] =
      chunksHints Arm64.Minimize.KissatSortDeducedClause.cert.chunks := by
  t_kernel_rfl

private theorem h_Minimize_2 :
    [Oracle.Arm64.Minimize.hint_kissat_minimize_literal,
      Oracle.Arm64.Minimize.hint_kissat_shrink_lower_literal] =
      chunksHints Arm64.Minimize.cert.part1.chunks := by
  t_kernel_rfl

private theorem h_Minimize_3 :
    [Oracle.Arm64.Minimize.hint_kissat_shrink_block] =
      chunksHints Arm64.Minimize.KissatShrinkBlock.cert.chunks := by
  t_kernel_rfl

private theorem h_Minimize_4 :
    [Oracle.Arm64.Minimize.hint_kissat_shrink_and_minimize_impl] =
      chunksHints Arm64.Minimize.KissatShrinkAndMinimizeImpl.cert.chunks := by
  t_kernel_rfl

theorem h_sub_Minimize :
    Oracle.Arm64.Minimize.hints =
      chunksHints (SegChunks.allChunks
      [Arm64.Minimize.cert.part0, Arm64.Minimize.KissatSortDeducedClause.cert,
        Arm64.Minimize.cert.part1, Arm64.Minimize.KissatShrinkBlock.cert,
        Arm64.Minimize.KissatShrinkAndMinimizeImpl.cert]) := by
  change
    [Oracle.Arm64.Minimize.hint_kissat_minimize_mark] ++
    ([Oracle.Arm64.Minimize.hint_kissat_sort_deduced_clause] ++
    ([Oracle.Arm64.Minimize.hint_kissat_minimize_literal,
      Oracle.Arm64.Minimize.hint_kissat_shrink_lower_literal] ++
    ([Oracle.Arm64.Minimize.hint_kissat_shrink_block] ++
    [Oracle.Arm64.Minimize.hint_kissat_shrink_and_minimize_impl]
    ))) = _
  refine hints_cons_eq (T := armTarget) ?_ ?_
  · exact h_Minimize_0
  refine hints_cons_eq (T := armTarget) ?_ ?_
  · exact h_Minimize_1
  refine hints_cons_eq (T := armTarget) ?_ ?_
  · exact h_Minimize_2
  refine hints_cons_eq (T := armTarget) ?_ ?_
  · exact h_Minimize_3
  exact hints_singleton_eq (T := armTarget) h_Minimize_4

private theorem h_Learn_0 :
    [Oracle.Arm64.Learn.hint_kissat_determine_new_level] =
      chunksHints Arm64.Learn.cert.part0.chunks := by
  t_kernel_rfl

private theorem h_Learn_1 :
    [Oracle.Arm64.Learn.hint_kissat_one_literal_on_conflict_level] =
      chunksHints Arm64.Learn.KissatOneLiteralOnConflictLevel.cert.chunks := by
  t_kernel_rfl

private theorem h_Learn_2 :
    [Oracle.Arm64.Learn.hint_kissat_eagerly_subsume_last_learned] =
      chunksHints Arm64.Learn.cert.part1.chunks := by
  t_kernel_rfl

private theorem h_Learn_3 :
    [Oracle.Arm64.Learn.hint_kissat_learn_clause] =
      chunksHints Arm64.Learn.KissatLearnClause.cert.chunks := by
  t_kernel_rfl

theorem h_sub_Learn :
    Oracle.Arm64.Learn.hints =
      chunksHints (SegChunks.allChunks
      [Arm64.Learn.cert.part0, Arm64.Learn.KissatOneLiteralOnConflictLevel.cert,
        Arm64.Learn.cert.part1, Arm64.Learn.KissatLearnClause.cert]) := by
  change
    [Oracle.Arm64.Learn.hint_kissat_determine_new_level] ++
    ([Oracle.Arm64.Learn.hint_kissat_one_literal_on_conflict_level] ++
    ([Oracle.Arm64.Learn.hint_kissat_eagerly_subsume_last_learned] ++
    [Oracle.Arm64.Learn.hint_kissat_learn_clause]
    )) = _
  refine hints_cons_eq (T := armTarget) ?_ ?_
  · exact h_Learn_0
  refine hints_cons_eq (T := armTarget) ?_ ?_
  · exact h_Learn_1
  refine hints_cons_eq (T := armTarget) ?_ ?_
  · exact h_Learn_2
  exact hints_singleton_eq (T := armTarget) h_Learn_3

private theorem h_Analyze_0 :
    [Oracle.Arm64.Analyze.hint_kissat_analyze_failed_literal] =
      chunksHints Arm64.Analyze.KissatAnalyzeFailedLiteral.cert.chunks := by
  t_kernel_rfl

private theorem h_Analyze_1 :
    [Oracle.Arm64.Analyze.hint_kissat_restore_bump_analyzed_mode] =
      chunksHints Arm64.Analyze.cert.part0.chunks := by
  t_kernel_rfl

private theorem h_Analyze_2 :
    [Oracle.Arm64.Analyze.hint_kissat_analyze_reason_side_literals] =
      chunksHints Arm64.Analyze.KissatAnalyzeReasonSideLiterals.cert.chunks := by
  t_kernel_rfl

private theorem h_Analyze_3 :
    [Oracle.Arm64.Analyze.hint_kissat_analyze_core, Oracle.Arm64.Analyze.hint_kissat_analyze] =
      chunksHints Arm64.Analyze.cert.part1.chunks := by
  t_kernel_rfl

theorem h_sub_Analyze :
    Oracle.Arm64.Analyze.hints =
      chunksHints (SegChunks.allChunks
      [Arm64.Analyze.KissatAnalyzeFailedLiteral.cert, Arm64.Analyze.cert.part0,
        Arm64.Analyze.KissatAnalyzeReasonSideLiterals.cert, Arm64.Analyze.cert.part1]) := by
  change
    [Oracle.Arm64.Analyze.hint_kissat_analyze_failed_literal] ++
    ([Oracle.Arm64.Analyze.hint_kissat_restore_bump_analyzed_mode] ++
    ([Oracle.Arm64.Analyze.hint_kissat_analyze_reason_side_literals] ++
    [Oracle.Arm64.Analyze.hint_kissat_analyze_core,
      Oracle.Arm64.Analyze.hint_kissat_analyze]
    )) = _
  refine hints_cons_eq (T := armTarget) ?_ ?_
  · exact h_Analyze_0
  refine hints_cons_eq (T := armTarget) ?_ ?_
  · exact h_Analyze_1
  refine hints_cons_eq (T := armTarget) ?_ ?_
  · exact h_Analyze_2
  exact hints_singleton_eq (T := armTarget) h_Analyze_3

private theorem h_Decide_0 :
    [Oracle.Arm64.Decide.hint_kissat_next_decision_variable,
      Oracle.Arm64.Decide.hint_kissat_next_random_decision_level,
      Oracle.Arm64.Decide.hint_kissat_next_random_decision,
      Oracle.Arm64.Decide.hint_kissat_decide_core] =
      chunksHints Arm64.Decide.cert.part0.chunks := by
  t_kernel_rfl

private theorem h_Decide_1 :
    [Oracle.Arm64.Decide.hint_kissat_decide] =
      chunksHints Arm64.Decide.KissatDecide.cert.chunks := by
  t_kernel_rfl

theorem h_sub_Decide :
    Oracle.Arm64.Decide.hints =
      chunksHints (SegChunks.allChunks
      [Arm64.Decide.cert.part0, Arm64.Decide.KissatDecide.cert]) := by
  change
    [Oracle.Arm64.Decide.hint_kissat_next_decision_variable,
      Oracle.Arm64.Decide.hint_kissat_next_random_decision_level,
      Oracle.Arm64.Decide.hint_kissat_next_random_decision,
      Oracle.Arm64.Decide.hint_kissat_decide_core] ++
    [Oracle.Arm64.Decide.hint_kissat_decide] = _
  refine hints_cons_eq (T := armTarget) ?_ ?_
  · exact h_Decide_0
  exact hints_singleton_eq (T := armTarget) h_Decide_1

private theorem h_Restart_0 :
    [Oracle.Arm64.Restart.hint_kissat_restarting, Oracle.Arm64.Restart.hint_kissat_restart] =
      chunksHints Arm64.Restart.cert.part0.chunks := by
  t_kernel_rfl

private theorem h_Restart_1 :
    [Oracle.Arm64.Restart.hint_kissat_switch_search_mode] =
      chunksHints Arm64.Restart.KissatSwitchSearchMode.cert.chunks := by
  t_kernel_rfl

theorem h_sub_Restart :
    Oracle.Arm64.Restart.hints =
      chunksHints (SegChunks.allChunks
      [Arm64.Restart.cert.part0, Arm64.Restart.KissatSwitchSearchMode.cert]) := by
  change
    [Oracle.Arm64.Restart.hint_kissat_restarting, Oracle.Arm64.Restart.hint_kissat_restart] ++
    [Oracle.Arm64.Restart.hint_kissat_switch_search_mode] = _
  refine hints_cons_eq (T := armTarget) ?_ ?_
  · exact h_Restart_0
  exact hints_singleton_eq (T := armTarget) h_Restart_1

private theorem h_Extend_0 :
    [Oracle.Arm64.Extend.hint_kissat_weaken_binary,
      Oracle.Arm64.Extend.hint_kissat_weaken_clause,
      Oracle.Arm64.Extend.hint_kissat_extend_stack] =
      chunksHints Arm64.Extend.cert.part0.chunks := by
  t_kernel_rfl

private theorem h_Extend_1 :
    [Oracle.Arm64.Extend.hint_kissat_unpermute_model] =
      chunksHints Arm64.Extend.KissatUnpermuteModel.cert.chunks := by
  t_kernel_rfl

private theorem h_Extend_2 :
    [Oracle.Arm64.Extend.hint_kissat_extend] =
      chunksHints Arm64.Extend.cert.part1.chunks := by
  t_kernel_rfl

theorem h_sub_Extend :
    Oracle.Arm64.Extend.hints =
      chunksHints (SegChunks.allChunks
      [Arm64.Extend.cert.part0, Arm64.Extend.KissatUnpermuteModel.cert,
        Arm64.Extend.cert.part1]) := by
  change
    [Oracle.Arm64.Extend.hint_kissat_weaken_binary,
      Oracle.Arm64.Extend.hint_kissat_weaken_clause,
      Oracle.Arm64.Extend.hint_kissat_extend_stack] ++
    ([Oracle.Arm64.Extend.hint_kissat_unpermute_model] ++
    [Oracle.Arm64.Extend.hint_kissat_extend]
    ) = _
  refine hints_cons_eq (T := armTarget) ?_ ?_
  · exact h_Extend_0
  refine hints_cons_eq (T := armTarget) ?_ ?_
  · exact h_Extend_1
  exact hints_singleton_eq (T := armTarget) h_Extend_2

private theorem h_Lucky_0 :
    [Oracle.Arm64.Lucky.hint_kissat_lucky_order] =
      chunksHints Arm64.Lucky.KissatLuckyOrder.cert.chunks := by
  t_kernel_rfl

private theorem h_Lucky_1 :
    [Oracle.Arm64.Lucky.hint_kissat_lucky_scan] =
      chunksHints Arm64.Lucky.cert.part0.chunks := by
  t_kernel_rfl

private theorem h_Lucky_2 :
    [Oracle.Arm64.Lucky.hint_kissat_lucky_polar] =
      chunksHints Arm64.Lucky.KissatLuckyPolar.cert.chunks := by
  t_kernel_rfl

private theorem h_Lucky_3 :
    [Oracle.Arm64.Lucky.hint_kissat_lucky] =
      chunksHints Arm64.Lucky.cert.part1.chunks := by
  t_kernel_rfl

theorem h_sub_Lucky :
    Oracle.Arm64.Lucky.hints =
      chunksHints (SegChunks.allChunks
      [Arm64.Lucky.KissatLuckyOrder.cert, Arm64.Lucky.cert.part0,
        Arm64.Lucky.KissatLuckyPolar.cert, Arm64.Lucky.cert.part1]) := by
  change
    [Oracle.Arm64.Lucky.hint_kissat_lucky_order] ++
    ([Oracle.Arm64.Lucky.hint_kissat_lucky_scan] ++
    ([Oracle.Arm64.Lucky.hint_kissat_lucky_polar] ++
    [Oracle.Arm64.Lucky.hint_kissat_lucky]
    )) = _
  refine hints_cons_eq (T := armTarget) ?_ ?_
  · exact h_Lucky_0
  refine hints_cons_eq (T := armTarget) ?_ ?_
  · exact h_Lucky_1
  refine hints_cons_eq (T := armTarget) ?_ ?_
  · exact h_Lucky_2
  exact hints_singleton_eq (T := armTarget) h_Lucky_3

end LeanQbe.T.Arm64.KissatFidelityObjS1
