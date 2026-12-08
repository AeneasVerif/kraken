/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.MainCertSegApi
public import LeanQbe.T.Amd64.TargLemmas
public import LeanQbe.T.Examples.Kissat.Build.Oracle.Amd64.Collect
public import LeanQbe.T.Examples.Kissat.Build.Amd64.Collect
public import LeanQbe.T.Examples.Kissat.Build.Amd64.Collect.KissatFlushBinaryWatchesRange
public import LeanQbe.T.Examples.Kissat.Build.Amd64.Collect.KissatRewatchClausesRange
public import LeanQbe.T.Examples.Kissat.Build.Amd64.Collect.KissatWatchLargeClauses
public import LeanQbe.T.Examples.Kissat.Build.Amd64.Collect.KissatFlushLargeWatchesDedup
public import LeanQbe.T.Examples.Kissat.Build.Amd64.Collect.KissatFlushBinaryWatchesImpl
public import LeanQbe.T.Examples.Kissat.Build.Amd64.Collect.KissatSparseSweepClause
public import LeanQbe.T.Examples.Kissat.Build.Amd64.Collect.KissatMoveRedundantBuffered
public import LeanQbe.T.Examples.Kissat.Build.Amd64.Collect.KissatSparseCollectImpl
public import LeanQbe.T.Examples.Kissat.Build.Amd64.Collect.KissatDenseCollect
public import LeanQbe.T.Examples.Kissat.Build.Oracle.Amd64.Compact
public import LeanQbe.T.Examples.Kissat.Build.Amd64.Compact
public import LeanQbe.T.Examples.Kissat.Build.Amd64.Compact.KissatCompactBinaries
public import LeanQbe.T.Examples.Kissat.Build.Amd64.Compact.KissatCompactArena
public import LeanQbe.T.Examples.Kissat.Build.Amd64.Compact.KissatCompactVariables
public import LeanQbe.T.Examples.Kissat.Build.Amd64.Compact.KissatCompactQueue
public import LeanQbe.T.Examples.Kissat.Build.Amd64.Compact.KissatCompact
public import LeanQbe.T.Examples.Kissat.Build.Oracle.Amd64.Reduce
public import LeanQbe.T.Examples.Kissat.Build.Amd64.Reduce
public import LeanQbe.T.Examples.Kissat.Build.Amd64.Reduce.KissatSortReducibles
public import LeanQbe.T.Examples.Kissat.Build.Amd64.Reduce.KissatReduce
public import LeanQbe.T.Examples.Kissat.Build.Oracle.Amd64.Deduce
public import LeanQbe.T.Examples.Kissat.Build.Amd64.Deduce
public import LeanQbe.T.Examples.Kissat.Build.Amd64.Deduce.KissatAnalyzeReason
public import LeanQbe.T.Examples.Kissat.Build.Amd64.Deduce.KissatLargeOnTheFlyStrengthen
public import LeanQbe.T.Examples.Kissat.Build.Amd64.Deduce.KissatDeduceFirstUipClause
public import LeanQbe.T.Examples.Kissat.Build.Oracle.Amd64.Minimize
public import LeanQbe.T.Examples.Kissat.Build.Amd64.Minimize
public import LeanQbe.T.Examples.Kissat.Build.Amd64.Minimize.KissatSortDeducedClause
public import LeanQbe.T.Examples.Kissat.Build.Amd64.Minimize.KissatShrinkBlock
public import LeanQbe.T.Examples.Kissat.Build.Amd64.Minimize.KissatShrinkAndMinimizeImpl
public import LeanQbe.T.Examples.Kissat.Build.Oracle.Amd64.Learn
public import LeanQbe.T.Examples.Kissat.Build.Amd64.Learn
public import LeanQbe.T.Examples.Kissat.Build.Amd64.Learn.KissatOneLiteralOnConflictLevel
public import LeanQbe.T.Examples.Kissat.Build.Amd64.Learn.KissatLearnClause
public import LeanQbe.T.Examples.Kissat.Build.Oracle.Amd64.Analyze
public import LeanQbe.T.Examples.Kissat.Build.Amd64.Analyze
public import LeanQbe.T.Examples.Kissat.Build.Amd64.Analyze.KissatAnalyzeFailedLiteral
public import LeanQbe.T.Examples.Kissat.Build.Amd64.Analyze.KissatAnalyzeReasonSideLiterals
public import LeanQbe.T.Examples.Kissat.Build.Oracle.Amd64.Decide
public import LeanQbe.T.Examples.Kissat.Build.Amd64.Decide
public import LeanQbe.T.Examples.Kissat.Build.Amd64.Decide.KissatDecide
public import LeanQbe.T.Examples.Kissat.Build.Oracle.Amd64.Restart
public import LeanQbe.T.Examples.Kissat.Build.Amd64.Restart
public import LeanQbe.T.Examples.Kissat.Build.Amd64.Restart.KissatSwitchSearchMode
public import LeanQbe.T.Examples.Kissat.Build.Oracle.Amd64.Extend
public import LeanQbe.T.Examples.Kissat.Build.Amd64.Extend
public import LeanQbe.T.Examples.Kissat.Build.Amd64.Extend.KissatUnpermuteModel
public import LeanQbe.T.Examples.Kissat.Build.Oracle.Amd64.Lucky
public import LeanQbe.T.Examples.Kissat.Build.Amd64.Lucky
public import LeanQbe.T.Examples.Kissat.Build.Amd64.Lucky.KissatLuckyOrder
public import LeanQbe.T.Examples.Kissat.Build.Amd64.Lucky.KissatLuckyPolar
import LeanQbe.T.FlatLemmas

/-!
# Kissat Hint-Equality Shard `S1` for `Amd64.KissatFidelityObj`
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Amd64.KissatFidelityObjS1

open LeanQbe.T LeanQbe.T.Amd64
open LeanQbe.T.Examples.Kissat.Build
open LeanQbe.T.Examples.Kissat.Build.Amd64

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
    [Oracle.Amd64.Collect.hint_kissat_collect_lit_rank] =
      chunksHints Amd64.Collect.cert.part0.chunks := by
  t_kernel_rfl

private theorem h_Collect_1 :
    [Oracle.Amd64.Collect.hint_kissat_flush_binary_watches_range] =
      chunksHints Amd64.Collect.KissatFlushBinaryWatchesRange.cert.chunks := by
  t_kernel_rfl

private theorem h_Collect_2 :
    [Oracle.Amd64.Collect.hint_kissat_rewatch_clauses_range] =
      chunksHints Amd64.Collect.KissatRewatchClausesRange.cert.chunks := by
  t_kernel_rfl

private theorem h_Collect_3 :
    [Oracle.Amd64.Collect.hint_kissat_rewatch_arena_impl] =
      chunksHints Amd64.Collect.cert.part1.chunks := by
  t_kernel_rfl

private theorem h_Collect_4 :
    [Oracle.Amd64.Collect.hint_kissat_watch_large_clauses] =
      chunksHints Amd64.Collect.KissatWatchLargeClauses.cert.chunks := by
  t_kernel_rfl

private theorem h_Collect_5 :
    [Oracle.Amd64.Collect.hint_kissat_flush_large_connected] =
      chunksHints Amd64.Collect.cert.part2.chunks := by
  t_kernel_rfl

private theorem h_Collect_6 :
    [Oracle.Amd64.Collect.hint_kissat_flush_large_watches_dedup] =
      chunksHints Amd64.Collect.KissatFlushLargeWatchesDedup.cert.chunks := by
  t_kernel_rfl

private theorem h_Collect_7 :
    [Oracle.Amd64.Collect.hint_kissat_flush_elim_large_clauses] =
      chunksHints Amd64.Collect.cert.part3.chunks := by
  t_kernel_rfl

private theorem h_Collect_8 :
    [Oracle.Amd64.Collect.hint_kissat_flush_binary_watches_impl] =
      chunksHints Amd64.Collect.KissatFlushBinaryWatchesImpl.cert.chunks := by
  t_kernel_rfl

private theorem h_Collect_9 :
    [Oracle.Amd64.Collect.hint_kissat_flush_binary_watches] =
      chunksHints Amd64.Collect.cert.part4.chunks := by
  t_kernel_rfl

private theorem h_Collect_10 :
    [Oracle.Amd64.Collect.hint_kissat_sparse_sweep_clause] =
      chunksHints Amd64.Collect.KissatSparseSweepClause.cert.chunks := by
  t_kernel_rfl

private theorem h_Collect_11 :
    [Oracle.Amd64.Collect.hint_kissat_rewatch_arena,
      Oracle.Amd64.Collect.hint_kissat_move_redundant_pass2] =
      chunksHints Amd64.Collect.cert.part5.chunks := by
  t_kernel_rfl

private theorem h_Collect_12 :
    [Oracle.Amd64.Collect.hint_kissat_move_redundant_buffered] =
      chunksHints Amd64.Collect.KissatMoveRedundantBuffered.cert.chunks := by
  t_kernel_rfl

private theorem h_Collect_13 :
    [Oracle.Amd64.Collect.hint_kissat_move_redundant_clauses_to_end] =
      chunksHints Amd64.Collect.cert.part6.chunks := by
  t_kernel_rfl

private theorem h_Collect_14 :
    [Oracle.Amd64.Collect.hint_kissat_sparse_collect_impl] =
      chunksHints Amd64.Collect.KissatSparseCollectImpl.cert.chunks := by
  t_kernel_rfl

private theorem h_Collect_15 :
    [Oracle.Amd64.Collect.hint_kissat_mark_reason_clauses_impl,
      Oracle.Amd64.Collect.hint_kissat_sparse_collect_reduce,
      Oracle.Amd64.Collect.hint_kissat_sparse_collect] =
      chunksHints Amd64.Collect.cert.part7.chunks := by
  t_kernel_rfl

private theorem h_Collect_16 :
    [Oracle.Amd64.Collect.hint_kissat_dense_collect] =
      chunksHints Amd64.Collect.KissatDenseCollect.cert.chunks := by
  t_kernel_rfl

private theorem h_Collect_17 :
    [Oracle.Amd64.Collect.hint_kissat_mark_reason_clauses] =
      chunksHints Amd64.Collect.cert.part8.chunks := by
  t_kernel_rfl

theorem h_sub_Collect :
    Oracle.Amd64.Collect.hints =
      chunksHints (SegChunks.allChunks
      [Amd64.Collect.cert.part0, Amd64.Collect.KissatFlushBinaryWatchesRange.cert,
        Amd64.Collect.KissatRewatchClausesRange.cert, Amd64.Collect.cert.part1,
        Amd64.Collect.KissatWatchLargeClauses.cert, Amd64.Collect.cert.part2,
        Amd64.Collect.KissatFlushLargeWatchesDedup.cert, Amd64.Collect.cert.part3,
        Amd64.Collect.KissatFlushBinaryWatchesImpl.cert, Amd64.Collect.cert.part4,
        Amd64.Collect.KissatSparseSweepClause.cert, Amd64.Collect.cert.part5,
        Amd64.Collect.KissatMoveRedundantBuffered.cert, Amd64.Collect.cert.part6,
        Amd64.Collect.KissatSparseCollectImpl.cert, Amd64.Collect.cert.part7,
        Amd64.Collect.KissatDenseCollect.cert, Amd64.Collect.cert.part8]) := by
  change
    [Oracle.Amd64.Collect.hint_kissat_collect_lit_rank] ++
    ([Oracle.Amd64.Collect.hint_kissat_flush_binary_watches_range] ++
    ([Oracle.Amd64.Collect.hint_kissat_rewatch_clauses_range] ++
    ([Oracle.Amd64.Collect.hint_kissat_rewatch_arena_impl] ++
    ([Oracle.Amd64.Collect.hint_kissat_watch_large_clauses] ++
    ([Oracle.Amd64.Collect.hint_kissat_flush_large_connected] ++
    ([Oracle.Amd64.Collect.hint_kissat_flush_large_watches_dedup] ++
    ([Oracle.Amd64.Collect.hint_kissat_flush_elim_large_clauses] ++
    ([Oracle.Amd64.Collect.hint_kissat_flush_binary_watches_impl] ++
    ([Oracle.Amd64.Collect.hint_kissat_flush_binary_watches] ++
    ([Oracle.Amd64.Collect.hint_kissat_sparse_sweep_clause] ++
    ([Oracle.Amd64.Collect.hint_kissat_rewatch_arena,
      Oracle.Amd64.Collect.hint_kissat_move_redundant_pass2] ++
    ([Oracle.Amd64.Collect.hint_kissat_move_redundant_buffered] ++
    ([Oracle.Amd64.Collect.hint_kissat_move_redundant_clauses_to_end] ++
    ([Oracle.Amd64.Collect.hint_kissat_sparse_collect_impl] ++
    ([Oracle.Amd64.Collect.hint_kissat_mark_reason_clauses_impl,
      Oracle.Amd64.Collect.hint_kissat_sparse_collect_reduce,
      Oracle.Amd64.Collect.hint_kissat_sparse_collect] ++
    ([Oracle.Amd64.Collect.hint_kissat_dense_collect] ++
    [Oracle.Amd64.Collect.hint_kissat_mark_reason_clauses]
    )))))))))))))))) = _
  refine hints_cons_eq (T := x64Target) ?_ ?_
  · exact h_Collect_0
  refine hints_cons_eq (T := x64Target) ?_ ?_
  · exact h_Collect_1
  refine hints_cons_eq (T := x64Target) ?_ ?_
  · exact h_Collect_2
  refine hints_cons_eq (T := x64Target) ?_ ?_
  · exact h_Collect_3
  refine hints_cons_eq (T := x64Target) ?_ ?_
  · exact h_Collect_4
  refine hints_cons_eq (T := x64Target) ?_ ?_
  · exact h_Collect_5
  refine hints_cons_eq (T := x64Target) ?_ ?_
  · exact h_Collect_6
  refine hints_cons_eq (T := x64Target) ?_ ?_
  · exact h_Collect_7
  refine hints_cons_eq (T := x64Target) ?_ ?_
  · exact h_Collect_8
  refine hints_cons_eq (T := x64Target) ?_ ?_
  · exact h_Collect_9
  refine hints_cons_eq (T := x64Target) ?_ ?_
  · exact h_Collect_10
  refine hints_cons_eq (T := x64Target) ?_ ?_
  · exact h_Collect_11
  refine hints_cons_eq (T := x64Target) ?_ ?_
  · exact h_Collect_12
  refine hints_cons_eq (T := x64Target) ?_ ?_
  · exact h_Collect_13
  refine hints_cons_eq (T := x64Target) ?_ ?_
  · exact h_Collect_14
  refine hints_cons_eq (T := x64Target) ?_ ?_
  · exact h_Collect_15
  refine hints_cons_eq (T := x64Target) ?_ ?_
  · exact h_Collect_16
  exact hints_singleton_eq (T := x64Target) h_Collect_17

private theorem h_Compact_0 :
    [Oracle.Amd64.Compact.hint_kissat_compacting,
      Oracle.Amd64.Compact.hint_kissat_compact_flush_trail,
      Oracle.Amd64.Compact.hint_kissat_compact_assign_map,
      Oracle.Amd64.Compact.hint_kissat_compact_record_extend] =
      chunksHints Amd64.Compact.cert.part0.chunks := by
  t_kernel_rfl

private theorem h_Compact_1 :
    [Oracle.Amd64.Compact.hint_kissat_compact_binaries] =
      chunksHints Amd64.Compact.KissatCompactBinaries.cert.chunks := by
  t_kernel_rfl

private theorem h_Compact_2 :
    [Oracle.Amd64.Compact.hint_kissat_compact_arena] =
      chunksHints Amd64.Compact.KissatCompactArena.cert.chunks := by
  t_kernel_rfl

private theorem h_Compact_3 :
    [Oracle.Amd64.Compact.hint_kissat_compact_variables] =
      chunksHints Amd64.Compact.KissatCompactVariables.cert.chunks := by
  t_kernel_rfl

private theorem h_Compact_4 :
    [Oracle.Amd64.Compact.hint_kissat_compact_queue_sift] =
      chunksHints Amd64.Compact.cert.part1.chunks := by
  t_kernel_rfl

private theorem h_Compact_5 :
    [Oracle.Amd64.Compact.hint_kissat_compact_queue] =
      chunksHints Amd64.Compact.KissatCompactQueue.cert.chunks := by
  t_kernel_rfl

private theorem h_Compact_6 :
    [Oracle.Amd64.Compact.hint_kissat_compact_heap] =
      chunksHints Amd64.Compact.cert.part2.chunks := by
  t_kernel_rfl

private theorem h_Compact_7 :
    [Oracle.Amd64.Compact.hint_kissat_compact] =
      chunksHints Amd64.Compact.KissatCompact.cert.chunks := by
  t_kernel_rfl

theorem h_sub_Compact :
    Oracle.Amd64.Compact.hints =
      chunksHints (SegChunks.allChunks
      [Amd64.Compact.cert.part0, Amd64.Compact.KissatCompactBinaries.cert,
        Amd64.Compact.KissatCompactArena.cert, Amd64.Compact.KissatCompactVariables.cert,
        Amd64.Compact.cert.part1, Amd64.Compact.KissatCompactQueue.cert,
        Amd64.Compact.cert.part2, Amd64.Compact.KissatCompact.cert]) := by
  change
    [Oracle.Amd64.Compact.hint_kissat_compacting,
      Oracle.Amd64.Compact.hint_kissat_compact_flush_trail,
      Oracle.Amd64.Compact.hint_kissat_compact_assign_map,
      Oracle.Amd64.Compact.hint_kissat_compact_record_extend] ++
    ([Oracle.Amd64.Compact.hint_kissat_compact_binaries] ++
    ([Oracle.Amd64.Compact.hint_kissat_compact_arena] ++
    ([Oracle.Amd64.Compact.hint_kissat_compact_variables] ++
    ([Oracle.Amd64.Compact.hint_kissat_compact_queue_sift] ++
    ([Oracle.Amd64.Compact.hint_kissat_compact_queue] ++
    ([Oracle.Amd64.Compact.hint_kissat_compact_heap] ++
    [Oracle.Amd64.Compact.hint_kissat_compact]
    )))))) = _
  refine hints_cons_eq (T := x64Target) ?_ ?_
  · exact h_Compact_0
  refine hints_cons_eq (T := x64Target) ?_ ?_
  · exact h_Compact_1
  refine hints_cons_eq (T := x64Target) ?_ ?_
  · exact h_Compact_2
  refine hints_cons_eq (T := x64Target) ?_ ?_
  · exact h_Compact_3
  refine hints_cons_eq (T := x64Target) ?_ ?_
  · exact h_Compact_4
  refine hints_cons_eq (T := x64Target) ?_ ?_
  · exact h_Compact_5
  refine hints_cons_eq (T := x64Target) ?_ ?_
  · exact h_Compact_6
  exact hints_singleton_eq (T := x64Target) h_Compact_7

private theorem h_Reduce_0 :
    [Oracle.Amd64.Reduce.hint_kissat_reducible_less,
      Oracle.Amd64.Reduce.hint_kissat_reducible_sift] =
      chunksHints Amd64.Reduce.cert.part0.chunks := by
  t_kernel_rfl

private theorem h_Reduce_1 :
    [Oracle.Amd64.Reduce.hint_kissat_sort_reducibles] =
      chunksHints Amd64.Reduce.KissatSortReducibles.cert.chunks := by
  t_kernel_rfl

private theorem h_Reduce_2 :
    [Oracle.Amd64.Reduce.hint_kissat_reduce] =
      chunksHints Amd64.Reduce.KissatReduce.cert.chunks := by
  t_kernel_rfl

private theorem h_Reduce_3 :
    [Oracle.Amd64.Reduce.hint_kissat_reduce_purge] =
      chunksHints Amd64.Reduce.cert.part1.chunks := by
  t_kernel_rfl

theorem h_sub_Reduce :
    Oracle.Amd64.Reduce.hints =
      chunksHints (SegChunks.allChunks
      [Amd64.Reduce.cert.part0, Amd64.Reduce.KissatSortReducibles.cert,
        Amd64.Reduce.KissatReduce.cert, Amd64.Reduce.cert.part1]) := by
  change
    [Oracle.Amd64.Reduce.hint_kissat_reducible_less,
      Oracle.Amd64.Reduce.hint_kissat_reducible_sift] ++
    ([Oracle.Amd64.Reduce.hint_kissat_sort_reducibles] ++
    ([Oracle.Amd64.Reduce.hint_kissat_reduce] ++
    [Oracle.Amd64.Reduce.hint_kissat_reduce_purge]
    )) = _
  refine hints_cons_eq (T := x64Target) ?_ ?_
  · exact h_Reduce_0
  refine hints_cons_eq (T := x64Target) ?_ ?_
  · exact h_Reduce_1
  refine hints_cons_eq (T := x64Target) ?_ ?_
  · exact h_Reduce_2
  exact hints_singleton_eq (T := x64Target) h_Reduce_3

private theorem h_Deduce_0 :
    [Oracle.Amd64.Deduce.hint_kissat_analyze_literal] =
      chunksHints Amd64.Deduce.cert.part0.chunks := by
  t_kernel_rfl

private theorem h_Deduce_1 :
    [Oracle.Amd64.Deduce.hint_kissat_analyze_reason] =
      chunksHints Amd64.Deduce.KissatAnalyzeReason.cert.chunks := by
  t_kernel_rfl

private theorem h_Deduce_2 :
    [Oracle.Amd64.Deduce.hint_kissat_reset_analyzed] =
      chunksHints Amd64.Deduce.cert.part1.chunks := by
  t_kernel_rfl

private theorem h_Deduce_3 :
    [Oracle.Amd64.Deduce.hint_kissat_large_on_the_fly_strengthen] =
      chunksHints Amd64.Deduce.KissatLargeOnTheFlyStrengthen.cert.chunks := by
  t_kernel_rfl

private theorem h_Deduce_4 :
    [Oracle.Amd64.Deduce.hint_kissat_binary_on_the_fly_strengthen,
      Oracle.Amd64.Deduce.hint_kissat_on_the_fly_subsume] =
      chunksHints Amd64.Deduce.cert.part2.chunks := by
  t_kernel_rfl

private theorem h_Deduce_5 :
    [Oracle.Amd64.Deduce.hint_kissat_deduce_first_uip_clause] =
      chunksHints Amd64.Deduce.KissatDeduceFirstUipClause.cert.chunks := by
  t_kernel_rfl

theorem h_sub_Deduce :
    Oracle.Amd64.Deduce.hints =
      chunksHints (SegChunks.allChunks
      [Amd64.Deduce.cert.part0, Amd64.Deduce.KissatAnalyzeReason.cert,
        Amd64.Deduce.cert.part1, Amd64.Deduce.KissatLargeOnTheFlyStrengthen.cert,
        Amd64.Deduce.cert.part2, Amd64.Deduce.KissatDeduceFirstUipClause.cert]) := by
  change
    [Oracle.Amd64.Deduce.hint_kissat_analyze_literal] ++
    ([Oracle.Amd64.Deduce.hint_kissat_analyze_reason] ++
    ([Oracle.Amd64.Deduce.hint_kissat_reset_analyzed] ++
    ([Oracle.Amd64.Deduce.hint_kissat_large_on_the_fly_strengthen] ++
    ([Oracle.Amd64.Deduce.hint_kissat_binary_on_the_fly_strengthen,
      Oracle.Amd64.Deduce.hint_kissat_on_the_fly_subsume] ++
    [Oracle.Amd64.Deduce.hint_kissat_deduce_first_uip_clause]
    )))) = _
  refine hints_cons_eq (T := x64Target) ?_ ?_
  · exact h_Deduce_0
  refine hints_cons_eq (T := x64Target) ?_ ?_
  · exact h_Deduce_1
  refine hints_cons_eq (T := x64Target) ?_ ?_
  · exact h_Deduce_2
  refine hints_cons_eq (T := x64Target) ?_ ?_
  · exact h_Deduce_3
  refine hints_cons_eq (T := x64Target) ?_ ?_
  · exact h_Deduce_4
  exact hints_singleton_eq (T := x64Target) h_Deduce_5

private theorem h_Minimize_0 :
    [Oracle.Amd64.Minimize.hint_kissat_minimize_mark] =
      chunksHints Amd64.Minimize.cert.part0.chunks := by
  t_kernel_rfl

private theorem h_Minimize_1 :
    [Oracle.Amd64.Minimize.hint_kissat_sort_deduced_clause] =
      chunksHints Amd64.Minimize.KissatSortDeducedClause.cert.chunks := by
  t_kernel_rfl

private theorem h_Minimize_2 :
    [Oracle.Amd64.Minimize.hint_kissat_minimize_literal,
      Oracle.Amd64.Minimize.hint_kissat_shrink_lower_literal] =
      chunksHints Amd64.Minimize.cert.part1.chunks := by
  t_kernel_rfl

private theorem h_Minimize_3 :
    [Oracle.Amd64.Minimize.hint_kissat_shrink_block] =
      chunksHints Amd64.Minimize.KissatShrinkBlock.cert.chunks := by
  t_kernel_rfl

private theorem h_Minimize_4 :
    [Oracle.Amd64.Minimize.hint_kissat_shrink_and_minimize_impl] =
      chunksHints Amd64.Minimize.KissatShrinkAndMinimizeImpl.cert.chunks := by
  t_kernel_rfl

theorem h_sub_Minimize :
    Oracle.Amd64.Minimize.hints =
      chunksHints (SegChunks.allChunks
      [Amd64.Minimize.cert.part0, Amd64.Minimize.KissatSortDeducedClause.cert,
        Amd64.Minimize.cert.part1, Amd64.Minimize.KissatShrinkBlock.cert,
        Amd64.Minimize.KissatShrinkAndMinimizeImpl.cert]) := by
  change
    [Oracle.Amd64.Minimize.hint_kissat_minimize_mark] ++
    ([Oracle.Amd64.Minimize.hint_kissat_sort_deduced_clause] ++
    ([Oracle.Amd64.Minimize.hint_kissat_minimize_literal,
      Oracle.Amd64.Minimize.hint_kissat_shrink_lower_literal] ++
    ([Oracle.Amd64.Minimize.hint_kissat_shrink_block] ++
    [Oracle.Amd64.Minimize.hint_kissat_shrink_and_minimize_impl]
    ))) = _
  refine hints_cons_eq (T := x64Target) ?_ ?_
  · exact h_Minimize_0
  refine hints_cons_eq (T := x64Target) ?_ ?_
  · exact h_Minimize_1
  refine hints_cons_eq (T := x64Target) ?_ ?_
  · exact h_Minimize_2
  refine hints_cons_eq (T := x64Target) ?_ ?_
  · exact h_Minimize_3
  exact hints_singleton_eq (T := x64Target) h_Minimize_4

private theorem h_Learn_0 :
    [Oracle.Amd64.Learn.hint_kissat_determine_new_level] =
      chunksHints Amd64.Learn.cert.part0.chunks := by
  t_kernel_rfl

private theorem h_Learn_1 :
    [Oracle.Amd64.Learn.hint_kissat_one_literal_on_conflict_level] =
      chunksHints Amd64.Learn.KissatOneLiteralOnConflictLevel.cert.chunks := by
  t_kernel_rfl

private theorem h_Learn_2 :
    [Oracle.Amd64.Learn.hint_kissat_eagerly_subsume_last_learned] =
      chunksHints Amd64.Learn.cert.part1.chunks := by
  t_kernel_rfl

private theorem h_Learn_3 :
    [Oracle.Amd64.Learn.hint_kissat_learn_clause] =
      chunksHints Amd64.Learn.KissatLearnClause.cert.chunks := by
  t_kernel_rfl

theorem h_sub_Learn :
    Oracle.Amd64.Learn.hints =
      chunksHints (SegChunks.allChunks
      [Amd64.Learn.cert.part0, Amd64.Learn.KissatOneLiteralOnConflictLevel.cert,
        Amd64.Learn.cert.part1, Amd64.Learn.KissatLearnClause.cert]) := by
  change
    [Oracle.Amd64.Learn.hint_kissat_determine_new_level] ++
    ([Oracle.Amd64.Learn.hint_kissat_one_literal_on_conflict_level] ++
    ([Oracle.Amd64.Learn.hint_kissat_eagerly_subsume_last_learned] ++
    [Oracle.Amd64.Learn.hint_kissat_learn_clause]
    )) = _
  refine hints_cons_eq (T := x64Target) ?_ ?_
  · exact h_Learn_0
  refine hints_cons_eq (T := x64Target) ?_ ?_
  · exact h_Learn_1
  refine hints_cons_eq (T := x64Target) ?_ ?_
  · exact h_Learn_2
  exact hints_singleton_eq (T := x64Target) h_Learn_3

private theorem h_Analyze_0 :
    [Oracle.Amd64.Analyze.hint_kissat_analyze_failed_literal] =
      chunksHints Amd64.Analyze.KissatAnalyzeFailedLiteral.cert.chunks := by
  t_kernel_rfl

private theorem h_Analyze_1 :
    [Oracle.Amd64.Analyze.hint_kissat_restore_bump_analyzed_mode] =
      chunksHints Amd64.Analyze.cert.part0.chunks := by
  t_kernel_rfl

private theorem h_Analyze_2 :
    [Oracle.Amd64.Analyze.hint_kissat_analyze_reason_side_literals] =
      chunksHints Amd64.Analyze.KissatAnalyzeReasonSideLiterals.cert.chunks := by
  t_kernel_rfl

private theorem h_Analyze_3 :
    [Oracle.Amd64.Analyze.hint_kissat_analyze_core, Oracle.Amd64.Analyze.hint_kissat_analyze] =
      chunksHints Amd64.Analyze.cert.part1.chunks := by
  t_kernel_rfl

theorem h_sub_Analyze :
    Oracle.Amd64.Analyze.hints =
      chunksHints (SegChunks.allChunks
      [Amd64.Analyze.KissatAnalyzeFailedLiteral.cert, Amd64.Analyze.cert.part0,
        Amd64.Analyze.KissatAnalyzeReasonSideLiterals.cert, Amd64.Analyze.cert.part1]) := by
  change
    [Oracle.Amd64.Analyze.hint_kissat_analyze_failed_literal] ++
    ([Oracle.Amd64.Analyze.hint_kissat_restore_bump_analyzed_mode] ++
    ([Oracle.Amd64.Analyze.hint_kissat_analyze_reason_side_literals] ++
    [Oracle.Amd64.Analyze.hint_kissat_analyze_core,
      Oracle.Amd64.Analyze.hint_kissat_analyze]
    )) = _
  refine hints_cons_eq (T := x64Target) ?_ ?_
  · exact h_Analyze_0
  refine hints_cons_eq (T := x64Target) ?_ ?_
  · exact h_Analyze_1
  refine hints_cons_eq (T := x64Target) ?_ ?_
  · exact h_Analyze_2
  exact hints_singleton_eq (T := x64Target) h_Analyze_3

private theorem h_Decide_0 :
    [Oracle.Amd64.Decide.hint_kissat_next_decision_variable,
      Oracle.Amd64.Decide.hint_kissat_next_random_decision_level,
      Oracle.Amd64.Decide.hint_kissat_next_random_decision,
      Oracle.Amd64.Decide.hint_kissat_decide_core] =
      chunksHints Amd64.Decide.cert.part0.chunks := by
  t_kernel_rfl

private theorem h_Decide_1 :
    [Oracle.Amd64.Decide.hint_kissat_decide] =
      chunksHints Amd64.Decide.KissatDecide.cert.chunks := by
  t_kernel_rfl

theorem h_sub_Decide :
    Oracle.Amd64.Decide.hints =
      chunksHints (SegChunks.allChunks
      [Amd64.Decide.cert.part0, Amd64.Decide.KissatDecide.cert]) := by
  change
    [Oracle.Amd64.Decide.hint_kissat_next_decision_variable,
      Oracle.Amd64.Decide.hint_kissat_next_random_decision_level,
      Oracle.Amd64.Decide.hint_kissat_next_random_decision,
      Oracle.Amd64.Decide.hint_kissat_decide_core] ++
    [Oracle.Amd64.Decide.hint_kissat_decide] = _
  refine hints_cons_eq (T := x64Target) ?_ ?_
  · exact h_Decide_0
  exact hints_singleton_eq (T := x64Target) h_Decide_1

private theorem h_Restart_0 :
    [Oracle.Amd64.Restart.hint_kissat_restarting, Oracle.Amd64.Restart.hint_kissat_restart] =
      chunksHints Amd64.Restart.cert.part0.chunks := by
  t_kernel_rfl

private theorem h_Restart_1 :
    [Oracle.Amd64.Restart.hint_kissat_switch_search_mode] =
      chunksHints Amd64.Restart.KissatSwitchSearchMode.cert.chunks := by
  t_kernel_rfl

theorem h_sub_Restart :
    Oracle.Amd64.Restart.hints =
      chunksHints (SegChunks.allChunks
      [Amd64.Restart.cert.part0, Amd64.Restart.KissatSwitchSearchMode.cert]) := by
  change
    [Oracle.Amd64.Restart.hint_kissat_restarting, Oracle.Amd64.Restart.hint_kissat_restart] ++
    [Oracle.Amd64.Restart.hint_kissat_switch_search_mode] = _
  refine hints_cons_eq (T := x64Target) ?_ ?_
  · exact h_Restart_0
  exact hints_singleton_eq (T := x64Target) h_Restart_1

private theorem h_Extend_0 :
    [Oracle.Amd64.Extend.hint_kissat_weaken_binary,
      Oracle.Amd64.Extend.hint_kissat_weaken_clause,
      Oracle.Amd64.Extend.hint_kissat_extend_stack] =
      chunksHints Amd64.Extend.cert.part0.chunks := by
  t_kernel_rfl

private theorem h_Extend_1 :
    [Oracle.Amd64.Extend.hint_kissat_unpermute_model] =
      chunksHints Amd64.Extend.KissatUnpermuteModel.cert.chunks := by
  t_kernel_rfl

private theorem h_Extend_2 :
    [Oracle.Amd64.Extend.hint_kissat_extend] =
      chunksHints Amd64.Extend.cert.part1.chunks := by
  t_kernel_rfl

theorem h_sub_Extend :
    Oracle.Amd64.Extend.hints =
      chunksHints (SegChunks.allChunks
      [Amd64.Extend.cert.part0, Amd64.Extend.KissatUnpermuteModel.cert,
        Amd64.Extend.cert.part1]) := by
  change
    [Oracle.Amd64.Extend.hint_kissat_weaken_binary,
      Oracle.Amd64.Extend.hint_kissat_weaken_clause,
      Oracle.Amd64.Extend.hint_kissat_extend_stack] ++
    ([Oracle.Amd64.Extend.hint_kissat_unpermute_model] ++
    [Oracle.Amd64.Extend.hint_kissat_extend]
    ) = _
  refine hints_cons_eq (T := x64Target) ?_ ?_
  · exact h_Extend_0
  refine hints_cons_eq (T := x64Target) ?_ ?_
  · exact h_Extend_1
  exact hints_singleton_eq (T := x64Target) h_Extend_2

private theorem h_Lucky_0 :
    [Oracle.Amd64.Lucky.hint_kissat_lucky_order] =
      chunksHints Amd64.Lucky.KissatLuckyOrder.cert.chunks := by
  t_kernel_rfl

private theorem h_Lucky_1 :
    [Oracle.Amd64.Lucky.hint_kissat_lucky_scan] =
      chunksHints Amd64.Lucky.cert.part0.chunks := by
  t_kernel_rfl

private theorem h_Lucky_2 :
    [Oracle.Amd64.Lucky.hint_kissat_lucky_polar] =
      chunksHints Amd64.Lucky.KissatLuckyPolar.cert.chunks := by
  t_kernel_rfl

private theorem h_Lucky_3 :
    [Oracle.Amd64.Lucky.hint_kissat_lucky] =
      chunksHints Amd64.Lucky.cert.part1.chunks := by
  t_kernel_rfl

theorem h_sub_Lucky :
    Oracle.Amd64.Lucky.hints =
      chunksHints (SegChunks.allChunks
      [Amd64.Lucky.KissatLuckyOrder.cert, Amd64.Lucky.cert.part0,
        Amd64.Lucky.KissatLuckyPolar.cert, Amd64.Lucky.cert.part1]) := by
  change
    [Oracle.Amd64.Lucky.hint_kissat_lucky_order] ++
    ([Oracle.Amd64.Lucky.hint_kissat_lucky_scan] ++
    ([Oracle.Amd64.Lucky.hint_kissat_lucky_polar] ++
    [Oracle.Amd64.Lucky.hint_kissat_lucky]
    )) = _
  refine hints_cons_eq (T := x64Target) ?_ ?_
  · exact h_Lucky_0
  refine hints_cons_eq (T := x64Target) ?_ ?_
  · exact h_Lucky_1
  refine hints_cons_eq (T := x64Target) ?_ ?_
  · exact h_Lucky_2
  exact hints_singleton_eq (T := x64Target) h_Lucky_3

end LeanQbe.T.Amd64.KissatFidelityObjS1
