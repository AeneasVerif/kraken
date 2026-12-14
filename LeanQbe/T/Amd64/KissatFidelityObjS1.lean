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
public import LeanQbe.T.Examples.Kissat.Build.Amd64.Minimize.KissatMinimizeLiteral
public import LeanQbe.T.Examples.Kissat.Build.Amd64.Minimize.KissatShrinkAndMinimizeImpl
public import LeanQbe.T.Examples.Kissat.Build.Oracle.Amd64.Learn
public import LeanQbe.T.Examples.Kissat.Build.Amd64.Learn
public import LeanQbe.T.Examples.Kissat.Build.Amd64.Learn.KissatLearnClause
public import LeanQbe.T.Examples.Kissat.Build.Oracle.Amd64.Analyze
public import LeanQbe.T.Examples.Kissat.Build.Amd64.Analyze
public import LeanQbe.T.Examples.Kissat.Build.Amd64.Analyze.KissatAnalyzeFailedLiteral
public import LeanQbe.T.Examples.Kissat.Build.Amd64.Analyze.KissatAnalyzeReasonSideLiterals
public import LeanQbe.T.Examples.Kissat.Build.Oracle.Amd64.Decide
public import LeanQbe.T.Examples.Kissat.Build.Amd64.Decide
public import LeanQbe.T.Examples.Kissat.Build.Oracle.Amd64.Restart
public import LeanQbe.T.Examples.Kissat.Build.Amd64.Restart
public import LeanQbe.T.Examples.Kissat.Build.Amd64.Restart.KissatSwitchSearchMode
public import LeanQbe.T.Examples.Kissat.Build.Oracle.Amd64.Extend
public import LeanQbe.T.Examples.Kissat.Build.Amd64.Extend
public import LeanQbe.T.Examples.Kissat.Build.Oracle.Amd64.Lucky
public import LeanQbe.T.Examples.Kissat.Build.Amd64.Lucky
public import LeanQbe.T.Examples.Kissat.Build.Amd64.Lucky.KissatLuckyOrder
public import LeanQbe.T.Examples.Kissat.Build.Amd64.Lucky.KissatLuckyPolar
import LeanQbe.T.FlatLemmas
import LeanQbe.T.MainChunkHints

/-!
# Kissat Hint-Equality Shard `S1` for `Amd64.KissatFidelityObj`
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Amd64.KissatFidelityObjS1

open LeanQbe.T LeanQbe.T.Amd64
open LeanQbe.T.MainChunkHints
open LeanQbe.T.Examples.Kissat.Build
open LeanQbe.T.Examples.Kissat.Build.Amd64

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
  refine hints_take_drop_cons x64Target 1 ?_ ?_; t_kernel_rfl
  refine hints_drop_cons x64Target 1 1 ?_ ?_; t_kernel_rfl
  refine hints_drop_cons x64Target 2 1 ?_ ?_; t_kernel_rfl
  refine hints_drop_cons x64Target 3 1 ?_ ?_; t_kernel_rfl
  refine hints_drop_cons x64Target 4 1 ?_ ?_; t_kernel_rfl
  refine hints_drop_cons x64Target 5 1 ?_ ?_; t_kernel_rfl
  refine hints_drop_cons x64Target 6 1 ?_ ?_; t_kernel_rfl
  refine hints_drop_cons x64Target 7 1 ?_ ?_; t_kernel_rfl
  refine hints_drop_cons x64Target 8 1 ?_ ?_; t_kernel_rfl
  refine hints_drop_cons x64Target 9 1 ?_ ?_; t_kernel_rfl
  refine hints_drop_cons x64Target 10 1 ?_ ?_; t_kernel_rfl
  refine hints_drop_cons x64Target 11 2 ?_ ?_; t_kernel_rfl
  refine hints_drop_cons x64Target 13 1 ?_ ?_; t_kernel_rfl
  refine hints_drop_cons x64Target 14 1 ?_ ?_; t_kernel_rfl
  refine hints_drop_cons x64Target 15 1 ?_ ?_; t_kernel_rfl
  refine hints_drop_cons x64Target 16 3 ?_ ?_; t_kernel_rfl
  refine hints_drop_cons x64Target 19 1 ?_ ?_; t_kernel_rfl
  refine hints_singleton_eq (T := x64Target) ?_; t_kernel_rfl

theorem h_sub_Compact :
    Oracle.Amd64.Compact.hints =
      chunksHints (SegChunks.allChunks
      [Amd64.Compact.cert.part0, Amd64.Compact.KissatCompactBinaries.cert,
        Amd64.Compact.KissatCompactArena.cert, Amd64.Compact.KissatCompactVariables.cert,
        Amd64.Compact.cert.part1, Amd64.Compact.KissatCompactQueue.cert,
        Amd64.Compact.cert.part2, Amd64.Compact.KissatCompact.cert]) := by
  refine hints_take_drop_cons x64Target 4 ?_ ?_; t_kernel_rfl
  refine hints_drop_cons x64Target 4 1 ?_ ?_; t_kernel_rfl
  refine hints_drop_cons x64Target 5 1 ?_ ?_; t_kernel_rfl
  refine hints_drop_cons x64Target 6 1 ?_ ?_; t_kernel_rfl
  refine hints_drop_cons x64Target 7 1 ?_ ?_; t_kernel_rfl
  refine hints_drop_cons x64Target 8 1 ?_ ?_; t_kernel_rfl
  refine hints_drop_cons x64Target 9 1 ?_ ?_; t_kernel_rfl
  refine hints_singleton_eq (T := x64Target) ?_; t_kernel_rfl

theorem h_sub_Reduce :
    Oracle.Amd64.Reduce.hints =
      chunksHints (SegChunks.allChunks
      [Amd64.Reduce.cert.part0, Amd64.Reduce.KissatSortReducibles.cert,
        Amd64.Reduce.KissatReduce.cert, Amd64.Reduce.cert.part1]) := by
  refine hints_take_drop_cons x64Target 2 ?_ ?_; t_kernel_rfl
  refine hints_drop_cons x64Target 2 1 ?_ ?_; t_kernel_rfl
  refine hints_drop_cons x64Target 3 1 ?_ ?_; t_kernel_rfl
  refine hints_singleton_eq (T := x64Target) ?_; t_kernel_rfl

theorem h_sub_Deduce :
    Oracle.Amd64.Deduce.hints =
      chunksHints (SegChunks.allChunks
      [Amd64.Deduce.cert.part0, Amd64.Deduce.KissatAnalyzeReason.cert,
        Amd64.Deduce.cert.part1, Amd64.Deduce.KissatLargeOnTheFlyStrengthen.cert,
        Amd64.Deduce.cert.part2, Amd64.Deduce.KissatDeduceFirstUipClause.cert]) := by
  refine hints_take_drop_cons x64Target 1 ?_ ?_; t_kernel_rfl
  refine hints_drop_cons x64Target 1 1 ?_ ?_; t_kernel_rfl
  refine hints_drop_cons x64Target 2 1 ?_ ?_; t_kernel_rfl
  refine hints_drop_cons x64Target 3 1 ?_ ?_; t_kernel_rfl
  refine hints_drop_cons x64Target 4 2 ?_ ?_; t_kernel_rfl
  refine hints_singleton_eq (T := x64Target) ?_; t_kernel_rfl

theorem h_sub_Minimize :
    Oracle.Amd64.Minimize.hints =
      chunksHints (SegChunks.allChunks
      [Amd64.Minimize.cert.part0, Amd64.Minimize.KissatSortDeducedClause.cert,
        Amd64.Minimize.KissatMinimizeLiteral.cert, Amd64.Minimize.cert.part1,
        Amd64.Minimize.KissatShrinkAndMinimizeImpl.cert]) := by
  refine hints_take_drop_cons x64Target 1 ?_ ?_; t_kernel_rfl
  refine hints_drop_cons x64Target 1 1 ?_ ?_; t_kernel_rfl
  refine hints_drop_cons x64Target 2 1 ?_ ?_; t_kernel_rfl
  refine hints_drop_cons x64Target 3 2 ?_ ?_; t_kernel_rfl
  refine hints_singleton_eq (T := x64Target) ?_; t_kernel_rfl

theorem h_sub_Learn :
    Oracle.Amd64.Learn.hints =
      chunksHints (SegChunks.allChunks
      [Amd64.Learn.cert.part0, Amd64.Learn.KissatLearnClause.cert]) := by
  refine hints_take_drop_cons x64Target 3 ?_ ?_; t_kernel_rfl
  refine hints_singleton_eq (T := x64Target) ?_; t_kernel_rfl

theorem h_sub_Analyze :
    Oracle.Amd64.Analyze.hints =
      chunksHints (SegChunks.allChunks
      [Amd64.Analyze.KissatAnalyzeFailedLiteral.cert, Amd64.Analyze.cert.part0,
        Amd64.Analyze.KissatAnalyzeReasonSideLiterals.cert, Amd64.Analyze.cert.part1]) := by
  refine hints_take_drop_cons x64Target 1 ?_ ?_; t_kernel_rfl
  refine hints_drop_cons x64Target 1 1 ?_ ?_; t_kernel_rfl
  refine hints_drop_cons x64Target 2 1 ?_ ?_; t_kernel_rfl
  refine hints_singleton_eq (T := x64Target) ?_; t_kernel_rfl

theorem h_sub_Decide :
    Oracle.Amd64.Decide.hints =
      chunksHints Amd64.Decide.cert.chunks := by
  t_kernel_rfl

theorem h_sub_Restart :
    Oracle.Amd64.Restart.hints =
      chunksHints (SegChunks.allChunks
      [Amd64.Restart.cert.part0, Amd64.Restart.KissatSwitchSearchMode.cert]) := by
  refine hints_take_drop_cons x64Target 2 ?_ ?_; t_kernel_rfl
  refine hints_singleton_eq (T := x64Target) ?_; t_kernel_rfl

theorem h_sub_Extend :
    Oracle.Amd64.Extend.hints =
      chunksHints Amd64.Extend.cert.chunks := by
  t_kernel_rfl

theorem h_sub_Lucky :
    Oracle.Amd64.Lucky.hints =
      chunksHints (SegChunks.allChunks
      [Amd64.Lucky.KissatLuckyOrder.cert, Amd64.Lucky.cert.part0,
        Amd64.Lucky.KissatLuckyPolar.cert, Amd64.Lucky.cert.part1]) := by
  refine hints_take_drop_cons x64Target 1 ?_ ?_; t_kernel_rfl
  refine hints_drop_cons x64Target 1 1 ?_ ?_; t_kernel_rfl
  refine hints_drop_cons x64Target 2 1 ?_ ?_; t_kernel_rfl
  refine hints_singleton_eq (T := x64Target) ?_; t_kernel_rfl

end LeanQbe.T.Amd64.KissatFidelityObjS1
