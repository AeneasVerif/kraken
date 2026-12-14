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
public import LeanQbe.T.Examples.Kissat.Build.Arm64.Minimize.KissatMinimizeLiteral
public import LeanQbe.T.Examples.Kissat.Build.Arm64.Minimize.KissatShrinkAndMinimizeImpl
public import LeanQbe.T.Examples.Kissat.Build.Oracle.Arm64.Learn
public import LeanQbe.T.Examples.Kissat.Build.Arm64.Learn
public import LeanQbe.T.Examples.Kissat.Build.Arm64.Learn.KissatLearnClause
public import LeanQbe.T.Examples.Kissat.Build.Oracle.Arm64.Analyze
public import LeanQbe.T.Examples.Kissat.Build.Arm64.Analyze
public import LeanQbe.T.Examples.Kissat.Build.Arm64.Analyze.KissatAnalyzeFailedLiteral
public import LeanQbe.T.Examples.Kissat.Build.Arm64.Analyze.KissatAnalyzeReasonSideLiterals
public import LeanQbe.T.Examples.Kissat.Build.Oracle.Arm64.Decide
public import LeanQbe.T.Examples.Kissat.Build.Arm64.Decide
public import LeanQbe.T.Examples.Kissat.Build.Oracle.Arm64.Restart
public import LeanQbe.T.Examples.Kissat.Build.Arm64.Restart
public import LeanQbe.T.Examples.Kissat.Build.Arm64.Restart.KissatSwitchSearchMode
public import LeanQbe.T.Examples.Kissat.Build.Oracle.Arm64.Extend
public import LeanQbe.T.Examples.Kissat.Build.Arm64.Extend
public import LeanQbe.T.Examples.Kissat.Build.Oracle.Arm64.Lucky
public import LeanQbe.T.Examples.Kissat.Build.Arm64.Lucky
public import LeanQbe.T.Examples.Kissat.Build.Arm64.Lucky.KissatLuckyOrder
public import LeanQbe.T.Examples.Kissat.Build.Arm64.Lucky.KissatLuckyPolar
import LeanQbe.T.FlatLemmas
import LeanQbe.T.MainChunkHints

/-!
# Kissat Hint-Equality Shard `S1` for `Arm64.KissatFidelityObj`
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Arm64.KissatFidelityObjS1

open LeanQbe.T LeanQbe.T.Arm64
open LeanQbe.T.MainChunkHints
open LeanQbe.T.Examples.Kissat.Build
open LeanQbe.T.Examples.Kissat.Build.Arm64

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
  refine hints_take_drop_cons armTarget 1 ?_ ?_; t_kernel_rfl
  refine hints_drop_cons armTarget 1 1 ?_ ?_; t_kernel_rfl
  refine hints_drop_cons armTarget 2 1 ?_ ?_; t_kernel_rfl
  refine hints_drop_cons armTarget 3 1 ?_ ?_; t_kernel_rfl
  refine hints_drop_cons armTarget 4 1 ?_ ?_; t_kernel_rfl
  refine hints_drop_cons armTarget 5 1 ?_ ?_; t_kernel_rfl
  refine hints_drop_cons armTarget 6 1 ?_ ?_; t_kernel_rfl
  refine hints_drop_cons armTarget 7 1 ?_ ?_; t_kernel_rfl
  refine hints_drop_cons armTarget 8 1 ?_ ?_; t_kernel_rfl
  refine hints_drop_cons armTarget 9 1 ?_ ?_; t_kernel_rfl
  refine hints_drop_cons armTarget 10 1 ?_ ?_; t_kernel_rfl
  refine hints_drop_cons armTarget 11 2 ?_ ?_; t_kernel_rfl
  refine hints_drop_cons armTarget 13 1 ?_ ?_; t_kernel_rfl
  refine hints_drop_cons armTarget 14 1 ?_ ?_; t_kernel_rfl
  refine hints_drop_cons armTarget 15 1 ?_ ?_; t_kernel_rfl
  refine hints_drop_cons armTarget 16 3 ?_ ?_; t_kernel_rfl
  refine hints_drop_cons armTarget 19 1 ?_ ?_; t_kernel_rfl
  refine hints_singleton_eq (T := armTarget) ?_; t_kernel_rfl

theorem h_sub_Compact :
    Oracle.Arm64.Compact.hints =
      chunksHints (SegChunks.allChunks
      [Arm64.Compact.cert.part0, Arm64.Compact.KissatCompactBinaries.cert,
        Arm64.Compact.KissatCompactArena.cert, Arm64.Compact.KissatCompactVariables.cert,
        Arm64.Compact.cert.part1, Arm64.Compact.KissatCompactQueue.cert,
        Arm64.Compact.cert.part2, Arm64.Compact.KissatCompact.cert]) := by
  refine hints_take_drop_cons armTarget 4 ?_ ?_; t_kernel_rfl
  refine hints_drop_cons armTarget 4 1 ?_ ?_; t_kernel_rfl
  refine hints_drop_cons armTarget 5 1 ?_ ?_; t_kernel_rfl
  refine hints_drop_cons armTarget 6 1 ?_ ?_; t_kernel_rfl
  refine hints_drop_cons armTarget 7 1 ?_ ?_; t_kernel_rfl
  refine hints_drop_cons armTarget 8 1 ?_ ?_; t_kernel_rfl
  refine hints_drop_cons armTarget 9 1 ?_ ?_; t_kernel_rfl
  refine hints_singleton_eq (T := armTarget) ?_; t_kernel_rfl

theorem h_sub_Reduce :
    Oracle.Arm64.Reduce.hints =
      chunksHints (SegChunks.allChunks
      [Arm64.Reduce.cert.part0, Arm64.Reduce.KissatSortReducibles.cert,
        Arm64.Reduce.KissatReduce.cert, Arm64.Reduce.cert.part1]) := by
  refine hints_take_drop_cons armTarget 2 ?_ ?_; t_kernel_rfl
  refine hints_drop_cons armTarget 2 1 ?_ ?_; t_kernel_rfl
  refine hints_drop_cons armTarget 3 1 ?_ ?_; t_kernel_rfl
  refine hints_singleton_eq (T := armTarget) ?_; t_kernel_rfl

theorem h_sub_Deduce :
    Oracle.Arm64.Deduce.hints =
      chunksHints (SegChunks.allChunks
      [Arm64.Deduce.cert.part0, Arm64.Deduce.KissatAnalyzeReason.cert,
        Arm64.Deduce.cert.part1, Arm64.Deduce.KissatLargeOnTheFlyStrengthen.cert,
        Arm64.Deduce.cert.part2, Arm64.Deduce.KissatDeduceFirstUipClause.cert]) := by
  refine hints_take_drop_cons armTarget 1 ?_ ?_; t_kernel_rfl
  refine hints_drop_cons armTarget 1 1 ?_ ?_; t_kernel_rfl
  refine hints_drop_cons armTarget 2 1 ?_ ?_; t_kernel_rfl
  refine hints_drop_cons armTarget 3 1 ?_ ?_; t_kernel_rfl
  refine hints_drop_cons armTarget 4 2 ?_ ?_; t_kernel_rfl
  refine hints_singleton_eq (T := armTarget) ?_; t_kernel_rfl

theorem h_sub_Minimize :
    Oracle.Arm64.Minimize.hints =
      chunksHints (SegChunks.allChunks
      [Arm64.Minimize.cert.part0, Arm64.Minimize.KissatSortDeducedClause.cert,
        Arm64.Minimize.KissatMinimizeLiteral.cert, Arm64.Minimize.cert.part1,
        Arm64.Minimize.KissatShrinkAndMinimizeImpl.cert]) := by
  refine hints_take_drop_cons armTarget 1 ?_ ?_; t_kernel_rfl
  refine hints_drop_cons armTarget 1 1 ?_ ?_; t_kernel_rfl
  refine hints_drop_cons armTarget 2 1 ?_ ?_; t_kernel_rfl
  refine hints_drop_cons armTarget 3 2 ?_ ?_; t_kernel_rfl
  refine hints_singleton_eq (T := armTarget) ?_; t_kernel_rfl

theorem h_sub_Learn :
    Oracle.Arm64.Learn.hints =
      chunksHints (SegChunks.allChunks
      [Arm64.Learn.cert.part0, Arm64.Learn.KissatLearnClause.cert]) := by
  refine hints_take_drop_cons armTarget 3 ?_ ?_; t_kernel_rfl
  refine hints_singleton_eq (T := armTarget) ?_; t_kernel_rfl

theorem h_sub_Analyze :
    Oracle.Arm64.Analyze.hints =
      chunksHints (SegChunks.allChunks
      [Arm64.Analyze.KissatAnalyzeFailedLiteral.cert, Arm64.Analyze.cert.part0,
        Arm64.Analyze.KissatAnalyzeReasonSideLiterals.cert, Arm64.Analyze.cert.part1]) := by
  refine hints_take_drop_cons armTarget 1 ?_ ?_; t_kernel_rfl
  refine hints_drop_cons armTarget 1 1 ?_ ?_; t_kernel_rfl
  refine hints_drop_cons armTarget 2 1 ?_ ?_; t_kernel_rfl
  refine hints_singleton_eq (T := armTarget) ?_; t_kernel_rfl

theorem h_sub_Decide :
    Oracle.Arm64.Decide.hints =
      chunksHints Arm64.Decide.cert.chunks := by
  t_kernel_rfl

theorem h_sub_Restart :
    Oracle.Arm64.Restart.hints =
      chunksHints (SegChunks.allChunks
      [Arm64.Restart.cert.part0, Arm64.Restart.KissatSwitchSearchMode.cert]) := by
  refine hints_take_drop_cons armTarget 2 ?_ ?_; t_kernel_rfl
  refine hints_singleton_eq (T := armTarget) ?_; t_kernel_rfl

theorem h_sub_Extend :
    Oracle.Arm64.Extend.hints =
      chunksHints Arm64.Extend.cert.chunks := by
  t_kernel_rfl

theorem h_sub_Lucky :
    Oracle.Arm64.Lucky.hints =
      chunksHints (SegChunks.allChunks
      [Arm64.Lucky.KissatLuckyOrder.cert, Arm64.Lucky.cert.part0,
        Arm64.Lucky.KissatLuckyPolar.cert, Arm64.Lucky.cert.part1]) := by
  refine hints_take_drop_cons armTarget 1 ?_ ?_; t_kernel_rfl
  refine hints_drop_cons armTarget 1 1 ?_ ?_; t_kernel_rfl
  refine hints_drop_cons armTarget 2 1 ?_ ?_; t_kernel_rfl
  refine hints_singleton_eq (T := armTarget) ?_; t_kernel_rfl

end LeanQbe.T.Arm64.KissatFidelityObjS1
