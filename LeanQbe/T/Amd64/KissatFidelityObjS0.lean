/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.MainCertSegApi
public import LeanQbe.T.Amd64.TargLemmas
public import LeanQbe.T.Examples.Kissat.Build.Oracle.Amd64.Float64
public import LeanQbe.T.Examples.Kissat.Build.Amd64.Float64
public import LeanQbe.T.Examples.Kissat.Build.Amd64.Float64.F64uMul
public import LeanQbe.T.Examples.Kissat.Build.Amd64.Float64.F64uDiv
public import LeanQbe.T.Examples.Kissat.Build.Amd64.Float64.F64uInvU64
public import LeanQbe.T.Examples.Kissat.Build.Oracle.Amd64.Dimacs
public import LeanQbe.T.Examples.Kissat.Build.Amd64.Dimacs
public import LeanQbe.T.Examples.Kissat.Build.Amd64.Dimacs.KissatParseHeader
public import LeanQbe.T.Examples.Kissat.Build.Oracle.Amd64.Limits
public import LeanQbe.T.Examples.Kissat.Build.Amd64.Limits
public import LeanQbe.T.Examples.Kissat.Build.Amd64.Limits.KissatScaleDeltaProbe
public import LeanQbe.T.Examples.Kissat.Build.Amd64.Limits.KissatUpdateSmooth
public import LeanQbe.T.Examples.Kissat.Build.Amd64.Limits.KissatModeStateInit
public import LeanQbe.T.Examples.Kissat.Build.Amd64.Limits.KissatSwapAverages
public import LeanQbe.T.Examples.Kissat.Build.Oracle.Amd64.Arena
public import LeanQbe.T.Examples.Kissat.Build.Amd64.Arena
public import LeanQbe.T.Examples.Kissat.Build.Oracle.Amd64.Watch
public import LeanQbe.T.Examples.Kissat.Build.Amd64.Watch
public import LeanQbe.T.Examples.Kissat.Build.Amd64.Watch.KissatVectorRadixSort
public import LeanQbe.T.Examples.Kissat.Build.Amd64.Watch.KissatDefragVectorsImpl
public import LeanQbe.T.Examples.Kissat.Build.Amd64.Watch.KissatPushWatchSlow
public import LeanQbe.T.Examples.Kissat.Build.Amd64.Watch.KissatPushWatchImpl
public import LeanQbe.T.Examples.Kissat.Build.Amd64.Watch.KissatPushWatch
public import LeanQbe.T.Examples.Kissat.Build.Amd64.Watch.KissatUnwatchLarge
public import LeanQbe.T.Examples.Kissat.Build.Amd64.Watch.KissatDeleteBinary
public import LeanQbe.T.Examples.Kissat.Build.Amd64.Watch.KissatPrioritizeBinaries
public import LeanQbe.T.Examples.Kissat.Build.Amd64.Watch.KissatSortBinaryWatches
public import LeanQbe.T.Examples.Kissat.Build.Amd64.Watch.KissatHasTernary
public import LeanQbe.T.Examples.Kissat.Build.Oracle.Amd64.Heap
public import LeanQbe.T.Examples.Kissat.Build.Amd64.Heap
public import LeanQbe.T.Examples.Kissat.Build.Oracle.Amd64.Backtrack
public import LeanQbe.T.Examples.Kissat.Build.Amd64.Backtrack
public import LeanQbe.T.Examples.Kissat.Build.Amd64.Backtrack.KissatDeactivateVariable
public import LeanQbe.T.Examples.Kissat.Build.Amd64.Backtrack.KissatBacktrackAfterConflict
public import LeanQbe.T.Examples.Kissat.Build.Oracle.Amd64.Clause
public import LeanQbe.T.Examples.Kissat.Build.Amd64.Clause
public import LeanQbe.T.Examples.Kissat.Build.Oracle.Amd64.Tiers
public import LeanQbe.T.Examples.Kissat.Build.Amd64.Tiers
public import LeanQbe.T.Examples.Kissat.Build.Amd64.Tiers.KissatComputeTierLimitsMode
public import LeanQbe.T.Examples.Kissat.Build.Oracle.Amd64.Bump
public import LeanQbe.T.Examples.Kissat.Build.Amd64.Bump
public import LeanQbe.T.Examples.Kissat.Build.Amd64.Bump.KissatSortBumpQueue
public import LeanQbe.T.Examples.Kissat.Build.Amd64.Bump.KissatBumpAnalyzed
public import LeanQbe.T.Examples.Kissat.Build.Oracle.Amd64.Internal
public import LeanQbe.T.Examples.Kissat.Build.Amd64.Internal
public import LeanQbe.T.Examples.Kissat.Build.Amd64.Internal.KissatZeroTablesPart1
public import LeanQbe.T.Examples.Kissat.Build.Amd64.Internal.KissatZeroTablesPart2
public import LeanQbe.T.Examples.Kissat.Build.Amd64.Internal.KissatInitHeader
public import LeanQbe.T.Examples.Kissat.Build.Oracle.Amd64.PropSearch
public import LeanQbe.T.Examples.Kissat.Build.Amd64.PropSearch
public import LeanQbe.T.Examples.Kissat.Build.Amd64.PropSearch.KissatPropagateIgnoreHot
public import LeanQbe.T.Examples.Kissat.Build.Amd64.PropSearch.KissatSearchPropagate
public import LeanQbe.T.Examples.Kissat.Build.Amd64.PropSearch.KissatPropagateBeyondConflicts
public import LeanQbe.T.Examples.Kissat.Build.Oracle.Amd64.Parse
public import LeanQbe.T.Examples.Kissat.Build.Amd64.Parse
public import LeanQbe.T.Examples.Kissat.Build.Amd64.Parse.KissatParseDimacsBodyImpl
import LeanQbe.T.FlatLemmas
import LeanQbe.T.MainChunkHints

/-!
# Kissat Hint-Equality Shard `S0` for `Amd64.KissatFidelityObj`
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Amd64.KissatFidelityObjS0

open LeanQbe.T LeanQbe.T.Amd64
open LeanQbe.T.MainChunkHints
open LeanQbe.T.Examples.Kissat.Build
open LeanQbe.T.Examples.Kissat.Build.Amd64

theorem h_sub_Float64 :
    Oracle.Amd64.Float64.hints =
      chunksHints (SegChunks.allChunks
      [Amd64.Float64.cert.part0, Amd64.Float64.F64uMul.cert, Amd64.Float64.F64uDiv.cert,
        Amd64.Float64.F64uInvU64.cert, Amd64.Float64.cert.part1]) := by
  refine hints_take_drop_cons x64Target 5 ?_ ?_; t_kernel_rfl
  refine hints_drop_cons x64Target 5 1 ?_ ?_; t_kernel_rfl
  refine hints_drop_cons x64Target 6 1 ?_ ?_; t_kernel_rfl
  refine hints_drop_cons x64Target 7 1 ?_ ?_; t_kernel_rfl
  refine hints_singleton_eq (T := x64Target) ?_; t_kernel_rfl

theorem h_sub_Dimacs :
    Oracle.Amd64.Dimacs.hints =
      chunksHints (SegChunks.allChunks
      [Amd64.Dimacs.cert.part0, Amd64.Dimacs.KissatParseHeader.cert,
        Amd64.Dimacs.cert.part1]) := by
  refine hints_take_drop_cons x64Target 5 ?_ ?_; t_kernel_rfl
  refine hints_drop_cons x64Target 5 1 ?_ ?_; t_kernel_rfl
  refine hints_singleton_eq (T := x64Target) ?_; t_kernel_rfl

theorem h_sub_Limits :
    Oracle.Amd64.Limits.hints =
      chunksHints (SegChunks.allChunks
      [Amd64.Limits.cert.part0, Amd64.Limits.KissatScaleDeltaProbe.cert,
        Amd64.Limits.KissatUpdateSmooth.cert, Amd64.Limits.cert.part1,
        Amd64.Limits.KissatModeStateInit.cert, Amd64.Limits.KissatSwapAverages.cert]) := by
  refine hints_take_drop_cons x64Target 3 ?_ ?_; t_kernel_rfl
  refine hints_drop_cons x64Target 3 1 ?_ ?_; t_kernel_rfl
  refine hints_drop_cons x64Target 4 1 ?_ ?_; t_kernel_rfl
  refine hints_drop_cons x64Target 5 10 ?_ ?_; t_kernel_rfl
  refine hints_drop_cons x64Target 15 1 ?_ ?_; t_kernel_rfl
  refine hints_singleton_eq (T := x64Target) ?_; t_kernel_rfl

theorem h_sub_Arena :
    Oracle.Amd64.Arena.hints =
      chunksHints Amd64.Arena.cert.chunks := by
  t_kernel_rfl

theorem h_sub_Watch :
    Oracle.Amd64.Watch.hints =
      chunksHints (SegChunks.allChunks
      [Amd64.Watch.cert.part0, Amd64.Watch.KissatVectorRadixSort.cert,
        Amd64.Watch.KissatDefragVectorsImpl.cert, Amd64.Watch.KissatPushWatchSlow.cert,
        Amd64.Watch.KissatPushWatchImpl.cert, Amd64.Watch.cert.part1,
        Amd64.Watch.KissatPushWatch.cert, Amd64.Watch.cert.part2,
        Amd64.Watch.KissatUnwatchLarge.cert, Amd64.Watch.cert.part3,
        Amd64.Watch.KissatDeleteBinary.cert, Amd64.Watch.KissatPrioritizeBinaries.cert,
        Amd64.Watch.KissatSortBinaryWatches.cert, Amd64.Watch.KissatHasTernary.cert,
        Amd64.Watch.cert.part4]) := by
  refine hints_take_drop_cons x64Target 1 ?_ ?_; t_kernel_rfl
  refine hints_drop_cons x64Target 1 1 ?_ ?_; t_kernel_rfl
  refine hints_drop_cons x64Target 2 1 ?_ ?_; t_kernel_rfl
  refine hints_drop_cons x64Target 3 1 ?_ ?_; t_kernel_rfl
  refine hints_drop_cons x64Target 4 1 ?_ ?_; t_kernel_rfl
  refine hints_drop_cons x64Target 5 1 ?_ ?_; t_kernel_rfl
  refine hints_drop_cons x64Target 6 1 ?_ ?_; t_kernel_rfl
  refine hints_drop_cons x64Target 7 1 ?_ ?_; t_kernel_rfl
  refine hints_drop_cons x64Target 8 1 ?_ ?_; t_kernel_rfl
  refine hints_drop_cons x64Target 9 2 ?_ ?_; t_kernel_rfl
  refine hints_drop_cons x64Target 11 1 ?_ ?_; t_kernel_rfl
  refine hints_drop_cons x64Target 12 1 ?_ ?_; t_kernel_rfl
  refine hints_drop_cons x64Target 13 1 ?_ ?_; t_kernel_rfl
  refine hints_drop_cons x64Target 14 1 ?_ ?_; t_kernel_rfl
  refine hints_singleton_eq (T := x64Target) ?_; t_kernel_rfl

theorem h_sub_Heap :
    Oracle.Amd64.Heap.hints =
      chunksHints Amd64.Heap.cert.chunks := by
  t_kernel_rfl

theorem h_sub_Backtrack :
    Oracle.Amd64.Backtrack.hints =
      chunksHints (SegChunks.allChunks
      [Amd64.Backtrack.KissatDeactivateVariable.cert, Amd64.Backtrack.cert.part0,
        Amd64.Backtrack.KissatBacktrackAfterConflict.cert]) := by
  refine hints_take_drop_cons x64Target 1 ?_ ?_; t_kernel_rfl
  refine hints_drop_cons x64Target 1 5 ?_ ?_; t_kernel_rfl
  refine hints_singleton_eq (T := x64Target) ?_; t_kernel_rfl

theorem h_sub_Clause :
    Oracle.Amd64.Clause.hints =
      chunksHints Amd64.Clause.cert.chunks := by
  t_kernel_rfl

theorem h_sub_Tiers :
    Oracle.Amd64.Tiers.hints =
      chunksHints (SegChunks.allChunks
      [Amd64.Tiers.cert.part0, Amd64.Tiers.KissatComputeTierLimitsMode.cert,
        Amd64.Tiers.cert.part1]) := by
  refine hints_take_drop_cons x64Target 4 ?_ ?_; t_kernel_rfl
  refine hints_drop_cons x64Target 4 1 ?_ ?_; t_kernel_rfl
  refine hints_singleton_eq (T := x64Target) ?_; t_kernel_rfl

theorem h_sub_Bump :
    Oracle.Amd64.Bump.hints =
      chunksHints (SegChunks.allChunks
      [Amd64.Bump.cert.part0, Amd64.Bump.KissatSortBumpQueue.cert,
        Amd64.Bump.KissatBumpAnalyzed.cert]) := by
  refine hints_take_drop_cons x64Target 7 ?_ ?_; t_kernel_rfl
  refine hints_drop_cons x64Target 7 1 ?_ ?_; t_kernel_rfl
  refine hints_singleton_eq (T := x64Target) ?_; t_kernel_rfl

theorem h_sub_Internal :
    Oracle.Amd64.Internal.hints =
      chunksHints (SegChunks.allChunks
      [Amd64.Internal.KissatZeroTablesPart1.cert, Amd64.Internal.KissatZeroTablesPart2.cert,
        Amd64.Internal.cert.part0, Amd64.Internal.KissatInitHeader.cert,
        Amd64.Internal.cert.part1]) := by
  refine hints_take_drop_cons x64Target 1 ?_ ?_; t_kernel_rfl
  refine hints_drop_cons x64Target 1 1 ?_ ?_; t_kernel_rfl
  refine hints_drop_cons x64Target 2 2 ?_ ?_; t_kernel_rfl
  refine hints_drop_cons x64Target 4 1 ?_ ?_; t_kernel_rfl
  refine hints_singleton_eq (T := x64Target) ?_; t_kernel_rfl

theorem h_sub_PropSearch :
    Oracle.Amd64.PropSearch.hints =
      chunksHints (SegChunks.allChunks
      [Amd64.PropSearch.cert.part0, Amd64.PropSearch.KissatPropagateIgnoreHot.cert,
        Amd64.PropSearch.cert.part1, Amd64.PropSearch.KissatSearchPropagate.cert,
        Amd64.PropSearch.cert.part2, Amd64.PropSearch.KissatPropagateBeyondConflicts.cert]) := by
  refine hints_take_drop_cons x64Target 3 ?_ ?_; t_kernel_rfl
  refine hints_drop_cons x64Target 3 1 ?_ ?_; t_kernel_rfl
  refine hints_drop_cons x64Target 4 1 ?_ ?_; t_kernel_rfl
  refine hints_drop_cons x64Target 5 1 ?_ ?_; t_kernel_rfl
  refine hints_drop_cons x64Target 6 1 ?_ ?_; t_kernel_rfl
  refine hints_singleton_eq (T := x64Target) ?_; t_kernel_rfl

theorem h_sub_Parse :
    Oracle.Amd64.Parse.hints =
      chunksHints (SegChunks.allChunks
      [Amd64.Parse.cert.part0, Amd64.Parse.KissatParseDimacsBodyImpl.cert,
        Amd64.Parse.cert.part1]) := by
  refine hints_take_drop_cons x64Target 3 ?_ ?_; t_kernel_rfl
  refine hints_drop_cons x64Target 3 1 ?_ ?_; t_kernel_rfl
  refine hints_singleton_eq (T := x64Target) ?_; t_kernel_rfl

end LeanQbe.T.Amd64.KissatFidelityObjS0
