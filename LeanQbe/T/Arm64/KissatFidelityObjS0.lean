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
public import LeanQbe.T.Examples.Kissat.Build.Arm64.Backtrack.KissatBacktrackAfterConflict
public import LeanQbe.T.Examples.Kissat.Build.Oracle.Arm64.Clause
public import LeanQbe.T.Examples.Kissat.Build.Arm64.Clause
public import LeanQbe.T.Examples.Kissat.Build.Oracle.Arm64.Tiers
public import LeanQbe.T.Examples.Kissat.Build.Arm64.Tiers
public import LeanQbe.T.Examples.Kissat.Build.Arm64.Tiers.KissatComputeTierLimitsMode
public import LeanQbe.T.Examples.Kissat.Build.Oracle.Arm64.Bump
public import LeanQbe.T.Examples.Kissat.Build.Arm64.Bump
public import LeanQbe.T.Examples.Kissat.Build.Arm64.Bump.KissatSortBumpQueue
public import LeanQbe.T.Examples.Kissat.Build.Arm64.Bump.KissatBumpAnalyzed
public import LeanQbe.T.Examples.Kissat.Build.Oracle.Arm64.Internal
public import LeanQbe.T.Examples.Kissat.Build.Arm64.Internal
public import LeanQbe.T.Examples.Kissat.Build.Arm64.Internal.KissatZeroTablesPart1
public import LeanQbe.T.Examples.Kissat.Build.Arm64.Internal.KissatZeroTablesPart2
public import LeanQbe.T.Examples.Kissat.Build.Arm64.Internal.KissatInitHeader
public import LeanQbe.T.Examples.Kissat.Build.Oracle.Arm64.PropSearch
public import LeanQbe.T.Examples.Kissat.Build.Arm64.PropSearch
public import LeanQbe.T.Examples.Kissat.Build.Arm64.PropSearch.KissatPropagateIgnoreHot
public import LeanQbe.T.Examples.Kissat.Build.Arm64.PropSearch.KissatSearchPropagate
public import LeanQbe.T.Examples.Kissat.Build.Arm64.PropSearch.KissatPropagateBeyondConflicts
public import LeanQbe.T.Examples.Kissat.Build.Oracle.Arm64.Parse
public import LeanQbe.T.Examples.Kissat.Build.Arm64.Parse
public import LeanQbe.T.Examples.Kissat.Build.Arm64.Parse.KissatParseDimacsBodyImpl
import LeanQbe.T.FlatLemmas
import LeanQbe.T.MainChunkHints

/-!
# Kissat Hint-Equality Shard `S0` for `Arm64.KissatFidelityObj`
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Arm64.KissatFidelityObjS0

open LeanQbe.T LeanQbe.T.Arm64
open LeanQbe.T.MainChunkHints
open LeanQbe.T.Examples.Kissat.Build
open LeanQbe.T.Examples.Kissat.Build.Arm64

theorem h_sub_Float64 :
    Oracle.Arm64.Float64.hints =
      chunksHints (SegChunks.allChunks
      [Arm64.Float64.cert.part0, Arm64.Float64.F64uMul.cert, Arm64.Float64.F64uDiv.cert,
        Arm64.Float64.F64uInvU64.cert, Arm64.Float64.cert.part1]) := by
  refine hints_take_drop_cons armTarget 5 ?_ ?_; t_kernel_rfl
  refine hints_drop_cons armTarget 5 1 ?_ ?_; t_kernel_rfl
  refine hints_drop_cons armTarget 6 1 ?_ ?_; t_kernel_rfl
  refine hints_drop_cons armTarget 7 1 ?_ ?_; t_kernel_rfl
  refine hints_singleton_eq (T := armTarget) ?_; t_kernel_rfl

theorem h_sub_Dimacs :
    Oracle.Arm64.Dimacs.hints =
      chunksHints (SegChunks.allChunks
      [Arm64.Dimacs.cert.part0, Arm64.Dimacs.KissatParseHeader.cert,
        Arm64.Dimacs.cert.part1]) := by
  refine hints_take_drop_cons armTarget 5 ?_ ?_; t_kernel_rfl
  refine hints_drop_cons armTarget 5 1 ?_ ?_; t_kernel_rfl
  refine hints_singleton_eq (T := armTarget) ?_; t_kernel_rfl

theorem h_sub_Limits :
    Oracle.Arm64.Limits.hints =
      chunksHints (SegChunks.allChunks
      [Arm64.Limits.cert.part0, Arm64.Limits.KissatScaleDeltaProbe.cert,
        Arm64.Limits.KissatUpdateSmooth.cert, Arm64.Limits.cert.part1,
        Arm64.Limits.KissatModeStateInit.cert, Arm64.Limits.KissatSwapAverages.cert]) := by
  refine hints_take_drop_cons armTarget 3 ?_ ?_; t_kernel_rfl
  refine hints_drop_cons armTarget 3 1 ?_ ?_; t_kernel_rfl
  refine hints_drop_cons armTarget 4 1 ?_ ?_; t_kernel_rfl
  refine hints_drop_cons armTarget 5 10 ?_ ?_; t_kernel_rfl
  refine hints_drop_cons armTarget 15 1 ?_ ?_; t_kernel_rfl
  refine hints_singleton_eq (T := armTarget) ?_; t_kernel_rfl

theorem h_sub_Arena :
    Oracle.Arm64.Arena.hints =
      chunksHints Arm64.Arena.cert.chunks := by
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
  refine hints_take_drop_cons armTarget 1 ?_ ?_; t_kernel_rfl
  refine hints_drop_cons armTarget 1 1 ?_ ?_; t_kernel_rfl
  refine hints_drop_cons armTarget 2 1 ?_ ?_; t_kernel_rfl
  refine hints_drop_cons armTarget 3 1 ?_ ?_; t_kernel_rfl
  refine hints_drop_cons armTarget 4 1 ?_ ?_; t_kernel_rfl
  refine hints_drop_cons armTarget 5 1 ?_ ?_; t_kernel_rfl
  refine hints_drop_cons armTarget 6 1 ?_ ?_; t_kernel_rfl
  refine hints_drop_cons armTarget 7 1 ?_ ?_; t_kernel_rfl
  refine hints_drop_cons armTarget 8 1 ?_ ?_; t_kernel_rfl
  refine hints_drop_cons armTarget 9 2 ?_ ?_; t_kernel_rfl
  refine hints_drop_cons armTarget 11 1 ?_ ?_; t_kernel_rfl
  refine hints_drop_cons armTarget 12 1 ?_ ?_; t_kernel_rfl
  refine hints_drop_cons armTarget 13 1 ?_ ?_; t_kernel_rfl
  refine hints_drop_cons armTarget 14 1 ?_ ?_; t_kernel_rfl
  refine hints_singleton_eq (T := armTarget) ?_; t_kernel_rfl

theorem h_sub_Heap :
    Oracle.Arm64.Heap.hints =
      chunksHints Arm64.Heap.cert.chunks := by
  t_kernel_rfl

theorem h_sub_Backtrack :
    Oracle.Arm64.Backtrack.hints =
      chunksHints (SegChunks.allChunks
      [Arm64.Backtrack.KissatDeactivateVariable.cert, Arm64.Backtrack.cert.part0,
        Arm64.Backtrack.KissatBacktrackAfterConflict.cert]) := by
  refine hints_take_drop_cons armTarget 1 ?_ ?_; t_kernel_rfl
  refine hints_drop_cons armTarget 1 5 ?_ ?_; t_kernel_rfl
  refine hints_singleton_eq (T := armTarget) ?_; t_kernel_rfl

theorem h_sub_Clause :
    Oracle.Arm64.Clause.hints =
      chunksHints Arm64.Clause.cert.chunks := by
  t_kernel_rfl

theorem h_sub_Tiers :
    Oracle.Arm64.Tiers.hints =
      chunksHints (SegChunks.allChunks
      [Arm64.Tiers.cert.part0, Arm64.Tiers.KissatComputeTierLimitsMode.cert,
        Arm64.Tiers.cert.part1]) := by
  refine hints_take_drop_cons armTarget 4 ?_ ?_; t_kernel_rfl
  refine hints_drop_cons armTarget 4 1 ?_ ?_; t_kernel_rfl
  refine hints_singleton_eq (T := armTarget) ?_; t_kernel_rfl

theorem h_sub_Bump :
    Oracle.Arm64.Bump.hints =
      chunksHints (SegChunks.allChunks
      [Arm64.Bump.cert.part0, Arm64.Bump.KissatSortBumpQueue.cert,
        Arm64.Bump.KissatBumpAnalyzed.cert]) := by
  refine hints_take_drop_cons armTarget 7 ?_ ?_; t_kernel_rfl
  refine hints_drop_cons armTarget 7 1 ?_ ?_; t_kernel_rfl
  refine hints_singleton_eq (T := armTarget) ?_; t_kernel_rfl

theorem h_sub_Internal :
    Oracle.Arm64.Internal.hints =
      chunksHints (SegChunks.allChunks
      [Arm64.Internal.KissatZeroTablesPart1.cert, Arm64.Internal.KissatZeroTablesPart2.cert,
        Arm64.Internal.cert.part0, Arm64.Internal.KissatInitHeader.cert,
        Arm64.Internal.cert.part1]) := by
  refine hints_take_drop_cons armTarget 1 ?_ ?_; t_kernel_rfl
  refine hints_drop_cons armTarget 1 1 ?_ ?_; t_kernel_rfl
  refine hints_drop_cons armTarget 2 2 ?_ ?_; t_kernel_rfl
  refine hints_drop_cons armTarget 4 1 ?_ ?_; t_kernel_rfl
  refine hints_singleton_eq (T := armTarget) ?_; t_kernel_rfl

theorem h_sub_PropSearch :
    Oracle.Arm64.PropSearch.hints =
      chunksHints (SegChunks.allChunks
      [Arm64.PropSearch.cert.part0, Arm64.PropSearch.KissatPropagateIgnoreHot.cert,
        Arm64.PropSearch.cert.part1, Arm64.PropSearch.KissatSearchPropagate.cert,
        Arm64.PropSearch.cert.part2, Arm64.PropSearch.KissatPropagateBeyondConflicts.cert]) := by
  refine hints_take_drop_cons armTarget 3 ?_ ?_; t_kernel_rfl
  refine hints_drop_cons armTarget 3 1 ?_ ?_; t_kernel_rfl
  refine hints_drop_cons armTarget 4 1 ?_ ?_; t_kernel_rfl
  refine hints_drop_cons armTarget 5 1 ?_ ?_; t_kernel_rfl
  refine hints_drop_cons armTarget 6 1 ?_ ?_; t_kernel_rfl
  refine hints_singleton_eq (T := armTarget) ?_; t_kernel_rfl

theorem h_sub_Parse :
    Oracle.Arm64.Parse.hints =
      chunksHints (SegChunks.allChunks
      [Arm64.Parse.cert.part0, Arm64.Parse.KissatParseDimacsBodyImpl.cert,
        Arm64.Parse.cert.part1]) := by
  refine hints_take_drop_cons armTarget 3 ?_ ?_; t_kernel_rfl
  refine hints_drop_cons armTarget 3 1 ?_ ?_; t_kernel_rfl
  refine hints_singleton_eq (T := armTarget) ?_; t_kernel_rfl

end LeanQbe.T.Arm64.KissatFidelityObjS0
