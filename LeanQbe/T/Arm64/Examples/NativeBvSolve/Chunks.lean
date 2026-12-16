/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Bitblast.Build.Arm64.KLinked
public import LeanQbe.T.Examples.Native.NativeBvSolveProc
public import LeanQbe.T.MainCertSegApi
import LeanQbe.T.FlatLemmas
import LeanQbe.T.MainCertSegElab
meta import Lean
meta import LeanQbe.T.MainHints
meta import LeanQbe.T.Arm64.Isa
meta import LeanQbe.T.Examples.Native.NativeBvSolveProc

/-!
# Wrapper Cert, 483-Fn Linked Cert & Sharded Slices for Arm64 `NativeBvSolve`
(`LeanQbe.T.Arm64.Examples.NativeBvSolve.Chunks`)

Self-contained over `Bitblast.Build.Arm64.KLinked.kbCert` (`0` `NativeCec` / `Cec.Build` imports):
compiles `NativeBvSolveProc.bvSolveBufWrapMod` (`bv_solve_bytes_buf`), appends onto `kbCert` to
obtain the closed `483`-fn `bvSolveNativeCert` (`maxBound = 2048`), partitions into `54` balanced
slices `ds0 .. ds53`, and proves `bvSolveCode_eq_flatten` and `bvSolveCode_unique`.
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Arm64.Examples.NativeBvSolve

open LeanQbe.T LeanQbe.T.Arm64
open LeanQbe.T.Examples.Kissat.Build.Arm64
open LeanQbe.T.Examples.Bitblast.Build.Arm64
open LeanQbe.T.Examples.Native.NativeBvSolveProc

open scoped LeanQbe.T in
linked_seg_cert! bvSolveBufWrapCert
  armTarget armLayout armLegalTarget armLabelClean bvSolveBufWrapMod (hints := live)
  (ext := [(("bv_solve_bytes", [i64, i64, i64, i64, i64], [i64]), 1712)])
  (maxBound := 2048) (chunkSize := 1)

theorem h_bvSolveNative_fns :
    bvSolveBufUnit.mod.fns = KLinked.kbMod.fns ++ bvSolveBufWrapMod.fns :=
  rfl

theorem h_bvSolveNative_link :
    checkLinkList armLayout []
      (KLinked.kbCert.chunks ++ bvSolveBufWrapCert.chunks) = true := by
  refine KLinked.checkLinkList_append_disj
    KLinked.kbCert.chunks bvSolveBufWrapCert.chunks
    KLinked.kbCert.linkCheck bvSolveBufWrapCert.linkCheck
    (by t_kernel_rfl) ?_ (by t_kernel_rfl)
  · rw [← KLinked.kbCert.fns_eq, ← bvSolveBufWrapCert.fns_eq]
    change ∀ s ∈ ([bvSolveBufFn] : List Fn).map Fn.name,
      s ∉ KLinked.kbMod.fns.map Fn.name
    exact KLinked.disj_singleton_of_not_contains (by t_kernel_rfl)

/-- Closed zero-recomp AAPCS64 Arm64 `LinkedCert` (`483` fns, `0` externs, `0` exits,
`maxBound = 2048`). -/
@[expose] noncomputable def bvSolveNativeCert :
    LinkedCert armTarget armLayout armLegalTarget armLabelClean
      bvSolveBufUnit.mod [] [] 0 2048 :=
  KLinked.kbCert.append bvSolveBufWrapCert h_bvSolveNative_fns h_bvSolveNative_link

@[expose] noncomputable def segsK_0 : List (SegChunks armTarget armLegalTarget [] 0 2048) :=
  [ Float64.cert.part0, Float64.F64uMul.cert, Float64.F64uDiv.cert, Float64.F64uInvU64.cert,
  Float64.cert.part1, Dimacs.cert.part0, Dimacs.KissatParseHeader.cert, Dimacs.cert.part1,
  Limits.cert.part0, Limits.KissatScaleDeltaProbe.cert, Limits.KissatUpdateSmooth.cert ]
@[expose] noncomputable def segsK_1 : List (SegChunks armTarget armLegalTarget [] 0 2048) :=
  [ Limits.cert.part1, Limits.KissatModeStateInit.cert, Limits.KissatSwapAverages.cert,
  Arena.cert, Watch.cert.part0, Watch.KissatVectorRadixSort.cert,
  Watch.KissatDefragVectorsImpl.cert, Watch.KissatPushWatchSlow.cert,
  Watch.KissatPushWatchImpl.cert ]
@[expose] noncomputable def segsK_2 : List (SegChunks armTarget armLegalTarget [] 0 2048) :=
  [ Watch.cert.part1, Watch.KissatPushWatch.cert, Watch.cert.part2, Watch.KissatUnwatchLarge.cert,
  Watch.cert.part3, Watch.KissatDeleteBinary.cert, Watch.KissatPrioritizeBinaries.cert,
  Watch.KissatSortBinaryWatches.cert, Watch.KissatHasTernary.cert, Watch.cert.part4, Heap.cert,
  Backtrack.KissatDeactivateVariable.cert ]
@[expose] noncomputable def segsK_3 : List (SegChunks armTarget armLegalTarget [] 0 2048) :=
  [ Backtrack.cert.part0, Backtrack.KissatBacktrackAfterConflict.cert, Clause.cert,
  Tiers.cert.part0, Tiers.KissatComputeTierLimitsMode.cert, Tiers.cert.part1 ]
@[expose] noncomputable def segsK_4 : List (SegChunks armTarget armLegalTarget [] 0 2048) :=
  [ Bump.cert.part0, Bump.KissatSortBumpQueue.cert, Bump.KissatBumpAnalyzed.cert,
  Internal.KissatZeroTablesPart1.cert, Internal.KissatZeroTablesPart2.cert ]
@[expose] noncomputable def segsK_5 : List (SegChunks armTarget armLegalTarget [] 0 2048) :=
  [ Internal.cert.part0, Internal.KissatInitHeader.cert, Internal.cert.part1,
  PropSearch.cert.part0, PropSearch.KissatPropagateIgnoreHot.cert ]
@[expose] noncomputable def segsK_6 : List (SegChunks armTarget armLegalTarget [] 0 2048) :=
  [ PropSearch.cert.part1, PropSearch.KissatSearchPropagate.cert, PropSearch.cert.part2,
  PropSearch.KissatPropagateBeyondConflicts.cert ]
@[expose] noncomputable def segsK_7 : List (SegChunks armTarget armLegalTarget [] 0 2048) :=
  [ Parse.cert.part0, Parse.KissatParseDimacsBodyImpl.cert, Parse.cert.part1, Collect.cert.part0,
  Collect.KissatFlushBinaryWatchesRange.cert, Collect.KissatRewatchClausesRange.cert,
  Collect.cert.part1, Collect.KissatWatchLargeClauses.cert ]
@[expose] noncomputable def segsK_8 : List (SegChunks armTarget armLegalTarget [] 0 2048) :=
  [ Collect.cert.part2, Collect.KissatFlushLargeWatchesDedup.cert, Collect.cert.part3,
  Collect.KissatFlushBinaryWatchesImpl.cert, Collect.cert.part4,
  Collect.KissatSparseSweepClause.cert, Collect.cert.part5,
  Collect.KissatMoveRedundantBuffered.cert ]
@[expose] noncomputable def segsK_9 : List (SegChunks armTarget armLegalTarget [] 0 2048) :=
  [ Collect.cert.part6, Collect.KissatSparseCollectImpl.cert, Collect.cert.part7,
  Collect.KissatDenseCollect.cert, Collect.cert.part8, Compact.cert.part0,
  Compact.KissatCompactBinaries.cert ]
@[expose] noncomputable def segsK_10 : List (SegChunks armTarget armLegalTarget [] 0 2048) :=
  [ Compact.KissatCompactArena.cert, Compact.KissatCompactVariables.cert, Compact.cert.part1,
  Compact.KissatCompactQueue.cert, Compact.cert.part2, Compact.KissatCompact.cert,
  Reduce.cert.part0 ]
@[expose] noncomputable def segsK_11 : List (SegChunks armTarget armLegalTarget [] 0 2048) :=
  [ Reduce.KissatSortReducibles.cert, Reduce.KissatReduce.cert, Reduce.cert.part1,
  Deduce.cert.part0, Deduce.KissatAnalyzeReason.cert ]
@[expose] noncomputable def segsK_12 : List (SegChunks armTarget armLegalTarget [] 0 2048) :=
  [ Deduce.cert.part1, Deduce.KissatLargeOnTheFlyStrengthen.cert, Deduce.cert.part2,
  Deduce.KissatDeduceFirstUipClause.cert, Minimize.cert.part0,
  Minimize.KissatSortDeducedClause.cert ]
@[expose] noncomputable def segsK_13 : List (SegChunks armTarget armLegalTarget [] 0 2048) :=
  [ Minimize.KissatMinimizeLiteral.cert, Minimize.cert.part1,
  Minimize.KissatShrinkAndMinimizeImpl.cert, Learn.cert.part0 ]
@[expose] noncomputable def segsK_14 : List (SegChunks armTarget armLegalTarget [] 0 2048) :=
  [ Learn.KissatLearnClause.cert, Analyze.KissatAnalyzeFailedLiteral.cert, Analyze.cert.part0,
  Analyze.KissatAnalyzeReasonSideLiterals.cert, Analyze.cert.part1 ]
@[expose] noncomputable def segsK_15 : List (SegChunks armTarget armLegalTarget [] 0 2048) :=
  [ Decide.cert, Restart.cert.part0, Restart.KissatSwitchSearchMode.cert, Extend.cert ]
@[expose] noncomputable def segsK_16 : List (SegChunks armTarget armLegalTarget [] 0 2048) :=
  [ Lucky.KissatLuckyOrder.cert, Lucky.cert.part0, Lucky.KissatLuckyPolar.cert, Lucky.cert.part1,
  Vivify.cert.part0, Vivify.KissatVivifySimplify.cert, Vivify.KissatVivifyCommit.cert,
  Vivify.KissatVivifyMarkGarbage.cert ]
@[expose] noncomputable def segsK_17 : List (SegChunks armTarget armLegalTarget [] 0 2048) :=
  [ Vivify.cert.part1, Vivify.KissatVivifyDeduce.cert, Vivify.cert.part2,
  Vivify.KissatVivifyInstantiate.cert, Vivify.KissatVivifyFinish.cert, Vivify.cert.part3,
  Vivify.KissatVivifySortByCounts.cert ]
@[expose] noncomputable def segsK_18 : List (SegChunks armTarget armLegalTarget [] 0 2048) :=
  [ Vivify.KissatVivifyClause.cert, Vivify.cert.part4, Vivify.KissatVivifyCollect.cert,
  Vivify.KissatVivifySortSift.cert, Vivify.KissatVivifySortSchedule.cert,
  Vivify.KissatVivifyTier.cert ]
@[expose] noncomputable def segsK_19 : List (SegChunks armTarget armLegalTarget [] 0 2048) :=
  [ Vivify.KissatVivify.cert, Backbone.cert.part0, Backbone.KissatBackboneRound.cert,
  Backbone.KissatBinaryClausesBackbone.cert, Backbone.cert.part1,
  Transitive.KissatTransitiveReduceLiteral.cert, Transitive.cert.part0 ]
@[expose] noncomputable def segsK_20 : List (SegChunks armTarget armLegalTarget [] 0 2048) :=
  [ Transitive.KissatTransitiveSortCandidates.cert, Transitive.cert.part1, Substitute.cert.part0,
  Substitute.KissatDetermineRepresentatives.cert, Substitute.cert.part1,
  Substitute.KissatSubstituteBinaries.cert ]
@[expose] noncomputable def segsK_21 : List (SegChunks armTarget armLegalTarget [] 0 2048) :=
  [ Substitute.KissatSubstituteClauses.cert, Substitute.cert.part2, Dense.cert.part0,
  Dense.KissatDensePropagateLiteral.cert, Dense.cert.part1, Dense.KissatDenseFlushUnits.cert ]
@[expose] noncomputable def segsK_22 : List (SegChunks armTarget armLegalTarget [] 0 2048) :=
  [ Dense.cert.part2, Congruence.cert.part0, Congruence.KissatCongruenceMerge.cert,
  Congruence.cert.part1, Congruence.KissatCongruenceUnitFold.cert, Congruence.cert.part2,
  Congruence.KissatCongruenceEquivFold.cert, Congruence.KissatCongruenceEvalEquiv.cert,
  Congruence.cert.part3, Congruence.KissatCongruenceHasClauseK.cert, Congruence.cert.part4,
  Congruence.KissatCongruenceExtractXorK.cert ]
@[expose] noncomputable def segsK_23 : List (SegChunks armTarget armLegalTarget [] 0 2048) :=
  [ Congruence.KissatCongruenceTryXorIte.cert, Congruence.KissatCongruenceCountBinaries.cert,
  Congruence.KissatCongruenceMatchBinary.cert, Congruence.cert.part5,
  Congruence.KissatCongruenceExtractBinaries.cert,
  Congruence.KissatCongruenceFindUnitsEquivs.cert ]
@[expose] noncomputable def segsK_24 : List (SegChunks armTarget armLegalTarget [] 0 2048) :=
  [ Congruence.KissatCongruenceExtractAndClause.cert,
  Congruence.KissatCongruenceExtractGates.cert, Congruence.KissatCongruenceMatchAnd.cert,
  Congruence.KissatCongruenceMatchXor.cert ]
@[expose] noncomputable def segsK_25 : List (SegChunks armTarget armLegalTarget [] 0 2048) :=
  [ Congruence.KissatCongruenceHtRemove.cert, Congruence.KissatCongruenceEvalGate.cert ]
@[expose] noncomputable def segsK_26 : List (SegChunks armTarget armLegalTarget [] 0 2048) :=
  [ Congruence.KissatCongruenceWorklistExtract.cert,
  Congruence.KissatCongruenceWorklistMerge.cert ]
@[expose] noncomputable def segsK_27 : List (SegChunks armTarget armLegalTarget [] 0 2048) :=
  [ Congruence.cert.part6, Congruence.KissatCongruenceForwardSubsume.cert ]
@[expose] noncomputable def segsK_28 : List (SegChunks armTarget armLegalTarget [] 0 2048) :=
  [ Congruence.cert.part7, Congruence.KissatCongruenceU64Sort.cert, Congruence.cert.part8,
  Congruence.KissatCongruenceCopyCondbin.cert, Congruence.KissatCongruenceExtractCondeq.cert ]
@[expose] noncomputable def segsK_29 : List (SegChunks armTarget armLegalTarget [] 0 2048) :=
  [ Congruence.KissatCongruenceMergeCondeq.cert, Congruence.KissatCongruenceExtractItes.cert,
  Congruence.KissatCongSaveClearBins.cert, Congruence.KissatCongRestoreBins.cert,
  Congruence.KissatCongruence.cert ]
@[expose] noncomputable def segsK_30 : List (SegChunks armTarget armLegalTarget [] 0 2048) :=
  [ Kitten.cert.part0, Kitten.KittenInit.cert, Kitten.cert.part1, Kitten.KittenAssign.cert,
  Kitten.KittenAddClause.cert, Kitten.cert.part2, Kitten.KittenPropagate.cert ]
@[expose] noncomputable def segsK_31 : List (SegChunks armTarget armLegalTarget [] 0 2048) :=
  [ Kitten.KittenAnalyzeClause.cert, Kitten.KittenAnalyze.cert, Kitten.cert.part3,
  Kitten.KittenComputeFailingCid.cert, Kitten.KittenSaveCoreToTop.cert, Kitten.KittenSolve.cert ]
@[expose] noncomputable def segsK_32 : List (SegChunks armTarget armLegalTarget [] 0 2048) :=
  [ Kitten.KittenFlipLiteral.cert, Sweep.KissatSweepApplyCore.cert, Sweep.cert.part0,
  Sweep.KissatSweepAddCone.cert, Sweep.cert.part1, Sweep.KissatSweepRandomizePhases.cert,
  Sweep.cert.part2, Sweep.KissatSweepRefinePartitionStack.cert ]
@[expose] noncomputable def segsK_33 : List (SegChunks armTarget armLegalTarget [] 0 2048) :=
  [ Sweep.KissatSweepBackboneUnits.cert, Sweep.KissatSweepSubstituteArena.cert,
  Sweep.KissatSweepSubstituteLiteral.cert, Sweep.KissatSweepEquivalenceClasses.cert ]
@[expose] noncomputable def segsK_34 : List (SegChunks armTarget armLegalTarget [] 0 2048) :=
  [ Sweep.KissatSweepVariable.cert, Sweep.cert.part3, Sweep.KissatSweepCollectCandidates.cert,
  Sweep.KissatSweepVariables.cert ]
@[expose] noncomputable def segsK_35 : List (SegChunks armTarget armLegalTarget [] 0 2048) :=
  [ Sweep.cert.part4, Forward.cert.part0, Forward.KissatForwardScanLiteral.cert,
  Forward.KissatForwardCheckClause.cert, Forward.cert.part1,
  Forward.KissatForwardCollectAndSort.cert ]
@[expose] noncomputable def segsK_36 : List (SegChunks armTarget armLegalTarget [] 0 2048) :=
  [ Forward.KissatForwardSubsumeDuringElimination.cert, Gates.KissatFindEquivalenceGateDir.cert,
  Gates.KissatEliminateVariableScore.cert, Gates.cert.part0, Gates.KissatElimHeapPush.cert,
  Gates.cert.part1, Gates.KissatFindAndGate.cert, Gates.cert.part2 ]
@[expose] noncomputable def segsK_37 : List (SegChunks armTarget armLegalTarget [] 0 2048) :=
  [ Gates.KissatFindIteGateSide.cert, Definition.KissatDefCertifyUnit.cert, Definition.cert.part0,
  Definition.KissatDefKittenPropagate.cert ]
@[expose] noncomputable def segsK_38 : List (SegChunks armTarget armLegalTarget [] 0 2048) :=
  [ Definition.KissatDefKittenAnalyzeClause.cert, Definition.KissatDefKittenAnalyze.cert,
  Definition.KissatDefKittenSolve.cert, Definition.KissatDefKittenCore.cert ]
@[expose] noncomputable def segsK_39 : List (SegChunks armTarget armLegalTarget [] 0 2048) :=
  [ Definition.cert.part1, Definition.KissatDefKittenShrinkAndShuffle.cert,
  Definition.KissatDefKittenExtractAndSolve.cert, Definition.cert.part2 ]
@[expose] noncomputable def segsK_40 : List (SegChunks armTarget armLegalTarget [] 0 2048) :=
  [ Eliminate.cert.part0, Eliminate.KissatGenerateResolventPairLit.cert,
  Eliminate.KissatBveFlushUnitsWhileConnected.cert, Eliminate.KissatBveCollectOccurrences.cert,
  Eliminate.KissatBveWeakenClauses.cert, Eliminate.KissatBveCommitResolvents.cert ]
@[expose] noncomputable def segsK_41 : List (SegChunks armTarget armLegalTarget [] 0 2048) :=
  [ Eliminate.cert.part1, Eliminate.KissatBveWeakenUnit.cert,
  Eliminate.KissatEliminateVariable.cert, Eliminate.cert.part2,
  Eliminate.KissatEliminateVariables.cert ]
@[expose] noncomputable def segsK_42 : List (SegChunks armTarget armLegalTarget [] 0 2048) :=
  [ Eliminate.cert.part3, Factor.cert.part0, Factor.KissatFactorConnectClauses.cert,
  Factor.cert.part1, Factor.KissatFactorScanCandidates.cert ]
@[expose] noncomputable def segsK_43 : List (SegChunks armTarget armLegalTarget [] 0 2048) :=
  [ Factor.cert.part2, Factor.KissatFactorFilterRow.cert, Factor.KissatFactorCommit.cert ]
@[expose] noncomputable def segsK_44 : List (SegChunks armTarget armLegalTarget [] 0 2048) :=
  [ Factor.KissatFactorTryLiteral.cert, Factor.cert.part3, Factor.KissatFactor.cert ]
@[expose] noncomputable def segsK_45 : List (SegChunks armTarget armLegalTarget [] 0 2048) :=
  [ Reorder.cert.part0, Reorder.KissatReorderImpl.cert ]
@[expose] noncomputable def segsK_46 : List (SegChunks armTarget armLegalTarget [] 0 2048) :=
  [ Reorder.cert.part1, Probe.cert.part0, Probe.KissatProbe.cert ]
@[expose] noncomputable def segsK_47 : List (SegChunks armTarget armLegalTarget [] 0 2048) :=
  [ Walk.KissatWalkEnterDense.cert, Walk.cert.part0, Walk.KissatWalkCollectClauses.cert,
  Walk.KissatWalkConnectOccurrences.cert, Walk.cert.part1, Walk.KissatWalkPickLiteral.cert ]
@[expose] noncomputable def segsK_48 : List (SegChunks armTarget armLegalTarget [] 0 2048) :=
  [ Walk.KissatWalkFlipLiteral.cert, Walk.cert.part2, Walk.KissatWalkRun.cert,
  Walk.KissatWarmup.cert, Walk.cert.part3, Walk.KissatRephase.cert, Search.cert.part0,
  Search.KissatSearch.cert, Search.cert.part1 ]

@[expose] noncomputable def segsBb_0 : List (SegChunks armTarget armLegalTarget [] 0 2048) :=
  [ Core.S0.cert, Core.S1.cert, Core.S2.cert ]
@[expose] noncomputable def segsBb_1 : List (SegChunks armTarget armLegalTarget [] 0 2048) :=
  [ Core.S3.cert, Core.S4.cert ]
@[expose] noncomputable def segsBb_2 : List (SegChunks armTarget armLegalTarget [] 0 2048) :=
  [ Core.S5.cert ]

@[expose] noncomputable def ds0 : _root_.Program :=
  chunksCode (SegChunks.allChunks segsK_0)
@[expose] noncomputable def ds1 : _root_.Program :=
  chunksCode (SegChunks.allChunks segsK_1)
@[expose] noncomputable def ds2 : _root_.Program :=
  chunksCode (SegChunks.allChunks segsK_2)
@[expose] noncomputable def ds3 : _root_.Program :=
  chunksCode (SegChunks.allChunks segsK_3)
@[expose] noncomputable def ds4 : _root_.Program :=
  chunksCode (SegChunks.allChunks segsK_4)
@[expose] noncomputable def ds5 : _root_.Program :=
  chunksCode (SegChunks.allChunks segsK_5)
@[expose] noncomputable def ds6 : _root_.Program :=
  chunksCode (SegChunks.allChunks segsK_6)
@[expose] noncomputable def ds7 : _root_.Program :=
  chunksCode (SegChunks.allChunks segsK_7)
@[expose] noncomputable def ds8 : _root_.Program :=
  chunksCode (SegChunks.allChunks segsK_8)
@[expose] noncomputable def ds9 : _root_.Program :=
  chunksCode (SegChunks.allChunks segsK_9)
@[expose] noncomputable def ds10 : _root_.Program :=
  chunksCode (SegChunks.allChunks segsK_10)
@[expose] noncomputable def ds11 : _root_.Program :=
  chunksCode (SegChunks.allChunks segsK_11)
@[expose] noncomputable def ds12 : _root_.Program :=
  chunksCode (SegChunks.allChunks segsK_12)
@[expose] noncomputable def ds13 : _root_.Program :=
  chunksCode (SegChunks.allChunks segsK_13)
@[expose] noncomputable def ds14 : _root_.Program :=
  chunksCode (SegChunks.allChunks segsK_14)
@[expose] noncomputable def ds15 : _root_.Program :=
  chunksCode (SegChunks.allChunks segsK_15)
@[expose] noncomputable def ds16 : _root_.Program :=
  chunksCode (SegChunks.allChunks segsK_16)
@[expose] noncomputable def ds17 : _root_.Program :=
  chunksCode (SegChunks.allChunks segsK_17)
@[expose] noncomputable def ds18 : _root_.Program :=
  chunksCode (SegChunks.allChunks segsK_18)
@[expose] noncomputable def ds19 : _root_.Program :=
  chunksCode (SegChunks.allChunks segsK_19)
@[expose] noncomputable def ds20 : _root_.Program :=
  chunksCode (SegChunks.allChunks segsK_20)
@[expose] noncomputable def ds21 : _root_.Program :=
  chunksCode (SegChunks.allChunks segsK_21)
@[expose] noncomputable def ds22 : _root_.Program :=
  chunksCode (SegChunks.allChunks segsK_22)
@[expose] noncomputable def ds23 : _root_.Program :=
  chunksCode (SegChunks.allChunks segsK_23)
@[expose] noncomputable def ds24 : _root_.Program :=
  chunksCode (SegChunks.allChunks segsK_24)
@[expose] noncomputable def ds25 : _root_.Program :=
  chunksCode (SegChunks.allChunks segsK_25)
@[expose] noncomputable def ds26 : _root_.Program :=
  chunksCode (SegChunks.allChunks segsK_26)
@[expose] noncomputable def ds27 : _root_.Program :=
  chunksCode (SegChunks.allChunks segsK_27)
@[expose] noncomputable def ds28 : _root_.Program :=
  chunksCode (SegChunks.allChunks segsK_28)
@[expose] noncomputable def ds29 : _root_.Program :=
  chunksCode (SegChunks.allChunks segsK_29)
@[expose] noncomputable def ds30 : _root_.Program :=
  chunksCode (SegChunks.allChunks segsK_30)
@[expose] noncomputable def ds31 : _root_.Program :=
  chunksCode (SegChunks.allChunks segsK_31)
@[expose] noncomputable def ds32 : _root_.Program :=
  chunksCode (SegChunks.allChunks segsK_32)
@[expose] noncomputable def ds33 : _root_.Program :=
  chunksCode (SegChunks.allChunks segsK_33)
@[expose] noncomputable def ds34 : _root_.Program :=
  chunksCode (SegChunks.allChunks segsK_34)
@[expose] noncomputable def ds35 : _root_.Program :=
  chunksCode (SegChunks.allChunks segsK_35)
@[expose] noncomputable def ds36 : _root_.Program :=
  chunksCode (SegChunks.allChunks segsK_36)
@[expose] noncomputable def ds37 : _root_.Program :=
  chunksCode (SegChunks.allChunks segsK_37)
@[expose] noncomputable def ds38 : _root_.Program :=
  chunksCode (SegChunks.allChunks segsK_38)
@[expose] noncomputable def ds39 : _root_.Program :=
  chunksCode (SegChunks.allChunks segsK_39)
@[expose] noncomputable def ds40 : _root_.Program :=
  chunksCode (SegChunks.allChunks segsK_40)
@[expose] noncomputable def ds41 : _root_.Program :=
  chunksCode (SegChunks.allChunks segsK_41)
@[expose] noncomputable def ds42 : _root_.Program :=
  chunksCode (SegChunks.allChunks segsK_42)
@[expose] noncomputable def ds43 : _root_.Program :=
  chunksCode (SegChunks.allChunks segsK_43)
@[expose] noncomputable def ds44 : _root_.Program :=
  chunksCode (SegChunks.allChunks segsK_44)
@[expose] noncomputable def ds45 : _root_.Program :=
  chunksCode (SegChunks.allChunks segsK_45)
@[expose] noncomputable def ds46 : _root_.Program :=
  chunksCode (SegChunks.allChunks segsK_46)
@[expose] noncomputable def ds47 : _root_.Program :=
  chunksCode (SegChunks.allChunks segsK_47)
@[expose] noncomputable def ds48 : _root_.Program :=
  chunksCode (SegChunks.allChunks segsK_48)
@[expose] noncomputable def ds49 : _root_.Program :=
  chunksCode (SegChunks.allChunks segsBb_0)
@[expose] noncomputable def ds50 : _root_.Program :=
  chunksCode (SegChunks.allChunks segsBb_1)
@[expose] noncomputable def ds51 : _root_.Program :=
  chunksCode (SegChunks.allChunks segsBb_2)
@[expose] noncomputable def ds52 : _root_.Program :=
  chunksCode KEntry.kEntryLC.chunks
@[expose] noncomputable def ds53 : _root_.Program :=
  bvSolveBufWrapCert.code

private noncomputable def segsG0 : List (SegChunks armTarget armLegalTarget [] 0 2048) :=
  segsK_0 ++ segsK_1 ++ segsK_2 ++ segsK_3 ++ segsK_4 ++ segsK_5 ++ segsK_6 ++ segsK_7 ++ segsK_8 ++
  segsK_9 ++ segsK_10 ++ segsK_11
private theorem kissatG0_eq :
    chunksCode (SegChunks.allChunks segsG0) =
      ds0 ++ ds1 ++ ds2 ++ ds3 ++ ds4 ++ ds5 ++ ds6 ++ ds7 ++ ds8 ++ ds9 ++ ds10 ++ ds11 := by
  simp only [segsG0, SegChunks.allChunks_append]
  simp only [SegChunks.chunksCode_append, List.append_assoc, ds0, ds1, ds2, ds3, ds4, ds5, ds6,
    ds7, ds8, ds9, ds10, ds11]

private noncomputable def segsG1 : List (SegChunks armTarget armLegalTarget [] 0 2048) :=
  segsK_12 ++ segsK_13 ++ segsK_14 ++ segsK_15 ++ segsK_16 ++ segsK_17 ++ segsK_18 ++ segsK_19 ++
  segsK_20 ++ segsK_21 ++ segsK_22 ++ segsK_23
private theorem kissatG1_eq :
    chunksCode (SegChunks.allChunks segsG1) =
      ds12 ++ ds13 ++ ds14 ++ ds15 ++ ds16 ++ ds17 ++ ds18 ++ ds19 ++ ds20 ++ ds21 ++ ds22 ++
      ds23 := by
  simp only [segsG1, SegChunks.allChunks_append]
  simp only [SegChunks.chunksCode_append, List.append_assoc, ds12, ds13, ds14, ds15, ds16, ds17,
    ds18, ds19, ds20, ds21, ds22, ds23]

private noncomputable def segsG2 : List (SegChunks armTarget armLegalTarget [] 0 2048) :=
  segsK_24 ++ segsK_25 ++ segsK_26 ++ segsK_27 ++ segsK_28 ++ segsK_29 ++ segsK_30 ++ segsK_31 ++
  segsK_32 ++ segsK_33 ++ segsK_34 ++ segsK_35
private theorem kissatG2_eq :
    chunksCode (SegChunks.allChunks segsG2) =
      ds24 ++ ds25 ++ ds26 ++ ds27 ++ ds28 ++ ds29 ++ ds30 ++ ds31 ++ ds32 ++ ds33 ++ ds34 ++
      ds35 := by
  simp only [segsG2, SegChunks.allChunks_append]
  simp only [SegChunks.chunksCode_append, List.append_assoc, ds24, ds25, ds26, ds27, ds28, ds29,
    ds30, ds31, ds32, ds33, ds34, ds35]

private noncomputable def segsG3 : List (SegChunks armTarget armLegalTarget [] 0 2048) :=
  segsK_36 ++ segsK_37 ++ segsK_38 ++ segsK_39 ++ segsK_40 ++ segsK_41 ++ segsK_42 ++ segsK_43 ++
  segsK_44 ++ segsK_45 ++ segsK_46 ++ segsK_47 ++ segsK_48
private theorem kissatG3_eq :
    chunksCode (SegChunks.allChunks segsG3) =
      ds36 ++ ds37 ++ ds38 ++ ds39 ++ ds40 ++ ds41 ++ ds42 ++ ds43 ++ ds44 ++ ds45 ++ ds46 ++
      ds47 ++ ds48 := by
  simp only [segsG3, SegChunks.allChunks_append]
  simp only [SegChunks.chunksCode_append, List.append_assoc, ds36, ds37, ds38, ds39, ds40, ds41,
    ds42, ds43, ds44, ds45, ds46, ds47, ds48]

private theorem kissatSegs_eq :
    Full.allSegChunks = segsG0 ++ segsG1 ++ segsG2 ++ segsG3 := by
  t_kernel_rfl

private theorem bbSegs_eq :
    LeanQbe.T.Examples.Bitblast.Build.Arm64.Core.allSegs =
      segsBb_0 ++ segsBb_1 ++ segsBb_2 := rfl

private theorem bb_eq :
    chunksCode (SegChunks.allChunks (segsBb_0 ++ segsBb_1 ++ segsBb_2)) =
      ds49 ++ ds50 ++ ds51 := by
  simp only [SegChunks.allChunks_append, SegChunks.chunksCode_append, ds49, ds50, ds51]

theorem bvSolveCode_eq_flatten :
    bvSolveNativeCert.code =
      [ ds0, ds1, ds2, ds3, ds4, ds5, ds6, ds7, ds8, ds9, ds10
      , ds11, ds12, ds13, ds14, ds15, ds16, ds17, ds18, ds19, ds20, ds21
      , ds22, ds23, ds24, ds25, ds26, ds27, ds28, ds29, ds30, ds31, ds32
      , ds33, ds34, ds35, ds36, ds37, ds38, ds39, ds40, ds41, ds42, ds43
      , ds44, ds45, ds46, ds47, ds48, ds49, ds50, ds51, ds52, ds53 ].flatten := by
  have h1 : bvSolveNativeCert.code =
      ((chunksCode Full.fullCert.chunks ++
        chunksCode LeanQbe.T.Examples.Bitblast.Build.Arm64.Core.coreLC.chunks) ++
        ds52) ++ ds53 := by
    change chunksCode (((Full.fullCert.chunks ++
      LeanQbe.T.Examples.Bitblast.Build.Arm64.Core.coreLC.chunks) ++
      KEntry.kEntryLC.chunks) ++ bvSolveBufWrapCert.chunks) = _
    rw [SegChunks.chunksCode_append, SegChunks.chunksCode_append, SegChunks.chunksCode_append]
    rfl
  have hk : chunksCode Full.fullCert.chunks =
      chunksCode (SegChunks.allChunks segsG0) ++
      chunksCode (SegChunks.allChunks segsG1) ++
      chunksCode (SegChunks.allChunks segsG2) ++
      chunksCode (SegChunks.allChunks segsG3) := by
    change chunksCode (SegChunks.allChunks Full.allSegChunks) = _
    rw [kissatSegs_eq]
    simp only [SegChunks.allChunks_append, SegChunks.chunksCode_append, List.append_assoc]
  have hbb : chunksCode LeanQbe.T.Examples.Bitblast.Build.Arm64.Core.coreLC.chunks =
      ds49 ++ ds50 ++ ds51 := by
    change chunksCode (SegChunks.allChunks
      LeanQbe.T.Examples.Bitblast.Build.Arm64.Core.allSegs) = _
    rw [bbSegs_eq, bb_eq]
  rw [h1, hk, kissatG0_eq, kissatG1_eq, kissatG2_eq, kissatG3_eq, hbb]
  simp only [List.flatten_cons, List.flatten_nil, List.append_nil, List.append_assoc]

theorem bvSolveCode_unique : ∀ (i j : Nat) (l : String),
    bvSolveNativeCert.code[i]? = some (.label l) →
    bvSolveNativeCert.code[j]? = some (.label l) → i = j := by
  have hpart := checkLinkList_parts bvSolveNativeCert.linkCheck
  intro i j l hi hj
  have h := compileModule_labelsUnique armLabelClean
    bvSolveNativeCert.compiled.compileModule_eq hpart.2.2.2.1
    (by simp only [List.all_append, Bool.and_eq_true]; exact ⟨hpart.2.1, hpart.2.2.1⟩)
    i j l
  simp only [List.map_nil, List.append_nil] at h
  exact h hi hj

end LeanQbe.T.Arm64.Examples.NativeBvSolve
