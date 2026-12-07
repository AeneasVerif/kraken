/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Arm64.AsmV2.ElfLower
public import LeanQbe.T.Examples.Kissat.Build.Arm64.FEmitData
public import LeanQbe.T.Examples.Kissat.Build.Arm64.Full
import LeanQbe.T.Arm64.KissatFidelityObjS0
import LeanQbe.T.Arm64.KissatFidelityObjS1
import LeanQbe.T.Arm64.KissatFidelityObjS2
import LeanQbe.T.Arm64.KissatFidelityObjS3
import LeanQbe.T.Arm64.KissatFidelityObjS4
import LeanQbe.T.Arm64.KissatFidelityObjS5
import LeanQbe.T.Arm64.KissatFidelityObjS6
import LeanQbe.T.Arm64.KissatFidelityObjS7

/-!
# Certified `.o` Byte Provenance for Kissat `fullCert` on AAPCS64 Arm64 (`KissatFidelityObj`)

1. `fid_arm64_emit_eq`: kernel `compileModule` equality linking computable
   `FEmitData.{fns, hints}` (used by `bench/kissat/build_solver.sh --emit obj-certified`) to
   `(Full.fullCert.code, Full.fullCert.bounds)` (`418` fns, `0` `Proofs.*` imports).
2. `fid_arm64_obj_sound` & `fid_arm64_obj_sound_aligned`: closed-module (`loopAlign = false` /
   `true`, `relocs = []`) instantiations of `AsmV2.lowerDirectives_closed_sound` on
   `Full.fullCert.code`: the emitted `.text` blob is exactly `assembleArm64 fullCert.code choices`
   and every directive's bytes are sound (`DirsBytesSound`, grounded in `ArmXmlSpec` +
   `ArmMatchesKraken`).
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Arm64.KissatFidelityObj

open LeanQbe.T LeanQbe.T.Asm LeanQbe.T.Arm64 LeanQbe.T.Arm64.AsmV2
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

/-- `FEmitData.hints` is exactly the hint list of `Full.fullCert.chunks`. -/
theorem fid_arm64_hints_eq : FEmitData.hints = chunksHints Full.fullCert.chunks := by
  change FEmitData.hints = chunksHints (SegChunks.allChunks Full.allSegChunks)
  unfold FEmitData.hints Full.allSegChunks
  simp only [List.append_assoc]
  refine hints_append_allChunks (T := armTarget)
    (ss₁ :=
      [Arm64.Float64.cert.part0, Arm64.Float64.F64uMul.cert, Arm64.Float64.F64uDiv.cert,
        Arm64.Float64.F64uInvU64.cert, Arm64.Float64.cert.part1,
        Arm64.Float64.F64uLog10U64.cert, Arm64.Float64.cert.part2])
    KissatFidelityObjS0.h_sub_Float64 ?_
  refine hints_append_allChunks (T := armTarget)
    (ss₁ :=
      [Arm64.Dimacs.cert.part0, Arm64.Dimacs.KissatParseHeader.cert,
        Arm64.Dimacs.cert.part1])
    KissatFidelityObjS0.h_sub_Dimacs ?_
  refine hints_append_allChunks (T := armTarget)
    (ss₁ :=
      [Arm64.Limits.cert.part0, Arm64.Limits.KissatScaleDeltaProbe.cert,
        Arm64.Limits.KissatUpdateSmooth.cert, Arm64.Limits.cert.part1,
        Arm64.Limits.KissatModeStateInit.cert, Arm64.Limits.KissatSwapAverages.cert])
    KissatFidelityObjS0.h_sub_Limits ?_
  refine hints_cons_eq (T := armTarget) ?_ ?_
  · exact KissatFidelityObjS0.h_sub_Arena
  refine hints_append_allChunks (T := armTarget)
    (ss₁ :=
      [Arm64.Watch.cert.part0, Arm64.Watch.KissatVectorRadixSort.cert,
        Arm64.Watch.KissatDefragVectorsImpl.cert, Arm64.Watch.KissatPushWatchSlow.cert,
        Arm64.Watch.KissatPushWatchImpl.cert, Arm64.Watch.cert.part1,
        Arm64.Watch.KissatPushWatch.cert, Arm64.Watch.cert.part2,
        Arm64.Watch.KissatUnwatchLarge.cert, Arm64.Watch.cert.part3,
        Arm64.Watch.KissatDeleteBinary.cert, Arm64.Watch.KissatPrioritizeBinaries.cert,
        Arm64.Watch.KissatSortBinaryWatches.cert, Arm64.Watch.KissatHasTernary.cert,
        Arm64.Watch.cert.part4])
    KissatFidelityObjS0.h_sub_Watch ?_
  refine hints_cons_eq (T := armTarget) ?_ ?_
  · exact KissatFidelityObjS0.h_sub_Heap
  refine hints_append_allChunks (T := armTarget)
    (ss₁ :=
      [Arm64.Backtrack.KissatDeactivateVariable.cert, Arm64.Backtrack.cert.part0,
        Arm64.Backtrack.KissatBacktrack.cert,
        Arm64.Backtrack.KissatBacktrackAfterConflict.cert])
    KissatFidelityObjS0.h_sub_Backtrack ?_
  refine hints_append_allChunks (T := armTarget)
    (ss₁ :=
      [Arm64.Clause.KissatNewClause.cert, Arm64.Clause.cert.part0])
    KissatFidelityObjS0.h_sub_Clause ?_
  refine hints_append_allChunks (T := armTarget)
    (ss₁ :=
      [Arm64.Tiers.cert.part0, Arm64.Tiers.KissatDecisionRateUpdate.cert,
        Arm64.Tiers.cert.part1])
    KissatFidelityObjS0.h_sub_Tiers ?_
  refine hints_append_allChunks (T := armTarget)
    (ss₁ :=
      [Arm64.Bump.cert.part0, Arm64.Bump.KissatSortBumpQueue.cert,
        Arm64.Bump.KissatBumpAnalyzed.cert])
    KissatFidelityObjS0.h_sub_Bump ?_
  refine hints_append_allChunks (T := armTarget)
    (ss₁ :=
      [Arm64.Internal.KissatZeroTablesPart1.cert, Arm64.Internal.KissatZeroTablesPart2.cert,
        Arm64.Internal.cert.part0, Arm64.Internal.KissatInitHeader.cert,
        Arm64.Internal.cert.part1, Arm64.Internal.KissatInitStateImpl.cert,
        Arm64.Internal.cert.part2])
    KissatFidelityObjS0.h_sub_Internal ?_
  refine hints_append_allChunks (T := armTarget)
    (ss₁ :=
      [Arm64.PropSearch.cert.part0, Arm64.PropSearch.KissatPropagateIgnoreHot.cert,
        Arm64.PropSearch.cert.part1, Arm64.PropSearch.KissatSearchPropagate.cert,
        Arm64.PropSearch.cert.part2, Arm64.PropSearch.KissatPropagateBeyondConflicts.cert])
    KissatFidelityObjS0.h_sub_PropSearch ?_
  refine hints_append_allChunks (T := armTarget)
    (ss₁ :=
      [Arm64.Parse.cert.part0, Arm64.Parse.KissatParseClause.cert, Arm64.Parse.cert.part1])
    KissatFidelityObjS0.h_sub_Parse ?_
  refine hints_append_allChunks (T := armTarget)
    (ss₁ :=
      [Arm64.Collect.cert.part0, Arm64.Collect.KissatFlushBinaryWatchesRange.cert,
        Arm64.Collect.KissatRewatchClausesRange.cert, Arm64.Collect.cert.part1,
        Arm64.Collect.KissatWatchLargeClauses.cert, Arm64.Collect.cert.part2,
        Arm64.Collect.KissatFlushLargeWatchesDedup.cert, Arm64.Collect.cert.part3,
        Arm64.Collect.KissatFlushBinaryWatchesImpl.cert, Arm64.Collect.cert.part4,
        Arm64.Collect.KissatSparseSweepClause.cert, Arm64.Collect.cert.part5,
        Arm64.Collect.KissatMoveRedundantBuffered.cert, Arm64.Collect.cert.part6,
        Arm64.Collect.KissatSparseCollectImpl.cert, Arm64.Collect.cert.part7,
        Arm64.Collect.KissatDenseCollect.cert, Arm64.Collect.cert.part8])
    KissatFidelityObjS1.h_sub_Collect ?_
  refine hints_append_allChunks (T := armTarget)
    (ss₁ :=
      [Arm64.Compact.cert.part0, Arm64.Compact.KissatCompactBinaries.cert,
        Arm64.Compact.KissatCompactArena.cert, Arm64.Compact.KissatCompactVariables.cert,
        Arm64.Compact.cert.part1, Arm64.Compact.KissatCompactQueue.cert,
        Arm64.Compact.cert.part2, Arm64.Compact.KissatCompact.cert])
    KissatFidelityObjS1.h_sub_Compact ?_
  refine hints_append_allChunks (T := armTarget)
    (ss₁ :=
      [Arm64.Reduce.cert.part0, Arm64.Reduce.KissatSortReducibles.cert,
        Arm64.Reduce.KissatReduce.cert, Arm64.Reduce.cert.part1])
    KissatFidelityObjS1.h_sub_Reduce ?_
  refine hints_append_allChunks (T := armTarget)
    (ss₁ :=
      [Arm64.Deduce.cert.part0, Arm64.Deduce.KissatAnalyzeReason.cert,
        Arm64.Deduce.cert.part1, Arm64.Deduce.KissatLargeOnTheFlyStrengthen.cert,
        Arm64.Deduce.cert.part2, Arm64.Deduce.KissatDeduceFirstUipClause.cert])
    KissatFidelityObjS1.h_sub_Deduce ?_
  refine hints_append_allChunks (T := armTarget)
    (ss₁ :=
      [Arm64.Minimize.cert.part0, Arm64.Minimize.KissatSortDeducedClause.cert,
        Arm64.Minimize.cert.part1, Arm64.Minimize.KissatShrinkBlock.cert,
        Arm64.Minimize.KissatShrinkAndMinimizeImpl.cert])
    KissatFidelityObjS1.h_sub_Minimize ?_
  refine hints_append_allChunks (T := armTarget)
    (ss₁ :=
      [Arm64.Learn.cert.part0, Arm64.Learn.KissatOneLiteralOnConflictLevel.cert,
        Arm64.Learn.cert.part1, Arm64.Learn.KissatLearnClause.cert])
    KissatFidelityObjS1.h_sub_Learn ?_
  refine hints_append_allChunks (T := armTarget)
    (ss₁ :=
      [Arm64.Analyze.KissatAnalyzeFailedLiteral.cert, Arm64.Analyze.cert.part0,
        Arm64.Analyze.KissatAnalyzeReasonSideLiterals.cert, Arm64.Analyze.cert.part1])
    KissatFidelityObjS1.h_sub_Analyze ?_
  refine hints_append_allChunks (T := armTarget)
    (ss₁ :=
      [Arm64.Decide.cert.part0, Arm64.Decide.KissatDecide.cert])
    KissatFidelityObjS1.h_sub_Decide ?_
  refine hints_append_allChunks (T := armTarget)
    (ss₁ :=
      [Arm64.Restart.cert.part0, Arm64.Restart.KissatSwitchSearchMode.cert])
    KissatFidelityObjS1.h_sub_Restart ?_
  refine hints_append_allChunks (T := armTarget)
    (ss₁ :=
      [Arm64.Extend.cert.part0, Arm64.Extend.KissatUnpermuteModel.cert,
        Arm64.Extend.cert.part1])
    KissatFidelityObjS1.h_sub_Extend ?_
  refine hints_append_allChunks (T := armTarget)
    (ss₁ :=
      [Arm64.Lucky.KissatLuckyOrder.cert, Arm64.Lucky.cert.part0,
        Arm64.Lucky.KissatLuckyPolar.cert, Arm64.Lucky.cert.part1])
    KissatFidelityObjS1.h_sub_Lucky ?_
  refine hints_append_allChunks (T := armTarget)
    (ss₁ :=
      [Arm64.Vivify.cert.part0, Arm64.Vivify.KissatVivifySimplify.cert,
        Arm64.Vivify.KissatVivifyCommit.cert, Arm64.Vivify.KissatVivifyMarkGarbage.cert,
        Arm64.Vivify.cert.part1, Arm64.Vivify.KissatRecomputeAndPromote.cert,
        Arm64.Vivify.KissatVivifyDeduce.cert, Arm64.Vivify.cert.part2,
        Arm64.Vivify.KissatVivifyInstantiate.cert, Arm64.Vivify.KissatVivifyFinish.cert,
        Arm64.Vivify.cert.part3, Arm64.Vivify.KissatVivifySortByCounts.cert,
        Arm64.Vivify.KissatVivifyClause.cert, Arm64.Vivify.cert.part4,
        Arm64.Vivify.KissatVivifyCollect.cert, Arm64.Vivify.KissatVivifySortSift.cert,
        Arm64.Vivify.KissatVivifySortSchedule.cert, Arm64.Vivify.cert.part5,
        Arm64.Vivify.KissatVivify.cert])
    KissatFidelityObjS2.h_sub_Vivify ?_
  refine hints_append_allChunks (T := armTarget)
    (ss₁ :=
      [Arm64.Backbone.cert.part0, Arm64.Backbone.KissatKeepBackboneCandidates.cert,
        Arm64.Backbone.cert.part1, Arm64.Backbone.KissatBackboneRound.cert,
        Arm64.Backbone.KissatBinaryClausesBackbone.cert, Arm64.Backbone.cert.part2])
    KissatFidelityObjS2.h_sub_Backbone ?_
  refine hints_append_allChunks (T := armTarget)
    (ss₁ :=
      [Arm64.Transitive.KissatTransitiveReduceLiteral.cert, Arm64.Transitive.cert.part0,
        Arm64.Transitive.KissatTransitiveSortCandidates.cert, Arm64.Transitive.cert.part1])
    KissatFidelityObjS2.h_sub_Transitive ?_
  refine hints_append_allChunks (T := armTarget)
    (ss₁ :=
      [Arm64.Substitute.cert.part0, Arm64.Substitute.KissatDetermineRepresentatives.cert,
        Arm64.Substitute.cert.part1, Arm64.Substitute.KissatSubstituteBinaries.cert,
        Arm64.Substitute.KissatSubstituteClauses.cert, Arm64.Substitute.cert.part2])
    KissatFidelityObjS2.h_sub_Substitute ?_
  refine hints_append_allChunks (T := armTarget)
    (ss₁ :=
      [Arm64.Dense.cert.part0, Arm64.Dense.KissatEnterDenseModeOpts.cert,
        Arm64.Dense.cert.part1, Arm64.Dense.KissatDensePropagateLiteral.cert,
        Arm64.Dense.cert.part2, Arm64.Dense.KissatDenseFlushUnits.cert,
        Arm64.Dense.cert.part3])
    KissatFidelityObjS2.h_sub_Dense ?_
  refine hints_append_allChunks (T := armTarget)
    (ss₁ :=
      [Arm64.Congruence.cert.part0, Arm64.Congruence.KissatCongruenceMerge.cert,
        Arm64.Congruence.cert.part1, Arm64.Congruence.KissatCongruenceUnitFold.cert,
        Arm64.Congruence.cert.part2, Arm64.Congruence.KissatCongruenceEquivFold.cert,
        Arm64.Congruence.KissatCongruenceEvalEquiv.cert, Arm64.Congruence.cert.part3,
        Arm64.Congruence.KissatCongruenceHasClauseK.cert, Arm64.Congruence.cert.part4,
        Arm64.Congruence.KissatCongruenceExtractXorK.cert,
        Arm64.Congruence.KissatCongruenceTryXorIte.cert,
        Arm64.Congruence.KissatCongruenceCountBinaries.cert,
        Arm64.Congruence.KissatCongruenceMatchBinary.cert, Arm64.Congruence.cert.part5,
        Arm64.Congruence.KissatCongruenceSortLexPairs.cert,
        Arm64.Congruence.KissatCongruenceExtractBinaries.cert,
        Arm64.Congruence.KissatCongruenceFindUnitsEquivs.cert,
        Arm64.Congruence.KissatCongruenceExtractAndClause.cert,
        Arm64.Congruence.KissatCongruenceExtractGates.cert,
        Arm64.Congruence.KissatCongruenceMatchAnd.cert,
        Arm64.Congruence.KissatCongruenceMatchXor.cert, Arm64.Congruence.cert.part6,
        Arm64.Congruence.KissatCongruenceEvalGate.cert,
        Arm64.Congruence.KissatCongruenceWorklistExtract.cert,
        Arm64.Congruence.KissatCongruenceWorklistMerge.cert, Arm64.Congruence.cert.part7,
        Arm64.Congruence.KissatCongruenceSortPairs.cert,
        Arm64.Congruence.KissatCongruenceForwardSubsume.cert, Arm64.Congruence.cert.part8,
        Arm64.Congruence.KissatCongruenceU64Sort.cert, Arm64.Congruence.cert.part9,
        Arm64.Congruence.KissatCongruenceCopyCondbin.cert,
        Arm64.Congruence.KissatCongruenceExtractCondeq.cert,
        Arm64.Congruence.KissatCongruenceMergeCondeq.cert,
        Arm64.Congruence.KissatCongruenceExtractItes.cert,
        Arm64.Congruence.KissatCongSaveClearBins.cert,
        Arm64.Congruence.KissatCongRestoreBins.cert, Arm64.Congruence.KissatCongruence.cert])
    KissatFidelityObjS3.h_sub_Congruence ?_
  refine hints_append_allChunks (T := armTarget)
    (ss₁ :=
      [Arm64.Kitten.cert.part0, Arm64.Kitten.KittenInit.cert, Arm64.Kitten.cert.part1,
        Arm64.Kitten.KittenAssign.cert, Arm64.Kitten.KittenAddClause.cert,
        Arm64.Kitten.cert.part2, Arm64.Kitten.KittenPropagate.cert, Arm64.Kitten.cert.part3,
        Arm64.Kitten.KittenAnalyze.cert, Arm64.Kitten.KittenRecordInconsistentCid.cert,
        Arm64.Kitten.KittenComputeFailingCid.cert, Arm64.Kitten.KittenSaveCoreToTop.cert,
        Arm64.Kitten.KittenSolve.cert, Arm64.Kitten.KittenFlipLiteral.cert])
    KissatFidelityObjS4.h_sub_Kitten ?_
  refine hints_append_allChunks (T := armTarget)
    (ss₁ :=
      [Arm64.Sweep.cert.part0, Arm64.Sweep.KissatSweepAddCone.cert, Arm64.Sweep.cert.part1,
        Arm64.Sweep.KissatSweepRandomizePhases.cert, Arm64.Sweep.cert.part2,
        Arm64.Sweep.KissatSweepSimulate.cert,
        Arm64.Sweep.KissatSweepRefinePartitionStack.cert,
        Arm64.Sweep.KissatSweepBackboneUnits.cert,
        Arm64.Sweep.KissatSweepSubstituteArena.cert,
        Arm64.Sweep.KissatSweepSubstituteLiteral.cert,
        Arm64.Sweep.KissatSweepEquivalenceClasses.cert,
        Arm64.Sweep.KissatSweepVariable.cert, Arm64.Sweep.cert.part3,
        Arm64.Sweep.KissatSweepCollectCandidates.cert,
        Arm64.Sweep.KissatSweepVariables.cert, Arm64.Sweep.cert.part4])
    KissatFidelityObjS4.h_sub_Sweep ?_
  refine hints_append_allChunks (T := armTarget)
    (ss₁ :=
      [Arm64.Forward.cert.part0, Arm64.Forward.KissatForwardScanLiteral.cert,
        Arm64.Forward.KissatForwardCheckClause.cert, Arm64.Forward.cert.part1,
        Arm64.Forward.KissatForwardCollectAndSort.cert,
        Arm64.Forward.KissatForwardSubsumeDuringElimination.cert])
    KissatFidelityObjS5.h_sub_Forward ?_
  refine hints_append_allChunks (T := armTarget)
    (ss₁ :=
      [Arm64.Gates.KissatFindEquivalenceGateDir.cert, Arm64.Gates.cert.part0,
        Arm64.Gates.KissatElimHeapPush.cert, Arm64.Gates.cert.part1,
        Arm64.Gates.KissatFindAndGate.cert, Arm64.Gates.cert.part2,
        Arm64.Gates.KissatMatchTernaryClause.cert, Arm64.Gates.KissatFindIteGateSide.cert])
    KissatFidelityObjS5.h_sub_Gates ?_
  refine hints_append_allChunks (T := armTarget)
    (ss₁ :=
      [Arm64.Definition.KissatDefCertifyUnit.cert, Arm64.Definition.cert.part0,
        Arm64.Definition.KissatDefKittenPropagate.cert,
        Arm64.Definition.KissatDefKittenAnalyzeClause.cert,
        Arm64.Definition.KissatDefKittenAnalyze.cert,
        Arm64.Definition.KissatDefKittenSolve.cert,
        Arm64.Definition.KissatDefKittenCore.cert, Arm64.Definition.cert.part1,
        Arm64.Definition.KissatDefKittenShrinkAndShuffle.cert,
        Arm64.Definition.KissatDefKittenExtractAndSolve.cert, Arm64.Definition.cert.part2])
    KissatFidelityObjS6.h_sub_Definition ?_
  refine hints_append_allChunks (T := armTarget)
    (ss₁ :=
      [Arm64.Eliminate.cert.part0, Arm64.Eliminate.KissatGenerateResolventPairLit.cert,
        Arm64.Eliminate.KissatBveFlushUnitsWhileConnected.cert,
        Arm64.Eliminate.KissatBveCollectOccurrences.cert,
        Arm64.Eliminate.KissatBveWeakenClauses.cert,
        Arm64.Eliminate.KissatBveCommitResolvents.cert, Arm64.Eliminate.cert.part1,
        Arm64.Eliminate.KissatEliminateVariable.cert, Arm64.Eliminate.cert.part2,
        Arm64.Eliminate.KissatEliminateVariables.cert, Arm64.Eliminate.cert.part3,
        Arm64.Eliminate.KissatEliminate.cert])
    KissatFidelityObjS7.h_sub_Eliminate ?_
  refine hints_append_allChunks (T := armTarget)
    (ss₁ :=
      [Arm64.Factor.cert.part0, Arm64.Factor.KissatFactorConnectClauses.cert,
        Arm64.Factor.cert.part1, Arm64.Factor.KissatFactorScanCandidates.cert,
        Arm64.Factor.cert.part2, Arm64.Factor.KissatFactorFilterRow.cert,
        Arm64.Factor.KissatFactorCommit.cert, Arm64.Factor.KissatFactorTryLiteral.cert,
        Arm64.Factor.KissatFactorUpdateLiteral.cert, Arm64.Factor.KissatFactor.cert])
    KissatFidelityObjS7.h_sub_Factor ?_
  refine hints_append_allChunks (T := armTarget)
    (ss₁ :=
      [Arm64.Reorder.cert.part0, Arm64.Reorder.KissatReorderImpl.cert,
        Arm64.Reorder.cert.part1])
    KissatFidelityObjS7.h_sub_Reorder ?_
  refine hints_append_allChunks (T := armTarget)
    (ss₁ :=
      [Arm64.Probe.cert.part0, Arm64.Probe.KissatProbe.cert])
    KissatFidelityObjS7.h_sub_Probe ?_
  refine hints_append_allChunks (T := armTarget)
    (ss₁ :=
      [Arm64.Walk.KissatWalkEnterDense.cert, Arm64.Walk.cert.part0,
        Arm64.Walk.KissatWalkCollectClauses.cert,
        Arm64.Walk.KissatWalkConnectOccurrences.cert, Arm64.Walk.cert.part1,
        Arm64.Walk.KissatWalkPickLiteral.cert, Arm64.Walk.KissatWalkFlipLiteral.cert,
        Arm64.Walk.cert.part2, Arm64.Walk.KissatWalkRun.cert, Arm64.Walk.KissatWarmup.cert,
        Arm64.Walk.cert.part3, Arm64.Walk.KissatRephase.cert])
    KissatFidelityObjS7.h_sub_Walk ?_
  exact KissatFidelityObjS7.h_sub_Search

/-- `FEmitData.fns` is exactly the function list of `Full.fullCert.chunks`. -/
theorem fid_arm64_fns_eq : FEmitData.fns = chunksFns Full.fullCert.chunks :=
  Full.fullCert.fns_eq

/-- Kernel-proven bridge connecting `FEmitData.{fns, hints}` directly to `Full.fullCert`. -/
theorem fid_arm64_emit_eq :
    compileModule armIsa armLegalTarget armTarget.frame.raBytes [] [] 0
        FEmitData.fns FEmitData.hints =
      Except.ok (Full.fullCert.code, Full.fullCert.bounds) := by
  rw [fid_arm64_fns_eq, fid_arm64_hints_eq]
  exact Full.fullCert.compiled.compileModule_eq

/-- Closed-module (`loopAlign = false`, `relocs = []`) `.text` soundness of
`Full.fullCert.code`. -/
theorem fid_arm64_obj_sound (globals : List String) (lm : ElfLoweredModule)
    (h : lowerDirectives globals Full.fullCert.code false true = .ok lm)
    (hno : lm.relocs = []) :
    ∃ choices : AsmV2.RelaxChoices,
      assembleArm64 Full.fullCert.code choices = .ok lm.blob ∧
      lm.blob.bytes.size = lm.blob.poolStart + 8 * lm.blob.poolEntries.length ∧
      lm.blob.codeEnd % 4 = 0 ∧
      (lm.blob.poolEntries ≠ [] → lm.blob.poolStart % 8 = 0) ∧
      (lm.blob.labels.map Prod.fst).Nodup ∧
      DirsBytesSound choices lm.blob.bytes
        (lookupLabel lm.blob.labels) (lookupPoolAddr lm.blob) Full.fullCert.code 0 ∧
      (∀ (s : Nat) (hs : s < lm.blob.poolEntries.length),
        readU64LE lm.blob.bytes (lm.blob.poolStart + 8 * s) = lm.blob.poolEntries[s]) :=
  lowerDirectives_closed_sound globals Full.fullCert.code false true lm h hno

/-- Closed-module (`loopAlign = true`, `relocs = []`) `.text` soundness of
`Full.fullCert.code`. -/
theorem fid_arm64_obj_sound_aligned (globals : List String) (lm : ElfLoweredModule)
    (h : lowerDirectives globals Full.fullCert.code true true = .ok lm)
    (hno : lm.relocs = []) :
    ∃ choices : AsmV2.RelaxChoices,
      assembleArm64 Full.fullCert.code choices = .ok lm.blob ∧
      lm.blob.bytes.size = lm.blob.poolStart + 8 * lm.blob.poolEntries.length ∧
      lm.blob.codeEnd % 4 = 0 ∧
      (lm.blob.poolEntries ≠ [] → lm.blob.poolStart % 8 = 0) ∧
      (lm.blob.labels.map Prod.fst).Nodup ∧
      DirsBytesSound choices lm.blob.bytes
        (lookupLabel lm.blob.labels) (lookupPoolAddr lm.blob) Full.fullCert.code 0 ∧
      (∀ (s : Nat) (hs : s < lm.blob.poolEntries.length),
        readU64LE lm.blob.bytes (lm.blob.poolStart + 8 * s) = lm.blob.poolEntries[s]) :=
  lowerDirectives_closed_sound globals Full.fullCert.code true true lm h hno

end LeanQbe.T.Arm64.KissatFidelityObj
