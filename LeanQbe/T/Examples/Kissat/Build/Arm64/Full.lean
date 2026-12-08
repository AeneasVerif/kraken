module

public import LeanQbe.T.MainCertSegApi
public import LeanQbe.T.Arm64.TargLemmas
public import LeanQbe.T.Examples.Kissat.Src.Full
public import LeanQbe.T.Examples.Kissat.Build.Inl.Full
public import LeanQbe.T.Examples.Kissat.Build.Arm64.Float64
public import LeanQbe.T.Examples.Kissat.Build.Arm64.Float64.F64uMul
public import LeanQbe.T.Examples.Kissat.Build.Arm64.Float64.F64uDiv
public import LeanQbe.T.Examples.Kissat.Build.Arm64.Float64.F64uInvU64
public import LeanQbe.T.Examples.Kissat.Build.Arm64.Float64.F64uLog10U64
public import LeanQbe.T.Examples.Kissat.Build.Arm64.Dimacs
public import LeanQbe.T.Examples.Kissat.Build.Arm64.Dimacs.KissatParseHeader
public import LeanQbe.T.Examples.Kissat.Build.Arm64.Limits
public import LeanQbe.T.Examples.Kissat.Build.Arm64.Limits.KissatScaleDeltaProbe
public import LeanQbe.T.Examples.Kissat.Build.Arm64.Limits.KissatUpdateSmooth
public import LeanQbe.T.Examples.Kissat.Build.Arm64.Limits.KissatModeStateInit
public import LeanQbe.T.Examples.Kissat.Build.Arm64.Limits.KissatSwapAverages
public import LeanQbe.T.Examples.Kissat.Build.Arm64.Arena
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
public import LeanQbe.T.Examples.Kissat.Build.Arm64.Heap
public import LeanQbe.T.Examples.Kissat.Build.Arm64.Backtrack
public import LeanQbe.T.Examples.Kissat.Build.Arm64.Backtrack.KissatDeactivateVariable
public import LeanQbe.T.Examples.Kissat.Build.Arm64.Backtrack.KissatBacktrack
public import LeanQbe.T.Examples.Kissat.Build.Arm64.Backtrack.KissatBacktrackAfterConflict
public import LeanQbe.T.Examples.Kissat.Build.Arm64.Clause
public import LeanQbe.T.Examples.Kissat.Build.Arm64.Clause.KissatNewClause
public import LeanQbe.T.Examples.Kissat.Build.Arm64.Tiers
public import LeanQbe.T.Examples.Kissat.Build.Arm64.Tiers.KissatDecisionRateUpdate
public import LeanQbe.T.Examples.Kissat.Build.Arm64.Bump
public import LeanQbe.T.Examples.Kissat.Build.Arm64.Bump.KissatSortBumpQueue
public import LeanQbe.T.Examples.Kissat.Build.Arm64.Bump.KissatBumpAnalyzed
public import LeanQbe.T.Examples.Kissat.Build.Arm64.Internal
public import LeanQbe.T.Examples.Kissat.Build.Arm64.Internal.KissatZeroTablesPart1
public import LeanQbe.T.Examples.Kissat.Build.Arm64.Internal.KissatZeroTablesPart2
public import LeanQbe.T.Examples.Kissat.Build.Arm64.Internal.KissatInitHeader
public import LeanQbe.T.Examples.Kissat.Build.Arm64.Internal.KissatInitStateImpl
public import LeanQbe.T.Examples.Kissat.Build.Arm64.PropSearch
public import LeanQbe.T.Examples.Kissat.Build.Arm64.PropSearch.KissatPropagateIgnoreHot
public import LeanQbe.T.Examples.Kissat.Build.Arm64.PropSearch.KissatSearchPropagate
public import LeanQbe.T.Examples.Kissat.Build.Arm64.PropSearch.KissatPropagateBeyondConflicts
public import LeanQbe.T.Examples.Kissat.Build.Arm64.Parse
public import LeanQbe.T.Examples.Kissat.Build.Arm64.Parse.KissatParseClause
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
public import LeanQbe.T.Examples.Kissat.Build.Arm64.Compact
public import LeanQbe.T.Examples.Kissat.Build.Arm64.Compact.KissatCompactBinaries
public import LeanQbe.T.Examples.Kissat.Build.Arm64.Compact.KissatCompactArena
public import LeanQbe.T.Examples.Kissat.Build.Arm64.Compact.KissatCompactVariables
public import LeanQbe.T.Examples.Kissat.Build.Arm64.Compact.KissatCompactQueue
public import LeanQbe.T.Examples.Kissat.Build.Arm64.Compact.KissatCompact
public import LeanQbe.T.Examples.Kissat.Build.Arm64.Reduce
public import LeanQbe.T.Examples.Kissat.Build.Arm64.Reduce.KissatSortReducibles
public import LeanQbe.T.Examples.Kissat.Build.Arm64.Reduce.KissatReduce
public import LeanQbe.T.Examples.Kissat.Build.Arm64.Deduce
public import LeanQbe.T.Examples.Kissat.Build.Arm64.Deduce.KissatAnalyzeReason
public import LeanQbe.T.Examples.Kissat.Build.Arm64.Deduce.KissatLargeOnTheFlyStrengthen
public import LeanQbe.T.Examples.Kissat.Build.Arm64.Deduce.KissatDeduceFirstUipClause
public import LeanQbe.T.Examples.Kissat.Build.Arm64.Minimize
public import LeanQbe.T.Examples.Kissat.Build.Arm64.Minimize.KissatSortDeducedClause
public import LeanQbe.T.Examples.Kissat.Build.Arm64.Minimize.KissatShrinkBlock
public import LeanQbe.T.Examples.Kissat.Build.Arm64.Minimize.KissatShrinkAndMinimizeImpl
public import LeanQbe.T.Examples.Kissat.Build.Arm64.Learn
public import LeanQbe.T.Examples.Kissat.Build.Arm64.Learn.KissatOneLiteralOnConflictLevel
public import LeanQbe.T.Examples.Kissat.Build.Arm64.Learn.KissatLearnClause
public import LeanQbe.T.Examples.Kissat.Build.Arm64.Analyze
public import LeanQbe.T.Examples.Kissat.Build.Arm64.Analyze.KissatAnalyzeFailedLiteral
public import LeanQbe.T.Examples.Kissat.Build.Arm64.Analyze.KissatAnalyzeReasonSideLiterals
public import LeanQbe.T.Examples.Kissat.Build.Arm64.Decide
public import LeanQbe.T.Examples.Kissat.Build.Arm64.Decide.KissatDecide
public import LeanQbe.T.Examples.Kissat.Build.Arm64.Restart
public import LeanQbe.T.Examples.Kissat.Build.Arm64.Restart.KissatSwitchSearchMode
public import LeanQbe.T.Examples.Kissat.Build.Arm64.Extend
public import LeanQbe.T.Examples.Kissat.Build.Arm64.Extend.KissatUnpermuteModel
public import LeanQbe.T.Examples.Kissat.Build.Arm64.Lucky
public import LeanQbe.T.Examples.Kissat.Build.Arm64.Lucky.KissatLuckyOrder
public import LeanQbe.T.Examples.Kissat.Build.Arm64.Lucky.KissatLuckyPolar
public import LeanQbe.T.Examples.Kissat.Build.Arm64.Vivify
public import LeanQbe.T.Examples.Kissat.Build.Arm64.Vivify.KissatVivifySimplify
public import LeanQbe.T.Examples.Kissat.Build.Arm64.Vivify.KissatVivifyCommit
public import LeanQbe.T.Examples.Kissat.Build.Arm64.Vivify.KissatVivifyMarkGarbage
public import LeanQbe.T.Examples.Kissat.Build.Arm64.Vivify.KissatRecomputeAndPromote
public import LeanQbe.T.Examples.Kissat.Build.Arm64.Vivify.KissatVivifyDeduce
public import LeanQbe.T.Examples.Kissat.Build.Arm64.Vivify.KissatVivifyInstantiate
public import LeanQbe.T.Examples.Kissat.Build.Arm64.Vivify.KissatVivifyFinish
public import LeanQbe.T.Examples.Kissat.Build.Arm64.Vivify.KissatVivifySortByCounts
public import LeanQbe.T.Examples.Kissat.Build.Arm64.Vivify.KissatVivifyClause
public import LeanQbe.T.Examples.Kissat.Build.Arm64.Vivify.KissatVivifyCollect
public import LeanQbe.T.Examples.Kissat.Build.Arm64.Vivify.KissatVivifySortSift
public import LeanQbe.T.Examples.Kissat.Build.Arm64.Vivify.KissatVivifySortSchedule
public import LeanQbe.T.Examples.Kissat.Build.Arm64.Vivify.KissatVivify
public import LeanQbe.T.Examples.Kissat.Build.Arm64.Backbone
public import LeanQbe.T.Examples.Kissat.Build.Arm64.Backbone.KissatKeepBackboneCandidates
public import LeanQbe.T.Examples.Kissat.Build.Arm64.Backbone.KissatBackboneRound
public import LeanQbe.T.Examples.Kissat.Build.Arm64.Backbone.KissatBinaryClausesBackbone
public import LeanQbe.T.Examples.Kissat.Build.Arm64.Transitive
public import LeanQbe.T.Examples.Kissat.Build.Arm64.Transitive.KissatTransitiveReduceLiteral
public import LeanQbe.T.Examples.Kissat.Build.Arm64.Transitive.KissatTransitiveSortCandidates
public import LeanQbe.T.Examples.Kissat.Build.Arm64.Substitute
public import LeanQbe.T.Examples.Kissat.Build.Arm64.Substitute.KissatDetermineRepresentatives
public import LeanQbe.T.Examples.Kissat.Build.Arm64.Substitute.KissatSubstituteBinaries
public import LeanQbe.T.Examples.Kissat.Build.Arm64.Substitute.KissatSubstituteClauses
public import LeanQbe.T.Examples.Kissat.Build.Arm64.Dense
public import LeanQbe.T.Examples.Kissat.Build.Arm64.Dense.KissatEnterDenseModeOpts
public import LeanQbe.T.Examples.Kissat.Build.Arm64.Dense.KissatDensePropagateLiteral
public import LeanQbe.T.Examples.Kissat.Build.Arm64.Dense.KissatDenseFlushUnits
public import LeanQbe.T.Examples.Kissat.Build.Arm64.Congruence
public import LeanQbe.T.Examples.Kissat.Build.Arm64.Congruence.KissatCongruenceMerge
public import LeanQbe.T.Examples.Kissat.Build.Arm64.Congruence.KissatCongruenceUnitFold
public import LeanQbe.T.Examples.Kissat.Build.Arm64.Congruence.KissatCongruenceEquivFold
public import LeanQbe.T.Examples.Kissat.Build.Arm64.Congruence.KissatCongruenceEvalEquiv
public import LeanQbe.T.Examples.Kissat.Build.Arm64.Congruence.KissatCongruenceHasClauseK
public import LeanQbe.T.Examples.Kissat.Build.Arm64.Congruence.KissatCongruenceExtractXorK
public import LeanQbe.T.Examples.Kissat.Build.Arm64.Congruence.KissatCongruenceTryXorIte
public import LeanQbe.T.Examples.Kissat.Build.Arm64.Congruence.KissatCongruenceCountBinaries
public import LeanQbe.T.Examples.Kissat.Build.Arm64.Congruence.KissatCongruenceMatchBinary
public import LeanQbe.T.Examples.Kissat.Build.Arm64.Congruence.KissatCongruenceSortLexPairs
public import LeanQbe.T.Examples.Kissat.Build.Arm64.Congruence.KissatCongruenceExtractBinaries
public import LeanQbe.T.Examples.Kissat.Build.Arm64.Congruence.KissatCongruenceFindUnitsEquivs
public import LeanQbe.T.Examples.Kissat.Build.Arm64.Congruence.KissatCongruenceExtractAndClause
public import LeanQbe.T.Examples.Kissat.Build.Arm64.Congruence.KissatCongruenceExtractGates
public import LeanQbe.T.Examples.Kissat.Build.Arm64.Congruence.KissatCongruenceMatchAnd
public import LeanQbe.T.Examples.Kissat.Build.Arm64.Congruence.KissatCongruenceMatchXor
public import LeanQbe.T.Examples.Kissat.Build.Arm64.Congruence.KissatCongruenceEvalGate
public import LeanQbe.T.Examples.Kissat.Build.Arm64.Congruence.KissatCongruenceWorklistExtract
public import LeanQbe.T.Examples.Kissat.Build.Arm64.Congruence.KissatCongruenceWorklistMerge
public import LeanQbe.T.Examples.Kissat.Build.Arm64.Congruence.KissatCongruenceSortPairs
public import LeanQbe.T.Examples.Kissat.Build.Arm64.Congruence.KissatCongruenceForwardSubsume
public import LeanQbe.T.Examples.Kissat.Build.Arm64.Congruence.KissatCongruenceU64Sort
public import LeanQbe.T.Examples.Kissat.Build.Arm64.Congruence.KissatCongruenceCopyCondbin
public import LeanQbe.T.Examples.Kissat.Build.Arm64.Congruence.KissatCongruenceExtractCondeq
public import LeanQbe.T.Examples.Kissat.Build.Arm64.Congruence.KissatCongruenceMergeCondeq
public import LeanQbe.T.Examples.Kissat.Build.Arm64.Congruence.KissatCongruenceExtractItes
public import LeanQbe.T.Examples.Kissat.Build.Arm64.Congruence.KissatCongSaveClearBins
public import LeanQbe.T.Examples.Kissat.Build.Arm64.Congruence.KissatCongRestoreBins
public import LeanQbe.T.Examples.Kissat.Build.Arm64.Congruence.KissatCongruence
public import LeanQbe.T.Examples.Kissat.Build.Arm64.Kitten
public import LeanQbe.T.Examples.Kissat.Build.Arm64.Kitten.KittenInit
public import LeanQbe.T.Examples.Kissat.Build.Arm64.Kitten.KittenAssign
public import LeanQbe.T.Examples.Kissat.Build.Arm64.Kitten.KittenAddClause
public import LeanQbe.T.Examples.Kissat.Build.Arm64.Kitten.KittenPropagate
public import LeanQbe.T.Examples.Kissat.Build.Arm64.Kitten.KittenAnalyze
public import LeanQbe.T.Examples.Kissat.Build.Arm64.Kitten.KittenRecordInconsistentCid
public import LeanQbe.T.Examples.Kissat.Build.Arm64.Kitten.KittenComputeFailingCid
public import LeanQbe.T.Examples.Kissat.Build.Arm64.Kitten.KittenSaveCoreToTop
public import LeanQbe.T.Examples.Kissat.Build.Arm64.Kitten.KittenSolve
public import LeanQbe.T.Examples.Kissat.Build.Arm64.Kitten.KittenFlipLiteral
public import LeanQbe.T.Examples.Kissat.Build.Arm64.Sweep
public import LeanQbe.T.Examples.Kissat.Build.Arm64.Sweep.KissatSweepAddCone
public import LeanQbe.T.Examples.Kissat.Build.Arm64.Sweep.KissatSweepRandomizePhases
public import LeanQbe.T.Examples.Kissat.Build.Arm64.Sweep.KissatSweepSimulate
public import LeanQbe.T.Examples.Kissat.Build.Arm64.Sweep.KissatSweepRefinePartitionStack
public import LeanQbe.T.Examples.Kissat.Build.Arm64.Sweep.KissatSweepBackboneUnits
public import LeanQbe.T.Examples.Kissat.Build.Arm64.Sweep.KissatSweepSubstituteArena
public import LeanQbe.T.Examples.Kissat.Build.Arm64.Sweep.KissatSweepSubstituteLiteral
public import LeanQbe.T.Examples.Kissat.Build.Arm64.Sweep.KissatSweepEquivalenceClasses
public import LeanQbe.T.Examples.Kissat.Build.Arm64.Sweep.KissatSweepVariable
public import LeanQbe.T.Examples.Kissat.Build.Arm64.Sweep.KissatSweepCollectCandidates
public import LeanQbe.T.Examples.Kissat.Build.Arm64.Sweep.KissatSweepVariables
public import LeanQbe.T.Examples.Kissat.Build.Arm64.Forward
public import LeanQbe.T.Examples.Kissat.Build.Arm64.Forward.KissatForwardScanLiteral
public import LeanQbe.T.Examples.Kissat.Build.Arm64.Forward.KissatForwardCheckClause
public import LeanQbe.T.Examples.Kissat.Build.Arm64.Forward.KissatForwardCollectAndSort
public import LeanQbe.T.Examples.Kissat.Build.Arm64.Forward.KissatForwardSubsumeDuringElimination
public import LeanQbe.T.Examples.Kissat.Build.Arm64.Gates
public import LeanQbe.T.Examples.Kissat.Build.Arm64.Gates.KissatFindEquivalenceGateDir
public import LeanQbe.T.Examples.Kissat.Build.Arm64.Gates.KissatElimHeapPush
public import LeanQbe.T.Examples.Kissat.Build.Arm64.Gates.KissatFindAndGate
public import LeanQbe.T.Examples.Kissat.Build.Arm64.Gates.KissatMatchTernaryClause
public import LeanQbe.T.Examples.Kissat.Build.Arm64.Gates.KissatFindIteGateSide
public import LeanQbe.T.Examples.Kissat.Build.Arm64.Definition
public import LeanQbe.T.Examples.Kissat.Build.Arm64.Definition.KissatDefCertifyUnit
public import LeanQbe.T.Examples.Kissat.Build.Arm64.Definition.KissatDefKittenPropagate
public import LeanQbe.T.Examples.Kissat.Build.Arm64.Definition.KissatDefKittenAnalyzeClause
public import LeanQbe.T.Examples.Kissat.Build.Arm64.Definition.KissatDefKittenAnalyze
public import LeanQbe.T.Examples.Kissat.Build.Arm64.Definition.KissatDefKittenSolve
public import LeanQbe.T.Examples.Kissat.Build.Arm64.Definition.KissatDefKittenCore
public import LeanQbe.T.Examples.Kissat.Build.Arm64.Definition.KissatDefKittenShrinkAndShuffle
public import LeanQbe.T.Examples.Kissat.Build.Arm64.Definition.KissatDefKittenExtractAndSolve
public import LeanQbe.T.Examples.Kissat.Build.Arm64.Eliminate
public import LeanQbe.T.Examples.Kissat.Build.Arm64.Eliminate.KissatGenerateResolventPairLit
public import LeanQbe.T.Examples.Kissat.Build.Arm64.Eliminate.KissatBveFlushUnitsWhileConnected
public import LeanQbe.T.Examples.Kissat.Build.Arm64.Eliminate.KissatBveCollectOccurrences
public import LeanQbe.T.Examples.Kissat.Build.Arm64.Eliminate.KissatBveWeakenClauses
public import LeanQbe.T.Examples.Kissat.Build.Arm64.Eliminate.KissatBveCommitResolvents
public import LeanQbe.T.Examples.Kissat.Build.Arm64.Eliminate.KissatEliminateVariable
public import LeanQbe.T.Examples.Kissat.Build.Arm64.Eliminate.KissatEliminateVariables
public import LeanQbe.T.Examples.Kissat.Build.Arm64.Eliminate.KissatEliminate
public import LeanQbe.T.Examples.Kissat.Build.Arm64.Factor
public import LeanQbe.T.Examples.Kissat.Build.Arm64.Factor.KissatFactorConnectClauses
public import LeanQbe.T.Examples.Kissat.Build.Arm64.Factor.KissatFactorScanCandidates
public import LeanQbe.T.Examples.Kissat.Build.Arm64.Factor.KissatFactorFilterRow
public import LeanQbe.T.Examples.Kissat.Build.Arm64.Factor.KissatFactorCommit
public import LeanQbe.T.Examples.Kissat.Build.Arm64.Factor.KissatFactorTryLiteral
public import LeanQbe.T.Examples.Kissat.Build.Arm64.Factor.KissatFactorUpdateLiteral
public import LeanQbe.T.Examples.Kissat.Build.Arm64.Factor.KissatFactor
public import LeanQbe.T.Examples.Kissat.Build.Arm64.Reorder
public import LeanQbe.T.Examples.Kissat.Build.Arm64.Reorder.KissatReorderImpl
public import LeanQbe.T.Examples.Kissat.Build.Arm64.Probe
public import LeanQbe.T.Examples.Kissat.Build.Arm64.Probe.KissatProbe
public import LeanQbe.T.Examples.Kissat.Build.Arm64.Walk
public import LeanQbe.T.Examples.Kissat.Build.Arm64.Walk.KissatWalkEnterDense
public import LeanQbe.T.Examples.Kissat.Build.Arm64.Walk.KissatWalkCollectClauses
public import LeanQbe.T.Examples.Kissat.Build.Arm64.Walk.KissatWalkConnectOccurrences
public import LeanQbe.T.Examples.Kissat.Build.Arm64.Walk.KissatWalkPickLiteral
public import LeanQbe.T.Examples.Kissat.Build.Arm64.Walk.KissatWalkFlipLiteral
public import LeanQbe.T.Examples.Kissat.Build.Arm64.Walk.KissatWalkRun
public import LeanQbe.T.Examples.Kissat.Build.Arm64.Walk.KissatWarmup
public import LeanQbe.T.Examples.Kissat.Build.Arm64.Walk.KissatRephase
public import LeanQbe.T.Examples.Kissat.Build.Arm64.Search
public import LeanQbe.T.Examples.Kissat.Build.Arm64.Search.KissatSearch
import LeanQbe.T.FlatLemmas

/-!
# Whole-Module Subsystem-Aligned Certificate on AAPCS64 Arm64
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Build.Arm64.Full

open LeanQbe.T LeanQbe.T.Arm64

/-- Plan-inlined whole module certified by `fullCert`. -/
@[expose] def inlMod : Module :=
  LeanQbe.T.Examples.Kissat.Src.Full.kissatModule.inlinePlan
    LeanQbe.T.Examples.Kissat.Build.Inl.Full.fullPlan

/-- Ordered list of subsystem and isolated heavy-function `SegChunks`. -/
@[expose] noncomputable def allSegChunks :
    List (SegChunks armTarget armLegalTarget [] 0 2048) := [
  LeanQbe.T.Examples.Kissat.Build.Arm64.Float64.cert.part0,
  LeanQbe.T.Examples.Kissat.Build.Arm64.Float64.F64uMul.cert,
  LeanQbe.T.Examples.Kissat.Build.Arm64.Float64.F64uDiv.cert,
  LeanQbe.T.Examples.Kissat.Build.Arm64.Float64.F64uInvU64.cert,
  LeanQbe.T.Examples.Kissat.Build.Arm64.Float64.cert.part1,
  LeanQbe.T.Examples.Kissat.Build.Arm64.Float64.F64uLog10U64.cert,
  LeanQbe.T.Examples.Kissat.Build.Arm64.Float64.cert.part2,
  LeanQbe.T.Examples.Kissat.Build.Arm64.Dimacs.cert.part0,
  LeanQbe.T.Examples.Kissat.Build.Arm64.Dimacs.KissatParseHeader.cert,
  LeanQbe.T.Examples.Kissat.Build.Arm64.Dimacs.cert.part1,
  LeanQbe.T.Examples.Kissat.Build.Arm64.Limits.cert.part0,
  LeanQbe.T.Examples.Kissat.Build.Arm64.Limits.KissatScaleDeltaProbe.cert,
  LeanQbe.T.Examples.Kissat.Build.Arm64.Limits.KissatUpdateSmooth.cert,
  LeanQbe.T.Examples.Kissat.Build.Arm64.Limits.cert.part1,
  LeanQbe.T.Examples.Kissat.Build.Arm64.Limits.KissatModeStateInit.cert,
  LeanQbe.T.Examples.Kissat.Build.Arm64.Limits.KissatSwapAverages.cert,
  LeanQbe.T.Examples.Kissat.Build.Arm64.Arena.cert,
  LeanQbe.T.Examples.Kissat.Build.Arm64.Watch.cert.part0,
  LeanQbe.T.Examples.Kissat.Build.Arm64.Watch.KissatVectorRadixSort.cert,
  LeanQbe.T.Examples.Kissat.Build.Arm64.Watch.KissatDefragVectorsImpl.cert,
  LeanQbe.T.Examples.Kissat.Build.Arm64.Watch.KissatPushWatchSlow.cert,
  LeanQbe.T.Examples.Kissat.Build.Arm64.Watch.KissatPushWatchImpl.cert,
  LeanQbe.T.Examples.Kissat.Build.Arm64.Watch.cert.part1,
  LeanQbe.T.Examples.Kissat.Build.Arm64.Watch.KissatPushWatch.cert,
  LeanQbe.T.Examples.Kissat.Build.Arm64.Watch.cert.part2,
  LeanQbe.T.Examples.Kissat.Build.Arm64.Watch.KissatUnwatchLarge.cert,
  LeanQbe.T.Examples.Kissat.Build.Arm64.Watch.cert.part3,
  LeanQbe.T.Examples.Kissat.Build.Arm64.Watch.KissatDeleteBinary.cert,
  LeanQbe.T.Examples.Kissat.Build.Arm64.Watch.KissatPrioritizeBinaries.cert,
  LeanQbe.T.Examples.Kissat.Build.Arm64.Watch.KissatSortBinaryWatches.cert,
  LeanQbe.T.Examples.Kissat.Build.Arm64.Watch.KissatHasTernary.cert,
  LeanQbe.T.Examples.Kissat.Build.Arm64.Watch.cert.part4,
  LeanQbe.T.Examples.Kissat.Build.Arm64.Heap.cert,
  LeanQbe.T.Examples.Kissat.Build.Arm64.Backtrack.KissatDeactivateVariable.cert,
  LeanQbe.T.Examples.Kissat.Build.Arm64.Backtrack.cert.part0,
  LeanQbe.T.Examples.Kissat.Build.Arm64.Backtrack.KissatBacktrack.cert,
  LeanQbe.T.Examples.Kissat.Build.Arm64.Backtrack.KissatBacktrackAfterConflict.cert,
  LeanQbe.T.Examples.Kissat.Build.Arm64.Clause.KissatNewClause.cert,
  LeanQbe.T.Examples.Kissat.Build.Arm64.Clause.cert.part0,
  LeanQbe.T.Examples.Kissat.Build.Arm64.Tiers.cert.part0,
  LeanQbe.T.Examples.Kissat.Build.Arm64.Tiers.KissatDecisionRateUpdate.cert,
  LeanQbe.T.Examples.Kissat.Build.Arm64.Tiers.cert.part1,
  LeanQbe.T.Examples.Kissat.Build.Arm64.Bump.cert.part0,
  LeanQbe.T.Examples.Kissat.Build.Arm64.Bump.KissatSortBumpQueue.cert,
  LeanQbe.T.Examples.Kissat.Build.Arm64.Bump.KissatBumpAnalyzed.cert,
  LeanQbe.T.Examples.Kissat.Build.Arm64.Internal.KissatZeroTablesPart1.cert,
  LeanQbe.T.Examples.Kissat.Build.Arm64.Internal.KissatZeroTablesPart2.cert,
  LeanQbe.T.Examples.Kissat.Build.Arm64.Internal.cert.part0,
  LeanQbe.T.Examples.Kissat.Build.Arm64.Internal.KissatInitHeader.cert,
  LeanQbe.T.Examples.Kissat.Build.Arm64.Internal.cert.part1,
  LeanQbe.T.Examples.Kissat.Build.Arm64.Internal.KissatInitStateImpl.cert,
  LeanQbe.T.Examples.Kissat.Build.Arm64.Internal.cert.part2,
  LeanQbe.T.Examples.Kissat.Build.Arm64.PropSearch.cert.part0,
  LeanQbe.T.Examples.Kissat.Build.Arm64.PropSearch.KissatPropagateIgnoreHot.cert,
  LeanQbe.T.Examples.Kissat.Build.Arm64.PropSearch.cert.part1,
  LeanQbe.T.Examples.Kissat.Build.Arm64.PropSearch.KissatSearchPropagate.cert,
  LeanQbe.T.Examples.Kissat.Build.Arm64.PropSearch.cert.part2,
  LeanQbe.T.Examples.Kissat.Build.Arm64.PropSearch.KissatPropagateBeyondConflicts.cert,
  LeanQbe.T.Examples.Kissat.Build.Arm64.Parse.cert.part0,
  LeanQbe.T.Examples.Kissat.Build.Arm64.Parse.KissatParseClause.cert,
  LeanQbe.T.Examples.Kissat.Build.Arm64.Parse.cert.part1,
  LeanQbe.T.Examples.Kissat.Build.Arm64.Collect.cert.part0,
  LeanQbe.T.Examples.Kissat.Build.Arm64.Collect.KissatFlushBinaryWatchesRange.cert,
  LeanQbe.T.Examples.Kissat.Build.Arm64.Collect.KissatRewatchClausesRange.cert,
  LeanQbe.T.Examples.Kissat.Build.Arm64.Collect.cert.part1,
  LeanQbe.T.Examples.Kissat.Build.Arm64.Collect.KissatWatchLargeClauses.cert,
  LeanQbe.T.Examples.Kissat.Build.Arm64.Collect.cert.part2,
  LeanQbe.T.Examples.Kissat.Build.Arm64.Collect.KissatFlushLargeWatchesDedup.cert,
  LeanQbe.T.Examples.Kissat.Build.Arm64.Collect.cert.part3,
  LeanQbe.T.Examples.Kissat.Build.Arm64.Collect.KissatFlushBinaryWatchesImpl.cert,
  LeanQbe.T.Examples.Kissat.Build.Arm64.Collect.cert.part4,
  LeanQbe.T.Examples.Kissat.Build.Arm64.Collect.KissatSparseSweepClause.cert,
  LeanQbe.T.Examples.Kissat.Build.Arm64.Collect.cert.part5,
  LeanQbe.T.Examples.Kissat.Build.Arm64.Collect.KissatMoveRedundantBuffered.cert,
  LeanQbe.T.Examples.Kissat.Build.Arm64.Collect.cert.part6,
  LeanQbe.T.Examples.Kissat.Build.Arm64.Collect.KissatSparseCollectImpl.cert,
  LeanQbe.T.Examples.Kissat.Build.Arm64.Collect.cert.part7,
  LeanQbe.T.Examples.Kissat.Build.Arm64.Collect.KissatDenseCollect.cert,
  LeanQbe.T.Examples.Kissat.Build.Arm64.Collect.cert.part8,
  LeanQbe.T.Examples.Kissat.Build.Arm64.Compact.cert.part0,
  LeanQbe.T.Examples.Kissat.Build.Arm64.Compact.KissatCompactBinaries.cert,
  LeanQbe.T.Examples.Kissat.Build.Arm64.Compact.KissatCompactArena.cert,
  LeanQbe.T.Examples.Kissat.Build.Arm64.Compact.KissatCompactVariables.cert,
  LeanQbe.T.Examples.Kissat.Build.Arm64.Compact.cert.part1,
  LeanQbe.T.Examples.Kissat.Build.Arm64.Compact.KissatCompactQueue.cert,
  LeanQbe.T.Examples.Kissat.Build.Arm64.Compact.cert.part2,
  LeanQbe.T.Examples.Kissat.Build.Arm64.Compact.KissatCompact.cert,
  LeanQbe.T.Examples.Kissat.Build.Arm64.Reduce.cert.part0,
  LeanQbe.T.Examples.Kissat.Build.Arm64.Reduce.KissatSortReducibles.cert,
  LeanQbe.T.Examples.Kissat.Build.Arm64.Reduce.KissatReduce.cert,
  LeanQbe.T.Examples.Kissat.Build.Arm64.Reduce.cert.part1,
  LeanQbe.T.Examples.Kissat.Build.Arm64.Deduce.cert.part0,
  LeanQbe.T.Examples.Kissat.Build.Arm64.Deduce.KissatAnalyzeReason.cert,
  LeanQbe.T.Examples.Kissat.Build.Arm64.Deduce.cert.part1,
  LeanQbe.T.Examples.Kissat.Build.Arm64.Deduce.KissatLargeOnTheFlyStrengthen.cert,
  LeanQbe.T.Examples.Kissat.Build.Arm64.Deduce.cert.part2,
  LeanQbe.T.Examples.Kissat.Build.Arm64.Deduce.KissatDeduceFirstUipClause.cert,
  LeanQbe.T.Examples.Kissat.Build.Arm64.Minimize.cert.part0,
  LeanQbe.T.Examples.Kissat.Build.Arm64.Minimize.KissatSortDeducedClause.cert,
  LeanQbe.T.Examples.Kissat.Build.Arm64.Minimize.cert.part1,
  LeanQbe.T.Examples.Kissat.Build.Arm64.Minimize.KissatShrinkBlock.cert,
  LeanQbe.T.Examples.Kissat.Build.Arm64.Minimize.KissatShrinkAndMinimizeImpl.cert,
  LeanQbe.T.Examples.Kissat.Build.Arm64.Learn.cert.part0,
  LeanQbe.T.Examples.Kissat.Build.Arm64.Learn.KissatOneLiteralOnConflictLevel.cert,
  LeanQbe.T.Examples.Kissat.Build.Arm64.Learn.cert.part1,
  LeanQbe.T.Examples.Kissat.Build.Arm64.Learn.KissatLearnClause.cert,
  LeanQbe.T.Examples.Kissat.Build.Arm64.Analyze.KissatAnalyzeFailedLiteral.cert,
  LeanQbe.T.Examples.Kissat.Build.Arm64.Analyze.cert.part0,
  LeanQbe.T.Examples.Kissat.Build.Arm64.Analyze.KissatAnalyzeReasonSideLiterals.cert,
  LeanQbe.T.Examples.Kissat.Build.Arm64.Analyze.cert.part1,
  LeanQbe.T.Examples.Kissat.Build.Arm64.Decide.cert.part0,
  LeanQbe.T.Examples.Kissat.Build.Arm64.Decide.KissatDecide.cert,
  LeanQbe.T.Examples.Kissat.Build.Arm64.Restart.cert.part0,
  LeanQbe.T.Examples.Kissat.Build.Arm64.Restart.KissatSwitchSearchMode.cert,
  LeanQbe.T.Examples.Kissat.Build.Arm64.Extend.cert.part0,
  LeanQbe.T.Examples.Kissat.Build.Arm64.Extend.KissatUnpermuteModel.cert,
  LeanQbe.T.Examples.Kissat.Build.Arm64.Extend.cert.part1,
  LeanQbe.T.Examples.Kissat.Build.Arm64.Lucky.KissatLuckyOrder.cert,
  LeanQbe.T.Examples.Kissat.Build.Arm64.Lucky.cert.part0,
  LeanQbe.T.Examples.Kissat.Build.Arm64.Lucky.KissatLuckyPolar.cert,
  LeanQbe.T.Examples.Kissat.Build.Arm64.Lucky.cert.part1,
  LeanQbe.T.Examples.Kissat.Build.Arm64.Vivify.cert.part0,
  LeanQbe.T.Examples.Kissat.Build.Arm64.Vivify.KissatVivifySimplify.cert,
  LeanQbe.T.Examples.Kissat.Build.Arm64.Vivify.KissatVivifyCommit.cert,
  LeanQbe.T.Examples.Kissat.Build.Arm64.Vivify.KissatVivifyMarkGarbage.cert,
  LeanQbe.T.Examples.Kissat.Build.Arm64.Vivify.cert.part1,
  LeanQbe.T.Examples.Kissat.Build.Arm64.Vivify.KissatRecomputeAndPromote.cert,
  LeanQbe.T.Examples.Kissat.Build.Arm64.Vivify.KissatVivifyDeduce.cert,
  LeanQbe.T.Examples.Kissat.Build.Arm64.Vivify.cert.part2,
  LeanQbe.T.Examples.Kissat.Build.Arm64.Vivify.KissatVivifyInstantiate.cert,
  LeanQbe.T.Examples.Kissat.Build.Arm64.Vivify.KissatVivifyFinish.cert,
  LeanQbe.T.Examples.Kissat.Build.Arm64.Vivify.cert.part3,
  LeanQbe.T.Examples.Kissat.Build.Arm64.Vivify.KissatVivifySortByCounts.cert,
  LeanQbe.T.Examples.Kissat.Build.Arm64.Vivify.KissatVivifyClause.cert,
  LeanQbe.T.Examples.Kissat.Build.Arm64.Vivify.cert.part4,
  LeanQbe.T.Examples.Kissat.Build.Arm64.Vivify.KissatVivifyCollect.cert,
  LeanQbe.T.Examples.Kissat.Build.Arm64.Vivify.KissatVivifySortSift.cert,
  LeanQbe.T.Examples.Kissat.Build.Arm64.Vivify.KissatVivifySortSchedule.cert,
  LeanQbe.T.Examples.Kissat.Build.Arm64.Vivify.cert.part5,
  LeanQbe.T.Examples.Kissat.Build.Arm64.Vivify.KissatVivify.cert,
  LeanQbe.T.Examples.Kissat.Build.Arm64.Backbone.cert.part0,
  LeanQbe.T.Examples.Kissat.Build.Arm64.Backbone.KissatKeepBackboneCandidates.cert,
  LeanQbe.T.Examples.Kissat.Build.Arm64.Backbone.cert.part1,
  LeanQbe.T.Examples.Kissat.Build.Arm64.Backbone.KissatBackboneRound.cert,
  LeanQbe.T.Examples.Kissat.Build.Arm64.Backbone.KissatBinaryClausesBackbone.cert,
  LeanQbe.T.Examples.Kissat.Build.Arm64.Backbone.cert.part2,
  LeanQbe.T.Examples.Kissat.Build.Arm64.Transitive.KissatTransitiveReduceLiteral.cert,
  LeanQbe.T.Examples.Kissat.Build.Arm64.Transitive.cert.part0,
  LeanQbe.T.Examples.Kissat.Build.Arm64.Transitive.KissatTransitiveSortCandidates.cert,
  LeanQbe.T.Examples.Kissat.Build.Arm64.Transitive.cert.part1,
  LeanQbe.T.Examples.Kissat.Build.Arm64.Substitute.cert.part0,
  LeanQbe.T.Examples.Kissat.Build.Arm64.Substitute.KissatDetermineRepresentatives.cert,
  LeanQbe.T.Examples.Kissat.Build.Arm64.Substitute.cert.part1,
  LeanQbe.T.Examples.Kissat.Build.Arm64.Substitute.KissatSubstituteBinaries.cert,
  LeanQbe.T.Examples.Kissat.Build.Arm64.Substitute.KissatSubstituteClauses.cert,
  LeanQbe.T.Examples.Kissat.Build.Arm64.Substitute.cert.part2,
  LeanQbe.T.Examples.Kissat.Build.Arm64.Dense.cert.part0,
  LeanQbe.T.Examples.Kissat.Build.Arm64.Dense.KissatEnterDenseModeOpts.cert,
  LeanQbe.T.Examples.Kissat.Build.Arm64.Dense.cert.part1,
  LeanQbe.T.Examples.Kissat.Build.Arm64.Dense.KissatDensePropagateLiteral.cert,
  LeanQbe.T.Examples.Kissat.Build.Arm64.Dense.cert.part2,
  LeanQbe.T.Examples.Kissat.Build.Arm64.Dense.KissatDenseFlushUnits.cert,
  LeanQbe.T.Examples.Kissat.Build.Arm64.Dense.cert.part3,
  LeanQbe.T.Examples.Kissat.Build.Arm64.Congruence.cert.part0,
  LeanQbe.T.Examples.Kissat.Build.Arm64.Congruence.KissatCongruenceMerge.cert,
  LeanQbe.T.Examples.Kissat.Build.Arm64.Congruence.cert.part1,
  LeanQbe.T.Examples.Kissat.Build.Arm64.Congruence.KissatCongruenceUnitFold.cert,
  LeanQbe.T.Examples.Kissat.Build.Arm64.Congruence.cert.part2,
  LeanQbe.T.Examples.Kissat.Build.Arm64.Congruence.KissatCongruenceEquivFold.cert,
  LeanQbe.T.Examples.Kissat.Build.Arm64.Congruence.KissatCongruenceEvalEquiv.cert,
  LeanQbe.T.Examples.Kissat.Build.Arm64.Congruence.cert.part3,
  LeanQbe.T.Examples.Kissat.Build.Arm64.Congruence.KissatCongruenceHasClauseK.cert,
  LeanQbe.T.Examples.Kissat.Build.Arm64.Congruence.cert.part4,
  LeanQbe.T.Examples.Kissat.Build.Arm64.Congruence.KissatCongruenceExtractXorK.cert,
  LeanQbe.T.Examples.Kissat.Build.Arm64.Congruence.KissatCongruenceTryXorIte.cert,
  LeanQbe.T.Examples.Kissat.Build.Arm64.Congruence.KissatCongruenceCountBinaries.cert,
  LeanQbe.T.Examples.Kissat.Build.Arm64.Congruence.KissatCongruenceMatchBinary.cert,
  LeanQbe.T.Examples.Kissat.Build.Arm64.Congruence.cert.part5,
  LeanQbe.T.Examples.Kissat.Build.Arm64.Congruence.KissatCongruenceSortLexPairs.cert,
  LeanQbe.T.Examples.Kissat.Build.Arm64.Congruence.KissatCongruenceExtractBinaries.cert,
  LeanQbe.T.Examples.Kissat.Build.Arm64.Congruence.KissatCongruenceFindUnitsEquivs.cert,
  LeanQbe.T.Examples.Kissat.Build.Arm64.Congruence.KissatCongruenceExtractAndClause.cert,
  LeanQbe.T.Examples.Kissat.Build.Arm64.Congruence.KissatCongruenceExtractGates.cert,
  LeanQbe.T.Examples.Kissat.Build.Arm64.Congruence.KissatCongruenceMatchAnd.cert,
  LeanQbe.T.Examples.Kissat.Build.Arm64.Congruence.KissatCongruenceMatchXor.cert,
  LeanQbe.T.Examples.Kissat.Build.Arm64.Congruence.cert.part6,
  LeanQbe.T.Examples.Kissat.Build.Arm64.Congruence.KissatCongruenceEvalGate.cert,
  LeanQbe.T.Examples.Kissat.Build.Arm64.Congruence.KissatCongruenceWorklistExtract.cert,
  LeanQbe.T.Examples.Kissat.Build.Arm64.Congruence.KissatCongruenceWorklistMerge.cert,
  LeanQbe.T.Examples.Kissat.Build.Arm64.Congruence.cert.part7,
  LeanQbe.T.Examples.Kissat.Build.Arm64.Congruence.KissatCongruenceSortPairs.cert,
  LeanQbe.T.Examples.Kissat.Build.Arm64.Congruence.KissatCongruenceForwardSubsume.cert,
  LeanQbe.T.Examples.Kissat.Build.Arm64.Congruence.cert.part8,
  LeanQbe.T.Examples.Kissat.Build.Arm64.Congruence.KissatCongruenceU64Sort.cert,
  LeanQbe.T.Examples.Kissat.Build.Arm64.Congruence.cert.part9,
  LeanQbe.T.Examples.Kissat.Build.Arm64.Congruence.KissatCongruenceCopyCondbin.cert,
  LeanQbe.T.Examples.Kissat.Build.Arm64.Congruence.KissatCongruenceExtractCondeq.cert,
  LeanQbe.T.Examples.Kissat.Build.Arm64.Congruence.KissatCongruenceMergeCondeq.cert,
  LeanQbe.T.Examples.Kissat.Build.Arm64.Congruence.KissatCongruenceExtractItes.cert,
  LeanQbe.T.Examples.Kissat.Build.Arm64.Congruence.KissatCongSaveClearBins.cert,
  LeanQbe.T.Examples.Kissat.Build.Arm64.Congruence.KissatCongRestoreBins.cert,
  LeanQbe.T.Examples.Kissat.Build.Arm64.Congruence.KissatCongruence.cert,
  LeanQbe.T.Examples.Kissat.Build.Arm64.Kitten.cert.part0,
  LeanQbe.T.Examples.Kissat.Build.Arm64.Kitten.KittenInit.cert,
  LeanQbe.T.Examples.Kissat.Build.Arm64.Kitten.cert.part1,
  LeanQbe.T.Examples.Kissat.Build.Arm64.Kitten.KittenAssign.cert,
  LeanQbe.T.Examples.Kissat.Build.Arm64.Kitten.KittenAddClause.cert,
  LeanQbe.T.Examples.Kissat.Build.Arm64.Kitten.cert.part2,
  LeanQbe.T.Examples.Kissat.Build.Arm64.Kitten.KittenPropagate.cert,
  LeanQbe.T.Examples.Kissat.Build.Arm64.Kitten.cert.part3,
  LeanQbe.T.Examples.Kissat.Build.Arm64.Kitten.KittenAnalyze.cert,
  LeanQbe.T.Examples.Kissat.Build.Arm64.Kitten.KittenRecordInconsistentCid.cert,
  LeanQbe.T.Examples.Kissat.Build.Arm64.Kitten.KittenComputeFailingCid.cert,
  LeanQbe.T.Examples.Kissat.Build.Arm64.Kitten.KittenSaveCoreToTop.cert,
  LeanQbe.T.Examples.Kissat.Build.Arm64.Kitten.KittenSolve.cert,
  LeanQbe.T.Examples.Kissat.Build.Arm64.Kitten.KittenFlipLiteral.cert,
  LeanQbe.T.Examples.Kissat.Build.Arm64.Sweep.cert.part0,
  LeanQbe.T.Examples.Kissat.Build.Arm64.Sweep.KissatSweepAddCone.cert,
  LeanQbe.T.Examples.Kissat.Build.Arm64.Sweep.cert.part1,
  LeanQbe.T.Examples.Kissat.Build.Arm64.Sweep.KissatSweepRandomizePhases.cert,
  LeanQbe.T.Examples.Kissat.Build.Arm64.Sweep.cert.part2,
  LeanQbe.T.Examples.Kissat.Build.Arm64.Sweep.KissatSweepSimulate.cert,
  LeanQbe.T.Examples.Kissat.Build.Arm64.Sweep.KissatSweepRefinePartitionStack.cert,
  LeanQbe.T.Examples.Kissat.Build.Arm64.Sweep.KissatSweepBackboneUnits.cert,
  LeanQbe.T.Examples.Kissat.Build.Arm64.Sweep.KissatSweepSubstituteArena.cert,
  LeanQbe.T.Examples.Kissat.Build.Arm64.Sweep.KissatSweepSubstituteLiteral.cert,
  LeanQbe.T.Examples.Kissat.Build.Arm64.Sweep.KissatSweepEquivalenceClasses.cert,
  LeanQbe.T.Examples.Kissat.Build.Arm64.Sweep.KissatSweepVariable.cert,
  LeanQbe.T.Examples.Kissat.Build.Arm64.Sweep.cert.part3,
  LeanQbe.T.Examples.Kissat.Build.Arm64.Sweep.KissatSweepCollectCandidates.cert,
  LeanQbe.T.Examples.Kissat.Build.Arm64.Sweep.KissatSweepVariables.cert,
  LeanQbe.T.Examples.Kissat.Build.Arm64.Sweep.cert.part4,
  LeanQbe.T.Examples.Kissat.Build.Arm64.Forward.cert.part0,
  LeanQbe.T.Examples.Kissat.Build.Arm64.Forward.KissatForwardScanLiteral.cert,
  LeanQbe.T.Examples.Kissat.Build.Arm64.Forward.KissatForwardCheckClause.cert,
  LeanQbe.T.Examples.Kissat.Build.Arm64.Forward.cert.part1,
  LeanQbe.T.Examples.Kissat.Build.Arm64.Forward.KissatForwardCollectAndSort.cert,
  LeanQbe.T.Examples.Kissat.Build.Arm64.Forward.KissatForwardSubsumeDuringElimination.cert,
  LeanQbe.T.Examples.Kissat.Build.Arm64.Gates.KissatFindEquivalenceGateDir.cert,
  LeanQbe.T.Examples.Kissat.Build.Arm64.Gates.cert.part0,
  LeanQbe.T.Examples.Kissat.Build.Arm64.Gates.KissatElimHeapPush.cert,
  LeanQbe.T.Examples.Kissat.Build.Arm64.Gates.cert.part1,
  LeanQbe.T.Examples.Kissat.Build.Arm64.Gates.KissatFindAndGate.cert,
  LeanQbe.T.Examples.Kissat.Build.Arm64.Gates.cert.part2,
  LeanQbe.T.Examples.Kissat.Build.Arm64.Gates.KissatMatchTernaryClause.cert,
  LeanQbe.T.Examples.Kissat.Build.Arm64.Gates.KissatFindIteGateSide.cert,
  LeanQbe.T.Examples.Kissat.Build.Arm64.Definition.KissatDefCertifyUnit.cert,
  LeanQbe.T.Examples.Kissat.Build.Arm64.Definition.cert.part0,
  LeanQbe.T.Examples.Kissat.Build.Arm64.Definition.KissatDefKittenPropagate.cert,
  LeanQbe.T.Examples.Kissat.Build.Arm64.Definition.KissatDefKittenAnalyzeClause.cert,
  LeanQbe.T.Examples.Kissat.Build.Arm64.Definition.KissatDefKittenAnalyze.cert,
  LeanQbe.T.Examples.Kissat.Build.Arm64.Definition.KissatDefKittenSolve.cert,
  LeanQbe.T.Examples.Kissat.Build.Arm64.Definition.KissatDefKittenCore.cert,
  LeanQbe.T.Examples.Kissat.Build.Arm64.Definition.cert.part1,
  LeanQbe.T.Examples.Kissat.Build.Arm64.Definition.KissatDefKittenShrinkAndShuffle.cert,
  LeanQbe.T.Examples.Kissat.Build.Arm64.Definition.KissatDefKittenExtractAndSolve.cert,
  LeanQbe.T.Examples.Kissat.Build.Arm64.Definition.cert.part2,
  LeanQbe.T.Examples.Kissat.Build.Arm64.Eliminate.cert.part0,
  LeanQbe.T.Examples.Kissat.Build.Arm64.Eliminate.KissatGenerateResolventPairLit.cert,
  LeanQbe.T.Examples.Kissat.Build.Arm64.Eliminate.KissatBveFlushUnitsWhileConnected.cert,
  LeanQbe.T.Examples.Kissat.Build.Arm64.Eliminate.KissatBveCollectOccurrences.cert,
  LeanQbe.T.Examples.Kissat.Build.Arm64.Eliminate.KissatBveWeakenClauses.cert,
  LeanQbe.T.Examples.Kissat.Build.Arm64.Eliminate.KissatBveCommitResolvents.cert,
  LeanQbe.T.Examples.Kissat.Build.Arm64.Eliminate.cert.part1,
  LeanQbe.T.Examples.Kissat.Build.Arm64.Eliminate.KissatEliminateVariable.cert,
  LeanQbe.T.Examples.Kissat.Build.Arm64.Eliminate.cert.part2,
  LeanQbe.T.Examples.Kissat.Build.Arm64.Eliminate.KissatEliminateVariables.cert,
  LeanQbe.T.Examples.Kissat.Build.Arm64.Eliminate.cert.part3,
  LeanQbe.T.Examples.Kissat.Build.Arm64.Eliminate.KissatEliminate.cert,
  LeanQbe.T.Examples.Kissat.Build.Arm64.Factor.cert.part0,
  LeanQbe.T.Examples.Kissat.Build.Arm64.Factor.KissatFactorConnectClauses.cert,
  LeanQbe.T.Examples.Kissat.Build.Arm64.Factor.cert.part1,
  LeanQbe.T.Examples.Kissat.Build.Arm64.Factor.KissatFactorScanCandidates.cert,
  LeanQbe.T.Examples.Kissat.Build.Arm64.Factor.cert.part2,
  LeanQbe.T.Examples.Kissat.Build.Arm64.Factor.KissatFactorFilterRow.cert,
  LeanQbe.T.Examples.Kissat.Build.Arm64.Factor.KissatFactorCommit.cert,
  LeanQbe.T.Examples.Kissat.Build.Arm64.Factor.KissatFactorTryLiteral.cert,
  LeanQbe.T.Examples.Kissat.Build.Arm64.Factor.KissatFactorUpdateLiteral.cert,
  LeanQbe.T.Examples.Kissat.Build.Arm64.Factor.KissatFactor.cert,
  LeanQbe.T.Examples.Kissat.Build.Arm64.Reorder.cert.part0,
  LeanQbe.T.Examples.Kissat.Build.Arm64.Reorder.KissatReorderImpl.cert,
  LeanQbe.T.Examples.Kissat.Build.Arm64.Reorder.cert.part1,
  LeanQbe.T.Examples.Kissat.Build.Arm64.Probe.cert.part0,
  LeanQbe.T.Examples.Kissat.Build.Arm64.Probe.KissatProbe.cert,
  LeanQbe.T.Examples.Kissat.Build.Arm64.Walk.KissatWalkEnterDense.cert,
  LeanQbe.T.Examples.Kissat.Build.Arm64.Walk.cert.part0,
  LeanQbe.T.Examples.Kissat.Build.Arm64.Walk.KissatWalkCollectClauses.cert,
  LeanQbe.T.Examples.Kissat.Build.Arm64.Walk.KissatWalkConnectOccurrences.cert,
  LeanQbe.T.Examples.Kissat.Build.Arm64.Walk.cert.part1,
  LeanQbe.T.Examples.Kissat.Build.Arm64.Walk.KissatWalkPickLiteral.cert,
  LeanQbe.T.Examples.Kissat.Build.Arm64.Walk.KissatWalkFlipLiteral.cert,
  LeanQbe.T.Examples.Kissat.Build.Arm64.Walk.cert.part2,
  LeanQbe.T.Examples.Kissat.Build.Arm64.Walk.KissatWalkRun.cert,
  LeanQbe.T.Examples.Kissat.Build.Arm64.Walk.KissatWarmup.cert,
  LeanQbe.T.Examples.Kissat.Build.Arm64.Walk.cert.part3,
  LeanQbe.T.Examples.Kissat.Build.Arm64.Walk.KissatRephase.cert,
  LeanQbe.T.Examples.Kissat.Build.Arm64.Search.cert.part0,
  LeanQbe.T.Examples.Kissat.Build.Arm64.Search.KissatSearch.cert,
  LeanQbe.T.Examples.Kissat.Build.Arm64.Search.cert.part1
]

/-- Function-list alignment between `inlMod` and `allSegChunks`. -/
theorem allSegs_fns_eq :
    inlMod.fns = SegChunks.allFns allSegChunks := by
  unfold inlMod
  rw [LeanQbe.T.Examples.Kissat.Build.Inl.Full.inlFns_eq]
  t_kernel_rfl

/-- Whole-module cross-segment link check across `allSegChunks`. -/
theorem allSegs_link :
    checkLinkList armLayout [] (SegChunks.allChunks allSegChunks) = true := by
  t_kernel_rfl

/-- Whole-module verified `LinkedCert` assembled via `LinkedCert.ofSegs`. -/
@[expose] noncomputable def fullCert :
    LinkedCert armTarget armLayout armLegalTarget armLabelClean
      inlMod [] [] 0 2048 :=
  LinkedCert.ofSegs allSegChunks allSegs_fns_eq allSegs_link

end LeanQbe.T.Examples.Kissat.Build.Arm64.Full
