/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Cec.Build.Amd64.Linked

/-!
# Sharded Amd64 Program Slices for `NativeCec`
(`LeanQbe.T.Amd64.Examples.NativeCec.Chunks`)

Partitions `Cec.Build.Amd64.Linked.cecCert.code` (`523` functions) into `54`
balanced directive slices `ds0 .. ds53` (`<= 2800` directives each) and
proves `cecCode_eq_flatten : cecCert.code = [ds0, ..., ds53].flatten`.
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Amd64.Examples.NativeCec

open LeanQbe.T LeanQbe.T.Amd64
open LeanQbe.T.Examples.Kissat.Build.Amd64
open LeanQbe.T.Examples.Bitblast.Build.Amd64
open LeanQbe.T.Examples.Cec.Build.Amd64

@[expose] noncomputable def segsR0_0 : List (SegChunks x64Target x64LegalTarget [] 0 2048) :=
  [ Float64.cert, Dimacs.cert ]

@[expose] noncomputable def segsR0_1 : List (SegChunks x64Target x64LegalTarget [] 0 2048) :=
  [ Limits.cert, Arena.cert ]

@[expose] noncomputable def segsR0_2 : List (SegChunks x64Target x64LegalTarget [] 0 2048) :=
  [ Watch.cert, Heap.cert ]

@[expose] noncomputable def segsR0_3 : List (SegChunks x64Target x64LegalTarget [] 0 2048) :=
  [ Backtrack.cert, Clause.cert ]

@[expose] noncomputable def segsR0_4 : List (SegChunks x64Target x64LegalTarget [] 0 2048) :=
  [ Tiers.cert, Bump.cert ]

@[expose] noncomputable def segsR0_5 : List (SegChunks x64Target x64LegalTarget [] 0 2048) :=
  [ Internal.cert ]

@[expose] noncomputable def segsR1_0 : List (SegChunks x64Target x64LegalTarget [] 0 2048) :=
  [ Parse.cert ]

@[expose] noncomputable def segsR1_1 : List (SegChunks x64Target x64LegalTarget [] 0 2048) :=
  [ Collect.cert ]

@[expose] noncomputable def segsR1_2 : List (SegChunks x64Target x64LegalTarget [] 0 2048) :=
  [ Compact.cert ]

@[expose] noncomputable def segsR1_3 : List (SegChunks x64Target x64LegalTarget [] 0 2048) :=
  [ Reduce.cert ]

@[expose] noncomputable def segsR1_4 : List (SegChunks x64Target x64LegalTarget [] 0 2048) :=
  [ Deduce.cert.part0 ]

@[expose] noncomputable def segsR1_5 : List (SegChunks x64Target x64LegalTarget [] 0 2048) :=
  [ Deduce.KissatDeduceFirstUipClause.cert ]

@[expose] noncomputable def segsR1_6 : List (SegChunks x64Target x64LegalTarget [] 0 2048) :=
  [ Minimize.cert, Learn.cert ]

@[expose] noncomputable def segsR1_7 : List (SegChunks x64Target x64LegalTarget [] 0 2048) :=
  [ Analyze.cert, Decide.cert ]

@[expose] noncomputable def segsR1_8 : List (SegChunks x64Target x64LegalTarget [] 0 2048) :=
  [ Restart.cert, Extend.cert ]

@[expose] noncomputable def segsR1_9 : List (SegChunks x64Target x64LegalTarget [] 0 2048) :=
  [ Lucky.cert, Vivify.cert.part0, Vivify.KissatVivifySimplify.cert
  , Vivify.KissatVivifyCommit.cert ]

@[expose] noncomputable def segsR1_10 : List (SegChunks x64Target x64LegalTarget [] 0 2048) :=
  [ Vivify.cert.part1, Vivify.KissatVivifyDeduce.cert, Vivify.cert.part2
  , Vivify.KissatVivifyInstantiate.cert, Vivify.KissatVivifyFinish.cert, Vivify.cert.part3
  , Vivify.KissatVivifyClause.cert ]

@[expose] noncomputable def segsR1_11 : List (SegChunks x64Target x64LegalTarget [] 0 2048) :=
  [ Vivify.cert.part4, Vivify.KissatVivifySortSift.cert, Vivify.cert.part5
  , Vivify.KissatVivifyTier.cert, Vivify.cert.part6 ]

@[expose] noncomputable def segsR1_12 : List (SegChunks x64Target x64LegalTarget [] 0 2048) :=
  [ Backbone.cert, Transitive.cert ]

@[expose] noncomputable def segsR1_13 : List (SegChunks x64Target x64LegalTarget [] 0 2048) :=
  [ Substitute.cert ]

@[expose] noncomputable def segsR1_14 : List (SegChunks x64Target x64LegalTarget [] 0 2048) :=
  [ Dense.cert, Congruence.cert.part0, Congruence.KissatCongruenceEquivFold.cert
  , Congruence.cert.part1 ]

@[expose] noncomputable def segsR1_15 : List (SegChunks x64Target x64LegalTarget [] 0 2048) :=
  [ Congruence.KissatCongruenceHasClauseK.cert, Congruence.cert.part2
  , Congruence.KissatCongruenceExtractXorK.cert, Congruence.cert.part3
  , Congruence.KissatCongruenceExtractBinaries.cert
  , Congruence.KissatCongruenceFindUnitsEquivs.cert ]

@[expose] noncomputable def segsR1_16 : List (SegChunks x64Target x64LegalTarget [] 0 2048) :=
  [ Congruence.KissatCongruenceExtractAndClause.cert
  , Congruence.KissatCongruenceExtractGates.cert, Congruence.cert.part4 ]

@[expose] noncomputable def segsR1_17 : List (SegChunks x64Target x64LegalTarget [] 0 2048) :=
  [ Congruence.KissatCongruenceEvalGate.cert, Congruence.KissatCongruenceWorklist.cert
  , Congruence.cert.part5 ]

@[expose] noncomputable def segsR1_18 : List (SegChunks x64Target x64LegalTarget [] 0 2048) :=
  [ Congruence.KissatCongruenceForwardSubsume.cert, Congruence.cert.part6
  , Congruence.KissatCongruenceCopyCondbin.cert, Congruence.KissatCongruenceExtractCondeq.cert
  , Congruence.cert.part7 ]

@[expose] noncomputable def segsR1_19 : List (SegChunks x64Target x64LegalTarget [] 0 2048) :=
  [ Congruence.KissatCongruenceExtractItes.cert, Congruence.KissatCongruence.cert
  , Kitten.cert.part0, Kitten.KittenInit.cert ]

@[expose] noncomputable def segsR1_20 : List (SegChunks x64Target x64LegalTarget [] 0 2048) :=
  [ Kitten.cert.part1, Kitten.KittenAnalyze.cert, Kitten.KittenSolve.cert ]

@[expose] noncomputable def segsR1_21 : List (SegChunks x64Target x64LegalTarget [] 0 2048) :=
  [ Kitten.cert.part2, Sweep.KissatSweepAddCone.cert ]

@[expose] noncomputable def segsR1_22 : List (SegChunks x64Target x64LegalTarget [] 0 2048) :=
  [ Sweep.cert.part0 ]

@[expose] noncomputable def segsR1_23 : List (SegChunks x64Target x64LegalTarget [] 0 2048) :=
  [ Sweep.KissatSweepBackboneUnits.cert ]

@[expose] noncomputable def segsR1_24 : List (SegChunks x64Target x64LegalTarget [] 0 2048) :=
  [ Sweep.KissatSweepEquivalenceClasses.cert, Sweep.KissatSweepSubstituteArena.cert
  , Sweep.cert.part1 ]

@[expose] noncomputable def segsR1_25 : List (SegChunks x64Target x64LegalTarget [] 0 2048) :=
  [ Sweep.KissatSweepVariable.cert, Sweep.cert.part2, Sweep.KissatSweepCollectCandidates.cert
  , Sweep.KissatSweepVariables.cert, Sweep.cert.part3, Forward.cert.part0
  , Forward.KissatForwardDenseRoundtrip.cert ]

@[expose] noncomputable def segsR1_26 : List (SegChunks x64Target x64LegalTarget [] 0 2048) :=
  [ Forward.cert.part1, Forward.KissatForwardCheckClause.cert, Forward.cert.part2
  , Forward.KissatForwardSubsumeDuringElimination.cert ]

@[expose] noncomputable def segsR2_0 : List (SegChunks x64Target x64LegalTarget [] 0 2048) :=
  [ Definition.cert.part0, Definition.KissatDefKittenAnalyzeFallback.cert
  , Definition.KissatDefKittenSolveFallback.cert, Definition.KissatDefKittenCoreFallback.cert
  , Definition.KissatDefCertifyUnit.cert ]

@[expose] noncomputable def segsR2_1 : List (SegChunks x64Target x64LegalTarget [] 0 2048) :=
  [ Definition.KissatFindDefinitionFallback.cert, Definition.cert.part1
  , Definition.KissatDefKittenAnalyze.cert ]

@[expose] noncomputable def segsR2_2 : List (SegChunks x64Target x64LegalTarget [] 0 2048) :=
  [ Definition.KissatDefKittenSolve.cert, Definition.KissatDefKittenCore.cert
  , Definition.KissatDefKittenExtractAndSolve.cert, Definition.cert.part2 ]

@[expose] noncomputable def segsR2_3 : List (SegChunks x64Target x64LegalTarget [] 0 2048) :=
  [ Eliminate.cert.part0, Eliminate.KissatEliminateVariable.cert ]

@[expose] noncomputable def segsR2_4 : List (SegChunks x64Target x64LegalTarget [] 0 2048) :=
  [ Eliminate.cert.part1, Factor.cert.part0 ]

@[expose] noncomputable def segsR2_5 : List (SegChunks x64Target x64LegalTarget [] 0 2048) :=
  [ Factor.KissatFactorConnectClauses.cert, Factor.cert.part1 ]

@[expose] noncomputable def segsR2_6 : List (SegChunks x64Target x64LegalTarget [] 0 2048) :=
  [ Factor.KissatFactorCommit.cert ]

@[expose] noncomputable def segsR2_7 : List (SegChunks x64Target x64LegalTarget [] 0 2048) :=
  [ Factor.cert.part2, Reorder.cert.part0 ]

@[expose] noncomputable def segsR2_8 : List (SegChunks x64Target x64LegalTarget [] 0 2048) :=
  [ Reorder.KissatReorderImpl.cert, Reorder.cert.part1, Probe.cert.part0 ]

@[expose] noncomputable def segsR2_9 : List (SegChunks x64Target x64LegalTarget [] 0 2048) :=
  [ Probe.KissatProbe.cert, Walk.cert.part0 ]

@[expose] noncomputable def segsR2_10 : List (SegChunks x64Target x64LegalTarget [] 0 2048) :=
  [ Walk.KissatWalkPickLiteral.cert ]

@[expose] noncomputable def segsR2_11 : List (SegChunks x64Target x64LegalTarget [] 0 2048) :=
  [ Walk.cert.part1, Search.cert ]

@[expose] noncomputable def segsBb_0 : List (SegChunks x64Target x64LegalTarget [] 0 2048) :=
  [ Core.S0.cert, Core.S1.cert, Core.S2.cert ]

@[expose] noncomputable def segsBb_1 : List (SegChunks x64Target x64LegalTarget [] 0 2048) :=
  [ Core.S3.cert, Core.S4.cert ]

@[expose] noncomputable def segsBb_2 : List (SegChunks x64Target x64LegalTarget [] 0 2048) :=
  [ Core.S5.cert ]

@[expose] noncomputable def ds0 : _root_.Program :=
  chunksCode (SegChunks.allChunks segsR0_0)
@[expose] noncomputable def ds1 : _root_.Program :=
  chunksCode (SegChunks.allChunks segsR0_1)
@[expose] noncomputable def ds2 : _root_.Program :=
  chunksCode (SegChunks.allChunks segsR0_2)
@[expose] noncomputable def ds3 : _root_.Program :=
  chunksCode (SegChunks.allChunks segsR0_3)
@[expose] noncomputable def ds4 : _root_.Program :=
  chunksCode (SegChunks.allChunks segsR0_4)
@[expose] noncomputable def ds5 : _root_.Program :=
  chunksCode (SegChunks.allChunks segsR0_5)
@[expose] noncomputable def ds6 : _root_.Program :=
  chunksCode (PropSearch.cert.chunks.take 4)
@[expose] noncomputable def ds7 : _root_.Program :=
  chunksCode (PropSearch.cert.chunks.drop 4)
@[expose] noncomputable def ds8 : _root_.Program :=
  chunksCode (SegChunks.allChunks segsR1_0)
@[expose] noncomputable def ds9 : _root_.Program :=
  chunksCode (SegChunks.allChunks segsR1_1)
@[expose] noncomputable def ds10 : _root_.Program :=
  chunksCode (SegChunks.allChunks segsR1_2)
@[expose] noncomputable def ds11 : _root_.Program :=
  chunksCode (SegChunks.allChunks segsR1_3)
@[expose] noncomputable def ds12 : _root_.Program :=
  chunksCode (SegChunks.allChunks segsR1_4)
@[expose] noncomputable def ds13 : _root_.Program :=
  chunksCode (SegChunks.allChunks segsR1_5)
@[expose] noncomputable def ds14 : _root_.Program :=
  chunksCode (SegChunks.allChunks segsR1_6)
@[expose] noncomputable def ds15 : _root_.Program :=
  chunksCode (SegChunks.allChunks segsR1_7)
@[expose] noncomputable def ds16 : _root_.Program :=
  chunksCode (SegChunks.allChunks segsR1_8)
@[expose] noncomputable def ds17 : _root_.Program :=
  chunksCode (SegChunks.allChunks segsR1_9)
@[expose] noncomputable def ds18 : _root_.Program :=
  chunksCode (SegChunks.allChunks segsR1_10)
@[expose] noncomputable def ds19 : _root_.Program :=
  chunksCode (SegChunks.allChunks segsR1_11)
@[expose] noncomputable def ds20 : _root_.Program :=
  chunksCode (SegChunks.allChunks segsR1_12)
@[expose] noncomputable def ds21 : _root_.Program :=
  chunksCode (SegChunks.allChunks segsR1_13)
@[expose] noncomputable def ds22 : _root_.Program :=
  chunksCode (SegChunks.allChunks segsR1_14)
@[expose] noncomputable def ds23 : _root_.Program :=
  chunksCode (SegChunks.allChunks segsR1_15)
@[expose] noncomputable def ds24 : _root_.Program :=
  chunksCode (SegChunks.allChunks segsR1_16)
@[expose] noncomputable def ds25 : _root_.Program :=
  chunksCode (SegChunks.allChunks segsR1_17)
@[expose] noncomputable def ds26 : _root_.Program :=
  chunksCode (SegChunks.allChunks segsR1_18)
@[expose] noncomputable def ds27 : _root_.Program :=
  chunksCode (SegChunks.allChunks segsR1_19)
@[expose] noncomputable def ds28 : _root_.Program :=
  chunksCode (SegChunks.allChunks segsR1_20)
@[expose] noncomputable def ds29 : _root_.Program :=
  chunksCode (SegChunks.allChunks segsR1_21)
@[expose] noncomputable def ds30 : _root_.Program :=
  chunksCode (SegChunks.allChunks segsR1_22)
@[expose] noncomputable def ds31 : _root_.Program :=
  chunksCode (SegChunks.allChunks segsR1_23)
@[expose] noncomputable def ds32 : _root_.Program :=
  chunksCode (SegChunks.allChunks segsR1_24)
@[expose] noncomputable def ds33 : _root_.Program :=
  chunksCode (SegChunks.allChunks segsR1_25)
@[expose] noncomputable def ds34 : _root_.Program :=
  chunksCode (SegChunks.allChunks segsR1_26)
@[expose] noncomputable def ds35 : _root_.Program :=
  chunksCode (Gates.cert.chunks.take 6)
@[expose] noncomputable def ds36 : _root_.Program :=
  chunksCode (Gates.cert.chunks.drop 6)
@[expose] noncomputable def ds37 : _root_.Program :=
  chunksCode (SegChunks.allChunks segsR2_0)
@[expose] noncomputable def ds38 : _root_.Program :=
  chunksCode (SegChunks.allChunks segsR2_1)
@[expose] noncomputable def ds39 : _root_.Program :=
  chunksCode (SegChunks.allChunks segsR2_2)
@[expose] noncomputable def ds40 : _root_.Program :=
  chunksCode (SegChunks.allChunks segsR2_3)
@[expose] noncomputable def ds41 : _root_.Program :=
  chunksCode (SegChunks.allChunks segsR2_4)
@[expose] noncomputable def ds42 : _root_.Program :=
  chunksCode (SegChunks.allChunks segsR2_5)
@[expose] noncomputable def ds43 : _root_.Program :=
  chunksCode (SegChunks.allChunks segsR2_6)
@[expose] noncomputable def ds44 : _root_.Program :=
  chunksCode (SegChunks.allChunks segsR2_7)
@[expose] noncomputable def ds45 : _root_.Program :=
  chunksCode (SegChunks.allChunks segsR2_8)
@[expose] noncomputable def ds46 : _root_.Program :=
  chunksCode (SegChunks.allChunks segsR2_9)
@[expose] noncomputable def ds47 : _root_.Program :=
  chunksCode (SegChunks.allChunks segsR2_10)
@[expose] noncomputable def ds48 : _root_.Program :=
  chunksCode (SegChunks.allChunks segsR2_11)
@[expose] noncomputable def ds49 : _root_.Program :=
  chunksCode (SegChunks.allChunks segsBb_0)
@[expose] noncomputable def ds50 : _root_.Program :=
  chunksCode (SegChunks.allChunks segsBb_1)
@[expose] noncomputable def ds51 : _root_.Program :=
  chunksCode (SegChunks.allChunks segsBb_2)
@[expose] noncomputable def ds52 : _root_.Program :=
  chunksCode (LeanQbe.T.Examples.Cec.Build.Amd64.Core.cert.chunks.take 20)
@[expose] noncomputable def ds53 : _root_.Program :=
  chunksCode (LeanQbe.T.Examples.Cec.Build.Amd64.Core.cert.chunks.drop 20)

private noncomputable def segsR0All : List (SegChunks x64Target x64LegalTarget [] 0 2048) :=
  segsR0_0 ++ segsR0_1 ++ segsR0_2 ++ segsR0_3 ++ segsR0_4 ++ segsR0_5
private noncomputable def segsR1aAll : List (SegChunks x64Target x64LegalTarget [] 0 2048) :=
  segsR1_0 ++ segsR1_1 ++ segsR1_2 ++ segsR1_3 ++ segsR1_4 ++ segsR1_5 ++ segsR1_6 ++ segsR1_7
  ++ segsR1_8 ++ segsR1_9 ++ segsR1_10 ++ segsR1_11 ++ segsR1_12
private noncomputable def segsR1bAll : List (SegChunks x64Target x64LegalTarget [] 0 2048) :=
  segsR1_13 ++ segsR1_14 ++ segsR1_15 ++ segsR1_16 ++ segsR1_17 ++ segsR1_18 ++ segsR1_19
  ++ segsR1_20 ++ segsR1_21 ++ segsR1_22 ++ segsR1_23 ++ segsR1_24 ++ segsR1_25 ++ segsR1_26
private noncomputable def segsR2All : List (SegChunks x64Target x64LegalTarget [] 0 2048) :=
  segsR2_0 ++ segsR2_1 ++ segsR2_2 ++ segsR2_3 ++ segsR2_4 ++ segsR2_5 ++ segsR2_6 ++ segsR2_7
  ++ segsR2_8 ++ segsR2_9 ++ segsR2_10 ++ segsR2_11

private theorem kissatSegs_eq :
    Full.allSegChunks =
      segsR0All ++ [PropSearch.cert] ++ segsR1aAll ++ segsR1bAll ++
      [Gates.cert] ++ segsR2All := by
  simp only [
    Full.allSegChunks, segsR0All, segsR1aAll, segsR1bAll, segsR2All, segsR0_0, segsR0_1,
    segsR0_2, segsR0_3, segsR0_4, segsR0_5, segsR1_0, segsR1_1, segsR1_2, segsR1_3, segsR1_4,
    segsR1_5, segsR1_6, segsR1_7, segsR1_8, segsR1_9, segsR1_10, segsR1_11, segsR1_12, segsR1_13,
    segsR1_14, segsR1_15, segsR1_16, segsR1_17, segsR1_18, segsR1_19, segsR1_20, segsR1_21,
    segsR1_22, segsR1_23, segsR1_24, segsR1_25, segsR1_26, segsR2_0, segsR2_1, segsR2_2,
    segsR2_3, segsR2_4, segsR2_5, segsR2_6, segsR2_7, segsR2_8, segsR2_9, segsR2_10, segsR2_11,
    List.cons_append, List.nil_append]

private theorem kissatR0_eq :
    chunksCode (SegChunks.allChunks segsR0All) =
      ds0 ++ ds1 ++ ds2 ++ ds3 ++ ds4 ++ ds5 := by
  simp only [
    segsR0All, SegChunks.allChunks_append, SegChunks.chunksCode_append, ds0, ds1, ds2, ds3, ds4,
    ds5]

private theorem kissatR1a_eq :
    chunksCode (SegChunks.allChunks segsR1aAll) =
      ds8 ++ ds9 ++ ds10 ++ ds11 ++ ds12 ++ ds13 ++ ds14 ++ ds15 ++ ds16 ++ ds17 ++ ds18 ++ ds19
      ++ ds20 := by
  simp only [
    segsR1aAll, SegChunks.allChunks_append, SegChunks.chunksCode_append, ds8, ds9, ds10, ds11,
    ds12, ds13, ds14, ds15, ds16, ds17, ds18, ds19, ds20]

private theorem kissatR1b_eq :
    chunksCode (SegChunks.allChunks segsR1bAll) =
      ds21 ++ ds22 ++ ds23 ++ ds24 ++ ds25 ++ ds26 ++ ds27 ++ ds28 ++ ds29 ++ ds30 ++ ds31
      ++ ds32 ++ ds33 ++ ds34 := by
  simp only [
    segsR1bAll, SegChunks.allChunks_append, SegChunks.chunksCode_append, ds21, ds22, ds23, ds24,
    ds25, ds26, ds27, ds28, ds29, ds30, ds31, ds32, ds33, ds34]

private theorem kissatR2_eq :
    chunksCode (SegChunks.allChunks segsR2All) =
      ds37 ++ ds38 ++ ds39 ++ ds40 ++ ds41 ++ ds42 ++ ds43 ++ ds44 ++ ds45 ++ ds46 ++ ds47
      ++ ds48 := by
  simp only [
    segsR2All, SegChunks.allChunks_append, SegChunks.chunksCode_append, ds37, ds38, ds39, ds40,
    ds41, ds42, ds43, ds44, ds45, ds46, ds47, ds48]

private theorem propSearch_eq :
    chunksCode (SegChunks.allChunks [PropSearch.cert]) = ds6 ++ ds7 := by
  have h := List.take_append_drop 4 PropSearch.cert.chunks
  have h1 : SegChunks.allChunks [PropSearch.cert] =
      PropSearch.cert.chunks.take 4 ++ PropSearch.cert.chunks.drop 4 := by
    simpa only [SegChunks.allChunks, List.append_nil] using h.symm
  rw [h1, SegChunks.chunksCode_append]
  rfl

private theorem gates_eq :
    chunksCode (SegChunks.allChunks [Gates.cert]) = ds35 ++ ds36 := by
  have h := List.take_append_drop 6 Gates.cert.chunks
  have h1 : SegChunks.allChunks [Gates.cert] =
      Gates.cert.chunks.take 6 ++ Gates.cert.chunks.drop 6 := by
    simpa only [SegChunks.allChunks, List.append_nil] using h.symm
  rw [h1, SegChunks.chunksCode_append]
  rfl

private theorem bbSegs_eq :
    LeanQbe.T.Examples.Bitblast.Build.Amd64.Core.allSegs =
      segsBb_0 ++ segsBb_1 ++ segsBb_2 := rfl

private theorem bb_eq :
    chunksCode (SegChunks.allChunks (segsBb_0 ++ segsBb_1 ++ segsBb_2)) =
      ds49 ++ ds50 ++ ds51 := by
  simp only [
    SegChunks.allChunks_append, SegChunks.chunksCode_append, ds49, ds50, ds51]

private theorem cecChunks_eq :
    LeanQbe.T.Examples.Cec.Build.Amd64.Core.cecCoreLC.chunks =
      LeanQbe.T.Examples.Cec.Build.Amd64.Core.cert.chunks.take 20 ++
      LeanQbe.T.Examples.Cec.Build.Amd64.Core.cert.chunks.drop 20 := by
  change SegChunks.allChunks [LeanQbe.T.Examples.Cec.Build.Amd64.Core.cert] = _
  simp only [SegChunks.allChunks, List.append_nil, List.take_append_drop]

theorem cecCode_eq_flatten :
    Linked.cecCert.code =
      [ ds0, ds1, ds2, ds3, ds4, ds5, ds6, ds7, ds8, ds9, ds10, ds11, ds12, ds13, ds14, ds15
      , ds16, ds17, ds18, ds19, ds20, ds21, ds22, ds23, ds24, ds25, ds26, ds27, ds28, ds29, ds30
      , ds31, ds32, ds33, ds34, ds35, ds36, ds37, ds38, ds39, ds40, ds41, ds42, ds43, ds44, ds45
      , ds46, ds47, ds48, ds49, ds50, ds51, ds52, ds53 ].flatten := by
  have hleft : Linked.cecCert.code =
      chunksCode Full.fullCert.chunks ++
      (chunksCode LeanQbe.T.Examples.Bitblast.Build.Amd64.Core.coreLC.chunks ++
      chunksCode LeanQbe.T.Examples.Cec.Build.Amd64.Core.cecCoreLC.chunks) := by
    change chunksCode ((Full.fullCert.chunks ++
      LeanQbe.T.Examples.Bitblast.Build.Amd64.Core.coreLC.chunks) ++
      LeanQbe.T.Examples.Cec.Build.Amd64.Core.cecCoreLC.chunks) = _
    rw [SegChunks.chunksCode_append, SegChunks.chunksCode_append, List.append_assoc]
  have hk : chunksCode Full.fullCert.chunks =
      chunksCode (SegChunks.allChunks segsR0All) ++
      chunksCode (SegChunks.allChunks [PropSearch.cert]) ++
      chunksCode (SegChunks.allChunks segsR1aAll) ++
      chunksCode (SegChunks.allChunks segsR1bAll) ++
      chunksCode (SegChunks.allChunks [Gates.cert]) ++
      chunksCode (SegChunks.allChunks segsR2All) := by
    change chunksCode (SegChunks.allChunks Full.allSegChunks) = _
    rw [kissatSegs_eq]
    simp only [SegChunks.allChunks_append, SegChunks.chunksCode_append]
  rw [hleft, hk, kissatR0_eq, propSearch_eq, kissatR1a_eq, kissatR1b_eq,
    gates_eq, kissatR2_eq]
  have hbb : chunksCode LeanQbe.T.Examples.Bitblast.Build.Amd64.Core.coreLC.chunks =
      ds49 ++ ds50 ++ ds51 := by
    change chunksCode (SegChunks.allChunks
      LeanQbe.T.Examples.Bitblast.Build.Amd64.Core.allSegs) = _
    rw [bbSegs_eq, bb_eq]
  have hcec : chunksCode LeanQbe.T.Examples.Cec.Build.Amd64.Core.cecCoreLC.chunks =
      ds52 ++ ds53 := by
    rw [cecChunks_eq, SegChunks.chunksCode_append]
    rfl
  rw [hbb, hcec]
  simp only [List.flatten_cons, List.flatten_nil, List.append_nil, List.append_assoc]

end LeanQbe.T.Amd64.Examples.NativeCec
