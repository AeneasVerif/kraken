/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Cec.Build.Amd64.Linked

/-!
# Sharded Amd64 Program Slices for `NativeCec`
(`LeanQbe.T.Amd64.Examples.NativeCec.Chunks`)

Partitions `Cec.Build.Amd64.Linked.cecCert.code` (`556` functions) into `54`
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

@[expose] noncomputable def segsK_0 : List (SegChunks x64Target x64LegalTarget [] 0 2048) :=
  [ Float64.cert, Dimacs.cert ]
@[expose] noncomputable def segsK_1 : List (SegChunks x64Target x64LegalTarget [] 0 2048) :=
  [ Limits.cert, Arena.cert ]
@[expose] noncomputable def segsK_2 : List (SegChunks x64Target x64LegalTarget [] 0 2048) :=
  [ Watch.cert, Heap.cert ]
@[expose] noncomputable def segsK_3 : List (SegChunks x64Target x64LegalTarget [] 0 2048) :=
  [ Backtrack.cert, Clause.cert ]
@[expose] noncomputable def segsK_4 : List (SegChunks x64Target x64LegalTarget [] 0 2048) :=
  [ Tiers.cert, Bump.cert ]
@[expose] noncomputable def segsK_5 : List (SegChunks x64Target x64LegalTarget [] 0 2048) :=
  [ Internal.cert ]
@[expose] noncomputable def segsK_7_1 : List (SegChunks x64Target x64LegalTarget [] 0 2048) :=
  [ Parse.cert ]
@[expose] noncomputable def segsK_11_1 : List (SegChunks x64Target x64LegalTarget [] 0 2048) :=
  [ Deduce.cert.part0 ]
@[expose] noncomputable def segsK_12_0 : List (SegChunks x64Target x64LegalTarget [] 0 2048) :=
  [ Deduce.KissatDeduceFirstUipClause.cert ]
@[expose] noncomputable def segsK_13_1 : List (SegChunks x64Target x64LegalTarget [] 0 2048) :=
  [ Learn.cert ]
@[expose] noncomputable def segsK_14 : List (SegChunks x64Target x64LegalTarget [] 0 2048) :=
  [ Analyze.cert, Decide.cert ]
@[expose] noncomputable def segsK_15 : List (SegChunks x64Target x64LegalTarget [] 0 2048) :=
  [ Restart.cert, Extend.cert ]
@[expose] noncomputable def segsK_16 : List (SegChunks x64Target x64LegalTarget [] 0 2048) :=
  [ Lucky.cert, Vivify.cert.part0, Vivify.KissatVivifyCommit.cert, Vivify.cert.part1 ]
@[expose] noncomputable def segsK_17 : List (SegChunks x64Target x64LegalTarget [] 0 2048) :=
  [ Vivify.KissatVivifyDeduce.cert, Vivify.cert.part2, Vivify.KissatVivifyInstantiate.cert,
  Vivify.KissatVivifyFinish.cert, Vivify.cert.part3 ]
@[expose] noncomputable def segsK_18 : List (SegChunks x64Target x64LegalTarget [] 0 2048) :=
  [ Vivify.KissatVivifyClause.cert, Vivify.cert.part4, Vivify.KissatVivifyCollect.cert,
  Vivify.KissatVivifySortSift.cert, Vivify.cert.part5 ]
@[expose] noncomputable def segsK_19 : List (SegChunks x64Target x64LegalTarget [] 0 2048) :=
  [ Backbone.cert, Transitive.cert ]
@[expose] noncomputable def segsK_20 : List (SegChunks x64Target x64LegalTarget [] 0 2048) :=
  [ Substitute.cert ]
@[expose] noncomputable def segsK_21 : List (SegChunks x64Target x64LegalTarget [] 0 2048) :=
  [ Dense.cert, Congruence.cert.part0, Congruence.KissatCongruenceUnitFold.cert,
  Congruence.cert.part1, Congruence.KissatCongruenceEquivFold.cert ]
@[expose] noncomputable def segsK_22 : List (SegChunks x64Target x64LegalTarget [] 0 2048) :=
  [ Congruence.cert.part2, Congruence.KissatCongruenceExtractXorK.cert, Congruence.cert.part3,
  Congruence.KissatCongruenceSortLexPairs.cert, Congruence.KissatCongruenceExtractBinaries.cert ]
@[expose] noncomputable def segsK_23 : List (SegChunks x64Target x64LegalTarget [] 0 2048) :=
  [ Congruence.KissatCongruenceFindUnitsEquivs.cert,
  Congruence.KissatCongruenceExtractAndClause.cert, Congruence.KissatCongruenceExtractGates.cert,
  Congruence.KissatCongruenceMatchAnd.cert ]
@[expose] noncomputable def segsK_24 : List (SegChunks x64Target x64LegalTarget [] 0 2048) :=
  [ Congruence.KissatCongruenceMatchXor.cert, Congruence.cert.part4,
  Congruence.KissatCongruenceEvalGate.cert, Congruence.KissatCongruenceWorklistExtract.cert ]
@[expose] noncomputable def segsK_25 : List (SegChunks x64Target x64LegalTarget [] 0 2048) :=
  [ Congruence.KissatCongruenceWorklistMerge.cert, Congruence.cert.part5 ]
@[expose] noncomputable def segsK_26 : List (SegChunks x64Target x64LegalTarget [] 0 2048) :=
  [ Congruence.KissatCongruenceForwardSubsume.cert, Congruence.cert.part6,
  Congruence.KissatCongruenceCopyCondbin.cert ]
@[expose] noncomputable def segsK_27 : List (SegChunks x64Target x64LegalTarget [] 0 2048) :=
  [ Congruence.KissatCongruenceExtractCondeq.cert, Congruence.cert.part7,
  Congruence.KissatCongruenceExtractItes.cert, Congruence.cert.part8,
  Congruence.KissatCongRestoreBins.cert ]
@[expose] noncomputable def segsK_28 : List (SegChunks x64Target x64LegalTarget [] 0 2048) :=
  [ Congruence.KissatCongruence.cert, Kitten.cert.part0, Kitten.KittenInit.cert ]
@[expose] noncomputable def segsK_29 : List (SegChunks x64Target x64LegalTarget [] 0 2048) :=
  [ Kitten.cert.part1, Kitten.KittenAnalyze.cert, Kitten.cert.part2,
  Kitten.KittenComputeFailingCid.cert, Kitten.cert.part3 ]
@[expose] noncomputable def segsK_30 : List (SegChunks x64Target x64LegalTarget [] 0 2048) :=
  [ Kitten.KittenSolve.cert, Kitten.cert.part4, Sweep.cert.part0, Sweep.KissatSweepAddCone.cert ]
@[expose] noncomputable def segsK_31 : List (SegChunks x64Target x64LegalTarget [] 0 2048) :=
  [ Sweep.cert.part1, Sweep.KissatSweepSubstituteArena.cert ]
@[expose] noncomputable def segsK_32 : List (SegChunks x64Target x64LegalTarget [] 0 2048) :=
  [ Sweep.KissatSweepSubstituteLiteral.cert, Sweep.KissatSweepEquivalenceClasses.cert,
  Sweep.KissatSweepVariable.cert, Sweep.cert.part2, Sweep.KissatSweepCollectCandidates.cert ]
@[expose] noncomputable def segsK_33 : List (SegChunks x64Target x64LegalTarget [] 0 2048) :=
  [ Sweep.KissatSweepVariables.cert, Sweep.cert.part3, Forward.cert.part0,
  Forward.KissatForwardDenseRoundtrip.cert, Forward.cert.part1 ]
@[expose] noncomputable def segsK_34 : List (SegChunks x64Target x64LegalTarget [] 0 2048) :=
  [ Forward.KissatForwardCheckClause.cert, Forward.cert.part2,
  Forward.KissatForwardCollectAndSort.cert, Forward.cert.part3 ]
@[expose] noncomputable def segsK_36_1 : List (SegChunks x64Target x64LegalTarget [] 0 2048) :=
  [ Definition.cert.part0, Definition.KissatDefKittenAnalyzeFallback.cert ]
@[expose] noncomputable def segsK_37 : List (SegChunks x64Target x64LegalTarget [] 0 2048) :=
  [ Definition.cert.part1, Definition.KissatDefKittenCoreFallback.cert,
  Definition.KissatDefCertifyUnit.cert, Definition.KissatFindDefinitionFallback.cert ]
@[expose] noncomputable def segsK_38 : List (SegChunks x64Target x64LegalTarget [] 0 2048) :=
  [ Definition.cert.part2, Definition.KissatDefKittenPropagate.cert, Definition.cert.part3,
  Definition.KissatDefKittenAnalyze.cert, Definition.KissatDefKittenSolve.cert ]
@[expose] noncomputable def segsK_39 : List (SegChunks x64Target x64LegalTarget [] 0 2048) :=
  [ Definition.KissatDefKittenCore.cert, Definition.cert.part4,
  Definition.KissatDefKittenShrinkAndShuffle.cert, Definition.KissatDefKittenExtractAndSolve.cert,
  Definition.cert.part5 ]
@[expose] noncomputable def segsK_40 : List (SegChunks x64Target x64LegalTarget [] 0 2048) :=
  [ Eliminate.cert.part0 ]
@[expose] noncomputable def segsK_41 : List (SegChunks x64Target x64LegalTarget [] 0 2048) :=
  [ Eliminate.KissatEliminateVariable.cert, Eliminate.cert.part1 ]
@[expose] noncomputable def segsK_42 : List (SegChunks x64Target x64LegalTarget [] 0 2048) :=
  [ Factor.cert.part0, Factor.KissatFactorConnectClauses.cert, Factor.cert.part1 ]
@[expose] noncomputable def segsK_43 : List (SegChunks x64Target x64LegalTarget [] 0 2048) :=
  [ Factor.KissatFactorCommit.cert ]
@[expose] noncomputable def segsK_44 : List (SegChunks x64Target x64LegalTarget [] 0 2048) :=
  [ Factor.cert.part2, Reorder.cert.part0 ]
@[expose] noncomputable def segsK_45 : List (SegChunks x64Target x64LegalTarget [] 0 2048) :=
  [ Reorder.KissatReorderImpl.cert, Reorder.cert.part1, Probe.cert.part0 ]
@[expose] noncomputable def segsK_46_0 : List (SegChunks x64Target x64LegalTarget [] 0 2048) :=
  [ Probe.KissatProbe.cert ]
@[expose] noncomputable def segsK_47_1 : List (SegChunks x64Target x64LegalTarget [] 0 2048) :=
  [ Walk.KissatWalkPickLiteral.cert ]
@[expose] noncomputable def segsK_48 : List (SegChunks x64Target x64LegalTarget [] 0 2048) :=
  [ Walk.cert.part1, Search.cert ]

@[expose] noncomputable def segsBb_0 : List (SegChunks x64Target x64LegalTarget [] 0 2048) :=
  [ Core.S0.cert, Core.S1.cert, Core.S2.cert ]
@[expose] noncomputable def segsBb_1 : List (SegChunks x64Target x64LegalTarget [] 0 2048) :=
  [ Core.S3.cert, Core.S4.cert ]
@[expose] noncomputable def segsBb_2 : List (SegChunks x64Target x64LegalTarget [] 0 2048) :=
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
  chunksCode (PropSearch.cert.chunks.take 5)
@[expose] noncomputable def ds7 : _root_.Program :=
  chunksCode (PropSearch.cert.chunks.drop 5 ++ SegChunks.allChunks segsK_7_1)
@[expose] noncomputable def ds8 : _root_.Program :=
  chunksCode (Collect.cert.chunks.take 13)
@[expose] noncomputable def ds9 : _root_.Program :=
  chunksCode (Collect.cert.chunks.drop 13 ++ Compact.cert.chunks.take 6)
@[expose] noncomputable def ds10 : _root_.Program :=
  chunksCode (Compact.cert.chunks.drop 6 ++ Reduce.cert.chunks.take 3)
@[expose] noncomputable def ds11 : _root_.Program :=
  chunksCode (Reduce.cert.chunks.drop 3 ++ SegChunks.allChunks segsK_11_1)
@[expose] noncomputable def ds12 : _root_.Program :=
  chunksCode (SegChunks.allChunks segsK_12_0 ++ Minimize.cert.chunks.take 5)
@[expose] noncomputable def ds13 : _root_.Program :=
  chunksCode (Minimize.cert.chunks.drop 5 ++ SegChunks.allChunks segsK_13_1)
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
  chunksCode (Gates.cert.chunks.take 14)
@[expose] noncomputable def ds36 : _root_.Program :=
  chunksCode (Gates.cert.chunks.drop 14 ++ SegChunks.allChunks segsK_36_1)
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
  chunksCode (SegChunks.allChunks segsK_46_0 ++ Walk.cert.part0.chunks.take 6)
@[expose] noncomputable def ds47 : _root_.Program :=
  chunksCode (Walk.cert.part0.chunks.drop 6 ++ SegChunks.allChunks segsK_47_1)
@[expose] noncomputable def ds48 : _root_.Program :=
  chunksCode (SegChunks.allChunks segsK_48)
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

private noncomputable def segsG0 : List (SegChunks x64Target x64LegalTarget [] 0 2048) :=
  segsK_0 ++ segsK_1 ++ segsK_2 ++ segsK_3 ++ segsK_4 ++ segsK_5 ++ [PropSearch.cert] ++
  segsK_7_1 ++ [Collect.cert] ++ [Compact.cert] ++ [Reduce.cert] ++ segsK_11_1
private theorem kissatG0_eq :
    chunksCode (SegChunks.allChunks segsG0) =
      ds0 ++ ds1 ++ ds2 ++ ds3 ++ ds4 ++ ds5 ++ ds6 ++ ds7 ++ ds8 ++ ds9 ++ ds10 ++ ds11 := by
  simp only [segsG0, SegChunks.allChunks_append, SegChunks.allChunks, List.append_nil]
  rw [← List.take_append_drop 5 PropSearch.cert.chunks]
  rw [← List.take_append_drop 13 Collect.cert.chunks]
  rw [← List.take_append_drop 6 Compact.cert.chunks]
  rw [← List.take_append_drop 3 Reduce.cert.chunks]
  simp only [SegChunks.chunksCode_append, List.append_assoc, ds0, ds1, ds2, ds3, ds4, ds5, ds6, ds7,
    ds8, ds9, ds10, ds11]

private noncomputable def segsG1 : List (SegChunks x64Target x64LegalTarget [] 0 2048) :=
  segsK_12_0 ++ [Minimize.cert] ++ segsK_13_1 ++ segsK_14 ++ segsK_15 ++ segsK_16 ++ segsK_17 ++
  segsK_18 ++ segsK_19 ++ segsK_20 ++ segsK_21 ++ segsK_22 ++ segsK_23
private theorem kissatG1_eq :
    chunksCode (SegChunks.allChunks segsG1) =
      ds12 ++ ds13 ++ ds14 ++ ds15 ++ ds16 ++ ds17 ++ ds18 ++ ds19 ++ ds20 ++ ds21 ++ ds22 ++
      ds23 := by
  simp only [segsG1, SegChunks.allChunks_append, SegChunks.allChunks, List.append_nil]
  rw [← List.take_append_drop 5 Minimize.cert.chunks]
  simp only [SegChunks.chunksCode_append, List.append_assoc, ds12, ds13, ds14, ds15, ds16, ds17,
    ds18, ds19, ds20, ds21, ds22, ds23]

private noncomputable def segsG2 : List (SegChunks x64Target x64LegalTarget [] 0 2048) :=
  segsK_24 ++ segsK_25 ++ segsK_26 ++ segsK_27 ++ segsK_28 ++ segsK_29 ++ segsK_30 ++ segsK_31 ++
  segsK_32 ++ segsK_33 ++ segsK_34
private theorem kissatG2_eq :
    chunksCode (SegChunks.allChunks segsG2) =
      ds24 ++ ds25 ++ ds26 ++ ds27 ++ ds28 ++ ds29 ++ ds30 ++ ds31 ++ ds32 ++ ds33 ++ ds34 := by
  simp only [segsG2, SegChunks.allChunks_append]
  simp only [SegChunks.chunksCode_append, List.append_assoc, ds24, ds25, ds26, ds27, ds28, ds29,
    ds30, ds31, ds32, ds33, ds34]

private noncomputable def segsG3 : List (SegChunks x64Target x64LegalTarget [] 0 2048) :=
  [Gates.cert] ++ segsK_36_1 ++ segsK_37 ++ segsK_38 ++ segsK_39 ++ segsK_40 ++ segsK_41 ++
  segsK_42 ++ segsK_43 ++ segsK_44 ++ segsK_45 ++ segsK_46_0 ++ [Walk.cert.part0] ++ segsK_47_1 ++
  segsK_48
private theorem kissatG3_eq :
    chunksCode (SegChunks.allChunks segsG3) =
      ds35 ++ ds36 ++ ds37 ++ ds38 ++ ds39 ++ ds40 ++ ds41 ++ ds42 ++ ds43 ++ ds44 ++ ds45 ++
      ds46 ++ ds47 ++ ds48 := by
  simp only [segsG3, SegChunks.allChunks_append, SegChunks.allChunks, List.append_nil]
  rw [← List.take_append_drop 14 Gates.cert.chunks]
  rw [← List.take_append_drop 6 Walk.cert.part0.chunks]
  simp only [SegChunks.chunksCode_append, List.append_assoc, ds35, ds36, ds37, ds38, ds39, ds40,
    ds41, ds42, ds43, ds44, ds45, ds46, ds47, ds48]

private theorem kissatSegs_eq :
    Full.allSegChunks = segsG0 ++ segsG1 ++ segsG2 ++ segsG3 := by
  simp only [Full.allSegChunks, segsG0, segsG1, segsG2, segsG3, segsK_0, segsK_1, segsK_2, segsK_3,
    segsK_4, segsK_5, segsK_7_1, segsK_11_1, segsK_12_0, segsK_13_1, segsK_14, segsK_15, segsK_16,
    segsK_17, segsK_18, segsK_19, segsK_20, segsK_21, segsK_22, segsK_23, segsK_24, segsK_25,
    segsK_26, segsK_27, segsK_28, segsK_29, segsK_30, segsK_31, segsK_32, segsK_33, segsK_34,
    segsK_36_1, segsK_37, segsK_38, segsK_39, segsK_40, segsK_41, segsK_42, segsK_43, segsK_44,
    segsK_45, segsK_46_0, segsK_47_1, segsK_48, List.cons_append, List.nil_append]

private theorem bbSegs_eq :
    LeanQbe.T.Examples.Bitblast.Build.Amd64.Core.allSegs =
      segsBb_0 ++ segsBb_1 ++ segsBb_2 := rfl

private theorem bb_eq :
    chunksCode (SegChunks.allChunks (segsBb_0 ++ segsBb_1 ++ segsBb_2)) =
      ds49 ++ ds50 ++ ds51 := by
  simp only [SegChunks.allChunks_append, SegChunks.chunksCode_append, ds49, ds50, ds51]

private theorem cecChunks_eq :
    LeanQbe.T.Examples.Cec.Build.Amd64.Core.cecCoreLC.chunks =
      LeanQbe.T.Examples.Cec.Build.Amd64.Core.cert.chunks.take 20 ++
      LeanQbe.T.Examples.Cec.Build.Amd64.Core.cert.chunks.drop 20 := by
  change SegChunks.allChunks [LeanQbe.T.Examples.Cec.Build.Amd64.Core.cert] = _
  simp only [SegChunks.allChunks, List.append_nil, List.take_append_drop]

theorem cecCode_eq_flatten :
    Linked.cecCert.code =
      [ ds0, ds1, ds2, ds3, ds4, ds5, ds6, ds7, ds8, ds9, ds10, ds11, ds12, ds13, ds14, ds15, ds16,
      ds17, ds18, ds19, ds20, ds21, ds22, ds23, ds24, ds25, ds26, ds27, ds28, ds29, ds30, ds31,
      ds32, ds33, ds34, ds35, ds36, ds37, ds38, ds39, ds40, ds41, ds42, ds43, ds44, ds45, ds46,
      ds47, ds48, ds49, ds50, ds51, ds52, ds53 ].flatten := by
  have hleft : Linked.cecCert.code =
      chunksCode Full.fullCert.chunks ++
      (chunksCode LeanQbe.T.Examples.Bitblast.Build.Amd64.Core.coreLC.chunks ++
      chunksCode LeanQbe.T.Examples.Cec.Build.Amd64.Core.cecCoreLC.chunks) := by
    change chunksCode ((Full.fullCert.chunks ++
      LeanQbe.T.Examples.Bitblast.Build.Amd64.Core.coreLC.chunks) ++
      LeanQbe.T.Examples.Cec.Build.Amd64.Core.cecCoreLC.chunks) = _
    rw [SegChunks.chunksCode_append, SegChunks.chunksCode_append, List.append_assoc]
  have hk : chunksCode Full.fullCert.chunks =
      chunksCode (SegChunks.allChunks segsG0) ++
      chunksCode (SegChunks.allChunks segsG1) ++
      chunksCode (SegChunks.allChunks segsG2) ++
      chunksCode (SegChunks.allChunks segsG3) := by
    change chunksCode (SegChunks.allChunks Full.allSegChunks) = _
    rw [kissatSegs_eq]
    simp only [SegChunks.allChunks_append, SegChunks.chunksCode_append, List.append_assoc]
  rw [hleft, hk, kissatG0_eq, kissatG1_eq, kissatG2_eq, kissatG3_eq]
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
