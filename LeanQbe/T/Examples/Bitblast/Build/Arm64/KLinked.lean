/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Arm64.Isa
public import LeanQbe.T.Arm64.TargLemmas
public import LeanQbe.T.MainCertSeg
public import LeanQbe.T.Examples.Kissat.Src.Full
public import LeanQbe.T.Examples.Kissat.Proofs.Full
public import LeanQbe.T.Examples.Kissat.Build.Inl.Full
public import LeanQbe.T.Examples.Kissat.Build.Arm64.Full
public import LeanQbe.T.Examples.Bitblast.Src.Split
public import LeanQbe.T.Examples.Bitblast.FidelityPlanBridge
public import LeanQbe.T.Examples.Bitblast.Build.Arm64.Core
public import LeanQbe.T.Examples.Bitblast.Build.Arm64.KEntry
public import LeanQbe.T.Examples.Bitblast.Build.Arm64.KEmitData
import LeanQbe.T.FlatLemmas
import LeanQbe.T.Examples.Bitblast.Build.CertHelpers
import LeanQbe.T.Examples.Bitblast.Build.Arm64.KHints.S00
import LeanQbe.T.Examples.Bitblast.Build.Arm64.KHints.S01
import LeanQbe.T.Examples.Bitblast.Build.Arm64.KHints.S02
import LeanQbe.T.Examples.Bitblast.Build.Arm64.KHints.S03
import LeanQbe.T.Examples.Bitblast.Build.Arm64.KHints.S04
import LeanQbe.T.Examples.Bitblast.Build.Arm64.KHints.S05
import LeanQbe.T.Examples.Bitblast.Build.Arm64.KHints.S06
import LeanQbe.T.Examples.Bitblast.Build.Arm64.KHints.S07
import LeanQbe.T.Examples.Bitblast.Build.Arm64.KHints.S08
import LeanQbe.T.Examples.Bitblast.Build.Arm64.KHints.S09
import LeanQbe.T.Examples.Bitblast.Build.Arm64.KHints.S10
import LeanQbe.T.Examples.Bitblast.Build.Arm64.KHints.S11
import LeanQbe.T.Examples.Bitblast.Build.Arm64.KHints.S12
import LeanQbe.T.Examples.Bitblast.Build.Arm64.KHints.S13
import LeanQbe.T.Examples.Bitblast.Build.Arm64.KHints.S14
import LeanQbe.T.Examples.Bitblast.Build.Arm64.KHints.S15

/-!
# Zero-Recomp Modular Linked Certificate for `Kissat + Bitblast` (AAPCS64 Arm64)

Assembles `kbCert := (Full.fullCert.append Core.coreLC).append KEntry.kEntryLC` with zero Kissat
recompilation and links it directly to computable `KEmitData.{fns, hints}` (`kb_emit_eq`), closing
`emit_asm` Gap #1.
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Bitblast.Build.Arm64.KLinked

open LeanQbe.T LeanQbe.T.Arm64
open LeanQbe.T.Examples
open LeanQbe.T.Examples.Kissat.Src.Full
open LeanQbe.T.Examples.Kissat.Proofs.Full
open LeanQbe.T.Examples.Kissat.Build.Inl.Full
open LeanQbe.T.Examples.Bitblast.Src.Split
open LeanQbe.T.Examples.Bitblast.FidelityPlanBridge
open LeanQbe.T.Examples.Bitblast.Build.CertHelpers

/-- Intermediate linked module `(kissatModule.inlinePlan fullPlan).fns ++ bbCoreFns`. -/
@[expose] def kbCoreMod : Module :=
  { fns := (kissatModule.inlinePlan fullPlan).fns ++ bbCoreFns,
    externs := [], exits := [] }

/-- Combined Kissat + Bitblast linked module (`bitblastPlanLinkedModOfPkg`). -/
@[expose] def kbMod : Module :=
  bitblastPlanLinkedModOfPkg kissatUnsatPkg fullPlan

theorem h_kbCore_fns :
    kbCoreMod.fns =
      LeanQbe.T.Examples.Kissat.Build.Arm64.Full.inlMod.fns ++ bbCoreModule.fns :=
  rfl

theorem h_kbCore_link :
    checkLinkList armLayout []
      (LeanQbe.T.Examples.Kissat.Build.Arm64.Full.fullCert.chunks ++
        Core.coreLC.chunks) = true := by
  t_kernel_rfl

/-- Intermediate cert linking `Kissat.Build.Arm64.Full` and `Bitblast.Build.Arm64.Core`. -/
@[expose] noncomputable def kbCoreCert :
    LinkedCert armTarget armLayout armLegalTarget armLabelClean kbCoreMod [] [] 0 2048 :=
  LeanQbe.T.Examples.Kissat.Build.Arm64.Full.fullCert.append Core.coreLC
    h_kbCore_fns h_kbCore_link

theorem h_kb_fns :
    kbMod.fns = kbCoreMod.fns ++ bbKEntryModule.fns := by
  change (kissatModule.inlinePlan fullPlan).fns ++ (bbCoreFns ++ [bvSolveBytesFn]) =
    ((kissatModule.inlinePlan fullPlan).fns ++ bbCoreFns) ++ [bvSolveBytesFn]
  exact (List.append_assoc _ _ _).symm

theorem h_kb_link :
    checkLinkList armLayout [] (kbCoreCert.chunks ++ KEntry.kEntryLC.chunks) = true := by
  t_kernel_rfl

/-- Modular linked cert `(Full.fullCert.append coreLC).append kEntryLC` (`maxBound = 2048`). -/
@[expose] noncomputable def kbCert :
    LinkedCert armTarget armLayout armLegalTarget armLabelClean kbMod [] [] 0 2048 :=
  kbCoreCert.append KEntry.kEntryLC h_kb_fns h_kb_link

theorem kb_fns_eq : KEmitData.fns = chunksFns kbCert.chunks := by
  have h0 : KEmitData.fns = kbMod.fns := by
    change ((kissatModule.inlinePlan fullPlan).fns ++ bbCoreFns) ++ [bvSolveBytesFn] =
      (kissatModule.inlinePlan fullPlan).fns ++ (bbCoreFns ++ [bvSolveBytesFn])
    exact List.append_assoc _ _ _
  rw [h0]
  exact kbCert.fns_eq

theorem kb_bound_le : kbCert.bound "bv_solve_bytes" ≤ 2048 :=
  kbCert.bound_le_max "bv_solve_bytes"

theorem h_kissat_hints :
    KEmitData.kissatHints =
      chunksHints LeanQbe.T.Examples.Kissat.Build.Arm64.Full.fullCert.chunks := by
  have hlhs :
      KEmitData.kissatHints =
        KHints.S00.lhs ++ (KHints.S01.lhs ++ (KHints.S02.lhs ++
          ((KHints.S03.lhs ++ (KHints.S04.lhs ++ KHints.S05.lhs)) ++
            (LeanQbe.T.Examples.Kissat.Build.Oracle.Arm64.Kitten.hints ++
              ((KHints.S07.lhs ++ (KHints.S08.lhs ++ KHints.S09.lhs)) ++
                (KHints.S10.lhs ++
                  ((KHints.S11.lhs ++ KHints.S12.lhs) ++
                    (KHints.S13.lhs ++ KHints.S14.lhs)))))))) := by
    simp only [KEmitData.kissatHints, KHints.S00.lhs, KHints.S01.lhs, KHints.S02.lhs,
      KHints.S09.lhs, KHints.S10.lhs, KHints.S13.lhs, KHints.S14.lhs]
    have hc :
        LeanQbe.T.Examples.Kissat.Build.Oracle.Arm64.Congruence.hints =
          KHints.S03.lhs ++ (KHints.S04.lhs ++ KHints.S05.lhs) := rfl
    have hs :
        LeanQbe.T.Examples.Kissat.Build.Oracle.Arm64.Sweep.hints =
          KHints.S07.lhs ++ (KHints.S08.lhs ++ KHints.S09.swLhs) := rfl
    have hf :
        LeanQbe.T.Examples.Kissat.Build.Oracle.Arm64.Forward.hints =
          KHints.S09.fwLhs ++ KHints.S10.fwLhs := rfl
    have hd :
        LeanQbe.T.Examples.Kissat.Build.Oracle.Arm64.Definition.hints =
          KHints.S11.lhs ++ KHints.S12.lhs := rfl
    rw [hc, hs, hf, hd]
    simp only [List.append_assoc]
  rw [hlhs]
  change _ =
    chunksHints (SegChunks.allChunks
(        [Kissat.Build.Arm64.Float64.cert, Kissat.Build.Arm64.Dimacs.cert,
          Kissat.Build.Arm64.Limits.cert, Kissat.Build.Arm64.Arena.cert,
          Kissat.Build.Arm64.Watch.cert, Kissat.Build.Arm64.Heap.cert,
          Kissat.Build.Arm64.Backtrack.cert, Kissat.Build.Arm64.Clause.cert,
          Kissat.Build.Arm64.Tiers.cert, Kissat.Build.Arm64.Bump.cert,
          Kissat.Build.Arm64.Internal.cert, Kissat.Build.Arm64.PropSearch.cert,
          Kissat.Build.Arm64.Parse.cert, Kissat.Build.Arm64.Collect.cert,
          Kissat.Build.Arm64.Compact.cert, Kissat.Build.Arm64.Reduce.cert] ++
(        [Kissat.Build.Arm64.Deduce.cert.part0,
          Kissat.Build.Arm64.Deduce.KissatDeduceFirstUipClause.cert,
          Kissat.Build.Arm64.Minimize.cert, Kissat.Build.Arm64.Learn.cert,
          Kissat.Build.Arm64.Analyze.cert, Kissat.Build.Arm64.Decide.cert,
          Kissat.Build.Arm64.Restart.cert, Kissat.Build.Arm64.Extend.cert,
          Kissat.Build.Arm64.Lucky.cert] ++
(        [Kissat.Build.Arm64.Vivify.cert.part0,
          Kissat.Build.Arm64.Vivify.KissatVivifySimplify.cert,
          Kissat.Build.Arm64.Vivify.KissatVivifyCommit.cert,
          Kissat.Build.Arm64.Vivify.cert.part1,
          Kissat.Build.Arm64.Vivify.KissatVivifyDeduce.cert,
          Kissat.Build.Arm64.Vivify.cert.part2,
          Kissat.Build.Arm64.Vivify.KissatVivifyInstantiate.cert,
          Kissat.Build.Arm64.Vivify.KissatVivifyFinish.cert,
          Kissat.Build.Arm64.Vivify.cert.part3,
          Kissat.Build.Arm64.Vivify.KissatVivifyClause.cert,
          Kissat.Build.Arm64.Vivify.cert.part4,
          Kissat.Build.Arm64.Vivify.KissatVivifySortSift.cert,
          Kissat.Build.Arm64.Vivify.cert.part5,
          Kissat.Build.Arm64.Vivify.KissatVivifyTier.cert,
          Kissat.Build.Arm64.Vivify.cert.part6, Kissat.Build.Arm64.Backbone.cert,
          Kissat.Build.Arm64.Transitive.cert, Kissat.Build.Arm64.Substitute.cert,
          Kissat.Build.Arm64.Dense.cert] ++
((        [Kissat.Build.Arm64.Congruence.cert.part0,
          Kissat.Build.Arm64.Congruence.KissatCongruenceEquivFold.cert,
          Kissat.Build.Arm64.Congruence.cert.part1,
          Kissat.Build.Arm64.Congruence.KissatCongruenceHasClauseK.cert,
          Kissat.Build.Arm64.Congruence.cert.part2,
          Kissat.Build.Arm64.Congruence.KissatCongruenceExtractXorK.cert,
          Kissat.Build.Arm64.Congruence.cert.part3,
          Kissat.Build.Arm64.Congruence.KissatCongruenceExtractBinaries.cert] ++
(        [Kissat.Build.Arm64.Congruence.KissatCongruenceFindUnitsEquivs.cert,
          Kissat.Build.Arm64.Congruence.KissatCongruenceExtractAndClause.cert,
          Kissat.Build.Arm64.Congruence.KissatCongruenceExtractGates.cert,
          Kissat.Build.Arm64.Congruence.cert.part4,
          Kissat.Build.Arm64.Congruence.KissatCongruenceEvalGate.cert,
          Kissat.Build.Arm64.Congruence.KissatCongruenceWorklist.cert,
          Kissat.Build.Arm64.Congruence.cert.part5] ++
        [Kissat.Build.Arm64.Congruence.KissatCongruenceForwardSubsume.cert,
          Kissat.Build.Arm64.Congruence.cert.part6,
          Kissat.Build.Arm64.Congruence.KissatCongruenceCopyCondbin.cert,
          Kissat.Build.Arm64.Congruence.KissatCongruenceExtractCondeq.cert,
          Kissat.Build.Arm64.Congruence.cert.part7,
          Kissat.Build.Arm64.Congruence.KissatCongruenceExtractItes.cert,
          Kissat.Build.Arm64.Congruence.KissatCongruence.cert])) ++
(        [Kissat.Build.Arm64.Kitten.cert.part0, Kissat.Build.Arm64.Kitten.KittenInit.cert,
          Kissat.Build.Arm64.Kitten.cert.part1,
          Kissat.Build.Arm64.Kitten.KittenAnalyze.cert,
          Kissat.Build.Arm64.Kitten.KittenSolve.cert,
          Kissat.Build.Arm64.Kitten.cert.part2] ++
((        [Kissat.Build.Arm64.Sweep.KissatSweepAddCone.cert,
          Kissat.Build.Arm64.Sweep.cert.part0] ++
(        [Kissat.Build.Arm64.Sweep.KissatSweepBackboneUnits.cert,
          Kissat.Build.Arm64.Sweep.KissatSweepEquivalenceClasses.cert,
          Kissat.Build.Arm64.Sweep.KissatSweepSubstituteArena.cert,
          Kissat.Build.Arm64.Sweep.cert.part1] ++
        [Kissat.Build.Arm64.Sweep.KissatSweepVariable.cert, Kissat.Build.Arm64.Sweep.cert.part2,
          Kissat.Build.Arm64.Sweep.KissatSweepCollectCandidates.cert,
          Kissat.Build.Arm64.Sweep.KissatSweepVariables.cert,
          Kissat.Build.Arm64.Sweep.cert.part3, Kissat.Build.Arm64.Forward.cert.part0,
          Kissat.Build.Arm64.Forward.KissatForwardDenseRoundtrip.cert,
          Kissat.Build.Arm64.Forward.cert.part1])) ++
(        [Kissat.Build.Arm64.Forward.KissatForwardCheckClause.cert,
          Kissat.Build.Arm64.Forward.cert.part2,
          Kissat.Build.Arm64.Forward.KissatForwardSubsumeDuringElimination.cert,
          Kissat.Build.Arm64.Gates.cert] ++
((        [Kissat.Build.Arm64.Definition.cert.part0,
          Kissat.Build.Arm64.Definition.KissatDefKittenAnalyzeFallback.cert,
          Kissat.Build.Arm64.Definition.KissatDefKittenSolveFallback.cert,
          Kissat.Build.Arm64.Definition.KissatDefKittenCoreFallback.cert,
          Kissat.Build.Arm64.Definition.KissatDefCertifyUnit.cert,
          Kissat.Build.Arm64.Definition.KissatFindDefinitionFallback.cert] ++
        [Kissat.Build.Arm64.Definition.cert.part1,
          Kissat.Build.Arm64.Definition.KissatDefKittenAnalyze.cert,
          Kissat.Build.Arm64.Definition.KissatDefKittenSolve.cert,
          Kissat.Build.Arm64.Definition.KissatDefKittenCore.cert,
          Kissat.Build.Arm64.Definition.KissatDefKittenExtractAndSolve.cert,
          Kissat.Build.Arm64.Definition.cert.part2]) ++
(        [Kissat.Build.Arm64.Eliminate.cert.part0,
          Kissat.Build.Arm64.Eliminate.KissatEliminateVariable.cert,
          Kissat.Build.Arm64.Eliminate.cert.part1, Kissat.Build.Arm64.Factor.cert.part0,
          Kissat.Build.Arm64.Factor.KissatFactorConnectClauses.cert,
          Kissat.Build.Arm64.Factor.cert.part1,
          Kissat.Build.Arm64.Factor.KissatFactorCommit.cert,
          Kissat.Build.Arm64.Factor.cert.part2] ++
        [Kissat.Build.Arm64.Reorder.cert.part0,
          Kissat.Build.Arm64.Reorder.KissatReorderImpl.cert,
          Kissat.Build.Arm64.Reorder.cert.part1, Kissat.Build.Arm64.Probe.cert.part0,
          Kissat.Build.Arm64.Probe.KissatProbe.cert, Kissat.Build.Arm64.Walk.cert.part0,
          Kissat.Build.Arm64.Walk.KissatWalkPickLiteral.cert,
          Kissat.Build.Arm64.Walk.cert.part1, Kissat.Build.Arm64.Search.cert]))))))))))
  refine hints_append_allChunks (T := armTarget) ?_ ?_
  · exact KHints.S00.hints_eq
  refine hints_append_allChunks (T := armTarget) ?_ ?_
  · exact KHints.S01.hints_eq
  refine hints_append_allChunks (T := armTarget) ?_ ?_
  · exact KHints.S02.hints_eq
  refine hints_append_allChunks (T := armTarget) ?_ ?_
  · refine hints_append_allChunks (T := armTarget) ?_ ?_
    · exact KHints.S03.s03_eq
    refine hints_append_allChunks (T := armTarget) ?_ ?_
    · exact KHints.S04.s04_eq
    · exact KHints.S05.s05_eq
  refine hints_append_allChunks (T := armTarget) ?_ ?_
  · exact KHints.S06.hints_eq
  refine hints_append_allChunks (T := armTarget) ?_ ?_
  · refine hints_append_allChunks (T := armTarget) ?_ ?_
    · exact KHints.S07.s07_eq
    refine hints_append_allChunks (T := armTarget) ?_ ?_
    · exact KHints.S08.s08_eq
    · exact KHints.S09.hints_eq
  refine hints_append_allChunks (T := armTarget) ?_ ?_
  · exact KHints.S10.hints_eq
  refine hints_append_allChunks (T := armTarget) ?_ ?_
  · refine hints_append_allChunks (T := armTarget) ?_ ?_
    · exact KHints.S11.s11_eq
    · exact KHints.S12.s12_eq
  refine hints_append_allChunks (T := armTarget) ?_ ?_
  · exact KHints.S13.hints_eq
  exact KHints.S14.hints_eq

theorem kb_hints_eq : KEmitData.hints = chunksHints kbCert.chunks := by
  have h1 :
      KEmitData.hints =
        KEmitData.kissatHints ++
          (LeanQbe.T.Examples.Bitblast.Build.Oracle.Arm64.Core.hints ++
           LeanQbe.T.Examples.Bitblast.Build.Oracle.Arm64.KEntry.hints) := by
    change (KEmitData.kissatHints ++
        LeanQbe.T.Examples.Bitblast.Build.Oracle.Arm64.Core.hints) ++
      LeanQbe.T.Examples.Bitblast.Build.Oracle.Arm64.KEntry.hints = _
    exact List.append_assoc _ _ _
  have h2 : kbCert.chunks = kbCoreCert.chunks ++ KEntry.kEntryLC.chunks := rfl
  have h3 :
      kbCoreCert.chunks =
        LeanQbe.T.Examples.Kissat.Build.Arm64.Full.fullCert.chunks ++ Core.coreLC.chunks := rfl
  rw [h1, h2, h3, chunksHints_append, chunksHints_append, List.append_assoc, h_kissat_hints]
  have htail :
      LeanQbe.T.Examples.Bitblast.Build.Oracle.Arm64.Core.hints ++
          LeanQbe.T.Examples.Bitblast.Build.Oracle.Arm64.KEntry.hints =
        chunksHints Core.coreLC.chunks ++ chunksHints KEntry.kEntryLC.chunks := by
    rw [KHints.S15.core_hints_eq, KHints.S15.kEntry_hints_eq]
    rfl
  rw [htail]

/-- Kernel-proven bridge connecting `KEmitData.{fns, hints}` directly to `kbCert`. -/
theorem kb_emit_eq :
    compileModule armIsa armLegalTarget armTarget.frame.raBytes [] [] 0
        KEmitData.fns KEmitData.hints =
      Except.ok (kbCert.code, kbCert.bounds) := by
  rw [kb_fns_eq, kb_hints_eq]
  exact kbCert.compiled.compileModule_eq

end LeanQbe.T.Examples.Bitblast.Build.Arm64.KLinked
