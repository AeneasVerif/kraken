/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Amd64.AsmV2.ElfLower
public import LeanQbe.T.Amd64.AsmV2.ElfLowerSound
public import LeanQbe.T.Examples.Kissat.Build.Amd64.FEmitData
public import LeanQbe.T.Examples.Kissat.Build.Amd64.Full
import LeanQbe.T.Amd64.KissatFidelityObjS0
import LeanQbe.T.Amd64.KissatFidelityObjS1
import LeanQbe.T.Amd64.KissatFidelityObjS2
import LeanQbe.T.Amd64.KissatFidelityObjS3
import LeanQbe.T.Amd64.KissatFidelityObjS4
import LeanQbe.T.Amd64.KissatFidelityObjS5
import LeanQbe.T.Amd64.KissatFidelityObjS6
import LeanQbe.T.Amd64.KissatFidelityObjS7

/-!
# Certified `.o` Byte Provenance for Kissat `fullCert` on SysV x86-64 (`KissatFidelityObj`)

1. `fid_x64_emit_eq`: kernel `compileModule` equality linking computable
   `FEmitData.{fns, hints}` (used by `bench/kissat/build_solver.sh --emit obj-certified`) to
   `(Full.fullCert.code, Full.fullCert.bounds)` (`454` fns, `0` `Proofs.*` imports).
2. `fid_x64_obj_sound`: closed-module (`loopAlign = false`, `relocs = []`) instantiation of
   `AsmV2.lowerDirectives_closed_sound` on `Full.fullCert.code`: the emitted `.text` bytes are
   exactly `assembleX64With rc fullCert.code` and refine the directive program
   (`CodeBlobRefinesProg XedKrakenDecodeRel`).
3. `fid_x64_obj_sound_aligned`: closed-module (`loopAlign = true`, `relocs = []`) instantiation of
   `AsmV2.lowerDirectives_closed_sound_aligned` on `Full.fullCert.code`: exposes `DirsNopPadded`
   and full `CodeBlobRefinesProg XedKrakenDecodeRel` refinement for the loop-aligned `.text` bytes.
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Amd64.KissatFidelityObj

open LeanQbe.T LeanQbe.T.Asm LeanQbe.T.Amd64 LeanQbe.T.Amd64.AsmV2
open LeanQbe.T.Examples.Kissat.Build
open LeanQbe.T.Examples.Kissat.Build.Amd64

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
theorem fid_x64_hints_eq : FEmitData.hints = chunksHints Full.fullCert.chunks := by
  change FEmitData.hints = chunksHints (SegChunks.allChunks Full.allSegChunks)
  unfold FEmitData.hints Full.allSegChunks
  simp only [List.append_assoc]
  refine hints_cons_eq (T := x64Target) ?_ ?_
  · exact KissatFidelityObjS0.h_sub_Float64
  refine hints_cons_eq (T := x64Target) ?_ ?_
  · exact KissatFidelityObjS0.h_sub_Dimacs
  refine hints_cons_eq (T := x64Target) ?_ ?_
  · exact KissatFidelityObjS0.h_sub_Limits
  refine hints_cons_eq (T := x64Target) ?_ ?_
  · exact KissatFidelityObjS0.h_sub_Arena
  refine hints_cons_eq (T := x64Target) ?_ ?_
  · exact KissatFidelityObjS0.h_sub_Watch
  refine hints_cons_eq (T := x64Target) ?_ ?_
  · exact KissatFidelityObjS0.h_sub_Heap
  refine hints_cons_eq (T := x64Target) ?_ ?_
  · exact KissatFidelityObjS0.h_sub_Backtrack
  refine hints_cons_eq (T := x64Target) ?_ ?_
  · exact KissatFidelityObjS0.h_sub_Clause
  refine hints_cons_eq (T := x64Target) ?_ ?_
  · exact KissatFidelityObjS0.h_sub_Tiers
  refine hints_cons_eq (T := x64Target) ?_ ?_
  · exact KissatFidelityObjS0.h_sub_Bump
  refine hints_cons_eq (T := x64Target) ?_ ?_
  · exact KissatFidelityObjS0.h_sub_Internal
  refine hints_cons_eq (T := x64Target) ?_ ?_
  · exact KissatFidelityObjS0.h_sub_PropSearch
  refine hints_cons_eq (T := x64Target) ?_ ?_
  · exact KissatFidelityObjS0.h_sub_Parse
  refine hints_cons_eq (T := x64Target) ?_ ?_
  · exact KissatFidelityObjS1.h_sub_Collect
  refine hints_cons_eq (T := x64Target) ?_ ?_
  · exact KissatFidelityObjS1.h_sub_Compact
  refine hints_cons_eq (T := x64Target) ?_ ?_
  · exact KissatFidelityObjS1.h_sub_Reduce
  refine hints_append_allChunks (T := x64Target)
    (ss₁ :=
      [Amd64.Deduce.cert.part0, Amd64.Deduce.KissatDeduceFirstUipClause.cert])
    KissatFidelityObjS1.h_sub_Deduce ?_
  refine hints_cons_eq (T := x64Target) ?_ ?_
  · exact KissatFidelityObjS1.h_sub_Minimize
  refine hints_cons_eq (T := x64Target) ?_ ?_
  · exact KissatFidelityObjS1.h_sub_Learn
  refine hints_cons_eq (T := x64Target) ?_ ?_
  · exact KissatFidelityObjS1.h_sub_Analyze
  refine hints_cons_eq (T := x64Target) ?_ ?_
  · exact KissatFidelityObjS1.h_sub_Decide
  refine hints_cons_eq (T := x64Target) ?_ ?_
  · exact KissatFidelityObjS1.h_sub_Restart
  refine hints_cons_eq (T := x64Target) ?_ ?_
  · exact KissatFidelityObjS1.h_sub_Extend
  refine hints_cons_eq (T := x64Target) ?_ ?_
  · exact KissatFidelityObjS1.h_sub_Lucky
  refine hints_append_allChunks (T := x64Target)
    (ss₁ :=
      [Amd64.Vivify.cert.part0, Amd64.Vivify.KissatVivifyCommit.cert,
        Amd64.Vivify.cert.part1, Amd64.Vivify.KissatVivifyDeduce.cert,
        Amd64.Vivify.cert.part2, Amd64.Vivify.KissatVivifyInstantiate.cert,
        Amd64.Vivify.KissatVivifyFinish.cert, Amd64.Vivify.cert.part3,
        Amd64.Vivify.KissatVivifyClause.cert, Amd64.Vivify.cert.part4,
        Amd64.Vivify.KissatVivifyCollect.cert, Amd64.Vivify.KissatVivifySortSift.cert,
        Amd64.Vivify.cert.part5])
    KissatFidelityObjS2.h_sub_Vivify ?_
  refine hints_cons_eq (T := x64Target) ?_ ?_
  · exact KissatFidelityObjS2.h_sub_Backbone
  refine hints_cons_eq (T := x64Target) ?_ ?_
  · exact KissatFidelityObjS2.h_sub_Transitive
  refine hints_cons_eq (T := x64Target) ?_ ?_
  · exact KissatFidelityObjS2.h_sub_Substitute
  refine hints_cons_eq (T := x64Target) ?_ ?_
  · exact KissatFidelityObjS2.h_sub_Dense
  refine hints_append_allChunks (T := x64Target)
    (ss₁ :=
      [Amd64.Congruence.cert.part0, Amd64.Congruence.KissatCongruenceUnitFold.cert,
        Amd64.Congruence.cert.part1, Amd64.Congruence.KissatCongruenceEquivFold.cert,
        Amd64.Congruence.cert.part2, Amd64.Congruence.KissatCongruenceExtractXorK.cert,
        Amd64.Congruence.cert.part3, Amd64.Congruence.KissatCongruenceSortLexPairs.cert,
        Amd64.Congruence.KissatCongruenceExtractBinaries.cert,
        Amd64.Congruence.KissatCongruenceFindUnitsEquivs.cert,
        Amd64.Congruence.KissatCongruenceExtractAndClause.cert,
        Amd64.Congruence.KissatCongruenceExtractGates.cert,
        Amd64.Congruence.KissatCongruenceMatchAnd.cert,
        Amd64.Congruence.KissatCongruenceMatchXor.cert, Amd64.Congruence.cert.part4,
        Amd64.Congruence.KissatCongruenceEvalGate.cert,
        Amd64.Congruence.KissatCongruenceWorklistExtract.cert,
        Amd64.Congruence.KissatCongruenceWorklistMerge.cert, Amd64.Congruence.cert.part5,
        Amd64.Congruence.KissatCongruenceForwardSubsume.cert, Amd64.Congruence.cert.part6,
        Amd64.Congruence.KissatCongruenceCopyCondbin.cert,
        Amd64.Congruence.KissatCongruenceExtractCondeq.cert, Amd64.Congruence.cert.part7,
        Amd64.Congruence.KissatCongruenceExtractItes.cert, Amd64.Congruence.cert.part8,
        Amd64.Congruence.KissatCongRestoreBins.cert, Amd64.Congruence.KissatCongruence.cert])
    KissatFidelityObjS3.h_sub_Congruence ?_
  refine hints_append_allChunks (T := x64Target)
    (ss₁ :=
      [Amd64.Kitten.cert.part0, Amd64.Kitten.KittenInit.cert, Amd64.Kitten.cert.part1,
        Amd64.Kitten.KittenAnalyze.cert, Amd64.Kitten.cert.part2,
        Amd64.Kitten.KittenComputeFailingCid.cert, Amd64.Kitten.cert.part3,
        Amd64.Kitten.KittenSolve.cert, Amd64.Kitten.cert.part4])
    KissatFidelityObjS4.h_sub_Kitten ?_
  refine hints_append_allChunks (T := x64Target)
    (ss₁ :=
      [Amd64.Sweep.cert.part0, Amd64.Sweep.KissatSweepAddCone.cert, Amd64.Sweep.cert.part1,
        Amd64.Sweep.KissatSweepSubstituteArena.cert,
        Amd64.Sweep.KissatSweepSubstituteLiteral.cert,
        Amd64.Sweep.KissatSweepEquivalenceClasses.cert,
        Amd64.Sweep.KissatSweepVariable.cert, Amd64.Sweep.cert.part2,
        Amd64.Sweep.KissatSweepCollectCandidates.cert,
        Amd64.Sweep.KissatSweepVariables.cert, Amd64.Sweep.cert.part3])
    KissatFidelityObjS4.h_sub_Sweep ?_
  refine hints_append_allChunks (T := x64Target)
    (ss₁ :=
      [Amd64.Forward.cert.part0, Amd64.Forward.KissatForwardDenseRoundtrip.cert,
        Amd64.Forward.cert.part1, Amd64.Forward.KissatForwardCheckClause.cert,
        Amd64.Forward.cert.part2, Amd64.Forward.KissatForwardCollectAndSort.cert,
        Amd64.Forward.cert.part3])
    KissatFidelityObjS5.h_sub_Forward ?_
  refine hints_cons_eq (T := x64Target) ?_ ?_
  · exact KissatFidelityObjS5.h_sub_Gates
  refine hints_append_allChunks (T := x64Target)
    (ss₁ :=
      [Amd64.Definition.cert.part0, Amd64.Definition.KissatDefKittenAnalyzeFallback.cert,
        Amd64.Definition.cert.part1, Amd64.Definition.KissatDefKittenCoreFallback.cert,
        Amd64.Definition.KissatDefCertifyUnit.cert,
        Amd64.Definition.KissatFindDefinitionFallback.cert, Amd64.Definition.cert.part2,
        Amd64.Definition.KissatDefKittenPropagate.cert, Amd64.Definition.cert.part3,
        Amd64.Definition.KissatDefKittenAnalyze.cert,
        Amd64.Definition.KissatDefKittenSolve.cert,
        Amd64.Definition.KissatDefKittenCore.cert, Amd64.Definition.cert.part4,
        Amd64.Definition.KissatDefKittenShrinkAndShuffle.cert,
        Amd64.Definition.KissatDefKittenExtractAndSolve.cert, Amd64.Definition.cert.part5])
    KissatFidelityObjS6.h_sub_Definition ?_
  refine hints_append_allChunks (T := x64Target)
    (ss₁ :=
      [Amd64.Eliminate.cert.part0, Amd64.Eliminate.KissatEliminateVariable.cert,
        Amd64.Eliminate.cert.part1])
    KissatFidelityObjS7.h_sub_Eliminate ?_
  refine hints_append_allChunks (T := x64Target)
    (ss₁ :=
      [Amd64.Factor.cert.part0, Amd64.Factor.KissatFactorConnectClauses.cert,
        Amd64.Factor.cert.part1, Amd64.Factor.KissatFactorCommit.cert,
        Amd64.Factor.cert.part2])
    KissatFidelityObjS7.h_sub_Factor ?_
  refine hints_append_allChunks (T := x64Target)
    (ss₁ :=
      [Amd64.Reorder.cert.part0, Amd64.Reorder.KissatReorderImpl.cert,
        Amd64.Reorder.cert.part1])
    KissatFidelityObjS7.h_sub_Reorder ?_
  refine hints_append_allChunks (T := x64Target)
    (ss₁ :=
      [Amd64.Probe.cert.part0, Amd64.Probe.KissatProbe.cert])
    KissatFidelityObjS7.h_sub_Probe ?_
  refine hints_append_allChunks (T := x64Target)
    (ss₁ :=
      [Amd64.Walk.cert.part0, Amd64.Walk.KissatWalkPickLiteral.cert, Amd64.Walk.cert.part1])
    KissatFidelityObjS7.h_sub_Walk ?_
  exact hints_singleton_eq (T := x64Target) KissatFidelityObjS7.h_sub_Search

/-- `FEmitData.fns` is exactly the function list of `Full.fullCert.chunks`. -/
theorem fid_x64_fns_eq : FEmitData.fns = chunksFns Full.fullCert.chunks :=
  Full.fullCert.fns_eq

/-- Kernel-proven bridge connecting `FEmitData.{fns, hints}` directly to `Full.fullCert`. -/
theorem fid_x64_emit_eq :
    compileModule x64Isa x64LegalTarget x64Target.frame.raBytes [] [] 0
        FEmitData.fns FEmitData.hints =
      Except.ok (Full.fullCert.code, Full.fullCert.bounds) := by
  rw [fid_x64_fns_eq, fid_x64_hints_eq]
  exact Full.fullCert.compiled.compileModule_eq

/-- Closed-module (`loopAlign = false`, `relocs = []`) `.text` soundness of
`Full.fullCert.code`. -/
theorem fid_x64_obj_sound (globals : List String) (lm : ElfLoweredModule)
    (h : lowerDirectives globals Full.fullCert.code false true = .ok lm)
    (hno : lm.relocs = []) (baseAddr : Int64) :
    ∃ rc : RelaxChoices,
      assembleX64With rc Full.fullCert.code none = .ok (CodeBlob.mkChecked .x86_64 lm.bytes) ∧
      let blob := CodeBlob.mkChecked .x86_64 lm.bytes
      let layout := mkX64V2Layout rc Full.fullCert.code baseAddr
      let exe := Kraken.Layout.apply layout Full.fullCert.code
      (∃ hsmall : exe.sizeBefore Full.fullCert.code.length < 2 ^ 64,
        @_root_.Host.LabelsUnique (mkX64V2Host Full.fullCert.code layout hsmall)) ∧
      CodeBlobRefinesProg XedKrakenDecodeRel 15 evalWordBytesX64 x64LabelsOf
        Full.fullCert.code layout blob :=
  lowerDirectives_closed_sound globals Full.fullCert.code true lm h hno baseAddr

/-- Closed-module (`loopAlign = true`, `relocs = []`) `.text` soundness of
`Full.fullCert.code`: exposes `DirsNopPadded` and `CodeBlobRefinesProg XedKrakenDecodeRel`. -/
theorem fid_x64_obj_sound_aligned (globals : List String) (lm : ElfLoweredModule)
    (h : lowerDirectives globals Full.fullCert.code true true = .ok lm)
    (hno : lm.relocs = []) (baseAddr : Int64) :
    ∃ (rc : RelaxChoices) (dirsAligned : List _root_.Directive),
      DirsNopPadded Full.fullCert.code dirsAligned ∧
      assembleX64With rc dirsAligned none = .ok (CodeBlob.mkChecked .x86_64 lm.bytes) ∧
      let blob := CodeBlob.mkChecked .x86_64 lm.bytes
      let layout := mkX64V2Layout rc dirsAligned baseAddr
      let exe := Kraken.Layout.apply layout dirsAligned
      (∃ hsmall : exe.sizeBefore dirsAligned.length < 2 ^ 64,
        @_root_.Host.LabelsUnique (mkX64V2Host dirsAligned layout hsmall)) ∧
      CodeBlobRefinesProg XedKrakenDecodeRel 15 evalWordBytesX64 x64LabelsOf
        dirsAligned layout blob :=
  lowerDirectives_closed_sound_aligned globals Full.fullCert.code true lm h hno baseAddr

end LeanQbe.T.Amd64.KissatFidelityObj
