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
   `(Full.fullCert.code, Full.fullCert.bounds)` (`454` fns, `0` `Proofs.*` imports).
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
  refine hints_cons_eq (T := armTarget) ?_ ?_
  · exact KissatFidelityObjS0.h_sub_Float64
  refine hints_cons_eq (T := armTarget) ?_ ?_
  · exact KissatFidelityObjS0.h_sub_Dimacs
  refine hints_cons_eq (T := armTarget) ?_ ?_
  · exact KissatFidelityObjS0.h_sub_Limits
  refine hints_cons_eq (T := armTarget) ?_ ?_
  · exact KissatFidelityObjS0.h_sub_Arena
  refine hints_cons_eq (T := armTarget) ?_ ?_
  · exact KissatFidelityObjS0.h_sub_Watch
  refine hints_cons_eq (T := armTarget) ?_ ?_
  · exact KissatFidelityObjS0.h_sub_Heap
  refine hints_cons_eq (T := armTarget) ?_ ?_
  · exact KissatFidelityObjS0.h_sub_Backtrack
  refine hints_cons_eq (T := armTarget) ?_ ?_
  · exact KissatFidelityObjS0.h_sub_Clause
  refine hints_cons_eq (T := armTarget) ?_ ?_
  · exact KissatFidelityObjS0.h_sub_Tiers
  refine hints_cons_eq (T := armTarget) ?_ ?_
  · exact KissatFidelityObjS0.h_sub_Bump
  refine hints_cons_eq (T := armTarget) ?_ ?_
  · exact KissatFidelityObjS0.h_sub_Internal
  refine hints_cons_eq (T := armTarget) ?_ ?_
  · exact KissatFidelityObjS0.h_sub_PropSearch
  refine hints_cons_eq (T := armTarget) ?_ ?_
  · exact KissatFidelityObjS0.h_sub_Parse
  refine hints_cons_eq (T := armTarget) ?_ ?_
  · exact KissatFidelityObjS1.h_sub_Collect
  refine hints_cons_eq (T := armTarget) ?_ ?_
  · exact KissatFidelityObjS1.h_sub_Compact
  refine hints_cons_eq (T := armTarget) ?_ ?_
  · exact KissatFidelityObjS1.h_sub_Reduce
  refine hints_append_allChunks (T := armTarget)
    (ss₁ :=
      [Arm64.Deduce.cert.part0, Arm64.Deduce.KissatDeduceFirstUipClause.cert])
    KissatFidelityObjS1.h_sub_Deduce ?_
  refine hints_cons_eq (T := armTarget) ?_ ?_
  · exact KissatFidelityObjS1.h_sub_Minimize
  refine hints_cons_eq (T := armTarget) ?_ ?_
  · exact KissatFidelityObjS1.h_sub_Learn
  refine hints_cons_eq (T := armTarget) ?_ ?_
  · exact KissatFidelityObjS1.h_sub_Analyze
  refine hints_cons_eq (T := armTarget) ?_ ?_
  · exact KissatFidelityObjS1.h_sub_Decide
  refine hints_cons_eq (T := armTarget) ?_ ?_
  · exact KissatFidelityObjS1.h_sub_Restart
  refine hints_cons_eq (T := armTarget) ?_ ?_
  · exact KissatFidelityObjS1.h_sub_Extend
  refine hints_cons_eq (T := armTarget) ?_ ?_
  · exact KissatFidelityObjS1.h_sub_Lucky
  refine hints_append_allChunks (T := armTarget)
    (ss₁ :=
      [Arm64.Vivify.cert.part0, Arm64.Vivify.KissatVivifyCommit.cert,
        Arm64.Vivify.cert.part1, Arm64.Vivify.KissatVivifyDeduce.cert,
        Arm64.Vivify.cert.part2, Arm64.Vivify.KissatVivifyInstantiate.cert,
        Arm64.Vivify.KissatVivifyFinish.cert, Arm64.Vivify.cert.part3,
        Arm64.Vivify.KissatVivifyClause.cert, Arm64.Vivify.cert.part4,
        Arm64.Vivify.KissatVivifyCollect.cert, Arm64.Vivify.KissatVivifySortSift.cert,
        Arm64.Vivify.cert.part5])
    KissatFidelityObjS2.h_sub_Vivify ?_
  refine hints_cons_eq (T := armTarget) ?_ ?_
  · exact KissatFidelityObjS2.h_sub_Backbone
  refine hints_cons_eq (T := armTarget) ?_ ?_
  · exact KissatFidelityObjS2.h_sub_Transitive
  refine hints_cons_eq (T := armTarget) ?_ ?_
  · exact KissatFidelityObjS2.h_sub_Substitute
  refine hints_cons_eq (T := armTarget) ?_ ?_
  · exact KissatFidelityObjS2.h_sub_Dense
  refine hints_append_allChunks (T := armTarget)
    (ss₁ :=
      [Arm64.Congruence.cert.part0, Arm64.Congruence.KissatCongruenceUnitFold.cert,
        Arm64.Congruence.cert.part1, Arm64.Congruence.KissatCongruenceEquivFold.cert,
        Arm64.Congruence.cert.part2, Arm64.Congruence.KissatCongruenceExtractXorK.cert,
        Arm64.Congruence.cert.part3, Arm64.Congruence.KissatCongruenceSortLexPairs.cert,
        Arm64.Congruence.KissatCongruenceExtractBinaries.cert,
        Arm64.Congruence.KissatCongruenceFindUnitsEquivs.cert,
        Arm64.Congruence.KissatCongruenceExtractAndClause.cert,
        Arm64.Congruence.KissatCongruenceExtractGates.cert,
        Arm64.Congruence.KissatCongruenceMatchAnd.cert,
        Arm64.Congruence.KissatCongruenceMatchXor.cert, Arm64.Congruence.cert.part4,
        Arm64.Congruence.KissatCongruenceEvalGate.cert,
        Arm64.Congruence.KissatCongruenceWorklistExtract.cert,
        Arm64.Congruence.KissatCongruenceWorklistMerge.cert, Arm64.Congruence.cert.part5,
        Arm64.Congruence.KissatCongruenceForwardSubsume.cert, Arm64.Congruence.cert.part6,
        Arm64.Congruence.KissatCongruenceCopyCondbin.cert,
        Arm64.Congruence.KissatCongruenceExtractCondeq.cert, Arm64.Congruence.cert.part7,
        Arm64.Congruence.KissatCongruenceExtractItes.cert, Arm64.Congruence.cert.part8,
        Arm64.Congruence.KissatCongRestoreBins.cert, Arm64.Congruence.KissatCongruence.cert])
    KissatFidelityObjS3.h_sub_Congruence ?_
  refine hints_append_allChunks (T := armTarget)
    (ss₁ :=
      [Arm64.Kitten.cert.part0, Arm64.Kitten.KittenInit.cert, Arm64.Kitten.cert.part1,
        Arm64.Kitten.KittenAnalyze.cert, Arm64.Kitten.cert.part2,
        Arm64.Kitten.KittenComputeFailingCid.cert, Arm64.Kitten.cert.part3,
        Arm64.Kitten.KittenSolve.cert, Arm64.Kitten.cert.part4])
    KissatFidelityObjS4.h_sub_Kitten ?_
  refine hints_append_allChunks (T := armTarget)
    (ss₁ :=
      [Arm64.Sweep.cert.part0, Arm64.Sweep.KissatSweepAddCone.cert, Arm64.Sweep.cert.part1,
        Arm64.Sweep.KissatSweepSubstituteArena.cert,
        Arm64.Sweep.KissatSweepSubstituteLiteral.cert,
        Arm64.Sweep.KissatSweepEquivalenceClasses.cert,
        Arm64.Sweep.KissatSweepVariable.cert, Arm64.Sweep.cert.part2,
        Arm64.Sweep.KissatSweepCollectCandidates.cert,
        Arm64.Sweep.KissatSweepVariables.cert, Arm64.Sweep.cert.part3])
    KissatFidelityObjS4.h_sub_Sweep ?_
  refine hints_append_allChunks (T := armTarget)
    (ss₁ :=
      [Arm64.Forward.cert.part0, Arm64.Forward.KissatForwardDenseRoundtrip.cert,
        Arm64.Forward.cert.part1, Arm64.Forward.KissatForwardCheckClause.cert,
        Arm64.Forward.cert.part2, Arm64.Forward.KissatForwardCollectAndSort.cert,
        Arm64.Forward.cert.part3])
    KissatFidelityObjS5.h_sub_Forward ?_
  refine hints_cons_eq (T := armTarget) ?_ ?_
  · exact KissatFidelityObjS5.h_sub_Gates
  refine hints_append_allChunks (T := armTarget)
    (ss₁ :=
      [Arm64.Definition.cert.part0, Arm64.Definition.KissatDefKittenAnalyzeFallback.cert,
        Arm64.Definition.cert.part1, Arm64.Definition.KissatDefKittenCoreFallback.cert,
        Arm64.Definition.KissatDefCertifyUnit.cert,
        Arm64.Definition.KissatFindDefinitionFallback.cert, Arm64.Definition.cert.part2,
        Arm64.Definition.KissatDefKittenPropagate.cert, Arm64.Definition.cert.part3,
        Arm64.Definition.KissatDefKittenAnalyze.cert,
        Arm64.Definition.KissatDefKittenSolve.cert,
        Arm64.Definition.KissatDefKittenCore.cert, Arm64.Definition.cert.part4,
        Arm64.Definition.KissatDefKittenShrinkAndShuffle.cert,
        Arm64.Definition.KissatDefKittenExtractAndSolve.cert, Arm64.Definition.cert.part5])
    KissatFidelityObjS6.h_sub_Definition ?_
  refine hints_append_allChunks (T := armTarget)
    (ss₁ :=
      [Arm64.Eliminate.cert.part0, Arm64.Eliminate.KissatEliminateVariable.cert,
        Arm64.Eliminate.cert.part1])
    KissatFidelityObjS7.h_sub_Eliminate ?_
  refine hints_append_allChunks (T := armTarget)
    (ss₁ :=
      [Arm64.Factor.cert.part0, Arm64.Factor.KissatFactorConnectClauses.cert,
        Arm64.Factor.cert.part1, Arm64.Factor.KissatFactorCommit.cert,
        Arm64.Factor.cert.part2])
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
      [Arm64.Walk.cert.part0, Arm64.Walk.KissatWalkPickLiteral.cert, Arm64.Walk.cert.part1])
    KissatFidelityObjS7.h_sub_Walk ?_
  exact hints_singleton_eq (T := armTarget) KissatFidelityObjS7.h_sub_Search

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
