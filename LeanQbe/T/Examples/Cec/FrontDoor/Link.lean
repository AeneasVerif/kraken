/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Module
public import LeanQbe.T.ModuleLink
public import LeanQbe.T.Examples.Cec.KissatLink
public import LeanQbe.T.Examples.Cec.FrontDoor.Proofs.Full
import LeanQbe.T.Examples.Cec.PlanLinkHelpers
import LeanQbe.T.FlatLemmas
import LeanQbe.T.Logic.C0StepRules

/-!
# Closed Linked Front-Door + CEC + Bitblast + Kissat Composition (`Cec/FrontDoor/Link.lean`)

Links `cecFrontDoorPairModule` (`20` fns, sole extern `cec_check_bytes`) onto closed
`cecPlanLinkedMod` (`556` fns = `454` plan-inlined Kissat + `63` Bitblast Core + `39` CEC Core)
via `ModuleOk.link` with zero re-proving of function WPs:
- `cecFrontDoorLinkedMod`: closed `576`-fn `Module` (`externs := []`, `exits := []`).
- `cecFrontDoorLinkedEnv`: linked `Env.linkUnion`.
- `cecFrontDoorLinked_moduleOk`: closed `ModuleOk cecFrontDoorLinkedEnv cecFrontDoorLinkedMod`.
- `cec_check_aiger_pair_linked_sound`: closed top-level `Func.wp` soundness under
  `Env.ofModule cecFrontDoorLinkedMod cecFrontDoorLinkedEnv` (`20#64` accept `→ TraceEquiv`,
  `10#64` CEX `→ MiterNonEquiv`, `0#64` reject).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Cec.FrontDoor.Link

open LeanQbe.T
open LeanQbe.T.Examples.Cec
open LeanQbe.T.Examples.Cec.Ref
open LeanQbe.T.Examples.Cec.Seq
open LeanQbe.T.Examples.Cec.Spec
open LeanQbe.T.Examples.Cec.Spec.Driver
open LeanQbe.T.Examples.Cec.Proofs.Full (cecCheckBytesFn)
open LeanQbe.T.Examples.Cec.KissatLink
open LeanQbe.T.Examples.Cec.PlanLinkHelpers
open LeanQbe.T.Examples.Cec.FrontDoor.Src.Module
open LeanQbe.T.Examples.Cec.FrontDoor.Src.StepMiter
open LeanQbe.T.Examples.Cec.FrontDoor.Spec
open LeanQbe.T.Examples.Cec.FrontDoor.Proofs.Full
open LeanQbe.T.Examples.Kissat.Src.Full
open LeanQbe.T.Examples.Kissat.Build.Oracle.FullPlan

/-! ## 1. Closed `576`-Fn Linked Module & Environment -/

/-- Closed `576`-fn plan-inlined CEC + Bitblast + Kissat + Front-Door `Module`
(`externs := []`, `exits := []`). -/
@[expose] public def cecFrontDoorLinkedMod : Module :=
  cecPlanLinkedMod.link cecFrontDoorPairModule

/-- Closed linked environment for `cecFrontDoorLinkedMod`. -/
@[expose] public def cecFrontDoorLinkedEnv : Env :=
  Env.linkUnion cecPlanLinkedMod cecPlanLinkedEnv cecFrontDoorPairModule fdPairEnv

/-- `cecFrontDoorLinkedMod` contains exactly `540` functions (`520` base + `20` front-door). -/
public theorem cecFrontDoorLinkedMod_fns_length :
    cecFrontDoorLinkedMod.fns.length = 540 := by
  have hF : cecFrontDoorPairModule.fns.length = 20 := rfl
  simp only [cecFrontDoorLinkedMod, Module.link, List.length_append,
    cecPlanLinkedMod_fns_length, hF]

/-- `cecFrontDoorLinkedMod` is closed (`externs = []`). -/
public theorem cecFrontDoorLinkedMod_noExterns :
    cecFrontDoorLinkedMod.externs = [] := rfl

/-- `cecFrontDoorLinkedMod` has no exit calls (`exits = []`). -/
public theorem cecFrontDoorLinkedMod_noExits :
    cecFrontDoorLinkedMod.exits = [] := rfl

/-! ## 2. Closed `ModuleOk` & Top-Level `Func.wp` Soundness -/

private theorem fd_planLinked_disjoint_bool :
    (cecFrontDoorPairModule.fns.map Fn.name).all
      (fun s => !cecPlanLinkedMod.names.elem s) = true := by
  t_kernel_rfl

/-- Closed `ModuleOk` certificate for `cecFrontDoorLinkedMod` (`540` fns, `0` externs,
`0` exits). -/
public theorem cecFrontDoorLinked_moduleOk :
    ModuleOk cecFrontDoorLinkedEnv cecFrontDoorLinkedMod :=
  cecPlanLinked_link_cecCheckBytes_ok cecFrontDoorPair_moduleOk rfl rfl
    fd_planLinked_disjoint_bool fdPairSpecs_nodup (List.mem_of_getElem? (i := 20) (by rfl))

private theorem fdPairSpecs_noExit_bool :
    fdPairSpecs.all (fun e => e.noExit) = true := by
  rfl

/-- Exit-insensitivity of `cecFrontDoorLinkedEnv`. -/
public theorem cecFrontDoorLinkedEnv_noExit :
    ∀ f as bs xs m Q X X',
      cecFrontDoorLinkedEnv f as bs xs m Q X →
      cecFrontDoorLinkedEnv f as bs xs m Q X' :=
  cecPlanLinked_link_noExit fdPairSpecs_noExit_bool

/-- Every function of `cecFrontDoorLinkedMod` is well-formed (`Fn.Wf`). -/
public theorem cecFrontDoorLinkedMod_wf :
    ∀ f ∈ cecFrontDoorLinkedMod.fns, Fn.Wf f :=
  fun _ hf => cecFrontDoorLinked_moduleOk.wf_mem hf

/-- `cecCheckAigerPairFn` lies in `cecFrontDoorLinkedMod.fns`. -/
public theorem cecFrontDoorLinkedMod_fn_mem :
    cecCheckAigerPairFn ∈ cecFrontDoorLinkedMod.fns :=
  List.mem_append_right _
    (by rw [cecFrontDoorPairModule_fns_split]; exact List.mem_append_right _ List.mem_cons_self)

/-- Closed top-level WP soundness for `cec_check_aiger_pair` under
`Env.ofModule cecFrontDoorLinkedMod cecFrontDoorLinkedEnv` (`0` externs, `0` exits,
`XPost := False`): returns `20 | 10 | 0`, `20#64 → TraceEquiv`, `10#64 → MiterNonEquiv`. -/
public theorem cec_check_aiger_pair_linked_sound
    (descPtr hintsPtr hintsLen : BitVec 64) (d : CecPairDescState)
    (aig0Bs aig1Bs rmapBs hintsBs workBs : List UInt8) (R : Mem 64 → Prop) (m : Mem 64)
    (hDescNz : descPtr ≠ 0#64)
    (hA0Len : aig0Bs.length = d.aig0_len.toNat)
    (hA1Len : aig1Bs.length = d.aig1_len.toNat)
    (hRmLen : rmapBs.length = d.rmap_len.toNat)
    (hHintsLen : hintsBs.length = hintsLen.toNat)
    (hWCapLen : workBs.length = d.work_cap.toNat)
    (hm : (cecPairDescMem descPtr d ⋆ bytesMem d.aig0_ptr aig0Bs ⋆
      bytesMem d.aig1_ptr aig1Bs ⋆ bytesMem d.rmap_ptr rmapBs ⋆
      bytesMem hintsPtr hintsBs ⋆ bytesMem d.work_ptr workBs ⋆ R) m) :
    Func.wp (Env.ofModule cecFrontDoorLinkedMod cecFrontDoorLinkedEnv)
      cec_check_aiger_pair_body (descPtr, hintsPtr, hintsLen, ()) m
      (fun (res, ()) m' =>
        ∃ workBs' : List UInt8,
          workBs'.length = d.work_cap.toNat ∧
          (res = fdAccept64 ∨ res = fdSat64 ∨ res = fdReject64) ∧
          (cecPairDescMem descPtr d ⋆ bytesMem d.aig0_ptr aig0Bs ⋆
            bytesMem d.aig1_ptr aig1Bs ⋆ bytesMem d.rmap_ptr rmapBs ⋆
            bytesMem hintsPtr hintsBs ⋆ bytesMem d.work_ptr workBs' ⋆ R) m' ∧
          (res = fdAccept64 →
            ∃ (g0 g1 : AigerSeq) (rm : RMap) (p : CecProb) (hrm : rm.Wf g0.I g0.L g1.L),
              parseAigerSeq aig0Bs = some g0 ∧
              parseAigerSeq aig1Bs = some g1 ∧
              parseRMap rmapBs g0.I g0.L g1.L = some rm ∧
              buildStepMiterProb g0 g1 rm = some p ∧
              g0.I = g1.I ∧ g0.O = g1.O ∧
              ∃ (hIn : g1.I = g0.I) (hOut : g1.O = g0.O),
                TraceEquiv (g0.toSeqCircuit rm.piConsts) (g1.toSeqCircuit rm.piConsts)
                  hIn hOut (rm.toRegCorr g0.L g1.L hrm).Rel) ∧
          (res = fdSat64 →
            ∃ (g0 g1 : AigerSeq) (rm : RMap) (p : CecProb),
              parseAigerSeq aig0Bs = some g0 ∧
              parseAigerSeq aig1Bs = some g1 ∧
              parseRMap rmapBs g0.I g0.L g1.L = some rm ∧
              buildStepMiterProb g0 g1 rm = some p ∧
              MiterNonEquiv p.toMiter))
      (fun _ _ _ _ => False) := by
  have hMod := cecFrontDoorLinked_moduleOk.ofModule
  have hmem := cecFrontDoorLinkedMod_fn_mem
  have hsig : cecCheckAigerPairFn.sig ∈ cecFrontDoorLinkedMod.sigs :=
    List.mem_append_left _ (List.mem_map_of_mem hmem)
  have hPair : fdPairEnv "cec_check_aiger_pair" [i64, i64, i64] [i64]
      (descPtr, hintsPtr, hintsLen, ()) m
      (fun (res, ()) m' =>
        ∃ workBs' : List UInt8,
          workBs'.length = d.work_cap.toNat ∧
          (res = fdAccept64 ∨ res = fdSat64 ∨ res = fdReject64) ∧
          (cecPairDescMem descPtr d ⋆ bytesMem d.aig0_ptr aig0Bs ⋆
            bytesMem d.aig1_ptr aig1Bs ⋆ bytesMem d.rmap_ptr rmapBs ⋆
            bytesMem hintsPtr hintsBs ⋆ bytesMem d.work_ptr workBs' ⋆ R) m' ∧
          (res = fdAccept64 →
            ∃ (g0 g1 : AigerSeq) (rm : RMap) (p : CecProb) (hrm : rm.Wf g0.I g0.L g1.L),
              parseAigerSeq aig0Bs = some g0 ∧
              parseAigerSeq aig1Bs = some g1 ∧
              parseRMap rmapBs g0.I g0.L g1.L = some rm ∧
              buildStepMiterProb g0 g1 rm = some p ∧
              g0.I = g1.I ∧ g0.O = g1.O ∧
              ∃ (hIn : g1.I = g0.I) (hOut : g1.O = g0.O),
                TraceEquiv (g0.toSeqCircuit rm.piConsts) (g1.toSeqCircuit rm.piConsts)
                  hIn hOut (rm.toRegCorr g0.L g1.L hrm).Rel) ∧
          (res = fdSat64 →
            ∃ (g0 g1 : AigerSeq) (rm : RMap) (p : CecProb),
              parseAigerSeq aig0Bs = some g0 ∧
              parseAigerSeq aig1Bs = some g1 ∧
              parseRMap rmapBs g0.I g0.L g1.L = some rm ∧
              buildStepMiterProb g0 g1 rm = some p ∧
              MiterNonEquiv p.toMiter))
      (fun _ _ _ _ => False) := by
    refine fdPairEnv_row_at 19
      ⟨"cec_check_aiger_pair", [i64, i64, i64], [i64], cecCheckAigerPairSpec, true⟩
      (by rfl) (by intro _ _ _ _ h; exact h)
      (descPtr, hintsPtr, hintsLen, ()) m _ (fun _ _ _ _ => False) ?_
    refine ⟨d, aig0Bs, aig1Bs, rmapBs, hintsBs, workBs, R,
      hDescNz, hA0Len, hA1Len, hRmLen, hHintsLen, hWCapLen, hm, ?_⟩
    intro res workBs' m' hLen hRes hAcc hSat hm'
    refine ⟨workBs', hLen, hRes, hm', ?_, hSat⟩
    intro hEqAcc
    obtain ⟨g0, g1, rm, p, hP0, hP1, hRm, hProb, hMiter⟩ := hAcc hEqAcc
    obtain ⟨hI, hO⟩ := buildStepMiterProb_io hProb
    exact ⟨g0, g1, rm, p, parseRMap_wf hRm, hP0, hP1, hRm, hProb, hI, hO, hI.symm, hO.symm,
      aigPair_stepMiter_implies_traceEquiv (parseAigerSeq_wf hP0) (parseAigerSeq_wf hP1)
        (parseRMap_wf hRm) hProb hI.symm hO.symm hMiter⟩
  have hPairSig : cecCheckAigerPairFn.sig ∈ cecFrontDoorPairModule.fns.map Fn.sig :=
    List.mem_map_of_mem (by
      rw [cecFrontDoorPairModule_fns_split]
      exact List.mem_append_right _ List.mem_cons_self)
  exact hMod.wp_mem hmem ⟨hsig, Env.linkUnion_inr hPairSig hPair⟩

/-- Combinational (`L = 0`, empty RMAP) closed IR WP soundness for `cec_check_aiger_pair` under
`Env.ofModule cecFrontDoorLinkedMod cecFrontDoorLinkedEnv`: `res = 20#64` (`fdAccept64`) implies
`g0.I = g1.I ∧ g0.O = g1.O` and identical outputs `∀ iv, g0.evalComb iv = g1.evalComb iv`.
-/
public theorem cec_check_aiger_pair_comb_sound
    (descPtr hintsPtr hintsLen : BitVec 64) (d : CecPairDescState)
    (aig0Bs aig1Bs hintsBs workBs : List UInt8) (R : Mem 64 → Prop) (m : Mem 64)
    (hDescNz : descPtr ≠ 0#64)
    (hA0Len : aig0Bs.length = d.aig0_len.toNat)
    (hA1Len : aig1Bs.length = d.aig1_len.toNat)
    (hRmZero : d.rmap_len = 0#64)
    (hHintsLen : hintsBs.length = hintsLen.toNat)
    (hWCapLen : workBs.length = d.work_cap.toNat)
    (hm : (cecPairDescMem descPtr d ⋆ bytesMem d.aig0_ptr aig0Bs ⋆
      bytesMem d.aig1_ptr aig1Bs ⋆ bytesMem d.rmap_ptr [] ⋆
      bytesMem hintsPtr hintsBs ⋆ bytesMem d.work_ptr workBs ⋆ R) m) :
    Func.wp (Env.ofModule cecFrontDoorLinkedMod cecFrontDoorLinkedEnv)
      cec_check_aiger_pair_body (descPtr, hintsPtr, hintsLen, ()) m
      (fun (res, ()) m' =>
        ∃ workBs' : List UInt8,
          workBs'.length = d.work_cap.toNat ∧
          (res = fdAccept64 ∨ res = fdSat64 ∨ res = fdReject64) ∧
          (cecPairDescMem descPtr d ⋆ bytesMem d.aig0_ptr aig0Bs ⋆
            bytesMem d.aig1_ptr aig1Bs ⋆ bytesMem d.rmap_ptr [] ⋆
            bytesMem hintsPtr hintsBs ⋆ bytesMem d.work_ptr workBs' ⋆ R) m' ∧
          (res = fdAccept64 →
            ∃ g0 g1 : AigerSeq,
              parseAigerSeq aig0Bs = some g0 ∧
              parseAigerSeq aig1Bs = some g1 ∧
              g0.I = g1.I ∧ g0.O = g1.O ∧
              (g0.L = 0 ∧ g1.L = 0 →
                ∀ iv : Nat → Bool, g0.evalComb iv = g1.evalComb iv)))
      (fun _ _ _ _ => False) := by
  have hRmLen : ([] : List UInt8).length = d.rmap_len.toNat := by simp [hRmZero]
  refine wp_mono (fun (res, ()) m' h => ?_) (fun _ _ _ _ h => h)
    (cec_check_aiger_pair_body Val Cont (descPtr, hintsPtr, hintsLen, ())) m
    (cec_check_aiger_pair_linked_sound descPtr hintsPtr hintsLen d
      aig0Bs aig1Bs [] hintsBs workBs R m
      hDescNz hA0Len hA1Len hRmLen hHintsLen hWCapLen hm)
  obtain ⟨workBs', hwLen, hRes, hm', hAcc, _⟩ := h
  refine ⟨workBs', hwLen, hRes, hm', fun hEq => ?_⟩
  obtain ⟨g0, g1, rm, p, hrm, hP0, hP1, hRm, _, hI, hO, _, _, hTe⟩ := hAcc hEq
  exact ⟨g0, g1, hP0, hP1, hI, hO, fun ⟨hL0, hL1⟩ =>
    evalComb_eq_of_traceEquiv hrm hL0 hL1 (parseRMap_empty_piConsts hRm) hTe⟩

end LeanQbe.T.Examples.Cec.FrontDoor.Link
