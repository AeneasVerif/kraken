/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Module
public import LeanQbe.T.ModuleLink
public import LeanQbe.T.Examples.Cec.KissatLink
public import LeanQbe.T.Examples.Cec.FrontDoor.Proofs.Full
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

/-- `cecFrontDoorLinkedMod` contains exactly `576` functions (`556` base + `20` front-door). -/
public theorem cecFrontDoorLinkedMod_fns_length :
    cecFrontDoorLinkedMod.fns.length = 576 := by
  have hInlLen : (kissatModule.inlinePlan fullPlan).fns.length = kissatModule.fns.length := by
    have hs := congrArg List.length (Module.inlinePlan_sigs kissatModule fullPlan)
    simp only [Module.sigs, Module.inlinePlan, kissatModule, List.map_nil, List.append_nil,
      List.length_map] at hs
    exact hs
  have hK : kissatModule.fns.length = 454 := by t_kernel_rfl
  have hB : LeanQbe.T.Examples.Bitblast.Src.Split.bbCoreModule.fns.length = 63 := rfl
  have hC : LeanQbe.T.Examples.Cec.Src.Module.cecCoreModule.fns.length = 39 := rfl
  have hF : cecFrontDoorPairModule.fns.length = 20 := rfl
  simp only [cecFrontDoorLinkedMod, cecPlanLinkedMod, cecLinkedModOf, cecKbCoreModOf,
    Module.link, List.length_append, hInlLen, hK, hB, hC, hF]

/-- `cecFrontDoorLinkedMod` is closed (`externs = []`). -/
public theorem cecFrontDoorLinkedMod_noExterns :
    cecFrontDoorLinkedMod.externs = [] := rfl

/-- `cecFrontDoorLinkedMod` has no exit calls (`exits = []`). -/
public theorem cecFrontDoorLinkedMod_noExits :
    cecFrontDoorLinkedMod.exits = [] := rfl

/-! ## 2. Name Disjointness & Extern Refinement -/

private theorem ofTable_elim_nodup {tbl : List SpecEntry} {e : SpecEntry}
    (he : e ∈ tbl) (hnd : (tbl.map SpecEntry.name).Nodup)
    {xs : Tup Val e.as} {m : Mem 64} {Q : Post e.rs} {X : XPost}
    (h : Env.ofTable tbl e.name e.as e.rs xs m Q X) : e.eff xs m Q X := by
  induction tbl with
  | nil => nomatch he
  | cons a rest ih =>
    rw [List.map_cons, List.nodup_cons] at hnd
    rcases List.mem_cons.mp he with rfl | hmem
    · rcases h with ⟨_, hs⟩ | ⟨hne, _⟩
      · exact hs
      · exact absurd ⟨rfl, rfl, rfl⟩ hne
    · have hne : a.name ≠ e.name := fun h' => hnd.1 (h' ▸ List.mem_map_of_mem hmem)
      rcases h with ⟨hnm, _⟩ | ⟨_, htail⟩
      · exact absurd hnm.1 hne
      · exact ih hmem hnd.2 htail

private theorem fd_planLinked_disjoint_bool :
    (cecFrontDoorPairModule.fns.map Fn.name).all
      (fun s => !cecPlanLinkedMod.names.elem s) = true := by
  t_kernel_rfl

private theorem fd_planLinked_disjoint :
    ∀ s ∈ cecFrontDoorPairModule.fns.map Fn.name, s ∉ cecPlanLinkedMod.names := by
  intro s hs hmem
  have hall := List.all_eq_true.mp fd_planLinked_disjoint_bool s hs
  have hel : cecPlanLinkedMod.names.elem s = true := List.elem_eq_true_of_mem hmem
  rw [hel] at hall
  cases hall

private theorem fd_extern_sub :
    ∀ s ∈ cecFrontDoorPairModule.externs.map Extern.sig, s ∈ cecPlanLinkedMod.sigs := by
  intro s hs
  rcases List.mem_singleton.mp hs with rfl
  have hmem := cecCheckBytesFn_mem_linked (kissatModule.inlinePlan fullPlan)
  change cecCheckBytesFn.sig ∈ cecPlanLinkedMod.sigs
  exact List.mem_append_left _ (List.mem_map_of_mem hmem)

private theorem fd_extern_ref :
    ∀ e ∈ cecFrontDoorPairModule.externs, ∀ xs m Q X,
      fdPairEnv e.name e.as e.rs xs m Q X →
      cecPlanLinkedEnv e.name e.as e.rs xs m Q X := by
  intro e he xs m Q X h
  rcases List.mem_singleton.mp he with rfl
  change fdPairEnv "cec_check_bytes" [i64, i64, i64, i64, i64, i64] [i64] xs m Q X at h
  change cecPlanLinkedEnv "cec_check_bytes" [i64, i64, i64, i64, i64, i64] [i64] xs m Q X
  let row : SpecEntry :=
    ⟨"cec_check_bytes", [i64, i64, i64, i64, i64, i64], [i64], cecCheckBytesSpec, true⟩
  have heff := ofTable_elim_nodup (e := row)
    (List.mem_of_getElem? (i := 20) (by rfl)) fdPairSpecs_nodup h
  dsimp only [row, SpecEntry.eff] at heff
  have hspec : cecCheckBytesSpec xs m Q X := heff
  exact cecLinkedEnvOf_cecCheckBytesSpec (kissatModule.inlinePlan fullPlan) hspec

/-! ## 3. Closed `ModuleOk` & Top-Level `Func.wp` Soundness -/

/-- Closed `ModuleOk` certificate for `cecFrontDoorLinkedMod` (`576` fns, `0` externs,
`0` exits). -/
public theorem cecFrontDoorLinked_moduleOk :
    ModuleOk cecFrontDoorLinkedEnv cecFrontDoorLinkedMod :=
  ModuleOk.link cecPlanLinked_moduleOk cecFrontDoorPair_moduleOk rfl rfl
    fd_planLinked_disjoint fd_extern_sub fd_extern_ref

private theorem fdPairSpecs_noExit_bool :
    fdPairSpecs.all (fun e => e.noExit) = true := by
  rfl

/-- Exit-insensitivity of `cecFrontDoorLinkedEnv`. -/
public theorem cecFrontDoorLinkedEnv_noExit :
    ∀ f as bs xs m Q X X',
      cecFrontDoorLinkedEnv f as bs xs m Q X →
      cecFrontDoorLinkedEnv f as bs xs m Q X' :=
  Env.linkUnion_noExit
    (fun f as bs xs m Q X X' _ =>
      cecLinkedEnvOf_noExit (kissatModule.inlinePlan fullPlan) f as bs xs m Q X X')
    (fun f as bs xs m Q X X' _ =>
      Env.ofTable_noExit (fun e he => List.all_eq_true.mp fdPairSpecs_noExit_bool e he)
        f as bs xs m Q X X')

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
