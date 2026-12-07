/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Module
public import LeanQbe.T.ModuleLink
public import LeanQbe.T.Examples.Cec.KissatLink
public import LeanQbe.T.Examples.Cec.FrontDoor19.Proofs.Full
import LeanQbe.T.FlatLemmas
import LeanQbe.T.Logic.C0StepRules

/-!
# Closed Linked AIGER 1.9 Front-Door + CEC + Bitblast + Kissat Composition (`FrontDoor19/Link.lean`)

Links `cecFd19PairModule` (`28` fns, sole extern `cec_check_bytes`) onto closed
`cecPlanLinkedMod` (`556` fns = `454` plan-inlined Kissat + `63` Bitblast Core + `39` CEC Core)
via `ModuleOk.link` with zero re-proving of function WPs:
- `cecFd19LinkedMod`: closed `551`-fn `Module` (`externs := []`, `exits := []`).
- `cecFd19LinkedEnv`: linked `Env.linkUnion`.
- `cecFd19Linked_moduleOk`: closed `ModuleOk cecFd19LinkedEnv cecFd19LinkedMod`.
- `cec_check_aiger19_pair_linked_sound` & `cec_check_aiger19_pair_comb_sound`: closed top-level
  `Func.wp` soundness under `Env.ofModule cecFd19LinkedMod cecFd19LinkedEnv`.
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Cec.FrontDoor19.Link

open LeanQbe.T
open LeanQbe.T.Examples.Cec
open LeanQbe.T.Examples.Cec.Ref
open LeanQbe.T.Examples.Cec.Seq
open LeanQbe.T.Examples.Cec.Spec
open LeanQbe.T.Examples.Cec.Spec.Driver
open LeanQbe.T.Examples.Cec.Proofs.Full (cecCheckBytesFn)
open LeanQbe.T.Examples.Cec.KissatLink
open LeanQbe.T.Examples.Cec.FrontDoor.Spec
open LeanQbe.T.Examples.Cec.FrontDoor19.Src.CheckReset
open LeanQbe.T.Examples.Cec.FrontDoor19.Src.Module
open LeanQbe.T.Examples.Cec.FrontDoor19.Spec
open LeanQbe.T.Examples.Cec.FrontDoor19.Proofs.Full
open LeanQbe.T.Examples.Kissat.Src.Full
open LeanQbe.T.Examples.Kissat.Build.Oracle.FullPlan

/-! ## 1. Closed `584`-Fn Linked Module & Environment -/

/-- Closed `584`-fn plan-inlined CEC + Bitblast + Kissat + AIGER 1.9 Front-Door `Module`
(`externs := []`, `exits := []`). -/
@[expose] public def cecFd19LinkedMod : Module :=
  cecPlanLinkedMod.link cecFd19PairModule

/-- Closed linked environment for `cecFd19LinkedMod`. -/
@[expose] public def cecFd19LinkedEnv : Env :=
  Env.linkUnion cecPlanLinkedMod cecPlanLinkedEnv cecFd19PairModule fd19PairEnv

/-- `cecFd19LinkedMod` contains exactly `584` functions (`556` base + `28` front-door 1.9). -/
public theorem cecFd19LinkedMod_fns_length :
    cecFd19LinkedMod.fns.length = 584 := by
  have hInlLen : (kissatModule.inlinePlan fullPlan).fns.length = kissatModule.fns.length := by
    have hs := congrArg List.length (Module.inlinePlan_sigs kissatModule fullPlan)
    simp only [Module.sigs, Module.inlinePlan, kissatModule, List.map_nil, List.append_nil,
      List.length_map] at hs
    exact hs
  have hK : kissatModule.fns.length = 454 := by t_kernel_rfl
  have hB : LeanQbe.T.Examples.Bitblast.Src.Split.bbCoreModule.fns.length = 63 := rfl
  have hC : LeanQbe.T.Examples.Cec.Src.Module.cecCoreModule.fns.length = 39 := rfl
  have hF : cecFd19PairModule.fns.length = 28 := rfl
  simp only [cecFd19LinkedMod, cecPlanLinkedMod, cecLinkedModOf, cecKbCoreModOf,
    Module.link, List.length_append, hInlLen, hK, hB, hC, hF]

/-- `cecFd19LinkedMod` is closed (`externs = []`). -/
public theorem cecFd19LinkedMod_noExterns :
    cecFd19LinkedMod.externs = [] := rfl

/-- `cecFd19LinkedMod` has no exit calls (`exits = []`). -/
public theorem cecFd19LinkedMod_noExits :
    cecFd19LinkedMod.exits = [] := rfl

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

private theorem fd19_planLinked_disjoint_bool :
    (cecFd19PairModule.fns.map Fn.name).all
      (fun s => !cecPlanLinkedMod.names.elem s) = true := by
  t_kernel_rfl

private theorem fd19_planLinked_disjoint :
    ∀ s ∈ cecFd19PairModule.fns.map Fn.name, s ∉ cecPlanLinkedMod.names := by
  intro s hs hmem
  have hall := List.all_eq_true.mp fd19_planLinked_disjoint_bool s hs
  have hel : cecPlanLinkedMod.names.elem s = true := List.elem_eq_true_of_mem hmem
  rw [hel] at hall
  cases hall

private theorem fd19_extern_sub :
    ∀ s ∈ cecFd19PairModule.externs.map Extern.sig, s ∈ cecPlanLinkedMod.sigs := by
  intro s hs
  rcases List.mem_singleton.mp hs with rfl
  have hmem := cecCheckBytesFn_mem_linked (kissatModule.inlinePlan fullPlan)
  change cecCheckBytesFn.sig ∈ cecPlanLinkedMod.sigs
  exact List.mem_append_left _ (List.mem_map_of_mem hmem)

private theorem fd19_extern_ref :
    ∀ e ∈ cecFd19PairModule.externs, ∀ xs m Q X,
      fd19PairEnv e.name e.as e.rs xs m Q X →
      cecPlanLinkedEnv e.name e.as e.rs xs m Q X := by
  intro e he xs m Q X h
  rcases List.mem_singleton.mp he with rfl
  change fd19PairEnv "cec_check_bytes" [i64, i64, i64, i64, i64, i64] [i64] xs m Q X at h
  change cecPlanLinkedEnv "cec_check_bytes" [i64, i64, i64, i64, i64, i64] [i64] xs m Q X
  let row : SpecEntry :=
    ⟨"cec_check_bytes", [i64, i64, i64, i64, i64, i64], [i64], cecCheckBytesSpec, true⟩
  have heff := ofTable_elim_nodup (e := row)
    (List.mem_of_getElem? (i := 28) (by rfl)) fd19PairSpecs_nodup h
  dsimp only [row, SpecEntry.eff] at heff
  have hspec : cecCheckBytesSpec xs m Q X := heff
  exact cecLinkedEnvOf_cecCheckBytesSpec (kissatModule.inlinePlan fullPlan) hspec

/-! ## 3. Closed `ModuleOk` & Top-Level `Func.wp` Soundness -/

/-- Closed `ModuleOk` certificate for `cecFd19LinkedMod` (`551` fns, `0` externs, `0` exits). -/
public theorem cecFd19Linked_moduleOk :
    ModuleOk cecFd19LinkedEnv cecFd19LinkedMod :=
  ModuleOk.link cecPlanLinked_moduleOk cecFd19Pair_moduleOk rfl rfl
    fd19_planLinked_disjoint fd19_extern_sub fd19_extern_ref

private theorem fd19PairSpecs_noExit_bool :
    fd19PairSpecs.all (fun e => e.noExit) = true := by
  rfl

/-- Exit-insensitivity of `cecFd19LinkedEnv`. -/
public theorem cecFd19LinkedEnv_noExit :
    ∀ f as bs xs m Q X X',
      cecFd19LinkedEnv f as bs xs m Q X →
      cecFd19LinkedEnv f as bs xs m Q X' :=
  Env.linkUnion_noExit
    (fun f as bs xs m Q X X' _ =>
      cecLinkedEnvOf_noExit (kissatModule.inlinePlan fullPlan) f as bs xs m Q X X')
    (fun f as bs xs m Q X X' _ =>
      Env.ofTable_noExit (fun e he => List.all_eq_true.mp fd19PairSpecs_noExit_bool e he)
        f as bs xs m Q X X')

/-- Every function of `cecFd19LinkedMod` is well-formed (`Fn.Wf`). -/
public theorem cecFd19LinkedMod_wf :
    ∀ f ∈ cecFd19LinkedMod.fns, Fn.Wf f :=
  fun _ hf => cecFd19Linked_moduleOk.wf_mem hf

/-- `cecCheckAiger19PairFn` lies in `cecFd19LinkedMod.fns`. -/
public theorem cecFd19LinkedMod_fn_mem :
    cecCheckAiger19PairFn ∈ cecFd19LinkedMod.fns :=
  List.mem_append_right _
    (by rw [cecFd19PairModule_fns_split]; exact List.mem_append_right _ List.mem_cons_self)

/-- Closed top-level WP soundness for `cec_check_aiger19_pair` under
`Env.ofModule cecFd19LinkedMod cecFd19LinkedEnv` (`0` externs, `0` exits, `XPost := False`):
returns `20 | 10 | 0`, `20#64 → cons.size = 0 ∧ ResetCompat ∧ TraceEquiv`,
`10#64 → cons.size = 0 ∧ ResetCompat ∧ MiterNonEquiv`. -/
public theorem cec_check_aiger19_pair_linked_sound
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
    Func.wp (Env.ofModule cecFd19LinkedMod cecFd19LinkedEnv)
      cec_check_aiger19_pair_body (descPtr, hintsPtr, hintsLen, ()) m
      (fun (res, ()) m' =>
        ∃ workBs' : List UInt8,
          workBs'.length = d.work_cap.toNat ∧
          (res = fdAccept64 ∨ res = fdSat64 ∨ res = fdReject64) ∧
          (cecPairDescMem descPtr d ⋆ bytesMem d.aig0_ptr aig0Bs ⋆
            bytesMem d.aig1_ptr aig1Bs ⋆ bytesMem d.rmap_ptr rmapBs ⋆
            bytesMem hintsPtr hintsBs ⋆ bytesMem d.work_ptr workBs' ⋆ R) m' ∧
          (res = fdAccept64 →
            ∃ (h0 h1 : Aiger19) (rm : RMap) (p : CecProb)
              (hrm : rm.Wf h0.base.I h0.base.L h1.base.L),
              parseAiger19 aig0Bs = some h0 ∧
              parseAiger19 aig1Bs = some h1 ∧
              h0.cons.size = 0 ∧
              h1.cons.size = 0 ∧
              parseRMap rmapBs h0.base.I h0.base.L h1.base.L = some rm ∧
              ResetCompat h0.base h1.base rm ∧
              buildStepMiterProb h0.base h1.base rm = some p ∧
              h0.base.I = h1.base.I ∧ h0.base.O = h1.base.O ∧
              ∃ (hIn : h1.base.I = h0.base.I) (hOut : h1.base.O = h0.base.O),
                TraceEquiv (h0.base.toSeqCircuit rm.piConsts)
                  (h1.base.toSeqCircuit rm.piConsts)
                  hIn hOut (rm.toRegCorr h0.base.L h1.base.L hrm).Rel) ∧
          (res = fdSat64 →
            ∃ (h0 h1 : Aiger19) (rm : RMap) (p : CecProb),
              parseAiger19 aig0Bs = some h0 ∧
              parseAiger19 aig1Bs = some h1 ∧
              h0.cons.size = 0 ∧
              h1.cons.size = 0 ∧
              parseRMap rmapBs h0.base.I h0.base.L h1.base.L = some rm ∧
              ResetCompat h0.base h1.base rm ∧
              buildStepMiterProb h0.base h1.base rm = some p ∧
              MiterNonEquiv p.toMiter))
      (fun _ _ _ _ => False) := by
  have hMod := cecFd19Linked_moduleOk.ofModule
  have hmem := cecFd19LinkedMod_fn_mem
  have hsig : cecCheckAiger19PairFn.sig ∈ cecFd19LinkedMod.sigs :=
    List.mem_append_left _ (List.mem_map_of_mem hmem)
  have hPair : fd19PairEnv "cec_check_aiger19_pair" [i64, i64, i64] [i64]
      (descPtr, hintsPtr, hintsLen, ()) m
      (fun (res, ()) m' =>
        ∃ workBs' : List UInt8,
          workBs'.length = d.work_cap.toNat ∧
          (res = fdAccept64 ∨ res = fdSat64 ∨ res = fdReject64) ∧
          (cecPairDescMem descPtr d ⋆ bytesMem d.aig0_ptr aig0Bs ⋆
            bytesMem d.aig1_ptr aig1Bs ⋆ bytesMem d.rmap_ptr rmapBs ⋆
            bytesMem hintsPtr hintsBs ⋆ bytesMem d.work_ptr workBs' ⋆ R) m' ∧
          (res = fdAccept64 →
            ∃ (h0 h1 : Aiger19) (rm : RMap) (p : CecProb)
              (hrm : rm.Wf h0.base.I h0.base.L h1.base.L),
              parseAiger19 aig0Bs = some h0 ∧
              parseAiger19 aig1Bs = some h1 ∧
              h0.cons.size = 0 ∧
              h1.cons.size = 0 ∧
              parseRMap rmapBs h0.base.I h0.base.L h1.base.L = some rm ∧
              ResetCompat h0.base h1.base rm ∧
              buildStepMiterProb h0.base h1.base rm = some p ∧
              h0.base.I = h1.base.I ∧ h0.base.O = h1.base.O ∧
              ∃ (hIn : h1.base.I = h0.base.I) (hOut : h1.base.O = h0.base.O),
                TraceEquiv (h0.base.toSeqCircuit rm.piConsts)
                  (h1.base.toSeqCircuit rm.piConsts)
                  hIn hOut (rm.toRegCorr h0.base.L h1.base.L hrm).Rel) ∧
          (res = fdSat64 →
            ∃ (h0 h1 : Aiger19) (rm : RMap) (p : CecProb),
              parseAiger19 aig0Bs = some h0 ∧
              parseAiger19 aig1Bs = some h1 ∧
              h0.cons.size = 0 ∧
              h1.cons.size = 0 ∧
              parseRMap rmapBs h0.base.I h0.base.L h1.base.L = some rm ∧
              ResetCompat h0.base h1.base rm ∧
              buildStepMiterProb h0.base h1.base rm = some p ∧
              MiterNonEquiv p.toMiter))
      (fun _ _ _ _ => False) := by
    refine fd19PairEnv_row_at 27
      ⟨"cec_check_aiger19_pair", [i64, i64, i64], [i64], cecCheckAiger19PairSpec, true⟩
      (by rfl) (by intro _ _ _ _ h; exact h)
      (descPtr, hintsPtr, hintsLen, ()) m _ (fun _ _ _ _ => False) ?_
    refine ⟨d, aig0Bs, aig1Bs, rmapBs, hintsBs, workBs, R,
      hDescNz, hA0Len, hA1Len, hRmLen, hHintsLen, hWCapLen, hm, ?_⟩
    intro res workBs' m' hLen hRes hAcc hSat hm'
    refine ⟨workBs', hLen, hRes, hm', ?_, hSat⟩
    intro hEqAcc
    obtain ⟨h0, h1, rm, p, hP0, hP1, hC0, hC1, hRm, hRst, hProb, hMiter⟩ := hAcc hEqAcc
    obtain ⟨hI, hO⟩ := buildStepMiterProb_io hProb
    exact ⟨h0, h1, rm, p, parseRMap_wf hRm, hP0, hP1, hC0, hC1, hRm, hRst, hProb,
      hI, hO, hI.symm, hO.symm,
      aigPair_stepMiter_implies_traceEquiv (parseAiger19_wf hP0).base_wf
        (parseAiger19_wf hP1).base_wf (parseRMap_wf hRm) hProb hI.symm hO.symm hMiter⟩
  have hPairSig : cecCheckAiger19PairFn.sig ∈ cecFd19PairModule.fns.map Fn.sig :=
    List.mem_map_of_mem (by
      rw [cecFd19PairModule_fns_split]
      exact List.mem_append_right _ List.mem_cons_self)
  exact hMod.wp_mem hmem ⟨hsig, Env.linkUnion_inr hPairSig hPair⟩

/-- Combinational (`L = 0`, empty RMAP) closed IR WP soundness for `cec_check_aiger19_pair`
under `Env.ofModule cecFd19LinkedMod cecFd19LinkedEnv`: `res = 20#64` (`fdAccept64`) implies
`h0.cons.size = 0`, `h1.cons.size = 0`, `h0.base.I = h1.base.I`, `h0.base.O = h1.base.O`, and
identical outputs `∀ iv, h0.base.evalComb iv = h1.base.evalComb iv`. -/
public theorem cec_check_aiger19_pair_comb_sound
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
    Func.wp (Env.ofModule cecFd19LinkedMod cecFd19LinkedEnv)
      cec_check_aiger19_pair_body (descPtr, hintsPtr, hintsLen, ()) m
      (fun (res, ()) m' =>
        ∃ workBs' : List UInt8,
          workBs'.length = d.work_cap.toNat ∧
          (res = fdAccept64 ∨ res = fdSat64 ∨ res = fdReject64) ∧
          (cecPairDescMem descPtr d ⋆ bytesMem d.aig0_ptr aig0Bs ⋆
            bytesMem d.aig1_ptr aig1Bs ⋆ bytesMem d.rmap_ptr [] ⋆
            bytesMem hintsPtr hintsBs ⋆ bytesMem d.work_ptr workBs' ⋆ R) m' ∧
          (res = fdAccept64 →
            ∃ h0 h1 : Aiger19,
              parseAiger19 aig0Bs = some h0 ∧
              parseAiger19 aig1Bs = some h1 ∧
              h0.cons.size = 0 ∧
              h1.cons.size = 0 ∧
              h0.base.I = h1.base.I ∧ h0.base.O = h1.base.O ∧
              (h0.base.L = 0 ∧ h1.base.L = 0 →
                ∀ iv : Nat → Bool, h0.base.evalComb iv = h1.base.evalComb iv)))
      (fun _ _ _ _ => False) := by
  have hRmLen : ([] : List UInt8).length = d.rmap_len.toNat := by simp [hRmZero]
  refine wp_mono (fun (res, ()) m' h => ?_) (fun _ _ _ _ h => h)
    (cec_check_aiger19_pair_body Val Cont (descPtr, hintsPtr, hintsLen, ())) m
    (cec_check_aiger19_pair_linked_sound descPtr hintsPtr hintsLen d
      aig0Bs aig1Bs [] hintsBs workBs R m
      hDescNz hA0Len hA1Len hRmLen hHintsLen hWCapLen hm)
  obtain ⟨workBs', hwLen, hRes, hm', hAcc, _⟩ := h
  refine ⟨workBs', hwLen, hRes, hm', fun hEq => ?_⟩
  obtain ⟨h0, h1, rm, p, hrm, hP0, hP1, hC0, hC1, hRm, _, _, hI, hO, _, _, hTe⟩ := hAcc hEq
  exact ⟨h0, h1, hP0, hP1, hC0, hC1, hI, hO, fun ⟨hL0, hL1⟩ =>
    evalComb_eq_of_traceEquiv hrm hL0 hL1 (parseRMap_empty_piConsts hRm) hTe⟩

end LeanQbe.T.Examples.Cec.FrontDoor19.Link
