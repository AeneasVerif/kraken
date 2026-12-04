/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.LeanLCNF.LcnfC0Containers
public import LeanQbe.T.LeanLCNF.Runtime.Spec.Containers.lcnf_array_push
public import LeanQbe.T.LeanLCNF.Runtime.Spec.Containers.r2_ensure_excl_array
import LeanQbe.T.LeanLCNF.Runtime.Proofs.Containers.L3bHelpers
import LeanQbe.T.LeanLCNF.Runtime.Proofs.Lib.Containers
import LeanQbe.T.LeanLCNF.Runtime.Proofs.Lib.Cow
import LeanQbe.T.Logic.C0StepRules
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
meta import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import Kraken.Separation

/-!
# WP Soundness Proof for `lcnf_array_push` (`Runtime.Proofs.Containers.lcnf_array_push`)
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.LeanLCNF.Runtime.Proofs.Containers

open Std Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.C0Step
open LeanQbe.T.ProofUtil
open scoped LeanQbe.T.FC
open LeanQbe.T.LeanLCNF.Runtime.Spec
open LeanQbe.T.LeanLCNF.Runtime.Spec.Containers
open LeanQbe.T.LeanLCNF.Runtime.Proofs.Lib

/-- `Γ`-parametric WP soundness proof for `lcnf_array_push` against `lcnfArrayPushSpec`. -/
public theorem lcnf_array_push_wp (Γ : Env)
    (hexcl : Γ.Has "r2_ensure_excl_array" r2EnsureExclArraySpec) :
    ∀ xs m Q X, lcnfArrayPushSpec xs m Q X → Func.wp Γ lcnf_array_push_body xs m Q X := by
  intro ⟨rt, arr, v, ⟨⟩⟩ m Q X
    ⟨st, arrObj, childObjs, R, haddr, hcanon, hwfChild, hm, hchildOk, hPost⟩
  subst haddr
  dsimp only [Func.wp, lcnf_array_push_body]
  refine wp_call_of_spec _ _ (hexcl _ _ _ _ ?_)
  dsimp only [r2EnsureExclArraySpec, vals, Tup.map, Arg.val]
  refine ⟨st, arrObj, childObjs, R, rfl, hcanon, hwfChild, hm, hchildOk, ?_⟩
  by_cases hpanic : arrObj.cap ≤ arrObj.fields.length ∧ arrMaxCap ≤ arrObj.cap
  · have hpan1 : (1 : BitVec 64) ≠ 0#64 ∧ arrObj.cap ≤ arrObj.fields.length ∧
        arrMaxCap ≤ arrObj.cap := ⟨by decide, hpanic⟩
    rw [ite_eq_left_of_eq_true _ _ (eq_true hpanic)] at hPost
    rw [ite_eq_left_of_eq_true _ _ (eq_true hpan1)]
    exact hPost
  · have hnp1 : ¬ ((1 : BitVec 64) ≠ 0#64 ∧ arrObj.cap ≤ arrObj.fields.length ∧
        arrMaxCap ≤ arrObj.cap) := fun ⟨_, h1, h2⟩ => hpanic ⟨h1, h2⟩
    rw [ite_eq_right_of_eq_false _ _ (eq_false hpanic)] at hPost
    rw [ite_eq_right_of_eq_false _ _ (eq_false hnp1)]
    rcases hPost with ⟨hav, hk⟩
    have h1eq : (1 : BitVec 64) = 1#64 := rfl
    refine ⟨?_, ?_⟩
    · intro hneed
      rcases hneed with hne | ⟨_, hge⟩
      · exact hav (Or.inl hne)
      · exact hav (Or.inr hge)
    · intro r st' childObjs' m1 hr0 hr8 hpr1 hrem1 hfp1 hout hm1
      rw [h1eq] at hout
      rcases hout with ⟨_, hcanPre, hltCap, haddr1, hrc1Br, hrcNeBr⟩
      let newCap := arrEnsureCap arrObj.fields.length arrObj.cap 1#64
      let rPre := mkArrObj r 1#32 newCap arrObj.fields
      let oldKeep := if arrObj.rc = 1#32 then emp
        else lcnfObjMem (arrObj.withRc (decNonExclRc arrObj.rc))
      have hm1Pre : (lcnfObjMem rPre ⋆ (rtC0Inv rt st' ⋆ oldKeep ⋆ lcnfHeap childObjs' ⋆ R)) m1 :=
        by dsimp only [rPre, oldKeep]; exact sep_cast hm1 (by ac_rfl)
      have hm1S := lcnfObjMem_array_elim hcanPre hm1Pre
      dsimp only [rPre, mkArrObj] at hm1S
      have hlenCap : arrObj.fields.length < newCap := hltCap (by decide)
      have hcapMax : newCap ≤ arrMaxCap := hcanPre.2.2.2.2.2.2.2
      have hfit8 : 8 * (newCap - arrObj.fields.length) ≤ 2 ^ 64 := by
        unfold arrMaxCap at hcapMax; omega
      have hge8 : 8 ≤ 8 * (newCap - arrObj.fields.length) := by omega
      have hmReg : (region (r + BitVec.ofNat 64 (24 + 8 * arrObj.fields.length))
            (8 * (newCap - arrObj.fields.length)) ⋆
          (cell64 r (mkArrObj r 1#32 newCap arrObj.fields).header ⋆
            cell64 (r + 8#64) (BitVec.ofNat 64 arrObj.fields.length) ⋆
            cell64 (r + 16#64) (BitVec.ofNat 64 newCap) ⋆
            array64 (r + 24#64) arrObj.fields ⋆
            rtC0Inv rt st' ⋆ oldKeep ⋆ lcnfHeap childObjs' ⋆ R)) m1 := sep_cast hm1S (by ac_rfl)
      obtain ⟨wSlot, hmSlot⟩ := region_pop_cell64 hge8 hfit8 hmReg
      have hlen64 := hcanPre.len_lt_64
      have hlenLt64 : arrObj.fields.length < 2 ^ 64 := by
        simp only [mkArrObj] at hlen64; exact hlen64
      have hslotAddr : r + 24 + 8 * BitVec.ofNat 64 arrObj.fields.length =
          r + BitVec.ofNat 64 (24 + 8 * arrObj.fields.length) := by
        change r + 24#64 + 8#64 * BitVec.ofNat 64 arrObj.fields.length = _
        rw [bv64_8mul_eq_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlenLt64, ptr_add_24_mul8]
      clear hm1 hm1Pre hm1S hmReg
      sym =>
        fsteps
        tactic =>
          let newFields := arrObj.fields ++ [v]
          let rObj := mkArrObj r 1#32 newCap newFields
          have hlenNew : newFields.length = arrObj.fields.length + 1 := by simp [newFields]
          have hcanNew : ArrCanon rObj :=
            mkArrObj_canon hr0 hr8 (by decide) (by rw [hlenNew]; exact hlenCap) hcapMax
          refine hk r st' childObjs' _ hr0 hr8 hpr1 hrem1
            (fun h1 hlt => ⟨haddr1 h1 (Or.inr hlt), hfp1 h1 (Or.inr hlt)⟩)
            hcanNew (fun h1 => (hrc1Br h1).1) (fun hne => (hrcNeBr hne).1) ?_
          rw [show (rtC0Inv rt st' ⋆ lcnfObjMem rObj ⋆ oldKeep ⋆ lcnfHeap childObjs' ⋆ R) =
              (lcnfObjMem rObj ⋆ (rtC0Inv rt st' ⋆ oldKeep ⋆ lcnfHeap childObjs' ⋆ R)) by ac_rfl]
          apply mkArrObj_mem_of_parts
          have hbvAdd : BitVec.ofNat 64 arrObj.fields.length + 1#64 =
              BitVec.ofNat 64 newFields.length := by
            rw [hlenNew]; apply BitVec.eq_of_toNat_eq
            simp [BitVec.toNat_add, BitVec.toNat_ofNat]
          have hregAddr : r + BitVec.ofNat 64 (24 + 8 * newFields.length) =
              r + BitVec.ofNat 64 (24 + 8 * arrObj.fields.length) + 8#64 := by
            rw [hlenNew]; apply BitVec.eq_of_toNat_eq
            simp [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
          have hregSz : 8 * (newCap - newFields.length) =
              8 * (newCap - arrObj.fields.length) - 8 := by rw [hlenNew]; omega
          have hs1 : array64 (r + 24#64 + BitVec.ofNat 64 (8 * arrObj.fields.length)) [v] =
              cell64 (r + BitVec.ofNat 64 (24 + 8 * arrObj.fields.length)) v := by
            rw [ptr_add_24_mul8]; simp [array64, sep_emp]
          have hhdr : rObj.header = (mkArrObj r 1#32 newCap arrObj.fields).header := rfl
          dsimp only [newFields]
          rw [array64_append, hs1, hregAddr, hregSz, ← hbvAdd, hhdr]
          framecalc

end LeanQbe.T.LeanLCNF.Runtime.Proofs.Containers
