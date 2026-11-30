/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.LeanLCNF.Runtime.Spec.BigNum.bn_dec_nat
public import LeanQbe.T.LeanLCNF.Runtime.Spec.Rt.lcnf_dec_ref_cold
public import LeanQbe.T.LeanLCNF.LcnfC0BigNum
import LeanQbe.T.LeanLCNF.Runtime.Proofs.BigNum.LimbHelpers
import LeanQbe.T.LeanLCNF.Runtime.Proofs.Lib.RtHeap
import LeanQbe.T.LeanLCNF.Runtime.Proofs.Lib.RtState
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.ProofKit

/-!
# WP Soundness Proof for `bn_dec_nat` (`Runtime.Proofs.BigNum.bn_dec_nat`)
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.LeanLCNF.Runtime.Proofs.BigNum

open LeanQbe.T
open LeanQbe.T.FC
open scoped LeanQbe.T.FC
open LeanQbe.T.ProofKit
open LeanQbe.T.LeanLCNF
open LeanQbe.T.LeanLCNF.Runtime.Spec
open LeanQbe.T.LeanLCNF.Runtime.Spec.Rt
open LeanQbe.T.LeanLCNF.Runtime.Spec.BigNum
open LeanQbe.T.LeanLCNF.Runtime.Proofs.Lib

private theorem rc_signExtend_toInt (rc : BitVec 32) :
    (BitVec.signExtend 64 rc).toInt = rc.toInt := by
  rw [BitVec.toInt_signExtend]
  simp only [Nat.min_eq_right (by decide : 32 ≤ 64)]
  have hge : -2 ^ (32 - 1) ≤ rc.toInt := BitVec.le_toInt rc
  have hlt : rc.toInt < 2 ^ (32 - 1) := BitVec.toInt_lt
  have hpow31 : (2 : Int) ^ (32 - 1) = 2147483648 := by decide
  rw [hpow31] at hge hlt
  rw [Int.bmod, show (↑(2 ^ 32 : Nat) : Int) = 4294967296 from by decide]
  dsimp only
  split <;> omega

/-- `Γ`-parametric WP soundness proof for `bn_dec_nat` against `bnDecNatSpec`. -/
public theorem bn_dec_nat_wp (Γ : Env)
    (hDecCold : Γ.Has "lcnf_dec_ref_cold" lcnfDecRefColdSpec) :
    ∀ xs m Q X, bnDecNatSpec xs m Q X → Func.wp Γ bn_dec_nat.body xs m Q X := by
  rintro ⟨rt, x, ⟨⟩⟩ m Q X h
  dsimp only [Func.wp, bn_dec_nat, bn_dec_nat_body]
  dsimp only [bnDecNatSpec] at h
  split at h
  · rename_i hx1
    sym =>
      fstep
      fsteps_nogrp
  · rename_i hx1
    have hx0 : (x &&& 1#64) = 0#64 := Classical.not_not.mp hx1
    obtain ⟨st, objs, R, hcap, hm, ⟨obj, hIn, haddr⟩, hwf, hclosed, hrc, hQ⟩ := h
    obtain ⟨idx, hlt, heq⟩ := List.mem_iff_getElem.mp hIn
    have hwfObj : obj.Wf := hwf obj hIn
    have hrc32 : obj.header.setWidth 32 = obj.rc := LcnfObj.header_setWidth32 obj hwfObj
    rw [lcnfHeap_focus objs hlt, heq, lcnfObjMem_eq_header_tail] at hm
    rw [haddr] at hm
    sym =>
      fsteps
      · ftactic =>
          have hgt1 : 1 < obj.rc.toInt := by
            have hc1 : (BitVec.ofNat 64 1).slt (BitVec.signExtend 64 obj.rc) = true := by
              rw [← hrc32]; assumption
            rw [BitVec.slt] at hc1
            simp only [decide_eq_true_eq, rc_signExtend_toInt] at hc1
            exact hc1
          have hsw : BitVec.setWidth 32 (BitVec.signExtend 64
              (BitVec.setWidth 32 obj.header) - 1#64) =
              BitVec.ofNat 32 (obj.rc.toNat - 1) := by
            rw [hrc32]
            apply BitVec.eq_of_toNat_eq
            have hmsb : obj.rc.msb = false := by
              have hc := BitVec.toInt_eq_msb_cond obj.rc
              cases hm0 : obj.rc.msb <;> rw [hm0] at hc <;> simp at hc <;> omega
            have hc := BitVec.toInt_eq_msb_cond obj.rc
            rw [hmsb] at hc; simp only [Bool.false_eq_true, ↓reduceIte] at hc
            have hlt := obj.rc.isLt
            have hse : (BitVec.signExtend 64 obj.rc).toNat = obj.rc.toNat := by
              have hcon := BitVec.toInt_eq_msb_cond (BitVec.signExtend 64 obj.rc)
              rw [rc_signExtend_toInt] at hcon
              have h64 : (BitVec.signExtend 64 obj.rc).toNat < 2 ^ 64 :=
                (BitVec.signExtend 64 obj.rc).isLt
              cases hms : (BitVec.signExtend 64 obj.rc).msb
              · rw [hms] at hcon
                simp only [Bool.false_eq_true, ↓reduceIte] at hcon
                omega
              · rw [hms] at hcon
                simp only [↓reduceIte] at hcon
                omega
            rw [BitVec.toNat_setWidth, BitVec.toNat_sub, hse, BitVec.toNat_ofNat,
              BitVec.toNat_ofNat]
            have hsubNat : (2 ^ 64 - 1 % 2 ^ 64 + obj.rc.toNat) % 2 ^ 64 = obj.rc.toNat - 1 := by
              omega
            rw [hsubNat, Nat.mod_eq_of_lt (by omega)]
          have hhdr : (obj.header &&& 18446744069414584320#64 |||
              BitVec.setWidth 64 (BitVec.setWidth 32 (BitVec.signExtend 64
                (BitVec.setWidth 32 obj.header) - 1#64))) =
              (obj.withRc (obj.rc - 1#32)).header := by
            rw [hsw]
            exact LcnfObj.header_dec_rc obj hwfObj hgt1
          refine hQ st (objs.set idx (obj.withRc (obj.rc - 1#32))) _
            (Or.inr (Or.inr (Or.inl ⟨hx0, idx, hlt, by rw [heq]; exact haddr,
              by rw [heq]; exact hgt1, rfl, by rw [heq]⟩))) ?_
          have hlt' : idx < (objs.set idx (obj.withRc (obj.rc - 1#32))).length := by simp [hlt]
          rw [lcnfHeap_focus (objs.set idx (obj.withRc (obj.rc - 1#32))) hlt',
            List.getElem_set_self hlt', List.take_set_of_le (Nat.le_refl _),
            List.drop_set_of_lt (Nat.lt_succ_self _), lcnfObjMem_eq_header_tail,
            show (obj.withRc (obj.rc - 1#32)).addr = obj.addr from rfl,
            show lcnfObjMemTail (obj.withRc (obj.rc - 1#32)) = lcnfObjMemTail obj from rfl,
            haddr, ← hhdr]
          framecalc
      · ftactic =>
          rw [← haddr, ← lcnfObjMem_eq_header_tail, ← heq, ← lcnfHeap_focus objs hlt] at hm
          have hrc1 : obj.rc = 1#32 := by
            have hc1 : BitVec.signExtend 64 (BitVec.setWidth 32 obj.header) =
                BitVec.ofNat 64 1 := by assumption
            rw [hrc32] at hc1
            apply BitVec.eq_of_toInt_eq
            rw [← rc_signExtend_toInt, hc1]; rfl
        fcall hDecCold
        · fsteps
          ftactic =>
            exact hQ _ _ _ (Or.inr (Or.inr (Or.inr
              ⟨hx0, by assumption, by assumption, by assumption⟩))) (by framecalc)
        · ftactic => exact hrc obj hIn haddr hrc1
      · ftactic =>
          rw [← haddr, ← lcnfObjMem_eq_header_tail, ← heq, ← lcnfHeap_focus objs hlt] at hm
          have hnn : 0 ≤ obj.rc.toInt := hwfObj.2.2.1
          have hle1 : obj.rc.toInt ≤ 1 := by
            have hns : (BitVec.ofNat 64 1).slt (BitVec.signExtend 64
                (BitVec.setWidth 32 obj.header)) = false := by assumption
            rw [hrc32, BitVec.slt] at hns
            simp only [decide_eq_false_iff_not, rc_signExtend_toInt] at hns
            change ¬ ((1 : Int) < obj.rc.toInt) at hns
            omega
          have hne1 : obj.rc ≠ 1#32 := by
            intro h1
            have hne : ¬ BitVec.signExtend 64 (BitVec.setWidth 32 obj.header) =
                BitVec.ofNat 64 1 := by assumption
            rw [hrc32, h1] at hne
            exact hne rfl
          have hrc0 : obj.rc = 0#32 := by
            apply BitVec.eq_of_toInt_eq
            have hneI : obj.rc.toInt ≠ 1 := fun h1 =>
              hne1 (BitVec.eq_of_toInt_eq h1)
            change obj.rc.toInt = 0
            omega
          exact hQ st objs m (Or.inr (Or.inl ⟨hx0, obj, hIn, haddr, hrc0, rfl, rfl⟩)) hm

end LeanQbe.T.LeanLCNF.Runtime.Proofs.BigNum
