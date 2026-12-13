/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.LeanLCNF.LcnfC0Containers
public import LeanQbe.T.LeanLCNF.Runtime.Spec.Containers
import LeanQbe.T.LeanLCNF.Runtime.Proofs.Containers.L3aHelpers
import LeanQbe.T.LeanLCNF.Runtime.Proofs.Lib.Containers
import Kraken.Separation
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
meta import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper

/-!
# WP Soundness Proof for `r2_inc_obj` (`Runtime.Proofs.Containers.r2_inc_obj`)
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.LeanLCNF.Runtime.Proofs.Containers

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.ProofUtil
open scoped LeanQbe.T.FC
open LeanQbe.T.LeanLCNF.Runtime.Spec
open LeanQbe.T.LeanLCNF.Runtime.Spec.Containers
open LeanQbe.T.LeanLCNF.Runtime.Proofs.Lib

/-- `Γ`-parametric WP soundness proof for `r2_inc_obj` against `r2IncObjSpec`. -/
public theorem r2_inc_obj_wp (Γ : Env) :
    ∀ xs m Q X, r2IncObjSpec xs m Q X → Func.wp Γ r2_inc_obj_body xs m Q X := by
  intro ⟨o, ⟨⟩⟩ m Q X hPre
  dsimp only [Func.wp, r2_inc_obj_body, r2IncObjSpec] at hPre ⊢
  by_cases hnull : o = 0#64 ∨ (o &&& 1#64) ≠ 0#64
  · rw [ite_eq_left hnull] at hPre
    sym =>
      fsteps
      all_goals tactic =>
        (first | exact hPre | (exfalso; rcases hnull with h0 | h1 <;> contradiction))
  · rw [ite_eq_right hnull] at hPre
    rcases hPre with ⟨obj, R, rfl, hwf, hm, hk⟩
    obtain ⟨body, hbody, hbodyW⟩ := lcnfObjMem_header_body obj
    rw [hbody] at hm
    obtain ⟨hmask, hrcLt2p31⟩ := obj_rc_mask_toNat obj hwf
    sym =>
      fsteps
      · tactic =>
          have hc := ‹(obj.header &&& 4294967295).toNat < BitVec.toNat 2147483647›
          change (obj.header &&& 4294967295#64).toNat < 2147483647 at hc
          rw [hmask] at hc
          have hltInt : obj.rc.toInt < 2147483647 := by
            rw [BitVec.toInt_eq_toNat_cond]; split <;> omega
          have hpos : 0 < obj.rc.toInt := by
            have hne := ‹obj.header &&& 4294967295 ≠ 0›
            change obj.header &&& 4294967295#64 ≠ 0#64 at hne
            have hneN : obj.rc.toNat ≠ 0 :=
              fun h => hne (BitVec.eq_of_toNat_eq (by rw [hmask, h]; rfl))
            rw [BitVec.toInt_eq_toNat_cond]; split <;> omega
          rw [show incRcVal obj.rc = obj.rc + 1#32 by simp [incRcVal, hpos, hltInt]]
          have hadd := (RtCommon.lcnfObjHeader_add1_wf obj hwf hltInt).symm
          dsimp only [LcnfObj.withRc] at hadd ⊢
          rw [hbodyW (obj.rc + 1#32), hadd]
          framecalc
      · tactic =>
          have hc := ‹¬ (obj.header &&& 4294967295).toNat < BitVec.toNat 2147483647›
          change ¬ (obj.header &&& 4294967295#64).toNat < 2147483647 at hc
          rw [hmask] at hc
          have hgeInt : ¬ obj.rc.toInt < 2147483647 := by
            rw [BitVec.toInt_eq_toNat_cond]; split <;> omega
          rw [show incRcVal obj.rc = obj.rc by simp [incRcVal, hgeInt],
            show obj.withRc obj.rc = obj by cases obj; rfl, hbody]
          framecalc
      · tactic =>
          have hc := ‹obj.header &&& 4294967295 = 0›
          change obj.header &&& 4294967295#64 = 0#64 at hc
          have hrc0 : obj.rc = 0#32 := BitVec.eq_of_toNat_eq (by rw [← hmask, hc]; rfl)
          rw [show incRcVal obj.rc = obj.rc by simp [incRcVal, hrc0],
            show obj.withRc obj.rc = obj by cases obj; rfl, hbody]
          framecalc

end LeanQbe.T.LeanLCNF.Runtime.Proofs.Containers
