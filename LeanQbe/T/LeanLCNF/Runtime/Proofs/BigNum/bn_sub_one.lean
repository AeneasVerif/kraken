/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.LeanLCNF.LcnfC0BigNum
public import LeanQbe.T.LeanLCNF.Runtime.Spec.BigNum.bn_sub_one
public import LeanQbe.T.LeanLCNF.Runtime.Spec.BigNum.bn_trim
import LeanQbe.T.LeanLCNF.Runtime.Proofs.BigNum.L2bHelpers
import LeanQbe.T.LeanLCNF.Runtime.Proofs.Lib.BigNum
import LeanQbe.T.LeanLCNF.Runtime.Proofs.Lib.BigNumMath
import LeanQbe.T.Logic.C0HeadStep
import LeanQbe.T.Logic.ControlComb
import LeanQbe.T.Logic.ProofKit
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper

/-!
# WP Soundness Proof for `bn_sub_one` (`Runtime.Proofs.BigNum.bn_sub_one`)
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.LeanLCNF.Runtime.Proofs.BigNum

open Std Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.C0Step
open LeanQbe.T.ProofKit
open LeanQbe.T.ProofUtil
open LeanQbe.T.LeanLCNF
open LeanQbe.T.LeanLCNF.Runtime.Ref
open LeanQbe.T.LeanLCNF.Runtime.Spec.BigNum
open LeanQbe.T.LeanLCNF.Runtime.Proofs.Lib
open scoped LeanQbe.T.FC

/-- WP soundness proof for `bn_sub_one` against `bnSubOneSpec`. -/
public theorem bn_sub_one_wp (Γ : Env) (hTrim : Γ.Has "bn_trim" bnTrimSpec) :
    ∀ xs m Q X, bnSubOneSpec xs m Q X → Func.wp Γ bn_sub_one_body xs m Q X := by
  intro ⟨a, na, out, ⟨⟩⟩ m Q X ⟨aXs, outXs, R, hna, hnout, hposOrZero, hm, hQ⟩
  have haLenMax : aXs.length ≤ 2 ^ 61 := array64_length_le_pow61 (sep_cast hm (sep_assoc _ _ _))
  have hoLenMax : outXs.length ≤ 2 ^ 61 := array64_length_le_pow61 (sep_pick2_3 hm)
  unfold Func.wp bn_sub_one_body
  sym =>
    fsteps_nogrp
    · tactic =>
        have hna0 : na.toNat = 0 := by c0_bv_omega
        have hdiff0 : limbsVal (aXs.take na.toNat) - 1 = 0 := by
          rw [hna0, limbsVal_take_zero]
        simpa [hdiff0, limbLenNat_zero, limbsVal_take_zero] using
          hQ outXs m rfl (by rw [hdiff0, limbLenNat_zero]; exact Nat.zero_le _)
            (by rw [hdiff0, limbLenNat_zero, limbsVal_take_zero]) hm
    · tactic =>
        have hnaPos : 0 < na.toNat := by c0_bv_omega
        have haGe1 : 1 ≤ limbsVal (aXs.take na.toNat) := by
          rcases hposOrZero with h0 | h1 <;> omega
        refine wp_pair_up_loop 0 na.toNat na.isLt (α := List (BitVec 64))
          (fun i borrow outXs' mL => outXs'.length = outXs.length ∧
            limbsVal (outXs'.take i) + 1 =
              limbsVal (aXs.take i) + (if borrow then 1 else 0) * 2 ^ (64 * i) ∧
            (array64 out outXs' ⋆ (array64 a aXs ⋆ R)) mL)
          (fun J hJ => by
            sym =>
              fsteps
              tactic =>
                exact hJ true outXs m (Nat.zero_le _)
                  ⟨rfl, by rw [limbsVal_take_zero]; rfl, sep_pick2_3 hm⟩)
          ?_
        intro J i borrow outXs' mL hiLe hiLt64 hiToNat ⟨hlenOut', hDiffInv, hmL⟩ hRec
        simp only [Blocks.get]
        sym =>
          fsteps
          · tactic =>
              have hlt : i < na.toNat := by c0_bv_omega
              have hi8 : (BitVec.ofNat 64 i * 8#64).toNat / 8 = i := by
                rw [bv64_mul8_toNat, hiToNat, Nat.mod_eq_of_lt (by omega),
                  Nat.mul_div_right _ (by decide)]
              let va := aXs[i]'(Nat.lt_of_lt_of_le hlt hna)
              let d := va - 0#64 - BitVec.ofNat 64 (Bool.toNat borrow)
              rename_i mPost pk hpk_eq hpkLen hmPost
              rw [hpk_eq] at hmPost
              simp only [hi8] at hmPost ⊢
              rw [show BitVec.toNat 0 = 0 from rfl]
              refine hRec _ (outXs'.set i d) mPost hlt ⟨by simp [hlenOut'], ?_, hmPost⟩
              rw [limbsVal_take_set_succ outXs' d (by omega),
                limbsVal_take_succ (Nat.lt_of_lt_of_le hlt hna)]
              have hstep := subb_limbs_step hDiffInv (bv64_subb_eq va 0#64 borrow)
              rwa [show (0#64 : BitVec 64).toNat = 0 from rfl, Nat.mul_zero, Nat.add_zero] at hstep
          · tactic =>
              have hiEq : i = na.toNat := by c0_bv_omega
              subst hiEq
              rw [show (if borrow = true then 1 else 0) * 2 ^ (64 * na.toNat) =
                if borrow = true then 2 ^ (64 * na.toNat) else 0 by
                  cases borrow <;> simp] at hDiffInv
              have hDiffExact : limbsVal (outXs'.take na.toNat) =
                  limbsVal (aXs.take na.toNat) - 1 :=
                (sub_one_borrow_false_of_pos (limbsVal_take_lt_pow outXs' na.toNat)
                  haGe1 hDiffInv).2
              rw [← bv64_ofNat_toNat na]
              exact bn_trim_tail_wp hTrim na.isLt (by omega) hmL hDiffExact fun hLenLe hTakeEq =>
                hQ outXs' mL hlenOut' (by rw [hlenOut'] at hLenLe; exact hLenLe)
                  hTakeEq (sep_unpick2_3 hmL)

end LeanQbe.T.LeanLCNF.Runtime.Proofs.BigNum
