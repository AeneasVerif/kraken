/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.LeanLCNF.LcnfC0BigNum
public import LeanQbe.T.LeanLCNF.Runtime.Spec.BigNum.bn_sub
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
# WP Soundness Proof for `bn_sub` (`Runtime.Proofs.BigNum.bn_sub`)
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

/-- WP soundness proof for `bn_sub` against `bnSubSpec`. -/
public theorem bn_sub_wp (Γ : Env) (hTrim : Γ.Has "bn_trim" bnTrimSpec) :
    ∀ xs m Q X, bnSubSpec xs m Q X → Func.wp Γ bn_sub_body xs m Q X := by
  intro ⟨a, na, b, nb, out, ⟨⟩⟩ m Q X ⟨aXs, bXs, outXs, R, hna, hnb, hnout, hba, hm, hQ⟩
  have haLenMax : aXs.length ≤ 2 ^ 61 := by
    rw [sep_assoc, sep_assoc] at hm; exact array64_length_le_pow61 hm
  have hbLenMax : bXs.length ≤ 2 ^ 61 := by
    rw [sep_comm (array64 a aXs), sep_assoc, sep_assoc] at hm; exact array64_length_le_pow61 hm
  have hoLenMax : outXs.length ≤ 2 ^ 61 := array64_length_le_pow61 (sep_pick3_4 hm)
  unfold Func.wp bn_sub_body
  sym =>
    fsteps_nogrp
    · tactic =>
        have hna0 : na.toNat = 0 := by c0_bv_omega
        have hdiff0 : limbsVal (aXs.take na.toNat) - limbsVal (bXs.take nb.toNat) = 0 := by
          rw [hna0, limbsVal_take_zero]; omega
        simpa [hdiff0, limbLenNat_zero, limbsVal_take_zero] using
          hQ outXs m rfl (by rw [hdiff0, limbLenNat_zero]; exact Nat.zero_le _)
            (by rw [hdiff0, limbLenNat_zero, limbsVal_take_zero]) hm
    · tactic =>
        have hnaPos : 0 < na.toNat := by c0_bv_omega
        refine wp_pair_up_loop 0 na.toNat na.isLt (α := List (BitVec 64))
          (fun i borrow outXs' mL => outXs'.length = outXs.length ∧
            limbsVal (outXs'.take i) + limbsVal (bXs.take (min i nb.toNat)) =
              limbsVal (aXs.take i) + (if borrow then 1 else 0) * 2 ^ (64 * i) ∧
            (array64 out outXs' ⋆ (array64 a aXs ⋆ array64 b bXs ⋆ R)) mL)
          (fun J hJ => by
            sym =>
              fsteps
              tactic =>
                exact hJ false outXs m (Nat.zero_le _)
                  ⟨rfl, by rw [limbsVal_take_zero]; rfl, sep_pick3_4 hm⟩)
          ?_
        intro J i borrow outXs' mL hiLe hiLt64 hiToNat ⟨hlenOut', hDiffInv, hmL⟩ hRec
        let vbRef := if hb : i < nb.toNat then bXs[i]'(Nat.lt_of_lt_of_le hb hnb) else 0#64
        simp only [Blocks.get]
        sym =>
          fsteps_nogrp
          · tactic =>
              have hlt : i < na.toNat := by c0_bv_omega
              have hi8 : (BitVec.ofNat 64 i * 8#64).toNat / 8 = i := by
                rw [bv64_mul8_toNat, hiToNat, Nat.mod_eq_of_lt (by omega),
                  Nat.mul_div_right _ (by decide)]
              refine wp_join_tup _ _ (fun p m1 => p.1 = vbRef ∧ m1 = mL) ?_ ?_
              · rintro ⟨vb, ⟨⟩⟩ m1 ⟨hvb, hm1⟩
                dsimp only at hvb hm1; rw [hvb, hm1] at *
                sym =>
                  fsteps
                  tactic =>
                    let va0 := aXs[i]'(Nat.lt_of_lt_of_le hlt hna)
                    rename_i mPost pk hpk_eq hpkLen hmPost
                    rw [hpk_eq] at hmPost
                    simp only [hi8] at hmPost ⊢
                    refine hRec _ (outXs'.set i (va0 - vbRef - BitVec.ofNat 64 borrow.toNat))
                      mPost hlt ⟨by simp [hlenOut'], ?_, sep_cast hmPost (by ac_rfl)⟩
                    rw [limbsVal_take_set_succ outXs' _ (by omega),
                      limbsVal_take_min_succ bXs hnb,
                      limbsVal_take_succ (Nat.lt_of_lt_of_le hlt hna)]
                    exact subb_limbs_step hDiffInv (bv64_subb_eq va0 vbRef borrow)
              · intro Jb hJb
                sym =>
                  fsteps
                  · tactic =>
                      have hiB : i < nb.toNat := by c0_bv_omega
                      simp only [hi8]
                      exact hJb (bXs[i]'(Nat.lt_of_lt_of_le hiB hnb), ()) mL
                        ⟨by simp [vbRef, hiB], rfl⟩
                  · tactic =>
                      have hniB : ¬ i < nb.toNat := by c0_bv_omega
                      exact hJb (0#64, ()) mL ⟨by simp [vbRef, hniB], rfl⟩
          · tactic =>
              have hiEq : i = na.toNat := by c0_bv_omega
              subst hiEq
              have hBMinEq : limbsVal (bXs.take (min na.toNat nb.toNat)) =
                  limbsVal (bXs.take nb.toNat) := by
                by_cases hleNb : nb.toNat ≤ na.toNat
                · rw [Nat.min_eq_right hleNb]
                · rw [Nat.min_eq_left (by omega)]
                  exact limbsVal_take_eq_of_lt_pow (by omega) hnb
                    (Nat.lt_of_le_of_lt hba (limbsVal_take_lt_pow aXs na.toNat))
              rw [hBMinEq, show (if borrow = true then 1 else 0) * 2 ^ (64 * na.toNat) =
                if borrow = true then 2 ^ (64 * na.toNat) else 0 by
                  cases borrow <;> simp] at hDiffInv
              have hDiffExact : limbsVal (outXs'.take na.toNat) =
                  limbsVal (aXs.take na.toNat) - limbsVal (bXs.take nb.toNat) :=
                (sub_borrow_false_of_le (limbsVal_take_lt_pow outXs' na.toNat) hba hDiffInv).2
              rw [← bv64_ofNat_toNat na]
              exact bn_trim_tail_wp hTrim na.isLt (by omega) hmL hDiffExact fun hLenLe hTakeEq =>
                hQ outXs' mL hlenOut' (by rw [hlenOut'] at hLenLe; exact hLenLe)
                  hTakeEq (sep_unpick3_4 (by simpa [sep_assoc] using hmL))

end LeanQbe.T.LeanLCNF.Runtime.Proofs.BigNum
