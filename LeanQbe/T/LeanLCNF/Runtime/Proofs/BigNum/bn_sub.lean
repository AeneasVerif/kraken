/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.LeanLCNF.LcnfC0BigNum
public import LeanQbe.T.LeanLCNF.Runtime.Spec.BigNum.bn_sub
public import LeanQbe.T.LeanLCNF.Runtime.Spec.BigNum.bn_trim
import LeanQbe.T.LeanLCNF.Runtime.Proofs.BigNum.L2bHelpers
import LeanQbe.T.LeanLCNF.Runtime.Proofs.BigNum.MulMath
import LeanQbe.T.LeanLCNF.Runtime.Proofs.Lib.BigNum
import LeanQbe.T.LeanLCNF.Runtime.Proofs.Lib.BigNumMath
import LeanQbe.T.Logic.ProofKit
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.LeanLCNF.Runtime.Proofs.Lib.GrindAttr
meta import LeanQbe.T.LeanLCNF.Runtime.Proofs.BigNum.L2bHelpers

/-!
# WP Soundness Proof for `bn_sub` (`Runtime.Proofs.BigNum.bn_sub`)
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.canonAddr true
set_option framecalc.foldPk true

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
        have hna0 : na = 0#64 := by assumption
        have hdiff0 : limbsVal (aXs.take na.toNat) - limbsVal (bXs.take nb.toNat) = 0 := by
          simp [hna0]
        simpa [hdiff0, limbLenNat_zero, limbsVal_take_zero] using
          hQ outXs m rfl (by rw [hdiff0, limbLenNat_zero]; exact Nat.zero_le _)
            (by rw [hdiff0, limbLenNat_zero, limbsVal_take_zero]) hm
    · tactic =>
        have hnaPos : 0 < na.toNat := bv64_pos_of_ne_zero (by assumption)
        let nmin := min na.toNat nb.toNat
        have hnminLt64 : nmin < 2 ^ 64 := Nat.lt_of_le_of_lt (Nat.min_le_left _ _) na.isLt
        have hnminLeA : nmin ≤ aXs.length := Nat.le_trans (Nat.min_le_left _ _) hna
        have hnminLeB : nmin ≤ bXs.length := Nat.le_trans (Nat.min_le_right _ _) hnb
        have hnminLeNa : nmin ≤ na.toNat := Nat.min_le_left _ _
        refine wp_join_tup _ _ (fun p1 m1 => p1.1 = BitVec.ofNat 64 nmin ∧ m1 = m) ?_ ?_
        · rintro ⟨mnBv, ⟨⟩⟩ m1 ⟨hmnEq, hm1⟩
          dsimp only at hmnEq; subst hmnEq; rw [hm1] at *
          step_pure [wp_let_subb_p2]
          let mn4Bv := BitVec.ofNat 64 nmin &&& 0xfffffffffffffffc#64
          let mn4 := mn4Bv.toNat
          have hmn4Eq : mn4 = nmin - nmin % 4 := by
            dsimp only [mn4, mn4Bv]
            rw [bv64_and_neg4_toNat, ArrayCursorInv.toNat_ofNat_lt hnminLt64]
          have hmn4Dvd : mn4 % 4 = 0 := by omega
          have hmn4Le : mn4 ≤ nmin := by omega
          refine wp_loop_inv
            (fun (ys : Tup Val [.bool, i64]) mL =>
              ∃ iNat outXs', iNat ≤ mn4 ∧ iNat % 4 = 0 ∧ ys.2.1 = BitVec.ofNat 64 iNat ∧
                outXs'.length = outXs.length ∧
                limbsVal (outXs'.take iNat) + limbsVal (bXs.take iNat) =
                  limbsVal (aXs.take iNat) + (if ys.1 then 1 else 0) * 2 ^ (64 * iNat) ∧
                (array64 out outXs' ⋆ (array64 a aXs ⋆ array64 b bXs ⋆ R)) mL)
            (fun (ys : Tup Val [.bool, i64]) _ => mn4 - ys.2.1.toNat)
            (fun J hJ => by
              rw [wp_jump]
              exact hJ (false, 0#64, ()) m ⟨0, outXs, Nat.zero_le _, rfl, rfl, rfl,
                by simp, sep_pick3_4 hm⟩)
            ?_
          rintro J ⟨borrow, iBv, ⟨⟩⟩ mL ⟨iNat, outXs', hiLe, hiDvd, hiEq, hlenOut', hDiffInv, hmL⟩
            hRec
          dsimp only at hiEq; subst hiEq
          have hiLt64 : iNat < 2 ^ 64 := Nat.lt_of_le_of_lt (Nat.le_trans hiLe hmn4Le) hnminLt64
          have hiToNat : (BitVec.ofNat 64 iNat).toNat = iNat := ArrayCursorInv.toNat_ofNat_lt hiLt64
          step_pure [wp_let_subb_p2]
          by_cases hlt4 : iNat < mn4
          · have hultT : (BitVec.ofNat 64 iNat).ult mn4Bv = true := by
              rw [BitVec.ult, decide_eq_true_eq, hiToNat]; exact hlt4
            refine wp_jnz_true hultT ?_
            have hi4Le : iNat + 4 ≤ mn4 := by omega
            have hi4Nmin : iNat + 4 ≤ nmin := Nat.le_trans hi4Le hmn4Le
            have ha3 : iNat + 3 < aXs.length :=
              Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_trans hi4Nmin hnminLeA)
            have hb3 : iNat + 3 < bXs.length :=
              Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_trans hi4Nmin hnminLeB)
            have ho3 : iNat + 3 < outXs'.length :=
              Nat.lt_of_lt_of_le (Nat.lt_succ_self _)
                (Nat.le_trans hi4Nmin (Nat.le_trans hnminLeNa (hlenOut'.symm ▸ hnout)))
            step_pure [wp_let_subb_p2]
            refine wp_load_array64_2r (i := iNat) rfl (idx0_lt_of_add3 ha3) hmL ?_
            step_pure [wp_let_subb_p2]
            refine wp_load_array64_3 (i := iNat) rfl (idx0_lt_of_add3 hb3) hmL ?_
            step_pure [wp_let_subb_p2]
            refine wp_store_array64 (i := iNat) rfl (idx0_lt_of_add3 ho3) hmL fun m1 hm1 => ?_
            step_pure [wp_let_subb_p2]
            refine wp_load_array64_2r (i := iNat + 1) rfl (idx_lt_of_add3 ha3) hm1 ?_
            step_pure [wp_let_subb_p2]
            refine wp_load_array64_3 (i := iNat + 1) rfl (idx_lt_of_add3 hb3) hm1 ?_
            step_pure [wp_let_subb_p2]
            refine wp_store_array64 (i := iNat + 1) rfl
              (by rw [List.length_set]; exact idx_lt_of_add3 ho3) hm1 fun m2 hm2 => ?_
            step_pure [wp_let_subb_p2]
            refine wp_load_array64_2r (i := iNat + 2) rfl (idx_lt_of_add3 ha3) hm2 ?_
            step_pure [wp_let_subb_p2]
            refine wp_load_array64_3 (i := iNat + 2) rfl (idx_lt_of_add3 hb3) hm2 ?_
            step_pure [wp_let_subb_p2]
            refine wp_store_array64 (i := iNat + 2) rfl
              (by simp only [List.length_set]; exact idx_lt_of_add3 ho3) hm2 fun m3 hm3 => ?_
            step_pure [wp_let_subb_p2]; refine wp_load_array64_2r (i := iNat + 3) rfl ha3 hm3 ?_
            step_pure [wp_let_subb_p2]; refine wp_load_array64_3 (i := iNat + 3) rfl hb3 hm3 ?_
            step_pure [wp_let_subb_p2]
            refine wp_store_array64 (i := iNat + 3) rfl (by simp only [List.length_set]; exact ho3)
              hm3 fun m4 hm4 => ?_
            step_pure [wp_let_subb_p2]
            rw [wp_jump]
            dsimp only [Arg.val, vals]
            refine hRec _ m4 ?_ ⟨iNat + 4, _, hi4Le, by omega, rfl, by simp [hlenOut'], ?_, hm4⟩
            · show mn4 - (BitVec.ofNat 64 (iNat + 4)).toNat < mn4 - (BitVec.ofNat 64 iNat).toNat
              rw [hiToNat, ArrayCursorInv.toNat_ofNat_lt (Nat.lt_of_le_of_lt hi4Nmin hnminLt64)]
              omega
            · rw [limbsVal_set4_take outXs' _ _ _ _ (Nat.succ_le_of_lt ho3),
                limbsVal_take_add4 aXs (Nat.succ_le_of_lt ha3),
                limbsVal_take_add4 bXs (Nat.succ_le_of_lt hb3)]
              exact subb_limbs_step4 hDiffInv (p2_subb_nat _ _ _) (p2_subb_nat _ _ _)
                (p2_subb_nat _ _ _) (p2_subb_nat _ _ _)
          · have hiEqMn4 : iNat = mn4 := Nat.le_antisymm hiLe (Nat.le_of_not_lt hlt4)
            subst hiEqMn4
            have hultF : (BitVec.ofNat 64 mn4).ult mn4Bv = false := by
              rw [BitVec.ult, decide_eq_false_iff_not, hiToNat]; exact Nat.lt_irrefl _
            refine wp_jnz_false hultF ?_
            refine wp_pair_up_loop mn4 na.toNat na.isLt (α := List (BitVec 64))
              (fun i brL outXsT mT => outXsT.length = outXs.length ∧
                limbsVal (outXsT.take i) + limbsVal (bXs.take (min i nb.toNat)) =
                  limbsVal (aXs.take i) + (if brL then 1 else 0) * 2 ^ (64 * i) ∧
                (array64 out outXsT ⋆ (array64 a aXs ⋆ array64 b bXs ⋆ R)) mT)
              (fun Jt hJt => by
                rw [wp_jump]
                refine hJt borrow outXs' mL (Nat.le_trans hmn4Le hnminLeNa) ⟨hlenOut', ?_, hmL⟩
                rw [Nat.min_eq_left (Nat.le_trans hmn4Le (Nat.min_le_right _ _))]
                exact hDiffInv)
              ?_
            intro Jt i brL outXsT mT hiLeT _ hiToNatT ⟨hlenOutT, hDiffInvT, hmT⟩ hRecT
            let vbRef := if hb : i < nb.toNat then bXs[i]'(Nat.lt_of_lt_of_le hb hnb) else 0#64
            dsimp only [Blocks.get_here]
            sym =>
              fsteps_nogrp
              · tactic =>
                  have hlt : i < na.toNat :=
                    hiToNatT ▸ (by assumption : (BitVec.ofNat 64 i).toNat < na.toNat)
                  refine wp_join_tup _ _ (fun p m1 => p.1 = vbRef ∧ m1 = mT) ?_ ?_
                  · rintro ⟨vb, ⟨⟩⟩ m1 ⟨hvb, hm1⟩
                    dsimp only at hvb hm1; rw [hvb, hm1] at *
                    sym =>
                      fsteps
                      tactic =>
                        let va0 := aXs[i]'(Nat.lt_of_lt_of_le hlt hna)
                        rename_i mPost pk hpk_eq _ hmPost
                        subst hpk_eq
                        rw [← sep_assoc (array64 a aXs)] at hmPost
                        refine hRecT _ (outXsT.set i (va0 - vbRef - BitVec.ofNat 64 brL.toNat))
                          mPost hlt ⟨by simp [hlenOutT], ?_, hmPost⟩
                        rw [limbsVal_take_set_succ outXsT _
                            (Nat.lt_of_lt_of_le hlt (hlenOutT.symm ▸ hnout)),
                          limbsVal_take_min_succ bXs hnb,
                          limbsVal_take_succ (Nat.lt_of_lt_of_le hlt hna)]
                        exact subb_limbs_step hDiffInvT (bv64_subb_eq va0 vbRef brL)
                  · intro Jb hJb
                    sym =>
                      fsteps
                      · tactic =>
                          have hiB : i < nb.toNat :=
                            hiToNatT ▸ (by assumption : (BitVec.ofNat 64 i).toNat < nb.toNat)
                          exact hJb (bXs[i]'(Nat.lt_of_lt_of_le hiB hnb), ()) mT
                            ⟨by simp [vbRef, hiB], rfl⟩
                      · tactic =>
                          have hniB : ¬ i < nb.toNat :=
                            hiToNatT ▸ (by assumption : ¬ (BitVec.ofNat 64 i).toNat < nb.toNat)
                          exact hJb (0#64, ()) mT ⟨by simp [vbRef, hniB], rfl⟩
              · tactic =>
                  have hiEq : i = na.toNat := Nat.le_antisymm hiLeT
                    (Nat.le_of_not_lt
                      (hiToNatT ▸ (by assumption : ¬ (BitVec.ofNat 64 i).toNat < na.toNat)))
                  subst hiEq
                  have hBMinEq : limbsVal (bXs.take (min na.toNat nb.toNat)) =
                      limbsVal (bXs.take nb.toNat) := by
                    by_cases hleNb : nb.toNat ≤ na.toNat
                    · rw [Nat.min_eq_right hleNb]
                    · have hleNa : na.toNat ≤ nb.toNat := Nat.le_of_not_le hleNb
                      rw [Nat.min_eq_left hleNa]
                      exact limbsVal_take_eq_of_lt_pow hleNa hnb
                        (Nat.lt_of_le_of_lt hba (limbsVal_take_lt_pow aXs na.toNat))
                  rw [hBMinEq, show (if brL = true then 1 else 0) * 2 ^ (64 * na.toNat) =
                    if brL = true then 2 ^ (64 * na.toNat) else 0 by
                      cases brL <;> simp] at hDiffInvT
                  have hDiffExact : limbsVal (outXsT.take na.toNat) =
                      limbsVal (aXs.take na.toNat) - limbsVal (bXs.take nb.toNat) :=
                    (sub_borrow_false_of_le (limbsVal_take_lt_pow outXsT na.toNat) hba hDiffInvT).2
                  rw [← bv64_ofNat_toNat na]
                  exact bn_trim_tail_wp hTrim na.isLt (hlenOutT.symm ▸ hnout) hmT hDiffExact
                    fun hLenLe hTakeEq =>
                      hQ outXsT mT hlenOutT (hlenOutT ▸ hLenLe)
                        hTakeEq (sep_unpick3_4 (by simpa [sep_assoc] using hmT))
        · intro J hJ
          sym =>
            fsteps
            · tactic =>
                have hlt : na.toNat < nb.toNat := by assumption
                exact hJ (na, ()) m
                  ⟨by dsimp [nmin]; rw [Nat.min_eq_left (Nat.le_of_lt hlt), bv64_ofNat_toNat], rfl⟩
            · tactic =>
                have hle : nb.toNat ≤ na.toNat := Nat.le_of_not_lt (by assumption)
                exact hJ (nb, ()) m
                  ⟨by dsimp [nmin]; rw [Nat.min_eq_right hle, bv64_ofNat_toNat], rfl⟩

end LeanQbe.T.LeanLCNF.Runtime.Proofs.BigNum
