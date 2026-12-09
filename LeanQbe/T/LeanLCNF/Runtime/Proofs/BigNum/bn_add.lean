/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.LeanLCNF.LcnfC0BigNum
public import LeanQbe.T.LeanLCNF.Runtime.Spec.BigNum.bn_add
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
# WP Soundness Proof for `bn_add` (`Runtime.Proofs.BigNum.bn_add`)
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

private theorem bn_add_exit {Γ : Env} (hTrim : Γ.Has "bn_trim" bnTrimSpec)
    {a na b nb out : BitVec 64} {mPost : Mem 64} {Q : Post [i64]} {X : XPost}
    {aXs bXs outXs outXs' : List (BitVec 64)} {R : Mem 64 → Prop} {carry : Bool} (vEnd : BitVec 64)
    (hnmaxLt : max na.toNat nb.toNat + 1 < 2 ^ 64)
    (hnmaxOut : max na.toNat nb.toNat + 1 ≤ outXs.length)
    (hlenOut' : outXs'.length = outXs.length)
    (hSumInv : limbsVal (outXs'.take (max na.toNat nb.toNat)) +
        (if carry then 1 else 0) * 2 ^ (64 * max na.toNat nb.toNat) =
      limbsVal (aXs.take (min (max na.toNat nb.toNat) na.toNat)) +
        limbsVal (bXs.take (min (max na.toNat nb.toNat) nb.toNat)))
    (hvEnd : vEnd.toNat = if carry then 1 else 0)
    (hmPost : (array64 out (outXs'.set (max na.toNat nb.toNat) vEnd) ⋆
      (array64 a aXs ⋆ array64 b bXs ⋆ R)) mPost)
    (hQ : ∀ outXs' m', outXs'.length = outXs.length →
      limbLenNat (limbsVal (aXs.take na.toNat) + limbsVal (bXs.take nb.toNat)) ≤ outXs.length →
      limbsVal (outXs'.take
          (limbLenNat (limbsVal (aXs.take na.toNat) + limbsVal (bXs.take nb.toNat)))) =
        limbsVal (aXs.take na.toNat) + limbsVal (bXs.take nb.toNat) →
      (array64 a aXs ⋆ array64 b bXs ⋆ array64 out outXs' ⋆ R) m' →
      Q (BitVec.ofNat 64
        (limbLenNat (limbsVal (aXs.take na.toNat) + limbsVal (bXs.take nb.toNat))), ()) m') :
    wp Γ Q X
      (Expr.call (V := Val) (L := Cont) (rs := [i64]) (as := [i64, i64]) (bs := [i64]) "bn_trim"
        (Arg.var out, Arg.var (BitVec.ofNat 64 (max na.toNat nb.toNat) + 1, ()).fst, ())
        fun p => Expr.ret (Arg.var p.fst, ()))
      mPost := by
  let nmax := max na.toNat nb.toNat
  have hSumFinal : limbsVal ((outXs'.set nmax vEnd).take (nmax + 1)) =
      limbsVal (aXs.take na.toNat) + limbsVal (bXs.take nb.toNat) := by
    rw [Nat.min_eq_right (Nat.le_max_left _ _),
      Nat.min_eq_right (Nat.le_max_right _ _)] at hSumInv
    rw [limbsVal_take_set_succ outXs' _ (Nat.lt_of_succ_le (hlenOut'.symm ▸ hnmaxOut)),
      ← hSumInv, hvEnd, Nat.mul_comm (2 ^ (64 * nmax))]
  dsimp only
  rw [ArrayCursorInv.ofNat_add_one]
  exact bn_trim_tail_wp hTrim hnmaxLt (by simp [hlenOut', hnmaxOut]) hmPost hSumFinal
    fun hLenLe hTakeEq =>
      hQ (outXs'.set nmax vEnd) mPost (by simpa using hlenOut')
        (by rw [List.length_set, hlenOut'] at hLenLe; exact hLenLe)
        hTakeEq (sep_unpick3_4 (by simpa [sep_assoc] using hmPost))

/-- WP soundness proof for `bn_add` against `bnAddSpec`. -/
public theorem bn_add_wp (Γ : Env) (hTrim : Γ.Has "bn_trim" bnTrimSpec) :
    ∀ xs m Q X, bnAddSpec xs m Q X → Func.wp Γ bn_add_body xs m Q X := by
  intro ⟨a, na, b, nb, out, ⟨⟩⟩ m Q X ⟨aXs, bXs, outXs, R, hna, hnb, hnout, hnmaxLt, hm, hQ⟩
  have haLenMax : aXs.length ≤ 2 ^ 61 := by
    rw [sep_assoc, sep_assoc] at hm; exact array64_length_le_pow61 hm
  have hbLenMax : bXs.length ≤ 2 ^ 61 := by
    rw [sep_comm (array64 a aXs), sep_assoc, sep_assoc] at hm; exact array64_length_le_pow61 hm
  have hoLenMax : outXs.length ≤ 2 ^ 61 := array64_length_le_pow61 (sep_pick3_4 hm)
  unfold Func.wp bn_add_body
  let nmin := min na.toNat nb.toNat
  let nmax := max na.toNat nb.toNat
  have hnmaxOut : nmax + 1 ≤ outXs.length := hnout
  have hnmaxLt64 : nmax < 2 ^ 64 := Nat.lt_trans (Nat.lt_succ_self _) hnmaxLt
  have hnmaxToNat : (BitVec.ofNat 64 nmax).toNat = nmax := ArrayCursorInv.toNat_ofNat_lt hnmaxLt64
  have hnminLt64 : nmin < 2 ^ 64 := Nat.lt_of_le_of_lt (Nat.min_le_left _ _) na.isLt
  have hnminLeA : nmin ≤ aXs.length := Nat.le_trans (Nat.min_le_left _ _) hna
  have hnminLeB : nmin ≤ bXs.length := Nat.le_trans (Nat.min_le_right _ _) hnb
  have hnminLeMax : nmin ≤ nmax := Nat.le_trans (Nat.min_le_left _ _) (Nat.le_max_left _ _)
  refine wp_join_tup _ _
    (fun p1 m1 => p1.1 = BitVec.ofNat 64 nmin ∧ p1.2.1 = BitVec.ofNat 64 nmax ∧ m1 = m) ?_ ?_
  · rintro ⟨mnBv, mBv, ⟨⟩⟩ m1 ⟨hmnEq, hmEq, hm1⟩
    dsimp only at hmnEq hmEq; subst hmnEq; subst hmEq; rw [hm1] at *
    step_pure [wp_let_addc_p2]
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
          limbsVal (outXs'.take iNat) + (if ys.1 then 1 else 0) * 2 ^ (64 * iNat) =
            limbsVal (aXs.take iNat) + limbsVal (bXs.take iNat) ∧
          (array64 out outXs' ⋆ (array64 a aXs ⋆ array64 b bXs ⋆ R)) mL)
      (fun (ys : Tup Val [.bool, i64]) _ => mn4 - ys.2.1.toNat)
      (fun J hJ => by
        rw [wp_jump]
        exact hJ (false, 0#64, ()) m ⟨0, outXs, Nat.zero_le _, rfl, rfl, rfl,
          by simp, sep_pick3_4 hm⟩)
      ?_
    rintro J ⟨carry, iBv, ⟨⟩⟩ mL ⟨iNat, outXs', hiLe, hiDvd, hiEq, hlenOut', hSumInv, hmL⟩ hRec
    dsimp only at hiEq; subst hiEq
    have hiLt64 : iNat < 2 ^ 64 := Nat.lt_of_le_of_lt (Nat.le_trans hiLe hmn4Le) hnminLt64
    have hiToNat : (BitVec.ofNat 64 iNat).toNat = iNat := ArrayCursorInv.toNat_ofNat_lt hiLt64
    step_pure [wp_let_addc_p2]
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
          (Nat.le_trans hi4Nmin (Nat.le_trans hnminLeMax
            (Nat.le_trans (Nat.le_succ _) (hlenOut'.symm ▸ hnmaxOut))))
      step_pure [wp_let_addc_p2]; refine wp_load_array64_2r rfl (idx0_lt_of_add3 ha3) hmL ?_
      step_pure [wp_let_addc_p2]; refine wp_load_array64_3 rfl (idx0_lt_of_add3 hb3) hmL ?_
      step_pure [wp_let_addc_p2]
      refine wp_store_array64 rfl (idx0_lt_of_add3 ho3) hmL fun m1 hm1 => ?_
      step_pure [wp_let_addc_p2]; refine wp_load_array64_2r rfl (idx_lt_of_add3 ha3) hm1 ?_
      step_pure [wp_let_addc_p2]; refine wp_load_array64_3 rfl (idx_lt_of_add3 hb3) hm1 ?_
      step_pure [wp_let_addc_p2]
      refine wp_store_array64 rfl (by rw [List.length_set]; exact idx_lt_of_add3 ho3) hm1
        fun m2 hm2 => ?_
      step_pure [wp_let_addc_p2]; refine wp_load_array64_2r rfl (idx_lt_of_add3 ha3) hm2 ?_
      step_pure [wp_let_addc_p2]; refine wp_load_array64_3 rfl (idx_lt_of_add3 hb3) hm2 ?_
      step_pure [wp_let_addc_p2]
      refine wp_store_array64 rfl (by simp only [List.length_set]; exact idx_lt_of_add3 ho3) hm2
        fun m3 hm3 => ?_
      step_pure [wp_let_addc_p2]; refine wp_load_array64_2r rfl ha3 hm3 ?_
      step_pure [wp_let_addc_p2]; refine wp_load_array64_3 rfl hb3 hm3 ?_
      step_pure [wp_let_addc_p2]
      refine wp_store_array64 rfl (by simp only [List.length_set]; exact ho3) hm3
        fun m4 hm4 => ?_
      step_pure [wp_let_addc_p2]
      rw [wp_jump]
      dsimp only [Arg.val, vals]
      refine hRec _ m4 ?_ ⟨iNat + 4, _, hi4Le, by omega, rfl, by simp [hlenOut'], ?_, hm4⟩
      · show mn4 - (BitVec.ofNat 64 (iNat + 4)).toNat < mn4 - (BitVec.ofNat 64 iNat).toNat
        rw [hiToNat, ArrayCursorInv.toNat_ofNat_lt (Nat.lt_of_le_of_lt hi4Nmin hnminLt64)]; omega
      · rw [limbsVal_set4_take outXs' _ _ _ _ (Nat.succ_le_of_lt ho3),
          limbsVal_take_add4 aXs (Nat.succ_le_of_lt ha3),
          limbsVal_take_add4 bXs (Nat.succ_le_of_lt hb3)]
        exact addc_limbs_step4 hSumInv (p2_addc_nat _ _ _) (p2_addc_nat _ _ _)
          (p2_addc_nat _ _ _) (p2_addc_nat _ _ _)
    · have hiEqMn4 : iNat = mn4 := Nat.le_antisymm hiLe (Nat.le_of_not_lt hlt4)
      subst hiEqMn4
      have hultF : (BitVec.ofNat 64 mn4).ult mn4Bv = false := by
        rw [BitVec.ult, decide_eq_false_iff_not, hiToNat]; exact Nat.lt_irrefl _
      refine wp_jnz_false hultF ?_
      refine wp_pair_up_loop mn4 nmax hnmaxLt64 (α := List (BitVec 64))
        (fun i cL outXsT mT => outXsT.length = outXs.length ∧
          limbsVal (outXsT.take i) + (if cL then 1 else 0) * 2 ^ (64 * i) =
            limbsVal (aXs.take (min i na.toNat)) + limbsVal (bXs.take (min i nb.toNat)) ∧
          (array64 out outXsT ⋆ (array64 a aXs ⋆ array64 b bXs ⋆ R)) mT)
        (fun Jt hJt => by
          rw [wp_jump]
          refine hJt carry outXs' mL (Nat.le_trans hmn4Le hnminLeMax) ⟨hlenOut', ?_, hmL⟩
          rw [Nat.min_eq_left (Nat.le_trans hmn4Le (Nat.min_le_left _ _)),
            Nat.min_eq_left (Nat.le_trans hmn4Le (Nat.min_le_right _ _))]
          exact hSumInv)
        ?_
      intro Jt i cL outXsT mT hiLeT _ hiToNatT ⟨hlenOutT, hSumInvT, hmT⟩ hRecT
      let vaRef := if ha : i < na.toNat then aXs[i]'(Nat.lt_of_lt_of_le ha hna) else 0#64
      let vbRef := if hb : i < nb.toNat then bXs[i]'(Nat.lt_of_lt_of_le hb hnb) else 0#64
      dsimp only [Blocks.get_here]
      sym =>
        fsteps_nogrp
        · tactic =>
            have hlt : i < nmax := by
              rw [← hiToNatT, ← hnmaxToNat]; exact (by assumption)
            have hoLen : (BitVec.ofNat 64 i).toNat < outXsT.length :=
              hiToNatT.symm ▸ Nat.lt_of_lt_of_le (Nat.lt_succ_of_lt hlt)
                (hlenOutT.symm ▸ hnmaxOut)
            refine wp_join_tup _ _ (fun p m1 => p.1 = vaRef ∧ m1 = mT) ?_ ?_
            · rintro ⟨va, ⟨⟩⟩ m1 ⟨hva, hm1⟩
              dsimp only at hva hm1; rw [hva, hm1] at *
              refine wp_join_tup _ _ (fun p m2 => p.1 = vbRef ∧ m2 = mT) ?_ ?_
              · rintro ⟨vb, ⟨⟩⟩ m2 ⟨hvb, hm2⟩
                dsimp only at hvb hm2; rw [hvb, hm2] at *
                sym =>
                  fsteps
                  tactic =>
                    rename_i mPost pk hpk_eq _ hmPost
                    subst hpk_eq
                    rw [← sep_assoc (array64 a aXs)] at hmPost
                    refine hRecT _ (outXsT.set i (vaRef + vbRef + BitVec.ofNat 64 cL.toNat)) mPost
                      hlt ⟨by simp [hlenOutT], ?_, hmPost⟩
                    rw [limbsVal_take_set_succ outXsT _
                        (Nat.lt_of_lt_of_le (Nat.lt_succ_of_lt hlt) (hlenOutT.symm ▸ hnmaxOut)),
                      limbsVal_take_min_succ aXs hna, limbsVal_take_min_succ bXs hnb]
                    exact addc_limbs_step hSumInvT (bv64_addc_eq vaRef vbRef cL)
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
            · intro Ja hJa
              sym =>
                fsteps
                · tactic =>
                    have hiA : i < na.toNat :=
                      hiToNatT ▸ (by assumption : (BitVec.ofNat 64 i).toNat < na.toNat)
                    exact hJa (aXs[i]'(Nat.lt_of_lt_of_le hiA hna), ()) mT
                      ⟨by simp [vaRef, hiA], rfl⟩
                · tactic =>
                    have hniA : ¬ i < na.toNat :=
                      hiToNatT ▸ (by assumption : ¬ (BitVec.ofNat 64 i).toNat < na.toNat)
                    exact hJa (0#64, ()) mT ⟨by simp [vaRef, hniA], rfl⟩
        · tactic =>
            have hiEq : i = nmax := Nat.le_antisymm hiLeT
              (Nat.le_of_not_lt (by rw [← hiToNatT, ← hnmaxToNat]; exact (by assumption)))
            subst hiEq
            sym =>
              fsteps
              · tactic =>
                  rename_i mPost pk hpk_eq _ hmPost
                  subst hpk_eq
                  rw [← sep_assoc (array64 a aXs)] at hmPost
                  have hct : cL = true := by assumption
                  exact bn_add_exit hTrim 1#64 hnmaxLt hnmaxOut hlenOutT hSumInvT
                    (by simp [hct]) hmPost hQ
              · tactic =>
                  rename_i mPost pk hpk_eq _ hmPost
                  subst hpk_eq
                  rw [← sep_assoc (array64 a aXs)] at hmPost
                  have hcf : cL = false := by assumption
                  exact bn_add_exit hTrim 0#64 hnmaxLt hnmaxOut hlenOutT hSumInvT
                    (by simp [hcf]) hmPost hQ
  · intro J hJ
    sym =>
      fsteps
      · tactic =>
          have hge : nb.toNat < na.toNat := by assumption
          exact hJ (nb, na, ()) m
            ⟨by dsimp [nmin]; rw [Nat.min_eq_right (Nat.le_of_lt hge), bv64_ofNat_toNat],
             by dsimp [nmax]; rw [Nat.max_eq_left (Nat.le_of_lt hge), bv64_ofNat_toNat], rfl⟩
      · tactic =>
          have hle : na.toNat ≤ nb.toNat := Nat.le_of_not_lt (by assumption)
          exact hJ (na, nb, ()) m
            ⟨by dsimp [nmin]; rw [Nat.min_eq_left hle, bv64_ofNat_toNat],
             by dsimp [nmax]; rw [Nat.max_eq_right hle, bv64_ofNat_toNat], rfl⟩

end LeanQbe.T.LeanLCNF.Runtime.Proofs.BigNum
