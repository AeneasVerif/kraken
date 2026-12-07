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

private theorem bv64_0_sub : (0 : BitVec 64) = 0#64 := rfl
private theorem bv64_1_sub : (1 : BitVec 64) = 1#64 := rfl
private theorem bv64_2_sub : (2 : BitVec 64) = 2#64 := rfl
private theorem bv64_3_sub : (3 : BitVec 64) = 3#64 := rfl
private theorem bv64_4_sub : (4 : BitVec 64) = 4#64 := rfl
private theorem bv64_8_sub : (8 : BitVec 64) = 8#64 := rfl

local macro "step_pure" : tactic =>
  `(tactic| (
    simp only [
      LeanQbe.T.wp_let_copy_eq, LeanQbe.T.wp_let_add_eq, LeanQbe.T.wp_let_sub_eq,
      LeanQbe.T.wp_let_mul_eq, LeanQbe.T.wp_let_and_eq, LeanQbe.T.wp_let_cmp_eq,
      wp_let_subb_p2,
      LeanQbe.T.Ty.hasFloat, LeanQbe.T.lift2, LeanQbe.T.liftCmp, LeanQbe.T.CmpOp.evalBits,
      LeanQbe.T.Arg.val_var, LeanQbe.T.Arg.val_imm, LeanQbe.T.Arg.val,
      LeanQbe.T.vals_nil, LeanQbe.T.vals_cons,
      LeanQbe.T.Blocks.get,
      bv64_0_sub, bv64_1_sub, bv64_2_sub, bv64_3_sub, bv64_4_sub, bv64_8_sub,
      cast_eq, Bool.false_eq_true, ↓reduceIte]
    try dsimp only [Prod.fst, Prod.snd, LeanQbe.T.Arg.val]))

private theorem wp_load_a_sub {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {a b out : BitVec 64} {addr : Arg Val i64} {aXs bXs outXs : List (BitVec 64)}
    {R : Mem 64 → Prop} {m : Mem 64} {k : Val i64 → Expr Val Cont rs} {i : Nat}
    (haddr : addr.val = a + BitVec.ofNat 64 (8 * i)) (hi : i < aXs.length)
    (hm : (array64 out outXs ⋆ (array64 a aXs ⋆ array64 b bXs ⋆ R)) m)
    (hk : wp Γ Q X (k (aXs[i]'hi)) m) :
    wp Γ Q X (Expr.load i64 addr k) m := by
  rw [wp_load]; refine ⟨aXs[i]'hi, ?_, hk⟩
  simpa [haddr] using
    loadVal_array64 (R := array64 out outXs ⋆ array64 b bXs ⋆ R) (i := i) hi
      (sep_cast hm (by ac_rfl))

private theorem wp_load_b_sub {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {a b out : BitVec 64} {addr : Arg Val i64} {aXs bXs outXs : List (BitVec 64)}
    {R : Mem 64 → Prop} {m : Mem 64} {k : Val i64 → Expr Val Cont rs} {i : Nat}
    (haddr : addr.val = b + BitVec.ofNat 64 (8 * i)) (hi : i < bXs.length)
    (hm : (array64 out outXs ⋆ (array64 a aXs ⋆ array64 b bXs ⋆ R)) m)
    (hk : wp Γ Q X (k (bXs[i]'hi)) m) :
    wp Γ Q X (Expr.load i64 addr k) m := by
  rw [wp_load]; refine ⟨bXs[i]'hi, ?_, hk⟩
  simpa [haddr] using
    loadVal_array64 (R := array64 out outXs ⋆ array64 a aXs ⋆ R) (i := i) hi
      (sep_cast hm (by ac_rfl))

private theorem wp_store_out_sub {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {a b out : BitVec 64} {v addr : Arg Val i64} {aXs bXs outXs : List (BitVec 64)}
    {R : Mem 64 → Prop} {m : Mem 64} {k : Expr Val Cont rs} {i : Nat}
    (haddr : addr.val = out + BitVec.ofNat 64 (8 * i)) (hi : i < outXs.length)
    (hm : (array64 out outXs ⋆ (array64 a aXs ⋆ array64 b bXs ⋆ R)) m)
    (hk : ∀ m', (array64 out (outXs.set i v.val) ⋆ (array64 a aXs ⋆ array64 b bXs ⋆ R)) m' →
      wp Γ Q X k m') :
    wp Γ Q X (.store v addr k) m :=
  wp_store_array64 (R := array64 a aXs ⋆ array64 b bXs ⋆ R) haddr hi hm hk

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
        have hna0 : na.toNat = 0 := by bv_omega
        have hdiff0 : limbsVal (aXs.take na.toNat) - limbsVal (bXs.take nb.toNat) = 0 := by
          rw [hna0, limbsVal_take_zero]; omega
        simpa [hdiff0, limbLenNat_zero, limbsVal_take_zero] using
          hQ outXs m rfl (by rw [hdiff0, limbLenNat_zero]; exact Nat.zero_le _)
            (by rw [hdiff0, limbLenNat_zero, limbsVal_take_zero]) hm
    · tactic =>
        have hnaPos : 0 < na.toNat := by bv_omega
        let nmin := min na.toNat nb.toNat
        have hnminLt64 : nmin < 2 ^ 64 := by omega
        refine wp_join_tup _ _ (fun p1 m1 => p1.1 = BitVec.ofNat 64 nmin ∧ m1 = m) ?_ ?_
        · rintro ⟨mnBv, ⟨⟩⟩ m1 ⟨hmnEq, hm1⟩
          dsimp only at hmnEq; subst hmnEq; rw [hm1] at *
          step_pure
          let mn4Bv := BitVec.ofNat 64 nmin &&& 0xfffffffffffffffc#64
          let mn4 := mn4Bv.toNat
          have hmn4Eq : mn4 = nmin - nmin % 4 := by
            dsimp only [mn4, mn4Bv]
            rw [bv64_and_neg4_toNat, ArrayCursorInv.toNat_ofNat_lt hnminLt64]
          have hmn4Dvd : mn4 % 4 = 0 := by omega
          have hmn4Le : mn4 ≤ nmin := by omega
          have hmn4Lt64 : mn4 < 2 ^ 64 := by omega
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
          have hiLt64 : iNat < 2 ^ 64 := by omega
          have hiToNat : (BitVec.ofNat 64 iNat).toNat = iNat := ArrayCursorInv.toNat_ofNat_lt hiLt64
          step_pure
          by_cases hlt4 : iNat < mn4
          · have hultT : (BitVec.ofNat 64 iNat).ult mn4Bv = true := by
              rw [BitVec.ult, decide_eq_true_eq, hiToNat]; exact hlt4
            refine wp_jnz_true hultT ?_
            have hi4Le : iNat + 4 ≤ mn4 := by omega
            have ha0 : iNat < aXs.length := by omega
            have ha1 : iNat + 1 < aXs.length := by omega
            have ha2 : iNat + 2 < aXs.length := by omega
            have ha3 : iNat + 3 < aXs.length := by omega
            have hb0 : iNat < bXs.length := by omega
            have hb1 : iNat + 1 < bXs.length := by omega
            have hb2 : iNat + 2 < bXs.length := by omega
            have hb3 : iNat + 3 < bXs.length := by omega
            have ho0 : iNat < outXs'.length := by omega
            have ho1 : iNat + 1 < outXs'.length := by omega
            have ho2 : iNat + 2 < outXs'.length := by omega
            have ho3 : iNat + 3 < outXs'.length := by omega
            have hadd1 : BitVec.ofNat 64 iNat + 1#64 = BitVec.ofNat 64 (iNat + 1) :=
              bv64_ofNat_add_eq iNat 1
            have hadd2 : BitVec.ofNat 64 iNat + 2#64 = BitVec.ofNat 64 (iNat + 2) :=
              bv64_ofNat_add_eq iNat 2
            have hadd3 : BitVec.ofNat 64 iNat + 3#64 = BitVec.ofNat 64 (iNat + 3) :=
              bv64_ofNat_add_eq iNat 3
            have hadd4 : BitVec.ofNat 64 iNat + 4#64 = BitVec.ofNat 64 (iNat + 4) :=
              bv64_ofNat_add_eq iNat 4
            step_pure
            refine wp_load_a_sub (i := iNat)
              (by dsimp only [Arg.val]; rw [bv64_mul8_ofNat_eq]) ha0 hmL ?_
            step_pure
            refine wp_load_b_sub (i := iNat)
              (by dsimp only [Arg.val]; rw [bv64_mul8_ofNat_eq]) hb0 hmL ?_
            step_pure
            refine wp_store_out_sub (i := iNat)
              (by dsimp only [Arg.val]; rw [bv64_mul8_ofNat_eq]) ho0 hmL fun m1 hm1 => ?_
            step_pure
            refine wp_load_a_sub (i := iNat + 1)
              (by dsimp only [Arg.val]; rw [hadd1, bv64_mul8_ofNat_eq]) ha1 hm1 ?_
            step_pure
            refine wp_load_b_sub (i := iNat + 1)
              (by dsimp only [Arg.val]; rw [hadd1, bv64_mul8_ofNat_eq]) hb1 hm1 ?_
            step_pure
            refine wp_store_out_sub (i := iNat + 1)
              (by dsimp only [Arg.val]; rw [hadd1, bv64_mul8_ofNat_eq]) (by simp [ho1])
              hm1 fun m2 hm2 => ?_
            step_pure
            refine wp_load_a_sub (i := iNat + 2)
              (by dsimp only [Arg.val]; rw [hadd2, bv64_mul8_ofNat_eq]) ha2 hm2 ?_
            step_pure
            refine wp_load_b_sub (i := iNat + 2)
              (by dsimp only [Arg.val]; rw [hadd2, bv64_mul8_ofNat_eq]) hb2 hm2 ?_
            step_pure
            refine wp_store_out_sub (i := iNat + 2)
              (by dsimp only [Arg.val]; rw [hadd2, bv64_mul8_ofNat_eq]) (by simp [ho2])
              hm2 fun m3 hm3 => ?_
            step_pure
            refine wp_load_a_sub (i := iNat + 3)
              (by dsimp only [Arg.val]; rw [hadd3, bv64_mul8_ofNat_eq]) ha3 hm3 ?_
            step_pure
            refine wp_load_b_sub (i := iNat + 3)
              (by dsimp only [Arg.val]; rw [hadd3, bv64_mul8_ofNat_eq]) hb3 hm3 ?_
            step_pure
            refine wp_store_out_sub (i := iNat + 3)
              (by dsimp only [Arg.val]; rw [hadd3, bv64_mul8_ofNat_eq]) (by simp [ho3])
              hm3 fun m4 hm4 => ?_
            step_pure
            rw [wp_jump]
            dsimp only [Arg.val, vals]
            rw [hadd4]
            refine hRec _ m4 ?_ ⟨iNat + 4, _, hi4Le, by omega, rfl, by simp [hlenOut'], ?_, hm4⟩
            · show mn4 - (BitVec.ofNat 64 (iNat + 4)).toNat < mn4 - (BitVec.ofNat 64 iNat).toNat
              rw [hiToNat, ArrayCursorInv.toNat_ofNat_lt (by omega)]; omega
            · rw [limbsVal_set4_take outXs' _ _ _ _ (by omega),
                limbsVal_take_add4 aXs (by omega), limbsVal_take_add4 bXs (by omega)]
              exact subb_limbs_step4 hDiffInv (p2_subb_nat _ _ _) (p2_subb_nat _ _ _)
                (p2_subb_nat _ _ _) (p2_subb_nat _ _ _)
          · have hiEqMn4 : iNat = mn4 := by omega
            subst hiEqMn4
            have hultF : (BitVec.ofNat 64 mn4).ult mn4Bv = false := by
              rw [BitVec.ult, decide_eq_false_iff_not, hiToNat]; omega
            refine wp_jnz_false hultF ?_
            refine wp_pair_up_loop mn4 na.toNat na.isLt (α := List (BitVec 64))
              (fun i brL outXsT mT => outXsT.length = outXs.length ∧
                limbsVal (outXsT.take i) + limbsVal (bXs.take (min i nb.toNat)) =
                  limbsVal (aXs.take i) + (if brL then 1 else 0) * 2 ^ (64 * i) ∧
                (array64 out outXsT ⋆ (array64 a aXs ⋆ array64 b bXs ⋆ R)) mT)
              (fun Jt hJt => by
                rw [wp_jump]
                refine hJt borrow outXs' mL (by omega) ⟨hlenOut', ?_, hmL⟩
                rw [Nat.min_eq_left (by omega : mn4 ≤ nb.toNat)]
                exact hDiffInv)
              ?_
            intro Jt i brL outXsT mT hiLeT hiLt64T hiToNatT ⟨hlenOutT, hDiffInvT, hmT⟩ hRecT
            let vbRef := if hb : i < nb.toNat then bXs[i]'(Nat.lt_of_lt_of_le hb hnb) else 0#64
            simp only [Blocks.get]
            sym =>
              fsteps_nogrp
              · tactic =>
                  have hlt : i < na.toNat := by bv_omega
                  have hi8 : (BitVec.ofNat 64 i * 8#64).toNat / 8 = i := by
                    rw [bv64_mul8_toNat, hiToNatT, Nat.mod_eq_of_lt (by omega),
                      Nat.mul_div_right _ (by decide)]
                  refine wp_join_tup _ _ (fun p m1 => p.1 = vbRef ∧ m1 = mT) ?_ ?_
                  · rintro ⟨vb, ⟨⟩⟩ m1 ⟨hvb, hm1⟩
                    dsimp only at hvb hm1; rw [hvb, hm1] at *
                    sym =>
                      fsteps
                      tactic =>
                        let va0 := aXs[i]'(Nat.lt_of_lt_of_le hlt hna)
                        rename_i mPost pk hpk_eq hpkLen hmPost
                        rw [hpk_eq] at hmPost
                        simp only [hi8] at hmPost ⊢
                        refine hRecT _ (outXsT.set i (va0 - vbRef - BitVec.ofNat 64 brL.toNat))
                          mPost hlt ⟨by simp [hlenOutT], ?_, sep_cast hmPost (by ac_rfl)⟩
                        rw [limbsVal_take_set_succ outXsT _ (by omega),
                          limbsVal_take_min_succ bXs hnb,
                          limbsVal_take_succ (Nat.lt_of_lt_of_le hlt hna)]
                        exact subb_limbs_step hDiffInvT (bv64_subb_eq va0 vbRef brL)
                  · intro Jb hJb
                    sym =>
                      fsteps
                      · tactic =>
                          have hiB : i < nb.toNat := by bv_omega
                          simp only [hi8]
                          exact hJb (bXs[i]'(Nat.lt_of_lt_of_le hiB hnb), ()) mT
                            ⟨by simp [vbRef, hiB], rfl⟩
                      · tactic =>
                          have hniB : ¬ i < nb.toNat := by bv_omega
                          exact hJb (0#64, ()) mT ⟨by simp [vbRef, hniB], rfl⟩
              · tactic =>
                  have hiEq : i = na.toNat := by bv_omega
                  subst hiEq
                  have hBMinEq : limbsVal (bXs.take (min na.toNat nb.toNat)) =
                      limbsVal (bXs.take nb.toNat) := by
                    by_cases hleNb : nb.toNat ≤ na.toNat
                    · rw [Nat.min_eq_right hleNb]
                    · rw [Nat.min_eq_left (by omega)]
                      exact limbsVal_take_eq_of_lt_pow (by omega) hnb
                        (Nat.lt_of_le_of_lt hba (limbsVal_take_lt_pow aXs na.toNat))
                  rw [hBMinEq, show (if brL = true then 1 else 0) * 2 ^ (64 * na.toNat) =
                    if brL = true then 2 ^ (64 * na.toNat) else 0 by
                      cases brL <;> simp] at hDiffInvT
                  have hDiffExact : limbsVal (outXsT.take na.toNat) =
                      limbsVal (aXs.take na.toNat) - limbsVal (bXs.take nb.toNat) :=
                    (sub_borrow_false_of_le (limbsVal_take_lt_pow outXsT na.toNat) hba hDiffInvT).2
                  rw [← bv64_ofNat_toNat na]
                  exact bn_trim_tail_wp hTrim na.isLt (by omega) hmT hDiffExact
                    fun hLenLe hTakeEq =>
                      hQ outXsT mT hlenOutT (by rw [hlenOutT] at hLenLe; exact hLenLe)
                        hTakeEq (sep_unpick3_4 (by simpa [sep_assoc] using hmT))
        · intro J hJ
          sym =>
            fsteps
            · tactic =>
                exact hJ (na, ()) m
                  ⟨by dsimp [nmin]; rw [Nat.min_eq_left (by bv_omega), bv64_ofNat_toNat], rfl⟩
            · tactic =>
                exact hJ (nb, ()) m
                  ⟨by dsimp [nmin]; rw [Nat.min_eq_right (by bv_omega), bv64_ofNat_toNat], rfl⟩

end LeanQbe.T.LeanLCNF.Runtime.Proofs.BigNum
