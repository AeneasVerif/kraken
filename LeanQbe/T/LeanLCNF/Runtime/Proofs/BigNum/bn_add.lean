/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.LeanLCNF.LcnfC0BigNum
public import LeanQbe.T.LeanLCNF.Runtime.Spec.BigNum.bn_add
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
# WP Soundness Proof for `bn_add` (`Runtime.Proofs.BigNum.bn_add`)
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
    rw [limbsVal_take_set_succ outXs' _ (by omega), ← hSumInv, hvEnd,
      Nat.mul_comm (2 ^ (64 * nmax))]
  dsimp only
  rw [ArrayCursorInv.ofNat_add_one]
  exact bn_trim_tail_wp hTrim hnmaxLt (by simp [hlenOut']; omega) hmPost hSumFinal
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
  let nmax := max na.toNat nb.toNat
  have hnmaxOut : nmax + 1 ≤ outXs.length := hnout
  have hnmaxLt64 : nmax < 2 ^ 64 := by omega
  refine wp_join_tup _ _ (fun p1 m1 => p1.1 = BitVec.ofNat 64 nmax ∧ m1 = m) ?_ ?_
  · intro ⟨nmaxBv, ⟨⟩⟩ m1 ⟨hnmaxEq, hm1⟩
    dsimp only at hnmaxEq; subst hnmaxEq; rw [hm1] at *
    refine wp_pair_up_loop 0 nmax hnmaxLt64 (α := List (BitVec 64))
      (fun i carry outXs' mL => outXs'.length = outXs.length ∧
        limbsVal (outXs'.take i) + (if carry then 1 else 0) * 2 ^ (64 * i) =
          limbsVal (aXs.take (min i na.toNat)) + limbsVal (bXs.take (min i nb.toNat)) ∧
        (array64 out outXs' ⋆ (array64 a aXs ⋆ array64 b bXs ⋆ R)) mL)
      (fun J hJ => by
        sym =>
          fsteps
          tactic =>
            exact hJ false outXs m (Nat.zero_le _)
              ⟨rfl, by rw [limbsVal_take_zero]; rfl, sep_pick3_4 hm⟩)
      ?_
    intro J i carry outXs' mL hiLe hiLt64 hiToNat ⟨hlenOut', hSumInv, hmL⟩ hRec
    let vaRef := if ha : i < na.toNat then aXs[i]'(Nat.lt_of_lt_of_le ha hna) else 0#64
    let vbRef := if hb : i < nb.toNat then bXs[i]'(Nat.lt_of_lt_of_le hb hnb) else 0#64
    simp only [Blocks.get]
    sym =>
      fsteps_nogrp
      · tactic =>
          have hlt : i < nmax := by c0_bv_omega
          have hoLen : (BitVec.ofNat 64 i).toNat < outXs'.length := by omega
          refine wp_join_tup _ _ (fun p m1 => p.1 = vaRef ∧ m1 = mL) ?_ ?_
          · rintro ⟨va, ⟨⟩⟩ m1 ⟨hva, hm1⟩
            dsimp only at hva hm1; rw [hva, hm1] at *
            refine wp_join_tup _ _ (fun p m2 => p.1 = vbRef ∧ m2 = mL) ?_ ?_
            · rintro ⟨vb, ⟨⟩⟩ m2 ⟨hvb, hm2⟩
              dsimp only at hvb hm2; rw [hvb, hm2] at *
              have hi8 : (BitVec.ofNat 64 i * 8#64).toNat / 8 = i := by
                rw [bv64_mul8_toNat, hiToNat, Nat.mod_eq_of_lt (by omega),
                  Nat.mul_div_right _ (by decide)]
              sym =>
                fsteps
                tactic =>
                  rename_i mPost pk hpk_eq hpkLen hmPost
                  rw [hpk_eq, hi8] at hmPost
                  refine hRec _ (outXs'.set i (vaRef + vbRef + BitVec.ofNat 64 carry.toNat)) mPost
                    hlt ⟨by simp [hlenOut'], ?_, sep_cast hmPost (by ac_rfl)⟩
                  rw [limbsVal_take_set_succ outXs' _ (by omega),
                    limbsVal_take_min_succ aXs hna, limbsVal_take_min_succ bXs hnb]
                  exact addc_limbs_step hSumInv (bv64_addc_eq vaRef vbRef carry)
            · intro Jb hJb
              sym =>
                fsteps
                · tactic =>
                    have hiB : i < nb.toNat := by c0_bv_omega
                    have hi8 : (BitVec.ofNat 64 i * 8#64).toNat / 8 = i := by
                      rw [bv64_mul8_toNat, hiToNat, Nat.mod_eq_of_lt (by omega),
                        Nat.mul_div_right _ (by decide)]
                    simp only [hi8]
                    exact hJb (bXs[i]'(Nat.lt_of_lt_of_le hiB hnb), ()) mL
                      ⟨by simp [vbRef, hiB], rfl⟩
                · tactic =>
                    have hniB : ¬ i < nb.toNat := by c0_bv_omega
                    exact hJb (0#64, ()) mL ⟨by simp [vbRef, hniB], rfl⟩
          · intro Ja hJa
            sym =>
              fsteps
              · tactic =>
                  have hiA : i < na.toNat := by c0_bv_omega
                  have hi8 : (BitVec.ofNat 64 i * 8#64).toNat / 8 = i := by
                    rw [bv64_mul8_toNat, hiToNat, Nat.mod_eq_of_lt (by omega),
                      Nat.mul_div_right _ (by decide)]
                  simp only [hi8]
                  exact hJa (aXs[i]'(Nat.lt_of_lt_of_le hiA hna), ()) mL
                    ⟨by simp [vaRef, hiA], rfl⟩
              · tactic =>
                  have hniA : ¬ i < na.toNat := by c0_bv_omega
                  exact hJa (0#64, ()) mL ⟨by simp [vaRef, hniA], rfl⟩
      · tactic =>
          have hiEq : i = nmax := by c0_bv_omega
          subst hiEq
          sym =>
            fsteps
            · tactic =>
                have hm8 : (BitVec.ofNat 64 nmax * 8#64).toNat / 8 = nmax := by
                  rw [bv64_mul8_toNat, ArrayCursorInv.toNat_ofNat_lt hnmaxLt64,
                    Nat.mod_eq_of_lt (by omega), Nat.mul_div_right _ (by decide)]
                rename_i mPost pk hpk_eq hpkLen hmPost
                rw [hpk_eq, hm8] at hmPost
                have hct : carry = true := by assumption
                exact bn_add_exit hTrim 1#64 hnmaxLt hnmaxOut hlenOut' hSumInv
                  (by simp [hct]) (sep_cast hmPost (by ac_rfl)) hQ
            · tactic =>
                have hm8 : (BitVec.ofNat 64 nmax * 8#64).toNat / 8 = nmax := by
                  rw [bv64_mul8_toNat, ArrayCursorInv.toNat_ofNat_lt hnmaxLt64,
                    Nat.mod_eq_of_lt (by omega), Nat.mul_div_right _ (by decide)]
                rename_i mPost pk hpk_eq hpkLen hmPost
                rw [hpk_eq, hm8] at hmPost
                have hcf : carry = false := by assumption
                exact bn_add_exit hTrim 0#64 hnmaxLt hnmaxOut hlenOut' hSumInv
                  (by simp [hcf]) (sep_cast hmPost (by ac_rfl)) hQ
  · intro J hJ
    sym =>
      fsteps
      · tactic =>
          exact hJ (na, ()) m
            ⟨by dsimp [nmax]; rw [Nat.max_eq_left (by c0_bv_omega), bv64_ofNat_toNat], rfl⟩
      · tactic =>
          exact hJ (nb, ()) m
            ⟨by dsimp [nmax]; rw [Nat.max_eq_right (by c0_bv_omega), bv64_ofNat_toNat], rfl⟩

end LeanQbe.T.LeanLCNF.Runtime.Proofs.BigNum
