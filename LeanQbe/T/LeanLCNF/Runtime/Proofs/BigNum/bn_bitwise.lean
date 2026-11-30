/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.LeanLCNF.LcnfC0BigNum
public import LeanQbe.T.LeanLCNF.Runtime.Spec.BigNum.bn_bitwise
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
# WP Soundness Proof for `bn_bitwise` (`Runtime.Proofs.BigNum.bn_bitwise`)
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

private def bwOp (op a b : BitVec 64) : BitVec 64 :=
  if op = 0#64 then a &&& b else if op = 1#64 then a ||| b else a ^^^ b

private theorem limbsVal_bitwise_aux (aXs bXs outXs : List (BitVec 64)) (na nb nres : Nat)
    (f : Bool → Bool → Bool)
    (hna : na ≤ aXs.length) (hnb : nb ≤ bXs.length) (hnout : nres ≤ outXs.length)
    (hnres : (nres = min na nb ∧ ∀ b, f false b = false ∧ f b false = false) ∨
      (na ≤ nres ∧ nb ≤ nres ∧ f false false = false))
    (res : Nat) (hres : ∀ k, res.testBit k =
      f ((limbsVal (aXs.take na)).testBit k) ((limbsVal (bXs.take nb)).testBit k))
    (hlim : ∀ j (hj : j < nres) r,
      (outXs[j]'(Nat.lt_of_lt_of_le hj hnout)).toNat.testBit r =
        f (if ha : j < na then (aXs[j]'(Nat.lt_of_lt_of_le ha hna)).toNat.testBit r else false)
          (if hb : j < nb then (bXs[j]'(Nat.lt_of_lt_of_le hb hnb)).toNat.testBit r
            else false)) :
    limbsVal (outXs.take nres) = res := by
  apply Nat.eq_of_testBit_eq
  intro k
  rw [hres k, limbsVal_take_testBit _ hnout, limbsVal_take_testBit _ hna,
    limbsVal_take_testBit _ hnb]
  by_cases hj : k / 64 < nres
  · simp only [hj, ↓reduceDIte]
    exact hlim (k / 64) hj (k % 64)
  · simp only [hj, ↓reduceDIte]
    rcases hnres with ⟨hmin, hfb⟩ | ⟨ha', hb', hf0⟩
    · by_cases ha : k / 64 < na
      · simp only [ha, ↓reduceDIte, show ¬ k / 64 < nb by omega, (hfb _).2]
      · simp only [ha, ↓reduceDIte, (hfb _).1]
    · simp only [show ¬ k / 64 < na by omega, show ¬ k / 64 < nb by omega, ↓reduceDIte, hf0]

private theorem limbsVal_bitwise_eq
    (op : BitVec 64) (hop : op = 0#64 ∨ op = 1#64 ∨ op = 2#64)
    (aXs bXs outXs : List (BitVec 64)) (na nb nres : Nat)
    (hna : na ≤ aXs.length) (hnb : nb ≤ bXs.length) (hnout : nres ≤ outXs.length)
    (hnres : nres = if op = 0#64 then min na nb else max na nb)
    (hlim : ∀ j (hj : j < nres),
      outXs[j]'(Nat.lt_of_lt_of_le hj hnout) =
        bwOp op (if ha : j < na then aXs[j]'(Nat.lt_of_lt_of_le ha hna) else 0#64)
                (if hb : j < nb then bXs[j]'(Nat.lt_of_lt_of_le hb hnb) else 0#64)) :
    limbsVal (outXs.take nres) =
      if op = 0#64 then (limbsVal (aXs.take na)).land (limbsVal (bXs.take nb))
      else if op = 1#64 then (limbsVal (aXs.take na)).lor (limbsVal (bXs.take nb))
      else (limbsVal (aXs.take na)).xor (limbsVal (bXs.take nb)) := by
  have h10 := bv64_1_ne_0
  have h20 := bv64_2_ne_0
  have h21 := bv64_2_ne_1
  have h0n : (0#64 : BitVec 64).toNat = 0 := rfl
  rcases hop with rfl | rfl | rfl
  · simp only [↓reduceIte] at hnres ⊢
    refine limbsVal_bitwise_aux aXs bXs outXs na nb nres (· && ·) hna hnb hnout
      (Or.inl ⟨hnres, fun b => ⟨by simp, by simp⟩⟩) _ (fun k => Nat.testBit_and ..)
      fun j hj r => ?_
    have ha : j < na := by omega
    have hb : j < nb := by omega
    rw [hlim j hj, bwOp]
    simp only [↓reduceIte, ha, hb, ↓reduceDIte, BitVec.toNat_and, Nat.testBit_and]
  · simp only [h10, ↓reduceIte] at hnres ⊢
    refine limbsVal_bitwise_aux aXs bXs outXs na nb nres (· || ·) hna hnb hnout
      (Or.inr ⟨by omega, by omega, rfl⟩) _ (fun k => Nat.testBit_or ..) fun j hj r => ?_
    rw [hlim j hj, bwOp]
    simp only [h10, ↓reduceIte, BitVec.toNat_or, Nat.testBit_or]
    by_cases ha : j < na <;> by_cases hb : j < nb <;>
      simp [ha, hb, h0n, Nat.zero_testBit]
  · simp only [h20, h21, ↓reduceIte] at hnres ⊢
    refine limbsVal_bitwise_aux aXs bXs outXs na nb nres Bool.xor hna hnb hnout
      (Or.inr ⟨by omega, by omega, rfl⟩) _ (fun k => Nat.testBit_xor ..) fun j hj r => ?_
    rw [hlim j hj, bwOp]
    simp only [h20, h21, ↓reduceIte, BitVec.toNat_xor, Nat.testBit_xor]
    by_cases ha : j < na <;> by_cases hb : j < nb <;>
      simp [ha, hb, h0n, Nat.zero_testBit]

/-- WP soundness proof for `bn_bitwise` against `bnBitwiseSpec`. -/
public theorem bn_bitwise_wp (Γ : Env) (hTrim : Γ.Has "bn_trim" bnTrimSpec) :
    ∀ xs m Q X, bnBitwiseSpec xs m Q X → Func.wp Γ bn_bitwise_body xs m Q X := by
  intro ⟨op, a, na, b, nb, out, ⟨⟩⟩ m Q X ⟨aXs, bXs, outXs, R, hop, hna, hnb, hnout, hm, hQ⟩
  have haLenMax : aXs.length ≤ 2 ^ 61 := by
    rw [sep_assoc, sep_assoc] at hm; exact array64_length_le_pow61 hm
  have hbLenMax : bXs.length ≤ 2 ^ 61 := by
    rw [sep_comm (array64 a aXs), sep_assoc, sep_assoc] at hm; exact array64_length_le_pow61 hm
  have hoLenMax : outXs.length ≤ 2 ^ 61 := array64_length_le_pow61 (sep_pick3_4 hm)
  unfold Func.wp bn_bitwise_body
  let nres := if op = 0#64 then min na.toNat nb.toNat else max na.toNat nb.toNat
  have hnresLeOut : nres ≤ outXs.length := hnout
  have hnresLt64 : nres < 2 ^ 64 := by dsimp [nres]; split <;> omega
  refine wp_join_tup _ _ (fun p1 m1 => p1.1 = BitVec.ofNat 64 nres ∧ m1 = m) ?_ ?_
  · intro ⟨nresBv, ⟨⟩⟩ m1 ⟨hnresEq, hm1⟩
    dsimp only at hnresEq; subst hnresEq; rw [hm1] at *
    refine wp_cursor_up_loop 0 nres hnresLt64 (α := List (BitVec 64))
      (fun i outXs' mL => outXs'.length = outXs.length ∧
        (∀ j, j < i → ∀ (hjOut : j < outXs'.length), outXs'[j]'hjOut =
          bwOp op (if ha : j < na.toNat then aXs[j]'(Nat.lt_of_lt_of_le ha hna) else 0#64)
                  (if hb : j < nb.toNat then bXs[j]'(Nat.lt_of_lt_of_le hb hnb) else 0#64)) ∧
        (array64 out outXs' ⋆ (array64 a aXs ⋆ array64 b bXs ⋆ R)) mL)
      (fun J hJ => by
        sym =>
          fsteps
          tactic =>
            exact hJ outXs m (Nat.zero_le _) ⟨rfl, fun _ hj _ => by omega, sep_pick3_4 hm⟩)
      ?_
    intro J i outXs' mL hiLe hiLt64 hiToNat ⟨hlenOut', hLimInv, hmL⟩ hRec
    let vaRef := if ha : i < na.toNat then aXs[i]'(Nat.lt_of_lt_of_le ha hna) else 0#64
    let vbRef := if hb : i < nb.toNat then bXs[i]'(Nat.lt_of_lt_of_le hb hnb) else 0#64
    simp only [Blocks.get]
    sym =>
      fsteps_nogrp
      · tactic =>
          have hlt : i < nres := by c0_bv_omega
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
                all_goals
                  tactic =>
                    rename_i mPost pk hpk_eq hpkLen hmPost
                    rw [hpk_eq, hi8] at hmPost
                    have hm' : (array64 out (outXs'.set i (bwOp op vaRef vbRef)) ⋆
                        (array64 a aXs ⋆ array64 b bXs ⋆ R)) mPost := by
                      dsimp only [bwOp]
                      first
                      | (rw [(by assumption : op = 0#64)]; simp only [↓reduceIte]
                         exact sep_cast hmPost (by ac_rfl))
                      | (have h1 : op = 1#64 := by assumption
                         simp only [h1, show (1#64 = 0#64) ↔ False by decide, ↓reduceIte]
                         exact sep_cast hmPost (by ac_rfl))
                      | (have hne0 : op ≠ 0#64 := by assumption
                         have hne1 : op ≠ 1#64 := by assumption
                         simp only [hne0, hne1, ↓reduceIte]
                         exact sep_cast hmPost (by ac_rfl))
                    refine hRec (outXs'.set i (bwOp op vaRef vbRef)) mPost hlt
                      ⟨by simp [hlenOut'], fun j hj hjOut => ?_, hm'⟩
                    by_cases hjEq : j = i
                    · subst hjEq; rw [List.getElem_set_self]
                    · rw [List.getElem_set_ne (by omega)]
                      exact hLimInv j (by omega) (by rw [List.length_set] at hjOut; exact hjOut)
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
          have hiEq : i = nres := by c0_bv_omega
          subst hiEq
          have hOutEq : limbsVal (outXs'.take nres) =
              if op = 0#64 then (limbsVal (aXs.take na.toNat)).land (limbsVal (bXs.take nb.toNat))
              else if op = 1#64
                then (limbsVal (aXs.take na.toNat)).lor (limbsVal (bXs.take nb.toNat))
              else (limbsVal (aXs.take na.toNat)).xor (limbsVal (bXs.take nb.toNat)) :=
            limbsVal_bitwise_eq op hop aXs bXs outXs' na.toNat nb.toNat nres hna hnb (by omega) rfl
              (fun j hj => hLimInv j hj (by omega))
          exact bn_trim_tail_wp hTrim hnresLt64 (by omega) hmL hOutEq fun hLenLe hTakeEq =>
            hQ outXs' mL hlenOut' (by rw [hlenOut'] at hLenLe; exact hLenLe)
              hTakeEq (sep_unpick3_4 (by simpa [sep_assoc] using hmL))
  · intro J hJ
    sym =>
      fsteps_nogrp
      · tactic =>
          refine wp_join_tup _ _ (fun p2 m2 => p2.1 = BitVec.ofNat 64 nres ∧ m2 = m)
            (fun ⟨pv, ⟨⟩⟩ m2 ⟨hpv, hm2⟩ => by rw [wp_jump]; exact hJ (pv, ()) m2 ⟨hpv, hm2⟩) ?_
          intro Js1 hJs1
          sym =>
            fsteps
            · tactic =>
                exact hJs1 (na, ()) m ⟨by dsimp [nres]; simp [show op = 0#64 by assumption,
                  Nat.min_eq_left (by c0_bv_omega : na.toNat ≤ nb.toNat)], rfl⟩
            · tactic =>
                exact hJs1 (nb, ()) m ⟨by dsimp [nres]; simp [show op = 0#64 by assumption,
                  Nat.min_eq_right (by c0_bv_omega : nb.toNat ≤ na.toNat)], rfl⟩
      · tactic =>
          refine wp_join_tup _ _ (fun p2 m2 => p2.1 = BitVec.ofNat 64 nres ∧ m2 = m)
            (fun ⟨pv, ⟨⟩⟩ m2 ⟨hpv, hm2⟩ => by rw [wp_jump]; exact hJ (pv, ()) m2 ⟨hpv, hm2⟩) ?_
          intro Js1 hJs1
          sym =>
            fsteps
            · tactic =>
                exact hJs1 (na, ()) m ⟨by dsimp [nres]; simp [show op ≠ 0#64 by assumption,
                  Nat.max_eq_left (by c0_bv_omega : nb.toNat ≤ na.toNat)], rfl⟩
            · tactic =>
                exact hJs1 (nb, ()) m ⟨by dsimp [nres]; simp [show op ≠ 0#64 by assumption,
                  Nat.max_eq_right (by c0_bv_omega : na.toNat ≤ nb.toNat)], rfl⟩

end LeanQbe.T.LeanLCNF.Runtime.Proofs.BigNum
