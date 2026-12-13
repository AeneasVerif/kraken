/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.GrindCheckers.Cutsat.ProofsCommon
import LeanQbe.T.LeanLCNF.Runtime.Proofs.BigNum.L2bHelpers
import LeanQbe.T.Examples.GrindCheckers.Common.ProofPrelude
meta import LeanQbe.T.Logic.FrameCalc.C0Stepper
meta import LeanQbe.T.Logic.FrameCalc.Std.C0
meta import LeanQbe.T.Logic.FrameCalcExt.LoopTactic

/-!
# FrameCalc WP Proofs for Mode 0 `i128` Accumulators (`GrindCheckers.Cutsat.ProofsFastAcc`)

Proves (`set_option framecalc.check true`, `<= std3`):
- `lia_acc128_mul_add_wp`
- `lia_acc128_finish_wp`
- `lia_acc128_finish_mod_wp`
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.foldPk true

namespace LeanQbe.T.Examples.GrindCheckers.Cutsat

open Std Std.ExtHashMap
open LeanQbe.T LeanQbe.T.FC LeanQbe.T.Frontend.C0
open LeanQbe.T.LeanLCNF.Runtime.Proofs.BigNum
open scoped LeanQbe.T.FC

local macro "acc_omega" : tactic =>
  `(tactic| (
    dsimp only [Bool.toNat, Nat.add_zero] at *;
    (try rw [show (9223372036854775808 : BitVec 64) = 0x8000000000000000#64 from rfl] at *);
    wnf_omega))

/-! ## 1. `lia_acc128_mul_add_wp` -/

private theorem acc128_add_pos_step (a0 a1 a2 a3 plo phi : BitVec 64)
    (hnc2 : decide (2 ^ 64 ≤ a1.toNat + phi.toNat +
      Bool.toNat (decide (2 ^ 64 ≤ a0.toNat + plo.toNat + 0))) = false) :
    let c1 := decide (2 ^ 64 ≤ a0.toNat + plo.toNat + 0)
    let slo := a0 + plo + BitVec.ofNat 64 (Bool.toNat false)
    let shi := a1 + phi + BitVec.ofNat 64 (Bool.toNat c1)
    acc128Val [slo, shi, a2, a3] 0 =
      acc128Val [a0, a1, a2, a3] 0 + Int.ofNat (plo.toNat + 2 ^ 64 * phi.toNat) := by
  dsimp only
  have h1 := bv64_addc_eq a0 plo false
  have h2 := bv64_addc_eq a1 phi (decide (2 ^ 64 ≤ a0.toNat + plo.toNat + 0))
  simp only [Bool.toNat_false] at h1
  rw [hnc2] at h2
  simp only [Bool.toNat_false, Nat.zero_mul, Nat.zero_add] at h2
  unfold acc128Val acc128Pos acc128Neg
  simp only [Nat.mul_zero, Nat.zero_add, List.getD_cons_zero, List.getD_cons_succ,
    Int.ofNat_eq_natCast, Bool.toNat_false] at h1 h2 ⊢
  omega

private theorem acc128_add_neg_step (a0 a1 a2 a3 plo phi : BitVec 64)
    (hnc2 : decide (2 ^ 64 ≤ a3.toNat + phi.toNat +
      Bool.toNat (decide (2 ^ 64 ≤ a2.toNat + plo.toNat + 0))) = false) :
    let c1 := decide (2 ^ 64 ≤ a2.toNat + plo.toNat + 0)
    let slo := a2 + plo + BitVec.ofNat 64 (Bool.toNat false)
    let shi := a3 + phi + BitVec.ofNat 64 (Bool.toNat c1)
    acc128Val [a0, a1, slo, shi] 0 =
      acc128Val [a0, a1, a2, a3] 0 - Int.ofNat (plo.toNat + 2 ^ 64 * phi.toNat) := by
  dsimp only
  have h1 := bv64_addc_eq a2 plo false
  have h2 := bv64_addc_eq a3 phi (decide (2 ^ 64 ≤ a2.toNat + plo.toNat + 0))
  simp only [Bool.toNat_false] at h1
  rw [hnc2] at h2
  simp only [Bool.toNat_false, Nat.zero_mul, Nat.zero_add] at h2
  unfold acc128Val acc128Pos acc128Neg
  simp only [Nat.mul_zero, Nat.zero_add, List.getD_cons_zero, List.getD_cons_succ,
    Int.ofNat_eq_natCast, Bool.toNat_false] at h1 h2 ⊢
  omega

/-- WP proof for `lia_acc128_mul_add(acc, w, a)`. -/
public theorem lia_acc128_mul_add_wp (Γ : Env) :
    ∀ xs m Q X, liaAcc128MulAddSpec xs m Q X → Func.wp Γ lia_acc128_mul_add_body xs m Q X := by
  rintro ⟨acc, w, a, ⟨⟩⟩ m Q X ⟨as, R, hlen, hm, hQ⟩
  rcases as with _ | ⟨a0, _ | ⟨a1, _ | ⟨a2, _ | ⟨a3, _ | _⟩⟩⟩⟩ <;> try (simp at hlen)
  unfold Func.wp lia_acc128_mul_add_body
  sym =>
    fsteps_nogrp
    · tactic => exact hQ 0#64 [a0, a1, a2, a3] m (Or.inl rfl) rfl hm (fun h => absurd h (by decide))
    · tactic => exact hQ 0#64 [a0, a1, a2, a3] m (Or.inl rfl) rfl hm (fun h => absurd h (by decide))
    · tactic =>
        rename_i hneW
        have hneA : a ≠ 0x8000000000000000#64 := hc
        have ⟨hwNeg, _, hwInt⟩ := bv64_signed_mag w hneW
        have ⟨haNeg, _, haInt⟩ := bv64_signed_mag a hneA
        let wneg := w >>> 63#64
        let wmag := if wneg ≠ 0#64 then 0#64 - w else w
        let aneg := a >>> 63#64
        let amag := if aneg ≠ 0#64 then 0#64 - a else a
        refine wp_join_tup _ _ (fun p m1 => p.1 = wmag ∧ m = m1) ?_ ?_
        · rintro ⟨wm, ⟨⟩⟩ m1 ⟨hwm, hm1⟩
          dsimp only at hwm; rcases hwm with rfl; rcases hm1 with rfl
          refine wp_join_tup _ _ (fun p m2 => p.1 = amag ∧ m = m2) ?_ ?_
          · rintro ⟨am, ⟨⟩⟩ m2 ⟨ham, hm2⟩
            dsimp only at ham; rcases ham with rfl; rcases hm2 with rfl
            have hslot : (wneg ^^^ aneg) * 2#64 = 0#64 ∨ (wneg ^^^ aneg) * 2#64 = 2#64 := by
              rcases hwNeg with h1 | h1 <;> rcases haNeg with h2 | h2 <;>
                simp [wneg, aneg, h1, h2]
            have hmul : w.toInt * a.toInt =
                if (wneg ^^^ aneg) * 2#64 = 0#64 then Int.ofNat (wmag.toNat * amag.toNat)
                else -Int.ofNat (wmag.toNat * amag.toNat) := by
              have h2ne0 : (2#64 : BitVec 64) ≠ 0#64 := by decide
              have h1ne0 : (1#64 : BitVec 64) ≠ 0#64 := by decide
              rcases hwNeg with h1 | h1 <;> rcases haNeg with h2 | h2
              · have hwI : w.toInt = Int.ofNat wmag.toNat := by
                  simp [wmag, wneg, h1] at hwInt ⊢; exact hwInt
                have haI : a.toInt = Int.ofNat amag.toNat := by
                  simp [amag, aneg, h2] at haInt ⊢; exact haInt
                rw [hwI, haI]; simp [wneg, aneg, h1, h2]
              · have hwI : w.toInt = Int.ofNat wmag.toNat := by
                  simp [wmag, wneg, h1] at hwInt ⊢; exact hwInt
                have haI : a.toInt = -Int.ofNat amag.toNat := by
                  simp [amag, aneg, h2, h1ne0] at haInt ⊢; exact haInt
                rw [hwI, haI]; simp [wneg, aneg, h1, h2, h2ne0, Int.mul_neg]
              · have hwI : w.toInt = -Int.ofNat wmag.toNat := by
                  simp [wmag, wneg, h1, h1ne0] at hwInt ⊢; exact hwInt
                have haI : a.toInt = Int.ofNat amag.toNat := by
                  simp [amag, aneg, h2] at haInt ⊢; exact haInt
                rw [hwI, haI]; simp [wneg, aneg, h1, h2, h2ne0, Int.neg_mul]
              · have hwI : w.toInt = -Int.ofNat wmag.toNat := by
                  simp [wmag, wneg, h1, h1ne0] at hwInt ⊢; exact hwInt
                have haI : a.toInt = -Int.ofNat amag.toNat := by
                  simp [amag, aneg, h2, h1ne0] at haInt ⊢; exact haInt
                rw [hwI, haI]; simp [wneg, aneg, h1, h2, Int.neg_mul_neg]
            rcases hslot with h0 | h2
            · have hslot' : (w >>> OfNat.ofNat 63 ^^^ a >>> (BitVec.toNat
              (OfNat.ofNat 63 : BitVec 64) % 64)) * 2 = 0#64 := by
                have hlift : (a >>> (BitVec.toNat (OfNat.ofNat 63 : BitVec 64) % 64) : BitVec 64) =
                  a >>> (63 : BitVec 64) := by
                  apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_ushiftRight]
                simpa [wneg, aneg, hlift] using h0
              sym =>
                fsteps
                · tactic =>
                    dsimp only [lift2, Arg.val]
                    rw [hslot']
                    sym =>
                      fsteps
                      · tactic =>
                          exact hQ 0#64 [a0, a1, a2, a3] m (Or.inl rfl) rfl hm
                            (fun h => absurd h (by decide))
                      · tactic =>
                          refine hQ 1#64 _ _ (Or.inr rfl) rfl (by framecalc) (fun _ => ?_)
                          have hnc2 : decide (2 ^ 64 ≤ a1.toNat +
                              (BitVec.ofNat 64 (wmag.toNat * amag.toNat / 2 ^ 64)).toNat +
                              Bool.toNat (decide (2 ^ 64 ≤ a0.toNat + (wmag * amag).toNat + 0))) =
                                false := by
                            simp only [decide_eq_false_iff_not, BitVec.toNat_ofNat,
                              BitVec.toNat_mul]
                            simpa [Bool.toNat_false] using hc
                          have hmulPos : w.toInt * a.toInt = Int.ofNat (wmag.toNat * amag.toNat) :=
                            by
                            simpa [h0] using hmul
                          have hmulSplit : (wmag * amag).toNat + 2 ^ 64 *
                              (BitVec.ofNat 64 (wmag.toNat * amag.toNat / 2 ^ 64)).toNat =
                              wmag.toNat * amag.toNat := by
                            have ha := wmag.isLt; have hb := amag.isLt
                            have hlt : wmag.toNat * amag.toNat / 2 ^ 64 < 2 ^ 64 := by
                              have : wmag.toNat * amag.toNat < 2 ^ 64 * 2 ^ 64 :=
                                Nat.mul_lt_mul'' ha hb
                              omega
                            rw [BitVec.toNat_mul, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
                            omega
                          have hres := acc128_add_pos_step a0 a1 a2 a3 (wmag * amag)
                            (BitVec.ofNat 64 (wmag.toNat * amag.toNat / 2 ^ 64)) hnc2
                          rw [hmulSplit] at hres
                          rw [hmulPos]
                          exact hres
            · have hslot' : (w >>> OfNat.ofNat 63 ^^^ a >>> (BitVec.toNat
              (OfNat.ofNat 63 : BitVec 64) % 64)) * 2 = 2#64 := by
                have hlift : (a >>> (BitVec.toNat (OfNat.ofNat 63 : BitVec 64) % 64) : BitVec 64) =
                  a >>> (63 : BitVec 64) := by
                  apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_ushiftRight]
                simpa [wneg, aneg, hlift] using h2
              sym =>
                fsteps
                · tactic =>
                    dsimp only [lift2, Arg.val]
                    rw [hslot']
                    sym =>
                      fsteps
                      · tactic =>
                          exact hQ 0#64 [a0, a1, a2, a3] m (Or.inl rfl) rfl hm
                            (fun h => absurd h (by decide))
                      · tactic =>
                          refine hQ 1#64 _ _ (Or.inr rfl) rfl (by framecalc) (fun _ => ?_)
                          have hnc2 : decide (2 ^ 64 ≤ a3.toNat +
                              (BitVec.ofNat 64 (wmag.toNat * amag.toNat / 2 ^ 64)).toNat +
                              Bool.toNat (decide (2 ^ 64 ≤ a2.toNat + (wmag * amag).toNat + 0))) =
                                false := by
                            simp only [decide_eq_false_iff_not, BitVec.toNat_ofNat,
                              BitVec.toNat_mul]
                            simpa [Bool.toNat_false] using hc
                          have hmulNeg : w.toInt * a.toInt = -Int.ofNat (wmag.toNat * amag.toNat) :=
                            by
                            simpa [h2, show (2#64 : BitVec 64) ≠ 0#64 by decide] using hmul
                          have hmulSplit : (wmag * amag).toNat + 2 ^ 64 *
                              (BitVec.ofNat 64 (wmag.toNat * amag.toNat / 2 ^ 64)).toNat =
                              wmag.toNat * amag.toNat := by
                            have ha := wmag.isLt; have hb := amag.isLt
                            have hlt : wmag.toNat * amag.toNat / 2 ^ 64 < 2 ^ 64 := by
                              have : wmag.toNat * amag.toNat < 2 ^ 64 * 2 ^ 64 :=
                                Nat.mul_lt_mul'' ha hb
                              omega
                            rw [BitVec.toNat_mul, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
                            omega
                          have hres := acc128_add_neg_step a0 a1 a2 a3 (wmag * amag)
                            (BitVec.ofNat 64 (wmag.toNat * amag.toNat / 2 ^ 64)) hnc2
                          rw [hmulSplit] at hres
                          rw [hmulNeg]
                          exact hres
          · intro Ja hJa
            sym =>
              fsteps
              · tactic =>
                  have hc' : aneg ≠ 0#64 := by
                    dsimp only [lift2] at hc
                    intro h0; apply hc; simpa [aneg] using h0
                  exact hJa (0#64 - a, ()) m ⟨by simp [amag, hc'], rfl⟩
              · tactic =>
                  have hc' : aneg = 0#64 := by
                    dsimp only [lift2] at hc
                    simpa [aneg] using hc
                  exact hJa (a, ()) m ⟨by simp [amag, hc'], rfl⟩
        · intro Jw hJw
          sym =>
            fsteps
            · tactic =>
                have hc' : wneg ≠ 0#64 := hc
                exact hJw (0#64 - w, ()) m ⟨by simp [wmag, hc'], rfl⟩
            · tactic =>
                have hc' : wneg = 0#64 := hc
                exact hJw (w, ()) m ⟨by simp [wmag, hc'], rfl⟩

/-! ## 2. `lia_acc128_finish_wp` & `lia_acc128_finish_mod_wp` -/

private theorem sub128_ge_eq (plo phi nlo nhi : BitVec 64)
    (hge : nlo.toNat + 2 ^ 64 * nhi.toNat ≤ plo.toNat + 2 ^ 64 * phi.toNat) :
    let b1 := decide (plo.toNat < nlo.toNat + 0)
    let dlo := plo - nlo - BitVec.ofNat 64 (Bool.toNat false)
    let dhi := phi - nhi - BitVec.ofNat 64 (Bool.toNat b1)
    dlo.toNat + 2 ^ 64 * dhi.toNat =
      (plo.toNat + 2 ^ 64 * phi.toNat) - (nlo.toNat + 2 ^ 64 * nhi.toNat) := by
  dsimp only
  have h1 := bv64_subb_eq plo nlo false
  have h2 := bv64_subb_eq phi nhi (decide (plo.toNat < nlo.toNat + 0))
  simp only [Bool.toNat_false, Nat.add_zero] at h1
  have hplo := plo.isLt; have hnlo := nlo.isLt
  have hphi := phi.isLt; have hnhi := nhi.isLt
  have hb2 : decide (phi.toNat < nhi.toNat +
      Bool.toNat (decide (plo.toNat < nlo.toNat + 0))) = false := by
    simp only [decide_eq_false_iff_not, Nat.not_lt]
    by_cases hlt : plo.toNat < nlo.toNat
    · simp only [Nat.add_zero, hlt, decide_true, Bool.toNat_true]
      omega
    · simp only [Nat.add_zero, hlt, decide_false, Bool.toNat_false, Nat.add_zero]
      omega
  rw [hb2] at h2
  simp only [Bool.toNat_false, Nat.zero_mul, Nat.add_zero] at h2
  by_cases hlt : plo.toNat < nlo.toNat
  · simp only [Nat.add_zero, hlt, decide_true, Bool.toNat_true, Nat.one_mul,
      Bool.toNat_false] at h1 h2 ⊢
    omega
  · simp only [Nat.add_zero, hlt, decide_false, Bool.toNat_false, Nat.zero_mul,
      Nat.add_zero] at h1 h2 ⊢
    omega

private theorem finish_pos_int (a0 a1 a2 a3 : BitVec 64)
    (hge : a2.toNat + 2 ^ 64 * a3.toNat ≤ a0.toNat + 2 ^ 64 * a1.toNat)
    (hdhi : a1 - a3 - BitVec.ofNat 64 (Bool.toNat (decide (a0.toNat < a2.toNat + 0))) = 0#64)
    (hdlo : (a0 - a2 - BitVec.ofNat 64 (Bool.toNat false)).toNat < 2 ^ 63) :
    (a0 - a2 - BitVec.ofNat 64 (Bool.toNat false)).toInt = acc128Val [a0, a1, a2, a3] 0 := by
  have hsub := sub128_ge_eq a0 a1 a2 a3 hge
  have hdhi0 : (a1 - a3 - BitVec.ofNat 64 (Bool.toNat (decide (a0.toNat < a2.toNat + 0)))).toNat =
    0 := by
    rw [hdhi]; rfl
  rw [bv64_toInt_of_lt_pow63 _ hdlo]
  have hsub' := hsub; dsimp only at hsub'
  rw [hdhi0, Nat.mul_zero, Nat.add_zero] at hsub'
  unfold acc128Val acc128Pos acc128Neg
  simp only [Nat.mul_zero, Nat.zero_add, List.getD_cons_zero, List.getD_cons_succ,
    Int.ofNat_eq_natCast]
  omega

private theorem finish_neg_int (a0 a1 a2 a3 : BitVec 64)
    (hge : a0.toNat + 2 ^ 64 * a1.toNat ≤ a2.toNat + 2 ^ 64 * a3.toNat)
    (hdhi : a3 - a1 - BitVec.ofNat 64 (Bool.toNat (decide (a2.toNat < a0.toNat + 0))) = 0#64)
    (hdlo : (a2 - a0 - BitVec.ofNat 64 (Bool.toNat false)).toNat < 2 ^ 63) :
    (0#64 - (a2 - a0 - BitVec.ofNat 64 (Bool.toNat false))).toInt =
      acc128Val [a0, a1, a2, a3] 0 := by
  have hsub := sub128_ge_eq a2 a3 a0 a1 hge
  have hdhi0 : (a3 - a1 - BitVec.ofNat 64 (Bool.toNat (decide (a2.toNat < a0.toNat + 0)))).toNat =
    0 := by
    rw [hdhi]; rfl
  rw [bv64_neg_mag_toInt _ hdlo]
  have hsub' := hsub; dsimp only at hsub'
  rw [hdhi0, Nat.mul_zero, Nat.add_zero] at hsub'
  unfold acc128Val acc128Pos acc128Neg
  simp only [Nat.mul_zero, Nat.zero_add, List.getD_cons_zero, List.getD_cons_succ,
    Int.ofNat_eq_natCast]
  omega

/-- WP proof for `lia_acc128_finish(acc, out_p)`. -/
public theorem lia_acc128_finish_wp (Γ : Env) :
    ∀ xs m Q X, liaAcc128FinishSpec xs m Q X → Func.wp Γ lia_acc128_finish_body xs m Q X := by
  rintro ⟨acc, outP, ⟨⟩⟩ m Q X ⟨as, v0, R, hlen, hm, hQ⟩
  rcases as with _ | ⟨a0, _ | ⟨a1, _ | ⟨a2, _ | ⟨a3, _ | _⟩⟩⟩⟩ <;> try (simp at hlen)
  unfold Func.wp lia_acc128_finish_body
  sym =>
    fsteps
    · tactic => exact hQ 0#64 v0 m (Or.inl rfl) hm (fun h => absurd h (by decide))
    · tactic => exact hQ 0#64 v0 m (Or.inl rfl) hm (fun h => absurd h (by decide))
    · tactic =>
        exact hQ 1#64 _ _ (Or.inr rfl) (sep_assoc_l3 (by assumption)) (fun _ =>
          finish_pos_int a0 a1 a2 a3 (by have := a0.isLt; have := a2.isLt; acc_omega)
            (by acc_omega) (by acc_omega))
    · tactic => exact hQ 0#64 v0 m (Or.inl rfl) hm (fun h => absurd h (by decide))
    · tactic => exact hQ 0#64 v0 m (Or.inl rfl) hm (fun h => absurd h (by decide))
    · tactic =>
        exact hQ 1#64 _ _ (Or.inr rfl) (sep_assoc_l3 (by assumption)) (fun _ =>
          finish_pos_int a0 a1 a2 a3 (by have := a0.isLt; have := a2.isLt; acc_omega)
            (by acc_omega) (by acc_omega))
    · tactic => exact hQ 0#64 v0 m (Or.inl rfl) hm (fun h => absurd h (by decide))
    · tactic => exact hQ 0#64 v0 m (Or.inl rfl) hm (fun h => absurd h (by decide))
    · tactic =>
        exact hQ 1#64 _ _ (Or.inr rfl) (sep_assoc_l3 (by assumption)) (fun _ =>
          finish_neg_int a0 a1 a2 a3 (by have := a0.isLt; have := a2.isLt; acc_omega)
            (by acc_omega) (by acc_omega))
    · tactic => exact hQ 0#64 v0 m (Or.inl rfl) hm (fun h => absurd h (by decide))
    · tactic => exact hQ 0#64 v0 m (Or.inl rfl) hm (fun h => absurd h (by decide))
    · tactic =>
        exact hQ 1#64 _ _ (Or.inr rfl) (sep_assoc_l3 (by assumption)) (fun _ =>
          finish_neg_int a0 a1 a2 a3 (by have := a0.isLt; have := a2.isLt; acc_omega)
            (by acc_omega) (by acc_omega))

private theorem finish_mod_pos (a0 a1 a2 a3 d : BitVec 64)
    (hdPos : 0 < d.toNat) (hdLt : d.toNat < 2 ^ 63)
    (hge : a2.toNat + 2 ^ 64 * a3.toNat ≤ a0.toNat + 2 ^ 64 * a1.toNat)
    (hdhi : a1 - a3 - BitVec.ofNat 64 (Bool.toNat (decide (a0.toNat < a2.toNat + 0))) = 0#64) :
    let dlo := a0 - a2 - BitVec.ofNat 64 (Bool.toNat false)
    0 < d.toNat ∧ d.toNat < 2 ^ 63 ∧
    (dlo % d).toInt = (acc128Val [a0, a1, a2, a3] 0).emod (Int.ofNat d.toNat) ∧
    (dlo % d).toNat < d.toNat := by
  dsimp only
  have hsub := sub128_ge_eq a0 a1 a2 a3 hge
  have hdhi0 : (a1 - a3 - BitVec.ofNat 64 (Bool.toNat (decide (a0.toNat < a2.toNat + 0)))).toNat =
    0 := by
    rw [hdhi]; rfl
  let dlo := a0 - a2 - BitVec.ofNat 64 (Bool.toNat false)
  have hrem : (dlo % d).toNat = dlo.toNat % d.toNat := BitVec.toNat_umod
  have hremLt : (dlo % d).toNat < d.toNat := by rw [hrem]; exact Nat.mod_lt _ hdPos
  refine ⟨hdPos, hdLt, ?_, hremLt⟩
  rw [bv64_toInt_of_lt_pow63 _ (Nat.lt_trans hremLt hdLt), hrem]
  unfold acc128Val acc128Pos acc128Neg
  simp only [Nat.mul_zero, Nat.zero_add, List.getD_cons_zero, List.getD_cons_succ,
    Int.ofNat_eq_natCast]
  have hdloEq : dlo.toNat =
      (a0.toNat + 2 ^ 64 * a1.toNat) - (a2.toNat + 2 ^ 64 * a3.toNat) := by
    have hsub' := hsub
    dsimp only at hsub'
    rw [hdhi0, Nat.mul_zero, Nat.add_zero] at hsub'
    exact hsub'
  change ((dlo.toNat % d.toNat : Nat) : Int) =
    ((a0.toNat + 2 ^ 64 * a1.toNat : Nat) - (a2.toNat + 2 ^ 64 * a3.toNat : Nat) : Int).emod
      (d.toNat : Int)
  rw [show ((a0.toNat + 2 ^ 64 * a1.toNat : Nat) - (a2.toNat + 2 ^ 64 * a3.toNat : Nat) : Int) =
      (dlo.toNat : Int) by omega]
  rfl

private theorem finish_mod_neg_zero (a0 a1 a2 a3 d : BitVec 64)
    (hdPos : 0 < d.toNat) (hdLt : d.toNat < 2 ^ 63)
    (hge : a0.toNat + 2 ^ 64 * a1.toNat ≤ a2.toNat + 2 ^ 64 * a3.toNat)
    (hdhi : a3 - a1 - BitVec.ofNat 64 (Bool.toNat (decide (a2.toNat < a0.toNat + 0))) = 0#64)
    (hr0 : (a2 - a0 - BitVec.ofNat 64 (Bool.toNat false)) % d = 0#64) :
    0 < d.toNat ∧ d.toNat < 2 ^ 63 ∧
    (0#64 : BitVec 64).toInt = (acc128Val [a0, a1, a2, a3] 0).emod (Int.ofNat d.toNat) ∧
    (0#64 : BitVec 64).toNat < d.toNat := by
  have hsub := sub128_ge_eq a2 a3 a0 a1 hge
  have hdhi0 : (a3 - a1 - BitVec.ofNat 64 (Bool.toNat (decide (a2.toNat < a0.toNat + 0)))).toNat =
    0 := by
    rw [hdhi]; rfl
  let dlo := a2 - a0 - BitVec.ofNat 64 (Bool.toNat false)
  have hrem : (dlo % d).toNat = dlo.toNat % d.toNat := BitVec.toNat_umod
  have hm0 : dlo.toNat % d.toNat = 0 := by rw [← hrem, hr0]; rfl
  have hval : acc128Val [a0, a1, a2, a3] 0 = -Int.ofNat dlo.toNat := by
    have hdloEq : dlo.toNat =
        (a2.toNat + 2 ^ 64 * a3.toNat) - (a0.toNat + 2 ^ 64 * a1.toNat) := by
      have hsub' := hsub; dsimp only at hsub'
      rw [hdhi0, Nat.mul_zero, Nat.add_zero] at hsub'; exact hsub'
    unfold acc128Val acc128Pos acc128Neg
    simp only [Nat.mul_zero, Nat.zero_add, List.getD_cons_zero, List.getD_cons_succ,
      Int.ofNat_eq_natCast]
    omega
  rw [hval, neg_emod_eq dlo.toNat d.toNat hdPos]
  simp only [hm0, ↓reduceIte]
  exact ⟨hdPos, hdLt, rfl, hdPos⟩

private theorem finish_mod_neg_nz (a0 a1 a2 a3 d : BitVec 64)
    (hdPos : 0 < d.toNat) (hdLt : d.toNat < 2 ^ 63)
    (hge : a0.toNat + 2 ^ 64 * a1.toNat ≤ a2.toNat + 2 ^ 64 * a3.toNat)
    (hdhi : a3 - a1 - BitVec.ofNat 64 (Bool.toNat (decide (a2.toNat < a0.toNat + 0))) = 0#64)
    (hrne : (a2 - a0 - BitVec.ofNat 64 (Bool.toNat false)) % d ≠ 0#64) :
    let dlo := a2 - a0 - BitVec.ofNat 64 (Bool.toNat false)
    0 < d.toNat ∧ d.toNat < 2 ^ 63 ∧
    (d - dlo % d).toInt = (acc128Val [a0, a1, a2, a3] 0).emod (Int.ofNat d.toNat) ∧
    (d - dlo % d).toNat < d.toNat := by
  dsimp only
  have hsub := sub128_ge_eq a2 a3 a0 a1 hge
  have hdhi0 : (a3 - a1 - BitVec.ofNat 64 (Bool.toNat (decide (a2.toNat < a0.toNat + 0)))).toNat =
    0 := by
    rw [hdhi]; rfl
  let dlo := a2 - a0 - BitVec.ofNat 64 (Bool.toNat false)
  have hrem : (dlo % d).toNat = dlo.toNat % d.toNat := BitVec.toNat_umod
  have hmNe : dlo.toNat % d.toNat ≠ 0 := fun hc =>
    hrne (BitVec.eq_of_toNat_eq (by rw [hrem]; exact hc))
  have hremLt : dlo.toNat % d.toNat < d.toNat := Nat.mod_lt _ hdPos
  have hdiff : (d - dlo % d).toNat = d.toNat - dlo.toNat % d.toNat := by
    rw [BitVec.toNat_sub, hrem]; omega
  have hval : acc128Val [a0, a1, a2, a3] 0 = -Int.ofNat dlo.toNat := by
    have hdloEq : dlo.toNat =
        (a2.toNat + 2 ^ 64 * a3.toNat) - (a0.toNat + 2 ^ 64 * a1.toNat) := by
      have hsub' := hsub; dsimp only at hsub'
      rw [hdhi0, Nat.mul_zero, Nat.add_zero] at hsub'; exact hsub'
    unfold acc128Val acc128Pos acc128Neg
    simp only [Nat.mul_zero, Nat.zero_add, List.getD_cons_zero, List.getD_cons_succ,
      Int.ofNat_eq_natCast]
    omega
  rw [hval, neg_emod_eq dlo.toNat d.toNat hdPos]
  simp only [hmNe, ↓reduceIte]
  refine ⟨hdPos, hdLt, ?_, by rw [hdiff]; omega⟩
  rw [bv64_toInt_of_lt_pow63 _ (by rw [hdiff]; omega), hdiff]

/-- WP proof for `lia_acc128_finish_mod(acc, d, out_p)`. -/
public theorem lia_acc128_finish_mod_wp (Γ : Env) :
    ∀ xs m Q X, liaAcc128FinishModSpec xs m Q X →
      Func.wp Γ lia_acc128_finish_mod_body xs m Q X := by
  rintro ⟨acc, d, outP, ⟨⟩⟩ m Q X ⟨as, v0, R, hlen, hm, hQ⟩
  rcases as with _ | ⟨a0, _ | ⟨a1, _ | ⟨a2, _ | ⟨a3, _ | _⟩⟩⟩⟩ <;> try (simp at hlen)
  unfold Func.wp lia_acc128_finish_mod_body
  sym =>
    fsteps
    · tactic => exact hQ 0#64 v0 m (Or.inl rfl) hm (fun h => absurd h (by decide))
    · tactic => exact hQ 0#64 v0 m (Or.inl rfl) hm (fun h => absurd h (by decide))
    · tactic => exact hQ 0#64 v0 m (Or.inl rfl) hm (fun h => absurd h (by decide))
    · tactic =>
        exact hQ 1#64 _ _ (Or.inr rfl) (sep_assoc_l3 (by assumption)) (fun _ =>
          finish_mod_pos a0 a1 a2 a3 d (by acc_omega) (by acc_omega)
            (by have := a0.isLt; have := a2.isLt; acc_omega) (by acc_omega))
    · tactic => exact hQ 0#64 v0 m (Or.inl rfl) hm (fun h => absurd h (by decide))
    · tactic =>
        exact hQ 1#64 _ _ (Or.inr rfl) (sep_assoc_l3 (by assumption)) (fun _ =>
          finish_mod_pos a0 a1 a2 a3 d (by acc_omega) (by acc_omega)
            (by have := a0.isLt; have := a2.isLt; acc_omega) (by acc_omega))
    · tactic => exact hQ 0#64 v0 m (Or.inl rfl) hm (fun h => absurd h (by decide))
    · tactic =>
        exact hQ 1#64 _ _ (Or.inr rfl) (sep_assoc_l3 (by assumption)) (fun _ =>
          finish_mod_neg_zero a0 a1 a2 a3 d (by acc_omega) (by acc_omega)
            (by have := a0.isLt; have := a2.isLt; acc_omega) (by acc_omega) (by acc_omega))
    · tactic =>
        exact hQ 1#64 _ _ (Or.inr rfl) (sep_assoc_l3 (by assumption)) (fun _ =>
          finish_mod_neg_nz a0 a1 a2 a3 d (by acc_omega) (by acc_omega)
            (by have := a0.isLt; have := a2.isLt; acc_omega) (by acc_omega) (by acc_omega))
    · tactic => exact hQ 0#64 v0 m (Or.inl rfl) hm (fun h => absurd h (by decide))
    · tactic =>
        exact hQ 1#64 _ _ (Or.inr rfl) (sep_assoc_l3 (by assumption)) (fun _ =>
          finish_mod_neg_zero a0 a1 a2 a3 d (by acc_omega) (by acc_omega)
            (by have := a0.isLt; have := a2.isLt; acc_omega) (by acc_omega) (by acc_omega))
    · tactic =>
        exact hQ 1#64 _ _ (Or.inr rfl) (sep_assoc_l3 (by assumption)) (fun _ =>
          finish_mod_neg_nz a0 a1 a2 a3 d (by acc_omega) (by acc_omega)
            (by have := a0.isLt; have := a2.isLt; acc_omega) (by acc_omega) (by acc_omega))

end LeanQbe.T.Examples.GrindCheckers.Cutsat
