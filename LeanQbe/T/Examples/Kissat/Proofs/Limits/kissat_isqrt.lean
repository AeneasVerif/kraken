/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Src.Limits
public import LeanQbe.T.Examples.Kissat.Spec.Limits.kissat_isqrt
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.ControlComb
import LeanQbe.T.Logic.Arith

/-!
# FrameCalc WP Proof of `kissat_isqrt` (`Proofs.Limits.kissat_isqrt`)
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Kissat.Proofs.Limits

open LeanQbe.T
open LeanQbe.T.FC
open scoped LeanQbe.T.FC
open LeanQbe.T.Examples.Kissat.Src.Limits
open LeanQbe.T.Examples.Kissat.Spec.Limits

private def IsqrtLoop1Inv (x0 : Nat) (bit : BitVec 64) : Prop :=
  ∃ k : Nat, k ≤ 31 ∧ bit.toNat = 4 ^ k ∧ x0 < 4 ^ (k + 1)

private def IsqrtLoop2Inv (x0 : Nat) (xr rr bit : BitVec 64) : Prop :=
  if bit = 0#64 then
    rr.toNat * rr.toNat ≤ x0 ∧ x0 < (rr.toNat + 1) * (rr.toNat + 1)
  else
    ∃ k s : Nat,
      k ≤ 31 ∧ bit.toNat = 4 ^ k ∧ rr.toNat = 4 * s * 4 ^ k ∧
      s * s * (4 * 4 ^ k) + xr.toNat = x0 ∧ xr.toNat < (2 * s + 1) * (4 * 4 ^ k)

private theorem isqrt_pow4_ge1 (k : Nat) : 1 ≤ 4 ^ k :=
  Nat.one_le_pow k 4 (by omega)

private theorem isqrt_loop1_init {x0 : Nat} (hxlt : x0 < 2 ^ 64) :
    IsqrtLoop1Inv x0 (1#64 <<< 62) := by
  refine ⟨31, Nat.le_refl 31, ?_, ?_⟩
  · decide
  · have h64 : 4 ^ 32 = 2 ^ 64 := by decide
    omega

private theorem isqrt_loop1_step {x0 : Nat} (hx2 : 2 ≤ x0) {bit : BitVec 64}
    (hinv : IsqrtLoop1Inv x0 bit) (hgt : x0 < bit.toNat) :
    IsqrtLoop1Inv x0 (bit >>> 2) ∧ (bit >>> 2).toNat < bit.toNat := by
  rcases hinv with ⟨k, hk, hbit, hx⟩
  cases k with
  | zero =>
    simp only [Nat.pow_zero] at hbit
    omega
  | succ k' =>
    have hpow : 4 ^ (k' + 1) = 4 * 4 ^ k' := by rw [Nat.pow_succ]; omega
    have hbit' : (bit >>> 2).toNat = 4 ^ k' := by
      simp only [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, Nat.pow_two, hbit, hpow]
      omega
    have hp := isqrt_pow4_ge1 k'
    refine ⟨⟨k', by omega, hbit', by omega⟩, ?_⟩
    omega

private theorem isqrt_loop1_to_loop2 {x : BitVec 64} {bit : BitVec 64}
    (hinv : IsqrtLoop1Inv x.toNat bit) :
    IsqrtLoop2Inv x.toNat x 0#64 bit := by
  rcases hinv with ⟨k, hk, hbit, hx⟩
  have hp := isqrt_pow4_ge1 k
  have hne : bit ≠ 0#64 := fun h => by subst h; simp at hbit; omega
  unfold IsqrtLoop2Inv
  rw [ite_eq_right_iff.mpr (fun h => absurd h hne)]
  rw [Nat.pow_succ, Nat.mul_comm] at hx
  exact ⟨k, 0, hk, hbit, by simp, by simp, by simpa using hx⟩

private theorem isqrt_loop2_sum_lt {k s x0 : Nat} (hk : k ≤ 31) (hx0 : x0 < 2 ^ 64)
    (hsq : s * s * (4 * 4 ^ k) ≤ x0) :
    (4 * s + 1) * 4 ^ k < 2 ^ 64 := by
  have hp : 1 ≤ 4 ^ k := isqrt_pow4_ge1 k
  have h31 : 4 ^ 31 = 2 ^ 62 := by decide
  by_cases hs : s = 0
  · subst hs
    have hle : 4 ^ k ≤ 4 ^ 31 := Nat.pow_le_pow_right (by omega) hk
    omega
  · have hk30 : k ≤ 30 := by
      by_cases hk31 : k = 31
      · subst hk31
        have h1 : 1 ≤ s * s := Nat.mul_pos (Nat.pos_of_ne_zero hs) (Nat.pos_of_ne_zero hs)
        have h2 : 4 * 4 ^ 31 ≤ s * s * (4 * 4 ^ 31) := by
          calc 4 * 4 ^ 31 = 1 * (4 * 4 ^ 31) := (Nat.one_mul _).symm
            _ ≤ s * s * (4 * 4 ^ 31) := Nat.mul_le_mul_right _ h1
        omega
      · omega
    have h2k_pow : 4 ^ k = 2 ^ k * 2 ^ k := by
      rw [show (4 : Nat) = 2 * 2 by rfl, Nat.mul_pow]
    have h2k_le : 2 ^ k ≤ 2 ^ 30 := Nat.pow_le_pow_right (by omega) hk30
    have h4k_le : 4 ^ k ≤ 4 ^ 30 := Nat.pow_le_pow_right (by omega) hk30
    have h430 : 4 ^ 30 = 2 ^ 60 := by decide
    have hs2k_eq : (s * 2 ^ k) * (s * 2 ^ k) = s * s * 4 ^ k := by
      rw [h2k_pow]; ac_rfl
    have hs2k_sq : 4 * ((s * 2 ^ k) * (s * 2 ^ k)) ≤ x0 := by
      rw [hs2k_eq]; rw [Nat.mul_left_comm] at hsq; exact hsq
    have hs2k_lt : s * 2 ^ k < 2 ^ 31 := by
      by_cases hlt : s * 2 ^ k < 2 ^ 31
      · exact hlt
      · exfalso
        have hge : 2 ^ 31 ≤ s * 2 ^ k := Nat.le_of_not_lt hlt
        have hsq_ge : 2 ^ 31 * 2 ^ 31 ≤ (s * 2 ^ k) * (s * 2 ^ k) := Nat.mul_le_mul hge hge
        have : 2 ^ 31 * 2 ^ 31 = 2 ^ 62 := by decide
        omega
    have h4s_le : 4 * s * 4 ^ k ≤ 4 * (2 ^ 31 - 1) * 2 ^ 30 := by
      have h1 : 4 * s * 4 ^ k = 4 * ((s * 2 ^ k) * 2 ^ k) := by rw [h2k_pow]; ac_rfl
      have h2 : (s * 2 ^ k) * 2 ^ k ≤ (2 ^ 31 - 1) * 2 ^ 30 :=
        Nat.mul_le_mul (by omega) h2k_le
      omega
    rw [Nat.add_mul, Nat.one_mul]
    omega

private theorem isqrt_sq_step_id (s p : Nat) :
    (2 * s + 1) * (2 * s + 1) * p = s * s * (4 * p) + (4 * s + 1) * p := by
  simp only [Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one, Nat.mul_assoc]
  have h1 : 2 * (s * (2 * (s * p))) = s * (s * (4 * p)) := by ac_rfl
  omega

private theorem isqrt_twice_sq_id (s p : Nat) :
    (2 * s) * (2 * s) * p = s * s * (4 * p) := by
  simp only [Nat.mul_assoc]; ac_rfl

private theorem isqrt_loop2_step {x0 : Nat} (hx0 : x0 < 2 ^ 64) {xr rr bit : BitVec 64}
    (hinv : IsqrtLoop2Inv x0 xr rr bit) (hne : bit ≠ 0#64) :
    let rr_half := rr >>> 1
    let sum := rr + bit
    let bit' := bit >>> 2
    (sum.toNat ≤ xr.toNat → IsqrtLoop2Inv x0 (xr - sum) (rr_half + bit) bit') ∧
    (xr.toNat < sum.toNat → IsqrtLoop2Inv x0 xr rr_half bit') ∧
    bit'.toNat < bit.toNat := by
  unfold IsqrtLoop2Inv at hinv
  rw [ite_eq_right_iff.mpr (fun h => absurd h hne)] at hinv
  rcases hinv with ⟨k, s, hk, hbit, hrr, hsq, hxr⟩
  have hp : 1 ≤ 4 ^ k := isqrt_pow4_ge1 k
  have hsum_bd : (4 * s + 1) * 4 ^ k < 2 ^ 64 := isqrt_loop2_sum_lt hk hx0 (by omega)
  have hsum_nat : (rr + bit).toNat = (4 * s + 1) * 4 ^ k := by
    simp only [BitVec.toNat_add, hrr, hbit]
    rw [show 4 * s * 4 ^ k + 4 ^ k = (4 * s + 1) * 4 ^ k by simp [Nat.add_mul],
      Nat.mod_eq_of_lt hsum_bd]
  have hhalf_nat : (rr >>> 1).toNat = 2 * s * 4 ^ k := by
    simp only [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, Nat.pow_one, hrr]
    rw [show 4 * s * 4 ^ k = (2 * s * 4 ^ k) * 2 by
      rw [show (4 : Nat) = 2 * 2 by rfl]; ac_rfl,
      Nat.mul_div_cancel _ (by omega)]
  have hrr1_bd : (2 * s + 1) * 4 ^ k < 2 ^ 64 :=
    Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ (by omega)) hsum_bd
  have hrr1_nat : (rr >>> 1 + bit).toNat = (2 * s + 1) * 4 ^ k := by
    simp only [BitVec.toNat_add, hhalf_nat, hbit]
    have heq : 2 * s * 4 ^ k + 4 ^ k = (2 * s + 1) * 4 ^ k := by
      simp only [Nat.add_mul, Nat.one_mul]
    rw [heq, Nat.mod_eq_of_lt hrr1_bd]
  cases k with
  | zero =>
    simp only [Nat.pow_zero, Nat.mul_one] at hbit hrr hsum_nat hhalf_nat hrr1_nat hsq hxr
    have hbit'_zero : bit >>> 2 = 0#64 := by
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, Nat.pow_two, hbit,
        BitVec.toNat_ofNat]
    refine ⟨?_, ?_, ?_⟩
    · intro hle
      simp only [IsqrtLoop2Inv, hbit'_zero, ↓reduceIte, hrr1_nat]
      have h1 := isqrt_sq_step_id s 1
      simp only [Nat.mul_one] at h1
      have h3 : (2 * s + 1 + 1) * (2 * s + 1 + 1) = (2 * s + 1) * (2 * s + 1) + (4 * s + 3) := by
        simp only [Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one]; omega
      rw [hsum_nat] at hle
      omega
    · intro hlt
      simp only [IsqrtLoop2Inv, hbit'_zero, ↓reduceIte, hhalf_nat]
      rw [hsum_nat] at hlt
      have h1 := isqrt_twice_sq_id s 1
      simp only [Nat.mul_one] at h1
      have h3 : (2 * s + 1) * (2 * s + 1) = (2 * s) * (2 * s) + (4 * s + 1) := by
        simp only [Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one]; omega
      omega
    · simp [hbit'_zero, hbit]
  | succ k' =>
    have hpow : 4 ^ (k' + 1) = 4 * 4 ^ k' := by rw [Nat.pow_succ]; omega
    have hbit'_nat : (bit >>> 2).toNat = 4 ^ k' := by
      simp only [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, Nat.pow_two, hbit, hpow]
      omega
    have hp' := isqrt_pow4_ge1 k'
    have hbit'_ne : bit >>> 2 ≠ 0#64 := fun h => by
      have hz : (bit >>> 2).toNat = 0 := congrArg BitVec.toNat h
      omega
    refine ⟨?_, ?_, ?_⟩
    · intro hle
      unfold IsqrtLoop2Inv
      rw [ite_eq_right_iff.mpr (fun h => absurd h hbit'_ne)]
      have hsub : (xr - (rr + bit)).toNat = xr.toNat - (4 * s + 1) * 4 ^ (k' + 1) := by
        rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr hle), hsum_nat]
      refine ⟨k', 2 * s + 1, by omega, hbit'_nat, ?_, ?_, ?_⟩
      · rw [hrr1_nat, hpow]; ac_rfl
      · have hid := isqrt_sq_step_id s (4 * 4 ^ k')
        have h4s : (4 * s + 1) * (4 * 4 ^ k') = 4 * ((4 * s + 1) * 4 ^ k') := by ac_rfl
        have hle' : (4 * s + 1) * 4 ^ (k' + 1) ≤ xr.toNat := by rw [← hsum_nat]; exact hle
        rw [hpow] at hsq hsub hle'
        rw [hsub, hid]
        omega
      · have hle' : (4 * s + 1) * 4 ^ (k' + 1) ≤ xr.toNat := by rw [← hsum_nat]; exact hle
        rw [hpow] at hxr hsub hle'
        rw [hsub]
        have ha : (2 * (2 * s + 1) + 1) * (4 * 4 ^ k') =
            4 * (s * (4 * 4 ^ k')) + 3 * (4 * 4 ^ k') := by
          rw [show 2 * (2 * s + 1) + 1 = 4 * s + 3 by omega, Nat.add_mul, Nat.mul_assoc]
        have hb : (2 * s + 1) * (4 * (4 * 4 ^ k')) =
            8 * (s * (4 * 4 ^ k')) + 4 * (4 * 4 ^ k') := by
          rw [Nat.add_mul, Nat.one_mul,
            show (2 * s) * (4 * (4 * 4 ^ k')) = 8 * (s * (4 * 4 ^ k')) by
              rw [show (8 : Nat) = 2 * 4 by rfl]; ac_rfl]
        have hc : (4 * s + 1) * (4 * 4 ^ k') = 4 * (s * (4 * 4 ^ k')) + 4 * 4 ^ k' := by
          rw [Nat.add_mul, Nat.one_mul, Nat.mul_assoc]
        rw [ha, hc]
        rw [hb] at hxr
        omega
    · intro hlt
      unfold IsqrtLoop2Inv
      rw [ite_eq_right_iff.mpr (fun h => absurd h hbit'_ne)]
      rw [hsum_nat, hpow] at hlt
      refine ⟨k', 2 * s, by omega, hbit'_nat, ?_, ?_, ?_⟩
      · rw [hhalf_nat, hpow, show (4 : Nat) = 2 * 2 by rfl]; ac_rfl
      · have hid := isqrt_twice_sq_id s (4 * 4 ^ k')
        rw [hpow] at hsq
        rw [hid]; exact hsq
      · have hub : (2 * (2 * s) + 1) * (4 * 4 ^ k') = (4 * s + 1) * (4 * 4 ^ k') := by
          rw [show 2 * (2 * s) = 4 * s by omega]
        rw [hub]; exact hlt
    · rw [hbit'_nat, hbit, hpow]; omega

public theorem kissat_isqrt_wp (_Γ : Env) :
    ∀ a m Q X, isqrtSpec a m Q X → Func.wp _Γ kissat_isqrt_body a m Q X := by
  intro (x, ()) m Q X hQ
  have hQw : False ∨ isqrtSpec (x, ()) m Q X := Or.inr hQ
  clear hQ
  unfold Func.wp kissat_isqrt_body
  sym =>
    fsteps_nogrp
    · ftactic => (
        rcases hQw with hF | hQ
        · exact hF.elim
        have hx1 : x.toNat ≤ 1 := by assumption
        have hsq : x.toNat * x.toNat ≤ x.toNat := by
          by_cases h0 : x.toNat = 0
          · simp [h0]
          · have h1 : x.toNat = 1 := by omega
            simp [h1]
        exact hQ x hsq (fun _ => rfl) (fun hx2 => absurd hx2 (by omega)))
    · ftactic => (
        have hx2 : ¬ x.toNat ≤ 1 := by assumption
        have hx2' : 2 ≤ x.toNat := by omega
        refine wp_loop_inv (ts := [i64])
          (fun (bit, ()) ml => ml = m ∧ IsqrtLoop1Inv x.toNat bit)
          (fun (bit, ()) _ => bit.toNat) ?_ ?_
        · intro _ hLoop1
          sym =>
            fsteps_nogrp
            ftactic => exact ⟨rfl, isqrt_loop1_init x.isLt⟩
        · rintro _ ⟨bit, ⟨⟩⟩ ml ⟨rfl, hinv1⟩ hLoop1
          rw [Blocks.get_here]; dsimp only
          sym =>
            fsteps_nogrp
            · ftactic => (
                have hgt : x.toNat < bit.toNat := by assumption
                exact (isqrt_loop1_step hx2' hinv1 hgt).2)
            · ftactic => (
                have hgt : x.toNat < bit.toNat := by assumption
                exact ⟨rfl, (isqrt_loop1_step hx2' hinv1 hgt).1⟩)
            · ftactic => (
                refine wp_loop_inv (ts := [i64, i64, i64])
                  (fun (xr, rr, b2, ()) ml2 => ml2 = ml ∧ IsqrtLoop2Inv x.toNat xr rr b2)
                  (fun (_xr, _rr, b2, ()) _ => b2.toNat) ?_ ?_
                · intro _ hLoop2
                  sym =>
                    fsteps_nogrp
                    ftactic => exact ⟨rfl, isqrt_loop1_to_loop2 hinv1⟩
                · rintro _ ⟨xr, rr, b2, ⟨⟩⟩ ml2 ⟨rfl, hinv2⟩ hLoop2
                  rw [Blocks.get_here]; dsimp only
                  sym =>
                    fsteps_nogrp
                    · ftactic => (
                        have hne : b2 ≠ 0#64 := by assumption
                        refine wp_join_group (ts := [i64, i64])
                          (fun (xr', rr', ()) m' =>
                            m' = ml2 ∧ IsqrtLoop2Inv x.toNat xr' rr' (b2 >>> 2)) ?_ ?_
                        · rintro _ ⟨xr', rr', ⟨⟩⟩ m' ⟨rfl, hinv'⟩
                          rw [Blocks.get_here]; dsimp only
                          sym =>
                            fsteps_nogrp
                            · ftactic => exact (isqrt_loop2_step x.isLt hinv2 hne).2.2
                            · ftactic => exact ⟨rfl, hinv'⟩
                        · intro _ hJoin2
                          sym =>
                            fsteps_nogrp
                            · ftactic => (
                                have hge : (rr + b2).toNat ≤ xr.toNat := by assumption
                                exact ⟨rfl, (isqrt_loop2_step x.isLt hinv2 hne).1 hge⟩)
                            · ftactic => (
                                have hlt : ¬ (rr + b2).toNat ≤ xr.toNat := by assumption
                                exact ⟨rfl, (isqrt_loop2_step x.isLt hinv2 hne).2.1 (by omega)⟩))
                    · ftactic => (
                        have hzero : b2 = 0#64 := by assumption
                        simp only [IsqrtLoop2Inv, hzero, ↓reduceIte] at hinv2
                        rcases hinv2 with ⟨hsq, hub⟩
                        have hrpos : 1 ≤ rr.toNat := by
                          by_cases h0 : rr.toNat = 0
                          · exfalso; rw [h0] at hub; simp at hub; omega
                          · omega
                        have hne0 : rr ≠ 0#64 := fun hz => by subst hz; simp at hub; omega
                        refine wp_join_group (ts := [i64])
                          (fun (res, ()) m' => m' = ml2 ∧ res = rr) ?_ ?_
                        · rintro _ ⟨res, ⟨⟩⟩ m' ⟨rfl, rfl⟩
                          rw [Blocks.get_here]; dsimp only
                          sym =>
                            fsteps_nogrp
                            ftactic => (
                              rcases hQw with hF | hQ
                              · exact hF.elim
                              exact hQ res hsq (fun hx1 => absurd hx1 (by omega))
                                (fun _ => ⟨hrpos, hub⟩))
                        · intro _ hRet
                          sym =>
                            fsteps_nogrp
                            ftactic => exact ⟨rfl, rfl⟩)))

end LeanQbe.T.Examples.Kissat.Proofs.Limits
