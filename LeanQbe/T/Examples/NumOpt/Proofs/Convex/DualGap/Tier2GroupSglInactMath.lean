/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.NumOpt.Proofs.Convex.DualGap.Tier2Specs
public import LeanQbe.T.Examples.NumOpt.Proofs.Convex.DualGap.Tier2GroupCommon
import LeanQbe.T.Examples.NumOpt.Proofs.Convex.DualGap.Tier2Math
import LeanQbe.T.Examples.NumOpt.Proofs.Convex.DualGap.Iv64ScalarComp
import LeanQbe.T.Examples.NumOpt.Proofs.Convex.DualGap.Tier2PrimalComp
import LeanQbe.T.Examples.NumOpt.Proofs.Convex.Solver.Tier2RateHelpers
meta import LeanQbe.T.Native.Std3Guard

/-!
# `NumOpt.Proofs.DualGap.Tier2GroupSglInactMath`: Pure Inactive-SGL Arithmetic
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.NumOpt.Proofs.DualGap.Tier2GroupSglInactMath

open LeanQbe.T
open LeanQbe.T.Examples.NumOpt.Spec
open LeanQbe.T.Examples.NumOpt.Proofs
open LeanQbe.T.Examples.NumOpt.Proofs.CheckerSpecs
open LeanQbe.T.Examples.NumOpt.Proofs.DualGap
open LeanQbe.T.Examples.NumOpt.Proofs.DualGap.Specs
open LeanQbe.T.Examples.NumOpt.Proofs.DualGap.Tier2Specs
open LeanQbe.T.Examples.NumOpt.Proofs.DualGap.DualHalfCoordComp
open LeanQbe.T.Examples.NumOpt.Proofs.DualGap.Iv64ScalarComp
open LeanQbe.T.Examples.NumOpt.Proofs.DualGap.Tier2Math
open LeanQbe.T.Examples.NumOpt.Proofs.DualGap.Tier2PrimalComp
open LeanQbe.T.Examples.NumOpt.Proofs.DualGap.Tier2GroupCommon
open LeanQbe.T.Examples.NumOpt.Proofs.Solver.Tier2RateHelpers
open LeanQbe.T.Native.Std3Guard
open Float.Model

/-! ## 0. Private Pure-Kernel `Rat`, `pow2Z`, & Nonnegativity Micro-Kit -/

private local instance : Std.Associative (α := Rat) (· + ·) := ⟨Rat.add_assoc⟩
private local instance : Std.Commutative (α := Rat) (· + ·) := ⟨Rat.add_comm⟩
private local instance : Std.Associative (α := Rat) (· * ·) := ⟨Rat.mul_assoc⟩
private local instance : Std.Commutative (α := Rat) (· * ·) := ⟨Rat.mul_comm⟩

private theorem r_tr {a b c : Rat} (h1 : a ≤ b) (h2 : b ≤ c) : a ≤ c := Rat.le_trans h1 h2
private theorem r_mn {a b : Rat} (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ a * b := Rat.mul_nonneg ha hb
private theorem r_mp {a b : Rat} (ha : 0 < a) (hb : 0 < b) : 0 < a * b := rat_mul_pos ha hb
private theorem r_an {a b : Rat} (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ a + b := Rat.add_nonneg ha hb
private theorem r_ml {a b c : Rat} (h : a ≤ b) (hc : 0 ≤ c) : c * a ≤ c * b :=
  Rat.mul_le_mul_of_nonneg_left h hc
private theorem r_mr {a b c : Rat} (h : a ≤ b) (hc : 0 ≤ c) : a * c ≤ b * c :=
  Rat.mul_le_mul_of_nonneg_right h hc
private theorem r_al {a b c : Rat} (h : a ≤ b) : c + a ≤ c + b := Rat.add_le_add_left.mpr h
private theorem r_ar {a b c : Rat} (h : a ≤ b) : a + c ≤ b + c := Rat.add_le_add_right.mpr h
private theorem r_add_le {a b c d : Rat} (h1 : a ≤ b) (h2 : c ≤ d) : a + c ≤ b + d :=
  r_tr (r_ar h1) (r_al h2)
private theorem r_sub_le {a b c d : Rat} (h1 : a ≤ b) (h2 : d ≤ c) : a - c ≤ b - d := by
  rw [Rat.sub_eq_add_neg, Rat.sub_eq_add_neg]; exact r_add_le h1 (Rat.neg_le_neg h2)
private theorem r_sub_nn {a b : Rat} (h : b ≤ a) : 0 ≤ a - b := by
  have h1 := r_sub_le h (Rat.le_refl (a := b)); rwa [Rat.sub_self] at h1
private theorem r_le_add_r {a b : Rat} (hb : 0 ≤ b) : a ≤ a + b := by
  have h := r_al (c := a) hb; rwa [Rat.add_zero] at h
private theorem r_le_add_l {a b : Rat} (ha : 0 ≤ a) : b ≤ a + b := by
  have h := r_ar (c := b) ha; rwa [Rat.zero_add] at h
private theorem r_sub_le_self {a b : Rat} (hb : 0 ≤ b) : a - b ≤ a := by
  rw [Rat.sub_right_le_iff_le_add]; exact r_le_add_r hb
private theorem r_sub_add_cancel (a b : Rat) : a - b + b = a := by
  rw [Rat.sub_eq_add_neg, Rat.add_assoc, Rat.neg_add_cancel, Rat.add_zero]
private theorem r_sub_add_sub (a b c : Rat) : (a - b) + (b - c) = a - c := by
  rw [Rat.sub_eq_add_neg, Rat.sub_eq_add_neg, Rat.sub_eq_add_neg,
    show a + -b + (b + -c) = a + (-b + b) + -c by ac_rfl, Rat.neg_add_cancel, Rat.add_zero]
private theorem r_sub_mul (a b c : Rat) : (a - b) * c = a * c - b * c := by
  rw [Rat.sub_eq_add_neg, Rat.add_mul, Rat.neg_mul, ← Rat.sub_eq_add_neg]
private theorem r_mul_sub (a b c : Rat) : a * (b - c) = a * b - a * c := by
  rw [Rat.sub_eq_add_neg, Rat.mul_add, Rat.mul_neg, ← Rat.sub_eq_add_neg]
private theorem r_neg_sub (a b : Rat) : -(a - b) = b - a := by
  rw [Rat.sub_eq_add_neg, Rat.sub_eq_add_neg, Rat.neg_add, Rat.neg_neg, Rat.add_comm]
private theorem r_sub_zero (a : Rat) : a - 0 = a := by
  rw [Rat.sub_eq_add_neg, Rat.neg_zero, Rat.add_zero]
private theorem r_zero_sub (a : Rat) : 0 - a = -a := by
  rw [Rat.sub_eq_add_neg, Rat.zero_add]
private theorem r_neg_nonpos {a : Rat} (ha : 0 ≤ a) : -a ≤ 0 := by
  have h := Rat.neg_le_neg ha; rwa [Rat.neg_zero] at h
private theorem r_le_lt {a b c : Rat} (h1 : a ≤ b) (h2 : b < c) : a < c :=
  Rat.not_le.mp fun h => Rat.not_le.mpr h2 (r_tr h h1)
private theorem r_lt_le {a b c : Rat} (h1 : a < b) (h2 : b ≤ c) : a < c :=
  Rat.not_le.mp fun h => Rat.not_le.mpr h1 (r_tr h2 h)
private theorem r_abs_nn {x : Rat} (hx : 0 ≤ x) : x.abs = x := by
  rw [rat_abs_eq, ite_eq_left hx]
private theorem r_abs_sub_le (a b : Rat) : (a - b).abs ≤ a.abs + b.abs := by
  have h := rat_abs_add_le a (-b); rwa [rat_abs_neg, ← Rat.sub_eq_add_neg] at h
private theorem r_abs_tri_sub (a b c : Rat) : (a - c).abs ≤ (a - b).abs + (b - c).abs := by
  rw [← r_sub_add_sub a b c]; exact rat_abs_add_le _ _
private theorem r_u64_nn : (0 : Rat) ≤ u64 := Rat.le_of_lt u64_pos
private theorem r_eta_nn : (0 : Rat) ≤ eta64 := Rat.le_of_lt eta64_pos
private theorem r_nat_pos {n : Nat} (h : Nat.ble 1 n = true) : (0 : Rat) < (n : Rat) :=
  Rat.natCast_pos.mpr (Nat.le_of_ble_eq_true h)
private theorem r_nat_ne {n : Nat} (h : Nat.ble 1 n = true) : ((n : Nat) : Rat) ≠ 0 :=
  Rat.ne_of_gt (r_nat_pos h)
private theorem r_nadd (a b c : Nat) (h : (a + b == c) = true) :
    OfNat.ofNat (α := Rat) a + OfNat.ofNat b = OfNat.ofNat c := by
  change (a : Rat) + (b : Rat) = (c : Rat); rw [← Rat.natCast_add, beq_iff_eq.mp h]
private theorem r_nmul (a b c : Nat) (h : (a * b == c) = true) :
    OfNat.ofNat (α := Rat) a * OfNat.ofNat b = OfNat.ofNat c := by
  change (a : Rat) * (b : Rat) = (c : Rat); rw [← Rat.natCast_mul, beq_iff_eq.mp h]
private theorem r_nle (a b : Nat) (h : Nat.ble a b = true) :
    OfNat.ofNat (α := Rat) a ≤ OfNat.ofNat b :=
  Rat.natCast_le_natCast.mpr (Nat.le_of_ble_eq_true h)
private theorem r_qnn (a b : Nat) (hb : Nat.ble 1 b = true) :
    (0 : Rat) ≤ OfNat.ofNat a / OfNat.ofNat b :=
  rat_div_nonneg Rat.natCast_nonneg (r_nat_pos hb)
private theorem r_qpos (a b : Nat) (h : (Nat.ble 1 a && Nat.ble 1 b) = true) :
    (0 : Rat) < OfNat.ofNat a / OfNat.ofNat b := by
  have ⟨ha, hb⟩ := Bool.and_eq_true_iff.mp h; exact rat_div_pos (r_nat_pos ha) (r_nat_pos hb)
private theorem r_qle (a b c d : Nat)
    (h : (Nat.ble 1 b && Nat.ble 1 d && Nat.ble (a * d) (c * b)) = true) :
    OfNat.ofNat (α := Rat) a / OfNat.ofNat b ≤ OfNat.ofNat c / OfNat.ofNat d := by
  have ⟨h1, h3⟩ := Bool.and_eq_true_iff.mp h; have ⟨hb, hd⟩ := Bool.and_eq_true_iff.mp h1
  change (a : Rat) / (b : Rat) ≤ (c : Rat) / (d : Rat)
  rw [rat_div_le_iff (r_nat_pos hb),
    show (c : Rat) / (d : Rat) * (b : Rat) = ((c : Rat) * (b : Rat)) / (d : Rat) by
      rw [Rat.div_def, Rat.div_def]; ac_rfl,
    rat_le_div_iff (r_nat_pos hd), ← Rat.natCast_mul, ← Rat.natCast_mul]
  exact Rat.natCast_le_natCast.mpr (Nat.le_of_ble_eq_true h3)
private theorem r_qle_n (a b c : Nat) (h : (Nat.ble 1 b && Nat.ble a (c * b)) = true) :
    OfNat.ofNat (α := Rat) a / OfNat.ofNat b ≤ OfNat.ofNat c := by
  have ⟨hb, hle⟩ := Bool.and_eq_true_iff.mp h; change (a : Rat) / (b : Rat) ≤ (c : Rat)
  rw [rat_div_le_iff (r_nat_pos hb), ← Rat.natCast_mul]
  exact Rat.natCast_le_natCast.mpr (Nat.le_of_ble_eq_true hle)
private theorem r_qeq_n (a b c : Nat) (h : (Nat.ble 1 b && (a == c * b)) = true) :
    OfNat.ofNat (α := Rat) a / OfNat.ofNat b = OfNat.ofNat c := by
  have ⟨hb, heq⟩ := Bool.and_eq_true_iff.mp h; change (a : Rat) / (b : Rat) = (c : Rat)
  have h1 : (a : Rat) = (c : Rat) * (b : Rat) := by rw [← Rat.natCast_mul, beq_iff_eq.mp heq]
  rw [h1, Rat.mul_div_cancel (r_nat_ne hb)]
private theorem r_qmul_n (a b c d : Nat) (h : (Nat.ble 1 b && (a * c == d * b)) = true) :
    OfNat.ofNat (α := Rat) a / OfNat.ofNat b * OfNat.ofNat c = OfNat.ofNat d := by
  change (a : Rat) / (b : Rat) * (c : Rat) = (d : Rat)
  rw [Rat.div_def, Rat.mul_assoc, Rat.mul_comm ((b : Rat)⁻¹), ← Rat.mul_assoc, ← Rat.div_def,
    ← Rat.natCast_mul]
  exact r_qeq_n (a * c) b d h
private theorem r_nadd_q (c a b e : Nat) (h : (Nat.ble 1 b && (c * b + a == e)) = true) :
    OfNat.ofNat (α := Rat) c + OfNat.ofNat a / OfNat.ofNat b = OfNat.ofNat e / OfNat.ofNat b := by
  have ⟨hb, heq⟩ := Bool.and_eq_true_iff.mp h
  change (c : Rat) + (a : Rat) / (b : Rat) = (e : Rat) / (b : Rat)
  have hc : (c : Rat) = ((c * b : Nat) : Rat) / (b : Rat) :=
    (r_qeq_n (c * b) b c (Bool.and_eq_true_iff.mpr ⟨hb, beq_iff_eq.mpr rfl⟩)).symm
  rw [hc, Rat.div_def, Rat.div_def, Rat.div_def, ← Rat.add_mul, ← Rat.natCast_add,
    beq_iff_eq.mp heq]
private theorem r_qadd_q (a b c d e f : Nat)
    (h : (Nat.ble 1 b && Nat.ble 1 d && Nat.ble 1 f &&
      ((a * d + c * b) * f == e * (b * d))) = true) :
    OfNat.ofNat (α := Rat) a / OfNat.ofNat b + OfNat.ofNat c / OfNat.ofNat d =
      OfNat.ofNat e / OfNat.ofNat f := by
  have ⟨h1, heq⟩ := Bool.and_eq_true_iff.mp h; have ⟨h2, hf⟩ := Bool.and_eq_true_iff.mp h1
  have ⟨hb, hd⟩ := Bool.and_eq_true_iff.mp h2
  change (a : Rat) / (b : Rat) + (c : Rat) / (d : Rat) = (e : Rat) / (f : Rat)
  have hdivmul : ∀ x y u v : Rat, y ≠ 0 → v ≠ 0 → (x / y) * (u / v) = (x * u) / (y * v) := by
    intro x y u v hy hv
    have hyv : y * v ≠ 0 := fun hz => by
      have h3 := congrArg (· * v⁻¹) hz
      rw [Rat.mul_assoc, Rat.mul_inv_cancel _ hv, Rat.mul_one, Rat.zero_mul] at h3; exact hy h3
    have hi : y⁻¹ * v⁻¹ = (y * v)⁻¹ := by
      have hm : (y * v) * (y⁻¹ * v⁻¹) = 1 := by
        rw [show y * v * (y⁻¹ * v⁻¹) = (y * y⁻¹) * (v * v⁻¹) by ac_rfl,
          Rat.mul_inv_cancel _ hy, Rat.mul_inv_cancel _ hv, Rat.mul_one]
      have h3 := congrArg ((y * v)⁻¹ * ·) hm
      rwa [← Rat.mul_assoc, Rat.inv_mul_cancel _ hyv, Rat.one_mul, Rat.mul_one] at h3
    rw [Rat.div_def, Rat.div_def, Rat.div_def, ← hi]; ac_rfl
  have hadd : (a : Rat) / (b : Rat) + (c : Rat) / (d : Rat) =
      ((a : Rat) * (d : Rat) + (c : Rat) * (b : Rat)) / ((b : Rat) * (d : Rat)) := by
    rw [Rat.div_def ((a : Rat) * (d : Rat) + (c : Rat) * (b : Rat)), Rat.add_mul,
      ← Rat.div_def, ← Rat.div_def, ← hdivmul _ _ _ _ (r_nat_ne hb) (r_nat_ne hd),
      Rat.div_def (d : Rat), Rat.mul_inv_cancel _ (r_nat_ne hd), Rat.mul_one,
      Rat.mul_comm (b : Rat) (d : Rat), ← hdivmul _ _ _ _ (r_nat_ne hd) (r_nat_ne hb),
      Rat.div_def (b : Rat), Rat.mul_inv_cancel _ (r_nat_ne hb), Rat.mul_one]
  rw [hadd, ← Rat.natCast_mul, ← Rat.natCast_mul, ← Rat.natCast_add, ← Rat.natCast_mul]
  have h12 := beq_iff_eq.mp heq
  have hbdP : Nat.ble 1 (b * d) = true :=
    Nat.ble_eq.mpr (Nat.mul_pos (Nat.le_of_ble_eq_true hb) (Nat.le_of_ble_eq_true hd))
  exact Rat.le_antisymm
    (r_qle (a * d + c * b) (b * d) e f (Bool.and_eq_true_iff.mpr
      ⟨Bool.and_eq_true_iff.mpr ⟨hbdP, hf⟩, Nat.ble_eq.mpr (h12 ▸ Nat.le_refl _)⟩))
    (r_qle e f (a * d + c * b) (b * d) (Bool.and_eq_true_iff.mpr
      ⟨Bool.and_eq_true_iff.mpr ⟨hf, hbdP⟩, Nat.ble_eq.mpr (h12 ▸ Nat.le_refl _)⟩))
private theorem pow2Z_mul_pow2_nat (k : Nat) (e target : Int)
    (h : ((k : Int) + e == target) = true) :
    ((2 ^ k : Nat) : Rat) * pow2Z e = pow2Z target := by
  rw [← pow2Z_ofNat_eq k, ← pow2Z_add, beq_iff_eq.mp h]
private theorem r_two_mul (a : Rat) : 2 * a = a + a := by
  rw [← r_nadd 1 1 2 rfl, Rat.add_mul, Rat.one_mul]
private theorem r_inv_mul {a b : Rat} (ha : a ≠ 0) (hb : b ≠ 0) : (a * b)⁻¹ = a⁻¹ * b⁻¹ := by
  have hab : a * b ≠ 0 := fun h => by
    have h1 := congrArg (a⁻¹ * ·) h
    rw [← Rat.mul_assoc, Rat.inv_mul_cancel a ha, Rat.one_mul, Rat.mul_zero] at h1; exact hb h1
  have hm : (a * b) * (a⁻¹ * b⁻¹) = 1 := by
    rw [show a * b * (a⁻¹ * b⁻¹) = (a * a⁻¹) * (b * b⁻¹) by ac_rfl,
      Rat.mul_inv_cancel a ha, Rat.mul_inv_cancel b hb, Rat.mul_one]
  have h2 := congrArg ((a * b)⁻¹ * ·) hm
  rw [← Rat.mul_assoc, Rat.inv_mul_cancel (a * b) hab, Rat.one_mul, Rat.mul_one] at h2
  exact h2.symm

/-! ### Shared Nonnegativity & `p`-Scale Helpers for `Tier2GroupSglInactMath` -/

private theorem t2_δ_dot_nn {P : UnifiedProb} (R : Tier2BlockRegime P) : 0 ≤ R.δ_dot := by
  unfold Tier2BlockRegime.δ_dot
  exact r_an (r_mn (r_mn (r_mn (r_mn (r_mn (by decide) Rat.natCast_nonneg) Rat.natCast_nonneg)
    r_u64_nn) R.hMX) R.M_rHat_nonneg) (r_mn (r_mn (by decide) Rat.natCast_nonneg) r_eta_nn)

private theorem t2_δ_drift_nn {P : UnifiedProb} (R : Tier2BlockRegime P) : 0 ≤ R.δ_drift := by
  unfold Tier2BlockRegime.δ_drift
  exact r_mn (r_mn Rat.natCast_nonneg R.hMX) R.δ_rMax_nonneg

private theorem t2_p1_le_pow2Z21 {p : Nat} (hp : p ≤ bwenMaxDim) : (p : Rat) + 1 ≤ pow2Z 21 := by
  have hp20 : (p : Rat) ≤ pow2Z 20 := dim_le_pow2Z20_z hp
  have h1 : (1 : Rat) ≤ pow2Z 20 := by rw [← pow2Z_zero]; exact pow2Z_le_of_le (by decide)
  have hsum := r_add_le hp20 h1
  rwa [← r_two_mul, ← pow2Z_add_one 20] at hsum

private theorem t2_32p1u_le_half {p : Nat} (hp : p ≤ bwenMaxDim) :
    32 * ((p : Rat) + 1) * u64 ≤ 1 / 2 := by
  have hp1NN : (0 : Rat) ≤ (p : Rat) + 1 := r_an Rat.natCast_nonneg (by decide)
  have h32 : 32 * ((p : Rat) + 1) ≤ pow2Z 26 := by
    have hm := r_ml (t2_p1_le_pow2Z21 hp) (by decide : (0 : Rat) ≤ 32)
    rwa [show (32 : Rat) * pow2Z 21 = pow2Z 26 from pow2Z_mul_pow2_nat 5 21 26 rfl] at hm
  have hm := pow2Z_mul_le_z (r_mn (by decide) hp1NN) r_u64_nn h32 u64_le_pow2Z_z
    (by decide : (26 : Int) + (-53) ≤ -27)
  exact r_tr hm (by rw [← pow2Z_neg_one]; exact pow2Z_le_of_le (by decide))

private theorem t2_16p1u_le_quarter {p : Nat} (hp : p ≤ bwenMaxDim) :
    16 * ((p : Rat) + 1) * u64 ≤ 1 / 4 := by
  have h := t2_32p1u_le_half hp
  have hm := r_ml h (Rat.le_of_lt (r_qpos 1 2 rfl))
  rw [show (1 : Rat) / 2 * (32 * ((p : Rat) + 1) * u64) = 16 * ((p : Rat) + 1) * u64 by
    rw [show (1 : Rat) / 2 * (32 * ((p : Rat) + 1) * u64) =
      ((1 : Rat) / 2 * 32) * ((p : Rat) + 1) * u64 by ac_rfl, r_qmul_n 1 2 32 16 rfl],
    show (1 : Rat) / 2 * ((1 : Rat) / 2) = 1 / 4 by
      rw [Rat.div_def 1 2, Rat.div_def 1 4, Rat.one_mul, Rat.one_mul,
        ← r_inv_mul (by decide : (2 : Rat) ≠ 0) (by decide : (2 : Rat) ≠ 0),
        r_nmul 2 2 4 rfl]] at hm
  exact hm

private theorem ratSoftAsym_mono_diff {lp ln a b : Rat} (hlp : 0 ≤ lp) (hln : 0 ≤ ln)
    (hba : b ≤ a) :
    0 ≤ ratSoftAsym lp ln a - ratSoftAsym lp ln b ∧
      ratSoftAsym lp ln a - ratSoftAsym lp ln b ≤ a - b := by
  have hneg : -ln ≤ lp := r_tr (r_neg_nonpos hln) hlp
  unfold ratSoftAsym
  by_cases ha1 : lp < a
  · simp only [ha1, ↓reduceIte]
    by_cases hb1 : lp < b
    · simp only [hb1, ↓reduceIte]
      have heq : a - lp - (b - lp) = a - b := by
        rw [Rat.sub_eq_add_neg, Rat.sub_eq_add_neg, Rat.sub_eq_add_neg, Rat.neg_add, Rat.neg_neg,
          show a + -lp + (-b + lp) = a + -b + (-lp + lp) by ac_rfl, Rat.neg_add_cancel,
          Rat.add_zero, Rat.sub_eq_add_neg]
      rw [heq]; exact ⟨r_sub_nn hba, Rat.le_refl⟩
    · have hbLe : b ≤ lp := Rat.not_lt.mp hb1
      by_cases hb2 : b < -ln
      · simp only [hb1, hb2, ↓reduceIte]
        have h1 : 0 ≤ a - lp := r_sub_nn (Rat.le_of_lt ha1)
        have h2 : 0 ≤ -(b + ln) := by
          have hlt := r_ar (c := ln) (Rat.le_of_lt hb2)
          rw [Rat.neg_add_cancel] at hlt
          have hn := Rat.neg_le_neg hlt; rwa [Rat.neg_zero] at hn
        have heq1 : a - lp - (b + ln) = (a - lp) + -(b + ln) := Rat.sub_eq_add_neg _ _
        have heq2 : a - lp - (b + ln) = (a - b) - (lp + ln) := by
          rw [Rat.sub_eq_add_neg, Rat.sub_eq_add_neg, Rat.sub_eq_add_neg, Rat.neg_add, Rat.neg_add,
            Rat.sub_eq_add_neg]; ac_rfl
        exact ⟨heq1 ▸ r_an h1 h2, heq2 ▸ r_sub_le_self (r_an hlp hln)⟩
      · simp only [hb1, hb2, ↓reduceIte, r_sub_zero]
        exact ⟨r_sub_nn (Rat.le_of_lt ha1), r_sub_le Rat.le_refl hbLe⟩
  · have haLe : a ≤ lp := Rat.not_lt.mp ha1
    have hb1 : ¬(lp < b) := Rat.not_lt.mpr (r_tr hba haLe)
    by_cases ha2 : a < -ln
    · have hb2 : b < -ln := r_le_lt hba ha2
      simp only [ha1, ha2, hb1, hb2, ↓reduceIte]
      have heq : a + ln - (b + ln) = a - b := by
        rw [Rat.sub_eq_add_neg, Rat.sub_eq_add_neg, Rat.neg_add,
          show a + ln + (-b + -ln) = a + -b + (ln + -ln) by ac_rfl, Rat.add_neg_cancel,
          Rat.add_zero]
      rw [heq]; exact ⟨r_sub_nn hba, Rat.le_refl⟩
    · have haGe : -ln ≤ a := Rat.not_lt.mp ha2
      simp only [ha1, ha2, hb1, ↓reduceIte]
      by_cases hb2 : b < -ln
      · simp only [hb2, ↓reduceIte, r_zero_sub]
        have heq : -(b + ln) = -ln - b := by
          rw [Rat.neg_add, Rat.sub_eq_add_neg, Rat.add_comm]
        rw [heq]
        exact ⟨r_sub_nn (Rat.le_of_lt hb2), r_sub_le haGe Rat.le_refl⟩
      · simp only [hb2, ↓reduceIte, Rat.sub_self]; exact ⟨Rat.le_refl, r_sub_nn hba⟩

public section

/-- 1-Lipschitz property of `ratSoftAsym`. -/
public theorem ratSoftAsym_lipschitz {lp ln a b : Rat} (hlp : 0 ≤ lp) (hln : 0 ≤ ln) :
    (ratSoftAsym lp ln a - ratSoftAsym lp ln b).abs ≤ (a - b).abs := by
  by_cases hba : b ≤ a
  · have ⟨h0, hle⟩ := ratSoftAsym_mono_diff hlp hln hba
    rwa [r_abs_nn h0, r_abs_nn (r_sub_nn hba)]
  · have hab : a ≤ b := Rat.le_of_lt (Rat.not_le.mp hba)
    have ⟨h0, hle⟩ := ratSoftAsym_mono_diff hlp hln hab
    rw [← rat_abs_neg (ratSoftAsym lp ln a - ratSoftAsym lp ln b), r_neg_sub,
      ← rat_abs_neg (a - b), r_neg_sub, r_abs_nn h0, r_abs_nn (r_sub_nn hab)]
    exact hle

/-- `ℓ₂` triangle inequality on `rangeSum`: `∑ x² ≤ A² ∧ ∑ y² ≤ B² → ∑ (x + y)² ≤ (A + B)²`. -/
public theorem rangeSum_l2_triangle {p g0 g1 : Nat} {x y : RVec p} {A B : Rat}
    (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hx : rangeSum g0 g1 (fun k => ratSq (x k)) ≤ ratSq A)
    (hy : rangeSum g0 g1 (fun k => ratSq (y k)) ≤ ratSq B) :
    rangeSum g0 g1 (fun k => ratSq (x k + y k)) ≤ ratSq (A + B) := by
  let xV : RVec p := fun k => if g0 ≤ k.val ∧ k.val < g1 then x k else 0
  let yV : RVec p := fun k => if g0 ≤ k.val ∧ k.val < g1 then y k else 0
  have hcs := cauchy_schwarz_sq xV yV
  have hd : dot xV yV = rangeSum g0 g1 (fun k => x k * y k) := by
    dsimp only [xV, yV]; unfold dot rangeSum
    exact finSum_congr fun k => by
      by_cases h : g0 ≤ k.val ∧ k.val < g1 <;> simp only [h, and_self, ↓reduceIte, Rat.mul_zero]
  have hn1 : normSq xV = rangeSum g0 g1 (fun k => ratSq (x k)) := by
    dsimp only [xV]; unfold normSq rangeSum
    exact finSum_congr fun k => by
      by_cases h : g0 ≤ k.val ∧ k.val < g1
      · simp only [h, and_self, ↓reduceIte]
      · simp only [h, ↓reduceIte]; unfold ratSq; rw [Rat.mul_zero]
  have hn2 : normSq yV = rangeSum g0 g1 (fun k => ratSq (y k)) := by
    dsimp only [yV]; unfold normSq rangeSum
    exact finSum_congr fun k => by
      by_cases h : g0 ≤ k.val ∧ k.val < g1
      · simp only [h, and_self, ↓reduceIte]
      · simp only [h, ↓reduceIte]; unfold ratSq; rw [Rat.mul_zero]
  rw [hd, hn1, hn2] at hcs
  have hmul := rat_mul_le_mul_nn (rangeSum_nonneg fun _ _ _ => ratSq_nonneg _)
    (rangeSum_nonneg fun _ _ _ => ratSq_nonneg _) hx hy
  have hprod : ratSq A * ratSq B = ratSq (A * B) := by unfold ratSq; ac_rfl
  have hdLe : rangeSum g0 g1 (fun k => x k * y k) ≤ A * B := by
    by_cases h0 : rangeSum g0 g1 (fun k => x k * y k) ≤ 0
    · exact r_tr h0 (r_mn hA hB)
    · exact rat_le_of_sq_le (Rat.le_of_lt (Rat.not_le.mp h0)) (r_mn hA hB)
        (r_tr hcs (hprod ▸ hmul))
  have hexp : rangeSum g0 g1 (fun k => ratSq (x k + y k)) =
      rangeSum g0 g1 (fun k => ratSq (x k)) + rangeSum g0 g1 (fun k => ratSq (y k)) +
      2 * rangeSum g0 g1 (fun k => x k * y k) := by
    unfold rangeSum; rw [← finSum_mul_left, ← finSum_add, ← finSum_add]
    exact finSum_congr fun k => by
      by_cases h : g0 ≤ k.val ∧ k.val < g1
      · simp only [h, and_self, ↓reduceIte]; unfold ratSq
        rw [Rat.add_mul, Rat.mul_add, Rat.mul_add, r_two_mul,
          show x k * x k + x k * y k + (y k * x k + y k * y k) =
            x k * x k + y k * y k + (x k * y k + x k * y k) by ac_rfl]
      · simp only [h, ↓reduceIte, Rat.mul_zero, Rat.add_zero]
  have hABexp : ratSq (A + B) = ratSq A + ratSq B + 2 * (A * B) := by
    unfold ratSq
    rw [Rat.add_mul, Rat.mul_add, Rat.mul_add, r_two_mul,
      show A * A + A * B + (B * A + B * B) = A * A + B * B + (A * B + A * B) by ac_rfl]
  rw [hexp, hABexp]
  exact r_add_le (r_add_le hx hy) (r_ml hdLe (by decide))

/-- Exact FP multiplication by `1.0` preserves `f64ValRat`. -/
public theorem f64Mul_one_valRat {x : BitVec 64} (hxF : f64IsFinite x = true)
    (hx950 : (f64ValRat x).abs ≤ pow2Z 950) :
    f64IsFinite (f64Mul 0x3FF0000000000000#64 x) = true ∧
    f64ValRat (f64Mul 0x3FF0000000000000#64 x) = f64ValRat x := by
  have h1F : f64IsFinite 0x3FF0000000000000#64 = true := f64IsFinite_one
  have h1V : f64ValRat 0x3FF0000000000000#64 = 1 := f64ValRat_one
  obtain ⟨_, hno⟩ := fmul_nearestOrOverflow h1F hxF
  have hpF : f64IsFinite (f64Mul 0x3FF0000000000000#64 x) = true :=
    f64IsFinite_of_nearestOrOverflow_lt hno (pow2Z_le_lt_maxFinP_1000
      (by rw [h1V, Rat.one_mul]; exact hx950) (by decide))
  have hnear := (fmul_isNearestF64 h1F hxF hpF).2 x hxF
  rw [h1V, Rat.one_mul, Rat.sub_self, show (0 : Rat).abs = 0 by decide, rat_abs_le_iff] at hnear
  refine ⟨hpF, Rat.le_antisymm ?_ ?_⟩
  · have h1 := r_ar (c := f64ValRat x) hnear.2; rwa [r_sub_add_cancel, Rat.zero_add] at h1
  · have h1 := r_ar (c := f64ValRat x) hnear.1
    rwa [r_sub_add_cancel, Rat.neg_zero, Rat.zero_add] at h1

/-- Per-coordinate `sm` rounding bound for inactive `GROUP_SGL` (`<= std3`). -/
public theorem t2_sgl_inact_sm_step {P : UnifiedProb} (T2 : Tier2DualGapRegime P)
    (kF : Fin P.p) {v : Rat} {vm lp ln sm : BitVec 64}
    (hvmF : f64IsFinite vm = true) (hvmAbs : (f64ValRat vm).abs ≤ T2.M_w_v)
    (hvmErr : (f64ValRat vm - v).abs ≤ T2.δ_w_v)
    (hlpF : f64IsFinite lp = true) (hlpV : f64ValRat lp = P.lamPos kF)
    (hlnF : f64IsFinite ln = true) (hlnV : f64ValRat ln = P.lamNeg kF)
    (hsmBranch :
      (f64ValRat lp < f64ValRat vm ∧ sm = f64Sub vm lp) ∨
      (f64ValRat vm ≤ f64ValRat lp ∧ f64ValRat vm < -f64ValRat ln ∧ sm = f64Add vm ln) ∨
      (-f64ValRat ln ≤ f64ValRat vm ∧ f64ValRat vm ≤ f64ValRat lp ∧ sm = 0#64)) :
    f64IsFinite sm = true ∧
    (f64ValRat sm - ratSoftAsym (P.lamPos kF) (P.lamNeg kF) v).abs ≤
      T2.δ_w_v + u64 * (T2.M_w_v + T2.R.M_lam) + eta64 ∧
    (ratSoftAsym (P.lamPos kF) (P.lamNeg kF) (v - f64ValRat sm)).abs ≤
      2 * T2.δ_w_v + 4 * u64 * (T2.M_w_v + T2.R.M_lam) + 4 * eta64 := by
  have hMwv0 := (t2_pow2_bounds T2).2.2.2.2.2.2.1
  have hMwv347 := (t2_pow2_bounds T2).2.2.2.2.2.2.2.1
  have hδwv0 := (t2_pow2_bounds T2).2.2.2.2.2.2.2.2.1
  have hMlam100 := T2.R.hNoOverflow.2.2.2.1
  have hlp0 := P.hlamPos kF; have hln0 := P.hlamNeg kF
  have hlpBd := (T2.R.hlam kF).1; have hlnBd := (T2.R.hlam kF).2
  have hSum950 : T2.M_w_v + T2.R.M_lam ≤ pow2Z 950 :=
    r_tr (pow2Z_sum_le_z (k := 347) hMwv347
      (r_tr hMlam100 (pow2Z_le_of_le (by decide : (100 : Int) ≤ 347)))
      (by decide) (by decide) (by decide : (347 : Int) + 1 ≤ 348))
      (pow2Z_le_of_le (by decide))
  have hlip := ratSoftAsym_lipschitz (a := f64ValRat vm) (b := v) hlp0 hln0
  have hSoftSm : f64IsFinite sm = true ∧
      (f64ValRat sm - ratSoftAsym (P.lamPos kF) (P.lamNeg kF) (f64ValRat vm)).abs ≤
        u64 * (T2.M_w_v + T2.R.M_lam) + eta64 := by
    rcases hsmBranch with ⟨hgt, rfl⟩ | ⟨hle, hlt, rfl⟩ | ⟨hge, hle, rfl⟩
    · have habs : (f64ValRat vm - f64ValRat lp).abs ≤ T2.M_w_v + T2.R.M_lam := by
        have ht := r_abs_sub_le (f64ValRat vm) (f64ValRat lp)
        have hlpNN : 0 ≤ f64ValRat lp := hlpV.symm ▸ hlp0
        rw [r_abs_nn hlpNN] at ht
        exact r_tr ht (r_add_le hvmAbs (hlpV.symm ▸ hlpBd))
      obtain ⟨_, hno⟩ := fsub_nearestOrOverflow hvmF hlpF
      have hF : f64IsFinite (f64Sub vm lp) = true :=
        f64IsFinite_of_nearestOrOverflow_lt hno (pow2Z_le_lt_maxFinP_1000
          (r_tr habs hSum950) (by decide))
      have herr := fsub_mixedRnErr hvmF hlpF hF; unfold MixedRnErr at herr
      have hsoft : ratSoftAsym (P.lamPos kF) (P.lamNeg kF) (f64ValRat vm) =
          f64ValRat vm - f64ValRat lp := by
        unfold ratSoftAsym; rw [hlpV] at hgt ⊢; simp only [hgt, ↓reduceIte]
      rw [hsoft]
      exact ⟨hF, r_tr herr (r_ar (r_ml habs r_u64_nn))⟩
    · have habs : (f64ValRat vm + f64ValRat ln).abs ≤ T2.M_w_v + T2.R.M_lam := by
        have ht := rat_abs_add_le (f64ValRat vm) (f64ValRat ln)
        have hlnNN : 0 ≤ f64ValRat ln := hlnV.symm ▸ hln0
        rw [r_abs_nn hlnNN] at ht
        exact r_tr ht (r_add_le hvmAbs (hlnV.symm ▸ hlnBd))
      obtain ⟨_, hno⟩ := fadd_nearestOrOverflow hvmF hlnF
      have hF : f64IsFinite (f64Add vm ln) = true :=
        f64IsFinite_of_nearestOrOverflow_lt hno (pow2Z_le_lt_maxFinP_1000
          (r_tr habs hSum950) (by decide))
      have herr := fadd_mixedRnErr hvmF hlnF hF; unfold MixedRnErr at herr
      have hsoft : ratSoftAsym (P.lamPos kF) (P.lamNeg kF) (f64ValRat vm) =
          f64ValRat vm + f64ValRat ln := by
        unfold ratSoftAsym; rw [hlpV] at hle; rw [hlnV] at hlt ⊢
        simp only [Rat.not_lt.mpr hle, hlt, ↓reduceIte]
      rw [hsoft]
      exact ⟨hF, r_tr herr (r_ar (r_ml habs r_u64_nn))⟩
    · have hsoft : ratSoftAsym (P.lamPos kF) (P.lamNeg kF) (f64ValRat vm) = 0 := by
        unfold ratSoftAsym; rw [hlpV] at hle; rw [hlnV] at hge
        simp only [Rat.not_lt.mpr hle, Rat.not_lt.mpr hge, ↓reduceIte]
      rw [hsoft, f64ValRat_zero, Rat.sub_self, show (0 : Rat).abs = 0 by decide]
      exact ⟨f64IsFinite_zero, r_an (r_mn r_u64_nn (r_an hMwv0 T2.R.hMlam)) r_eta_nn⟩
  have hErrV : (f64ValRat sm - ratSoftAsym (P.lamPos kF) (P.lamNeg kF) v).abs ≤
      T2.δ_w_v + u64 * (T2.M_w_v + T2.R.M_lam) + eta64 := by
    have ht := r_abs_tri_sub (f64ValRat sm)
      (ratSoftAsym (P.lamPos kF) (P.lamNeg kF) (f64ValRat vm))
      (ratSoftAsym (P.lamPos kF) (P.lamNeg kF) v)
    have hsum := r_add_le hSoftSm.2 (r_tr hlip hvmErr)
    rw [show u64 * (T2.M_w_v + T2.R.M_lam) + eta64 + T2.δ_w_v =
      T2.δ_w_v + u64 * (T2.M_w_v + T2.R.M_lam) + eta64 by ac_rfl] at hsum
    exact r_tr ht hsum
  have hResid : (ratSoftAsym (P.lamPos kF) (P.lamNeg kF) (v - f64ValRat sm)).abs ≤
      2 * T2.δ_w_v + 4 * u64 * (T2.M_w_v + T2.R.M_lam) + 4 * eta64 := by
    have h0 : ratSoftAsym (P.lamPos kF) (P.lamNeg kF)
        (v - ratSoftAsym (P.lamPos kF) (P.lamNeg kF) v) = 0 := by
      unfold ratSoftAsym
      have hnegLe : -P.lamNeg kF ≤ P.lamPos kF := r_tr (r_neg_nonpos hln0) hlp0
      by_cases h1 : P.lamPos kF < v
      · have hv1 : v - (v - P.lamPos kF) = P.lamPos kF := by
          rw [Rat.sub_eq_add_neg, Rat.sub_eq_add_neg, Rat.neg_add, Rat.neg_neg,
            ← Rat.add_assoc, Rat.add_neg_cancel, Rat.zero_add]
        simp only [h1, ↓reduceIte, hv1, Rat.lt_irrefl, Rat.not_lt.mpr hnegLe]
      · by_cases h2 : v < -P.lamNeg kF
        · have hv2 : v - (v + P.lamNeg kF) = -P.lamNeg kF := by
            rw [Rat.sub_eq_add_neg, Rat.neg_add, ← Rat.add_assoc, Rat.add_neg_cancel, Rat.zero_add]
          simp only [h1, h2, ↓reduceIte, hv2, Rat.not_lt.mpr hnegLe, Rat.lt_irrefl]
        · simp only [h1, h2, ↓reduceIte, r_sub_zero]
    have hlip2 := ratSoftAsym_lipschitz (a := v - f64ValRat sm)
      (b := v - ratSoftAsym (P.lamPos kF) (P.lamNeg kF) v) hlp0 hln0
    have hdiff : (v - f64ValRat sm) - (v - ratSoftAsym (P.lamPos kF) (P.lamNeg kF) v) =
        -(f64ValRat sm - ratSoftAsym (P.lamPos kF) (P.lamNeg kF) v) := by
      rw [Rat.sub_eq_add_neg, Rat.sub_eq_add_neg, Rat.sub_eq_add_neg, Rat.sub_eq_add_neg,
        Rat.neg_add, Rat.neg_add, Rat.neg_neg]
      rw [show v + -f64ValRat sm + (-v + ratSoftAsym (P.lamPos kF) (P.lamNeg kF) v) =
          (v + -v) + (-f64ValRat sm + ratSoftAsym (P.lamPos kF) (P.lamNeg kF) v) by ac_rfl,
        Rat.add_neg_cancel, Rat.zero_add]
    rw [h0, r_sub_zero, hdiff, rat_abs_neg] at hlip2
    have h1 : T2.δ_w_v ≤ 2 * T2.δ_w_v := by
      have h := r_mr (r_nle 1 2 rfl) hδwv0; rwa [Rat.one_mul] at h
    have h2 : u64 * (T2.M_w_v + T2.R.M_lam) ≤ 4 * u64 * (T2.M_w_v + T2.R.M_lam) := by
      have h := r_mr (r_nle 1 4 rfl) (r_mn r_u64_nn (r_an hMwv0 T2.R.hMlam))
      rwa [Rat.one_mul, ← Rat.mul_assoc] at h
    have h3 : eta64 ≤ 4 * eta64 := by
      have h := r_mr (r_nle 1 4 rfl) r_eta_nn; rwa [Rat.one_mul] at h
    exact r_tr hlip2 (r_tr hErrV (r_add_le (r_add_le h1 h2) h3))
  exact ⟨hSoftSm.1, hErrV, hResid⟩

public theorem t2_sgl_inact_norm_fp_bound {P : UnifiedProb} (T2 : Tier2DualGapRegime P)
    (gF : Fin P.effNg) (hgwPos : 0 < P.gWeight gF) (hδLeGw : T2.δ_sc ≤ P.gWeight gF)
    (hIdentFp : T2.E_ident_fp ≤ T2.δ_sc / 4)
    {S : Rat} (_hSnn : 0 ≤ S) (hSmSq : S ≤ ratSq (P.gWeight gF - (5 / 8) * T2.δ_sc))
    {smSq smNorm : Rat} (_hsqNN : 0 ≤ smSq)
    (hsqUb : smSq ≤ (1 + 16 * ((P.p : Rat) + 1) * u64) * S + 16 * ((P.p : Rat) + 1) * eta64)
    (hnormUb : ∀ B : Rat, 0 ≤ B → smSq ≤ ratSq B → smNorm ≤ (1 + 8 * u64) * B + 8 * eta64) :
    smSq ≤ pow2Z 900 ∧ smNorm ≤ P.gWeight gF := by
  have hδPos := T2.hsc.1; have hδNN : 0 ≤ T2.δ_sc := Rat.le_of_lt hδPos
  have hgwHi : P.gWeight gF ≤ pow2Z 100 := Rat.le_trans (T2.R.hgwHi gF) T2.R.hNoOverflow.2.2.2.2.2.1
  have hp1NN : (0 : Rat) ≤ (P.p : Rat) + 1 := r_an Rat.natCast_nonneg (by decide)
  have hp1Ge1 : (1 : Rat) ≤ (P.p : Rat) + 1 := r_le_add_l Rat.natCast_nonneg
  have hp1U : (0 : Rat) ≤ ((P.p : Rat) + 1) * u64 := r_mn hp1NN r_u64_nn
  have h16p25 : 16 * ((P.p : Rat) + 1) ≤ pow2Z 25 := by
    have h16 := r_ml (t2_p1_le_pow2Z21 P.hp.2) (by decide : (0 : Rat) ≤ 16)
    rwa [show (16 : Rat) * pow2Z 21 = pow2Z 25 from pow2Z_mul_pow2_nat 4 21 25 rfl] at h16
  have h16pu : 16 * ((P.p : Rat) + 1) * u64 ≤ 1 / 4 := t2_16p1u_le_quarter P.hp.2
  have h16pe : 16 * ((P.p : Rat) + 1) * eta64 ≤ ratSq (8 * eta64 + ((P.p : Rat) + 1) * u64) := by
    have he1 : 16 * ((P.p : Rat) + 1) * eta64 ≤ pow2Z (-1049) :=
      pow2Z_mul_le_z (r_mn (by decide) hp1NN) r_eta_nn h16p25 eta64_le_pow2Z_z (by decide)
    have h2 : pow2Z (-106) ≤ ratSq (8 * eta64 + ((P.p : Rat) + 1) * u64) := by
      have hlo : pow2Z (-53) ≤ 8 * eta64 + ((P.p : Rat) + 1) * u64 := by
        have hm := r_mr hp1Ge1 r_u64_nn; rw [Rat.one_mul] at hm
        exact r_tr hm (r_le_add_l (r_mn (by decide) r_eta_nn))
      have hsq := rat_sq_le_sq_of_abs_le (a := pow2Z (-53))
        (b := 8 * eta64 + ((P.p : Rat) + 1) * u64) (by
          rw [r_abs_nn (Rat.le_of_lt (pow2Z_pos (-53))),
            r_abs_nn (r_an (r_mn (by decide) r_eta_nn) hp1U)]; exact hlo)
      unfold ratSq at hsq ⊢; rwa [← pow2Z_add] at hsq
    exact r_tr he1 (r_tr (pow2Z_le_of_le (by decide)) h2)
  have h58δLe : (5 : Rat) / 8 * T2.δ_sc ≤ T2.δ_sc := by
    have h := r_mr (r_qle_n 5 8 1 rfl) hδNN; rwa [Rat.one_mul] at h
  have hgwSubNN : 0 ≤ P.gWeight gF - (5 / 8) * T2.δ_sc := r_sub_nn (r_tr h58δLe hδLeGw)
  let B1 : Rat := (1 + 8 * ((P.p : Rat) + 1) * u64) * (P.gWeight gF - (5 / 8) * T2.δ_sc)
  let B2 : Rat := 8 * eta64 + ((P.p : Rat) + 1) * u64
  let B : Rat := B1 + B2
  have h8puNN : 0 ≤ 8 * ((P.p : Rat) + 1) * u64 := by
    rw [Rat.mul_assoc]; exact r_mn (by decide) hp1U
  have h16puNN : 0 ≤ 16 * ((P.p : Rat) + 1) * u64 := by
    rw [Rat.mul_assoc]; exact r_mn (by decide) hp1U
  have hB1nn : 0 ≤ B1 := r_mn (r_an (by decide) h8puNN) hgwSubNN
  have hB2nn : 0 ≤ B2 := r_an (r_mn (by decide) r_eta_nn) hp1U
  have hBnn : 0 ≤ B := r_an hB1nn hB2nn
  have hsqLeB : smSq ≤ ratSq B := by
    have h1 : 1 + 16 * ((P.p : Rat) + 1) * u64 ≤ ratSq (1 + 8 * ((P.p : Rat) + 1) * u64) := by
      have hsqNN := ratSq_nonneg (8 * ((P.p : Rat) + 1) * u64)
      have hexp : ratSq (1 + 8 * ((P.p : Rat) + 1) * u64) =
          (1 + 16 * ((P.p : Rat) + 1) * u64) + ratSq (8 * ((P.p : Rat) + 1) * u64) := by
        unfold ratSq
        let t : Rat := 8 * ((P.p : Rat) + 1) * u64
        change (1 + t) * (1 + t) = (1 + 16 * ((P.p : Rat) + 1) * u64) + t * t
        have h2t : t + t = 16 * ((P.p : Rat) + 1) * u64 := by
          dsimp only [t]
          rw [Rat.mul_assoc 8, ← Rat.add_mul 8 8, r_nadd 8 8 16 rfl, ← Rat.mul_assoc 16]
        rw [Rat.add_mul 1 t, Rat.one_mul, Rat.mul_add t 1 t, Rat.mul_one,
          ← Rat.add_assoc, Rat.add_assoc 1 t t, h2t]
      rw [hexp]; exact r_le_add_r hsqNN
    have h2 := r_ml hSmSq (r_an (by decide : (0 : Rat) ≤ 1) h16puNN)
    have h3 := r_mr h1 (ratSq_nonneg (P.gWeight gF - (5 / 8) * T2.δ_sc))
    have hsq1 : ratSq B1 = ratSq (1 + 8 * ((P.p : Rat) + 1) * u64) *
        ratSq (P.gWeight gF - (5 / 8) * T2.δ_sc) := by dsimp only [B1]; unfold ratSq; ac_rfl
    have hcross : 0 ≤ 2 * B1 * B2 := r_mn (r_mn (by decide) hB1nn) hB2nn
    have hexp : ratSq B = (ratSq B1 + ratSq B2) + 2 * B1 * B2 := by
      dsimp only [B]; unfold ratSq
      rw [Rat.add_mul B1 B2, Rat.mul_add B1 B1 B2, Rat.mul_add B2 B1 B2, r_two_mul,
        Rat.add_mul B1 B1 B2,
        show B1 * B1 + B1 * B2 + (B2 * B1 + B2 * B2) =
          (B1 * B1 + B2 * B2) + (B1 * B2 + B1 * B2) by ac_rfl]
    exact r_tr hsqUb (r_tr (r_add_le (r_tr h2 (hsq1 ▸ h3)) h16pe) (hexp ▸ r_le_add_r hcross))
  have hBLeGw : (1 + 8 * u64) * B + 8 * eta64 ≤ P.gWeight gF := by
    have hTailIdent : 64 * ((P.p : Rat) + 1) * u64 * (T2.R.M_w + 1) + 64 * eta64 ≤
        T2.E_ident_fp := by
      unfold Tier2DualGapRegime.E_ident_fp
      have h1 := T2.R.δ_c_nonneg
      have h2 := T2.R.δ_lam_elit_nonneg
      have h3 := r_mn (Rat.natCast_nonneg (a := P.p)) T2.R.δ_z_nonneg
      have hMwv0 := (t2_pow2_bounds T2).2.2.2.2.2.2.1
      have hδwv0 := (t2_pow2_bounds T2).2.2.2.2.2.2.2.2.1
      have h4 : 0 ≤ (P.p : Rat) * (2 * T2.δ_w_v + 16 * u64 * (T2.R.M_g + T2.R.M_z + T2.M_w_v +
          T2.R.M_lam + (P.p : Rat) * T2.R.M_w * T2.R.M_β + 1) + 16 * eta64) :=
        r_mn Rat.natCast_nonneg (r_an (r_an (r_mn (by decide) hδwv0)
          (r_mn (r_mn (by decide) r_u64_nn)
            (r_an (r_an (r_an (r_an (r_an T2.R.M_g_nonneg T2.R.M_z_nonneg) hMwv0) T2.R.hMlam)
              (r_mn (r_mn Rat.natCast_nonneg T2.R.hMw) T2.R.hMβ)) (by decide))))
          (r_mn (by decide) r_eta_nn))
      have hpre := r_an (r_an (r_an h1 h2) h3) h4
      rw [Rat.add_assoc (T2.R.δ_c + T2.R.δ_lam_elit + (P.p : Rat) * T2.R.δ_z + _)]
      exact r_le_add_l hpre
    have hgwMw : P.gWeight gF ≤ T2.R.M_w := T2.R.hgwHi gF
    have hMw1NN : 0 ≤ T2.R.M_w + 1 := r_an T2.R.hMw (by decide)
    have h8u1 : 8 * u64 ≤ 1 := by
      have hm := r_mr hp1Ge1 r_u64_nn; rw [Rat.one_mul] at hm
      have h1 := r_ml hm (by decide : (0 : Rat) ≤ 8)
      have h2 := r_tr (by rw [← Rat.mul_assoc] at h1; exact h1)
        (r_tr (by have h := r_mr (r_nle 8 16 rfl) hp1U
                  rwa [← Rat.mul_assoc, ← Rat.mul_assoc] at h) h16pu)
      exact r_tr h2 (r_qle_n 1 4 1 rfl)
    have hB1le : B ≤ (P.gWeight gF - (5 / 8) * T2.δ_sc) +
        9 * ((P.p : Rat) + 1) * u64 * (T2.R.M_w + 1) + 8 * eta64 := by
      have hgwSubLe : P.gWeight gF - (5 / 8) * T2.δ_sc ≤ T2.R.M_w + 1 :=
        r_tr (r_sub_le_self (r_mn (r_qnn 5 8 rfl) hδNN)) (r_tr hgwMw (r_le_add_r (by decide)))
      have hm := r_ml hgwSubLe h8puNN
      have hm2 := r_ml (r_le_add_l T2.R.hMw : (1 : Rat) ≤ T2.R.M_w + 1) hp1U
      rw [Rat.mul_one] at hm2
      dsimp only [B, B1, B2]
      rw [Rat.add_mul, Rat.one_mul,
        show (P.gWeight gF - (5 / 8) * T2.δ_sc) +
            8 * ((P.p : Rat) + 1) * u64 * (P.gWeight gF - (5 / 8) * T2.δ_sc) +
            (8 * eta64 + ((P.p : Rat) + 1) * u64) =
          (P.gWeight gF - (5 / 8) * T2.δ_sc) +
            (8 * ((P.p : Rat) + 1) * u64 * (P.gWeight gF - (5 / 8) * T2.δ_sc) +
              ((P.p : Rat) + 1) * u64) + 8 * eta64 by ac_rfl]
      have h9 : 8 * ((P.p : Rat) + 1) * u64 * (T2.R.M_w + 1) +
          ((P.p : Rat) + 1) * u64 * (T2.R.M_w + 1) =
          9 * ((P.p : Rat) + 1) * u64 * (T2.R.M_w + 1) := by
        let t : Rat := ((P.p : Rat) + 1) * u64 * (T2.R.M_w + 1)
        have h8t : 8 * ((P.p : Rat) + 1) * u64 * (T2.R.M_w + 1) = 8 * t := by dsimp only [t]; ac_rfl
        have h9t : 9 * ((P.p : Rat) + 1) * u64 * (T2.R.M_w + 1) = 9 * t := by dsimp only [t]; ac_rfl
        change 8 * ((P.p : Rat) + 1) * u64 * (T2.R.M_w + 1) + t =
          9 * ((P.p : Rat) + 1) * u64 * (T2.R.M_w + 1)
        rw [h8t, h9t, show 8 * t + t = (8 + 1) * t by rw [Rat.add_mul, Rat.one_mul],
          r_nadd 8 1 9 rfl]
      exact r_ar (r_al (h9 ▸ r_add_le hm hm2))
    have h8uB : 8 * u64 * B ≤ 16 * ((P.p : Rat) + 1) * u64 * (T2.R.M_w + 1) + 8 * eta64 := by
      have hB2le : B ≤ 2 * (T2.R.M_w + 1) + 8 * eta64 := by
        have hgw1 : P.gWeight gF - (5 / 8) * T2.δ_sc ≤ T2.R.M_w + 1 :=
          r_tr (r_sub_le_self (r_mn (r_qnn 5 8 rfl) hδNN)) (r_tr hgwMw (r_le_add_r (by decide)))
        have h9pu : 9 * ((P.p : Rat) + 1) * u64 ≤ 1 :=
          r_tr (by
            have h := r_mr (r_nle 9 16 rfl) hp1U; rwa [← Rat.mul_assoc, ← Rat.mul_assoc] at h)
            (r_tr h16pu (r_qle_n 1 4 1 rfl))
        have h9m := r_mr h9pu hMw1NN; rw [Rat.one_mul] at h9m
        have hsum := r_add_le hgw1 h9m; rw [← r_two_mul] at hsum
        exact r_tr hB1le (r_ar hsum)
      have hm1 := r_ml hB2le (r_mn (by decide : (0 : Rat) ≤ 8) r_u64_nn)
      rw [Rat.mul_add (8 * u64) (2 * (T2.R.M_w + 1)),
        show 8 * u64 * (2 * (T2.R.M_w + 1)) = 16 * u64 * (T2.R.M_w + 1) by
          rw [show 8 * u64 * (2 * (T2.R.M_w + 1)) = (8 * 2) * u64 * (T2.R.M_w + 1) by ac_rfl,
            r_nmul 8 2 16 rfl]] at hm1
      have hm2 := r_mr hp1Ge1 (r_mn r_u64_nn hMw1NN)
      rw [Rat.one_mul] at hm2
      have hm2' := r_ml hm2 (by decide : (0 : Rat) ≤ 16)
      rw [← Rat.mul_assoc 16 u64, ← Rat.mul_assoc 16 ((P.p : Rat) + 1),
        ← Rat.mul_assoc (16 * ((P.p : Rat) + 1)) u64] at hm2'
      have hm3 := r_mr h8u1 (r_mn (by decide : (0 : Rat) ≤ 8) r_eta_nn)
      rw [Rat.one_mul] at hm3
      exact r_tr hm1 (r_add_le hm2' hm3)
    have hpuMw : 0 ≤ ((P.p : Rat) + 1) * u64 * (T2.R.M_w + 1) := r_mn hp1U hMw1NN
    have h25 : 25 * ((P.p : Rat) + 1) * u64 * (T2.R.M_w + 1) + 24 * eta64 ≤
        64 * ((P.p : Rat) + 1) * u64 * (T2.R.M_w + 1) + 64 * eta64 := by
      have ha : 25 * ((P.p : Rat) + 1) * u64 * (T2.R.M_w + 1) ≤
          64 * ((P.p : Rat) + 1) * u64 * (T2.R.M_w + 1) := by
        have h := r_mr (r_nle 25 64 rfl) hpuMw
        rwa [← Rat.mul_assoc 25, ← Rat.mul_assoc 25, ← Rat.mul_assoc 64, ← Rat.mul_assoc 64] at h
      exact r_add_le ha (r_mr (r_nle 24 64 rfl) r_eta_nn)
    have hcomb := r_add_le hB1le h8uB
    have htot := r_ar (c := 8 * eta64) hcomb
    rw [show B + 8 * u64 * B = (1 + 8 * u64) * B by rw [Rat.add_mul, Rat.one_mul]] at htot
    have hrhsEq : (P.gWeight gF - (5 / 8) * T2.δ_sc) +
          9 * ((P.p : Rat) + 1) * u64 * (T2.R.M_w + 1) + 8 * eta64 +
          (16 * ((P.p : Rat) + 1) * u64 * (T2.R.M_w + 1) + 8 * eta64) + 8 * eta64 =
        (P.gWeight gF - (5 / 8) * T2.δ_sc) +
          (25 * ((P.p : Rat) + 1) * u64 * (T2.R.M_w + 1) + 24 * eta64) := by
      rw [show (P.gWeight gF - (5 / 8) * T2.δ_sc) +
            9 * ((P.p : Rat) + 1) * u64 * (T2.R.M_w + 1) + 8 * eta64 +
            (16 * ((P.p : Rat) + 1) * u64 * (T2.R.M_w + 1) + 8 * eta64) + 8 * eta64 =
          (P.gWeight gF - (5 / 8) * T2.δ_sc) +
            ((9 * ((P.p : Rat) + 1) * u64 * (T2.R.M_w + 1) +
              16 * ((P.p : Rat) + 1) * u64 * (T2.R.M_w + 1)) +
              (8 * eta64 + 8 * eta64 + 8 * eta64)) by ac_rfl,
        show 9 * ((P.p : Rat) + 1) * u64 * (T2.R.M_w + 1) +
            16 * ((P.p : Rat) + 1) * u64 * (T2.R.M_w + 1) =
          25 * ((P.p : Rat) + 1) * u64 * (T2.R.M_w + 1) by
          rw [Rat.mul_assoc 9, Rat.mul_assoc 9, Rat.mul_assoc 16, Rat.mul_assoc 16,
            ← Rat.add_mul, r_nadd 9 16 25 rfl, ← Rat.mul_assoc 25, ← Rat.mul_assoc 25],
        show 8 * eta64 + 8 * eta64 + 8 * eta64 = 24 * eta64 by
          rw [← Rat.add_mul, r_nadd 8 8 16 rfl, ← Rat.add_mul, r_nadd 16 8 24 rfl]]
    rw [hrhsEq] at htot
    have hδ14 : T2.δ_sc / 4 ≤ (5 / 8) * T2.δ_sc := by
      rw [Rat.div_def, Rat.mul_comm T2.δ_sc,
        show (4 : Rat)⁻¹ = 1 / 4 by rw [Rat.div_def, Rat.one_mul]]
      exact r_mr (r_qle 1 4 5 8 rfl) hδNN
    have htail : 25 * ((P.p : Rat) + 1) * u64 * (T2.R.M_w + 1) + 24 * eta64 ≤ (5 / 8) * T2.δ_sc :=
      r_tr h25 (r_tr hTailIdent (r_tr hIdentFp hδ14))
    have hfin := r_tr htot (r_al htail)
    rwa [r_sub_add_cancel] at hfin
  have hsq900 : smSq ≤ pow2Z 900 := by
    have hBLeGw' : B ≤ P.gWeight gF := by
      have h1 : B ≤ (1 + 8 * u64) * B + 8 * eta64 := by
        rw [Rat.add_mul, Rat.one_mul, Rat.add_assoc]
        exact r_le_add_r (r_an (r_mn (r_mn (by decide) r_u64_nn) hBnn) (r_mn (by decide) r_eta_nn))
      exact r_tr h1 hBLeGw
    have hsq1 := rat_sq_le_sq_of_abs_le (a := B) (b := P.gWeight gF)
      (by rw [r_abs_nn hBnn, r_abs_nn (Rat.le_of_lt hgwPos)]; exact hBLeGw')
    have hgw200 : ratSq (P.gWeight gF) ≤ pow2Z 200 := by
      have h1 := rat_sq_le_sq_of_abs_le (a := P.gWeight gF) (b := pow2Z 100)
        (by rw [r_abs_nn (Rat.le_of_lt hgwPos), r_abs_nn (Rat.le_of_lt (pow2Z_pos 100))]
            exact hgwHi)
      unfold ratSq at h1 ⊢; rwa [← pow2Z_add] at h1
    exact r_tr hsqLeB (r_tr hsq1 (r_tr hgw200 (pow2Z_le_of_le (by decide))))
  exact ⟨hsq900, r_tr (hnormUb B hBnn hsqLeB) hBLeGw⟩

/-- Strict complementarity + `E_ident_fp ≤ δ_sc / 4` implies `‖sm_g‖₂ ≤ gw - (5/8) * δ_sc`,
every `|sm_k| ≤ gw`, and the FP sum `sm_sq` / `sm_norm = f64_sqrt_hi(sm_sq)` satisfies
`sm_norm ≤ gw` (`<= std3`)! -/
public theorem t2_sgl_inact_sm_norm_le_gw {P : UnifiedProb} (T2 : Tier2DualGapRegime P)
    (gF : Fin P.effNg) (hKind : P.gKind gF = .groupSgl) (hgwPos : 0 < P.gWeight gF)
    (hs0 : T2.sStar gF = 0) {β : RVec P.p} {θ : RVec P.n}
    (hβNear : normSq (vecSub β T2.βstar) ≤
      min (ratSq (T2.δ_sc / 2)) (ratSq (T2.δ_sc / (4 * T2.L_ident))))
    (hθNear : ∀ i : Fin P.n, (θ i - P.res β i).abs ≤ T2.R.δ_r0)
    (hIdentFp : T2.E_ident_fp ≤ T2.δ_sc / 4)
    {sm : RVec P.p}
    (hsmErr : ∀ k : Fin P.p, P.g0 gF ≤ k.val → k.val < P.g1 gF →
      (sm k - ratSoftAsym (P.lamPos k) (P.lamNeg k) (P.xtVec θ k)).abs ≤
        T2.δ_w_v + u64 * (T2.M_w_v + T2.R.M_lam) + eta64) :
    rangeSum (P.g0 gF) (P.g1 gF) (fun k =>
      ratSq (sm k)) ≤ ratSq (P.gWeight gF - (5 / 8) * T2.δ_sc) ∧
    (∀ k : Fin P.p, P.g0 gF ≤ k.val → k.val < P.g1 gF → (sm k).abs ≤ P.gWeight gF) ∧
    ∀ smSq smNorm : Rat,
      0 ≤ smSq →
      smSq ≤ (1 + 16 * ((P.p : Rat) + 1) * u64) * rangeSum (P.g0 gF) (P.g1 gF) (fun k =>
        ratSq (sm k)) +
        16 * ((P.p : Rat) + 1) * eta64 →
      (∀ B : Rat, 0 ≤ B → smSq ≤ ratSq B → smNorm ≤ (1 + 8 * u64) * B + 8 * eta64) →
      smSq ≤ pow2Z 900 ∧ smNorm ≤ P.gWeight gF := by
  have hscSgl := (T2.hsc.2.2.2.2 gF).2 hKind hgwPos
  have hδPos := T2.hsc.1; have hδNN : 0 ≤ T2.δ_sc := Rat.le_of_lt hδPos
  have ⟨hδLeGw, hSoftStar⟩ : T2.δ_sc ≤ P.gWeight gF ∧
      rangeSum (P.g0 gF) (P.g1 gF)
        (fun k => ratSq (ratSoftAsym (P.lamPos k) (P.lamNeg k) (P.xtVec (P.res T2.βstar) k))) ≤
        ratSq (P.gWeight gF - T2.δ_sc) := by
    rcases hscSgl.2 with hge | ⟨_, h1, h2⟩
    · exact False.elim (Rat.not_le.mpr hδPos (hs0 ▸ hge))
    · exact ⟨h1, h2⟩
  have hg01 : P.g0 gF ≤ P.g1 gF := Nat.le_of_lt (P.hgPtrMono gF)
  have hg1p : P.g1 gF ≤ P.p := P.g1_le_p gF
  have hp1 : (1 : Rat) ≤ (P.p : Rat) := Rat.natCast_le_natCast.mpr P.hp.1
  have hLInner : 0 ≤ T2.R.L_max + (P.n : Rat) * (P.p : Rat) * ratSq T2.R.M_X +
      (P.p : Rat) * T2.R.M_w + 1 :=
    r_an (r_an (r_an (Rat.le_of_lt T2.R.hLmaxPos)
      (r_mn (r_mn Rat.natCast_nonneg Rat.natCast_nonneg) (ratSq_nonneg T2.R.M_X)))
      (r_mn Rat.natCast_nonneg T2.R.hMw)) (by decide)
  have hLge2 : 2 ≤ T2.L_ident := by
    unfold Tier2DualGapRegime.L_ident
    have h1 : (1 : Rat) ≤ T2.R.L_max + (P.n : Rat) * (P.p : Rat) * ratSq T2.R.M_X +
        (P.p : Rat) * T2.R.M_w + 1 :=
      r_le_add_l (r_an (r_an (Rat.le_of_lt T2.R.hLmaxPos)
        (r_mn (r_mn Rat.natCast_nonneg Rat.natCast_nonneg) (ratSq_nonneg T2.R.M_X)))
        (r_mn Rat.natCast_nonneg T2.R.hMw))
    have hm := rat_mul_le_mul_nn (by decide) (by decide) hp1 h1
    rw [Rat.one_mul] at hm
    have h2 := r_ml hm (by decide : (0 : Rat) ≤ 2)
    rwa [Rat.mul_one] at h2
  have hLPos : 0 < T2.L_ident := r_lt_le (by decide : (0 : Rat) < 2) hLge2
  -- Step 1: `∑_{k ∈ g} (v_k(res β) - v_k(res β*))² ≤ (δ_sc / 8)²`!
  have hResSq : rangeSum (P.g0 gF) (P.g1 gF) (fun k =>
      ratSq (P.xtVec (P.res β) k - P.xtVec (P.res T2.βstar) k)) ≤ ratSq (T2.δ_sc / 8) := by
    have hNear2 : normSq (vecSub β T2.βstar) ≤ ratSq (T2.δ_sc / (4 * T2.L_ident)) := by
      have hmin : min (ratSq (T2.δ_sc / 2)) (ratSq (T2.δ_sc / (4 * T2.L_ident))) ≤
          ratSq (T2.δ_sc / (4 * T2.L_ident)) := by
        change (if _ then _ else _) ≤ _
        split
        · assumption
        · exact Rat.le_refl
      exact r_tr hβNear hmin
    have hresLip : normSq (vecSub (P.res β) (P.res T2.βstar)) ≤
        (P.n : Rat) * (P.p : Rat) * ratSq T2.R.M_X * normSq (vecSub β T2.βstar) := by
      unfold normSq vecSub UnifiedProb.res UnifiedProb.matVec
      have h1 : finSum (fun i : Fin P.n => ratSq ((P.y i - finSum (fun k => P.X i k * β k)) -
          (P.y i - finSum (fun k => P.X i k * T2.βstar k)))) ≤
          finSum (fun _ : Fin P.n =>
            (P.p : Rat) * ratSq T2.R.M_X * normSq (vecSub β T2.βstar)) := by
        refine finSum_le fun i => ?_
        have heq : (P.y i - finSum (fun k => P.X i k * β k)) -
            (P.y i - finSum (fun k => P.X i k * T2.βstar k)) =
            -dot (fun k => P.X i k) (vecSub β T2.βstar) := by
          unfold dot vecSub
          have hy : ∀ a b c : Rat, (a - b) - (a - c) = -(b - c) := fun a b c => by
            rw [Rat.sub_eq_add_neg, Rat.sub_eq_add_neg, Rat.sub_eq_add_neg, Rat.sub_eq_add_neg,
              Rat.neg_add, Rat.neg_add, Rat.neg_neg,
              show a + -b + (-a + c) = (a + -a) + (-b + c) by ac_rfl, Rat.add_neg_cancel,
              Rat.zero_add]
          rw [hy, ← finSum_sub]; congr 1
          exact finSum_congr fun k => (r_mul_sub (P.X i k) (β k) (T2.βstar k)).symm
        rw [heq, show ratSq (-dot (fun k => P.X i k) (vecSub β T2.βstar)) =
            ratSq (dot (fun k => P.X i k) (vecSub β T2.βstar)) by
          unfold ratSq; rw [Rat.neg_mul, Rat.mul_neg, Rat.neg_neg]]
        have hcsi := cauchy_schwarz_sq (fun k => P.X i k) (vecSub β T2.βstar)
        have hrow : normSq (fun k : Fin P.p => P.X i k) ≤ (P.p : Rat) * ratSq T2.R.M_X := by
          unfold normSq; rw [← finSum_const (n := P.p)]
          exact finSum_le fun k => rat_sq_le_sq_of_abs_le (by
            rw [r_abs_nn T2.R.hMX]; exact T2.R.hX i k)
        exact r_tr hcsi (r_mr hrow (normSq_nonneg _))
      rw [finSum_const] at h1
      have hm : (P.n : Rat) * ((P.p : Rat) * ratSq T2.R.M_X * normSq (vecSub β T2.βstar)) =
          (P.n : Rat) * (P.p : Rat) * ratSq T2.R.M_X * normSq (vecSub β T2.βstar) := by ac_rfl
      unfold normSq vecSub at h1 hm; rwa [hm] at h1
    have hPer : ∀ k : Fin P.p, P.g0 gF ≤ k.val → k.val < P.g1 gF →
        ratSq (P.xtVec (P.res β) k - P.xtVec (P.res T2.βstar) k) ≤
          ((P.n : Rat) * ratSq T2.R.M_X) * ((P.n : Rat) * (P.p : Rat) * ratSq T2.R.M_X *
            normSq (vecSub β T2.βstar)) := fun k _ _ => by
      have hlin : P.xtVec (P.res β) k - P.xtVec (P.res T2.βstar) k =
          dot (P.col k) (vecSub (P.res β) (P.res T2.βstar)) := by
        unfold UnifiedProb.xtVec dot vecSub; rw [← finSum_sub]
        exact finSum_congr fun i => (r_mul_sub (P.col k i) _ _).symm
      have hcs := cauchy_schwarz_sq (P.col k) (vecSub (P.res β) (P.res T2.βstar))
      rw [← hlin] at hcs
      have hcol : normSq (P.col k) ≤ (P.n : Rat) * ratSq T2.R.M_X := by
        unfold normSq UnifiedProb.col; rw [← finSum_const (n := P.n)]
        exact finSum_le fun i => rat_sq_le_sq_of_abs_le (by
          rw [r_abs_nn T2.R.hMX]; exact T2.R.hX i k)
      exact r_tr hcs (rat_mul_le_mul_nn (normSq_nonneg _) (normSq_nonneg _) hcol hresLip)
    have hsum1 := rangeSum_le hPer
    rw [rangeSum_const hg01 hg1p] at hsum1
    have hszLeP : ((P.g1 gF - P.g0 gF : Nat) : Rat) ≤ (P.p : Rat) :=
      Rat.natCast_le_natCast.mpr (Nat.le_trans (Nat.sub_le _ _) hg1p)
    have hnnInner : 0 ≤ (P.n : Rat) * ratSq T2.R.M_X * ((P.n : Rat) * (P.p : Rat) *
        ratSq T2.R.M_X * normSq (vecSub β T2.βstar)) :=
      r_mn (r_mn Rat.natCast_nonneg (ratSq_nonneg _))
        (r_mn (r_mn (r_mn Rat.natCast_nonneg Rat.natCast_nonneg) (ratSq_nonneg _))
          (normSq_nonneg _))
    have hsum2 := r_mr hszLeP hnnInner
    have hnpLe : (P.n : Rat) * (P.p : Rat) * ratSq T2.R.M_X ≤ T2.L_ident / 2 := by
      unfold Tier2DualGapRegime.L_ident
      rw [rat_le_div_iff (by decide : (0 : Rat) < 2), Rat.mul_comm _ 2]
      have h1 : (P.n : Rat) * (P.p : Rat) * ratSq T2.R.M_X ≤
          T2.R.L_max + (P.n : Rat) * (P.p : Rat) * ratSq T2.R.M_X +
            (P.p : Rat) * T2.R.M_w + 1 :=
        r_tr (r_le_add_l (Rat.le_of_lt T2.R.hLmaxPos))
          (r_tr (r_le_add_r (r_mn Rat.natCast_nonneg T2.R.hMw)) (r_le_add_r (by decide)))
      have hm := r_mr hp1 hLInner; rw [Rat.one_mul] at hm
      exact r_ml (r_tr h1 hm) (by decide)
    have hsqCoeff : ratSq ((P.n : Rat) * (P.p : Rat) * ratSq T2.R.M_X) ≤ ratSq (T2.L_ident / 2) :=
      rat_sq_le_sq_of_abs_le (by
        rw [r_abs_nn (r_mn (r_mn Rat.natCast_nonneg Rat.natCast_nonneg) (ratSq_nonneg _)),
          r_abs_nn (rat_div_nonneg (Rat.le_of_lt hLPos) (by decide))]
        exact hnpLe)
    have hrearr : (P.p : Rat) * ((P.n : Rat) * ratSq T2.R.M_X * ((P.n : Rat) * (P.p : Rat) *
        ratSq T2.R.M_X * normSq (vecSub β T2.βstar))) =
        ratSq ((P.n : Rat) * (P.p : Rat) * ratSq T2.R.M_X) * normSq (vecSub β T2.βstar) := by
      unfold ratSq; ac_rfl
    rw [hrearr] at hsum2
    have hmul := rat_mul_le_mul_nn (ratSq_nonneg _) (normSq_nonneg _) hsqCoeff hNear2
    have hcan : ratSq (T2.L_ident / 2) * ratSq (T2.δ_sc / (4 * T2.L_ident)) =
        ratSq (T2.δ_sc / 8) := by
      have hLne : T2.L_ident ≠ 0 := Rat.ne_of_gt hLPos
      have hprod : (T2.L_ident / 2) * (T2.δ_sc / (4 * T2.L_ident)) = T2.δ_sc / 8 := by
        rw [Rat.div_def, Rat.div_def, Rat.div_def,
          r_inv_mul (by decide : (4 : Rat) ≠ 0) hLne,
          show T2.L_ident * 2⁻¹ * (T2.δ_sc * (4⁻¹ * T2.L_ident⁻¹)) =
            (T2.L_ident * T2.L_ident⁻¹) * (T2.δ_sc * (2⁻¹ * 4⁻¹)) by ac_rfl,
          Rat.mul_inv_cancel _ hLne, Rat.one_mul,
          ← r_inv_mul (by decide : (2 : Rat) ≠ 0) (by decide : (4 : Rat) ≠ 0), r_nmul 2 4 8 rfl]
      unfold ratSq
      rw [show T2.L_ident / 2 * (T2.L_ident / 2) *
          (T2.δ_sc / (4 * T2.L_ident) * (T2.δ_sc / (4 * T2.L_ident))) =
        (T2.L_ident / 2 * (T2.δ_sc / (4 * T2.L_ident))) *
          (T2.L_ident / 2 * (T2.δ_sc / (4 * T2.L_ident))) by ac_rfl, hprod]
    exact r_tr hsum1 (r_tr hsum2 (hcan ▸ hmul))
  -- Step 2: per-coord FP + drift error `e ≤ E_ident_fp / p ≤ δ_sc / (4 * p)`!
  let e : Rat := T2.R.δ_drift + T2.δ_w_v + u64 * (T2.M_w_v + T2.R.M_lam) + eta64
  have hMwv0 := (t2_pow2_bounds T2).2.2.2.2.2.2.1
  have hδwv0 := (t2_pow2_bounds T2).2.2.2.2.2.2.2.2.1
  have hδdriftNN := t2_δ_drift_nn T2.R
  have heNN : 0 ≤ e :=
    r_an (r_an (r_an hδdriftNN hδwv0) (r_mn r_u64_nn (r_an hMwv0 T2.R.hMlam))) r_eta_nn
  have hpeLeIdent : (P.p : Rat) * e ≤ T2.E_ident_fp := by
    have hdriftLeZ : T2.R.δ_drift ≤ T2.R.δ_z := by
      unfold Tier2BlockRegime.δ_z
      have h1 := t2_δ_dot_nn T2.R
      have h2 := r_mn (r_mn r_u64_nn (Rat.le_of_lt T2.R.hLmaxPos)) T2.R.hMβ
      have h3 := r_mn r_u64_nn T2.R.M_z_nonneg
      have hsum := r_an (r_an (r_an h1 hδdriftNN) h2) r_eta_nn
      have hge1 : T2.R.δ_drift ≤ (1 + u64) *
          (T2.R.δ_dot + T2.R.δ_drift + u64 * T2.R.L_max * T2.R.M_β + eta64) := by
        rw [Rat.add_mul, Rat.one_mul]
        exact r_tr (r_tr (r_le_add_l h1) (r_tr (r_le_add_r h2) (r_le_add_r r_eta_nn)))
          (r_le_add_r (r_mn r_u64_nn hsum))
      exact r_tr hge1 (r_le_add_r h3)
    unfold Tier2DualGapRegime.E_ident_fp
    have hnn1 := T2.R.δ_c_nonneg
    have hnn2 := T2.R.δ_lam_elit_nonneg
    have hnn3 : 0 ≤ 64 * ((P.p : Rat) + 1) * u64 * (T2.R.M_w + 1) + 64 * eta64 :=
      r_an (r_mn (r_mn (r_mn (by decide) (r_an Rat.natCast_nonneg (by decide))) r_u64_nn)
        (r_an T2.R.hMw (by decide))) (r_mn (by decide) r_eta_nn)
    have hInner : e ≤ T2.R.δ_z + (2 * T2.δ_w_v + 16 * u64 * (T2.R.M_g + T2.R.M_z + T2.M_w_v +
        T2.R.M_lam + (P.p : Rat) * T2.R.M_w * T2.R.M_β + 1) + 16 * eta64) := by
      have h2δ : T2.δ_w_v ≤ 2 * T2.δ_w_v := by
        have h := r_mr (r_nle 1 2 rfl) hδwv0; rwa [Rat.one_mul] at h
      have h16e : eta64 ≤ 16 * eta64 := by
        have h := r_mr (r_nle 1 16 rfl) r_eta_nn; rwa [Rat.one_mul] at h
      have hMle : T2.M_w_v + T2.R.M_lam ≤ T2.R.M_g + T2.R.M_z + T2.M_w_v + T2.R.M_lam +
          (P.p : Rat) * T2.R.M_w * T2.R.M_β + 1 := by
        rw [show T2.R.M_g + T2.R.M_z + T2.M_w_v + T2.R.M_lam +
            (P.p : Rat) * T2.R.M_w * T2.R.M_β + 1 =
          (T2.M_w_v + T2.R.M_lam) + (T2.R.M_g + T2.R.M_z +
            (P.p : Rat) * T2.R.M_w * T2.R.M_β + 1) by ac_rfl]
        exact r_le_add_r (r_an (r_an (r_an T2.R.M_g_nonneg T2.R.M_z_nonneg)
          (r_mn (r_mn Rat.natCast_nonneg T2.R.hMw) T2.R.hMβ)) (by decide))
      have h16u : u64 * (T2.M_w_v + T2.R.M_lam) ≤ 16 * u64 * (T2.R.M_g + T2.R.M_z + T2.M_w_v +
          T2.R.M_lam + (P.p : Rat) * T2.R.M_w * T2.R.M_β + 1) :=
        rat_mul_le_mul_nn r_u64_nn (r_an hMwv0 T2.R.hMlam)
          (by have h := r_mr (r_nle 1 16 rfl) r_u64_nn; rwa [Rat.one_mul] at h) hMle
      dsimp only [e]
      rw [Rat.add_assoc T2.R.δ_drift, Rat.add_assoc T2.R.δ_drift]
      exact r_add_le hdriftLeZ (r_add_le (r_add_le h2δ h16u) h16e)
    have hmP := r_ml hInner (Rat.natCast_nonneg (a := P.p))
    rw [Rat.mul_add (P.p : Rat) T2.R.δ_z] at hmP
    have hmid : (P.p : Rat) * T2.R.δ_z + (P.p : Rat) * (2 * T2.δ_w_v + 16 * u64 *
        (T2.R.M_g + T2.R.M_z + T2.M_w_v + T2.R.M_lam + (P.p : Rat) * T2.R.M_w * T2.R.M_β + 1) +
        16 * eta64) ≤ T2.R.δ_c + T2.R.δ_lam_elit + (P.p : Rat) * T2.R.δ_z +
        (P.p : Rat) * (2 * T2.δ_w_v + 16 * u64 * (T2.R.M_g + T2.R.M_z + T2.M_w_v + T2.R.M_lam +
          (P.p : Rat) * T2.R.M_w * T2.R.M_β + 1) + 16 * eta64) +
        64 * ((P.p : Rat) + 1) * u64 * (T2.R.M_w + 1) + 64 * eta64 := by
      rw [Rat.add_assoc (T2.R.δ_c + T2.R.δ_lam_elit) ((P.p : Rat) * T2.R.δ_z),
        Rat.add_assoc (T2.R.δ_c + T2.R.δ_lam_elit + _)]
      exact r_tr (r_le_add_l (r_an hnn1 hnn2)) (r_le_add_r hnn3)
    exact r_tr hmP hmid
  -- Step 3: combine `soft(v*_g)` + `v_g(res β) - v_g(res β*)` + `e` via `rangeSum_l2_triangle`!
  have hDiffBound : ∀ k : Fin P.p, P.g0 gF ≤ k.val → k.val < P.g1 gF →
      (sm k - ratSoftAsym (P.lamPos k) (P.lamNeg k) (P.xtVec (P.res T2.βstar) k)).abs ≤
        (P.xtVec (P.res β) k - P.xtVec (P.res T2.βstar) k).abs + e := fun k hk0 hk1 => by
    have h1 := hsmErr k hk0 hk1
    have h2 := ratSoftAsym_lipschitz (a := P.xtVec θ k)
      (b := P.xtVec (P.res T2.βstar) k) (P.hlamPos k) (P.hlamNeg k)
    have hθv : (P.xtVec θ k - P.xtVec (P.res β) k).abs ≤ T2.R.δ_drift := by
      have hlin : P.xtVec θ k - P.xtVec (P.res β) k =
          finSum (fun i : Fin P.n => P.X i k * (θ i - P.res β i)) := by
        unfold UnifiedProb.xtVec dot UnifiedProb.col; rw [← finSum_sub]
        exact finSum_congr fun i => (r_mul_sub (P.X i k) (θ i) (P.res β i)).symm
      rw [hlin]
      have ha := finSum_abs_le_l1 (fun i : Fin P.n => P.X i k * (θ i - P.res β i))
      unfold l1Norm at ha
      have hb : finSum (fun i : Fin P.n => (P.X i k * (θ i - P.res β i)).abs) ≤
          finSum (fun _ : Fin P.n => T2.R.M_X * T2.R.δ_r0) :=
        finSum_le fun i => by
          rw [rat_abs_mul]
          exact rat_mul_le_mul_nn (rat_abs_nonneg _) (rat_abs_nonneg _) (T2.R.hX i k) (hθNear i)
      rw [finSum_const] at hb
      have hr0Le : T2.R.δ_r0 ≤ T2.R.δ_rMax := by
        unfold Tier2BlockRegime.δ_r0 Tier2BlockRegime.δ_rMax
        have ha : 2 * (P.p : Rat) * u64 * T2.R.M_r ≤ 12 * (P.p : Rat) * u64 * T2.R.M_r := by
          have h := r_mr (r_nle 2 12 rfl)
            (r_mn (r_mn (Rat.natCast_nonneg (a := P.p)) r_u64_nn) T2.R.M_r_nonneg)
          rwa [← Rat.mul_assoc 2, ← Rat.mul_assoc 2, ← Rat.mul_assoc 12, ← Rat.mul_assoc 12] at h
        have hb : 2 * (P.p : Rat) * eta64 ≤ 6 * (P.p : Rat) * eta64 := by
          have h := r_mr (r_nle 2 6 rfl) (r_mn (Rat.natCast_nonneg (a := P.p)) r_eta_nn)
          rwa [← Rat.mul_assoc 2, ← Rat.mul_assoc 6] at h
        exact r_add_le ha hb
      have hm := r_ml hr0Le (r_mn (Rat.natCast_nonneg (a := P.n)) T2.R.hMX)
      rw [← Rat.mul_assoc (P.n : Rat) T2.R.M_X T2.R.δ_r0] at hb
      unfold Tier2BlockRegime.δ_drift
      exact r_tr ha (r_tr hb hm)
    have ht1 := r_abs_tri_sub (sm k) (ratSoftAsym (P.lamPos k) (P.lamNeg k) (P.xtVec θ k))
      (ratSoftAsym (P.lamPos k) (P.lamNeg k) (P.xtVec (P.res T2.βstar) k))
    have ht2 := r_abs_tri_sub (P.xtVec θ k) (P.xtVec (P.res β) k) (P.xtVec (P.res T2.βstar) k)
    have hsum := r_tr ht1 (r_add_le h1 (r_tr h2 (r_tr ht2 (r_ar hθv))))
    dsimp only [e]
    rwa [show T2.δ_w_v + u64 * (T2.M_w_v + T2.R.M_lam) + eta64 +
        (T2.R.δ_drift + (P.xtVec (P.res β) k - P.xtVec (P.res T2.βstar) k).abs) =
      (P.xtVec (P.res β) k - P.xtVec (P.res T2.βstar) k).abs +
        (T2.R.δ_drift + T2.δ_w_v + u64 * (T2.M_w_v + T2.R.M_lam) + eta64) by ac_rfl] at hsum
  have hDiffSq : rangeSum (P.g0 gF) (P.g1 gF)
      (fun k => ratSq (sm k - ratSoftAsym (P.lamPos k) (P.lamNeg k) (P.xtVec (P.res T2.βstar) k))) ≤
      ratSq ((3 / 8) * T2.δ_sc) := by
    have h1 : rangeSum (P.g0 gF) (P.g1 gF)
        (fun k =>
          ratSq (sm k - ratSoftAsym (P.lamPos k) (P.lamNeg k) (P.xtVec (P.res T2.βstar) k))) ≤
        rangeSum (P.g0 gF) (P.g1 gF) (fun k =>
          ratSq ((P.xtVec (P.res β) k - P.xtVec (P.res T2.βstar) k).abs + e)) :=
      rangeSum_le fun k hk0 hk1 => rat_sq_le_sq_of_abs_le (by
        rw [r_abs_nn (r_an (rat_abs_nonneg _) heNN)]; exact hDiffBound k hk0 hk1)
    have h2 : rangeSum (P.g0 gF) (P.g1 gF) (fun _ : Fin P.p => ratSq e) ≤ ratSq (T2.δ_sc / 4) := by
      rw [rangeSum_const hg01 hg1p]
      have hszLeP2 : ((P.g1 gF - P.g0 gF : Nat) : Rat) ≤ ratSq (P.p : Rat) := by
        have hsz := Rat.natCast_le_natCast.mpr (Nat.le_trans (Nat.sub_le (P.g1 gF) (P.g0 gF)) hg1p)
        have hpSq : (P.p : Rat) ≤ ratSq (P.p : Rat) := by
          unfold ratSq; have h := r_mr hp1 (Rat.natCast_nonneg (a := P.p)); rwa [Rat.one_mul] at h
        exact r_tr hsz hpSq
      have hm := r_mr hszLeP2 (ratSq_nonneg e)
      have hpeSq : ratSq ((P.p : Rat) * e) ≤ ratSq (T2.δ_sc / 4) :=
        rat_sq_le_sq_of_abs_le (by
          rw [r_abs_nn (r_mn Rat.natCast_nonneg heNN),
            r_abs_nn (rat_div_nonneg hδNN (by decide))]
          exact r_tr hpeLeIdent hIdentFp)
      have heq : ratSq (P.p : Rat) * ratSq e = ratSq ((P.p : Rat) * e) := by unfold ratSq; ac_rfl
      exact r_tr hm (heq.symm ▸ hpeSq)
    have htri := rangeSum_l2_triangle (g0 := P.g0 gF) (g1 := P.g1 gF)
      (x := fun k => (P.xtVec (P.res β) k - P.xtVec (P.res T2.βstar) k).abs) (y := fun _ => e)
      (A := T2.δ_sc / 8) (B := T2.δ_sc / 4)
      (rat_div_nonneg hδNN (by decide)) (rat_div_nonneg hδNN (by decide))
      (by rwa [rangeSum_congr fun k _ _ => rat_abs_sq _]) h2
    have h38 : T2.δ_sc / 8 + T2.δ_sc / 4 = (3 / 8) * T2.δ_sc := by
      rw [Rat.div_def T2.δ_sc 8, Rat.div_def T2.δ_sc 4, Rat.mul_comm T2.δ_sc 8⁻¹,
        Rat.mul_comm T2.δ_sc 4⁻¹, ← Rat.add_mul,
        show (8 : Rat)⁻¹ = 1 / 8 by rw [Rat.div_def, Rat.one_mul],
        show (4 : Rat)⁻¹ = 1 / 4 by rw [Rat.div_def, Rat.one_mul],
        r_qadd_q 1 8 1 4 3 8 rfl]
    rw [h38] at htri
    exact r_tr h1 htri
  have hSmSq : rangeSum (P.g0 gF) (P.g1 gF) (fun k =>
      ratSq (sm k)) ≤ ratSq (P.gWeight gF - (5 / 8) * T2.δ_sc) := by
    have htri := rangeSum_l2_triangle (g0 := P.g0 gF) (g1 := P.g1 gF)
      (x := fun k => ratSoftAsym (P.lamPos k) (P.lamNeg k) (P.xtVec (P.res T2.βstar) k))
      (y := fun k => sm k - ratSoftAsym (P.lamPos k) (P.lamNeg k) (P.xtVec (P.res T2.βstar) k))
      (A := P.gWeight gF - T2.δ_sc) (B := (3 / 8) * T2.δ_sc)
      (r_sub_nn hδLeGw) (r_mn (r_qnn 3 8 rfl) hδNN) hSoftStar hDiffSq
    have hcongr : rangeSum (P.g0 gF) (P.g1 gF) (fun k =>
        ratSq (ratSoftAsym (P.lamPos k) (P.lamNeg k) (P.xtVec (P.res T2.βstar) k) +
          (sm k - ratSoftAsym (P.lamPos k) (P.lamNeg k) (P.xtVec (P.res T2.βstar) k)))) =
        rangeSum (P.g0 gF) (P.g1 gF) (fun k => ratSq (sm k)) :=
      rangeSum_congr fun k _ _ => by rw [Rat.add_comm, r_sub_add_cancel]
    have h58 : (P.gWeight gF - T2.δ_sc) + (3 / 8) * T2.δ_sc = P.gWeight gF - (5 / 8) * T2.δ_sc := by
      have h1 : (5 : Rat) / 8 * T2.δ_sc + (3 / 8) * T2.δ_sc = T2.δ_sc := by
        rw [← Rat.add_mul, r_qadd_q 5 8 3 8 1 1 rfl, r_qeq_n 1 1 1 rfl, Rat.one_mul]
      rw [Rat.sub_eq_add_neg, Rat.sub_eq_add_neg, Rat.add_assoc]
      congr 1
      have h2 := congrArg (fun z => -z + (3 / 8) * T2.δ_sc) h1
      rw [Rat.neg_add, Rat.add_assoc, Rat.neg_add_cancel, Rat.add_zero] at h2
      exact h2.symm
    rw [hcongr, h58] at htri
    exact htri
  have hSmCoord : ∀ k : Fin P.p, P.g0 gF ≤ k.val → k.val < P.g1 gF → (sm k).abs ≤ P.gWeight gF :=
    fun k hk0 hk1 => by
    have hle : ratSq (sm k) ≤ rangeSum (P.g0 gF) (P.g1 gF) (fun c => ratSq (sm c)) := by
      unfold rangeSum; rw [← finSum_ite_eq k (ratSq (sm k))]
      exact finSum_le fun c => by
        split
        · rename_i hc; subst hc; simp only [hk0, hk1, and_self, ↓reduceIte]; exact Rat.le_refl
        · split; exact ratSq_nonneg _; exact Rat.le_refl
    have h58Le : (5 : Rat) / 8 * T2.δ_sc ≤ P.gWeight gF :=
      r_tr (by have h := r_mr (r_qle_n 5 8 1 rfl) hδNN; rwa [Rat.one_mul] at h) hδLeGw
    have hsqGw : ratSq (P.gWeight gF - (5 / 8) * T2.δ_sc) ≤ ratSq (P.gWeight gF) :=
      rat_sq_le_sq_of_abs_le (by
        rw [r_abs_nn (r_sub_nn h58Le), r_abs_nn (Rat.le_of_lt hgwPos)]
        exact r_sub_le_self (r_mn (r_qnn 5 8 rfl) hδNN))
    exact rat_le_of_sq_le (rat_abs_nonneg _) (Rat.le_of_lt hgwPos) (by
      rw [rat_abs_sq]; exact r_tr hle (r_tr hSmSq hsqGw))
  refine ⟨hSmSq, hSmCoord, fun smSq smNorm hsqNN hsqUb hnormUb =>
    t2_sgl_inact_norm_fp_bound T2 gF hgwPos hδLeGw hIdentFp (rangeSum_nonneg fun _ _ _ =>
      ratSq_nonneg _) hSmSq hsqNN hsqUb hnormUb⟩

private theorem t2_pow_4u_aux {p : Nat} (hp : p ≤ bwenMaxDim) :
    ∀ k, k ≤ p + 1 → ratPow (1 + 4 * u64) k ≤ 1 + 16 * (k : Rat) * u64 ∧
      ratPow (1 + 4 * u64) k ≤ 2 := by
  have h32pu := t2_32p1u_le_half hp
  have h16pu := t2_16p1u_le_quarter hp
  have h14uNN : 0 ≤ 1 + 4 * u64 := r_an (by decide) (r_mn (by decide) r_u64_nn)
  intro k hk; induction k with
  | zero =>
    unfold ratPow
    rw [show ((0 : Nat) : Rat) = 0 from rfl, Rat.mul_zero, Rat.zero_mul, Rat.add_zero]
    exact ⟨Rat.le_refl, r_nle 1 2 rfl⟩
  | succ k ih =>
    obtain ⟨ih1, _⟩ := ih (Nat.le_of_succ_le hk)
    have hkLe : (k : Rat) ≤ (p : Rat) + 1 := by
      have h1 := Rat.natCast_le_natCast.mpr (Nat.le_of_succ_le hk)
      rwa [Rat.natCast_add, show ((1 : Nat) : Rat) = 1 from rfl] at h1
    have h16ku : 16 * (k : Rat) * u64 ≤ 1 / 4 := by
      have h1 := r_ml (r_mr hkLe r_u64_nn) (by decide : (0 : Rat) ≤ 16)
      rw [← Rat.mul_assoc, ← Rat.mul_assoc] at h1; exact r_tr h1 h16pu
    have hcast : ((k + 1 : Nat) : Rat) = (k : Rat) + 1 := by
      rw [Rat.natCast_add, show ((1 : Nat) : Rat) = 1 from rfl]
    unfold ratPow
    have hprod := r_ml ih1 h14uNN
    have hmid : (1 + 4 * u64) * (1 + 16 * (k : Rat) * u64) ≤ 1 + 16 * ((k : Rat) + 1) * u64 := by
      have hsq : 4 * u64 * (16 * (k : Rat) * u64) ≤ u64 := by
        have h1 := r_ml h16ku (r_mn (by decide : (0 : Rat) ≤ 4) r_u64_nn)
        rwa [show 4 * u64 * ((1 : Rat) / 4) = u64 by
          rw [show 4 * u64 * ((1 : Rat) / 4) = ((1 : Rat) / 4 * 4) * u64 by ac_rfl,
            r_qmul_n 1 4 4 1 rfl, Rat.one_mul]] at h1
      have hexp : (1 + 4 * u64) * (1 + 16 * (k : Rat) * u64) =
          1 + 16 * (k : Rat) * u64 + (4 * u64 + 4 * u64 * (16 * (k : Rat) * u64)) := by
        rw [Rat.add_mul, Rat.one_mul, Rat.mul_add, Rat.mul_one]
      have h5 : 4 * u64 + 4 * u64 * (16 * (k : Rat) * u64) ≤ 16 * u64 := by
        have h1 := r_al (c := 4 * u64) hsq
        rw [show 4 * u64 + u64 = (4 + 1) * u64 by rw [Rat.add_mul, Rat.one_mul],
          r_nadd 4 1 5 rfl] at h1
        exact r_tr h1 (r_mr (r_nle 5 16 rfl) r_u64_nn)
      have hrhs : 1 + 16 * (k : Rat) * u64 + 16 * u64 = 1 + 16 * ((k : Rat) + 1) * u64 := by
        rw [Rat.mul_add 16 (k : Rat) 1, Rat.mul_one, Rat.add_mul (16 * (k : Rat)) 16 u64,
          Rat.add_assoc]
      rw [hexp, ← hrhs]; exact r_al h5
    have hle2 : 1 + 16 * ((k : Rat) + 1) * u64 ≤ 2 := by
      have hk1Le : (k : Rat) + 1 ≤ (p : Rat) + 1 := by
        have h1 := Rat.natCast_le_natCast.mpr hk
        rw [Rat.natCast_add k 1, Rat.natCast_add p 1] at h1; exact h1
      have h1 := r_ml (r_mr hk1Le r_u64_nn) (by decide : (0 : Rat) ≤ 16)
      rw [← Rat.mul_assoc, ← Rat.mul_assoc] at h1
      have h2 := r_tr (r_tr h1 h16pu) (r_qle_n 1 4 1 rfl)
      have h3 := r_al (c := 1) h2; rwa [r_nadd 1 1 2 rfl] at h3
    rw [hcast]; exact ⟨r_tr hprod hmid, r_tr (r_tr hprod hmid) hle2⟩

/-- Step helper for `sm_sq = f64_add_hi(sm_sq, f64_mul_hi(sm, sm))` over `m ≤ P.p` steps (`<=
std3`). -/
public theorem t2_sgl_inact_sq_step {P : UnifiedProb} (T2 : Tier2DualGapRegime P)
    (gF : Fin P.effNg) (hgwPos : 0 < P.gWeight gF)
    {sm : RVec P.p} {j : Nat} (hjGe : P.g0 gF ≤ j) (hjLt : j < P.g1 gF)
    (hSmBound : ∀ k : Fin P.p, P.g0 gF ≤ k.val → k.val < P.g1 gF → (sm k).abs ≤ P.gWeight gF)
    {smBit sqPrev : BitVec 64} (hsmV : f64ValRat smBit = sm ⟨j,
      Nat.lt_of_lt_of_le hjLt (P.g1_le_p gF)⟩)
    (hsqNN : 0 ≤ f64ValRat sqPrev)
    (hsqLo : rangeSum (P.g0 gF) j (fun k => ratSq (sm k)) ≤ f64ValRat sqPrev)
    (hsqUb : f64ValRat sqPrev ≤ ratPow (1 + 4 * u64) (j - P.g0 gF +
      1) * rangeSum (P.g0 gF) j (fun k => ratSq (sm k)) +
      16 * ((j - P.g0 gF : Nat) : Rat) * eta64) :
    (f64ValRat smBit * f64ValRat smBit).abs ≤ pow2Z 950 ∧
    ∀ sqj : BitVec 64,
      f64ValRat smBit * f64ValRat smBit ≤ f64ValRat sqj →
      f64ValRat sqj ≤ f64ValRat smBit * f64ValRat smBit +
        4 * u64 * (f64ValRat smBit * f64ValRat smBit).abs + 4 * eta64 →
      (f64ValRat sqPrev + f64ValRat sqj).abs ≤ pow2Z 950 ∧
      ∀ sq' : BitVec 64,
        f64ValRat sqPrev + f64ValRat sqj ≤ f64ValRat sq' →
        f64ValRat sq' ≤ f64ValRat sqPrev + f64ValRat sqj +
          4 * u64 * (f64ValRat sqPrev + f64ValRat sqj).abs + 4 * eta64 →
        0 ≤ f64ValRat sq' ∧
        rangeSum (P.g0 gF) (j + 1) (fun k => ratSq (sm k)) ≤ f64ValRat sq' ∧
        f64ValRat sq' ≤ ratPow (1 + 4 * u64) (j + 1 - P.g0 gF + 1) *
            rangeSum (P.g0 gF) (j + 1) (fun k => ratSq (sm k)) +
          16 * ((j + 1 - P.g0 gF : Nat) : Rat) * eta64 := by
  have hjP := Nat.lt_of_lt_of_le hjLt (P.g1_le_p gF)
  have hg1p := P.g1_le_p gF
  have hjSubLe : j - P.g0 gF ≤ P.p := Nat.le_trans (Nat.sub_le j (P.g0 gF)) (Nat.le_of_lt hjP)
  have hgwHi : P.gWeight gF ≤ pow2Z 100 := Rat.le_trans (T2.R.hgwHi gF) T2.R.hNoOverflow.2.2.2.2.2.1
  have hgwSq200 : ratSq (P.gWeight gF) ≤ pow2Z 200 := by
    have h1 := rat_sq_le_sq_of_abs_le (a := P.gWeight gF) (b := pow2Z 100)
      (by rw [r_abs_nn (Rat.le_of_lt hgwPos), r_abs_nn (Rat.le_of_lt (pow2Z_pos 100))]; exact hgwHi)
    unfold ratSq at h1 ⊢; rwa [← pow2Z_add] at h1
  have hsmSqLe : ratSq (sm ⟨j, hjP⟩) ≤ pow2Z 200 :=
    r_tr (rat_sq_le_sq_of_abs_le (by
      rw [r_abs_nn (Rat.le_of_lt hgwPos)]; exact hSmBound ⟨j, hjP⟩ hjGe hjLt)) hgwSq200
  have hsmSq950 : (f64ValRat smBit * f64ValRat smBit).abs ≤ pow2Z 950 := by
    rw [hsmV, show sm ⟨j, hjP⟩ * sm ⟨j, hjP⟩ = ratSq (sm ⟨j, hjP⟩) from rfl,
      r_abs_nn (ratSq_nonneg _)]
    exact r_tr hsmSqLe (pow2Z_le_of_le (by decide))
  have h14uNN : 0 ≤ 1 + 4 * u64 := r_an (by decide) (r_mn (by decide) r_u64_nn)
  have h14uGe1 : 1 ≤ 1 + 4 * u64 := r_le_add_r (r_mn (by decide) r_u64_nn)
  have h4u : 4 * u64 ≤ 1 / 4 := by
    have h1 : 4 * u64 = pow2Z (-51) := by
      unfold u64; exact pow2Z_mul_pow2_nat 2 (-53) (-51) rfl
    have h2 : (1 : Rat) / 4 = pow2Z (-2) := by
      rw [show (-2 : Int) = -((2 : Nat) : Int) from rfl, pow2Z_neg, pow2Z_ofNat_eq 2]; rfl
    rw [h1, h2]; exact pow2Z_le_of_le (by decide)
  have h14uLe2 : 1 + 4 * u64 ≤ 2 := by
    have h1 := r_al (c := 1) (r_tr h4u (r_qle_n 1 4 1 rfl))
    rwa [r_nadd 1 1 2 rfl] at h1
  have hpowLe2 := t2_pow_4u_aux P.hp.2
  have hpowGe1 : ∀ k, 1 ≤ ratPow (1 + 4 * u64) k := fun k => by
    have h := ratPow_mono_of_ge_one h14uGe1 (Nat.zero_le k)
    rwa [ratPow_zero] at h
  refine ⟨hsmSq950, fun sqj hsqjGe hsqjLe => ?_⟩
  rw [hsmV, show sm ⟨j, hjP⟩ * sm ⟨j, hjP⟩ = ratSq (sm ⟨j, hjP⟩) from rfl,
    r_abs_nn (ratSq_nonneg _)] at hsqjLe
  have hsqjNN : 0 ≤ f64ValRat sqj := r_tr (ratSq_nonneg _) hsqjGe
  have hsqjScaled : f64ValRat sqj ≤ (1 + 4 * u64) * ratSq (sm ⟨j, hjP⟩) + 4 * eta64 := by
    rwa [show ratSq (sm ⟨j, hjP⟩) + 4 * u64 * ratSq (sm ⟨j, hjP⟩) =
      (1 + 4 * u64) * ratSq (sm ⟨j, hjP⟩) by rw [Rat.add_mul, Rat.one_mul]] at hsqjLe
  have hsum950 : (f64ValRat sqPrev + f64ValRat sqj).abs ≤ pow2Z 950 := by
    rw [r_abs_nn (r_an hsqNN hsqjNN)]
    have hrgLe : rangeSum (P.g0 gF) j (fun k => ratSq (sm k)) ≤ (P.p : Rat) * pow2Z 200 := by
      have h1 : rangeSum (P.g0 gF) j (fun k => ratSq (sm k)) ≤
          rangeSum (P.g0 gF) j (fun _ : Fin P.p => pow2Z 200) :=
        rangeSum_le fun k hk0 hk1 =>
          r_tr (rat_sq_le_sq_of_abs_le (by
            rw [r_abs_nn (Rat.le_of_lt hgwPos)]
            exact hSmBound k hk0 (Nat.lt_trans hk1 hjLt))) hgwSq200
      rw [rangeSum_const hjGe (Nat.le_of_lt hjP)] at h1
      exact r_tr h1 (r_mr (Rat.natCast_le_natCast.mpr hjSubLe) (Rat.le_of_lt (pow2Z_pos 200)))
    have hp20 : (P.p : Rat) ≤ pow2Z 20 := dim_le_pow2Z20_z P.hp.2
    have hrg220 : rangeSum (P.g0 gF) j (fun k => ratSq (sm k)) ≤ pow2Z 220 :=
      r_tr hrgLe (pow2Z_mul_le_z Rat.natCast_nonneg (Rat.le_of_lt (pow2Z_pos 200)) hp20
        Rat.le_refl (by decide))
    have hprevBd : f64ValRat sqPrev ≤ 2 * pow2Z 220 + 16 * pow2Z 20 * eta64 := by
      have h1 := rat_mul_le_mul_nn (r_tr (by decide) (hpowGe1 (j - P.g0 gF + 1)))
        (rangeSum_nonneg fun _ _ _ => ratSq_nonneg _)
        (hpowLe2 (j - P.g0 gF + 1) (Nat.add_le_add_right hjSubLe 1)).2 hrg220
      have h2 := r_ml (r_mr (r_tr (Rat.natCast_le_natCast.mpr hjSubLe) hp20) r_eta_nn)
        (by decide : (0 : Rat) ≤ 16)
      rw [← Rat.mul_assoc 16, ← Rat.mul_assoc 16] at h2
      exact r_tr hsqUb (r_add_le h1 h2)
    have hsqjBd : f64ValRat sqj ≤ 2 * pow2Z 200 + 4 * eta64 :=
      r_tr hsqjScaled (r_ar (rat_mul_le_mul_nn h14uNN (ratSq_nonneg _) h14uLe2 hsmSqLe))
    have he1 : 16 * pow2Z 20 * eta64 + 4 * eta64 ≤ pow2Z 220 := by
      have hA : 16 * pow2Z 20 = pow2Z 24 := pow2Z_mul_pow2_nat 4 20 24 rfl
      have hB : 4 * eta64 = pow2Z (-1073) := by
        unfold eta64; exact pow2Z_mul_pow2_nat 2 (-1075) (-1073) rfl
      rw [hA, hB]; unfold eta64; rw [← pow2Z_add]
      have hsum := r_add_le (pow2Z_le_of_le (by decide : (24 : Int) + (-1075) ≤ 219))
        (pow2Z_le_of_le (by decide : (-1073 : Int) ≤ 219))
      rwa [← r_two_mul, ← pow2Z_add_one 219] at hsum
    have h200 : 2 * pow2Z 200 ≤ 2 * pow2Z 220 :=
      r_ml (pow2Z_le_of_le (by decide)) (by decide : (0 : Rat) ≤ 2)
    have htot := r_add_le hprevBd hsqjBd
    rw [show 2 * pow2Z 220 + 16 * pow2Z 20 * eta64 + (2 * pow2Z 200 + 4 * eta64) =
      (2 * pow2Z 220 + 2 * pow2Z 200) + (16 * pow2Z 20 * eta64 + 4 * eta64) by ac_rfl] at htot
    have h5 : (2 * pow2Z 220 + 2 * pow2Z 200) + (16 * pow2Z 20 * eta64 + 4 * eta64) ≤
        5 * pow2Z 220 := by
      have h4 := r_add_le (r_al (c := 2 * pow2Z 220) h200) he1
      have h4eq : 2 * pow2Z 220 + 2 * pow2Z 220 + pow2Z 220 = 5 * pow2Z 220 := by
        rw [← Rat.add_mul 2 2, r_nadd 2 2 4 rfl,
          show 4 * pow2Z 220 + pow2Z 220 = (4 + 1) * pow2Z 220 by rw [Rat.add_mul, Rat.one_mul],
          r_nadd 4 1 5 rfl]
      exact h4eq ▸ h4
    have h8 : 5 * pow2Z 220 ≤ pow2Z 223 := by
      rw [← pow2Z_mul_pow2_nat 3 220 223 rfl]
      exact r_mr (r_nle 5 8 rfl) (Rat.le_of_lt (pow2Z_pos 220))
    exact r_tr htot (r_tr h5 (r_tr h8 (pow2Z_le_of_le (by decide))))
  refine ⟨hsum950, fun sq' hGe hLe => ?_⟩
  rw [r_abs_nn (r_an hsqNN hsqjNN)] at hLe
  have hsq'Scaled : f64ValRat sq' ≤ (1 + 4 * u64) * (f64ValRat sqPrev + f64ValRat sqj) +
      4 * eta64 := by
    rwa [show (f64ValRat sqPrev + f64ValRat sqj) + 4 * u64 * (f64ValRat sqPrev + f64ValRat sqj) =
      (1 + 4 * u64) * (f64ValRat sqPrev + f64ValRat sqj) by rw [Rat.add_mul, Rat.one_mul]] at hLe
  have hstep := rangeSum_step hjGe hjP (fun k => ratSq (sm k))
  have hsub : j + 1 - P.g0 gF = (j - P.g0 gF) + 1 := Nat.sub_add_comm hjGe
  refine ⟨r_tr (r_an hsqNN hsqjNN) hGe, ?_, ?_⟩
  · rw [hstep]; rw [hsmV] at hsqjGe; exact r_tr (r_add_le hsqLo hsqjGe) hGe
  · rw [hstep, hsub]
    have hpowGe1u : 1 + 4 * u64 ≤ ratPow (1 + 4 * u64) (j - P.g0 gF + 1) := by
      unfold ratPow; have h := r_ml (hpowGe1 (j - P.g0 gF)) h14uNN; rwa [Rat.mul_one] at h
    have hsqjPow : (1 + 4 * u64) * ratSq (sm ⟨j, hjP⟩) ≤
        ratPow (1 + 4 * u64) (j - P.g0 gF + 1) * ratSq (sm ⟨j, hjP⟩) :=
      r_mr hpowGe1u (ratSq_nonneg (sm ⟨j, hjP⟩))
    have hSumLe : f64ValRat sqPrev + f64ValRat sqj ≤
        ratPow (1 + 4 * u64) (j - P.g0 gF + 1) * (rangeSum (P.g0 gF) j (fun k =>
          ratSq (sm k)) + ratSq (sm ⟨j, hjP⟩)) +
          (16 * ((j - P.g0 gF : Nat) : Rat) * eta64 + 4 * eta64) := by
      have h1 := r_add_le hsqUb (r_tr hsqjScaled (r_ar hsqjPow))
      rwa [show ratPow (1 + 4 * u64) (j - P.g0 gF + 1) *
              rangeSum (P.g0 gF) j (fun k => ratSq (sm k)) +
            16 * ((j - P.g0 gF : Nat) : Rat) * eta64 +
            (ratPow (1 + 4 * u64) (j - P.g0 gF + 1) * ratSq (sm ⟨j, hjP⟩) + 4 * eta64) =
          ratPow (1 + 4 * u64) (j - P.g0 gF + 1) *
            (rangeSum (P.g0 gF) j (fun k => ratSq (sm k)) + ratSq (sm ⟨j, hjP⟩)) +
            (16 * ((j - P.g0 gF : Nat) : Rat) * eta64 + 4 * eta64) by
        rw [Rat.mul_add]; ac_rfl] at h1
    have h1 := r_ml hSumLe h14uNN
    rw [Rat.mul_add (1 + 4 * u64) (ratPow (1 + 4 * u64) (j - P.g0 gF + 1) * _),
      ← Rat.mul_assoc (1 + 4 * u64) (ratPow (1 + 4 * u64) (j - P.g0 gF + 1))] at h1
    have h3 : (1 + 4 * u64) * (16 * ((j - P.g0 gF : Nat) : Rat) * eta64 + 4 * eta64) + 4 * eta64 ≤
        16 * (((j - P.g0 gF : Nat) : Rat) + 1) * eta64 := by
      have hku : 4 * ((j - P.g0 gF : Nat) : Rat) * u64 ≤ 1 / 4 := by
        have h1 := r_ml (r_mr (r_tr (Rat.natCast_le_natCast.mpr hjSubLe)
          (r_le_add_r (by decide : (0 : Rat) ≤ 1))) r_u64_nn) (by decide : (0 : Rat) ≤ 4)
        rw [← Rat.mul_assoc 4, ← Rat.mul_assoc 4] at h1
        have h2 := r_mr (r_nle 4 16 rfl)
          (r_mn (r_an (Rat.natCast_nonneg (a := P.p)) (by decide : (0 : Rat) ≤ 1)) r_u64_nn)
        rw [← Rat.mul_assoc 4, ← Rat.mul_assoc 16] at h2
        exact r_tr h1 (r_tr h2 (t2_16p1u_le_quarter P.hp.2))
      have hm1 := r_mr hku r_eta_nn
      have h16ku : 4 * u64 * (16 * ((j - P.g0 gF : Nat) : Rat) * eta64) ≤ 4 * eta64 := by
        rw [show 4 * u64 * (16 * ((j - P.g0 gF : Nat) : Rat) * eta64) =
          16 * (4 * ((j - P.g0 gF : Nat) : Rat) * u64 * eta64) by ac_rfl]
        have h := r_ml hm1 (by decide : (0 : Rat) ≤ 16)
        rwa [show (16 : Rat) * (1 / 4 * eta64) = 4 * eta64 by
          rw [← Rat.mul_assoc, Rat.mul_comm 16, r_qmul_n 1 4 16 4 rfl]] at h
      have h4u4e : 4 * u64 * (4 * eta64) ≤ 4 * eta64 := by
        have h := r_mr (r_tr h4u (r_qle_n 1 4 1 rfl)) (r_mn (by decide : (0 : Rat) ≤ 4) r_eta_nn)
        rwa [Rat.one_mul] at h
      have hexp : (1 + 4 * u64) * (16 * ((j - P.g0 gF : Nat) : Rat) * eta64 + 4 * eta64) +
            4 * eta64 =
          16 * ((j - P.g0 gF : Nat) : Rat) * eta64 +
            (4 * u64 * (16 * ((j - P.g0 gF : Nat) : Rat) * eta64) +
              4 * u64 * (4 * eta64) + (4 * eta64 + 4 * eta64)) := by
        rw [Rat.add_mul, Rat.one_mul, Rat.mul_add]; ac_rfl
      have htail : 4 * u64 * (16 * ((j - P.g0 gF : Nat) : Rat) * eta64) +
          4 * u64 * (4 * eta64) + (4 * eta64 + 4 * eta64) ≤ 16 * eta64 := by
        have h := r_ar (c := 4 * eta64 + 4 * eta64) (r_add_le h16ku h4u4e)
        have h16 : (4 * eta64 + 4 * eta64) + (4 * eta64 + 4 * eta64) = 16 * eta64 := by
          rw [← Rat.add_mul 4 4, r_nadd 4 4 8 rfl, ← Rat.add_mul 8 8, r_nadd 8 8 16 rfl]
        exact h16 ▸ h
      have hrhs : 16 * (((j - P.g0 gF : Nat) : Rat) + 1) * eta64 =
          16 * ((j - P.g0 gF : Nat) : Rat) * eta64 + 16 * eta64 := by
        rw [Rat.mul_add 16, Rat.mul_one, Rat.add_mul]
      rw [hexp, hrhs]; exact r_al htail
    have heqR : ((j - P.g0 gF + 1 : Nat) : Rat) = ((j - P.g0 gF : Nat) : Rat) + 1 := by
      rw [Rat.natCast_add, show ((1 : Nat) : Rat) = 1 from rfl]
    rw [heqR]; unfold ratPow
    have htot := r_tr hsq'Scaled (r_ar (c := 4 * eta64) h1)
    rw [Rat.add_assoc] at htot
    exact r_tr htot (r_al h3)

public theorem t2_sgl_inact_pow_le {P : UnifiedProb} (m : Nat) (hm : m ≤ P.p + 1) :
    ratPow (1 + 4 * u64) m ≤ 1 + 16 * ((P.p : Rat) + 1) * u64 := by
  have h1 := (t2_pow_4u_aux P.hp.2 m hm).1
  have hmLe : (m : Rat) ≤ (P.p : Rat) + 1 := by
    have h0 := Rat.natCast_le_natCast.mpr hm
    rwa [Rat.natCast_add, show ((1 : Nat) : Rat) = 1 from rfl] at h0
  have h2 := r_ml (r_mr hmLe r_u64_nn) (by decide : (0 : Rat) ≤ 16)
  rw [← Rat.mul_assoc 16, ← Rat.mul_assoc 16] at h2
  exact r_tr h1 (r_al h2)

/-- Gap bound for inactive `GROUP_SGL` fused pass (`scale = 1.0`, `u_k = sm_k`, `<= std3`). -/
public theorem t2_sgl_inact_fused_gap {P : UnifiedProb} (T2 : Tier2DualGapRegime P)
    (gF : Fin P.effNg) (hKind : P.gKind gF = .groupSgl) (hgwPos : 0 < P.gWeight gF)
    (hs0 : T2.sStar gF = 0) {β : RVec P.p} {θ : RVec P.n} {u : RVec P.p}
    (hsoft : ∀ k : Fin P.p, P.g0 gF ≤ k.val → k.val < P.g1 gF →
      (ratSoftAsym (P.lamPos k) (P.lamNeg k) (P.xtVec θ k - u k)).abs ≤
        2 * T2.δ_w_v + 4 * u64 * (T2.M_w_v + T2.R.M_lam) + 4 * eta64)
    {h2Val : Rat}
    (h2Ub : h2Val ≤ rangeSum (P.g0 gF) (P.g1 gF) (fun k =>
      T2.toBwen.conjCoord k (P.xtVec θ k - u k)) +
      ((P.g1 gF - P.g0 gF : Nat) : Rat) * (T2.δ_conj_t2 + 16 * u64 * T2.M_conj_t2 + 4 * eta64)) :
    P.blockPen gF T2.βstar (T2.sStar gF) + h2Val -
        rangeSum (P.g0 gF) (P.g1 gF) (fun j => T2.βstar j * P.xtVec θ j) ≤
      T2.C_blk_dual * rangeSum (P.g0 gF) (P.g1 gF) (fun j => ratSq (β j - T2.βstar j)) +
      ((P.g1 gF - P.g0 gF : Nat) : Rat) *
        (T2.C_coord_global * (normSq (vecSub β T2.βstar) + normSq (vecSub θ (P.res β))) +
          T2.E_coord_dual_fp) +
      T2.E_blk_dual_fp := by
  have hscSgl := (T2.hsc.2.2.2.2 gF).2 hKind hgwPos
  have hβs0 : ∀ k : Fin P.p, P.g0 gF ≤ k.val → k.val < P.g1 gF → T2.βstar k = 0 :=
    fun k hk0 hk1 => by
    have hsq0 : rangeSum (P.g0 gF) (P.g1 gF) (fun c => ratSq (T2.βstar c)) = 0 := by
      rw [hscSgl.1, hs0]; unfold ratSq; exact Rat.zero_mul 0
    have hle : ratSq (T2.βstar k) ≤ rangeSum (P.g0 gF) (P.g1 gF) (fun c => ratSq (T2.βstar c)) := by
      unfold rangeSum; rw [← finSum_ite_eq k (ratSq (T2.βstar k))]
      exact finSum_le fun c => by
        split
        · rename_i hc; subst hc; simp only [hk0, hk1, and_self, ↓reduceIte]; exact Rat.le_refl
        · split; exact ratSq_nonneg _; exact Rat.le_refl
    have h0 : ratSq (T2.βstar k) = 0 := Rat.le_antisymm (hsq0 ▸ hle) (ratSq_nonneg _)
    by_cases hne : T2.βstar k = 0
    · exact hne
    · exfalso
      have habsPos : 0 < (T2.βstar k).abs := by
        rw [rat_abs_eq]; split
        · rename_i hnn
          exact Rat.not_le.mp fun hle0 => hne (Rat.le_antisymm hle0 hnn)
        · rename_i hneg
          have hlt := Rat.not_le.mp hneg
          have h1 := Rat.add_lt_add_right (c := -T2.βstar k).mpr hlt
          rwa [Rat.add_neg_cancel, Rat.zero_add] at h1
      have hpos := r_mp habsPos habsPos
      have heq := rat_abs_sq (T2.βstar k); unfold ratSq at heq h0
      rw [heq, h0] at hpos; exact Rat.lt_irrefl hpos
  have hbp0 : P.blockPen gF T2.βstar (T2.sStar gF) = 0 := by
    unfold UnifiedProb.blockPen; rw [hKind, hs0]
    have h0 : rangeSum (P.g0 gF) (P.g1 gF) (fun k => P.penCoord k (T2.βstar k)) = 0 := by
      rw [rangeSum_congr (h := fun _ => (0 : Rat)) (fun k h0 h1 => by
        rw [hβs0 k h0 h1]; unfold UnifiedProb.penCoord ratPosPart ratNegPart ratSq
        simp only [Rat.le_refl, ↓reduceIte, Rat.neg_zero, Rat.mul_zero, Rat.add_zero])]
      unfold rangeSum
      rw [finSum_congr (g := fun _ => (0 : Rat)) (fun _ => by split <;> rfl), finSum_zero]
    dsimp only; rw [h0, Rat.mul_zero, Rat.add_zero]
  have hlin0 : rangeSum (P.g0 gF) (P.g1 gF) (fun j => T2.βstar j * P.xtVec θ j) = 0 := by
    rw [rangeSum_congr (h := fun _ => (0 : Rat))
      (fun k h0 h1 => by rw [hβs0 k h0 h1, Rat.zero_mul])]
    unfold rangeSum
    rw [finSum_congr (g := fun _ => (0 : Rat)) (fun _ => by split <;> rfl), finSum_zero]
  have hδwv0 := (t2_pow2_bounds T2).2.2.2.2.2.2.2.2.1
  have hMwv0 := (t2_pow2_bounds T2).2.2.2.2.2.2.1
  have hMconj0 := (t2_pow2_bounds T2).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hρMin := T2.R.hρMinPos; have hδPos := T2.hsc.1
  let eTerm : Rat :=
    (4 * ratSq (2 * T2.δ_w_v + 8 * u64 * (T2.M_w_v + T2.R.M_lam + T2.R.M_w * T2.R.M_β / T2.δ_sc) +
      8 * eta64)) / T2.R.ρMin
  have hCoordUb : ∀ k : Fin P.p, P.g0 gF ≤ k.val → k.val < P.g1 gF →
      T2.toBwen.conjCoord k (P.xtVec θ k - u k) ≤ eTerm := fun k hk0 hk1 => by
    have h1 := t2_optConjCoord_le_softSq_div_two_rho T2 k (P.xtVec θ k - u k)
    have hbigNN : 0 ≤ 2 * T2.δ_w_v + 8 * u64 * (T2.M_w_v + T2.R.M_lam +
        T2.R.M_w * T2.R.M_β / T2.δ_sc) + 8 * eta64 :=
      r_an (r_an (r_mn (by decide) hδwv0)
        (r_mn (r_mn (by decide) r_u64_nn)
          (r_an (r_an hMwv0 T2.R.hMlam) (rat_div_nonneg (r_mn T2.R.hMw T2.R.hMβ) hδPos))))
        (r_mn (by decide) r_eta_nn)
    have hsq : ratSq (ratSoftAsym (P.lamPos k) (P.lamNeg k) (P.xtVec θ k - u k)) ≤
        ratSq (2 * T2.δ_w_v + 8 * u64 * (T2.M_w_v + T2.R.M_lam + T2.R.M_w * T2.R.M_β / T2.δ_sc) +
          8 * eta64) := by
      refine rat_sq_le_sq_of_abs_le ?_
      rw [r_abs_nn hbigNN]
      refine r_tr (hsoft k hk0 hk1) ?_
      have h48 := r_mr (r_mr (r_nle 4 8 rfl) r_u64_nn) (r_an hMwv0 T2.R.hMlam)
      have hB := r_mn (r_mn (by decide : (0 : Rat) ≤ 8) r_u64_nn)
        (rat_div_nonneg (r_mn T2.R.hMw T2.R.hMβ) hδPos)
      have hdist : 8 * u64 * (T2.M_w_v + T2.R.M_lam + T2.R.M_w * T2.R.M_β / T2.δ_sc) =
          8 * u64 * (T2.M_w_v + T2.R.M_lam) + 8 * u64 * (T2.R.M_w * T2.R.M_β / T2.δ_sc) :=
        Rat.mul_add _ _ _
      rw [hdist]
      exact r_add_le (r_al (r_tr h48 (r_le_add_r hB))) (r_mr (r_nle 4 8 rfl) r_eta_nn)
    have hsq4 : ratSq (ratSoftAsym (P.lamPos k) (P.lamNeg k) (P.xtVec θ k - u k)) ≤
        4 * ratSq (2 * T2.δ_w_v + 8 * u64 * (T2.M_w_v + T2.R.M_lam +
          T2.R.M_w * T2.R.M_β / T2.δ_sc) + 8 * eta64) :=
      r_tr hsq (by
        have h := r_mr (r_nle 1 4 rfl)
          (ratSq_nonneg (2 * T2.δ_w_v + 8 * u64 * (T2.M_w_v + T2.R.M_lam +
            T2.R.M_w * T2.R.M_β / T2.δ_sc) + 8 * eta64))
        rwa [Rat.one_mul] at h)
    have h2ρPos : 0 < 2 * P.rho k := r_mp (by decide) (T2.hρPos k)
    have hdiv1 := rat_div_le_div_of_nonneg_right hsq4 h2ρPos
    have hρLe2ρ : T2.R.ρMin ≤ 2 * P.rho k := by
      have h2 := r_mr (r_nle 1 2 rfl) (Rat.le_of_lt (T2.hρPos k)); rw [Rat.one_mul] at h2
      exact r_tr (T2.R.hrhoLo k) h2
    have hdiv2 := r_ml (rat_one_div_le_one_div hρMin hρLe2ρ)
      (r_mn (by decide : (0 : Rat) ≤ 4)
        (ratSq_nonneg (2 * T2.δ_w_v + 8 * u64 * (T2.M_w_v + T2.R.M_lam +
          T2.R.M_w * T2.R.M_β / T2.δ_sc) + 8 * eta64)))
    rw [Rat.div_def 1 (2 * P.rho k), Rat.one_mul, ← Rat.div_def _ (2 * P.rho k),
      Rat.div_def 1 T2.R.ρMin, Rat.one_mul, ← Rat.div_def _ T2.R.ρMin] at hdiv2
    exact r_tr h1 (r_tr hdiv1 hdiv2)
  have hg01 : P.g0 gF ≤ P.g1 gF := Nat.le_of_lt (P.hgPtrMono gF)
  have hg1p : P.g1 gF ≤ P.p := P.g1_le_p gF
  have hSumUb : rangeSum (P.g0 gF) (P.g1 gF) (fun k => T2.toBwen.conjCoord k (P.xtVec θ k - u k)) ≤
      ((P.g1 gF - P.g0 gF : Nat) : Rat) * eTerm := by
    rw [← rangeSum_const hg01 hg1p eTerm]; exact rangeSum_le hCoordUb
  have hEcoord : (T2.δ_conj_t2 + 16 * u64 * T2.M_conj_t2 + 4 * eta64) + eTerm ≤
      T2.E_coord_dual_fp := by
    unfold Tier2DualGapRegime.E_coord_dual_fp
    have hδcNN : 0 ≤ T2.δ_conj_t2 := by
      unfold Tier2DualGapRegime.δ_conj_t2 coordConjDeltaGen
      exact r_an (r_an (r_an (r_mn (r_mn (by decide) T2.R.hMβ) hδwv0)
        (r_mn (r_mn (by decide) r_u64_nn)
          (r_an (r_mn T2.R.hMβ (r_an hMwv0 T2.R.hMlam))
            (r_mn T2.R.hMρ (ratSq_nonneg T2.R.M_β)))))
        (r_mn (r_mn (by decide) (r_an (r_an T2.R.hMβ T2.R.hMρ) (by decide))) r_eta_nn))
        (r_mn (by decide) (Rat.le_of_lt (pow2Z_pos (-870))))
    have h1 : T2.δ_conj_t2 ≤ 2 * T2.δ_conj_t2 := by
      have h := r_mr (r_nle 1 2 rfl) hδcNN; rwa [Rat.one_mul] at h
    have h2 : 16 * u64 * T2.M_conj_t2 ≤ 32 * u64 * T2.M_conj_t2 := by
      have h := r_mr (r_nle 16 32 rfl) (r_mn r_u64_nn hMconj0)
      rwa [← Rat.mul_assoc, ← Rat.mul_assoc] at h
    have h3 : 4 * eta64 ≤ 64 * (T2.R.M_w + T2.R.M_β + 1) * eta64 := by
      have hM : (1 : Rat) ≤ T2.R.M_w + T2.R.M_β + 1 := r_le_add_l (r_an T2.R.hMw T2.R.hMβ)
      have hm := r_ml hM (by decide : (0 : Rat) ≤ 64); rw [Rat.mul_one] at hm
      exact r_mr (r_tr (r_nle 4 64 rfl) hm) r_eta_nn
    have hsum := r_add_le (r_add_le (r_add_le h1 h2) (Rat.le_refl (a := eTerm))) h3
    dsimp only [eTerm] at hsum ⊢
    rw [show T2.δ_conj_t2 + 16 * u64 * T2.M_conj_t2 + 4 * eta64 +
        4 * ratSq (2 * T2.δ_w_v + 8 * u64 * (T2.M_w_v + T2.R.M_lam +
          T2.R.M_w * T2.R.M_β / T2.δ_sc) + 8 * eta64) / T2.R.ρMin =
      T2.δ_conj_t2 + 16 * u64 * T2.M_conj_t2 +
        4 * ratSq (2 * T2.δ_w_v + 8 * u64 * (T2.M_w_v + T2.R.M_lam +
          T2.R.M_w * T2.R.M_β / T2.δ_sc) + 8 * eta64) / T2.R.ρMin + 4 * eta64 by ac_rfl]
    exact hsum
  have hCblkNN : 0 ≤ T2.C_blk_dual * rangeSum (P.g0 gF) (P.g1 gF) (fun j =>
      ratSq (β j - T2.βstar j)) := by
    refine r_mn ?_ (rangeSum_nonneg fun _ _ _ => ratSq_nonneg _)
    unfold Tier2DualGapRegime.C_blk_dual
    have hδSqPos : 0 < ratSq T2.δ_sc := r_mp hδPos hδPos
    exact r_an (r_an (rat_div_nonneg (r_mn Rat.natCast_nonneg T2.R.hMw) (by decide))
      (rat_div_nonneg T2.R.hMw hδPos))
      (rat_div_nonneg (r_an (r_mn (r_mn (r_mn (by decide) Rat.natCast_nonneg) Rat.natCast_nonneg)
        (ratSq_nonneg T2.R.M_w)) (rat_div_nonneg (r_mn (by decide) (ratSq_nonneg T2.R.M_w))
          hδSqPos)) hρMin)
  have hCglobNN : 0 ≤ T2.C_coord_global * (normSq (vecSub β T2.βstar) +
      normSq (vecSub θ (P.res β))) := by
    refine r_mn ?_ (r_an (normSq_nonneg _) (normSq_nonneg _))
    unfold Tier2DualGapRegime.C_coord_global
    exact rat_div_nonneg (r_mn (r_mn (r_mn (by decide) Rat.natCast_nonneg) (ratSq_nonneg _))
      (r_an (by decide) (r_mn (r_mn Rat.natCast_nonneg Rat.natCast_nonneg)
        (ratSq_nonneg T2.R.M_X)))) hρMin
  have hEblkNN : 0 ≤ T2.E_blk_dual_fp := by
    unfold Tier2DualGapRegime.E_blk_dual_fp
    have hMh10 := (t2_pow2_bounds T2).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have hwMinPos := T2.R.hwMinPos; have hδSqPos : 0 < ratSq T2.δ_sc := r_mp hδPos hδPos
    have hp1NN : 0 ≤ (P.p : Rat) + 1 := r_an Rat.natCast_nonneg (by decide)
    have h1 := r_mn (r_mn (r_mn (by decide : (0 : Rat) ≤ 64) hp1NN) r_u64_nn)
      (r_an (r_an hMh10 hMconj0) (by decide : (0 : Rat) ≤ 1))
    have h2 := rat_div_nonneg (r_mn (r_mn (r_mn (r_mn (r_mn (by decide : (0 : Rat) ≤ 4096)
      (Rat.natCast_nonneg (a := P.p))) (Rat.natCast_nonneg (a := P.p))) r_u64_nn) T2.R.hMw)
      (ratSq_nonneg ((P.p : Rat) * T2.R.M_β + 1))) hδPos
    have h3 := rat_div_nonneg (r_mn (r_mn (r_mn (r_mn (by decide : (0 : Rat) ≤ 64)
      (Rat.natCast_nonneg (a := P.p))) r_u64_nn) (ratSq_nonneg T2.R.M_w))
      (ratSq_nonneg ((P.p : Rat) * T2.R.M_β + 1))) hρMin
    have h4 := rat_div_nonneg (r_mn (r_mn (r_mn (by decide : (0 : Rat) ≤ 2097152) r_u64_nn)
      (ratSq_nonneg T2.R.M_w)) (ratSq_nonneg ((P.p : Rat) * T2.R.M_β + 1))) (r_mp hρMin hδSqPos)
    have h5 := rat_div_nonneg (r_mn (r_mn (r_mn (by decide : (0 : Rat) ≤ 65536) hp1NN)
      (r_an (r_an (r_an (ratSq_nonneg T2.R.M_w) T2.R.hMw) T2.R.hMβ) (by decide : (0 : Rat) ≤ 1)))
      r_eta_nn) (r_mp (r_mp hwMinPos hρMin) hδSqPos)
    have h6 := rat_div_nonneg (r_mn (r_mn (r_mn (by decide : (0 : Rat) ≤ 65536) hp1NN)
      (r_an (r_an T2.R.hMw T2.R.hMβ) (by decide : (0 : Rat) ≤ 1))) r_eta_nn)
      (r_mp hwMinPos hρMin)
    exact r_an (r_an (r_an (r_an (r_an h1 h2) h3) h4) h5) h6
  have hmul1 := r_ml (r_tr hEcoord (r_le_add_l hCglobNN))
    (Rat.natCast_nonneg (a := P.g1 gF - P.g0 gF))
  have hh2 := r_tr h2Ub (r_ar hSumUb)
  rw [← Rat.mul_add, Rat.add_comm eTerm] at hh2
  rw [hbp0, hlin0, Rat.zero_add, r_sub_zero]
  exact r_tr hh2 (r_tr hmul1 (r_tr (r_le_add_l hCblkNN) (r_le_add_r hEblkNN)))


#assert_std3 t2_sgl_inact_sm_step
#assert_std3 t2_sgl_inact_sm_norm_le_gw
#assert_std3 t2_sgl_inact_fused_gap

end

end LeanQbe.T.Examples.NumOpt.Proofs.DualGap.Tier2GroupSglInactMath
