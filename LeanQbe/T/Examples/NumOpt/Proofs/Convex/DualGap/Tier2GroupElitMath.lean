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
# `NumOpt.Proofs.DualGap.Tier2GroupElitMath`: Pure Arithmetic for Elitist Case 3
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.NumOpt.Proofs.DualGap.Tier2GroupElitMath

open LeanQbe.T.Examples.NumOpt.Spec
open LeanQbe.T.Examples.NumOpt.Proofs
open LeanQbe.T.Examples.NumOpt.Proofs.CheckerSpecs
open LeanQbe.T.Examples.NumOpt.Proofs.Checker.GroupConjHiCases
open LeanQbe.T.Examples.NumOpt.Proofs.Solver.Tier2RateHelpers
open LeanQbe.T.Examples.NumOpt.Proofs.DualGap.Specs
open LeanQbe.T.Examples.NumOpt.Proofs.DualGap.DualHalfCoordComp
open LeanQbe.T.Examples.NumOpt.Proofs.DualGap.Iv64ScalarComp
open LeanQbe.T.Examples.NumOpt.Proofs.DualGap.Tier2Specs
open LeanQbe.T.Examples.NumOpt.Proofs.DualGap.Tier2Math
open LeanQbe.T.Examples.NumOpt.Proofs.DualGap.Tier2PrimalComp
open LeanQbe.T.Examples.NumOpt.Proofs.DualGap.Tier2GroupCommon
open Float.Model

/-! ## 0. Private Pure-Kernel `Rat` & `pow2Z` Micro-Kit -/

private local instance : Std.Associative (α := Rat) (· + ·) := ⟨Rat.add_assoc⟩
private local instance : Std.Commutative (α := Rat) (· + ·) := ⟨Rat.add_comm⟩
private local instance : Std.Associative (α := Rat) (· * ·) := ⟨Rat.mul_assoc⟩
private local instance : Std.Commutative (α := Rat) (· * ·) := ⟨Rat.mul_comm⟩
private theorem r_mn {a b : Rat} (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ a * b := Rat.mul_nonneg ha hb
private theorem r_mp {a b : Rat} (ha : 0 < a) (hb : 0 < b) : 0 < a * b := rat_mul_pos ha hb
private theorem r_an {a b : Rat} (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ a + b := Rat.add_nonneg ha hb
private theorem r_tr {a b c : Rat} (h1 : a ≤ b) (h2 : b ≤ c) : a ≤ c := Rat.le_trans h1 h2
private theorem r_nn {n : Nat} : (0 : Rat) ≤ (n : Rat) := Rat.natCast_nonneg
private theorem r_n0 (n : Nat) : (0 : Rat) ≤ OfNat.ofNat n := @r_nn n
private theorem r_ml {a b c : Rat} (h : a ≤ b) (hc : 0 ≤ c) : c * a ≤ c * b :=
  Rat.mul_le_mul_of_nonneg_left h hc
private theorem r_mr {a b c : Rat} (h : a ≤ b) (hc : 0 ≤ c) : a * c ≤ b * c :=
  Rat.mul_le_mul_of_nonneg_right h hc
private theorem r_al {a b c : Rat} (h : a ≤ b) : c + a ≤ c + b := Rat.add_le_add_left.mpr h
private theorem r_ar {a b c : Rat} (h : a ≤ b) : a + c ≤ b + c := Rat.add_le_add_right.mpr h
private theorem r_add_le {a b c d : Rat} (h1 : a ≤ b) (h2 : c ≤ d) : a + c ≤ b + d :=
  r_tr (r_ar h1) (r_al h2)
private theorem r_add3_le {a1 b1 a2 b2 a3 b3 : Rat} (h1 : a1 ≤ b1) (h2 : a2 ≤ b2) (h3 : a3 ≤ b3) :
    a1 + a2 + a3 ≤ b1 + b2 + b3 := r_add_le (r_add_le h1 h2) h3
private theorem r_le_add_r {a b : Rat} (hb : 0 ≤ b) : a ≤ a + b := by
  have := Rat.add_le_add_left (c := a).mpr hb; rwa [Rat.add_zero] at this
private theorem r_le_add_l {a b : Rat} (ha : 0 ≤ a) : b ≤ a + b := by
  have := Rat.add_le_add_right (c := b).mpr ha; rwa [Rat.zero_add] at this
private theorem r_lt_le {a b c : Rat} (h1 : a < b) (h2 : b ≤ c) : a < c :=
  Rat.not_le.mp fun h => Rat.not_le.mpr h1 (r_tr h2 h)
private theorem r_le_lt {a b c : Rat} (h1 : a ≤ b) (h2 : b < c) : a < c :=
  Rat.not_le.mp fun h => Rat.not_le.mpr h2 (r_tr h h1)
private theorem r_lt_of_not_le {a b : Rat} (h : ¬a ≤ b) : b < a := Rat.not_le.mp h
private theorem r_le_of_not_lt {a b : Rat} (h : ¬a < b) : b ≤ a := Rat.not_lt.mp h
private theorem r_ne_of_pos {a : Rat} (h : 0 < a) : a ≠ 0 := Rat.ne_of_gt h
private theorem r_le_of_eq {a b : Rat} (h : a = b) : a ≤ b := h ▸ Rat.le_refl
private theorem r_u64_nn : 0 ≤ u64 := Rat.le_of_lt u64_pos
private theorem r_eta_nn : 0 ≤ eta64 := Rat.le_of_lt eta64_pos
private theorem r_scale_le {c x : Rat} (hc : c ≤ 1) (hx : 0 ≤ x) : c * x ≤ x := by
  have := r_mr hc hx; rwa [Rat.one_mul] at this
private theorem r_le_scale {c x : Rat} (hc : 1 ≤ c) (hx : 0 ≤ x) : x ≤ c * x := by
  have := r_mr hc hx; rwa [Rat.one_mul] at this
private theorem r_one_add_mul (c x : Rat) : x + c * x = (1 + c) * x := by
  rw [Rat.add_mul, Rat.one_mul]
private theorem r_sub_eq (a b : Rat) : a - b = a + -b := Rat.sub_eq_add_neg a b
private theorem r_neg_le_neg {a b : Rat} (h : a ≤ b) : -b ≤ -a := by
  have h1 := r_al (c := -a) (r_ar (c := -b) h)
  rwa [← Rat.add_assoc (-a) a (-b), Rat.neg_add_cancel, Rat.zero_add,
    Rat.add_comm (-a) (b + -b), Rat.add_neg_cancel, Rat.zero_add] at h1
private theorem r_sub_le_iff {a b c : Rat} : a - b ≤ c ↔ a ≤ c + b := by
  constructor
  · intro h; have h1 := r_ar (c := b) h
    rwa [Rat.sub_eq_add_neg, Rat.add_assoc, Rat.neg_add_cancel, Rat.add_zero] at h1
  · intro h; have h1 := r_ar (c := -b) h
    rwa [Rat.add_assoc, Rat.add_neg_cancel, Rat.add_zero, ← Rat.sub_eq_add_neg] at h1
private theorem r_le_sub_iff {a b c : Rat} : a ≤ b - c ↔ a + c ≤ b := by
  constructor
  · intro h; have h1 := r_ar (c := c) h
    rwa [Rat.sub_eq_add_neg, Rat.add_assoc, Rat.neg_add_cancel, Rat.add_zero] at h1
  · intro h; have h1 := r_ar (c := -c) h
    rwa [Rat.add_assoc, Rat.add_neg_cancel, Rat.add_zero, ← Rat.sub_eq_add_neg] at h1
private theorem r_sub_lt_iff {a b c : Rat} : a - b < c ↔ a < c + b := by
  rw [← Rat.not_le, ← Rat.not_le]; exact not_congr r_le_sub_iff
private theorem r_lt_sub_iff {a b c : Rat} : a < b - c ↔ a + c < b := by
  rw [← Rat.not_le, ← Rat.not_le]; exact not_congr r_sub_le_iff
private theorem r_sub_le_sub {a b c d : Rat} (h1 : a ≤ b) (h2 : d ≤ c) : a - c ≤ b - d := by
  rw [Rat.sub_eq_add_neg, Rat.sub_eq_add_neg]; exact r_add_le h1 (r_neg_le_neg h2)
private theorem r_sub_add (a b c : Rat) : (a - b) + (b - c) = a - c := by
  rw [Rat.sub_eq_add_neg, Rat.sub_eq_add_neg, Rat.sub_eq_add_neg,
    show a + -b + (b + -c) = a + (-b + b) + -c by ac_rfl, Rat.neg_add_cancel, Rat.add_zero]
private theorem r_mul_sub (a b c : Rat) : a * (b - c) = a * b - a * c := by
  rw [Rat.sub_eq_add_neg, Rat.mul_add, Rat.mul_neg, Rat.sub_eq_add_neg]
private theorem r_sub_mul (a b c : Rat) : (a - b) * c = a * c - b * c := by
  rw [Rat.mul_comm (a - b), r_mul_sub, Rat.mul_comm c, Rat.mul_comm c]
private theorem r_add_div (a b c : Rat) : (a + b) / c = a / c + b / c := by
  rw [Rat.div_def, Rat.div_def, Rat.div_def, Rat.add_mul]
private theorem r_mul_div (a b c : Rat) : a * (b / c) = (a * b) / c := by
  rw [Rat.div_def, Rat.div_def, Rat.mul_assoc]
private theorem r_div_mul (a b c : Rat) : (a / b) * c = (a * c) / b := by
  rw [Rat.div_def, Rat.div_def]; ac_rfl
private theorem r_div_anti {x d1 d2 : Rat} (hd1 : 0 < d1) (hd : d1 ≤ d2) (hx : 0 ≤ x) :
    x / d2 ≤ x / d1 := by
  have h1 := r_ml (rat_one_div_le_one_div hd1 hd) hx
  rwa [r_mul_div, r_mul_div, Rat.mul_one] at h1
private theorem r_inv_mul {a b : Rat} (ha : a ≠ 0) (hb : b ≠ 0) : (a * b)⁻¹ = a⁻¹ * b⁻¹ := by
  have hab : a * b ≠ 0 := by
    intro h; have := congrArg (a⁻¹ * ·) h
    rw [← Rat.mul_assoc, Rat.inv_mul_cancel a ha, Rat.one_mul, Rat.mul_zero] at this
    exact hb this
  have hm : (a * b) * (a⁻¹ * b⁻¹) = 1 := by
    rw [show a * b * (a⁻¹ * b⁻¹) = (a * a⁻¹) * (b * b⁻¹) by ac_rfl,
      Rat.mul_inv_cancel a ha, Rat.mul_inv_cancel b hb, Rat.mul_one]
  have h2 := congrArg ((a * b)⁻¹ * ·) hm
  rw [← Rat.mul_assoc, Rat.inv_mul_cancel (a * b) hab, Rat.one_mul, Rat.mul_one] at h2
  exact h2.symm
private theorem r_div_le {x y d : Rat} (h : x ≤ y) (hd : 0 < d) : x / d ≤ y / d :=
  rat_div_le_div_of_nonneg_right h hd
private theorem r_div_nn {x d : Rat} (hx : 0 ≤ x) (hd : 0 < d) : 0 ≤ x / d :=
  rat_div_nonneg hx hd
private theorem r_abs_tri_sub (a b c : Rat) : (a - c).abs ≤ (a - b).abs + (b - c).abs := by
  rw [← r_sub_add a b c]; exact rat_abs_add_le _ _
private theorem r_abs_diff_le (a b : Rat) : (a.abs - b.abs).abs ≤ (a - b).abs := by
  have h1 : a.abs ≤ (a - b).abs + b.abs := by
    have := rat_abs_add_le (a - b) b
    rwa [show (a - b) + b = a by
      rw [Rat.sub_eq_add_neg, Rat.add_assoc, Rat.neg_add_cancel, Rat.add_zero]] at this
  have h2 : b.abs ≤ (a - b).abs + a.abs := by
    have := rat_abs_add_le (b - a) a
    rw [show (b - a) + a = b by
      rw [Rat.sub_eq_add_neg, Rat.add_assoc, Rat.neg_add_cancel, Rat.add_zero]] at this
    rwa [show b - a = -(a - b) by
      rw [Rat.sub_eq_add_neg, Rat.sub_eq_add_neg, Rat.neg_add, Rat.neg_neg, Rat.add_comm],
      rat_abs_neg] at this
  rw [rat_abs_le_iff]; refine ⟨?_, r_sub_le_iff.mpr h1⟩
  rw [r_le_sub_iff]
  have h3 := r_ar (c := -(a - b).abs) h2
  rwa [Rat.add_comm (a - b).abs a.abs, Rat.add_assoc, Rat.add_neg_cancel, Rat.add_zero,
    Rat.add_comm] at h3
private theorem r_abs_of_neg {a : Rat} (h : a < 0) : a.abs = -a := by
  rw [rat_abs_eq, ite_eq_right (Rat.not_le.mpr h)]
private theorem r_sq_mul (a b : Rat) : ratSq (a * b) = ratSq a * ratSq b := by
  unfold ratSq; ac_rfl
private theorem r_sq_add_le (a b : Rat) : ratSq (a + b) ≤ 2 * ratSq a + 2 * ratSq b := by
  have h0 := ratSq_nonneg (a - b)
  have h2m : ∀ x : Rat, 2 * x = x + x := fun x => by
    have h11 : (1 : Rat) + 1 = 2 := by
      change ((1 : Nat) : Rat) + ((1 : Nat) : Rat) = ((2 : Nat) : Rat)
      rw [← Rat.natCast_add]
    rw [← h11, Rat.add_mul, Rat.one_mul]
  have heq : 2 * ratSq a + 2 * ratSq b = ratSq (a + b) + ratSq (a - b) := by
    unfold ratSq
    rw [Rat.add_mul a b, Rat.mul_add a, Rat.mul_add b, r_sub_mul a b, r_mul_sub a, r_mul_sub b,
      Rat.sub_eq_add_neg, Rat.sub_eq_add_neg, Rat.sub_eq_add_neg, Rat.neg_add, Rat.neg_neg,
      show a * a + a * b + (b * a + b * b) + (a * a + -(a * b) + (-(b * a) + b * b)) =
        (a * a + a * a) + (b * b + b * b) + ((a * b + -(a * b)) + (b * a + -(b * a))) by ac_rfl,
      Rat.add_neg_cancel, Rat.add_neg_cancel, Rat.add_zero, Rat.add_zero, h2m, h2m]
  rw [heq]; exact r_le_add_r h0
private theorem r_nat_pos {n : Nat} (h : Nat.ble 1 n = true) : (0 : Rat) < (n : Rat) :=
  Rat.natCast_pos.mpr (Nat.le_of_ble_eq_true h)
private theorem r_nat_ne {n : Nat} (h : Nat.ble 1 n = true) : ((n : Nat) : Rat) ≠ 0 :=
  r_ne_of_pos (r_nat_pos h)
private theorem r_nadd (a b c : Nat) (h : (a + b == c) = true) :
    OfNat.ofNat (α := Rat) a + OfNat.ofNat b = OfNat.ofNat c := by
  change (a : Rat) + (b : Rat) = (c : Rat); rw [← Rat.natCast_add, beq_iff_eq.mp h]
private theorem r_nmul (a b c : Nat) (h : (a * b == c) = true) :
    OfNat.ofNat (α := Rat) a * OfNat.ofNat b = OfNat.ofNat c := by
  change (a : Rat) * (b : Rat) = (c : Rat); rw [← Rat.natCast_mul, beq_iff_eq.mp h]
private theorem r_nle (a b : Nat) (h : Nat.ble a b = true) :
    OfNat.ofNat (α := Rat) a ≤ OfNat.ofNat b :=
  Rat.natCast_le_natCast.mpr (Nat.le_of_ble_eq_true h)
private theorem r_nlt (a b : Nat) (h : Nat.ble (a + 1) b = true) :
    OfNat.ofNat (α := Rat) a < OfNat.ofNat b :=
  Rat.natCast_lt_natCast.mpr (Nat.le_of_ble_eq_true h)
private theorem r_qnn (a b : Nat) (hb : Nat.ble 1 b = true) :
    (0 : Rat) ≤ OfNat.ofNat a / OfNat.ofNat b := rat_div_nonneg (@r_nn a) (r_nat_pos hb)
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
private theorem r_nmul_q (c a b d : Nat) (h : (Nat.ble 1 b && (a * c == d * b)) = true) :
    OfNat.ofNat (α := Rat) c * (OfNat.ofNat a / OfNat.ofNat b) = OfNat.ofNat d := by
  rw [Rat.mul_comm]; exact r_qmul_n a b c d h
private theorem r_nadd_q (c a b e : Nat) (h : (Nat.ble 1 b && (c * b + a == e)) = true) :
    OfNat.ofNat (α := Rat) c + OfNat.ofNat a / OfNat.ofNat b = OfNat.ofNat e / OfNat.ofNat b := by
  have ⟨hb, heq⟩ := Bool.and_eq_true_iff.mp h
  change (c : Rat) + (a : Rat) / (b : Rat) = (e : Rat) / (b : Rat)
  have hc : (c : Rat) = ((c * b : Nat) : Rat) / (b : Rat) :=
    (r_qeq_n (c * b) b c (Bool.and_eq_true_iff.mpr ⟨hb, beq_iff_eq.mpr rfl⟩)).symm
  rw [hc, Rat.div_def, Rat.div_def, Rat.div_def, ← Rat.add_mul, ← Rat.natCast_add,
    beq_iff_eq.mp heq]
private theorem r_two_mul (a : Rat) : 2 * a = a + a := by
  rw [← r_nadd 1 1 2 rfl, Rat.add_mul, Rat.one_mul]
private theorem r_div2_nn {a : Rat} (h : 0 ≤ a) : 0 ≤ a / 2 := rat_div_nonneg h (r_nlt 0 2 rfl)
private theorem r_div2_le {a b : Rat} (h : a ≤ b) : a / 2 ≤ b / 2 :=
  r_div_le h (r_nlt 0 2 rfl)
private theorem r_half_mul_eq (a : Rat) : (1 / 2) * a = a / 2 := by
  rw [Rat.div_def, Rat.div_def, Rat.one_mul, Rat.mul_comm]
private theorem p2_le {a b : Int} (h : decide (a ≤ b) = true) : pow2Z a ≤ pow2Z b :=
  pow2Z_le_of_le (of_decide_eq_true h)
private theorem p2_one_le {b : Int} (h : decide (0 ≤ b) = true) : (1 : Rat) ≤ pow2Z b :=
  pow2Z_zero ▸ p2_le h
private theorem p2_le_one {a : Int} (h : decide (a ≤ 0) = true) : pow2Z a ≤ 1 :=
  pow2Z_zero ▸ p2_le h
private theorem p2_mul_le {x y : Rat} {a b c : Int} (hx0 : 0 ≤ x) (hy0 : 0 ≤ y)
    (hx : x ≤ pow2Z a) (hy : y ≤ pow2Z b) (hc : decide (a + b ≤ c) = true) : x * y ≤ pow2Z c :=
  r_tr (pow2Z_add a b ▸ rat_mul_le_mul_nn hx0 hy0 hx hy) (p2_le hc)
private theorem p2_sum_le {x y : Rat} {a b k c : Int} (hx : x ≤ pow2Z a) (hy : y ≤ pow2Z b)
    (ha : decide (a ≤ k) = true) (hb : decide (b ≤ k) = true) (hc : decide (k + 1 ≤ c) = true) :
    x + y ≤ pow2Z c := by
  have h3 : pow2Z k + pow2Z k = pow2Z (k + 1) := by rw [pow2Z_add_one, r_two_mul]
  exact r_tr (h3 ▸ r_add_le (r_tr hx (p2_le ha)) (r_tr hy (p2_le hb))) (p2_le hc)
private theorem p2_sum1 {x y : Rat} {a b : Int} (k : Int) (hx : x ≤ pow2Z a) (hy : y ≤ pow2Z b)
    (ha : decide (a ≤ k) = true) (hb : decide (b ≤ k) = true) : x + y ≤ pow2Z (k + 1) :=
  p2_sum_le (k := k) hx hy ha hb (decide_eq_true (Int.le_refl _))
private theorem p2_nat_mul_le (c k : Nat) (a b : Int)
    (hck : Nat.ble c (2 ^ k) = true) (hab : decide ((k : Int) + a ≤ b) = true) :
    OfNat.ofNat (α := Rat) c * pow2Z a ≤ pow2Z b := by
  have hc : (c : Rat) ≤ pow2Z (k : Int) := by
    rw [pow2Z_nat_eq k]; exact Rat.natCast_le_natCast.mpr (Nat.le_of_ble_eq_true hck)
  exact p2_mul_le r_nn (Rat.le_of_lt (pow2Z_pos a)) hc Rat.le_refl hab
private theorem p2_le_inv_p2 (a : Int) (k : Nat) (h : decide (a + (k : Int) ≤ 0) = true) :
    pow2Z a ≤ 1 / ((2 ^ k : Nat) : Rat) := by
  have hk : (0 : Rat) < ((2 ^ k : Nat) : Rat) :=
    Rat.natCast_pos.mpr (Nat.pow_pos Nat.two_pos)
  rw [rat_le_div_iff hk, ← pow2Z_nat_eq k, ← pow2Z_add]; exact p2_le_one h
private theorem p2_le_frac (a : Int) (k num den : Nat)
    (h1 : decide (a + (k : Int) ≤ 0) = true)
    (h2 : (Nat.ble 1 den && Nat.ble den (num * 2 ^ k)) = true) :
    pow2Z a ≤ OfNat.ofNat (α := Rat) num / OfNat.ofNat den := by
  have ⟨hd, hle⟩ := Bool.and_eq_true_iff.mp h2
  refine r_tr (p2_le_inv_p2 a k h1) ?_
  change (1 : Rat) / ((2 ^ k : Nat) : Rat) ≤ (num : Rat) / (den : Rat)
  rw [rat_div_le_iff (Rat.natCast_pos.mpr (Nat.pow_pos Nat.two_pos)),
    show (num : Rat) / (den : Rat) * ((2 ^ k : Nat) : Rat) =
      ((num : Rat) * ((2 ^ k : Nat) : Rat)) / (den : Rat) by
        rw [Rat.div_def, Rat.div_def]; ac_rfl,
    rat_le_div_iff (r_nat_pos hd), Rat.one_mul, ← Rat.natCast_mul]
  exact Rat.natCast_le_natCast.mpr (Nat.le_of_ble_eq_true hle)
private theorem p2_inv_le {x : Rat} {a b : Int} (hx : pow2Z a ≤ x)
    (hb : decide (-a ≤ b) = true) : 1 / x ≤ pow2Z b := by
  have h1 := rat_one_div_le_one_div (pow2Z_pos a) hx
  rw [← pow2Z_neg] at h1; exact r_tr h1 (p2_le hb)
private theorem r_dim_u64 {d : Nat} (hd : d ≤ bwenMaxDim) : (d : Rat) * u64 ≤ pow2Z (-33) :=
  p2_mul_le r_nn r_u64_nn (dim_le_pow2Z20_z hd) u64_le_pow2Z_z rfl
private theorem r_dim_eta {d : Nat} (hd : d ≤ bwenMaxDim) : (d : Rat) * eta64 ≤ pow2Z (-1055) :=
  p2_mul_le r_nn r_eta_nn (dim_le_pow2Z20_z hd) eta64_le_pow2Z_z rfl
private theorem r_one_sub_q (a b c : Nat) (h : (Nat.ble 1 b && (a + c == b)) = true) :
    (1 : Rat) - OfNat.ofNat (α := Rat) a / OfNat.ofNat b = OfNat.ofNat c / OfNat.ofNat b := by
  have ⟨hb, heq⟩ := Bool.and_eq_true_iff.mp h
  change (1 : Rat) - (a : Rat) / (b : Rat) = (c : Rat) / (b : Rat)
  have hsum : (c : Rat) / (b : Rat) + (a : Rat) / (b : Rat) = 1 := by
    rw [← r_add_div, ← Rat.natCast_add, Nat.add_comm, beq_iff_eq.mp heq,
      Rat.div_def, Rat.mul_inv_cancel _ (r_nat_ne hb)]
  rw [← hsum, Rat.sub_eq_add_neg, Rat.add_assoc, Rat.add_neg_cancel, Rat.add_zero]
private theorem r_nearest_nn {s : Rat} {r : BitVec 64} (hs : 0 ≤ s)
    (hnear : IsNearestF64 s r) : 0 ≤ f64ValRat r := by
  by_cases hlt : f64ValRat r < 0
  · exfalso
    have h0 := hnear.2 0#64 f64IsFinite_zero
    rw [f64ValRat_zero, show (0 : Rat) - s = -s by rw [Rat.sub_eq_add_neg, Rat.zero_add],
      rat_abs_neg, rat_abs_of_nn hs] at h0
    have hneg : f64ValRat r - s < 0 := r_sub_lt_iff.mpr (by rw [Rat.zero_add]; exact r_lt_le hlt hs)
    rw [r_abs_of_neg hneg, show -(f64ValRat r - s) = s + -f64ValRat r by
      rw [Rat.sub_eq_add_neg, Rat.neg_add, Rat.neg_neg, Rat.add_comm]] at h0
    have hle : -f64ValRat r ≤ 0 := by
      have h1 := r_al (c := -s) h0
      rwa [← Rat.add_assoc (-s) s, Rat.neg_add_cancel, Rat.zero_add] at h1
    have hge : 0 ≤ f64ValRat r := by
      have h1 := r_neg_le_neg hle; rwa [Rat.neg_zero, Rat.neg_neg] at h1
    exact Rat.not_le.mpr hlt hge
  · exact r_le_of_not_lt hlt
private theorem r_L1_ub {P : UnifiedProb} (T2 : Tier2DualGapRegime P) {β : RVec P.p}
    (hBox : P.BoxFeas β) (g0 g1 : Nat) :
    rangeSum g0 g1 (fun c => (β c).abs) ≤ (P.p : Rat) * T2.R.M_β := by
  unfold rangeSum
  have h1 : finSum (fun c : Fin P.p => if g0 ≤ c.val ∧ c.val < g1 then (β c).abs else 0) ≤
      finSum (fun _ : Fin P.p => T2.R.M_β) :=
    finSum_le fun c => by
      by_cases hc : g0 ≤ c.val ∧ c.val < g1
      · rw [ite_eq_left hc]; exact (t2_pen_coord_bd T2 hBox c).1
      · rw [ite_eq_right hc]; exact T2.R.hMβ
  rwa [finSum_const] at h1
private theorem r_cap_sq_le_Mh1 {P : UnifiedProb} (T2 : Tier2DualGapRegime P) (gF : Fin P.effNg)
    (hKindEl : P.gKind gF = .elitist) (hgwPos : 0 < P.gWeight gF) {x : Rat}
    (hx0 : 0 ≤ x) (hxMu : x ≤ T2.M_u) :
    ratSq x / (2 * P.gWeight gF) ≤ T2.M_h1 := by
  unfold Tier2DualGapRegime.M_h1
  have hMu0 := (t2_pow2_bounds T2).2.2.2.2.1
  have hsq : ratSq x ≤ ratSq T2.M_u :=
    rat_sq_le_sq_of_abs_le (by rw [rat_abs_of_nn hx0, rat_abs_of_nn hMu0]; exact hxMu)
  exact r_tr (r_div_le hsq (r_mp (r_nlt 0 2 rfl) hgwPos))
    (r_div_anti (r_mp (r_nlt 0 2 rfl) T2.R.hwMinPos)
      (r_ml (T2.hElitGwLo gF hKindEl hgwPos) (r_n0 2)) (ratSq_nonneg _))

/-! ## 1. Pure Arithmetic Helpers for Loop 3a, Loop 3b, & Elitist Block Exit -/

public theorem t2_elit_sg_step {P : UnifiedProb} (T2 : Tier2DualGapRegime P)
    {β : RVec P.p} (hBox : P.BoxFeas β) {g0 j : Nat} (hg0 : g0 ≤ j) (hj : j < P.p)
    {sg bj : BitVec 64} (hsgF : f64IsFinite sg = true) (hsgNN : 0 ≤ f64ValRat sg)
    (hbjF : f64IsFinite bj = true) (hbjV : f64ValRat bj = β ⟨j, hj⟩)
    (hsgErr : (f64ValRat sg - rangeSum g0 j (fun c => (β c).abs)).abs ≤
      2 * ((j - g0 : Nat) : Rat) * (u64 * ((P.p : Rat) * T2.R.M_β) + eta64)) :
    let abj := bj &&& 0x7FFFFFFFFFFFFFFF#64
    f64IsFinite (f64Add sg abj) = true ∧
    0 ≤ f64ValRat (f64Add sg abj) ∧
    (f64ValRat (f64Add sg abj) - rangeSum g0 (j + 1) (fun c => (β c).abs)).abs ≤
      2 * ((j + 1 - g0 : Nat) : Rat) * (u64 * ((P.p : Rat) * T2.R.M_β) + eta64) := by
  intro abj
  have hp20 : (P.p : Rat) ≤ pow2Z 20 := dim_le_pow2Z20_z P.hp.2
  let pb := (P.p : Rat) * T2.R.M_β
  have hpbNN : 0 ≤ pb := r_mn r_nn T2.R.hMβ
  have hpb120 : pb ≤ pow2Z 120 := p2_mul_le r_nn T2.R.hMβ hp20 T2.R.hNoOverflow.2.2.1 rfl
  have habjF : f64IsFinite abj = true := f64IsFinite_abs_word hbjF
  have habjV : f64ValRat abj = (β ⟨j, hj⟩).abs := by dsimp only [abj]; rw [f64ValRat_abs_word, hbjV]
  have hstepEq := rangeSum_step hg0 hj (fun c => (β c).abs)
  have hrgUb : rangeSum g0 (j + 1) (fun c => (β c).abs) ≤ pb := r_L1_ub T2 hBox g0 (j + 1)
  have h2pu : 2 * (P.p : Rat) * u64 ≤ 1 / 2 := by
    rw [Rat.mul_assoc 2]
    exact r_tr (r_ml (r_dim_u64 P.hp.2) r_nn)
      (r_tr (p2_nat_mul_le 2 1 (-33) (-32) rfl rfl) (p2_le_frac (-32) 12 1 2 rfl rfl))
  have h2pe : 2 * (P.p : Rat) * eta64 ≤ 1 / 2 := by
    rw [Rat.mul_assoc 2]
    exact r_tr (r_ml (r_dim_eta P.hp.2) r_nn)
      (r_tr (p2_nat_mul_le 2 1 (-1055) (-1054) rfl rfl) (p2_le_frac (-1054) 12 1 2 rfl rfl))
  have hjLeP : ((j - g0 : Nat) : Rat) ≤ (P.p : Rat) :=
    Rat.natCast_le_natCast.mpr (Nat.le_trans (Nat.sub_le j g0) (Nat.le_of_lt hj))
  have hsumNN : 0 ≤ f64ValRat sg + f64ValRat abj := by
    rw [habjV]; exact r_an hsgNN (rat_abs_nonneg _)
  have hsumUb' : f64ValRat sg + f64ValRat abj ≤ (3 / 2) * pb + 2 * (P.p : Rat) * eta64 := by
    rw [habjV]
    have hsgLe := r_sub_le_iff.mp (rat_abs_le_iff.mp hsgErr).2
    have h1 := r_tr (r_ar (c := (β ⟨j, hj⟩).abs) hsgLe) (by
      rw [show 2 * ((j - g0 : Nat) : Rat) * (u64 * pb + eta64) +
            rangeSum g0 j (fun c => (β c).abs) + (β ⟨j, hj⟩).abs =
          rangeSum g0 (j + 1) (fun c => (β c).abs) +
            2 * ((j - g0 : Nat) : Rat) * (u64 * pb + eta64) by rw [hstepEq]; ac_rfl]
      exact r_add_le hrgUb
        (r_mr (r_ml hjLeP (r_n0 2)) (r_an (r_mn r_u64_nn hpbNN) r_eta_nn)))
    rw [Rat.mul_add (2 * (P.p : Rat)), ← Rat.add_assoc,
      show 2 * (P.p : Rat) * (u64 * pb) = (2 * (P.p : Rat) * u64) * pb by ac_rfl] at h1
    refine r_tr h1 (r_ar ?_)
    have h2 := r_al (c := pb) (r_mr h2pu hpbNN)
    rwa [r_one_add_mul (1 / 2 : Rat) pb, r_nadd_q 1 1 2 3 rfl] at h2
  have hsumUb : f64ValRat sg + f64ValRat abj ≤ (3 / 2) * pb + 1 / 2 :=
    r_tr hsumUb' (r_al h2pe)
  have h950 : (f64ValRat sg + f64ValRat abj).abs ≤ pow2Z 950 := by
    rw [rat_abs_of_nn hsumNN]
    have hA : (3 / 2) * pb ≤ pow2Z 121 :=
      r_tr (r_mr (r_qle_n 3 2 2 rfl) hpbNN)
        (r_tr (r_ml hpb120 (r_n0 2)) (p2_nat_mul_le 2 1 120 121 rfl rfl))
    have hB : (1 / 2 : Rat) ≤ pow2Z 121 := r_tr (r_qle_n 1 2 1 rfl) (p2_one_le rfl)
    exact r_tr hsumUb (p2_sum_le (k := 121) hA hB rfl rfl rfl)
  obtain ⟨_, hno⟩ := fadd_nearestOrOverflow hsgF habjF
  have hf' : f64IsFinite (f64Add sg abj) = true :=
    f64IsFinite_of_nearestOrOverflow_lt hno (pow2Z_le_lt_maxFinP_1000 h950 (of_decide_eq_true rfl))
  have herr := fadd_mixedRnErr hsgF habjF hf'
  have hnn' : 0 ≤ f64ValRat (f64Add sg abj) :=
    r_nearest_nn hsumNN (fadd_isNearestF64 hsgF habjF hf')
  have hsub : ((j + 1 - g0 : Nat) : Rat) = ((j - g0 : Nat) : Rat) + 1 := by
    rw [Nat.succ_sub hg0, Nat.succ_eq_add_one, Rat.natCast_add]; rfl
  have huSum : u64 * (f64ValRat sg + f64ValRat abj).abs ≤ 2 * u64 * pb + eta64 := by
    rw [rat_abs_of_nn hsumNN]
    have hm' := r_ml hsumUb' r_u64_nn
    rw [Rat.mul_add u64 ((3 / 2) * pb)] at hm'
    have hA : u64 * ((3 / 2) * pb) ≤ 2 * u64 * pb := by
      rw [show u64 * ((3 / 2) * pb) = (3 / 2) * (u64 * pb) by ac_rfl, Rat.mul_assoc 2]
      exact r_mr (r_qle_n 3 2 2 rfl) (r_mn r_u64_nn hpbNN)
    have hB : u64 * (2 * (P.p : Rat) * eta64) ≤ eta64 := by
      rw [show u64 * (2 * (P.p : Rat) * eta64) = (2 * (P.p : Rat) * u64) * eta64 by ac_rfl]
      exact r_scale_le (r_tr h2pu (r_qle_n 1 2 1 rfl)) r_eta_nn
    exact r_tr hm' (r_add_le hA hB)
  have htri := r_abs_tri_sub (f64ValRat (f64Add sg abj)) (f64ValRat sg + f64ValRat abj)
    (rangeSum g0 (j + 1) (fun c => (β c).abs))
  have hdiffEq : f64ValRat sg + f64ValRat abj - rangeSum g0 (j + 1) (fun c => (β c).abs) =
      f64ValRat sg - rangeSum g0 j (fun c => (β c).abs) := by
    rw [hstepEq, habjV, Rat.sub_eq_add_neg, Rat.sub_eq_add_neg, Rat.neg_add,
      show f64ValRat sg + (β ⟨j, hj⟩).abs + (-rangeSum g0 j (fun c => (β c).abs) +
        -(β ⟨j, hj⟩).abs) =
        f64ValRat sg + -rangeSum g0 j (fun c => (β c).abs) +
          ((β ⟨j, hj⟩).abs + -(β ⟨j, hj⟩).abs) by ac_rfl,
      Rat.add_neg_cancel, Rat.add_zero]
  rw [hdiffEq] at htri
  unfold MixedRnErr at herr
  refine ⟨hf', hnn', ?_⟩
  rw [hsub]
  have h1 := r_tr htri (r_add_le (r_tr herr (r_ar huSum)) hsgErr)
  rwa [show 2 * u64 * pb + eta64 + eta64 + 2 * ((j - g0 : Nat) : Rat) * (u64 * pb + eta64) =
    2 * (((j - g0 : Nat) : Rat) + 1) * (u64 * pb + eta64) by
      rw [Rat.mul_add 2, Rat.mul_one, Rat.add_mul (2 * ((j - g0 : Nat) : Rat)) 2,
        Rat.mul_add 2 (u64 * pb), r_two_mul eta64]; ac_rfl] at h1

public theorem t2_elit_cap_step {P : UnifiedProb} (T2 : Tier2DualGapRegime P)
    {β : RVec P.p} (hBox : P.BoxFeas β) (gF : Fin P.effNg) (hgwPos : 0 < P.gWeight gF)
    {gw sg : BitVec 64} (hgwF : f64IsFinite gw = true) (hgwV : f64ValRat gw = P.gWeight gF)
    (hsgF : f64IsFinite sg = true) (hsgNN : 0 ≤ f64ValRat sg)
    (hsgErr : (f64ValRat sg - rangeSum (P.g0 gF) (P.g1 gF) (fun c => (β c).abs)).abs ≤
      2 * ((P.g1 gF - P.g0 gF : Nat) : Rat) * (u64 * ((P.p : Rat) * T2.R.M_β) + eta64)) :
    let pb := (P.p : Rat) * T2.R.M_β
    let cap := f64Mul gw sg
    f64IsFinite cap = true ∧
    0 ≤ f64ValRat cap ∧
    f64ValRat cap ≤ T2.M_u ∧
    (f64ValRat cap - P.gWeight gF * rangeSum (P.g0 gF) (P.g1 gF) (fun c => (β c).abs)).abs ≤
      4 * (P.p : Rat) * u64 * (T2.R.M_w * pb) + 4 * (P.p : Rat) * (T2.R.M_w + 1) * eta64 := by
  intro pb cap
  have hp20 : (P.p : Rat) ≤ pow2Z 20 := dim_le_pow2Z20_z P.hp.2
  have hp1 : (1 : Rat) ≤ (P.p : Rat) := Rat.natCast_le_natCast.mpr P.hp.1
  have hpbNN : 0 ≤ pb := r_mn r_nn T2.R.hMβ
  have hpb120 : pb ≤ pow2Z 120 := p2_mul_le r_nn T2.R.hMβ hp20 T2.R.hNoOverflow.2.2.1 rfl
  have hgwNN : 0 ≤ P.gWeight gF := Rat.le_of_lt hgwPos
  have hgwUb : P.gWeight gF ≤ T2.R.M_w := T2.R.hgwHi gF
  have hszLeP : ((P.g1 gF - P.g0 gF : Nat) : Rat) ≤ (P.p : Rat) :=
    Rat.natCast_le_natCast.mpr (Nat.le_trans (Nat.sub_le _ _) (P.g1_le_p gF))
  have hL1ub : rangeSum (P.g0 gF) (P.g1 gF) (fun c => (β c).abs) ≤ pb :=
    r_L1_ub T2 hBox (P.g0 gF) (P.g1 gF)
  have h2pu : 2 * (P.p : Rat) * u64 ≤ 1 / 4 := by
    rw [Rat.mul_assoc 2]
    exact r_tr (r_ml (r_dim_u64 P.hp.2) r_nn)
      (r_tr (p2_nat_mul_le 2 1 (-33) (-32) rfl rfl) (p2_le_frac (-32) 12 1 4 rfl rfl))
  have h2pe : 2 * (P.p : Rat) * eta64 ≤ 1 / 4 := by
    rw [Rat.mul_assoc 2]
    exact r_tr (r_ml (r_dim_eta P.hp.2) r_nn)
      (r_tr (p2_nat_mul_le 2 1 (-1055) (-1054) rfl rfl) (p2_le_frac (-1054) 12 1 4 rfl rfl))
  have hsgErrP : (f64ValRat sg - rangeSum (P.g0 gF) (P.g1 gF) (fun c => (β c).abs)).abs ≤
      2 * (P.p : Rat) * (u64 * pb + eta64) :=
    r_tr hsgErr (r_mr (r_ml hszLeP (r_n0 2)) (r_an (r_mn r_u64_nn hpbNN) r_eta_nn))
  have hsgUb : f64ValRat sg ≤ (5 / 4) * pb + 2 * (P.p : Rat) * eta64 := by
    have h1 := r_sub_le_iff.mp (rat_abs_le_iff.mp hsgErrP).2
    rw [Rat.add_comm, Rat.mul_add (2 * (P.p : Rat)), ← Rat.add_assoc,
      show 2 * (P.p : Rat) * (u64 * pb) = (2 * (P.p : Rat) * u64) * pb by ac_rfl] at h1
    refine r_tr h1 (r_ar ?_)
    have h2 := r_add_le hL1ub (r_mr h2pu hpbNN)
    rwa [r_one_add_mul (1 / 4 : Rat) pb, r_nadd_q 1 1 4 5 rfl] at h2
  have hprodNN : 0 ≤ f64ValRat gw * f64ValRat sg := r_mn (hgwV.symm ▸ hgwNN) hsgNN
  have hprodUb : f64ValRat gw * f64ValRat sg ≤ (5 / 4) * (T2.R.M_w * pb) +
      2 * (P.p : Rat) * T2.R.M_w * eta64 := by
    rw [hgwV]
    have h1 := rat_mul_le_mul_nn hgwNN hsgNN hgwUb hsgUb
    rwa [Rat.mul_add T2.R.M_w,
      show T2.R.M_w * ((5 / 4) * pb) = (5 / 4) * (T2.R.M_w * pb) by ac_rfl,
      show T2.R.M_w * (2 * (P.p : Rat) * eta64) =
        2 * (P.p : Rat) * T2.R.M_w * eta64 by ac_rfl] at h1
  have h950 : (f64ValRat gw * f64ValRat sg).abs ≤ pow2Z 950 := by
    rw [rat_abs_of_nn hprodNN]
    have h1 : T2.R.M_w * pb ≤ pow2Z 220 :=
      p2_mul_le T2.R.hMw hpbNN T2.R.hNoOverflow.2.2.2.2.2.1 hpb120 rfl
    have hA : (5 / 4) * (T2.R.M_w * pb) ≤ pow2Z 221 :=
      r_tr (r_mr (r_qle_n 5 4 2 rfl) (r_mn T2.R.hMw hpbNN))
        (r_tr (r_ml h1 (r_n0 2)) (p2_nat_mul_le 2 1 220 221 rfl rfl))
    have hB : 2 * (P.p : Rat) * T2.R.M_w * eta64 ≤ pow2Z 221 := by
      rw [show 2 * (P.p : Rat) * T2.R.M_w * eta64 = (2 * (P.p : Rat) * eta64) * T2.R.M_w by ac_rfl]
      exact r_tr (r_scale_le (r_tr h2pe (r_qle_n 1 4 1 rfl)) T2.R.hMw)
        (r_tr T2.R.hNoOverflow.2.2.2.2.2.1 (p2_le rfl))
    exact r_tr hprodUb (p2_sum_le (k := 221) hA hB rfl rfl rfl)
  obtain ⟨_, hno⟩ := fmul_nearestOrOverflow hgwF hsgF
  have hcapF : f64IsFinite cap = true :=
    f64IsFinite_of_nearestOrOverflow_lt hno (pow2Z_le_lt_maxFinP_1000 h950 (of_decide_eq_true rfl))
  have hcapErr := fmul_mixedRnErr hgwF hsgF hcapF
  have hcapNN : 0 ≤ f64ValRat cap := r_nearest_nn hprodNN (fmul_isNearestF64 hgwF hsgF hcapF)
  have herr1 : (f64ValRat gw * f64ValRat sg - P.gWeight gF * rangeSum (P.g0 gF) (P.g1 gF) (fun c =>
      (β c).abs)).abs ≤
      2 * (P.p : Rat) * u64 * (T2.R.M_w * pb) + 2 * (P.p : Rat) * T2.R.M_w * eta64 := by
    rw [hgwV, ← r_mul_sub, rat_abs_mul, rat_abs_of_nn hgwNN]
    have h2 := rat_mul_le_mul_nn hgwNN (rat_abs_nonneg _) hgwUb hsgErrP
    rwa [Rat.mul_add (2 * (P.p : Rat)), Rat.mul_add T2.R.M_w,
      show T2.R.M_w * (2 * (P.p : Rat) * (u64 * pb)) =
        2 * (P.p : Rat) * u64 * (T2.R.M_w * pb) by ac_rfl,
      show T2.R.M_w * (2 * (P.p : Rat) * eta64) =
        2 * (P.p : Rat) * T2.R.M_w * eta64 by ac_rfl] at h2
  have herr2 : u64 * (f64ValRat gw * f64ValRat sg).abs + eta64 ≤
      2 * (P.p : Rat) * u64 * (T2.R.M_w * pb) + 2 * (P.p : Rat) * (T2.R.M_w + 1) * eta64 := by
    rw [rat_abs_of_nn hprodNN]
    have hm := r_ml hprodUb r_u64_nn
    rw [Rat.mul_add u64] at hm
    have hu1 : u64 * ((5 / 4) * (T2.R.M_w * pb)) ≤ 2 * (P.p : Rat) * u64 * (T2.R.M_w * pb) := by
      have h54 : (5 / 4 : Rat) ≤ 2 * (P.p : Rat) :=
        r_tr (r_qle_n 5 4 2 rfl) (by have := r_ml hp1 (r_n0 2); rwa [Rat.mul_one] at this)
      rw [show u64 * ((5 / 4) * (T2.R.M_w * pb)) = (5 / 4) * (u64 * (T2.R.M_w * pb)) by ac_rfl,
        show 2 * (P.p : Rat) * u64 * (T2.R.M_w * pb) =
          (2 * (P.p : Rat)) * (u64 * (T2.R.M_w * pb)) by ac_rfl]
      exact r_mr h54 (r_mn r_u64_nn (r_mn T2.R.hMw hpbNN))
    have hu2 : u64 * (2 * (P.p : Rat) * T2.R.M_w * eta64) ≤ T2.R.M_w * eta64 := by
      rw [show u64 * (2 * (P.p : Rat) * T2.R.M_w * eta64) =
        (2 * (P.p : Rat) * u64) * (T2.R.M_w * eta64) by ac_rfl]
      exact r_scale_le (r_tr h2pu (r_qle_n 1 4 1 rfl)) (r_mn T2.R.hMw r_eta_nn)
    have hE : T2.R.M_w * eta64 + eta64 ≤ 2 * (P.p : Rat) * (T2.R.M_w + 1) * eta64 := by
      rw [show T2.R.M_w * eta64 + eta64 = 1 * ((T2.R.M_w + 1) * eta64) by
          rw [Rat.one_mul, Rat.add_mul T2.R.M_w 1, Rat.one_mul],
        show 2 * (P.p : Rat) * (T2.R.M_w + 1) * eta64 =
          (2 * (P.p : Rat)) * ((T2.R.M_w + 1) * eta64) by ac_rfl]
      exact r_mr (r_tr (r_nle 1 2 rfl) (by have := r_ml hp1 (r_n0 2); rwa [Rat.mul_one] at this))
        (r_mn (r_an T2.R.hMw r_nn) r_eta_nn)
    have hA := r_tr (r_ar (c := eta64) (r_tr hm (r_add_le hu1 hu2))) (by
      rw [Rat.add_assoc]; exact r_al hE)
    exact hA
  have htri := r_abs_tri_sub (f64ValRat cap) (f64ValRat gw * f64ValRat sg)
    (P.gWeight gF * rangeSum (P.g0 gF) (P.g1 gF) (fun c => (β c).abs))
  unfold MixedRnErr at hcapErr
  have hcapErrAll : (f64ValRat cap - P.gWeight gF * rangeSum (P.g0 gF) (P.g1 gF) (fun c =>
      (β c).abs)).abs ≤
      4 * (P.p : Rat) * u64 * (T2.R.M_w * pb) + 4 * (P.p : Rat) * (T2.R.M_w + 1) * eta64 := by
    have h1 := r_tr htri (r_add_le (r_tr hcapErr herr2) herr1)
    have h2 : 2 * (P.p : Rat) * T2.R.M_w * eta64 ≤ 2 * (P.p : Rat) * (T2.R.M_w + 1) * eta64 :=
      r_mr (r_ml (r_le_add_r (r_n0 1)) (r_mn (r_n0 2) r_nn)) r_eta_nn
    refine r_tr (r_tr h1 (r_al (r_al h2))) ?_
    rw [show 2 * (P.p : Rat) * u64 * (T2.R.M_w * pb) + 2 * (P.p : Rat) * (T2.R.M_w + 1) * eta64 +
        (2 * (P.p : Rat) * u64 * (T2.R.M_w * pb) + 2 * (P.p : Rat) * (T2.R.M_w + 1) * eta64) =
      (2 + 2) * ((P.p : Rat) * u64 * (T2.R.M_w * pb)) +
        (2 + 2) * ((P.p : Rat) * (T2.R.M_w + 1) * eta64) by
          rw [Rat.add_mul (2 : Rat) 2, Rat.add_mul (2 : Rat) 2]; ac_rfl,
      r_nadd 2 2 4 rfl,
      show 4 * ((P.p : Rat) * u64 * (T2.R.M_w * pb)) =
        4 * (P.p : Rat) * u64 * (T2.R.M_w * pb) by ac_rfl,
      show 4 * ((P.p : Rat) * (T2.R.M_w + 1) * eta64) =
        4 * (P.p : Rat) * (T2.R.M_w + 1) * eta64 by ac_rfl]
    exact Rat.le_refl
  have hcapLeMu : f64ValRat cap ≤ T2.M_u := by
    have hbase : P.gWeight gF * rangeSum (P.g0 gF) (P.g1 gF) (fun c => (β c).abs) ≤
        T2.R.M_w * pb :=
      rat_mul_le_mul_nn hgwNN (rangeSum_nonneg fun _ _ _ => rat_abs_nonneg _) hgwUb hL1ub
    have hcapLe := r_sub_le_iff.mp (rat_abs_le_iff.mp hcapErrAll).2
    have hA : 4 * (P.p : Rat) * u64 * (T2.R.M_w * pb) ≤ (1 / 2) * (T2.R.M_w * pb) := by
      have h4pu : 4 * (P.p : Rat) * u64 ≤ 1 / 2 := by
        have := r_ml h2pu (r_n0 2)
        rw [show 2 * (2 * (P.p : Rat) * u64) = (2 * 2) * (P.p : Rat) * u64 by ac_rfl,
          r_nmul 2 2 4 rfl, Rat.mul_comm 2 (1 / 4), r_div_mul, r_nmul 1 2 2 rfl] at this
        exact r_tr this (r_qle 2 4 1 2 rfl)
      exact r_mr h4pu (r_mn T2.R.hMw hpbNN)
    have hB : 4 * (P.p : Rat) * (T2.R.M_w + 1) * eta64 ≤ (1 / 2) * (T2.R.M_w + 1) := by
      rw [show 4 * (P.p : Rat) * (T2.R.M_w + 1) * eta64 =
        (2 * (2 * (P.p : Rat) * eta64)) * (T2.R.M_w + 1) by
          rw [← r_nmul 2 2 4 rfl]; ac_rfl]
      have h4pe : 2 * (2 * (P.p : Rat) * eta64) ≤ 1 / 2 := by
        have := r_ml h2pe (r_n0 2)
        rw [Rat.mul_comm 2 (1 / 4), r_div_mul, r_nmul 1 2 2 rfl] at this
        exact r_tr this (r_qle 2 4 1 2 rfl)
      exact r_mr h4pe (r_an T2.R.hMw r_nn)
    have h1 := r_tr hcapLe (r_add_le (r_add_le hA hB) hbase)
    have h2 : (1 / 2) * (T2.R.M_w * pb) + (1 / 2) * (T2.R.M_w + 1) + T2.R.M_w * pb ≤
        2 * (T2.R.M_w * pb) + T2.R.M_w + 1 := by
      rw [show (1 / 2) * (T2.R.M_w * pb) + (1 / 2) * (T2.R.M_w + 1) + T2.R.M_w * pb =
          (T2.R.M_w * pb + (1 / 2) * (T2.R.M_w * pb)) + (1 / 2) * (T2.R.M_w + 1) by ac_rfl,
        r_one_add_mul (1 / 2 : Rat), r_nadd_q 1 1 2 3 rfl, Rat.add_assoc (2 * (T2.R.M_w * pb))]
      exact r_add_le (r_mr (r_qle_n 3 2 2 rfl) (r_mn T2.R.hMw hpbNN))
        (r_scale_le (r_qle_n 1 2 1 rfl) (r_an T2.R.hMw r_nn))
    unfold Tier2DualGapRegime.M_u; dsimp only [pb] at h1 h2
    refine r_tr (r_tr h1 h2) ?_
    rw [show 2 * ((P.p : Rat) * T2.R.M_w * T2.R.M_β + T2.R.M_w + T2.boxReg.M_dual_v + 1) =
        (2 * (T2.R.M_w * ((P.p : Rat) * T2.R.M_β)) + T2.R.M_w + 1) +
        (T2.R.M_w + 2 * T2.boxReg.M_dual_v + 1) by
          rw [Rat.mul_add 2, Rat.mul_add 2, Rat.mul_add 2, Rat.mul_one, r_two_mul T2.R.M_w,
            ← r_nadd 1 1 2 rfl]; ac_rfl]
    exact r_le_add_r (r_an (r_an T2.R.hMw (r_mn (r_n0 2) T2.boxReg.M_dual_v_nonneg)) r_nn)
  exact ⟨hcapF, hcapNN, hcapLeMu, hcapErrAll⟩

private theorem r_L1_diff_sq_cs {P : UnifiedProb} (gF : Fin P.effNg) (β βs : RVec P.p) :
    ratSq (rangeSum (P.g0 gF) (P.g1 gF) (fun c => (β c).abs) -
      rangeSum (P.g0 gF) (P.g1 gF) (fun c => (βs c).abs)) ≤
    ((P.g1 gF - P.g0 gF : Nat) : Rat) *
      rangeSum (P.g0 gF) (P.g1 gF) (fun j => ratSq (β j - βs j)) := by
  have h1 : (rangeSum (P.g0 gF) (P.g1 gF) (fun c => (β c).abs) -
      rangeSum (P.g0 gF) (P.g1 gF) (fun c => (βs c).abs)).abs ≤
      rangeSum (P.g0 gF) (P.g1 gF) (fun j => (β j - βs j).abs) := by
    unfold rangeSum; rw [← finSum_sub]
    have ha := finSum_abs_le_l1 (fun j : Fin P.p =>
      (if P.g0 gF ≤ j.val ∧ j.val < P.g1 gF then (β j).abs else 0) -
      (if P.g0 gF ≤ j.val ∧ j.val < P.g1 gF then (βs j).abs else 0))
    unfold l1Norm at ha
    refine r_tr ha (finSum_le fun j => ?_)
    dsimp only
    by_cases hr : P.g0 gF ≤ j.val ∧ j.val < P.g1 gF
    · rw [ite_eq_left hr, ite_eq_left hr, ite_eq_left hr]; exact r_abs_diff_le (β j) (βs j)
    · rw [ite_eq_right hr, ite_eq_right hr, ite_eq_right hr,
        Rat.sub_eq_add_neg, Rat.neg_zero, Rat.add_zero, rat_abs_of_nn Rat.le_refl]
      exact Rat.le_refl
  have hcs := cauchy_schwarz_sq
    (fun j : Fin P.p => if P.g0 gF ≤ j.val ∧ j.val < P.g1 gF then (1 : Rat) else 0)
    (fun j : Fin P.p => if P.g0 gF ≤ j.val ∧ j.val < P.g1 gF then (β j - βs j).abs else 0)
  have hd : dot (fun j : Fin P.p => if P.g0 gF ≤ j.val ∧ j.val < P.g1 gF then (1 : Rat) else 0)
      (fun j : Fin P.p => if P.g0 gF ≤ j.val ∧ j.val < P.g1 gF then (β j - βs j).abs else 0) =
      rangeSum (P.g0 gF) (P.g1 gF) (fun j => (β j - βs j).abs) := by
    unfold dot rangeSum; refine finSum_congr fun j => ?_
    dsimp only
    by_cases hr : P.g0 gF ≤ j.val ∧ j.val < P.g1 gF
    · rw [ite_eq_left hr, ite_eq_left hr, Rat.one_mul]
    · rw [ite_eq_right hr, ite_eq_right hr, Rat.zero_mul]
  have hones : normSq (fun j : Fin P.p =>
      if P.g0 gF ≤ j.val ∧ j.val < P.g1 gF then (1 : Rat) else 0) =
      ((P.g1 gF - P.g0 gF : Nat) : Rat) := by
    unfold normSq
    have hEq : finSum (fun j : Fin P.p =>
        ratSq (if P.g0 gF ≤ j.val ∧ j.val < P.g1 gF then (1 : Rat) else 0)) =
        rangeSum (p := P.p) (P.g0 gF) (P.g1 gF) (fun _ => (1 : Rat)) := by
      unfold rangeSum; refine finSum_congr fun j => ?_
      dsimp only
      by_cases hr : P.g0 gF ≤ j.val ∧ j.val < P.g1 gF
      · rw [ite_eq_left hr]; unfold ratSq; exact Rat.one_mul 1
      · rw [ite_eq_right hr]; unfold ratSq; exact Rat.zero_mul 0
    rw [hEq, rangeSum_const (g0 := P.g0 gF) (g1 := P.g1 gF)
      (Nat.le_of_lt (P.hgPtrMono gF)) (P.g1_le_p gF) (1 : Rat), Rat.mul_one]
  have hns : normSq (fun j : Fin P.p =>
      if P.g0 gF ≤ j.val ∧ j.val < P.g1 gF then (β j - βs j).abs else 0) =
      rangeSum (P.g0 gF) (P.g1 gF) (fun j => ratSq (β j - βs j)) := by
    unfold normSq rangeSum; refine finSum_congr fun j => ?_
    dsimp only
    by_cases hr : P.g0 gF ≤ j.val ∧ j.val < P.g1 gF
    · rw [ite_eq_left hr, ite_eq_left hr]; exact rat_abs_sq _
    · rw [ite_eq_right hr, ite_eq_right hr]; unfold ratSq; exact Rat.zero_mul 0
  rw [hd, hones, hns] at hcs
  have hsqA : ratSq (rangeSum (P.g0 gF) (P.g1 gF) (fun c => (β c).abs) -
      rangeSum (P.g0 gF) (P.g1 gF) (fun c => (βs c).abs)) ≤
      ratSq (rangeSum (P.g0 gF) (P.g1 gF) (fun j => (β j - βs j).abs)) :=
    rat_sq_le_sq_of_abs_le (by
      rw [rat_abs_of_nn (rangeSum_nonneg fun _ _ _ => rat_abs_nonneg _)]; exact h1)
  exact r_tr hsqA hcs

private theorem t2_elit_inactive_margin {P : UnifiedProb} (T2 : Tier2DualGapRegime P)
    (gF : Fin P.effNg) (hgwPos : 0 < P.gWeight gF) {β : RVec P.p} {θ : RVec P.n}
    (hβNear : normSq (vecSub β T2.βstar) ≤
      min (ratSq (T2.δ_sc / 2)) (ratSq (T2.δ_sc / (4 * T2.L_ident))))
    (hEident : T2.E_ident_fp ≤ T2.δ_sc / 4)
    (hθNear : ∀ i : Fin P.n, (θ i - P.res β i).abs ≤ T2.R.δ_r0)
    (jF : Fin P.p) {cap : BitVec 64}
    (hcapErr : (f64ValRat cap - P.gWeight gF * rangeSum (P.g0 gF) (P.g1 gF) (fun c =>
      (β c).abs)).abs ≤
      4 * (P.p : Rat) * u64 * (T2.R.M_w * ((P.p : Rat) * T2.R.M_β)) + 4 * (P.p : Rat) * (T2.R.M_w +
        1) * eta64) :
    let capStar := P.gWeight gF * rangeSum (P.g0 gF) (P.g1 gF) (fun c => (T2.βstar c).abs)
    (P.xtVec θ jF - P.xtVec (P.res T2.βstar) jF).abs + (f64ValRat cap - capStar).abs ≤
      T2.δ_sc := by
  intro capStar
  have hδPos := T2.hsc.1
  have hvErr := t2_v_err_le_ident T2 hβNear hθNear jF
  have hp1 : (1 : Rat) ≤ (P.p : Rat) := Rat.natCast_le_natCast.mpr P.hp.1
  have hgwNN : 0 ≤ P.gWeight gF := Rat.le_of_lt hgwPos
  have hL1diff : (P.gWeight gF * rangeSum (P.g0 gF) (P.g1 gF) (fun c => (β c).abs) -
      capStar).abs ≤ T2.δ_sc / 8 := by
    have hLPos : 0 < T2.L_ident := by
      unfold Tier2DualGapRegime.L_ident
      have hB : 0 < T2.R.L_max + (P.n : Rat) * (P.p : Rat) * ratSq T2.R.M_X +
          (P.p : Rat) * T2.R.M_w + 1 :=
        r_lt_le (r_nlt 0 1 rfl) (r_le_add_l (r_an (r_an (Rat.le_of_lt T2.R.hLmaxPos)
          (r_mn (r_mn r_nn r_nn) (ratSq_nonneg _))) (r_mn r_nn T2.R.hMw)))
      exact r_mp (r_nlt 0 2 rfl) (r_mp (r_lt_le (r_nlt 0 1 rfl) hp1) hB)
    have hNear2 : normSq (vecSub β T2.βstar) ≤ ratSq (T2.δ_sc / (4 * T2.L_ident)) := by
      have hmin : min (ratSq (T2.δ_sc / 2)) (ratSq (T2.δ_sc / (4 * T2.L_ident))) ≤
          ratSq (T2.δ_sc / (4 * T2.L_ident)) := by
        change (if _ then _ else _) ≤ _
        by_cases h : ratSq (T2.δ_sc / 2) ≤ ratSq (T2.δ_sc / (4 * T2.L_ident))
        · rw [ite_eq_left h]; exact h
        · rw [ite_eq_right h]; exact Rat.le_refl
      exact r_tr hβNear hmin
    have hgwPLe : P.gWeight gF * (P.p : Rat) ≤ T2.L_ident / 2 := by
      unfold Tier2DualGapRegime.L_ident
      have h1 : P.gWeight gF * (P.p : Rat) ≤ (P.p : Rat) * T2.R.M_w := by
        rw [Rat.mul_comm]; exact r_ml (T2.R.hgwHi gF) r_nn
      have hB0 : 0 ≤ T2.R.L_max + (P.n : Rat) * (P.p : Rat) * ratSq T2.R.M_X +
          (P.p : Rat) * T2.R.M_w + 1 :=
        r_an (r_an (r_an (Rat.le_of_lt T2.R.hLmaxPos)
          (r_mn (r_mn r_nn r_nn) (ratSq_nonneg _))) (r_mn r_nn T2.R.hMw)) r_nn
      have h2 : (P.p : Rat) * T2.R.M_w ≤
          T2.R.L_max + (P.n : Rat) * (P.p : Rat) * ratSq T2.R.M_X + (P.p : Rat) * T2.R.M_w + 1 :=
        r_tr (r_le_add_l (r_an (Rat.le_of_lt T2.R.hLmaxPos)
          (r_mn (r_mn r_nn r_nn) (ratSq_nonneg _)))) (r_le_add_r (r_n0 1))
      have h3 := r_tr (r_tr h1 h2) (r_le_scale hp1 hB0)
      rwa [show 2 * ((P.p : Rat) * (T2.R.L_max + (P.n : Rat) * (P.p : Rat) * ratSq T2.R.M_X +
            (P.p : Rat) * T2.R.M_w + 1)) / 2 =
          (P.p : Rat) * (T2.R.L_max + (P.n : Rat) * (P.p : Rat) * ratSq T2.R.M_X +
            (P.p : Rat) * T2.R.M_w + 1) by
          rw [Rat.mul_comm 2, Rat.mul_div_cancel (by decide : (2 : Rat) ≠ 0)]]
    have hszLeP : ((P.g1 gF - P.g0 gF : Nat) : Rat) ≤ (P.p : Rat) :=
      Rat.natCast_le_natCast.mpr (Nat.le_trans (Nat.sub_le _ _) (P.g1_le_p gF))
    have hrgLeNorm : rangeSum (P.g0 gF) (P.g1 gF) (fun j => ratSq (β j - T2.βstar j)) ≤
        normSq (vecSub β T2.βstar) := by
      unfold rangeSum normSq vecSub; refine finSum_le fun j => ?_
      by_cases hr : P.g0 gF ≤ j.val ∧ j.val < P.g1 gF
      · rw [ite_eq_left hr]; exact Rat.le_refl
      · rw [ite_eq_right hr]; exact ratSq_nonneg _
    have hsq1 : ratSq (P.gWeight gF * rangeSum (P.g0 gF) (P.g1 gF) (fun c => (β c).abs) -
        capStar) ≤ ratSq (P.gWeight gF) * ((P.p : Rat) * normSq (vecSub β T2.βstar)) := by
      dsimp only [capStar]; rw [← r_mul_sub, r_sq_mul]
      exact r_ml (r_tr (r_L1_diff_sq_cs gF β T2.βstar)
        (rat_mul_le_mul_nn r_nn (rangeSum_nonneg fun _ _ _ => ratSq_nonneg _) hszLeP hrgLeNorm))
        (ratSq_nonneg _)
    have hgw2p : ratSq (P.gWeight gF) * (P.p : Rat) ≤ ratSq (T2.L_ident / 2) := by
      have hpSq : (P.p : Rat) ≤ ratSq (P.p : Rat) := by unfold ratSq; exact r_le_scale hp1 r_nn
      have hsqB : ratSq (P.gWeight gF * (P.p : Rat)) ≤ ratSq (T2.L_ident / 2) :=
        rat_sq_le_sq_of_abs_le (by
          rw [rat_abs_of_nn (r_mn hgwNN r_nn), rat_abs_of_nn (r_div2_nn (Rat.le_of_lt hLPos))]
          exact hgwPLe)
      rw [r_sq_mul] at hsqB
      exact r_tr (r_ml hpSq (ratSq_nonneg _)) hsqB
    have hcan : ratSq (T2.L_ident / 2) * ratSq (T2.δ_sc / (4 * T2.L_ident)) =
        ratSq (T2.δ_sc / 8) := by
      rw [← r_sq_mul]
      have h1 : (T2.L_ident / 2) * (T2.δ_sc / (4 * T2.L_ident)) = T2.δ_sc / 8 := by
        have hne : T2.L_ident ≠ 0 := r_ne_of_pos hLPos
        have h4 : (2 : Rat) * (4 * T2.L_ident) = 8 * T2.L_ident := by
          rw [← Rat.mul_assoc, r_nmul 2 4 8 rfl]
        have hinv : (2 : Rat)⁻¹ * (4 * T2.L_ident)⁻¹ = (8 * T2.L_ident)⁻¹ := by
          have ha : (8 * T2.L_ident) * ((2 : Rat)⁻¹ * (4 * T2.L_ident)⁻¹) = 1 := by
            rw [← h4, show 2 * (4 * T2.L_ident) * ((2 : Rat)⁻¹ * (4 * T2.L_ident)⁻¹) =
              (2 * (2 : Rat)⁻¹) * ((4 * T2.L_ident) * (4 * T2.L_ident)⁻¹) by ac_rfl,
              Rat.mul_inv_cancel (2 : Rat) (by decide),
              Rat.mul_inv_cancel (4 * T2.L_ident) (r_ne_of_pos (r_mp (r_nlt 0 4 rfl) hLPos)),
              Rat.mul_one]
          have hb := congrArg ((8 * T2.L_ident)⁻¹ * ·) ha
          rwa [← Rat.mul_assoc,
            Rat.inv_mul_cancel (8 * T2.L_ident) (r_ne_of_pos (r_mp (r_nlt 0 8 rfl) hLPos)),
            Rat.one_mul, Rat.mul_one] at hb
        have hinv2 : T2.L_ident * (8 * T2.L_ident)⁻¹ = (8 : Rat)⁻¹ := by
          have ha : (8 : Rat) * (T2.L_ident * (8 * T2.L_ident)⁻¹) = 1 := by
            rw [← Rat.mul_assoc, Rat.mul_inv_cancel (8 * T2.L_ident)
              (r_ne_of_pos (r_mp (r_nlt 0 8 rfl) hLPos))]
          have hb := congrArg ((8 : Rat)⁻¹ * ·) ha
          rwa [← Rat.mul_assoc, Rat.inv_mul_cancel (8 : Rat) (by decide), Rat.one_mul,
            Rat.mul_one] at hb
        rw [Rat.div_def, Rat.div_def, Rat.div_def,
          show T2.L_ident * (2 : Rat)⁻¹ * (T2.δ_sc * (4 * T2.L_ident)⁻¹) =
            T2.δ_sc * (T2.L_ident * ((2 : Rat)⁻¹ * (4 * T2.L_ident)⁻¹)) by ac_rfl, hinv, hinv2]
      rw [h1]
    have hsqLe : ratSq (P.gWeight gF * rangeSum (P.g0 gF) (P.g1 gF) (fun c => (β c).abs) -
        capStar) ≤ ratSq (T2.δ_sc / 8) := by
      have hm2 := rat_mul_le_mul_nn (r_mn (ratSq_nonneg _) r_nn) (normSq_nonneg _) hgw2p hNear2
      rw [hcan] at hm2; rw [← Rat.mul_assoc] at hsq1; exact r_tr hsq1 hm2
    exact rat_le_of_sq_le (rat_abs_nonneg _) (r_div_nn (Rat.le_of_lt hδPos) (r_nlt 0 8 rfl))
      (by rw [rat_abs_sq]; exact hsqLe)
  have hcapDiff : (f64ValRat cap - capStar).abs ≤
      T2.δ_sc / 8 + 4 * (P.p : Rat) * u64 * (T2.R.M_w * ((P.p : Rat) * T2.R.M_β)) +
      4 * (P.p : Rat) * (T2.R.M_w + 1) * eta64 := by
    have htri := r_abs_tri_sub (f64ValRat cap)
      (P.gWeight gF * rangeSum (P.g0 gF) (P.g1 gF) (fun c => (β c).abs)) capStar
    have h1 := r_tr htri (r_add_le hcapErr hL1diff)
    rwa [show 4 * (P.p : Rat) * u64 * (T2.R.M_w * ((P.p : Rat) * T2.R.M_β)) +
        4 * (P.p : Rat) * (T2.R.M_w + 1) * eta64 + T2.δ_sc / 8 =
      T2.δ_sc / 8 + 4 * (P.p : Rat) * u64 * (T2.R.M_w * ((P.p : Rat) * T2.R.M_β)) +
        4 * (P.p : Rat) * (T2.R.M_w + 1) * eta64 by ac_rfl] at h1
  have hfpLe : T2.R.δ_drift + 4 * (P.p : Rat) * u64 * (T2.R.M_w * ((P.p : Rat) * T2.R.M_β)) +
      4 * (P.p : Rat) * (T2.R.M_w + 1) * eta64 ≤ T2.E_ident_fp := by
    unfold Tier2DualGapRegime.E_ident_fp
    have hδcGe : T2.R.δ_drift ≤ T2.R.δ_c := by
      unfold Tier2BlockRegime.δ_c
      have h1 : 0 ≤ T2.R.δ_dot := by
        unfold Tier2BlockRegime.δ_dot
        exact r_an (r_mn (r_mn (r_mn (r_mn (r_mn (r_n0 2) r_nn) r_nn) r_u64_nn) T2.R.hMX)
          T2.R.M_rHat_nonneg) (r_mn (r_mn (r_n0 2) r_nn) r_eta_nn)
      have h2 : 0 ≤ T2.R.δ_drift := by
        unfold Tier2BlockRegime.δ_drift; exact r_mn (r_mn r_nn T2.R.hMX) T2.R.δ_rMax_nonneg
      have h3 : 0 ≤ T2.R.δ_diag := by
        unfold Tier2BlockRegime.δ_diag
        exact r_an (r_an (r_mn (r_mn (r_an r_nn r_u64_nn) T2.R.δ_col_nonneg) T2.R.hMβ)
          (r_mn (r_mn (r_mn r_u64_nn r_nn) (ratSq_nonneg T2.R.M_X)) T2.R.hMβ)) r_eta_nn
      have h4 : 0 ≤ u64 * T2.R.M_g := r_mn r_u64_nn T2.R.M_g_nonneg
      have h6 : T2.R.δ_drift ≤ T2.R.δ_dot + T2.R.δ_drift + T2.R.δ_diag :=
        r_tr (r_le_add_l h1) (r_le_add_r h3)
      exact r_tr h6 (r_tr (r_le_scale (r_le_add_r r_u64_nn) (r_an (r_an h1 h2) h3))
        (r_le_add_r h4))
    have h3 : 4 * (P.p : Rat) * u64 * (T2.R.M_w * ((P.p : Rat) * T2.R.M_β)) ≤
        (P.p : Rat) * (2 * T2.δ_w_v + 16 * u64 * (T2.R.M_g + T2.R.M_z + T2.M_w_v +
          T2.R.M_lam + (P.p : Rat) * T2.R.M_w * T2.R.M_β + 1) + 16 * eta64) := by
      have hA : (P.p : Rat) * T2.R.M_w * T2.R.M_β ≤
          T2.R.M_g + T2.R.M_z + T2.M_w_v + T2.R.M_lam + (P.p : Rat) * T2.R.M_w * T2.R.M_β + 1 :=
        r_tr (r_le_add_l (r_an (r_an (r_an T2.R.M_g_nonneg T2.R.M_z_nonneg)
          (t2_pow2_bounds T2).2.2.2.2.2.2.1) T2.R.hMlam)) (r_le_add_r (r_n0 1))
      have hB : 4 * (P.p : Rat) * u64 * (T2.R.M_w * ((P.p : Rat) * T2.R.M_β)) ≤
          (P.p : Rat) * (16 * u64 * ((P.p : Rat) * T2.R.M_w * T2.R.M_β)) := by
        rw [show 4 * (P.p : Rat) * u64 * (T2.R.M_w * ((P.p : Rat) * T2.R.M_β)) =
            4 * ((P.p : Rat) * u64 * ((P.p : Rat) * T2.R.M_w * T2.R.M_β)) by ac_rfl,
          show (P.p : Rat) * (16 * u64 * ((P.p : Rat) * T2.R.M_w * T2.R.M_β)) =
            16 * ((P.p : Rat) * u64 * ((P.p : Rat) * T2.R.M_w * T2.R.M_β)) by ac_rfl]
        exact r_mr (r_nle 4 16 rfl) (r_mn (r_mn r_nn r_u64_nn) (r_mn (r_mn r_nn T2.R.hMw) T2.R.hMβ))
      have hC := r_ml (r_tr (r_ml hA (r_mn (r_n0 16) r_u64_nn))
        (r_tr (r_le_add_l (r_mn (r_n0 2) (t2_pow2_bounds T2).2.2.2.2.2.2.2.2.1))
          (r_le_add_r (r_mn (r_n0 16) r_eta_nn)))) (r_nn (n := P.p))
      exact r_tr hB hC
    have h4 : 4 * (P.p : Rat) * (T2.R.M_w + 1) * eta64 ≤
        64 * ((P.p : Rat) + 1) * u64 * (T2.R.M_w + 1) + 64 * eta64 := by
      have heLu : eta64 ≤ u64 := by unfold eta64 u64; exact p2_le rfl
      have hle1 : 4 * (P.p : Rat) ≤ 64 * ((P.p : Rat) + 1) :=
        rat_mul_le_mul_nn r_nn r_nn (r_nle 4 64 rfl) (r_le_add_r (r_n0 1))
      have h1 := r_mr (rat_mul_le_mul_nn (r_mn (r_n0 4) (r_nn (n := P.p))) r_eta_nn hle1 heLu)
        (r_an T2.R.hMw (r_n0 1))
      rw [show 4 * (P.p : Rat) * eta64 * (T2.R.M_w + 1) =
        4 * (P.p : Rat) * (T2.R.M_w + 1) * eta64 by ac_rfl] at h1
      exact r_tr h1 (r_le_add_r (r_mn (r_n0 64) r_eta_nn))
    have hsum := r_add3_le hδcGe h3 h4
    refine r_tr hsum ?_
    rw [show T2.R.δ_c + T2.R.δ_lam_elit + (P.p : Rat) * T2.R.δ_z +
        (P.p : Rat) * (2 * T2.δ_w_v + 16 * u64 * (T2.R.M_g + T2.R.M_z + T2.M_w_v +
          T2.R.M_lam + (P.p : Rat) * T2.R.M_w * T2.R.M_β + 1) + 16 * eta64) +
        64 * ((P.p : Rat) + 1) * u64 * (T2.R.M_w + 1) + 64 * eta64 =
      (T2.R.δ_c + (P.p : Rat) * (2 * T2.δ_w_v + 16 * u64 * (T2.R.M_g + T2.R.M_z + T2.M_w_v +
          T2.R.M_lam + (P.p : Rat) * T2.R.M_w * T2.R.M_β + 1) + 16 * eta64) +
        (64 * ((P.p : Rat) + 1) * u64 * (T2.R.M_w + 1) + 64 * eta64)) +
        (T2.R.δ_lam_elit + (P.p : Rat) * T2.R.δ_z) by ac_rfl]
    exact r_le_add_r (r_an T2.R.δ_lam_elit_nonneg (r_mn r_nn T2.R.δ_z_nonneg))
  have h1 := r_add_le hvErr hcapDiff
  have h2 : T2.δ_sc / 8 + T2.R.δ_drift +
      (T2.δ_sc / 8 + 4 * (P.p : Rat) * u64 * (T2.R.M_w * ((P.p : Rat) * T2.R.M_β)) +
        4 * (P.p : Rat) * (T2.R.M_w + 1) * eta64) ≤ T2.δ_sc := by
    rw [show T2.δ_sc / 8 + T2.R.δ_drift +
        (T2.δ_sc / 8 + 4 * (P.p : Rat) * u64 * (T2.R.M_w * ((P.p : Rat) * T2.R.M_β)) +
          4 * (P.p : Rat) * (T2.R.M_w + 1) * eta64) =
      (T2.δ_sc / 8 + T2.δ_sc / 8) +
        (T2.R.δ_drift + 4 * (P.p : Rat) * u64 * (T2.R.M_w * ((P.p : Rat) * T2.R.M_β)) +
          4 * (P.p : Rat) * (T2.R.M_w + 1) * eta64) by ac_rfl]
    have h3 := r_al (c := T2.δ_sc / 8 + T2.δ_sc / 8) (r_tr hfpLe hEident)
    refine r_tr h3 ?_
    rw [show T2.δ_sc / 8 + T2.δ_sc / 8 + T2.δ_sc / 4 =
      ((1 / 8 : Rat) + 1 / 8 + 1 / 4) * T2.δ_sc by
        rw [Rat.add_mul (1 / 8 + 1 / 8 : Rat), Rat.add_mul (1 / 8 : Rat),
          Rat.div_def (1 : Rat) 8, Rat.div_def (1 : Rat) 4,
          Rat.div_def T2.δ_sc 8, Rat.div_def T2.δ_sc 4, Rat.one_mul, Rat.one_mul]; ac_rfl]
    have h48 : (1 / 8 : Rat) + 1 / 8 + 1 / 4 ≤ 1 := by
      have h14 : (1 / 4 : Rat) = 2 / 8 := Rat.le_antisymm (r_qle 1 4 2 8 rfl) (r_qle 2 8 1 4 rfl)
      rw [h14, Rat.div_def (1 : Rat) 8, Rat.div_def (2 : Rat) 8, ← Rat.add_mul, ← Rat.add_mul,
        r_nadd 1 1 2 rfl, r_nadd 2 2 4 rfl, ← Rat.div_def]
      exact r_qle_n 4 8 1 rfl
    exact r_scale_le h48 (Rat.le_of_lt hδPos)
  exact r_tr h1 h2

/-- Uniform per-coordinate KKT + inactive-clamp bound for Elitist Loop 3b (`<= std3`). -/
public theorem t2_elit_coord_bound {P : UnifiedProb} (T2 : Tier2DualGapRegime P)
    (gF : Fin P.effNg) (hKindEl : P.gKind gF = .elitist) (hgwPos : 0 < P.gWeight gF)
    {β : RVec P.p} {θ : RVec P.n}
    (hIdent : Tier2InactiveIdentified P T2.βstar T2.sStar β)
    (hβNear : normSq (vecSub β T2.βstar) ≤
      min (ratSq (T2.δ_sc / 2)) (ratSq (T2.δ_sc / (4 * T2.L_ident))))
    (hEident : T2.E_ident_fp ≤ T2.δ_sc / 4)
    (hθNear : ∀ i : Fin P.n, (θ i - P.res β i).abs ≤ T2.R.δ_r0)
    (jF : Fin P.p) (hj0 : P.g0 gF ≤ jF.val) (hj1 : jF.val < P.g1 gF)
    {cap uj : BitVec 64} (_hcapNN : 0 ≤ f64ValRat cap)
    (hcapErr : (f64ValRat cap - P.gWeight gF * rangeSum (P.g0 gF) (P.g1 gF) (fun c =>
      (β c).abs)).abs ≤
      4 * (P.p : Rat) * u64 * (T2.R.M_w * ((P.p : Rat) * T2.R.M_β)) + 4 * (P.p : Rat) * (T2.R.M_w +
        1) * eta64)
    (hujSpec :
      (0 < β jF → f64ValRat uj = f64ValRat cap) ∧
      (β jF < 0 → f64ValRat uj = -f64ValRat cap) ∧
      (β jF = 0 → ∃ vm : Rat, (vm - P.xtVec θ jF).abs ≤ T2.δ_w_v ∧
        f64ValRat uj = ratClamp (-f64ValRat cap) (f64ValRat cap) vm)) :
    let capStar := P.gWeight gF * rangeSum (P.g0 gF) (P.g1 gF) (fun c => (T2.βstar c).abs)
    P.penCoord jF (T2.βstar jF) + T2.toBwen.conjCoord jF (P.xtVec θ jF - f64ValRat uj) -
        T2.βstar jF * P.xtVec θ jF ≤
      -(f64ValRat cap * (T2.βstar jF).abs) +
      T2.C_coord_global * (normSq (vecSub β T2.βstar) + normSq (vecSub θ (P.res β))) +
      ratSq (f64ValRat cap - capStar) / T2.R.ρMin +
      (4 * ratSq (2 * T2.δ_w_v)) / T2.R.ρMin := by
  intro capStar
  have hδPos := T2.hsc.1
  have hscj := (T2.hsc.2.2.2.2 gF).1 hKindEl hgwPos jF hj0 hj1
  have hNear1 : normSq (vecSub β T2.βstar) ≤ ratSq (T2.δ_sc / 2) := by
    have hmin : min (ratSq (T2.δ_sc / 2)) (ratSq (T2.δ_sc / (4 * T2.L_ident))) ≤
        ratSq (T2.δ_sc / 2) := by
      change (if _ then _ else _) ≤ _
      by_cases h : ratSq (T2.δ_sc / 2) ≤ ratSq (T2.δ_sc / (4 * T2.L_ident))
      · rw [ite_eq_left h]; exact Rat.le_refl
      · rw [ite_eq_right h]; exact Rat.le_of_lt (r_lt_of_not_le h)
    exact r_tr hβNear hmin
  have hcoordDist : (β jF - T2.βstar jF).abs ≤ T2.δ_sc / 2 := by
    have h1 : ratSq (β jF - T2.βstar jF) ≤ normSq (vecSub β T2.βstar) := by
      unfold normSq vecSub
      have := finSum_ite_eq jF (ratSq (β jF - T2.βstar jF))
      rw [← this]; refine finSum_le fun k => ?_
      by_cases hk : k = jF
      · rw [ite_eq_left hk, hk]; exact Rat.le_refl
      · rw [ite_eq_right hk]; exact ratSq_nonneg _
    exact rat_le_of_sq_le (rat_abs_nonneg _) (r_div2_nn (Rat.le_of_lt hδPos))
      (by rw [rat_abs_sq]; exact r_tr h1 hNear1)
  have hnnExtra : 0 ≤ (4 * ratSq (2 * T2.δ_w_v)) / T2.R.ρMin :=
    r_div_nn (r_mn (r_n0 4) (ratSq_nonneg _)) T2.R.hρMinPos
  rcases hscj with hAct | ⟨hZero, hloV, hhiV⟩
  · have hkkt := t2_coord_kkt_perturb T2 gF jF hj0 hj1 β θ (f64ValRat uj)
    by_cases hpos : 0 < T2.βstar jF
    · have hβpos : 0 < β jF := by
        rw [rat_abs_of_nn (Rat.le_of_lt hpos)] at hAct
        have hlo := (rat_abs_le_iff.mp hcoordDist).1
        have h1 : T2.δ_sc / 2 ≤ β jF := by
          have hA := r_le_sub_iff.mp hlo
          have hB := r_tr (r_al (c := -(T2.δ_sc / 2)) hAct) hA
          have hhalf : T2.δ_sc / 2 + T2.δ_sc / 2 = T2.δ_sc := by
            rw [← r_two_mul, Rat.mul_comm, Rat.div_def, Rat.mul_assoc,
              Rat.inv_mul_cancel (2 : Rat) (by decide), Rat.mul_one]
          have hsub : -(T2.δ_sc / 2) + (T2.δ_sc / 2 + T2.δ_sc / 2) = T2.δ_sc / 2 := by
            rw [← Rat.add_assoc, Rat.neg_add_cancel, Rat.zero_add]
          rw [hhalf] at hsub
          rwa [hsub] at hB
        have hposHalf : (0 : Rat) < T2.δ_sc / 2 := by
          rw [Rat.div_def]; exact r_mp hδPos (Rat.not_le.mp fun h =>
            Rat.not_le.mpr (r_nlt 0 1 rfl) (by
              have := r_mr h (r_n0 2)
              rwa [Rat.zero_mul, Rat.inv_mul_cancel (2 : Rat) (by decide)] at this))
        exact r_lt_le hposHalf h1
      have huj : f64ValRat uj = f64ValRat cap := hujSpec.1 hβpos
      have hust : tier2KktSplit P T2.βstar T2.sStar gF jF = capStar := by
        unfold tier2KktSplit; dsimp only; rw [hKindEl, ite_eq_left hgwPos, ite_eq_left hpos]
      rw [huj, hust] at hkkt
      rw [huj, rat_abs_of_nn (Rat.le_of_lt hpos)]
      exact r_tr hkkt (r_le_add_r hnnExtra)
    · have hneg : T2.βstar jF < 0 := by
        by_cases h0 : T2.βstar jF = 0
        · rw [h0, show (0 : Rat).abs = 0 from by decide] at hAct
          exact absurd hAct (Rat.not_le.mpr hδPos)
        · exact Rat.lt_of_le_of_ne (r_le_of_not_lt hpos) h0
      have hβneg : β jF < 0 := by
        rw [r_abs_of_neg hneg] at hAct
        have hhi := r_sub_le_iff.mp (rat_abs_le_iff.mp hcoordDist).2
        have h1 : β jF ≤ -(T2.δ_sc / 2) := by
          have hB := r_tr hhi (r_al (c := T2.δ_sc / 2) (by
            have := r_neg_le_neg hAct; rwa [Rat.neg_neg] at this))
          have hhalf : T2.δ_sc / 2 + T2.δ_sc / 2 = T2.δ_sc := by
            rw [← r_two_mul, Rat.mul_comm, Rat.div_def, Rat.mul_assoc,
              Rat.inv_mul_cancel (2 : Rat) (by decide), Rat.mul_one]
          have hsub : T2.δ_sc / 2 + -(T2.δ_sc / 2 + T2.δ_sc / 2) = -(T2.δ_sc / 2) := by
            rw [Rat.neg_add, ← Rat.add_assoc, Rat.add_neg_cancel, Rat.zero_add]
          rw [hhalf] at hsub
          rwa [hsub] at hB
        have hnegHalf : -(T2.δ_sc / 2) < 0 := by
          have hposHalf : (0 : Rat) < T2.δ_sc / 2 := by
            rw [Rat.div_def]; exact r_mp hδPos (Rat.not_le.mp fun h =>
              Rat.not_le.mpr (r_nlt 0 1 rfl) (by
                have := r_mr h (r_n0 2)
                rwa [Rat.zero_mul, Rat.inv_mul_cancel (2 : Rat) (by decide)] at this))
          rw [← Rat.not_le]; intro hge
          have h2 := r_ar (c := T2.δ_sc / 2) hge
          rw [Rat.zero_add, Rat.neg_add_cancel] at h2
          exact Rat.not_le.mpr hposHalf h2
        exact r_le_lt h1 hnegHalf
      have huj : f64ValRat uj = -f64ValRat cap := hujSpec.2.1 hβneg
      have hust : tier2KktSplit P T2.βstar T2.sStar gF jF = -capStar := by
        unfold tier2KktSplit; dsimp only
        rw [hKindEl, ite_eq_left hgwPos, ite_eq_right hpos, ite_eq_left hneg]
      rw [huj, hust] at hkkt
      have hsqEq : ratSq (-f64ValRat cap - -capStar) = ratSq (f64ValRat cap - capStar) := by
        rw [show -f64ValRat cap - -capStar = -(f64ValRat cap - capStar) by
          rw [Rat.sub_eq_add_neg, Rat.sub_eq_add_neg, Rat.neg_add, Rat.neg_neg]]
        unfold ratSq; rw [Rat.neg_mul, Rat.mul_neg, Rat.neg_neg]
      rw [hsqEq, Rat.neg_mul, Rat.neg_neg] at hkkt
      rw [huj, r_abs_of_neg hneg, Rat.mul_neg, Rat.neg_neg]
      exact r_tr hkkt (r_le_add_r hnnExtra)
  · have hβ0 : β jF = 0 := (hIdent gF).1 hKindEl hgwPos jF hj0 hj1 hZero
    obtain ⟨vm, hvmErr, hujEq⟩ := hujSpec.2.2 hβ0
    have hMargin := t2_elit_inactive_margin T2 gF hgwPos hβNear hEident hθNear jF hcapErr
    have hsoftBd : (ratSoftAsym (P.lamPos jF) (P.lamNeg jF) (P.xtVec θ jF - f64ValRat uj)).abs ≤
        T2.δ_w_v := by
      rw [hujEq]; unfold ratClamp
      have ⟨hvmLo, hvmHi⟩ := rat_abs_le_iff.mp hvmErr
      have ⟨hvLo, hvHi⟩ := rat_abs_le_iff.mp (Rat.le_refl (a := (P.xtVec θ jF -
        P.xtVec (P.res T2.βstar) jF).abs))
      have ⟨hcLo, hcHi⟩ := rat_abs_le_iff.mp (Rat.le_refl (a := (f64ValRat cap - capStar).abs))
      have hcomb1 : P.xtVec θ jF - f64ValRat cap ≤ P.lamPos jF := by
        have hA : P.xtVec θ jF - f64ValRat cap ≤
            P.xtVec (P.res T2.βstar) jF - capStar +
              ((P.xtVec θ jF - P.xtVec (P.res T2.βstar) jF).abs +
                (f64ValRat cap - capStar).abs) := by
          have hV := r_sub_le_iff.mp hvHi
          have hC : -f64ValRat cap ≤ -capStar + (f64ValRat cap - capStar).abs := by
            have h4 : capStar - (f64ValRat cap - capStar).abs ≤ f64ValRat cap := by
              have h0 := r_le_sub_iff.mp hcLo
              rwa [Rat.add_comm, ← Rat.sub_eq_add_neg] at h0
            have h5 := r_neg_le_neg h4
            rwa [Rat.sub_eq_add_neg, Rat.neg_add, Rat.neg_neg] at h5
          have hVC := r_add_le hV hC
          rwa [← Rat.sub_eq_add_neg, show (P.xtVec θ jF - P.xtVec (P.res T2.βstar) jF).abs +
              P.xtVec (P.res T2.βstar) jF + (-capStar + (f64ValRat cap - capStar).abs) =
            P.xtVec (P.res T2.βstar) jF - capStar +
              ((P.xtVec θ jF - P.xtVec (P.res T2.βstar) jF).abs +
                (f64ValRat cap - capStar).abs) by
              rw [Rat.sub_eq_add_neg (P.xtVec (P.res T2.βstar) jF)]; ac_rfl] at hVC
        have hB := r_tr hA (r_al hMargin)
        have hC := r_le_sub_iff.mp hhiV
        have hD := r_ar (c := -capStar) hC
        rw [show P.xtVec (P.res T2.βstar) jF + T2.δ_sc + -capStar =
            P.xtVec (P.res T2.βstar) jF - capStar + T2.δ_sc by rw [Rat.sub_eq_add_neg]; ac_rfl,
          show P.lamPos jF + capStar + -capStar = P.lamPos jF by
            rw [Rat.add_assoc, Rat.add_neg_cancel, Rat.add_zero]] at hD
        exact r_tr hB hD
      have hcomb2 : -P.lamNeg jF ≤ P.xtVec θ jF + f64ValRat cap := by
        have hV : P.xtVec (P.res T2.βstar) jF - (P.xtVec θ jF - P.xtVec (P.res T2.βstar) jF).abs ≤
            P.xtVec θ jF := by
          have := r_le_sub_iff.mp hvLo; rwa [Rat.add_comm, ← Rat.sub_eq_add_neg] at this
        have hC : capStar - (f64ValRat cap - capStar).abs ≤ f64ValRat cap := by
          have := r_le_sub_iff.mp hcLo; rwa [Rat.add_comm, ← Rat.sub_eq_add_neg] at this
        have hVC := r_add_le hV hC
        rw [show P.xtVec (P.res T2.βstar) jF - (P.xtVec θ jF - P.xtVec (P.res T2.βstar) jF).abs +
            (capStar - (f64ValRat cap - capStar).abs) =
          P.xtVec (P.res T2.βstar) jF + capStar -
            ((P.xtVec θ jF - P.xtVec (P.res T2.βstar) jF).abs +
              (f64ValRat cap - capStar).abs) by
            rw [Rat.sub_eq_add_neg (P.xtVec (P.res T2.βstar) jF),
              Rat.sub_eq_add_neg capStar,
              Rat.sub_eq_add_neg (P.xtVec (P.res T2.βstar) jF + capStar),
              Rat.neg_add]; ac_rfl] at hVC
        have h1 := r_tr (r_sub_le_sub Rat.le_refl hMargin) hVC
        have h2 := r_ar (c := -T2.δ_sc) (r_ar (c := capStar) hloV)
        rw [show -(P.lamNeg jF + capStar) + T2.δ_sc + capStar + -T2.δ_sc = -P.lamNeg jF by
            rw [Rat.neg_add,
              show -P.lamNeg jF + -capStar + T2.δ_sc + capStar + -T2.δ_sc =
                -P.lamNeg jF + (-capStar + capStar) + (T2.δ_sc + -T2.δ_sc) by ac_rfl,
              Rat.neg_add_cancel, Rat.add_neg_cancel, Rat.add_zero, Rat.add_zero],
          ← Rat.sub_eq_add_neg] at h2
        exact r_tr h2 h1
      have hlp := P.hlamPos jF; have hln := P.hlamNeg jF
      have hδwv0 := (t2_pow2_bounds T2).2.2.2.2.2.2.2.2.1
      have hsoftCase : ∀ u : Rat, (P.xtVec θ jF - u ≤ P.lamPos jF + T2.δ_w_v) →
          (-(P.lamNeg jF + T2.δ_w_v) ≤ P.xtVec θ jF - u) →
          (ratSoftAsym (P.lamPos jF) (P.lamNeg jF) (P.xtVec θ jF - u)).abs ≤ T2.δ_w_v := by
        intro u huHi huLo; unfold ratSoftAsym
        by_cases h1 : P.lamPos jF < P.xtVec θ jF - u
        · rw [ite_eq_left h1, rat_abs_of_nn (r_le_sub_iff.mpr (by
            rw [Rat.zero_add]; exact Rat.le_of_lt h1))]
          exact r_sub_le_iff.mpr (by rw [Rat.add_comm]; exact huHi)
        · rw [ite_eq_right h1]
          by_cases h2 : P.xtVec θ jF - u < -P.lamNeg jF
          · rw [ite_eq_left h2]
            have hneg : P.xtVec θ jF - u + P.lamNeg jF < 0 := by
              have := Rat.add_lt_add_right (c := P.lamNeg jF).mpr h2
              rwa [Rat.neg_add_cancel] at this
            rw [r_abs_of_neg hneg]
            have := r_neg_le_neg (r_ar (c := P.lamNeg jF) huLo)
            rwa [show -(-(P.lamNeg jF + T2.δ_w_v) + P.lamNeg jF) = T2.δ_w_v by
              rw [show -(P.lamNeg jF + T2.δ_w_v) = -P.lamNeg jF + -T2.δ_w_v from Rat.neg_add,
                show -P.lamNeg jF + -T2.δ_w_v + P.lamNeg jF =
                  (-P.lamNeg jF + P.lamNeg jF) + -T2.δ_w_v by ac_rfl,
                Rat.neg_add_cancel, Rat.zero_add, Rat.neg_neg]] at this
          · rw [ite_eq_right h2, show (0 : Rat).abs = 0 from by decide]; exact hδwv0
      by_cases hc1 : vm < -f64ValRat cap
      · rw [ite_eq_left hc1]
        refine hsoftCase (-f64ValRat cap) ?_ ?_
        · have h2 : P.xtVec θ jF - -f64ValRat cap ≤ T2.δ_w_v := by
            have hA : P.xtVec θ jF - vm ≤ T2.δ_w_v := by
              have := r_neg_le_neg hvmLo
              rwa [Rat.sub_eq_add_neg, Rat.neg_add, Rat.neg_neg, Rat.neg_neg, Rat.add_comm,
                ← Rat.sub_eq_add_neg] at this
            exact r_tr (r_sub_le_sub Rat.le_refl (Rat.le_of_lt hc1)) hA
          exact r_tr h2 (r_le_add_l hlp)
        · rw [Rat.sub_eq_add_neg, Rat.neg_neg, Rat.neg_add]
          have hA : -P.lamNeg jF + -T2.δ_w_v ≤ -P.lamNeg jF := by
            have := r_al (c := -P.lamNeg jF) (r_neg_le_neg hδwv0)
            rwa [Rat.neg_zero, Rat.add_zero] at this
          exact r_tr hA hcomb2
      · rw [ite_eq_right hc1]
        by_cases hc2 : f64ValRat cap < vm
        · rw [ite_eq_left hc2]
          refine hsoftCase (f64ValRat cap) (r_tr hcomb1 (r_le_add_r hδwv0)) ?_
          have hA : -T2.δ_w_v ≤ P.xtVec θ jF - f64ValRat cap := by
            have hB : -T2.δ_w_v ≤ P.xtVec θ jF - vm := by
              have := r_neg_le_neg hvmHi
              rwa [Rat.sub_eq_add_neg, Rat.neg_add, Rat.neg_neg, Rat.add_comm,
                ← Rat.sub_eq_add_neg] at this
            exact r_tr hB (r_sub_le_sub Rat.le_refl (Rat.le_of_lt hc2))
          rw [Rat.neg_add]
          have hB : -P.lamNeg jF + -T2.δ_w_v ≤ -T2.δ_w_v := by
            have := r_ar (c := -T2.δ_w_v) (r_neg_le_neg hln)
            rwa [Rat.neg_zero, Rat.zero_add] at this
          exact r_tr hB hA
        · rw [ite_eq_right hc2]
          refine hsoftCase vm ?_ ?_
          · have hA : P.xtVec θ jF - vm ≤ T2.δ_w_v := by
              have := r_neg_le_neg hvmLo
              rwa [Rat.sub_eq_add_neg, Rat.neg_add, Rat.neg_neg, Rat.neg_neg, Rat.add_comm,
                ← Rat.sub_eq_add_neg] at this
            exact r_tr hA (r_le_add_l hlp)
          · have hA : -T2.δ_w_v ≤ P.xtVec θ jF - vm := by
              have := r_neg_le_neg hvmHi
              rwa [Rat.sub_eq_add_neg, Rat.neg_add, Rat.neg_neg, Rat.add_comm,
                ← Rat.sub_eq_add_neg] at this
            rw [Rat.neg_add]
            have hB : -P.lamNeg jF + -T2.δ_w_v ≤ -T2.δ_w_v := by
              have := r_ar (c := -T2.δ_w_v) (r_neg_le_neg hln)
              rwa [Rat.neg_zero, Rat.zero_add] at this
            exact r_tr hB hA
    have hconj := t2_optConjCoord_le_softSq_div_two_rho T2 jF (P.xtVec θ jF - f64ValRat uj)
    have hsqLe : ratSq (ratSoftAsym (P.lamPos jF) (P.lamNeg jF) (P.xtVec θ jF - f64ValRat uj)) ≤
        4 * ratSq (2 * T2.δ_w_v) := by
      have hδwv0 := (t2_pow2_bounds T2).2.2.2.2.2.2.2.2.1
      have h1 : ratSq (ratSoftAsym (P.lamPos jF) (P.lamNeg jF) (P.xtVec θ jF - f64ValRat uj)) ≤
          ratSq T2.δ_w_v :=
        rat_sq_le_sq_of_abs_le (by rw [rat_abs_of_nn hδwv0]; exact hsoftBd)
      have h2 : ratSq T2.δ_w_v ≤ 4 * ratSq (2 * T2.δ_w_v) := by
        rw [r_sq_mul, show ratSq (2 : Rat) = 4 by unfold ratSq; exact r_nmul 2 2 4 rfl,
          ← Rat.mul_assoc, r_nmul 4 4 16 rfl]
        exact r_le_scale (r_nle 1 16 rfl) (ratSq_nonneg _)
      exact r_tr h1 h2
    have hdivLe : ratSq (ratSoftAsym (P.lamPos jF) (P.lamNeg jF) (P.xtVec θ jF -
        f64ValRat uj)) / (2 * P.rho jF) ≤
        (4 * ratSq (2 * T2.δ_w_v)) / T2.R.ρMin := by
      have h2ρ : T2.R.ρMin ≤ 2 * P.rho jF :=
        r_tr (T2.R.hrhoLo jF) (r_le_scale (r_nle 1 2 rfl) (Rat.le_of_lt (T2.hρPos jF)))
      exact r_tr (r_div_le hsqLe (r_mp (r_nlt 0 2 rfl) (T2.hρPos jF)))
        (r_div_anti T2.R.hρMinPos h2ρ (r_mn (r_n0 4) (ratSq_nonneg _)))
    have hpen0 : P.penCoord jF (T2.βstar jF) = 0 := by
      rw [hZero]; unfold UnifiedProb.penCoord ratPosPart ratNegPart ratSq
      rw [ite_eq_left Rat.le_refl, ite_eq_left Rat.le_refl, Rat.neg_zero, Rat.mul_zero,
        Rat.mul_zero, Rat.mul_zero, Rat.mul_zero, Rat.add_zero, Rat.add_zero]
    have hCglobNN : 0 ≤ T2.C_coord_global * (normSq (vecSub β T2.βstar) +
        normSq (vecSub θ (P.res β))) := by
      refine r_mn ?_ (r_an (normSq_nonneg _) (normSq_nonneg _))
      unfold Tier2DualGapRegime.C_coord_global
      exact r_div_nn (r_mn (r_mn (r_mn (r_n0 4) r_nn) (ratSq_nonneg _))
        (r_an r_nn (r_mn (r_mn r_nn r_nn) (ratSq_nonneg _)))) T2.R.hρMinPos
    have hcapSqNN : 0 ≤ ratSq (f64ValRat cap - capStar) / T2.R.ρMin :=
      r_div_nn (ratSq_nonneg _) T2.R.hρMinPos
    rw [hpen0, hZero, show (0 : Rat).abs = 0 from by decide, Rat.zero_mul, Rat.mul_zero,
      Rat.zero_add, Rat.sub_eq_add_neg, Rat.neg_zero, Rat.add_zero, Rat.zero_add]
    exact r_tr (r_tr hconj hdivLe) (r_le_add_l (r_an hCglobNN hcapSqNN))

public theorem t2_elit_fp_blk_le {P : UnifiedProb} (T2 : Tier2DualGapRegime P)
    (gF : Fin P.effNg) (hKindEl : P.gKind gF = .elitist) (hgwPos : 0 < P.gWeight gF) :
    let pb := (P.p : Rat) * T2.R.M_β
    let δcap := 4 * (P.p : Rat) * u64 * (T2.R.M_w * pb) + 4 * (P.p : Rat) * (T2.R.M_w + 1) * eta64
    28 * u64 * (T2.M_h1 + 1) + 4 * eta64 / T2.R.wMin + 4 * eta64 +
      4 * u64 * ((5 / 2) * T2.M_conj_t2) + 4 * eta64 +
      2 * pb * δcap + ratSq δcap / (2 * T2.R.wMin) + (2 * (P.p : Rat) * ratSq δcap) / T2.R.ρMin ≤
      T2.E_blk_dual_fp := by
  intro pb δcap
  obtain ⟨_, _, _, _, hMu0, _, _, _, _, _, _, _, _, _, hMh10, _, hMconj0, _⟩ := t2_pow2_bounds T2
  have hwMinPos := T2.R.hwMinPos
  have hgwLo : T2.R.wMin ≤ P.gWeight gF := T2.hElitGwLo gF hKindEl hgwPos
  have hgwUb : P.gWeight gF ≤ T2.R.M_w := T2.R.hgwHi gF
  have hp20 : (P.p : Rat) ≤ pow2Z 20 := dim_le_pow2Z20_z P.hp.2
  have hpbNN : 0 ≤ pb := r_mn r_nn T2.R.hMβ
  have hMwPbLeMu : T2.R.M_w * pb ≤ T2.M_u := by
    unfold Tier2DualGapRegime.M_u; dsimp only [pb]
    have h1 : T2.R.M_w * ((P.p : Rat) * T2.R.M_β) ≤
        (P.p : Rat) * T2.R.M_w * T2.R.M_β + T2.R.M_w + T2.boxReg.M_dual_v + 1 := by
      rw [show T2.R.M_w * ((P.p : Rat) * T2.R.M_β) = (P.p : Rat) * T2.R.M_w * T2.R.M_β by ac_rfl]
      exact r_tr (r_le_add_r T2.R.hMw) (r_tr (r_le_add_r T2.boxReg.M_dual_v_nonneg)
        (r_le_add_r (r_n0 1)))
    exact r_tr h1 (r_le_scale (r_nle 1 2 rfl)
      (r_an (r_an (r_an (r_mn (r_mn r_nn T2.R.hMw) T2.R.hMβ) T2.R.hMw)
        T2.boxReg.M_dual_v_nonneg) r_nn))
  have hMwPbSq : ratSq (T2.R.M_w * pb) / (2 * T2.R.wMin) ≤ T2.M_h1 := by
    unfold Tier2DualGapRegime.M_h1
    exact r_div_le (rat_sq_le_sq_of_abs_le (by
      rw [rat_abs_of_nn (r_mn T2.R.hMw hpbNN), rat_abs_of_nn hMu0]; exact hMwPbLeMu))
      (r_mp (r_nlt 0 2 rfl) hwMinPos)
  have hMh1Ge : T2.R.M_w * ratSq pb ≤ 2 * T2.M_h1 := by
    have hMpos : 0 < T2.R.M_w := r_lt_le hwMinPos (r_tr hgwLo hgwUb)
    have h3 := r_div_anti (r_mp (r_nlt 0 2 rfl) hwMinPos)
      (r_ml (r_tr hgwLo hgwUb) (r_n0 2)) (ratSq_nonneg (T2.R.M_w * pb))
    have h4 : ratSq (T2.R.M_w * pb) / (2 * T2.R.M_w) = (1 / 2) * (T2.R.M_w * ratSq pb) := by
      have hne : T2.R.M_w ≠ 0 := r_ne_of_pos hMpos
      rw [r_sq_mul, Rat.div_def, r_inv_mul (by decide : (2 : Rat) ≠ 0) hne,
        Rat.div_def (1 : Rat) 2, Rat.one_mul,
        show ratSq T2.R.M_w * ratSq pb * ((2 : Rat)⁻¹ * T2.R.M_w⁻¹) =
          (2 : Rat)⁻¹ * ((T2.R.M_w * T2.R.M_w⁻¹) * (T2.R.M_w * ratSq pb)) by
            unfold ratSq; ac_rfl,
        Rat.mul_inv_cancel T2.R.M_w hne, Rat.one_mul]
    rw [h4] at h3
    have h5 := r_ml (r_tr h3 hMwPbSq) (r_n0 2)
    rwa [← Rat.mul_assoc, r_nmul_q 2 1 2 1 rfl, Rat.one_mul] at h5
  have h2pbδ : 2 * pb * δcap ≤ 16 * (P.p : Rat) * u64 * T2.M_h1 +
      8 * (P.p : Rat) * (T2.R.M_w + 1) * (pb + 1) * eta64 := by
    dsimp only [δcap]; rw [Rat.mul_add (2 * pb)]
    have hA : 2 * pb * (4 * (P.p : Rat) * u64 * (T2.R.M_w * pb)) ≤
        16 * (P.p : Rat) * u64 * T2.M_h1 := by
      rw [show 2 * pb * (4 * (P.p : Rat) * u64 * (T2.R.M_w * pb)) =
          ((2 * 4) * (P.p : Rat) * u64) * (T2.R.M_w * ratSq pb) by unfold ratSq; ac_rfl,
        r_nmul 2 4 8 rfl]
      have h1 := r_ml hMh1Ge (r_mn (r_mn (r_n0 8) (r_nn (n := P.p))) r_u64_nn)
      rwa [show 8 * (P.p : Rat) * u64 * (2 * T2.M_h1) =
        (8 * 2) * (P.p : Rat) * u64 * T2.M_h1 by ac_rfl, r_nmul 8 2 16 rfl] at h1
    have hB : 2 * pb * (4 * (P.p : Rat) * (T2.R.M_w + 1) * eta64) ≤
        8 * (P.p : Rat) * (T2.R.M_w + 1) * (pb + 1) * eta64 := by
      rw [show 2 * pb * (4 * (P.p : Rat) * (T2.R.M_w + 1) * eta64) =
          pb * ((2 * 4) * (P.p : Rat) * (T2.R.M_w + 1) * eta64) by ac_rfl,
        r_nmul 2 4 8 rfl,
        show 8 * (P.p : Rat) * (T2.R.M_w + 1) * (pb + 1) * eta64 =
          (pb + 1) * (8 * (P.p : Rat) * (T2.R.M_w + 1) * eta64) by ac_rfl]
      exact r_mr (r_le_add_r (r_n0 1))
        (r_mn (r_mn (r_mn (r_n0 8) r_nn) (r_an T2.R.hMw r_nn)) r_eta_nn)
    exact r_add_le hA hB
  have h4p22 : 4 * (P.p : Rat) ≤ pow2Z 22 :=
    r_tr (r_ml hp20 (r_n0 4)) (p2_nat_mul_le 4 2 20 22 rfl rfl)
  have h4pu : 4 * (P.p : Rat) * u64 ≤ 1 / 4 :=
    r_tr (p2_mul_le (c := -31) (r_mn (r_n0 4) r_nn) r_u64_nn h4p22 u64_le_pow2Z_z rfl)
      (p2_le_frac (-31) 12 1 4 rfl rfl)
  have hMw1 : T2.R.M_w + 1 ≤ pow2Z 101 :=
    p2_sum1 100 T2.R.hNoOverflow.2.2.2.2.2.1 (p2_one_le (b := 100) rfl) rfl rfl
  have h4pe : 4 * (P.p : Rat) * (T2.R.M_w + 1) * eta64 ≤ 1 / 4 :=
    r_tr (p2_mul_le (c := -952) (r_mn (r_mn (r_n0 4) r_nn) (r_an T2.R.hMw r_nn)) r_eta_nn
      (p2_mul_le (c := 123) (r_mn (r_n0 4) r_nn) (r_an T2.R.hMw r_nn) h4p22 hMw1 rfl)
      eta64_le_pow2Z_z rfl) (p2_le_frac (-952) 12 1 4 rfl rfl)
  have hδsqSplit : ratSq δcap ≤ 2 * ratSq (4 * (P.p : Rat) * u64 * (T2.R.M_w * pb)) +
      2 * ratSq (4 * (P.p : Rat) * (T2.R.M_w + 1) * eta64) := r_sq_add_le _ _
  have hδsqA : 2 * ratSq (4 * (P.p : Rat) * u64 * (T2.R.M_w * pb)) ≤
      8 * (P.p : Rat) * u64 * ratSq T2.R.M_w * ratSq pb := by
    rw [r_sq_mul (4 * (P.p : Rat) * u64) (T2.R.M_w * pb), r_sq_mul T2.R.M_w pb]
    have h1 : 2 * ratSq (4 * (P.p : Rat) * u64) ≤ 8 * (P.p : Rat) * u64 := by
      unfold ratSq
      have hA := r_ml (r_mr h4pu (r_mn (r_mn (r_n0 4) (r_nn (n := P.p))) r_u64_nn)) (r_n0 2)
      rw [show 2 * ((1 / 4) * (4 * (P.p : Rat) * u64)) =
          ((2 * (1 / 4)) * 4) * ((P.p : Rat) * u64) by ac_rfl,
        show (2 : Rat) * (1 / 4) * 4 = 2 by
          rw [Rat.mul_assoc 2, r_qmul_n 1 4 4 1 rfl, Rat.mul_one]] at hA
      exact r_tr hA (by
        rw [show 8 * (P.p : Rat) * u64 = 8 * ((P.p : Rat) * u64) by ac_rfl]
        exact r_mr (r_nle 2 8 rfl) (r_mn r_nn r_u64_nn))
    rw [show 2 * (ratSq (4 * (P.p : Rat) * u64) * (ratSq T2.R.M_w * ratSq pb)) =
        (2 * ratSq (4 * (P.p : Rat) * u64)) * (ratSq T2.R.M_w * ratSq pb) by ac_rfl,
      show 8 * (P.p : Rat) * u64 * ratSq T2.R.M_w * ratSq pb =
        (8 * (P.p : Rat) * u64) * (ratSq T2.R.M_w * ratSq pb) by ac_rfl]
    exact r_mr h1 (r_mn (ratSq_nonneg _) (ratSq_nonneg _))
  have hδsqB : 2 * ratSq (4 * (P.p : Rat) * (T2.R.M_w + 1) * eta64) ≤
      8 * (P.p : Rat) * (T2.R.M_w + 1) * eta64 := by
    unfold ratSq
    have hnn : 0 ≤ 4 * (P.p : Rat) * (T2.R.M_w + 1) * eta64 :=
      r_mn (r_mn (r_mn (r_n0 4) r_nn) (r_an T2.R.hMw r_nn)) r_eta_nn
    have h1 := r_ml (r_mr h4pe hnn) (r_n0 2)
    refine r_tr h1 ?_
    rw [show 2 * ((1 / 4) * (4 * (P.p : Rat) * (T2.R.M_w + 1) * eta64)) =
        ((1 / 4 * 4) * 2) * ((P.p : Rat) * (T2.R.M_w + 1) * eta64) by ac_rfl,
      r_qmul_n 1 4 4 1 rfl, Rat.one_mul,
      show 8 * (P.p : Rat) * (T2.R.M_w + 1) * eta64 =
        8 * ((P.p : Rat) * (T2.R.M_w + 1) * eta64) by ac_rfl]
    exact r_mr (r_nle 2 8 rfl) (r_mn (r_mn r_nn (r_an T2.R.hMw r_nn)) r_eta_nn)
  have hδsq : ratSq δcap ≤ 8 * (P.p : Rat) * u64 * ratSq T2.R.M_w * ratSq pb +
      8 * (P.p : Rat) * (T2.R.M_w + 1) * eta64 := r_tr hδsqSplit (r_add_le hδsqA hδsqB)
  have hδsqW : ratSq δcap / (2 * T2.R.wMin) ≤
      8 * (P.p : Rat) * u64 * T2.M_h1 + 4 * (P.p : Rat) * (T2.R.M_w + 1) * eta64 / T2.R.wMin := by
    have h1 := r_div_le hδsq (r_mp (r_nlt 0 2 rfl) hwMinPos)
    rw [r_add_div] at h1
    have hA : (8 * (P.p : Rat) * u64 * ratSq T2.R.M_w * ratSq pb) / (2 * T2.R.wMin) ≤
        8 * (P.p : Rat) * u64 * T2.M_h1 := by
      rw [show (8 * (P.p : Rat) * u64 * ratSq T2.R.M_w * ratSq pb) / (2 * T2.R.wMin) =
        (8 * (P.p : Rat) * u64) * (ratSq (T2.R.M_w * pb) / (2 * T2.R.wMin)) by
          rw [r_sq_mul T2.R.M_w pb, r_mul_div]; ac_rfl]
      exact r_ml hMwPbSq (r_mn (r_mn (r_n0 8) r_nn) r_u64_nn)
    have hB : (8 * (P.p : Rat) * (T2.R.M_w + 1) * eta64) / (2 * T2.R.wMin) =
        4 * (P.p : Rat) * (T2.R.M_w + 1) * eta64 / T2.R.wMin := by
      rw [Rat.div_def, Rat.div_def, r_inv_mul (by decide : (2 : Rat) ≠ 0) (r_ne_of_pos hwMinPos),
        show 8 * (P.p : Rat) * (T2.R.M_w + 1) * eta64 * ((2 : Rat)⁻¹ * T2.R.wMin⁻¹) =
          ((8 : Rat) / 2) * (P.p : Rat) * (T2.R.M_w + 1) * eta64 * T2.R.wMin⁻¹ by
            rw [Rat.div_def (8 : Rat) 2]; ac_rfl,
        r_qeq_n 8 2 4 rfl]
    exact r_tr h1 (hB ▸ r_ar hA)
  have hδsqRho : (2 * (P.p : Rat) * ratSq δcap) / T2.R.ρMin ≤
      (64 * (P.p : Rat) * u64 * ratSq T2.R.M_w * ratSq (pb + 1)) / T2.R.ρMin +
      (16 * (P.p : Rat) * (P.p : Rat) * (T2.R.M_w + 1) * eta64) / T2.R.ρMin := by
    have hp2u : (P.p : Rat) * (P.p : Rat) * u64 ≤ 1 :=
      r_tr (p2_mul_le (c := -13) (r_mn r_nn r_nn) r_u64_nn
        (p2_mul_le (c := 40) r_nn r_nn hp20 hp20 rfl) u64_le_pow2Z_z rfl) (p2_le_one rfl)
    have hA : 2 * (P.p : Rat) * (2 * ratSq (4 * (P.p : Rat) * u64 * (T2.R.M_w * pb))) ≤
        64 * (P.p : Rat) * u64 * ratSq T2.R.M_w * ratSq (pb + 1) := by
      have hpbSq : ratSq pb ≤ ratSq (pb + 1) :=
        rat_sq_le_sq_of_abs_le (by
          rw [rat_abs_of_nn hpbNN, rat_abs_of_nn (r_an hpbNN (r_n0 1))]
          exact r_le_add_r (r_n0 1))
      rw [r_sq_mul, r_sq_mul, r_sq_mul, r_sq_mul,
        show ratSq (4 : Rat) = 16 by unfold ratSq; exact r_nmul 4 4 16 rfl,
        show 2 * (P.p : Rat) * (2 * (16 * ratSq (P.p : Rat) * ratSq u64 *
            (ratSq T2.R.M_w * ratSq pb))) =
          ((P.p : Rat) * (P.p : Rat) * u64) *
            (((2 * 2) * 16) * (P.p : Rat) * u64 * ratSq T2.R.M_w * ratSq pb) by
              unfold ratSq; ac_rfl,
        r_nmul 2 2 4 rfl, r_nmul 4 16 64 rfl]
      exact r_tr (r_scale_le hp2u (r_mn (r_mn (r_mn (r_mn (r_n0 64) r_nn) r_u64_nn)
        (ratSq_nonneg _)) (ratSq_nonneg _)))
        (r_ml hpbSq (r_mn (r_mn (r_mn (r_n0 64) r_nn) r_u64_nn) (ratSq_nonneg _)))
    have hB : 2 * (P.p : Rat) * (2 * ratSq (4 * (P.p : Rat) * (T2.R.M_w + 1) * eta64)) ≤
        16 * (P.p : Rat) * (P.p : Rat) * (T2.R.M_w + 1) * eta64 := by
      have h1 := r_ml hδsqB (r_mn (r_n0 2) (r_nn (n := P.p)))
      rwa [show 2 * (P.p : Rat) * (8 * (P.p : Rat) * (T2.R.M_w + 1) * eta64) =
        (2 * 8) * (P.p : Rat) * (P.p : Rat) * (T2.R.M_w + 1) * eta64 by ac_rfl,
        r_nmul 2 8 16 rfl] at h1
    have hC := r_ml hδsqSplit (r_mn (r_n0 2) (r_nn (n := P.p)))
    rw [Rat.mul_add (2 * (P.p : Rat))] at hC
    have hD := r_div_le (r_tr hC (r_add_le hA hB)) T2.R.hρMinPos
    rwa [r_add_div] at hD
  have hTinyEtaBlk : 4 * eta64 / T2.R.wMin + 4 * eta64 + 4 * eta64 +
      8 * (P.p : Rat) * (T2.R.M_w + 1) * (pb + 1) * eta64 +
      4 * (P.p : Rat) * (T2.R.M_w + 1) * eta64 / T2.R.wMin +
      (16 * (P.p : Rat) * (P.p : Rat) * (T2.R.M_w + 1) * eta64) / T2.R.ρMin ≤ u64 := by
    have hpb120 : pb ≤ pow2Z 120 := p2_mul_le r_nn T2.R.hMβ hp20 T2.R.hNoOverflow.2.2.1 rfl
    have hpb1 : pb + 1 ≤ pow2Z 121 := p2_sum1 120 hpb120 (p2_one_le (b := 120) rfl) rfl rfl
    have hinvW : 1 / T2.R.wMin ≤ pow2Z 100 :=
      p2_inv_le (r_tr (p2_le (a := -100) rfl) T2.R.hNoOverflow.2.2.2.2.2.2.2.1) rfl
    have hinvR : 1 / T2.R.ρMin ≤ pow2Z 100 :=
      p2_inv_le (r_tr (p2_le (a := -100) rfl) T2.R.hNoOverflow.2.2.2.2.2.2.1) rfl
    have hC : 4 / T2.R.wMin + 8 + 8 * (P.p : Rat) * (T2.R.M_w + 1) * (pb + 1) +
        4 * (P.p : Rat) * (T2.R.M_w + 1) / T2.R.wMin +
        16 * (P.p : Rat) * (P.p : Rat) * (T2.R.M_w + 1) / T2.R.ρMin ≤ pow2Z 300 := by
      have t1 : 4 / T2.R.wMin ≤ pow2Z 102 := by
        rw [show 4 / T2.R.wMin = 4 * (1 / T2.R.wMin) by rw [r_mul_div, Rat.mul_one]]
        exact r_tr (r_ml hinvW (r_n0 4)) (p2_nat_mul_le 4 2 100 102 rfl rfl)
      have t2 : (8 : Rat) ≤ pow2Z 102 := by
        rw [show (8 : Rat) = pow2Z ((3 : Nat) : Int) by rw [pow2Z_nat_eq 3]; rfl]
        exact p2_le rfl
      have hpmw : (P.p : Rat) * (T2.R.M_w + 1) ≤ pow2Z 121 :=
        p2_mul_le r_nn (r_an T2.R.hMw r_nn) hp20 hMw1 rfl
      have t3 : 8 * (P.p : Rat) * (T2.R.M_w + 1) * (pb + 1) ≤ pow2Z 245 := by
        rw [show 8 * (P.p : Rat) * (T2.R.M_w + 1) * (pb + 1) =
          8 * (((P.p : Rat) * (T2.R.M_w + 1)) * (pb + 1)) by ac_rfl]
        exact r_tr (r_ml (p2_mul_le (c := 242) (r_mn r_nn (r_an T2.R.hMw r_nn)) (r_an hpbNN r_nn)
          hpmw hpb1 rfl) (r_n0 8)) (p2_nat_mul_le 8 3 242 245 rfl rfl)
      have t4 : 4 * (P.p : Rat) * (T2.R.M_w + 1) / T2.R.wMin ≤ pow2Z 223 := by
        rw [show 4 * (P.p : Rat) * (T2.R.M_w + 1) / T2.R.wMin =
          4 * (((P.p : Rat) * (T2.R.M_w + 1)) * (1 / T2.R.wMin)) by
            rw [r_mul_div, r_mul_div, Rat.mul_one, Rat.mul_assoc 4]]
        exact r_tr (r_ml (p2_mul_le (c := 221) (r_mn r_nn (r_an T2.R.hMw r_nn))
          (r_div_nn r_nn hwMinPos) hpmw hinvW rfl) (r_n0 4)) (p2_nat_mul_le 4 2 221 223 rfl rfl)
      have t5 : 16 * (P.p : Rat) * (P.p : Rat) * (T2.R.M_w + 1) / T2.R.ρMin ≤ pow2Z 245 := by
        rw [show 16 * (P.p : Rat) * (P.p : Rat) * (T2.R.M_w + 1) / T2.R.ρMin =
          16 * (((P.p : Rat) * ((P.p : Rat) * (T2.R.M_w + 1))) * (1 / T2.R.ρMin)) by
            rw [r_mul_div, r_mul_div, Rat.mul_one]; ac_rfl]
        exact r_tr (r_ml (p2_mul_le (c := 241) (r_mn r_nn (r_mn r_nn (r_an T2.R.hMw r_nn)))
          (r_div_nn r_nn T2.R.hρMinPos)
          (p2_mul_le (c := 141) r_nn (r_mn r_nn (r_an T2.R.hMw r_nn)) hp20 hpmw rfl) hinvR rfl)
          (r_n0 16)) (p2_nat_mul_le 16 4 241 245 rfl rfl)
      have s12 := p2_sum1 102 t1 t2 rfl rfl
      have s123 := p2_sum1 245 s12 t3 rfl rfl
      have s1234 := p2_sum1 246 s123 t4 rfl rfl
      exact p2_sum_le (k := 247) s1234 t5 rfl rfl rfl
    have hm := r_mr hC r_eta_nn
    have h300e : pow2Z 300 * eta64 ≤ u64 :=
      p2_mul_le (Rat.le_of_lt (pow2Z_pos 300)) r_eta_nn Rat.le_refl eta64_le_pow2Z_z rfl
    have heq : (4 / T2.R.wMin + 8 + 8 * (P.p : Rat) * (T2.R.M_w + 1) * (pb + 1) +
        4 * (P.p : Rat) * (T2.R.M_w + 1) / T2.R.wMin +
        16 * (P.p : Rat) * (P.p : Rat) * (T2.R.M_w + 1) / T2.R.ρMin) * eta64 =
      4 * eta64 / T2.R.wMin + 4 * eta64 + 4 * eta64 +
        8 * (P.p : Rat) * (T2.R.M_w + 1) * (pb + 1) * eta64 +
        4 * (P.p : Rat) * (T2.R.M_w + 1) * eta64 / T2.R.wMin +
        (16 * (P.p : Rat) * (P.p : Rat) * (T2.R.M_w + 1) * eta64) / T2.R.ρMin := by
      rw [Rat.add_mul (4 / T2.R.wMin + 8 + _ + _), Rat.add_mul (4 / T2.R.wMin + 8 + _),
        Rat.add_mul (4 / T2.R.wMin + 8), Rat.add_mul (4 / T2.R.wMin) 8, ← r_nadd 4 4 8 rfl,
        Rat.add_mul (4 : Rat) 4, r_div_mul, r_div_mul, r_div_mul]; ac_rfl
    rw [heq] at hm; exact r_tr hm h300e
  unfold Tier2DualGapRegime.E_blk_dual_fp
  have hδ2 : 0 < ratSq T2.δ_sc := r_mp T2.hsc.1 T2.hsc.1
  have hnnA := r_div_nn (r_mn (r_mn (r_mn (r_mn (r_n0 4096) r_nn) r_nn) r_u64_nn)
    (r_mn T2.R.hMw (ratSq_nonneg ((P.p : Rat) * T2.R.M_β + 1))) |> fun h => by
      rwa [show 4096 * (P.p : Rat) * (P.p : Rat) * u64 *
          (T2.R.M_w * ratSq ((P.p : Rat) * T2.R.M_β + 1)) =
        4096 * (P.p : Rat) * (P.p : Rat) * u64 * T2.R.M_w *
          ratSq ((P.p : Rat) * T2.R.M_β + 1) by ac_rfl] at h)
    T2.hsc.1
  have hnnB := r_div_nn (r_mn (r_mn (r_mn (r_n0 2097152) r_u64_nn) (ratSq_nonneg T2.R.M_w))
    (ratSq_nonneg ((P.p : Rat) * T2.R.M_β + 1))) (r_mp T2.R.hρMinPos hδ2)
  have hnnC := r_div_nn (r_mn (r_mn (r_mn (r_n0 65536) (r_an (r_nn (n := P.p)) (r_n0 1)))
    (r_an (r_an (r_an (ratSq_nonneg T2.R.M_w) T2.R.hMw) T2.R.hMβ) (r_n0 1))) r_eta_nn)
    (r_mp (r_mp hwMinPos T2.R.hρMinPos) hδ2)
  have hnnD := r_div_nn (r_mn (r_mn (r_mn (r_n0 65536) (r_an (r_nn (n := P.p)) (r_n0 1)))
    (r_an (r_an T2.R.hMw T2.R.hMβ) (r_n0 1))) r_eta_nn) (r_mp hwMinPos T2.R.hρMinPos)
  have hMain : 28 * u64 * (T2.M_h1 + 1) + 4 * u64 * ((5 / 2) * T2.M_conj_t2) +
      16 * (P.p : Rat) * u64 * T2.M_h1 + 8 * (P.p : Rat) * u64 * T2.M_h1 + u64 ≤
      64 * ((P.p : Rat) + 1) * u64 * (T2.M_h1 + T2.M_conj_t2 + 1) := by
    rw [show 28 * u64 * (T2.M_h1 + 1) + 4 * u64 * ((5 / 2) * T2.M_conj_t2) +
        16 * (P.p : Rat) * u64 * T2.M_h1 + 8 * (P.p : Rat) * u64 * T2.M_h1 + u64 =
      (16 + 8) * ((P.p : Rat) * u64 * T2.M_h1) + 28 * (u64 * T2.M_h1) +
        ((5 / 2 * 4) * (u64 * T2.M_conj_t2)) + (28 + 1) * u64 by
          rw [Rat.mul_add (28 * u64), Rat.mul_one, Rat.add_mul (16 : Rat) 8,
            Rat.add_mul (28 : Rat) 1, Rat.one_mul]; ac_rfl,
      r_nadd 16 8 24 rfl, r_qmul_n 5 2 4 10 rfl, r_nadd 28 1 29 rfl,
      show 64 * ((P.p : Rat) + 1) * u64 * (T2.M_h1 + T2.M_conj_t2 + 1) =
        (64 * ((P.p : Rat) * u64 * T2.M_h1) + 64 * (u64 * T2.M_h1) +
          64 * (u64 * T2.M_conj_t2) + 64 * u64) +
        (64 * ((P.p : Rat) * u64 * T2.M_conj_t2) + 64 * ((P.p : Rat) * u64)) by
          rw [Rat.mul_add 64, Rat.mul_one, Rat.add_mul (64 * (P.p : Rat)) 64,
            Rat.add_mul (64 * (P.p : Rat) * u64), Rat.mul_add (64 * (P.p : Rat) * u64),
            Rat.mul_add (64 * (P.p : Rat) * u64), Rat.mul_one,
            Rat.mul_add (64 * u64), Rat.mul_add (64 * u64), Rat.mul_one,
            Rat.mul_assoc 64 (P.p : Rat) u64]; ac_rfl]
    refine r_tr (r_add_le (r_add3_le
      (r_mr (r_nle 24 64 rfl) (r_mn (r_mn r_nn r_u64_nn) hMh10))
      (r_mr (r_nle 28 64 rfl) (r_mn r_u64_nn hMh10))
      (r_mr (r_nle 10 64 rfl) (r_mn r_u64_nn hMconj0)))
      (r_mr (r_nle 29 64 rfl) r_u64_nn))
      (r_le_add_r (r_an (r_mn (r_n0 64) (r_mn (r_mn r_nn r_u64_nn) hMconj0))
        (r_mn (r_n0 64) (r_mn r_nn r_u64_nn))))
  have hStep := r_add3_le (r_ar (c := 28 * u64 * (T2.M_h1 + 1) + 4 * eta64 / T2.R.wMin + 4 * eta64 +
      4 * u64 * ((5 / 2) * T2.M_conj_t2) + 4 * eta64) (Rat.le_refl (a := (0 : Rat))) |> fun _ =>
      r_al (c := 28 * u64 * (T2.M_h1 + 1) + 4 * eta64 / T2.R.wMin + 4 * eta64 +
        4 * u64 * ((5 / 2) * T2.M_conj_t2) + 4 * eta64) h2pbδ) hδsqW hδsqRho
  have hComb : 28 * u64 * (T2.M_h1 + 1) + 4 * eta64 / T2.R.wMin + 4 * eta64 +
      4 * u64 * ((5 / 2) * T2.M_conj_t2) + 4 * eta64 +
      2 * pb * δcap + ratSq δcap / (2 * T2.R.wMin) + (2 * (P.p : Rat) * ratSq δcap) / T2.R.ρMin ≤
      64 * ((P.p : Rat) + 1) * u64 * (T2.M_h1 + T2.M_conj_t2 + 1) +
        (64 * (P.p : Rat) * u64 * ratSq T2.R.M_w * ratSq (pb + 1)) / T2.R.ρMin := by
    refine r_tr hStep ?_
    rw [show 28 * u64 * (T2.M_h1 + 1) + 4 * eta64 / T2.R.wMin + 4 * eta64 +
          4 * u64 * ((5 / 2) * T2.M_conj_t2) + 4 * eta64 +
          (16 * (P.p : Rat) * u64 * T2.M_h1 + 8 * (P.p : Rat) * (T2.R.M_w + 1) * (pb + 1) * eta64) +
          (8 * (P.p : Rat) * u64 * T2.M_h1 + 4 * (P.p : Rat) * (T2.R.M_w + 1) * eta64 / T2.R.wMin) +
          ((64 * (P.p : Rat) * u64 * ratSq T2.R.M_w * ratSq (pb + 1)) / T2.R.ρMin +
            (16 * (P.p : Rat) * (P.p : Rat) * (T2.R.M_w + 1) * eta64) / T2.R.ρMin) =
        (28 * u64 * (T2.M_h1 + 1) + 4 * u64 * ((5 / 2) * T2.M_conj_t2) +
          16 * (P.p : Rat) * u64 * T2.M_h1 + 8 * (P.p : Rat) * u64 * T2.M_h1) +
        (4 * eta64 / T2.R.wMin + 4 * eta64 + 4 * eta64 +
          8 * (P.p : Rat) * (T2.R.M_w + 1) * (pb + 1) * eta64 +
          4 * (P.p : Rat) * (T2.R.M_w + 1) * eta64 / T2.R.wMin +
          (16 * (P.p : Rat) * (P.p : Rat) * (T2.R.M_w + 1) * eta64) / T2.R.ρMin) +
        (64 * (P.p : Rat) * u64 * ratSq T2.R.M_w * ratSq (pb + 1)) / T2.R.ρMin by ac_rfl]
    exact r_ar (r_tr (r_al hTinyEtaBlk) hMain)
  refine r_tr hComb ?_
  dsimp only [pb]
  rw [show 64 * ((P.p : Rat) + 1) * u64 * (T2.M_h1 + T2.M_conj_t2 + 1) +
      4096 * (P.p : Rat) * (P.p : Rat) * u64 * T2.R.M_w * ratSq ((P.p : Rat) * T2.R.M_β + 1) /
        T2.δ_sc +
      64 * (P.p : Rat) * u64 * ratSq T2.R.M_w * ratSq ((P.p : Rat) * T2.R.M_β + 1) / T2.R.ρMin +
      2097152 * u64 * ratSq T2.R.M_w * ratSq ((P.p : Rat) * T2.R.M_β + 1) /
        (T2.R.ρMin * ratSq T2.δ_sc) +
      65536 * ((P.p : Rat) + 1) * (ratSq T2.R.M_w + T2.R.M_w + T2.R.M_β + 1) * eta64 /
        (T2.R.wMin * T2.R.ρMin * ratSq T2.δ_sc) +
      65536 * ((P.p : Rat) + 1) * (T2.R.M_w + T2.R.M_β + 1) * eta64 / (T2.R.wMin * T2.R.ρMin) =
    (64 * ((P.p : Rat) + 1) * u64 * (T2.M_h1 + T2.M_conj_t2 + 1) +
      (64 * (P.p : Rat) * u64 * ratSq T2.R.M_w * ratSq ((P.p : Rat) * T2.R.M_β + 1)) / T2.R.ρMin) +
    (4096 * (P.p : Rat) * (P.p : Rat) * u64 * T2.R.M_w * ratSq ((P.p : Rat) * T2.R.M_β + 1) /
        T2.δ_sc +
      2097152 * u64 * ratSq T2.R.M_w * ratSq ((P.p : Rat) * T2.R.M_β + 1) /
        (T2.R.ρMin * ratSq T2.δ_sc) +
      65536 * ((P.p : Rat) + 1) * (ratSq T2.R.M_w + T2.R.M_w + T2.R.M_β + 1) * eta64 /
        (T2.R.wMin * T2.R.ρMin * ratSq T2.δ_sc) +
      65536 * ((P.p : Rat) + 1) * (T2.R.M_w + T2.R.M_β + 1) * eta64 /
        (T2.R.wMin * T2.R.ρMin)) by ac_rfl]
  exact r_le_add_r (r_an (r_an (r_an hnnA hnnB) hnnC) hnnD)

private theorem t2_elit_exit_gap_bound {P : UnifiedProb} (T2 : Tier2DualGapRegime P)
    (gF : Fin P.effNg) (hKindEl : P.gKind gF = .elitist) (hgwPos : 0 < P.gWeight gF)
    {β : RVec P.p} {θ : RVec P.n} (hBox : P.BoxFeas β)
    {cap h1Hi h2Hi res : BitVec 64}
    (hcapErr : (f64ValRat cap - P.gWeight gF * rangeSum (P.g0 gF) (P.g1 gF) (fun c =>
      (β c).abs)).abs ≤
      4 * (P.p : Rat) * u64 * (T2.R.M_w * ((P.p : Rat) * T2.R.M_β)) + 4 * (P.p : Rat) * (T2.R.M_w +
        1) * eta64)
    (hh2Gap : rangeSum (P.g0 gF) (P.g1 gF) (fun j => P.penCoord j (T2.βstar j)) + f64ValRat h2Hi -
        rangeSum (P.g0 gF) (P.g1 gF) (fun j => T2.βstar j * P.xtVec θ j) ≤
      -(f64ValRat cap * rangeSum (P.g0 gF) (P.g1 gF) (fun j => (T2.βstar j).abs)) +
      ((P.g1 gF - P.g0 gF : Nat) : Rat) *
        (T2.C_coord_global * (normSq (vecSub β T2.βstar) + normSq (vecSub θ (P.res β))) +
          ratSq (f64ValRat cap - P.gWeight gF * rangeSum (P.g0 gF) (P.g1 gF) (fun j =>
            (T2.βstar j).abs)) / T2.R.ρMin +
          (4 * ratSq (2 * T2.δ_w_v)) / T2.R.ρMin +
          T2.δ_conj_t2 + 16 * u64 * T2.M_conj_t2 + 4 * eta64))
    (hh1Ub : f64ValRat h1Hi ≤ ratSq (f64ValRat cap) / (2 * P.gWeight gF) +
      28 * u64 * (T2.M_h1 + 1) + 4 * eta64 / T2.R.wMin + 4 * eta64)
    (hsumAbs : (f64ValRat h1Hi + f64ValRat h2Hi).abs ≤
      (5 / 2) * (((P.g1 gF - P.g0 gF : Nat) : Rat) / (P.p : Rat)) * T2.M_conj_t2)
    (hresLe : f64ValRat res ≤ f64ValRat h1Hi + f64ValRat h2Hi +
      4 * u64 * (f64ValRat h1Hi + f64ValRat h2Hi).abs + 4 * eta64) :
    P.blockPen gF T2.βstar (T2.sStar gF) + f64ValRat res -
        rangeSum (P.g0 gF) (P.g1 gF) (fun j => T2.βstar j * P.xtVec θ j) ≤
      T2.C_blk_dual * rangeSum (P.g0 gF) (P.g1 gF) (fun j => ratSq (β j - T2.βstar j)) +
      ((P.g1 gF - P.g0 gF : Nat) : Rat) *
        (T2.C_coord_global * (normSq (vecSub β T2.βstar) + normSq (vecSub θ (P.res β))) +
          T2.E_coord_dual_fp) +
      T2.E_blk_dual_fp := by
  have hpPos : (0 : Rat) < (P.p : Rat) := Rat.natCast_lt_natCast.mpr P.hp.1
  have hwMinPos := T2.R.hwMinPos
  have hgwNN : 0 ≤ P.gWeight gF := Rat.le_of_lt hgwPos
  have hgwLo : T2.R.wMin ≤ P.gWeight gF := T2.hElitGwLo gF hKindEl hgwPos
  have hgwUb : P.gWeight gF ≤ T2.R.M_w := T2.R.hgwHi gF
  have hMconj0 := (t2_pow2_bounds T2).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  let l1β := rangeSum (P.g0 gF) (P.g1 gF) (fun c => (β c).abs)
  let l1Star := rangeSum (P.g0 gF) (P.g1 gF) (fun c => (T2.βstar c).abs)
  let capStar := P.gWeight gF * l1Star
  let pb := (P.p : Rat) * T2.R.M_β
  let δcap := 4 * (P.p : Rat) * u64 * (T2.R.M_w * pb) + 4 * (P.p : Rat) * (T2.R.M_w + 1) * eta64
  let sz : Rat := ((P.g1 gF - P.g0 gF : Nat) : Rat)
  have hszLeP : sz ≤ (P.p : Rat) :=
    Rat.natCast_le_natCast.mpr (Nat.le_trans (Nat.sub_le _ _) (P.g1_le_p gF))
  have hcancel := tier2_elitist_cancellation (gw := P.gWeight gF) (cap := f64ValRat cap)
    (capStar := capStar) (l1Star := l1Star) hgwPos rfl
  have hL1cs : ratSq (l1β - l1Star) ≤ sz * rangeSum (P.g0 gF) (P.g1 gF) (fun j =>
      ratSq (β j - T2.βstar j)) := r_L1_diff_sq_cs gF β T2.βstar
  let δ := f64ValRat cap - P.gWeight gF * l1β
  have hδAbs : δ.abs ≤ δcap := hcapErr
  have hpbNN : 0 ≤ pb := r_mn r_nn T2.R.hMβ
  have hδcapNN : 0 ≤ δcap := r_an (r_mn (r_mn (r_mn (r_n0 4) r_nn) r_u64_nn) (r_mn T2.R.hMw hpbNN))
    (r_mn (r_mn (r_mn (r_n0 4) r_nn) (r_an T2.R.hMw r_nn)) r_eta_nn)
  have hδsqLe : ratSq δ ≤ ratSq δcap :=
    rat_sq_le_sq_of_abs_le (by rw [rat_abs_of_nn hδcapNN]; exact hδAbs)
  have hL1diffUb : (l1β - l1Star).abs ≤ 2 * pb := by
    have hA : l1β ≤ pb := r_L1_ub T2 hBox (P.g0 gF) (P.g1 gF)
    have hB : l1Star ≤ pb := r_L1_ub T2 T2.hsc.2.1 (P.g0 gF) (P.g1 gF)
    have h0A : 0 ≤ l1β := rangeSum_nonneg fun _ _ _ => rat_abs_nonneg _
    have h0B : 0 ≤ l1Star := rangeSum_nonneg fun _ _ _ => rat_abs_nonneg _
    rw [rat_abs_le_iff]; refine ⟨?_, ?_⟩
    · rw [r_le_sub_iff, r_two_mul, show -(pb + pb) + l1Star = (l1Star - pb) + -pb by
        rw [Rat.neg_add, Rat.sub_eq_add_neg]; ac_rfl]
      exact r_tr (r_add_le (r_sub_le_iff.mpr (by rw [Rat.zero_add]; exact hB))
        (by have := r_neg_le_neg hpbNN; rwa [Rat.neg_zero] at this))
        (by rw [Rat.add_zero]; exact h0A)
    · rw [r_sub_le_iff, r_two_mul]
      exact r_tr hA (r_tr (r_le_add_r hpbNN) (r_le_add_r h0B))
  have hcapSplit : f64ValRat cap - capStar = P.gWeight gF * (l1β - l1Star) + δ := by
    dsimp only [δ, capStar]; rw [r_mul_sub, Rat.add_comm, r_sub_add]
  have hTerm1 : ratSq (f64ValRat cap - capStar) / (2 * P.gWeight gF) ≤
      ((P.p : Rat) * T2.R.M_w / 2) * rangeSum (P.g0 gF) (P.g1 gF) (fun j =>
        ratSq (β j - T2.βstar j)) +
      2 * pb * δcap + ratSq δcap / (2 * T2.R.wMin) := by
    have h2gwPos : 0 < 2 * P.gWeight gF := r_mp (r_nlt 0 2 rfl) hgwPos
    have h2gwNe : 2 * P.gWeight gF ≠ 0 := r_ne_of_pos h2gwPos
    have hgwNe : P.gWeight gF ≠ 0 := r_ne_of_pos hgwPos
    have hinv2gw : (2 * P.gWeight gF)⁻¹ = (2 : Rat)⁻¹ * (P.gWeight gF)⁻¹ :=
      r_inv_mul (by decide : (2 : Rat) ≠ 0) hgwNe
    have hdivEq : ratSq (f64ValRat cap - capStar) / (2 * P.gWeight gF) =
        (P.gWeight gF / 2) * ratSq (l1β - l1Star) + (l1β - l1Star) * δ +
          ratSq δ / (2 * P.gWeight gF) := by
      rw [hcapSplit, show ratSq (P.gWeight gF * (l1β - l1Star) + δ) =
          ratSq (P.gWeight gF) * ratSq (l1β - l1Star) +
            (2 * P.gWeight gF) * ((l1β - l1Star) * δ) + ratSq δ by
            unfold ratSq; rw [Rat.add_mul (P.gWeight gF * (l1β - l1Star)) δ,
              Rat.mul_add (P.gWeight gF * (l1β - l1Star)), Rat.mul_add δ,
              r_two_mul (P.gWeight gF), Rat.add_mul (P.gWeight gF) (P.gWeight gF)]; ac_rfl,
        r_add_div, r_add_div,
        show (2 * P.gWeight gF) * ((l1β - l1Star) * δ) / (2 * P.gWeight gF) = (l1β - l1Star) * δ by
          rw [Rat.mul_comm (2 * P.gWeight gF), Rat.mul_div_cancel h2gwNe],
        show ratSq (P.gWeight gF) * ratSq (l1β - l1Star) / (2 * P.gWeight gF) =
          (P.gWeight gF / 2) * ratSq (l1β - l1Star) by
            rw [Rat.div_def, Rat.div_def, hinv2gw]
            unfold ratSq
            rw [show P.gWeight gF * P.gWeight gF * ((l1β - l1Star) * (l1β - l1Star)) *
                ((2 : Rat)⁻¹ * (P.gWeight gF)⁻¹) =
              (P.gWeight gF * (P.gWeight gF)⁻¹) *
                (P.gWeight gF * (2 : Rat)⁻¹ * ((l1β - l1Star) * (l1β - l1Star))) by ac_rfl,
              Rat.mul_inv_cancel _ hgwNe, Rat.one_mul]]
    rw [hdivEq]
    have hA : (P.gWeight gF / 2) * ratSq (l1β - l1Star) ≤
        ((P.p : Rat) * T2.R.M_w / 2) * rangeSum (P.g0 gF) (P.g1 gF) (fun j =>
          ratSq (β j - T2.βstar j)) := by
      have h1 := r_ml hL1cs (r_div2_nn hgwNN)
      rw [← Rat.mul_assoc] at h1
      have h2 := rat_mul_le_mul_nn (r_div2_nn hgwNN) r_nn (r_div2_le hgwUb) hszLeP
      rw [show T2.R.M_w / 2 * (P.p : Rat) = (P.p : Rat) * T2.R.M_w / 2 by
        rw [r_div_mul, Rat.mul_comm]] at h2
      exact r_tr h1 (r_mr h2 (rangeSum_nonneg fun _ _ _ => ratSq_nonneg _))
    have hB : (l1β - l1Star) * δ ≤ 2 * pb * δcap :=
      r_tr (rat_le_abs _) (by
        rw [rat_abs_mul]
        exact rat_mul_le_mul_nn (rat_abs_nonneg _) (rat_abs_nonneg _) hL1diffUb hδAbs)
    have hC : ratSq δ / (2 * P.gWeight gF) ≤ ratSq δcap / (2 * T2.R.wMin) :=
      r_tr (r_div_le hδsqLe h2gwPos)
        (r_div_anti (r_mp (r_nlt 0 2 rfl) hwMinPos) (r_ml hgwLo (r_n0 2)) (ratSq_nonneg _))
    exact r_add3_le hA hB hC
  have hTerm2 : sz * (ratSq (f64ValRat cap - capStar) / T2.R.ρMin) ≤
      (4 * (P.p : Rat) * (P.p : Rat) * ratSq T2.R.M_w / T2.R.ρMin) *
        rangeSum (P.g0 gF) (P.g1 gF) (fun j => ratSq (β j - T2.βstar j)) +
      (2 * (P.p : Rat) * ratSq δcap) / T2.R.ρMin := by
    have hsq2 : ratSq (f64ValRat cap - capStar) ≤ 2 * ratSq (P.gWeight gF) * ratSq (l1β - l1Star) +
        2 * ratSq δcap := by
      rw [hcapSplit]
      have h1 := r_sq_add_le (P.gWeight gF * (l1β - l1Star)) δ
      rw [r_sq_mul, ← Rat.mul_assoc 2] at h1
      exact r_tr h1 (r_al (r_ml hδsqLe (r_n0 2)))
    have hgw2 : ratSq (P.gWeight gF) ≤ ratSq T2.R.M_w :=
      rat_sq_le_sq_of_abs_le (by rw [rat_abs_of_nn hgwNN, rat_abs_of_nn T2.R.hMw]; exact hgwUb)
    have hA : sz * (2 * ratSq (P.gWeight gF) * ratSq (l1β - l1Star)) ≤
        4 * (P.p : Rat) * (P.p : Rat) * ratSq T2.R.M_w *
          rangeSum (P.g0 gF) (P.g1 gF) (fun j => ratSq (β j - T2.βstar j)) := by
      have h1 := rat_mul_le_mul_nn r_nn (ratSq_nonneg _) hszLeP hgw2
      have h2 : 2 * (sz * ratSq (P.gWeight gF)) ≤ 4 * (P.p : Rat) * ratSq T2.R.M_w :=
        r_tr (r_ml h1 (r_n0 2)) (by
          rw [← Rat.mul_assoc 2]
          exact r_mr (r_mr (r_nle 2 4 rfl) r_nn) (ratSq_nonneg _))
      have h3 := r_tr hL1cs (r_mr hszLeP (rangeSum_nonneg fun _ _ _ => ratSq_nonneg _))
      have h4 := rat_mul_le_mul_nn (r_mn (r_n0 2) (r_mn r_nn (ratSq_nonneg _))) (ratSq_nonneg _)
        h2 h3
      rwa [show 2 * (sz * ratSq (P.gWeight gF)) * ratSq (l1β - l1Star) =
          sz * (2 * ratSq (P.gWeight gF) * ratSq (l1β - l1Star)) by ac_rfl,
        show 4 * (P.p : Rat) * ratSq T2.R.M_w *
            ((P.p : Rat) * rangeSum (P.g0 gF) (P.g1 gF) (fun j => ratSq (β j - T2.βstar j))) =
          4 * (P.p : Rat) * (P.p : Rat) * ratSq T2.R.M_w *
            rangeSum (P.g0 gF) (P.g1 gF) (fun j => ratSq (β j - T2.βstar j)) by ac_rfl] at h4
    have hB : sz * (2 * ratSq δcap) ≤ 2 * (P.p : Rat) * ratSq δcap := by
      rw [show sz * (2 * ratSq δcap) = sz * (2 * ratSq δcap) from rfl,
        show 2 * (P.p : Rat) * ratSq δcap = (P.p : Rat) * (2 * ratSq δcap) by ac_rfl]
      exact r_mr hszLeP (r_mn (r_n0 2) (ratSq_nonneg _))
    have h1 := r_ml (r_div_le hsq2 T2.R.hρMinPos) (r_nn (n := P.g1 gF - P.g0 gF))
    rw [r_mul_div, r_mul_div, Rat.mul_add sz] at h1
    have h2 := r_tr h1 (r_div_le (r_add_le hA hB) T2.R.hρMinPos)
    rw [r_add_div, ← r_div_mul (4 * (P.p : Rat) * (P.p : Rat) * ratSq T2.R.M_w) T2.R.ρMin] at h2
    rwa [← r_mul_div] at h2
  have hFpCoord : (4 * ratSq (2 * T2.δ_w_v)) / T2.R.ρMin + T2.δ_conj_t2 + 16 * u64 * T2.M_conj_t2 +
      4 * eta64 ≤ T2.E_coord_dual_fp := by
    unfold Tier2DualGapRegime.E_coord_dual_fp
    have hδwv0 := (t2_pow2_bounds T2).2.2.2.2.2.2.2.2.1
    have hδc0 : 0 ≤ T2.δ_conj_t2 := by
      unfold Tier2DualGapRegime.δ_conj_t2 coordConjDeltaGen
      exact r_an (r_an (r_an (r_mn (r_mn (r_n0 4) T2.R.hMβ) hδwv0)
        (r_mn (r_mn (r_n0 128) r_u64_nn)
          (r_an (r_mn T2.R.hMβ (r_an (t2_pow2_bounds T2).2.2.2.2.2.2.1 T2.R.hMlam))
            (r_mn T2.R.hMρ (ratSq_nonneg T2.R.M_β)))))
        (r_mn (r_mn (r_n0 128) (r_an (r_an T2.R.hMβ T2.R.hMρ) r_nn)) r_eta_nn))
        (r_mn (r_n0 128) (Rat.le_of_lt (pow2Z_pos (-870))))
    have h1 : 2 * T2.δ_w_v ≤ 2 * T2.δ_w_v + 8 * u64 * (T2.M_w_v + T2.R.M_lam +
        T2.R.M_w * T2.R.M_β / T2.δ_sc) + 8 * eta64 :=
      r_tr (r_le_add_r (r_mn (r_mn (r_n0 8) r_u64_nn)
        (r_an (r_an (t2_pow2_bounds T2).2.2.2.2.2.2.1 T2.R.hMlam)
          (r_div_nn (r_mn T2.R.hMw T2.R.hMβ) T2.hsc.1))))
        (r_le_add_r (r_mn (r_n0 8) r_eta_nn))
    have hsq : ratSq (2 * T2.δ_w_v) ≤
        ratSq (2 * T2.δ_w_v + 8 * u64 * (T2.M_w_v + T2.R.M_lam +
          T2.R.M_w * T2.R.M_β / T2.δ_sc) + 8 * eta64) :=
      rat_sq_le_sq_of_abs_le (by
        rw [rat_abs_of_nn (r_mn (r_n0 2) hδwv0),
          rat_abs_of_nn (r_tr (r_mn (r_n0 2) hδwv0) h1)]; exact h1)
    have hdiv := r_div_le (r_ml hsq (r_n0 4)) T2.R.hρMinPos
    have hA : T2.δ_conj_t2 ≤ 2 * T2.δ_conj_t2 := r_le_scale (r_nle 1 2 rfl) hδc0
    have hB : 16 * u64 * T2.M_conj_t2 ≤ 32 * u64 * T2.M_conj_t2 :=
      r_mr (r_mr (r_nle 16 32 rfl) r_u64_nn) hMconj0
    have hC : 4 * eta64 ≤ 64 * (T2.R.M_w + T2.R.M_β + 1) * eta64 := by
      rw [show 64 * (T2.R.M_w + T2.R.M_β + 1) * eta64 =
        64 * ((T2.R.M_w + T2.R.M_β) * eta64) + 64 * eta64 by
          rw [Rat.mul_add 64, Rat.mul_one, Rat.add_mul (64 * (T2.R.M_w + T2.R.M_β)) 64]; ac_rfl]
      exact r_tr (r_mr (r_nle 4 64 rfl) r_eta_nn)
        (r_le_add_l (r_mn (r_n0 64) (r_mn (r_an T2.R.hMw T2.R.hMβ) r_eta_nn)))
    have hSum := r_add_le (r_add3_le hdiv hA hB) hC
    rwa [show (4 * ratSq (2 * T2.δ_w_v + 8 * u64 * (T2.M_w_v + T2.R.M_lam +
          T2.R.M_w * T2.R.M_β / T2.δ_sc) + 8 * eta64)) / T2.R.ρMin +
        2 * T2.δ_conj_t2 + 32 * u64 * T2.M_conj_t2 + 64 * (T2.R.M_w + T2.R.M_β + 1) * eta64 =
      2 * T2.δ_conj_t2 + 32 * u64 * T2.M_conj_t2 +
        (4 * ratSq (2 * T2.δ_w_v + 8 * u64 * (T2.M_w_v + T2.R.M_lam +
          T2.R.M_w * T2.R.M_β / T2.δ_sc) + 8 * eta64)) / T2.R.ρMin +
        64 * (T2.R.M_w + T2.R.M_β + 1) * eta64 by ac_rfl] at hSum
  have hFpBlk := t2_elit_fp_blk_le T2 gF hKindEl hgwPos
  have hCblkLe : (P.p : Rat) * T2.R.M_w / 2 +
      4 * (P.p : Rat) * (P.p : Rat) * ratSq T2.R.M_w / T2.R.ρMin ≤ T2.C_blk_dual := by
    unfold Tier2DualGapRegime.C_blk_dual
    rw [r_add_div]
    have h1 := r_div_nn T2.R.hMw T2.hsc.1
    have h2 := r_div_nn (r_div_nn (r_mn (r_n0 256) (ratSq_nonneg T2.R.M_w))
      (r_mp T2.hsc.1 T2.hsc.1)) T2.R.hρMinPos
    rw [show (P.p : Rat) * T2.R.M_w / 2 + T2.R.M_w / T2.δ_sc +
        (4 * (P.p : Rat) * (P.p : Rat) * ratSq T2.R.M_w / T2.R.ρMin +
          256 * ratSq T2.R.M_w / ratSq T2.δ_sc / T2.R.ρMin) =
      ((P.p : Rat) * T2.R.M_w / 2 + 4 * (P.p : Rat) * (P.p : Rat) * ratSq T2.R.M_w / T2.R.ρMin) +
        (T2.R.M_w / T2.δ_sc + 256 * ratSq T2.R.M_w / ratSq T2.δ_sc / T2.R.ρMin) by ac_rfl]
    exact r_le_add_r (r_an h1 h2)
  have hBlkPen : P.blockPen gF T2.βstar (T2.sStar gF) =
      rangeSum (P.g0 gF) (P.g1 gF) (fun j => P.penCoord j (T2.βstar j)) +
        (P.gWeight gF / 2) * ratSq l1Star := by
    unfold UnifiedProb.blockPen; rw [hKindEl]
  have hsumAbs52 : (f64ValRat h1Hi + f64ValRat h2Hi).abs ≤ (5 / 2) * T2.M_conj_t2 := by
    have hszP : sz / (P.p : Rat) ≤ 1 := by
      rw [rat_div_le_iff hpPos, Rat.one_mul]; exact hszLeP
    rw [Rat.mul_assoc (5 / 2 : Rat)] at hsumAbs
    exact r_tr hsumAbs (r_ml (r_scale_le hszP hMconj0) (r_qnn 5 2 rfl))
  have h4s := r_ml hsumAbs52 (r_mn (r_n0 4) r_u64_nn)
  have hCblkMul := r_mr hCblkLe (rangeSum_nonneg (p := P.p) (g0 := P.g0 gF) (g1 := P.g1 gF)
    (f := fun j => ratSq (β j - T2.βstar j)) fun _ _ _ => ratSq_nonneg _)
  have hSzFp := r_ml hFpCoord (r_nn (n := P.g1 gF - P.g0 gF))
  rw [hBlkPen]
  have hL1 : rangeSum (P.g0 gF) (P.g1 gF) (fun j => P.penCoord j (T2.βstar j)) +
      (P.gWeight gF / 2) * ratSq l1Star + f64ValRat res -
      rangeSum (P.g0 gF) (P.g1 gF) (fun j => T2.βstar j * P.xtVec θ j) ≤
      ((P.gWeight gF / 2) * ratSq l1Star + ratSq (f64ValRat cap) / (2 * P.gWeight gF) -
        f64ValRat cap * l1Star) +
      sz * (T2.C_coord_global * (normSq (vecSub β T2.βstar) + normSq (vecSub θ (P.res β))) +
        ratSq (f64ValRat cap - capStar) / T2.R.ρMin +
        ((4 * ratSq (2 * T2.δ_w_v)) / T2.R.ρMin + T2.δ_conj_t2 + 16 * u64 * T2.M_conj_t2 +
          4 * eta64)) +
      (28 * u64 * (T2.M_h1 + 1) + 4 * eta64 / T2.R.wMin + 4 * eta64 +
        4 * u64 * ((5 / 2) * T2.M_conj_t2) + 4 * eta64) := by
    have h1 := r_add_le (r_add_le hh2Gap hh1Ub) (r_tr hresLe (r_ar (r_al h4s)))
    have h2 := r_ar (c := (P.gWeight gF / 2) * ratSq l1Star) h1
    have h3 : (rangeSum (P.g0 gF) (P.g1 gF) (fun j => P.penCoord j (T2.βstar j)) +
          f64ValRat h2Hi - rangeSum (P.g0 gF) (P.g1 gF) (fun j => T2.βstar j * P.xtVec θ j)) +
        f64ValRat h1Hi + f64ValRat res + (P.gWeight gF / 2) * ratSq l1Star =
        (rangeSum (P.g0 gF) (P.g1 gF) (fun j => P.penCoord j (T2.βstar j)) +
          (P.gWeight gF / 2) * ratSq l1Star + f64ValRat res -
          rangeSum (P.g0 gF) (P.g1 gF) (fun j => T2.βstar j * P.xtVec θ j)) +
        (f64ValRat h1Hi + f64ValRat h2Hi) := by
      rw [Rat.sub_eq_add_neg, Rat.sub_eq_add_neg]; ac_rfl
    have h4 := r_ar (c := -(f64ValRat h1Hi + f64ValRat h2Hi)) h2
    rw [h3, Rat.add_assoc, Rat.add_neg_cancel, Rat.add_zero] at h4
    refine r_tr h4 (r_le_of_eq ?_)
    rw [Rat.sub_eq_add_neg ((P.gWeight gF / 2) * ratSq l1Star + _),
      show -(f64ValRat cap * l1Star) + sz * (T2.C_coord_global *
          (normSq (vecSub β T2.βstar) + normSq (vecSub θ (P.res β))) +
          ratSq (f64ValRat cap - capStar) / T2.R.ρMin +
          (4 * ratSq (2 * T2.δ_w_v)) / T2.R.ρMin + T2.δ_conj_t2 +
          16 * u64 * T2.M_conj_t2 + 4 * eta64) +
        (ratSq (f64ValRat cap) / (2 * P.gWeight gF) + 28 * u64 * (T2.M_h1 + 1) +
          4 * eta64 / T2.R.wMin + 4 * eta64) +
        (f64ValRat h1Hi + f64ValRat h2Hi + 4 * u64 * ((5 / 2) * T2.M_conj_t2) + 4 * eta64) +
        (P.gWeight gF / 2) * ratSq l1Star + -(f64ValRat h1Hi + f64ValRat h2Hi) =
      ((P.gWeight gF / 2) * ratSq l1Star + ratSq (f64ValRat cap) / (2 * P.gWeight gF) +
          -(f64ValRat cap * l1Star)) +
        sz * (T2.C_coord_global * (normSq (vecSub β T2.βstar) + normSq (vecSub θ (P.res β))) +
          ratSq (f64ValRat cap - capStar) / T2.R.ρMin +
          ((4 * ratSq (2 * T2.δ_w_v)) / T2.R.ρMin + T2.δ_conj_t2 + 16 * u64 * T2.M_conj_t2 +
            4 * eta64)) +
        (28 * u64 * (T2.M_h1 + 1) + 4 * eta64 / T2.R.wMin + 4 * eta64 +
          4 * u64 * ((5 / 2) * T2.M_conj_t2) + 4 * eta64) +
        ((f64ValRat h1Hi + f64ValRat h2Hi) + -(f64ValRat h1Hi + f64ValRat h2Hi)) by
          rw [show T2.C_coord_global * (normSq (vecSub β T2.βstar) + normSq (vecSub θ (P.res β))) +
              ratSq (f64ValRat cap - capStar) / T2.R.ρMin +
              (4 * ratSq (2 * T2.δ_w_v)) / T2.R.ρMin + T2.δ_conj_t2 +
              16 * u64 * T2.M_conj_t2 + 4 * eta64 =
            T2.C_coord_global * (normSq (vecSub β T2.βstar) + normSq (vecSub θ (P.res β))) +
              ratSq (f64ValRat cap - capStar) / T2.R.ρMin +
              ((4 * ratSq (2 * T2.δ_w_v)) / T2.R.ρMin + T2.δ_conj_t2 +
                16 * u64 * T2.M_conj_t2 + 4 * eta64) by ac_rfl]; ac_rfl,
      Rat.add_neg_cancel, Rat.add_zero]
  rw [hcancel] at hL1
  rw [Rat.mul_add sz, Rat.mul_add sz] at hL1
  have hL2 := r_tr hL1 (r_ar (r_add_le hTerm1 (r_add_le (r_al hTerm2) hSzFp)))
  refine r_tr hL2 ?_
  rw [show ((P.p : Rat) * T2.R.M_w / 2) * rangeSum (P.g0 gF) (P.g1 gF) (fun j =>
          ratSq (β j - T2.βstar j)) + 2 * pb * δcap + ratSq δcap / (2 * T2.R.wMin) +
        (sz * (T2.C_coord_global * (normSq (vecSub β T2.βstar) + normSq (vecSub θ (P.res β)))) +
          ((4 * (P.p : Rat) * (P.p : Rat) * ratSq T2.R.M_w / T2.R.ρMin) *
              rangeSum (P.g0 gF) (P.g1 gF) (fun j => ratSq (β j - T2.βstar j)) +
            (2 * (P.p : Rat) * ratSq δcap) / T2.R.ρMin) + sz * T2.E_coord_dual_fp) +
        (28 * u64 * (T2.M_h1 + 1) + 4 * eta64 / T2.R.wMin + 4 * eta64 +
          4 * u64 * ((5 / 2) * T2.M_conj_t2) + 4 * eta64) =
      ((P.p : Rat) * T2.R.M_w / 2 + 4 * (P.p : Rat) * (P.p : Rat) * ratSq T2.R.M_w / T2.R.ρMin) *
          rangeSum (P.g0 gF) (P.g1 gF) (fun j => ratSq (β j - T2.βstar j)) +
        sz * (T2.C_coord_global * (normSq (vecSub β T2.βstar) + normSq (vecSub θ (P.res β))) +
          T2.E_coord_dual_fp) +
        (28 * u64 * (T2.M_h1 + 1) + 4 * eta64 / T2.R.wMin + 4 * eta64 +
          4 * u64 * ((5 / 2) * T2.M_conj_t2) + 4 * eta64 +
          2 * pb * δcap + ratSq δcap / (2 * T2.R.wMin) +
          (2 * (P.p : Rat) * ratSq δcap) / T2.R.ρMin) by
          rw [Rat.add_mul ((P.p : Rat) * T2.R.M_w / 2), Rat.mul_add sz]; ac_rfl]
  exact r_add3_le hCblkMul Rat.le_refl hFpBlk

private theorem t2_elit_exit_h1_bounds {P : UnifiedProb} (T2 : Tier2DualGapRegime P)
    (gF : Fin P.effNg) (hKindEl : P.gKind gF = .elitist) (hgwPos : 0 < P.gWeight gF)
    {cap uMax twoGwLo sqHi : BitVec 64}
    (hcapNN : 0 ≤ f64ValRat cap) (hcapLeMu : f64ValRat cap ≤ T2.M_u)
    (huNN : 0 ≤ f64ValRat uMax) (huLeCap : f64ValRat uMax ≤ f64ValRat cap)
    (h2gwLb : (1 - 8 * u64) * (2 * P.gWeight gF) ≤ f64ValRat twoGwLo)
    (h2gwPos : 0 < f64ValRat twoGwLo)
    (hsqGe : f64ValRat uMax * f64ValRat uMax ≤ f64ValRat sqHi)
    (hsqLe : f64ValRat sqHi ≤ f64ValRat uMax * f64ValRat uMax +
      4 * u64 * (f64ValRat uMax * f64ValRat uMax) + 4 * eta64) :
    let q := f64ValRat sqHi / f64ValRat twoGwLo
    q ≤ ratSq (f64ValRat cap) / (2 * P.gWeight gF) + 20 * u64 * T2.M_h1 +
      4 * eta64 / T2.R.wMin ∧
    q ≤ (5 / 4) * T2.M_h1 + 1 / 8 ∧
    q.abs ≤ pow2Z 950 ∧
    ∀ h1Hi : BitVec 64, q ≤ f64ValRat h1Hi → f64ValRat h1Hi ≤ q + 4 * u64 * q + 4 * eta64 →
      f64ValRat h1Hi ≤ ratSq (f64ValRat cap) / (2 * P.gWeight gF) +
        28 * u64 * (T2.M_h1 + 1) + 4 * eta64 / T2.R.wMin + 4 * eta64 ∧
      f64ValRat h1Hi ≤ (4 / 3) * T2.M_h1 + 1 / (4 * (P.p : Rat)) := by
  intro q
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, hMh10, hMh1740, _, _⟩ := t2_pow2_bounds T2
  have hwMinPos := T2.R.hwMinPos
  have hgwLo : T2.R.wMin ≤ P.gWeight gF := T2.hElitGwLo gF hKindEl hgwPos
  have h2gwP : 0 < 2 * P.gWeight gF := r_mp (r_nlt 0 2 rfl) hgwPos
  have hsqNN : 0 ≤ f64ValRat sqHi := r_tr (r_mn huNN huNN) hsqGe
  have hcapSqLe : ratSq (f64ValRat cap) / (2 * P.gWeight gF) ≤ T2.M_h1 :=
    r_cap_sq_le_Mh1 T2 gF hKindEl hgwPos hcapNN hcapLeMu
  have h8u : 8 * u64 ≤ 1 / 4 :=
    r_tr (p2_nat_mul_le 8 3 (-53) (-50) rfl rfl) (p2_le_frac (-50) 12 1 4 rfl rfl)
  have h1m8uPos : 0 < 1 - 8 * u64 := by
    have h1 := r_sub_le_sub (Rat.le_refl (a := (1 : Rat))) h8u
    rw [r_one_sub_q 1 4 3 rfl] at h1
    exact r_lt_le (Rat.not_le.mp fun h => Rat.not_le.mpr (r_nlt 0 3 rfl)
      (by have := r_mr h (r_n0 4); rwa [Rat.zero_mul, r_qmul_n 3 4 4 3 rfl] at this)) h1
  have hdivUb : q ≤ ratSq (f64ValRat cap) / (2 * P.gWeight gF) + 20 * u64 * T2.M_h1 +
      4 * eta64 / T2.R.wMin := by
    have h1 : f64ValRat uMax * f64ValRat uMax ≤ ratSq (f64ValRat cap) :=
      rat_mul_le_mul_nn huNN huNN huLeCap huLeCap
    have hinv : 1 / f64ValRat twoGwLo ≤ (1 + 12 * u64) * (1 / (2 * P.gWeight gF)) := by
      have hA := rat_one_div_le_one_div (r_mp h1m8uPos h2gwP) h2gwLb
      have hB : 1 / (1 - 8 * u64) ≤ 1 + 12 * u64 := by
        rw [rat_div_le_iff h1m8uPos]
        have h96 : 96 * (u64 * u64) ≤ 4 * u64 := by
          have h24 : 24 * u64 ≤ 1 :=
            r_tr (p2_nat_mul_le 24 5 (-53) (-48) rfl rfl) (p2_le_one rfl)
          rw [show 96 * (u64 * u64) = (24 * u64) * (4 * u64) by
            rw [← r_nmul 24 4 96 rfl]; ac_rfl]
          exact r_scale_le h24 (r_mn (r_n0 4) r_u64_nn)
        have h1' : 1 ≤ 1 + (4 * u64 - 96 * (u64 * u64)) :=
          r_le_add_r (r_le_sub_iff.mpr (by rw [Rat.zero_add]; exact h96))
        rwa [show (1 + 12 * u64) * (1 - 8 * u64) = 1 + (4 * u64 - 96 * (u64 * u64)) by
          rw [r_mul_sub (1 + 12 * u64), Rat.mul_one, Rat.add_mul (1 : Rat) (12 * u64), Rat.one_mul,
            show 12 * u64 * (8 * u64) = (12 * 8) * (u64 * u64) by ac_rfl, r_nmul 12 8 96 rfl,
            ← r_nadd 8 4 12 rfl, Rat.add_mul (8 : Rat) 4, Rat.sub_eq_add_neg, Rat.sub_eq_add_neg,
            Rat.neg_add, show 1 + (8 * u64 + 4 * u64) + (-(8 * u64) + -(96 * (u64 * u64))) =
              1 + (4 * u64 + -(96 * (u64 * u64))) + (8 * u64 + -(8 * u64)) by ac_rfl,
            Rat.add_neg_cancel, Rat.add_zero]]
      have heq : 1 / ((1 - 8 * u64) * (2 * P.gWeight gF)) =
          (1 / (1 - 8 * u64)) * (1 / (2 * P.gWeight gF)) := by
        rw [Rat.div_def, Rat.div_def, Rat.div_def, Rat.one_mul, Rat.one_mul, Rat.one_mul,
          r_inv_mul (r_ne_of_pos h1m8uPos) (r_ne_of_pos h2gwP)]
      rw [heq] at hA
      exact r_tr hA (r_mr hB (r_div_nn r_nn h2gwP))
    have hsqUb : f64ValRat sqHi ≤ (1 + 4 * u64) * ratSq (f64ValRat cap) + 4 * eta64 := by
      rw [r_one_add_mul] at hsqLe
      exact r_tr hsqLe (r_ar (r_ml h1 (r_an r_nn (r_mn (r_n0 4) r_u64_nn))))
    have hm1 := rat_mul_le_mul_nn hsqNN (r_div_nn (r_n0 1) h2gwPos) hsqUb hinv
    rw [r_mul_div, Rat.mul_one] at hm1
    have hprod : (1 + 4 * u64) * (1 + 12 * u64) ≤ 1 + 20 * u64 := by
      rw [Rat.add_mul (1 : Rat) (4 * u64), Rat.one_mul, Rat.mul_add (4 * u64), Rat.mul_one]
      have h48 : 4 * u64 * (12 * u64) ≤ 4 * u64 := by
        rw [show 4 * u64 * (12 * u64) = (12 * u64) * (4 * u64) by ac_rfl]
        exact r_scale_le (r_tr (p2_nat_mul_le 12 4 (-53) (-49) rfl rfl) (p2_le_one rfl))
          (r_mn (r_n0 4) r_u64_nn)
      refine r_tr (r_al (r_al h48)) ?_
      rw [show 1 + 12 * u64 + (4 * u64 + 4 * u64) = 1 + ((12 + 4) + 4) * u64 by
          rw [Rat.add_mul (12 + 4 : Rat) 4, Rat.add_mul (12 : Rat) 4]; ac_rfl,
        r_nadd 12 4 16 rfl, r_nadd 16 4 20 rfl]
      exact Rat.le_refl
    have h12u : 1 + 12 * u64 ≤ 2 := by
      have h12 : 12 * u64 ≤ 1 := r_tr (p2_nat_mul_le 12 4 (-53) (-49) rfl rfl) (p2_le_one rfl)
      have := r_al (c := 1) h12; rwa [r_nadd 1 1 2 rfl] at this
    have h2e : 4 * eta64 * ((1 + 12 * u64) * (1 / (2 * P.gWeight gF))) ≤ 4 * eta64 / T2.R.wMin := by
      rw [show 4 * eta64 * ((1 + 12 * u64) * (1 / (2 * P.gWeight gF))) =
        (1 + 12 * u64) * (4 * eta64 / (2 * P.gWeight gF)) by
          rw [Rat.div_def (1 : Rat), Rat.div_def (4 * eta64), Rat.one_mul]; ac_rfl]
      have hA := r_mr h12u (r_div_nn (r_mn (r_n0 4) r_eta_nn) h2gwP)
      have h2eq : 2 * (4 * eta64 / (2 * P.gWeight gF)) = 4 * eta64 / P.gWeight gF := by
        rw [Rat.div_def, Rat.div_def, r_inv_mul (by decide : (2 : Rat) ≠ 0) (r_ne_of_pos hgwPos),
          show 2 * (4 * eta64 * ((2 : Rat)⁻¹ * (P.gWeight gF)⁻¹)) =
            (2 * (2 : Rat)⁻¹) * (4 * eta64 * (P.gWeight gF)⁻¹) by ac_rfl,
          Rat.mul_inv_cancel (2 : Rat) (by decide), Rat.one_mul]
      rw [h2eq] at hA
      exact r_tr hA (r_div_anti hwMinPos hgwLo (r_mn (r_n0 4) r_eta_nn))
    rw [Rat.add_mul ((1 + 4 * u64) * ratSq (f64ValRat cap)),
      show (1 + 4 * u64) * ratSq (f64ValRat cap) * ((1 + 12 * u64) * (1 / (2 * P.gWeight gF))) =
        ((1 + 4 * u64) * (1 + 12 * u64)) * (ratSq (f64ValRat cap) / (2 * P.gWeight gF)) by
          rw [Rat.div_def (1 : Rat), Rat.div_def (ratSq (f64ValRat cap)),
            Rat.one_mul]; ac_rfl] at hm1
    have hT := r_mr hprod (r_div_nn (ratSq_nonneg (f64ValRat cap)) h2gwP)
    rw [Rat.add_mul (1 : Rat) (20 * u64), Rat.one_mul] at hT
    exact r_tr hm1 (r_add_le (r_tr hT (r_al (r_ml hcapSqLe (r_mn (r_n0 20) r_u64_nn)))) h2e)
  have h4ew1 : 4 * eta64 / T2.R.wMin ≤ 1 / 8 := by
    have hinvW : 1 / T2.R.wMin ≤ pow2Z 50 := p2_inv_le T2.R.hNoOverflow.2.2.2.2.2.2.2.1 rfl
    rw [show 4 * eta64 / T2.R.wMin = (4 * eta64) * (1 / T2.R.wMin) by rw [r_mul_div, Rat.mul_one]]
    exact r_tr (p2_mul_le (c := -1023) (r_mn (r_n0 4) r_eta_nn) (r_div_nn r_nn hwMinPos)
      (p2_nat_mul_le 4 2 (-1075) (-1073) rfl rfl) hinvW rfl) (p2_le_frac (-1023) 12 1 8 rfl rfl)
  have hdivMax : q ≤ (5 / 4) * T2.M_h1 + 1 / 8 := by
    have h20 : 20 * u64 ≤ 1 / 4 :=
      r_tr (p2_nat_mul_le 20 5 (-53) (-48) rfl rfl) (p2_le_frac (-48) 12 1 4 rfl rfl)
    have h1 := r_tr hdivUb (r_add_le (r_add_le hcapSqLe (r_mr h20 hMh10)) h4ew1)
    rwa [r_one_add_mul (1 / 4 : Rat), r_nadd_q 1 1 4 5 rfl] at h1
  have hdiv950 : q.abs ≤ pow2Z 950 := by
    rw [rat_abs_of_nn (r_div_nn hsqNN h2gwPos)]
    have hA : (5 / 4) * T2.M_h1 ≤ pow2Z 741 :=
      r_tr (r_mr (r_qle_n 5 4 2 rfl) hMh10)
        (r_tr (r_ml hMh1740 (r_n0 2)) (p2_nat_mul_le 2 1 740 741 rfl rfl))
    have hB : (1 / 8 : Rat) ≤ pow2Z 741 := r_tr (r_qle_n 1 8 1 rfl) (p2_one_le rfl)
    exact r_tr hdivMax (p2_sum_le (k := 741) hA hB rfl rfl rfl)
  refine ⟨hdivUb, hdivMax, hdiv950, fun h1Hi hh1Ge hh1Le => ?_⟩
  have hh1Ub : f64ValRat h1Hi ≤ ratSq (f64ValRat cap) / (2 * P.gWeight gF) +
      28 * u64 * (T2.M_h1 + 1) + 4 * eta64 / T2.R.wMin + 4 * eta64 := by
    have h4 := r_ml hdivMax (r_mn (r_n0 4) r_u64_nn)
    rw [Rat.mul_add (4 * u64),
      show 4 * u64 * ((5 / 4) * T2.M_h1) = (5 / 4 * 4) * (u64 * T2.M_h1) by ac_rfl,
      r_qmul_n 5 4 4 5 rfl,
      show 4 * u64 * (1 / 8) = (1 / 8 * 4) * u64 by ac_rfl] at h4
    have h4' : 4 * u64 * q ≤ 8 * u64 * T2.M_h1 + 28 * u64 := by
      refine r_tr h4 (r_add_le ?_ ?_)
      · rw [Rat.mul_assoc 8]
        exact r_mr (r_nle 5 8 rfl) (r_mn r_u64_nn hMh10)
      · exact r_mr (by
          rw [r_div_mul, r_nmul 1 4 4 rfl]; exact r_qle_n 4 8 28 rfl) r_u64_nn
    have h1 := r_tr hh1Le (r_add3_le hdivUb h4' Rat.le_refl)
    rwa [show ratSq (f64ValRat cap) / (2 * P.gWeight gF) + 20 * u64 * T2.M_h1 +
          4 * eta64 / T2.R.wMin + (8 * u64 * T2.M_h1 + 28 * u64) + 4 * eta64 =
        ratSq (f64ValRat cap) / (2 * P.gWeight gF) +
          ((20 + 8) * (u64 * T2.M_h1) + 28 * u64) + 4 * eta64 / T2.R.wMin + 4 * eta64 by
            rw [Rat.add_mul (20 : Rat) 8]; ac_rfl,
      r_nadd 20 8 28 rfl,
      show 28 * (u64 * T2.M_h1) + 28 * u64 = 28 * u64 * (T2.M_h1 + 1) by
        rw [Rat.mul_add (28 * u64), Rat.mul_one]; ac_rfl] at h1
  have hpPos : (0 : Rat) < (P.p : Rat) := Rat.natCast_lt_natCast.mpr P.hp.1
  have h16pPos : 0 < 16 * (P.p : Rat) := r_mp (r_nlt 0 16 rfl) hpPos
  have h28 : 28 * u64 ≤ 1 / (16 * (P.p : Rat)) := by
    rw [rat_le_div_iff h16pPos, show 28 * u64 * (16 * (P.p : Rat)) =
      (28 * 16) * ((P.p : Rat) * u64) by ac_rfl, r_nmul 28 16 448 rfl]
    exact r_tr (r_ml (r_dim_u64 P.hp.2) (r_n0 448))
      (r_tr (p2_nat_mul_le 448 9 (-33) 0 rfl rfl) (p2_le_one rfl))
  have h28_3 : 28 * u64 ≤ 1 / 3 :=
    r_tr (p2_nat_mul_le 28 5 (-53) (-48) rfl rfl) (p2_le_frac (-48) 12 1 3 rfl rfl)
  have h4e : 4 * eta64 ≤ 1 / (16 * (P.p : Rat)) := by
    rw [rat_le_div_iff h16pPos, show 4 * eta64 * (16 * (P.p : Rat)) =
      (4 * 16) * ((P.p : Rat) * eta64) by ac_rfl, r_nmul 4 16 64 rfl]
    exact r_tr (r_ml (r_dim_eta P.hp.2) (r_n0 64))
      (r_tr (p2_nat_mul_le 64 6 (-1055) 0 rfl rfl) (p2_le_one rfl))
  have h4ew1' : 4 * eta64 / T2.R.wMin ≤ 1 / (16 * (P.p : Rat)) := by
    rw [rat_le_div_iff h16pPos, show 4 * eta64 / T2.R.wMin * (16 * (P.p : Rat)) =
      ((4 * 16) * ((P.p : Rat) * eta64)) * (1 / T2.R.wMin) by
        rw [r_div_mul, r_mul_div, Rat.mul_one]; ac_rfl, r_nmul 4 16 64 rfl]
    have hinvW50 : 1 / T2.R.wMin ≤ pow2Z 50 := p2_inv_le T2.R.hNoOverflow.2.2.2.2.2.2.2.1 rfl
    exact r_tr (p2_mul_le (c := 0) (r_mn (r_n0 64) (r_mn r_nn r_eta_nn))
      (r_div_nn r_nn hwMinPos)
      (r_tr (r_ml (r_dim_eta P.hp.2) (r_n0 64)) (p2_nat_mul_le 64 6 (-1055) (-1049) rfl rfl))
      hinvW50 rfl) (p2_le_one rfl)
  have h28m : 28 * u64 * (T2.M_h1 + 1) ≤ (1 / 3) * T2.M_h1 + 1 / (16 * (P.p : Rat)) := by
    rw [Rat.mul_add (28 * u64), Rat.mul_one]
    exact r_add_le (r_mr h28_3 hMh10) h28
  have h316 : 1 / (16 * (P.p : Rat)) + 1 / (16 * (P.p : Rat)) + 1 / (16 * (P.p : Rat)) ≤
      1 / (4 * (P.p : Rat)) := by
    rw [show 1 / (16 * (P.p : Rat)) + 1 / (16 * (P.p : Rat)) + 1 / (16 * (P.p : Rat)) =
        (1 + 1 + 1) / (16 * (P.p : Rat)) by rw [r_add_div, r_add_div],
      r_nadd 1 1 2 rfl, r_nadd 2 1 3 rfl,
      rat_div_le_iff h16pPos, show 1 / (4 * (P.p : Rat)) * (16 * (P.p : Rat)) = 4 by
        rw [r_div_mul, Rat.one_mul, show 16 * (P.p : Rat) = 4 * (4 * (P.p : Rat)) by
          rw [← Rat.mul_assoc, r_nmul 4 4 16 rfl],
          Rat.mul_div_cancel (r_ne_of_pos (r_mp (r_nlt 0 4 rfl) hpPos))]]
    exact r_nle 3 4 rfl
  refine ⟨hh1Ub, ?_⟩
  have h1 := r_tr hh1Ub (r_add_le (r_add3_le hcapSqLe h28m h4ew1') h4e)
  rw [show T2.M_h1 + ((1 / 3) * T2.M_h1 + 1 / (16 * (P.p : Rat))) + 1 / (16 * (P.p : Rat)) +
      1 / (16 * (P.p : Rat)) =
    (T2.M_h1 + (1 / 3) * T2.M_h1) +
      (1 / (16 * (P.p : Rat)) + 1 / (16 * (P.p : Rat)) + 1 / (16 * (P.p : Rat))) by ac_rfl,
    r_one_add_mul (1 / 3 : Rat), r_nadd_q 1 1 3 4 rfl] at h1
  exact r_tr h1 (r_al h316)

/-- Final Elitist exit step (`two_gw_lo`, `h1_hi = u_max² / two_gw_lo`, `res = h1_hi + h2_hi`)
combining `tier2_elitist_cancellation` with FP bounds (`<= std3`). -/
public theorem t2_elit_exit_step {P : UnifiedProb} (T2 : Tier2DualGapRegime P)
    (gF : Fin P.effNg) (hKindEl : P.gKind gF = .elitist) (hgwPos : 0 < P.gWeight gF)
    {β : RVec P.p} {θ : RVec P.n} (hBox : P.BoxFeas β)
    {gw cap uMax h2Hi : BitVec 64}
    (hgwV : f64ValRat gw = P.gWeight gF)
    (hcapNN : 0 ≤ f64ValRat cap) (hcapLeMu : f64ValRat cap ≤ T2.M_u)
    (huNN : 0 ≤ f64ValRat uMax) (huLeCap : f64ValRat uMax ≤ f64ValRat cap)
    (hcapErr : (f64ValRat cap - P.gWeight gF * rangeSum (P.g0 gF) (P.g1 gF) (fun c =>
      (β c).abs)).abs ≤
      4 * (P.p : Rat) * u64 * (T2.R.M_w * ((P.p : Rat) * T2.R.M_β)) + 4 * (P.p : Rat) * (T2.R.M_w +
        1) * eta64)
    (hh2Abs : (f64ValRat h2Hi).abs ≤
      ((P.g1 gF - P.g0 gF : Nat) : Rat) *
        (T2.R.M_β * (T2.M_w_v + T2.R.M_lam) + T2.R.M_ρ * ratSq T2.R.M_β +
          T2.M_conj_t2 / (2 * (P.p : Rat))))
    (hh2Gap : rangeSum (P.g0 gF) (P.g1 gF) (fun j => P.penCoord j (T2.βstar j)) + f64ValRat h2Hi -
        rangeSum (P.g0 gF) (P.g1 gF) (fun j => T2.βstar j * P.xtVec θ j) ≤
      -(f64ValRat cap * rangeSum (P.g0 gF) (P.g1 gF) (fun j => (T2.βstar j).abs)) +
      ((P.g1 gF - P.g0 gF : Nat) : Rat) *
        (T2.C_coord_global * (normSq (vecSub β T2.βstar) + normSq (vecSub θ (P.res β))) +
          ratSq (f64ValRat cap - P.gWeight gF * rangeSum (P.g0 gF) (P.g1 gF) (fun j =>
            (T2.βstar j).abs)) / T2.R.ρMin +
          (4 * ratSq (2 * T2.δ_w_v)) / T2.R.ρMin +
          T2.δ_conj_t2 + 16 * u64 * T2.M_conj_t2 + 4 * eta64)) :
    (2 * f64ValRat gw).abs ≤ pow2Z 950 ∧
    ∀ twoGwLo : BitVec 64,
      2 * f64ValRat gw - 4 * u64 * (2 * f64ValRat gw).abs - 4 * eta64 ≤ f64ValRat twoGwLo →
      f64ValRat twoGwLo ≤ 2 * f64ValRat gw →
      0 < f64ValRat twoGwLo ∧
      (f64ValRat uMax * f64ValRat uMax).abs ≤ pow2Z 950 ∧
      ∀ sqHi : BitVec 64,
        f64ValRat uMax * f64ValRat uMax ≤ f64ValRat sqHi →
        f64ValRat sqHi ≤ f64ValRat uMax * f64ValRat uMax +
          4 * u64 * (f64ValRat uMax * f64ValRat uMax).abs + 4 * eta64 →
        (f64ValRat sqHi / f64ValRat twoGwLo).abs ≤ pow2Z 950 ∧
        ∀ h1Hi : BitVec 64,
          f64ValRat sqHi / f64ValRat twoGwLo ≤ f64ValRat h1Hi →
          f64ValRat h1Hi ≤ f64ValRat sqHi / f64ValRat twoGwLo +
            4 * u64 * (f64ValRat sqHi / f64ValRat twoGwLo).abs + 4 * eta64 →
          (f64ValRat h1Hi + f64ValRat h2Hi).abs ≤ pow2Z 950 ∧
          ∀ res : BitVec 64,
            f64ValRat h1Hi + f64ValRat h2Hi ≤ f64ValRat res →
            f64ValRat res ≤ f64ValRat h1Hi + f64ValRat h2Hi +
              4 * u64 * (f64ValRat h1Hi + f64ValRat h2Hi).abs + 4 * eta64 →
            (f64ValRat res).abs ≤
              3 * (((P.g1 gF - P.g0 gF : Nat) : Rat) / (P.p : Rat)) * T2.M_conj_t2 ∧
            P.blockPen gF T2.βstar (T2.sStar gF) + f64ValRat res -
                rangeSum (P.g0 gF) (P.g1 gF) (fun j => T2.βstar j * P.xtVec θ j) ≤
              T2.C_blk_dual * rangeSum (P.g0 gF) (P.g1 gF) (fun j => ratSq (β j - T2.βstar j)) +
              ((P.g1 gF - P.g0 gF : Nat) : Rat) *
                (T2.C_coord_global * (normSq (vecSub β T2.βstar) + normSq (vecSub θ (P.res β))) +
                  T2.E_coord_dual_fp) +
              T2.E_blk_dual_fp := by
  obtain ⟨_, _, _, _, _, hMu345, _, _, _, _, _, _, _, _, hMh10, _, hMconj0, hMconj762⟩ :=
    t2_pow2_bounds T2
  have hgwNN : 0 ≤ P.gWeight gF := Rat.le_of_lt hgwPos
  have hgwLo : T2.R.wMin ≤ P.gWeight gF := T2.hElitGwLo gF hKindEl hgwPos
  have hgwUb : P.gWeight gF ≤ T2.R.M_w := T2.R.hgwHi gF
  have h2gw950 : (2 * f64ValRat gw).abs ≤ pow2Z 950 := by
    rw [hgwV, rat_abs_of_nn (r_mn (r_n0 2) hgwNN)]
    exact r_tr (r_ml (r_tr hgwUb T2.R.hNoOverflow.2.2.2.2.2.1) (r_n0 2))
      (p2_nat_mul_le 2 1 100 950 rfl rfl)
  refine ⟨h2gw950, fun twoGwLo h2Lo h2Le => ?_⟩
  rw [hgwV, rat_abs_of_nn (r_mn (r_n0 2) hgwNN)] at h2Lo; rw [hgwV] at h2Le
  have h4eLe : 4 * eta64 ≤ 4 * u64 * (2 * P.gWeight gF) := by
    have hgw2 : pow2Z (-50) ≤ P.gWeight gF := r_tr T2.R.hNoOverflow.2.2.2.2.2.2.2.1 hgwLo
    have h1 : 4 * eta64 ≤ pow2Z (-100) := p2_nat_mul_le 4 2 (-1075) (-100) rfl rfl
    have h2 : pow2Z (-100) ≤ 4 * u64 * (2 * P.gWeight gF) := by
      have h8 : pow2Z (-100) = (4 * u64) * (2 * pow2Z (-50)) := by
        unfold u64
        rw [show 4 * pow2Z (-53) * (2 * pow2Z (-50)) =
            (4 * 2) * (pow2Z (-53) * pow2Z (-50)) by ac_rfl,
          r_nmul 4 2 8 rfl, ← pow2Z_add,
          show (-53 : Int) + (-50) = -103 from of_decide_eq_true rfl,
          show (8 : Rat) = pow2Z ((3 : Nat) : Int) by rw [pow2Z_nat_eq 3]; rfl,
          ← pow2Z_add, show ((3 : Nat) : Int) + (-103) = -100 from of_decide_eq_true rfl]
      rw [h8]
      exact r_ml (r_ml hgw2 (r_n0 2)) (r_mn (r_n0 4) r_u64_nn)
    exact r_tr h1 h2
  have h8u : 8 * u64 ≤ 1 / 4 :=
    r_tr (p2_nat_mul_le 8 3 (-53) (-50) rfl rfl) (p2_le_frac (-50) 12 1 4 rfl rfl)
  have h2gwLb : (1 - 8 * u64) * (2 * P.gWeight gF) ≤ f64ValRat twoGwLo := by
    refine r_tr ?_ h2Lo
    rw [r_sub_mul (1 : Rat), Rat.one_mul, ← r_nadd 4 4 8 rfl, Rat.add_mul (4 : Rat) 4,
      Rat.add_mul (4 * u64), Rat.sub_eq_add_neg (2 * P.gWeight gF),
      Rat.sub_eq_add_neg (2 * P.gWeight gF), Rat.sub_eq_add_neg, Rat.neg_add, Rat.add_assoc]
    exact r_al (r_al (r_neg_le_neg h4eLe))
  have h2gwPos : 0 < f64ValRat twoGwLo := by
    have h1 : 3 / 4 ≤ 1 - 8 * u64 := by
      have := r_sub_le_sub (Rat.le_refl (a := (1 : Rat))) h8u
      rwa [r_one_sub_q 1 4 3 rfl] at this
    have h34p : (0 : Rat) < 3 / 4 := Rat.not_le.mp fun h => Rat.not_le.mpr (r_nlt 0 3 rfl)
      (by have := r_mr h (r_n0 4); rwa [Rat.zero_mul, r_qmul_n 3 4 4 3 rfl] at this)
    exact r_lt_le (r_mp h34p (r_mp (r_nlt 0 2 rfl) hgwPos))
      (r_tr (r_mr h1 (r_mn (r_n0 2) hgwNN)) h2gwLb)
  have hu2_950 : (f64ValRat uMax * f64ValRat uMax).abs ≤ pow2Z 950 := by
    rw [rat_abs_of_nn (r_mn huNN huNN)]
    have huMu : f64ValRat uMax ≤ pow2Z 345 := r_tr (r_tr huLeCap hcapLeMu) hMu345
    exact p2_mul_le huNN huNN huMu huMu rfl
  refine ⟨h2gwPos, hu2_950, fun sqHi hsqGe hsqLe => ?_⟩
  rw [rat_abs_of_nn (r_mn huNN huNN)] at hsqLe
  have hsqNN : 0 ≤ f64ValRat sqHi := r_tr (r_mn huNN huNN) hsqGe
  obtain ⟨_, _, hdiv950, hh1Cont⟩ := t2_elit_exit_h1_bounds T2 gF hKindEl hgwPos hcapNN hcapLeMu
    huNN huLeCap h2gwLb h2gwPos hsqGe hsqLe
  refine ⟨hdiv950, fun h1Hi hh1Ge hh1Le => ?_⟩
  rw [rat_abs_of_nn (r_div_nn hsqNN h2gwPos)] at hh1Le
  have hh1NN : 0 ≤ f64ValRat h1Hi := r_tr (r_div_nn hsqNN h2gwPos) hh1Ge
  obtain ⟨hh1Ub, hh1Max⟩ := hh1Cont h1Hi hh1Ge hh1Le
  have hpPos : (0 : Rat) < (P.p : Rat) := Rat.natCast_lt_natCast.mpr P.hp.1
  have hszGe1 : (1 : Rat) ≤ ((P.g1 gF - P.g0 gF : Nat) : Rat) := by
    have h01 : P.g0 gF < P.g1 gF := P.hgPtrMono gF
    have h1 : 1 ≤ P.g1 gF - P.g0 gF := Nat.sub_pos_of_lt h01
    exact Rat.natCast_le_natCast.mpr h1
  have hszLeP : ((P.g1 gF - P.g0 gF : Nat) : Rat) / (P.p : Rat) ≤ 1 := by
    rw [rat_div_le_iff hpPos, Rat.one_mul]
    exact Rat.natCast_le_natCast.mpr (Nat.le_trans (Nat.sub_le _ _) (P.g1_le_p gF))
  have hnnA : 0 ≤ T2.R.M_β * (T2.M_w_v + T2.R.M_lam) + T2.R.M_ρ * ratSq T2.R.M_β :=
    r_an (r_mn T2.R.hMβ (r_an (t2_pow2_bounds T2).2.2.2.2.2.2.1 T2.R.hMlam))
      (r_mn T2.R.hMρ (ratSq_nonneg _))
  have hMconjDef : T2.M_conj_t2 = (P.p : Rat) * (T2.R.M_β * (T2.M_w_v + T2.R.M_lam) +
      T2.R.M_ρ * ratSq T2.R.M_β + T2.M_h1) + 1 := rfl
  have hMconjGe1 : (1 : Rat) ≤ T2.M_conj_t2 := by
    rw [hMconjDef]; exact r_le_add_l (r_mn r_nn (r_an hnnA hMh10))
  have hsumAbs : (f64ValRat h1Hi + f64ValRat h2Hi).abs ≤
      (5 / 2) * (((P.g1 gF - P.g0 gF : Nat) : Rat) / (P.p : Rat)) * T2.M_conj_t2 := by
    have htri := rat_abs_add_le (f64ValRat h1Hi) (f64ValRat h2Hi)
    rw [rat_abs_of_nn hh1NN] at htri
    have hPerCoord : (4 / 3) * T2.M_h1 + 1 / (4 * (P.p : Rat)) +
        (T2.R.M_β * (T2.M_w_v + T2.R.M_lam) + T2.R.M_ρ * ratSq T2.R.M_β +
          T2.M_conj_t2 / (2 * (P.p : Rat))) ≤
        (5 / 2) * (T2.M_conj_t2 / (P.p : Rat)) := by
      have hdiv : T2.R.M_β * (T2.M_w_v + T2.R.M_lam) + T2.R.M_ρ * ratSq T2.R.M_β + T2.M_h1 +
          1 / (P.p : Rat) = T2.M_conj_t2 / (P.p : Rat) := by
        rw [hMconjDef, r_add_div, Rat.mul_comm (P.p : Rat),
          Rat.mul_div_cancel (r_ne_of_pos hpPos)]
      have hMh1Div : T2.M_h1 ≤ T2.M_conj_t2 / (P.p : Rat) := by
        rw [← hdiv]
        exact r_tr (r_le_add_l hnnA) (r_le_add_r (r_div_nn r_nn hpPos))
      have hBnd1 : T2.R.M_β * (T2.M_w_v + T2.R.M_lam) + T2.R.M_ρ * ratSq T2.R.M_β + T2.M_h1 ≤
          T2.M_conj_t2 / (P.p : Rat) := by
        rw [← hdiv]; exact r_le_add_r (r_div_nn r_nn hpPos)
      have hdiv1 : 1 / (4 * (P.p : Rat)) ≤ (1 / 4) * (T2.M_conj_t2 / (P.p : Rat)) := by
        have h1 := r_div_le hMconjGe1 (r_mp (r_nlt 0 4 rfl) hpPos)
        rwa [show T2.M_conj_t2 / (4 * (P.p : Rat)) = (1 / 4) * (T2.M_conj_t2 / (P.p : Rat)) by
          rw [Rat.div_def, Rat.div_def, Rat.div_def, Rat.one_mul,
            r_inv_mul (by decide : (4 : Rat) ≠ 0) (r_ne_of_pos hpPos)]; ac_rfl] at h1
      have hdiv2 : T2.M_conj_t2 / (2 * (P.p : Rat)) = (1 / 2) * (T2.M_conj_t2 / (P.p : Rat)) := by
        rw [Rat.div_def, Rat.div_def, Rat.div_def, Rat.one_mul,
          r_inv_mul (by decide : (2 : Rat) ≠ 0) (r_ne_of_pos hpPos)]; ac_rfl
      rw [hdiv2, ← r_nadd_q 1 1 3 4 rfl, Rat.add_mul (1 : Rat) (1 / 3), Rat.one_mul,
        show T2.M_h1 + (1 / 3) * T2.M_h1 + 1 / (4 * (P.p : Rat)) +
            (T2.R.M_β * (T2.M_w_v + T2.R.M_lam) + T2.R.M_ρ * ratSq T2.R.M_β +
              (1 / 2) * (T2.M_conj_t2 / (P.p : Rat))) =
          (T2.R.M_β * (T2.M_w_v + T2.R.M_lam) + T2.R.M_ρ * ratSq T2.R.M_β + T2.M_h1) +
            (1 / 3) * T2.M_h1 + 1 / (4 * (P.p : Rat)) +
            (1 / 2) * (T2.M_conj_t2 / (P.p : Rat)) by ac_rfl]
      have hSum := r_add_le (r_add3_le hBnd1 (r_ml hMh1Div (r_qnn 1 3 rfl)) hdiv1)
        (Rat.le_refl (a := (1 / 2) * (T2.M_conj_t2 / (P.p : Rat))))
      refine r_tr hSum ?_
      rw [show T2.M_conj_t2 / (P.p : Rat) + (1 / 3) * (T2.M_conj_t2 / (P.p : Rat)) +
          (1 / 4) * (T2.M_conj_t2 / (P.p : Rat)) + (1 / 2) * (T2.M_conj_t2 / (P.p : Rat)) =
        (((1 + 1 / 3) + 1 / 4) + 1 / 2) * (T2.M_conj_t2 / (P.p : Rat)) by
          rw [Rat.add_mul ((1 + 1 / 3) + 1 / 4 : Rat), Rat.add_mul (1 + 1 / 3 : Rat),
            Rat.add_mul (1 : Rat), Rat.one_mul]]
      have hcoef : (((1 : Rat) + 1 / 3) + 1 / 4) + 1 / 2 ≤ 5 / 2 := by
        rw [r_nadd_q 1 1 3 4 rfl]
        have h43 : (4 / 3 : Rat) = 16 / 12 :=
          Rat.le_antisymm (r_qle 4 3 16 12 rfl) (r_qle 16 12 4 3 rfl)
        have h14 : (1 / 4 : Rat) = 3 / 12 :=
          Rat.le_antisymm (r_qle 1 4 3 12 rfl) (r_qle 3 12 1 4 rfl)
        have h12 : (1 / 2 : Rat) = 6 / 12 :=
          Rat.le_antisymm (r_qle 1 2 6 12 rfl) (r_qle 6 12 1 2 rfl)
        rw [h43, h14, h12, Rat.div_def, Rat.div_def, Rat.div_def, ← Rat.add_mul, ← Rat.add_mul,
          r_nadd 16 3 19 rfl, r_nadd 19 6 25 rfl, ← Rat.div_def]
        exact r_qle 25 12 5 2 rfl
      exact r_mr hcoef (r_div_nn hMconj0 hpPos)
    have hh1Sz : f64ValRat h1Hi ≤
        ((P.g1 gF - P.g0 gF : Nat) : Rat) * ((4 / 3) * T2.M_h1 + 1 / (4 * (P.p : Rat))) :=
      r_tr hh1Max (r_le_scale hszGe1 (r_an (r_mn (r_qnn 4 3 rfl) hMh10)
        (r_div_nn r_nn (r_mp (r_nlt 0 4 rfl) hpPos))))
    have h1 := r_tr htri (r_add_le hh1Sz hh2Abs)
    rw [← Rat.mul_add ((P.g1 gF - P.g0 gF : Nat) : Rat)] at h1
    have h2 := r_tr h1 (r_ml hPerCoord r_nn)
    rwa [show ((P.g1 gF - P.g0 gF : Nat) : Rat) * ((5 / 2) * (T2.M_conj_t2 / (P.p : Rat))) =
      (5 / 2) * (((P.g1 gF - P.g0 gF : Nat) : Rat) / (P.p : Rat)) * T2.M_conj_t2 by
        rw [Rat.div_def T2.M_conj_t2, Rat.div_def ((P.g1 gF - P.g0 gF : Nat) : Rat)]; ac_rfl] at h2
  have hsum950 : (f64ValRat h1Hi + f64ValRat h2Hi).abs ≤ pow2Z 950 := by
    have h1 : (5 / 2) * (((P.g1 gF - P.g0 gF : Nat) : Rat) / (P.p : Rat)) * T2.M_conj_t2 ≤
        4 * T2.M_conj_t2 := by
      rw [Rat.mul_assoc (5 / 2 : Rat)]
      exact r_tr (r_ml (r_scale_le hszLeP hMconj0) (r_qnn 5 2 rfl))
        (r_mr (r_qle_n 5 2 4 rfl) hMconj0)
    exact r_tr hsumAbs (r_tr h1 (r_tr (r_ml hMconj762 (r_n0 4))
      (p2_nat_mul_le 4 2 762 950 rfl rfl)))
  refine ⟨hsum950, fun res hresGe hresLe => ?_⟩
  have hresAbs : (f64ValRat res).abs ≤
      3 * (((P.g1 gF - P.g0 gF : Nat) : Rat) / (P.p : Rat)) * T2.M_conj_t2 := by
    have hszPNN : 0 ≤ (((P.g1 gF - P.g0 gF : Nat) : Rat) / (P.p : Rat)) * T2.M_conj_t2 :=
      r_mn (r_div_nn r_nn hpPos) hMconj0
    have h4e : 4 * eta64 ≤
        (1 / 4) * (((P.g1 gF - P.g0 gF : Nat) : Rat) / (P.p : Rat)) * T2.M_conj_t2 := by
      have h1 : 4 * eta64 ≤ 1 / (4 * (P.p : Rat)) := by
        rw [rat_le_div_iff (r_mp (r_nlt 0 4 rfl) hpPos),
          show 4 * eta64 * (4 * (P.p : Rat)) = (4 * 4) * ((P.p : Rat) * eta64) by ac_rfl,
          r_nmul 4 4 16 rfl]
        exact r_tr (r_ml (r_dim_eta P.hp.2) (r_n0 16))
          (r_tr (p2_nat_mul_le 16 4 (-1055) 0 rfl rfl) (p2_le_one rfl))
      have h2 := r_div_le (rat_mul_le_mul_nn (r_n0 1) (r_n0 1) hszGe1 hMconjGe1)
        (r_mp (r_nlt 0 4 rfl) hpPos)
      rw [Rat.one_mul, show ((P.g1 gF - P.g0 gF : Nat) : Rat) * T2.M_conj_t2 / (4 * (P.p : Rat)) =
        (1 / 4) * (((P.g1 gF - P.g0 gF : Nat) : Rat) / (P.p : Rat)) * T2.M_conj_t2 by
          rw [Rat.div_def (_ * _), Rat.div_def (1 : Rat) 4,
            Rat.div_def ((P.g1 gF - P.g0 gF : Nat) : Rat),
            Rat.one_mul, r_inv_mul (by decide : (4 : Rat) ≠ 0) (r_ne_of_pos hpPos)]; ac_rfl] at h2
      exact r_tr h1 h2
    have h4s : 4 * u64 * (f64ValRat h1Hi + f64ValRat h2Hi).abs ≤
        (1 / 4) * (((P.g1 gF - P.g0 gF : Nat) : Rat) / (P.p : Rat)) * T2.M_conj_t2 := by
      have h1 := r_ml hsumAbs (r_mn (r_n0 4) r_u64_nn)
      rw [show 4 * u64 * ((5 / 2) * (((P.g1 gF - P.g0 gF : Nat) : Rat) / (P.p : Rat)) *
            T2.M_conj_t2) =
          ((5 / 2 * 4) * u64) *
            ((((P.g1 gF - P.g0 gF : Nat) : Rat) / (P.p : Rat)) * T2.M_conj_t2) by ac_rfl,
        r_qmul_n 5 2 4 10 rfl] at h1
      have h10 : 10 * u64 ≤ 1 / 4 :=
        r_tr (p2_nat_mul_le 10 4 (-53) (-49) rfl rfl) (p2_le_frac (-49) 12 1 4 rfl rfl)
      rw [Rat.mul_assoc (1 / 4 : Rat)]
      exact r_tr h1 (r_mr h10 hszPNN)
    have ⟨hloS, hhiS⟩ := rat_abs_le_iff.mp hsumAbs
    have h52_3 : (5 / 2 : Rat) + 1 / 4 + 1 / 4 = 3 := by
      have h52 : (5 / 2 : Rat) = 10 / 4 := Rat.le_antisymm (r_qle 5 2 10 4 rfl) (r_qle 10 4 5 2 rfl)
      rw [h52, Rat.div_def, Rat.div_def, ← Rat.add_mul, ← Rat.add_mul, r_nadd 10 1 11 rfl,
        r_nadd 11 1 12 rfl, ← Rat.div_def, r_qeq_n 12 4 3 rfl]
    rw [rat_abs_le_iff]; refine ⟨?_, ?_⟩
    · refine r_tr ?_ (r_tr hloS hresGe)
      rw [Rat.mul_assoc 3, Rat.mul_assoc (5 / 2 : Rat)]
      exact r_neg_le_neg (r_mr (r_qle_n 5 2 3 rfl) hszPNN)
    · have h1 := r_tr hresLe (r_add3_le hhiS h4s h4e)
      rwa [Rat.mul_assoc (5 / 2 : Rat), Rat.mul_assoc (1 / 4 : Rat), ← Rat.add_mul, ← Rat.add_mul,
        h52_3, ← Rat.mul_assoc 3] at h1
  exact ⟨hresAbs, t2_elit_exit_gap_bound T2 gF hKindEl hgwPos hBox hcapErr hh2Gap hh1Ub hsumAbs
    hresLe⟩

/-! ## 2. FrameCalc WP Proof for Case 3 (`ELITIST_L12`) (`<= std3`) -/

public theorem t2_elitist_gen_step {P : UnifiedProb} {g0 j : Nat} (hg0 : g0 ≤ j) (hj : j < P.p)
    {v : RVec P.p} {uMax uMax' uj h2Hi cj h2Hi' : BitVec 64}
    (huLe : f64ValRat uMax ≤ f64ValRat uMax')
    (hujBd : (f64ValRat uj).abs ≤ f64ValRat uMax')
    (hPrev : ∃ u c : RVec P.p,
      (∀ k : Fin P.p, g0 ≤ k.val → k.val < j → (u k).abs ≤ f64ValRat uMax) ∧
      (∀ k : Fin P.p, g0 ≤ k.val → k.val < j →
        ∀ z : Rat, loSat (P.lo k) z → hiSat (P.hi k) z → (v k - u k) * z ≤ P.penCoord k z + c k) ∧
      rangeSum g0 j c ≤ f64ValRat h2Hi)
    (hCj : ∀ z : Rat, loSat (P.lo ⟨j, hj⟩) z → hiSat (P.hi ⟨j, hj⟩) z →
      (v ⟨j, hj⟩ - f64ValRat uj) * z ≤ P.penCoord ⟨j, hj⟩ z + f64ValRat cj)
    (hAdd : f64ValRat h2Hi + f64ValRat cj ≤ f64ValRat h2Hi') :
    ∃ u' c' : RVec P.p,
      (∀ k : Fin P.p, g0 ≤ k.val → k.val < j + 1 → (u' k).abs ≤ f64ValRat uMax') ∧
      (∀ k : Fin P.p, g0 ≤ k.val → k.val < j + 1 →
        ∀ z : Rat, loSat (P.lo k) z → hiSat (P.hi k) z → (v k - u' k) * z ≤ P.penCoord k z + c' k) ∧
      rangeSum g0 (j + 1) c' ≤ f64ValRat h2Hi' := by
  obtain ⟨u, c, hu, hc, hsum⟩ := hPrev
  refine ⟨fun k => if k.val = j then f64ValRat uj else u k,
    fun k => if k.val = j then f64ValRat cj else c k, ?_, ?_, ?_⟩
  · intro k hk1 hk2; dsimp only; by_cases hkj : k.val = j
    · rw [ite_eq_left hkj]; exact hujBd
    · rw [ite_eq_right hkj]
      exact r_tr (hu k hk1 (Nat.lt_of_le_of_ne (Nat.le_of_lt_succ hk2) hkj)) huLe
  · intro k hk1 hk2 z hlo hhi; dsimp only; by_cases hkj : k.val = j
    · rw [ite_eq_left hkj, ite_eq_left hkj]; have hkeq : k = ⟨j, hj⟩ := Fin.ext hkj; rw [hkeq]
      exact hCj z (hkeq ▸ hlo) (hkeq ▸ hhi)
    · rw [ite_eq_right hkj, ite_eq_right hkj]
      exact hc k hk1 (Nat.lt_of_le_of_ne (Nat.le_of_lt_succ hk2) hkj) z hlo hhi
  · rw [rangeSum_update hg0 hj c (f64ValRat cj)]; exact r_tr (r_ar hsum) hAdd

public theorem t2_elitist_general_blockConj (P : UnifiedProb) (g : Fin P.effNg)
    (v u c : RVec P.p) {uMax twoGwLo h1 h2 res : Rat}
    (hkind : P.gKind g = .elitist) (hgw : 0 < P.gWeight g) (huMaxNN : 0 ≤ uMax)
    (huBd : ∀ j : Fin P.p, P.g0 g ≤ j.val → j.val < P.g1 g → (u j).abs ≤ uMax)
    (hcBd : ∀ j : Fin P.p, P.g0 g ≤ j.val → j.val < P.g1 g →
      ∀ z : Rat, loSat (P.lo j) z → hiSat (P.hi j) z → (v j - u j) * z ≤ P.penCoord j z + c j)
    (htwo : 0 < twoGwLo) (htwoLe : twoGwLo ≤ 2 * P.gWeight g)
    (hh1 : ratSq uMax / twoGwLo ≤ h1) (hh2 : rangeSum (P.g0 g) (P.g1 g) c ≤ h2)
    (hres : h1 + h2 ≤ res) :
    P.BlockConjBound g v res := by
  have hbase := P.blockConj_elitist g v u c hkind hgw huMaxNN huBd hcBd
  have hdivLe : ratSq uMax / (2 * P.gWeight g) ≤ ratSq uMax / twoGwLo :=
    r_div_anti htwo htwoLe (ratSq_nonneg uMax)
  exact blockConjBound_mono hbase (r_tr (r_add_le (r_tr hdivLe hh1) hh2) hres)

public theorem t2_elit_h2abs_step {k : Nat} {h2 h2' cj cEx B δ e : Rat}
    (h0 : h2.abs ≤ (k : Rat) * (B + δ + e)) (hc : cEx.abs ≤ B)
    (hlo : cEx ≤ cj) (hge : h2 + cj ≤ h2') (hub : h2' ≤ h2 + cEx + δ + e) (_hδe : 0 ≤ δ + e) :
    h2'.abs ≤ ((k + 1 : Nat) : Rat) * (B + δ + e) := by
  rw [Rat.natCast_add, show ((1 : Nat) : Rat) = 1 from rfl, Rat.add_mul (k : Rat) 1, Rat.one_mul]
  have ⟨h0L, h0H⟩ := rat_abs_le_iff.mp h0
  have ⟨hcL, hcH⟩ := rat_abs_le_iff.mp hc
  rw [rat_abs_le_iff]; refine ⟨?_, ?_⟩
  · rw [Rat.neg_add, show -(B + δ + e) = -B + -(δ + e) by rw [Rat.add_assoc, Rat.neg_add]]
    have h1 := r_add_le h0L (r_tr (by
      have := r_al (c := -B) (r_neg_le_neg _hδe); rwa [Rat.neg_zero, Rat.add_zero] at this)
      (r_tr hcL hlo))
    exact r_tr h1 hge
  · have h1 := r_add_le h0H hcH
    exact r_tr (r_tr hub (r_ar (c := e) (r_ar (c := δ) h1)))
      (r_le_of_eq (show (k : Rat) * (B + δ + e) + B + δ + e =
        (k : Rat) * (B + δ + e) + (B + δ + e) by ac_rfl))


#assert_std3 t2_elit_exit_step

end LeanQbe.T.Examples.NumOpt.Proofs.DualGap.Tier2GroupElitMath
