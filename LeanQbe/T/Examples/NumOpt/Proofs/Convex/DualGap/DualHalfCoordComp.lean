/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.NumOpt.Proofs.Convex.DualGap.Specs
import LeanQbe.T.FlatLemmas
import LeanQbe.T.Examples.GrindCheckers.Common.ProofPrelude
meta import LeanQbe.T.Logic.FrameCalc.C0Stepper
meta import LeanQbe.T.Logic.FrameCalc.Std.C0
meta import LeanQbe.T.Native.Std3Guard

/-!
# `NumOpt.Proofs.DualGap.DualHalfCoordComp`: Completeness WP for Half-Line & Coord Conjugates

Verifies `bwen_half_conj_hi` (`bwenHalfConjHiCompSpec`) and `bwen_coord_conj_hi_p`
(`bwenCoordConjHiPCompSpec`) on Tier-1 finite-box problems (`<= std3`, zero `sorry`).
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.canonAddr true
set_option framecalc.foldPk true

namespace LeanQbe.T.Examples.NumOpt.Proofs.DualGap.DualHalfCoordComp

open Std Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.FC.Ext FC.Head LeanQbe.T.Frontend.C0
open LeanQbe.T.Examples.NumOpt.Spec
open LeanQbe.T.Examples.NumOpt.Src.Checker
open LeanQbe.T.Examples.NumOpt.Proofs
open LeanQbe.T.Examples.NumOpt.Proofs.CheckerSpecs
open LeanQbe.T.Examples.NumOpt.Proofs.DualGap.Specs
open LeanQbe.T.Examples.GrindCheckers.Common
open scoped LeanQbe.T.FC LeanQbe.T.FC.Wnf LeanQbe.T.C0Grind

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
private theorem r_mul_le {a b c d : Rat} (ha : 0 ≤ a) (hb : 0 ≤ b) (hac : a ≤ c) (hbd : b ≤ d) :
    a * b ≤ c * d := r_tr (r_mr hac hb) (r_ml hbd (r_tr ha hac))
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
private theorem r_one_add_mul (c x : Rat) : x + c * x = (1 + c) * x := by
  rw [Rat.add_mul, Rat.one_mul]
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
private theorem r_sub_le_sub {a b c d : Rat} (h1 : a ≤ b) (h2 : d ≤ c) : a - c ≤ b - d := by
  rw [Rat.sub_eq_add_neg, Rat.sub_eq_add_neg]; exact r_add_le h1 (r_neg_le_neg h2)
private theorem r_sub_mul (a b c : Rat) : (a - b) * c = a * c - b * c := by
  rw [Rat.sub_eq_add_neg, Rat.add_mul, Rat.neg_mul, Rat.sub_eq_add_neg]
private theorem r_mul_sub (a b c : Rat) : a * (b - c) = a * b - a * c := by
  rw [Rat.mul_comm a, r_sub_mul, Rat.mul_comm b, Rat.mul_comm c]
private theorem r_add_div (a b c : Rat) : (a + b) / c = a / c + b / c := by
  rw [Rat.div_def, Rat.div_def, Rat.div_def, Rat.add_mul]
private theorem r_mul_div (a b c : Rat) : a * (b / c) = (a * b) / c := by
  rw [Rat.div_def, Rat.div_def, Rat.mul_assoc]
private theorem r_div_mul (a b c : Rat) : (a / b) * c = (a * c) / b := by
  rw [Rat.div_def, Rat.div_def]; ac_rfl
private theorem r_div_le {x y d : Rat} (h : x ≤ y) (hd : 0 < d) : x / d ≤ y / d :=
  rat_div_le_div_of_nonneg_right h hd
private theorem r_div_nn {x d : Rat} (hx : 0 ≤ x) (hd : 0 < d) : 0 ≤ x / d :=
  rat_div_nonneg hx hd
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
private theorem r_abs_of_nn {a : Rat} (h : 0 ≤ a) : a.abs = a := by
  rw [rat_abs_eq, ite_eq_left h]
private theorem r_sq_mul (a b : Rat) : ratSq (a * b) = ratSq a * ratSq b := by
  unfold ratSq; ac_rfl
private theorem r_nat_pos {n : Nat} (h : Nat.ble 1 n = true) : (0 : Rat) < (n : Rat) :=
  Rat.natCast_pos.mpr (Nat.le_of_ble_eq_true h)
private theorem r_nat_ne {n : Nat} (h : Nat.ble 1 n = true) : ((n : Nat) : Rat) ≠ 0 :=
  r_ne_of_pos (r_nat_pos h)
private theorem r_one_sub_q (a b c : Nat) (h : (Nat.ble 1 b && (a + c == b)) = true) :
    (1 : Rat) - OfNat.ofNat (α := Rat) a / OfNat.ofNat b = OfNat.ofNat c / OfNat.ofNat b := by
  have ⟨hb, heq⟩ := Bool.and_eq_true_iff.mp h
  change (1 : Rat) - (a : Rat) / (b : Rat) = (c : Rat) / (b : Rat)
  have hsum : (c : Rat) / (b : Rat) + (a : Rat) / (b : Rat) = 1 := by
    rw [← r_add_div, ← Rat.natCast_add, Nat.add_comm, beq_iff_eq.mp heq,
      Rat.div_def, Rat.mul_inv_cancel _ (r_nat_ne hb)]
  rw [← hsum, Rat.sub_eq_add_neg, Rat.add_assoc, Rat.add_neg_cancel, Rat.add_zero]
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
  r_tr (pow2Z_add a b ▸ r_mul_le hx0 hy0 hx hy) (p2_le hc)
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
    rw [pow2Z_ofNat_eq k]; exact Rat.natCast_le_natCast.mpr (Nat.le_of_ble_eq_true hck)
  exact p2_mul_le r_nn (Rat.le_of_lt (pow2Z_pos a)) hc Rat.le_refl hab
private theorem p2_le_inv_p2 (a : Int) (k : Nat) (h : decide (a + (k : Int) ≤ 0) = true) :
    pow2Z a ≤ 1 / ((2 ^ k : Nat) : Rat) := by
  have hk : (0 : Rat) < ((2 ^ k : Nat) : Rat) :=
    Rat.natCast_pos.mpr (Nat.pow_pos Nat.two_pos)
  rw [rat_le_div_iff hk, ← pow2Z_ofNat_eq k, ← pow2Z_add]; exact p2_le_one h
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
private theorem u64_le_pow2Z_z : u64 ≤ pow2Z (-53) := Rat.le_refl
private theorem eta64_le_pow2Z_z : eta64 ≤ pow2Z (-1075) := Rat.le_refl
private theorem r_u64_le_frac (c k num den : Nat)
    (hck : Nat.ble c (2 ^ k) = true)
    (h1 : decide ((k : Int) + (-53) + (12 : Int) ≤ 0) = true)
    (h2 : (Nat.ble 1 den && Nat.ble den (num * 2 ^ 12)) = true) :
    OfNat.ofNat (α := Rat) c * u64 ≤ OfNat.ofNat num / OfNat.ofNat den := by
  have hc : (c : Rat) ≤ pow2Z (k : Int) := by
    rw [pow2Z_ofNat_eq k]; exact Rat.natCast_le_natCast.mpr (Nat.le_of_ble_eq_true hck)
  exact r_tr (p2_mul_le (c := (k : Int) + (-53)) r_nn r_u64_nn hc u64_le_pow2Z_z
    (decide_eq_true (Int.le_refl _))) (p2_le_frac _ 12 num den h1 h2)
private theorem not_iv_is_finite_false {a : BitVec 64} (ha : f64IsFinite a = true)
    (hbad : (a &&& 9218868437227405312#64) = 9218868437227405312#64) : False :=
  (f64IsFinite_iff_expMask a).mp ha hbad
private theorem r_round_abs_le {x y : Rat} (hlo : x - 4 * u64 * x.abs - 4 * eta64 ≤ y)
    (hhi : y ≤ x + 4 * u64 * x.abs + 4 * eta64) :
    y.abs ≤ (9 / 8) * x.abs + 4 * eta64 := by
  have hu4 : 4 * u64 ≤ (1 : Rat) / 8 := r_u64_le_frac 4 2 1 8 rfl rfl rfl
  have hdiff : (y - x).abs ≤ 4 * u64 * x.abs + 4 * eta64 := by
    rw [rat_abs_le_iff]; refine ⟨?_, ?_⟩
    · rw [r_le_sub_iff, show -(4 * u64 * x.abs + 4 * eta64) + x =
        x - 4 * u64 * x.abs - 4 * eta64 by
          rw [Rat.neg_add, Rat.sub_eq_add_neg, Rat.sub_eq_add_neg]; ac_rfl]
      exact hlo
    · rw [r_sub_le_iff, show 4 * u64 * x.abs + 4 * eta64 + x =
        x + 4 * u64 * x.abs + 4 * eta64 by ac_rfl]
      exact hhi
  have htri := rat_abs_add_le (y - x) x
  rw [show (y - x) + x = y by
    rw [Rat.sub_eq_add_neg, Rat.add_assoc, Rat.neg_add_cancel, Rat.add_zero]] at htri
  have h1 := r_tr htri (r_ar (c := x.abs) (r_tr hdiff (r_ar (r_mr hu4 (rat_abs_nonneg x)))))
  rwa [show 1 / 8 * x.abs + 4 * eta64 + x.abs = (x.abs + (1 / 8) * x.abs) + 4 * eta64 by ac_rfl,
    r_one_add_mul (1 / 8 : Rat), r_nadd_q 1 1 8 9 rfl] at h1
private theorem r_half_quad_id {c ρ : Rat} (hρ : ρ ≠ 0) :
    c * (c / ρ) - (ρ / 2) * ratSq (c / ρ) = ratSq c / (2 * ρ) := by
  unfold ratSq
  rw [Rat.div_def, Rat.div_def, Rat.div_def, r_inv_mul (by decide : (2 : Rat) ≠ 0) hρ,
    show ρ * (2 : Rat)⁻¹ * (c * ρ⁻¹ * (c * ρ⁻¹)) =
      (ρ * ρ⁻¹) * (c * c * ((2 : Rat)⁻¹ * ρ⁻¹)) by ac_rfl,
    Rat.mul_inv_cancel ρ hρ, Rat.one_mul,
    show c * (c * ρ⁻¹) = (2 : Rat) * (c * c * ((2 : Rat)⁻¹ * ρ⁻¹)) by
      rw [show 2 * (c * c * ((2 : Rat)⁻¹ * ρ⁻¹)) =
        (2 * (2 : Rat)⁻¹) * (c * (c * ρ⁻¹)) by ac_rfl,
        Rat.mul_inv_cancel (2 : Rat) (by decide), Rat.one_mul],
    r_two_mul, Rat.sub_eq_add_neg, Rat.add_assoc, Rat.add_neg_cancel, Rat.add_zero]
private theorem r_eta_sq_le_rho {ρ : Rat} (hrhoLo : pow2Z (-200) ≤ ρ) :
    32 * ratSq eta64 ≤ pow2Z (-870) * (2 * ρ) := by
  have h1 : 32 * ratSq eta64 ≤ pow2Z (-2145) := by
    unfold ratSq eta64
    rw [← pow2Z_add, show (-1075 : Int) + (-1075) = -2150 from of_decide_eq_true rfl]
    exact p2_nat_mul_le 32 5 (-2150) (-2145) rfl rfl
  have h2 : pow2Z (-1069) ≤ pow2Z (-870) * (2 * ρ) := by
    have hpow : pow2Z (-1069) = pow2Z (-870) * (2 * pow2Z (-200)) := by
      rw [show pow2Z (-870) * (2 * pow2Z (-200)) = 2 * (pow2Z (-870) * pow2Z (-200)) by ac_rfl,
        ← pow2Z_add, show (-870 : Int) + (-200) = -1070 from of_decide_eq_true rfl,
        ← pow2Z_add_one (-1070),
        show (-1070 : Int) + 1 = -1069 from of_decide_eq_true rfl]
    rw [hpow]
    exact r_ml (r_ml hrhoLo (r_n0 2)) (Rat.le_of_lt (pow2Z_pos (-870)))
  exact r_tr (r_tr h1 (p2_le rfl)) h2

/-! ## 1. Pure `halfConjExact` & Outward-Rounding Lemmas -/

private theorem u64_4_le_one_div_8 : 4 * u64 ≤ (1 : Rat) / 8 :=
  r_u64_le_frac 4 2 1 8 rfl rfl rfl

private theorem halfConjExact_attained_nn {c ρ a b : Rat} (hρ0 : 0 ≤ ρ) (hab : a ≤ b) :
    ∃ x : Rat, a ≤ x ∧ x ≤ b ∧ halfConjExact c ρ a b = c * x - (ρ / 2) * ratSq x := by
  unfold halfConjExact
  by_cases hρ : 0 < ρ
  · rw [ite_eq_left hρ]
    refine ⟨ratClamp a b (c / ρ), ?_, ?_, rfl⟩
    · unfold ratClamp
      by_cases h1 : c / ρ < a
      · rw [ite_eq_left h1]; exact Rat.le_refl
      · rw [ite_eq_right h1]
        by_cases h2 : b < c / ρ
        · rw [ite_eq_left h2]; exact hab
        · rw [ite_eq_right h2]; exact r_le_of_not_lt h1
    · unfold ratClamp
      by_cases h1 : c / ρ < a
      · rw [ite_eq_left h1]; exact hab
      · rw [ite_eq_right h1]
        by_cases h2 : b < c / ρ
        · rw [ite_eq_left h2]; exact Rat.le_refl
        · rw [ite_eq_right h2]; exact r_le_of_not_lt h2
  · have hρz : ρ = 0 := Rat.le_antisymm (r_le_of_not_lt hρ) hρ0
    rw [hρz, ite_eq_right Rat.lt_irrefl]
    have h0div : (0 : Rat) / 2 = 0 := r_qeq_n 0 2 0 rfl
    by_cases hc : 0 ≤ c
    · rw [ite_eq_left hc]
      exact ⟨b, hab, Rat.le_refl,
        by rw [h0div, Rat.zero_mul, Rat.sub_eq_add_neg, Rat.neg_zero, Rat.add_zero]⟩
    · rw [ite_eq_right hc]
      exact ⟨a, Rat.le_refl, hab,
        by rw [h0div, Rat.zero_mul, Rat.sub_eq_add_neg, Rat.neg_zero, Rat.add_zero]⟩

private theorem halfConjExact_ge {c ρ a b x : Rat} (hρ0 : 0 ≤ ρ) (ha0 : 0 ≤ a)
    (hax : a ≤ x) (hxb : x ≤ b) :
    c * x - (ρ / 2) * ratSq x ≤ halfConjExact c ρ a b := by
  unfold halfConjExact
  by_cases hρ : 0 < ρ
  · rw [ite_eq_left hρ]
    unfold ratClamp
    by_cases h1 : c / ρ < a
    · rw [ite_eq_left h1]
      have hle : c ≤ ρ * a := by
        have := (rat_div_le_iff hρ).mp (Rat.le_of_lt h1); rwa [Rat.mul_comm] at this
      exact halfConj_fenchel_ineq_lo hρ0 Rat.le_refl ha0 hax hle
    · rw [ite_eq_right h1]
      by_cases h2 : b < c / ρ
      · rw [ite_eq_left h2]
        have hge : ρ * b ≤ c := by
          have := (rat_le_div_iff hρ).mp (Rat.le_of_lt h2); rwa [Rat.mul_comm] at this
        exact halfConj_fenchel_ineq_hi hρ0 Rat.le_refl (r_tr ha0 hax) hxb hge
      · rw [ite_eq_right h2, r_half_quad_id (r_ne_of_pos hρ)]
        exact halfConj_fenchel_ineq_quad hρ Rat.le_refl (r_tr ha0 hax)
  · have hρz : ρ = 0 := Rat.le_antisymm (r_le_of_not_lt hρ) hρ0
    rw [hρz, ite_eq_right Rat.lt_irrefl, show (0 : Rat) / 2 = 0 from r_qeq_n 0 2 0 rfl,
      Rat.zero_mul, Rat.sub_eq_add_neg, Rat.neg_zero, Rat.add_zero]
    by_cases hc : 0 ≤ c
    · rw [ite_eq_left hc]; exact r_ml hxb hc
    · rw [ite_eq_right hc]
      have hnc : 0 ≤ -c := by
        have := r_neg_le_neg (Rat.le_of_lt (r_lt_of_not_le hc)); rwa [Rat.neg_zero] at this
      have hm := r_neg_le_neg (r_ml hax hnc)
      rwa [Rat.neg_mul, Rat.neg_mul, Rat.neg_neg, Rat.neg_neg] at hm

private theorem halfConjExact_eq_lo {c ρ a b : Rat} (hρ : 0 < ρ) (hab : a ≤ b) (hle : c ≤ ρ * a) :
    halfConjExact c ρ a b = c * a - (ρ / 2) * ratSq a := by
  unfold halfConjExact; rw [ite_eq_left hρ]; unfold ratClamp
  have hd : c / ρ ≤ a := (rat_div_le_iff hρ).mpr (by rw [Rat.mul_comm]; exact hle)
  by_cases hlt : c / ρ < a
  · rw [ite_eq_left hlt]
  · have heq : c / ρ = a := Rat.le_antisymm hd (r_le_of_not_lt hlt)
    rw [ite_eq_right hlt, ite_eq_right (Rat.not_lt.mpr (r_tr hd hab)), heq]

private theorem halfConjExact_eq_hi {c ρ a b : Rat} (hρ : 0 < ρ) (hab : a ≤ b) (hge : ρ * b ≤ c) :
    halfConjExact c ρ a b = c * b - (ρ / 2) * ratSq b := by
  unfold halfConjExact; rw [ite_eq_left hρ]; unfold ratClamp
  have hd : b ≤ c / ρ := (rat_le_div_iff hρ).mpr (by rw [Rat.mul_comm]; exact hge)
  have h1 : ¬(c / ρ < a) := Rat.not_lt.mpr (r_tr hab hd)
  by_cases hgt : b < c / ρ
  · rw [ite_eq_right h1, ite_eq_left hgt]
  · have heq : c / ρ = b := Rat.le_antisymm (r_le_of_not_lt hgt) hd
    rw [ite_eq_right h1, ite_eq_right hgt, heq]

private theorem halfConjExact_eq_quad {c ρ a b : Rat} (hρ : 0 < ρ)
    (h1 : ρ * a ≤ c) (h2 : c ≤ ρ * b) :
    halfConjExact c ρ a b = ratSq c / (2 * ρ) := by
  unfold halfConjExact; rw [ite_eq_left hρ]; unfold ratClamp
  have hd1 : a ≤ c / ρ := (rat_le_div_iff hρ).mpr (by rw [Rat.mul_comm]; exact h1)
  have hd2 : c / ρ ≤ b := (rat_div_le_iff hρ).mpr (by rw [Rat.mul_comm]; exact h2)
  rw [ite_eq_right (Rat.not_lt.mpr hd1), ite_eq_right (Rat.not_lt.mpr hd2)]
  exact r_half_quad_id (r_ne_of_pos hρ)

private theorem halfConjExact_lipschitz {c1 c2 ρ a b M_β : Rat}
    (hρ0 : 0 ≤ ρ) (ha0 : 0 ≤ a) (hab : a ≤ b) (hbM : b ≤ M_β) (hc : c1 ≤ c2) :
    halfConjExact c2 ρ a b ≤ halfConjExact c1 ρ a b + M_β * (c2 - c1) := by
  obtain ⟨x, hax, hxb, hxEq⟩ := halfConjExact_attained_nn (c := c2) hρ0 hab
  have hge := halfConjExact_ge (c := c1) hρ0 ha0 hax hxb
  have hm := r_mr (r_tr hxb hbM) (r_le_sub_iff.mpr (by rw [Rat.zero_add]; exact hc))
  rw [hxEq]
  have h1 := r_add_le hge hm
  refine r_tr ?_ h1
  rw [r_mul_sub x, Rat.mul_comm x c2, Rat.mul_comm x c1,
    show c1 * x - (ρ / 2) * ratSq x + (c2 * x - c1 * x) =
      c2 * x - (ρ / 2) * ratSq x + (c1 * x + -(c1 * x)) by
        rw [Rat.sub_eq_add_neg, Rat.sub_eq_add_neg, Rat.sub_eq_add_neg]; ac_rfl,
    Rat.add_neg_cancel, Rat.add_zero]
  exact Rat.le_refl

private theorem halfConj_endpoint_ub {barC rhoJ xBit : BitVec 64} {M_c M_β M_ρ : Rat}
    (hMc0 : 0 ≤ M_c) (hMcBd : M_c ≤ pow2Z 650) (hbarBd : (f64ValRat barC).abs ≤ M_c)
    (hMβ0 : 0 ≤ M_β) (hMβBd : M_β ≤ pow2Z 200) (hx0 : 0 ≤ f64ValRat xBit) (hxM : f64ValRat xBit ≤
      M_β)
    (hMρ0 : 0 ≤ M_ρ) (hMρBd : M_ρ ≤ pow2Z 200) (hrho0 : 0 ≤
      f64ValRat rhoJ) (hrhoM : f64ValRat rhoJ ≤ M_ρ) :
    (f64ValRat barC * f64ValRat xBit).abs ≤ pow2Z 950 ∧
    (f64ValRat xBit * f64ValRat xBit).abs ≤ pow2Z 950 ∧
    (∀ linHi : BitVec 64,
      f64ValRat barC * f64ValRat xBit ≤ f64ValRat linHi →
      f64ValRat linHi ≤ f64ValRat barC * f64ValRat xBit +
        4 * u64 * (f64ValRat barC * f64ValRat xBit).abs + 4 * eta64 →
      ∀ xxLo : BitVec 64,
        f64ValRat xBit * f64ValRat xBit -
          4 * u64 * (f64ValRat xBit * f64ValRat xBit).abs - 4 * eta64 ≤ f64ValRat xxLo →
        f64ValRat xxLo ≤ f64ValRat xBit * f64ValRat xBit →
        (f64ValRat rhoJ * f64ValRat xxLo).abs ≤ pow2Z 950 ∧
        ∀ rxxLo : BitVec 64,
          f64ValRat rhoJ * f64ValRat xxLo -
            4 * u64 * (f64ValRat rhoJ * f64ValRat xxLo).abs - 4 * eta64 ≤ f64ValRat rxxLo →
          f64ValRat rxxLo ≤ f64ValRat rhoJ * f64ValRat xxLo →
          ((1 / 2) * f64ValRat rxxLo).abs ≤ pow2Z 950 ∧
          ∀ qLo : BitVec 64,
            (1 / 2) * f64ValRat rxxLo -
              4 * u64 * ((1 / 2) * f64ValRat rxxLo).abs - 4 * eta64 ≤ f64ValRat qLo →
            f64ValRat qLo ≤ (1 / 2) * f64ValRat rxxLo →
            (f64ValRat linHi - f64ValRat qLo).abs ≤ pow2Z 950 ∧
            ∀ r : BitVec 64,
              f64ValRat linHi - f64ValRat qLo ≤ f64ValRat r →
              f64ValRat r ≤ f64ValRat linHi - f64ValRat qLo +
                4 * u64 * (f64ValRat linHi - f64ValRat qLo).abs + 4 * eta64 →
              f64ValRat r ≤ f64ValRat barC * f64ValRat xBit -
                (f64ValRat rhoJ / 2) * ratSq (f64ValRat xBit) +
                64 * u64 * (M_β * M_c + M_ρ * ratSq M_β) +
                64 * (M_β + M_ρ + 1) * eta64 + 64 * pow2Z (-870)) := by
  have hu4 := u64_4_le_one_div_8
  have hcxAbs : (f64ValRat barC * f64ValRat xBit).abs ≤ M_β * M_c := by
    rw [rat_abs_mul, r_abs_of_nn hx0, Rat.mul_comm M_β]
    exact r_mul_le (rat_abs_nonneg _) hx0 hbarBd hxM
  have hMbMc : M_β * M_c ≤ pow2Z 850 := p2_mul_le hMβ0 hMc0 hMβBd hMcBd rfl
  have hxxNN : 0 ≤ f64ValRat xBit * f64ValRat xBit := ratSq_nonneg _
  have hxxLe : f64ValRat xBit * f64ValRat xBit ≤ ratSq M_β := r_mul_le hx0 hx0 hxM hxM
  have hMbSq : ratSq M_β ≤ pow2Z 400 := p2_mul_le hMβ0 hMβ0 hMβBd hMβBd rfl
  have hMrMbSq : M_ρ * ratSq M_β ≤ pow2Z 600 := p2_mul_le hMρ0 (ratSq_nonneg M_β) hMρBd hMbSq rfl
  have h1 : (f64ValRat barC * f64ValRat xBit).abs ≤ pow2Z 950 :=
    r_tr (r_tr hcxAbs hMbMc) (p2_le rfl)
  have h2 : (f64ValRat xBit * f64ValRat xBit).abs ≤ pow2Z 950 := by
    rw [r_abs_of_nn hxxNN]; exact r_tr (r_tr hxxLe hMbSq) (p2_le rfl)
  refine ⟨h1, h2, fun linHi hlinGe hlinLe xxLo hxxGe hxxLe' => ?_⟩
  have hxxAbs : (f64ValRat xxLo).abs ≤ ratSq M_β + 4 * eta64 := by
    have hA := r_round_abs_le hxxGe (r_tr hxxLe' (r_tr (r_le_add_r (r_mn (r_mn (r_n0 4) r_u64_nn)
      (rat_abs_nonneg _))) (r_le_add_r (r_mn (r_n0 4) r_eta_nn))))
    rw [r_abs_of_nn hxxNN] at hA
    -- Use direct tight bound: `-(4*eta64) ≤ (1 - 4*u64)*xx - 4*eta64 ≤ xxLo ≤ xx ≤ ratSq M_β`
    rw [r_abs_of_nn hxxNN] at hxxGe
    have h4uxx : 4 * u64 * (f64ValRat xBit * f64ValRat xBit) ≤ f64ValRat xBit * f64ValRat xBit :=
      r_scale_le (r_tr hu4 (r_qle_n 1 8 1 rfl)) hxxNN
    rw [rat_abs_le_iff]; refine ⟨?_, r_tr hxxLe' (r_tr hxxLe (r_le_add_r (r_mn (r_n0 4) r_eta_nn)))⟩
    have hlo : -(4 * eta64) ≤ f64ValRat xxLo :=
      r_tr (by
        have := r_sub_le_sub (r_le_sub_iff.mpr (by rw [Rat.zero_add]; exact h4uxx))
          (Rat.le_refl (a := 4 * eta64))
        rwa [Rat.sub_eq_add_neg (0 : Rat), Rat.zero_add] at this) hxxGe
    refine r_tr ?_ hlo
    rw [Rat.neg_add]
    have := r_ar (c := -(4 * eta64)) (r_neg_le_neg (ratSq_nonneg M_β))
    rwa [Rat.neg_zero, Rat.zero_add] at this
  have hrxxAbs : (f64ValRat rhoJ * f64ValRat xxLo).abs ≤ M_ρ * ratSq M_β + 4 * M_ρ * eta64 := by
    rw [rat_abs_mul, r_abs_of_nn hrho0]
    have hm := r_mul_le hrho0 (rat_abs_nonneg _) hrhoM hxxAbs
    rwa [Rat.mul_add M_ρ, show M_ρ * (4 * eta64) = 4 * M_ρ * eta64 by ac_rfl] at hm
  have h4Me : 4 * M_ρ * eta64 ≤ pow2Z 600 := by
    rw [show 4 * M_ρ * eta64 = M_ρ * (4 * eta64) by ac_rfl]
    exact p2_mul_le hMρ0 (r_mn (r_n0 4) r_eta_nn) hMρBd
      (p2_nat_mul_le 4 2 (-1075) (-1073) rfl rfl) rfl
  have hrxx950 : (f64ValRat rhoJ * f64ValRat xxLo).abs ≤ pow2Z 950 :=
    r_tr hrxxAbs (p2_sum_le (k := 600) hMrMbSq h4Me rfl rfl rfl)
  refine ⟨hrxx950, fun rxxLo hrxxGe hrxxLe => ?_⟩
  have hrxxAbs2 : (f64ValRat rxxLo).abs ≤ 2 * (M_ρ * ratSq M_β) + 8 * (M_ρ + 1) * eta64 := by
    have hA := r_round_abs_le hrxxGe (r_tr hrxxLe (r_tr (r_le_add_r (r_mn (r_mn (r_n0 4) r_u64_nn)
      (rat_abs_nonneg _))) (r_le_add_r (r_mn (r_n0 4) r_eta_nn))))
    have hB := r_tr hA (r_ar (r_ml hrxxAbs (r_qnn 9 8 rfl)))
    rw [Rat.mul_add (9 / 8 : Rat)] at hB
    refine r_tr hB ?_
    rw [show 8 * (M_ρ + 1) * eta64 = 8 * (M_ρ * eta64) + 8 * eta64 by
        rw [Rat.mul_add 8, Rat.mul_one, Rat.add_mul (8 * M_ρ) 8]; ac_rfl,
      Rat.add_assoc (9 / 8 * (M_ρ * ratSq M_β))]
    refine r_add_le (r_mr (r_qle_n 9 8 2 rfl) (r_mn hMρ0 (ratSq_nonneg M_β))) ?_
    refine r_add_le ?_ (r_mr (r_nle 4 8 rfl) r_eta_nn)
    rw [show 9 / 8 * (4 * M_ρ * eta64) = (9 / 8 * 4) * (M_ρ * eta64) by ac_rfl]
    exact r_mr (by
      rw [r_div_mul, r_nmul 9 4 36 rfl]; exact r_qle_n 36 8 8 rfl) (r_mn hMρ0 r_eta_nn)
  have hhalfAbs : ((1 / 2) * f64ValRat rxxLo).abs ≤ M_ρ * ratSq M_β + 4 * (M_ρ + 1) * eta64 := by
    rw [rat_abs_mul, r_abs_of_nn (r_qnn 1 2 rfl)]
    have hA := r_ml hrxxAbs2 (r_qnn 1 2 rfl)
    rwa [Rat.mul_add (1 / 2 : Rat), ← Rat.mul_assoc (1 / 2 : Rat) 2, r_qmul_n 1 2 2 1 rfl,
      Rat.one_mul, show 1 / 2 * (8 * (M_ρ + 1) * eta64) =
        (1 / 2 * 8) * ((M_ρ + 1) * eta64) by ac_rfl,
      r_qmul_n 1 2 8 4 rfl, ← Rat.mul_assoc 4] at hA
  have h4e600 : 4 * eta64 ≤ pow2Z 600 := p2_nat_mul_le 4 2 (-1075) 600 rfl rfl
  have hhalf950 : ((1 / 2) * f64ValRat rxxLo).abs ≤ pow2Z 950 := by
    rw [show 4 * (M_ρ + 1) * eta64 = 4 * M_ρ * eta64 + 4 * eta64 by
      rw [Rat.mul_add 4, Rat.mul_one, Rat.add_mul (4 * M_ρ) 4]] at hhalfAbs
    exact r_tr hhalfAbs (p2_sum_le (k := 601) hMrMbSq (p2_sum1 600 h4Me h4e600 rfl rfl) rfl rfl rfl)
  refine ⟨hhalf950, fun qLo hqGe hqLe => ?_⟩
  have hlinAbs : (f64ValRat linHi).abs ≤ 2 * (M_β * M_c) + 4 * eta64 := by
    have hA := r_round_abs_le (r_tr (r_sub_le_sub (r_sub_le_sub Rat.le_refl
      (r_mn (r_mn (r_n0 4) r_u64_nn) (rat_abs_nonneg _)) |> fun h =>
        by rwa [Rat.sub_eq_add_neg _ 0, Rat.neg_zero, Rat.add_zero] at h)
      (r_mn (r_n0 4) r_eta_nn) |> fun h =>
        by rwa [Rat.sub_eq_add_neg _ 0, Rat.neg_zero, Rat.add_zero] at h) hlinGe) hlinLe
    exact r_tr hA (r_ar (r_tr (r_ml hcxAbs (r_qnn 9 8 rfl))
      (r_mr (r_qle_n 9 8 2 rfl) (r_mn hMβ0 hMc0))))
  have hqAbs : (f64ValRat qLo).abs ≤ 2 * (M_ρ * ratSq M_β) + 12 * (M_ρ + 1) * eta64 := by
    have hA := r_round_abs_le hqGe (r_tr hqLe (r_tr (r_le_add_r (r_mn (r_mn (r_n0 4) r_u64_nn)
      (rat_abs_nonneg _))) (r_le_add_r (r_mn (r_n0 4) r_eta_nn))))
    have hB := r_tr hA (r_ar (r_ml hhalfAbs (r_qnn 9 8 rfl)))
    rw [Rat.mul_add (9 / 8 : Rat), Rat.add_assoc] at hB
    refine r_tr hB (r_add_le (r_mr (r_qle_n 9 8 2 rfl) (r_mn hMρ0 (ratSq_nonneg M_β))) ?_)
    have h1 : 9 / 8 * (4 * (M_ρ + 1) * eta64) ≤ 8 * ((M_ρ + 1) * eta64) := by
      rw [show 9 / 8 * (4 * (M_ρ + 1) * eta64) = (9 / 8 * 4) * ((M_ρ + 1) * eta64) by ac_rfl]
      exact r_mr (by rw [r_div_mul, r_nmul 9 4 36 rfl]; exact r_qle_n 36 8 8 rfl)
        (r_mn (r_an hMρ0 r_nn) r_eta_nn)
    have h2 : 4 * eta64 ≤ 4 * ((M_ρ + 1) * eta64) := by
      rw [show 4 * ((M_ρ + 1) * eta64) = 4 * (M_ρ * eta64) + 4 * eta64 by
        rw [Rat.add_mul M_ρ 1, Rat.one_mul, Rat.mul_add 4]]
      exact r_le_add_l (r_mn (r_n0 4) (r_mn hMρ0 r_eta_nn))
    have h3 := r_add_le h1 h2
    rwa [← Rat.add_mul (8 : Rat) 4, r_nadd 8 4 12 rfl, ← Rat.mul_assoc 12] at h3
  have hsubAbs : (f64ValRat linHi - f64ValRat qLo).abs ≤
      2 * (M_β * M_c + M_ρ * ratSq M_β) + 16 * (M_ρ + 1) * eta64 := by
    have htri := rat_abs_add_le (f64ValRat linHi) (-f64ValRat qLo)
    rw [rat_abs_neg, ← Rat.sub_eq_add_neg] at htri
    have h1 := r_tr htri (r_add_le hlinAbs hqAbs)
    refine r_tr h1 ?_
    rw [show 2 * (M_β * M_c) + 4 * eta64 + (2 * (M_ρ * ratSq M_β) + 12 * (M_ρ + 1) * eta64) =
        2 * (M_β * M_c + M_ρ * ratSq M_β) + (12 * ((M_ρ + 1) * eta64) + 4 * eta64) by
          rw [Rat.mul_add 2]; ac_rfl,
      show 16 * (M_ρ + 1) * eta64 = (12 + 4) * ((M_ρ + 1) * eta64) by
        rw [r_nadd 12 4 16 rfl]; ac_rfl, Rat.add_mul (12 : Rat) 4]
    refine r_al (r_al ?_)
    rw [show 4 * ((M_ρ + 1) * eta64) = 4 * (M_ρ * eta64) + 4 * eta64 by
      rw [Rat.add_mul M_ρ 1, Rat.one_mul, Rat.mul_add 4]]
    exact r_le_add_l (r_mn (r_n0 4) (r_mn hMρ0 r_eta_nn))
  have hsub950 : (f64ValRat linHi - f64ValRat qLo).abs ≤ pow2Z 950 := by
    have hA : 2 * (M_β * M_c + M_ρ * ratSq M_β) ≤ pow2Z 852 :=
      r_tr (r_ml (p2_sum1 850 hMbMc hMrMbSq rfl rfl) (r_n0 2)) (p2_nat_mul_le 2 1 851 852 rfl rfl)
    have hB : 16 * (M_ρ + 1) * eta64 ≤ pow2Z 852 := by
      rw [show 16 * (M_ρ + 1) * eta64 = 4 * (4 * M_ρ * eta64 + 4 * eta64) by
        rw [Rat.mul_add 4, ← Rat.mul_assoc 4 (4 * M_ρ), ← Rat.mul_assoc 4 4, ← Rat.mul_assoc 4 4,
          r_nmul 4 4 16 rfl, Rat.mul_add 16, Rat.mul_one, Rat.add_mul (16 * M_ρ) 16]]
      exact r_tr (r_ml (p2_sum1 600 h4Me h4e600 rfl rfl) (r_n0 4))
        (p2_nat_mul_le 4 2 601 852 rfl rfl)
    exact r_tr hsubAbs (p2_sum_le (k := 852) hA hB rfl rfl rfl)
  refine ⟨hsub950, fun r hrGe hrLe => ?_⟩
  rw [r_abs_of_nn hxxNN] at hxxGe
  have hqLoBound : (f64ValRat rhoJ / 2) * ratSq (f64ValRat xBit) -
      10 * u64 * (M_ρ * ratSq M_β) - 16 * (M_ρ + 1) * eta64 ≤ f64ValRat qLo := by
    have h1 : f64ValRat rhoJ * ratSq (f64ValRat xBit) -
        4 * u64 * (M_ρ * ratSq M_β) - 4 * M_ρ * eta64 ≤ f64ValRat rhoJ * f64ValRat xxLo := by
      have hm := r_ml hxxGe hrho0
      rw [r_mul_sub (f64ValRat rhoJ), r_mul_sub (f64ValRat rhoJ)] at hm
      refine r_tr ?_ hm
      refine r_sub_le_sub (r_sub_le_sub Rat.le_refl ?_) ?_
      · rw [show f64ValRat rhoJ * (4 * u64 * (f64ValRat xBit * f64ValRat xBit)) =
          (4 * u64) * (f64ValRat rhoJ * (f64ValRat xBit * f64ValRat xBit)) by ac_rfl]
        exact r_ml (r_mul_le hrho0 hxxNN hrhoM hxxLe) (r_mn (r_n0 4) r_u64_nn)
      · rw [show f64ValRat rhoJ * (4 * eta64) = f64ValRat rhoJ * (4 * eta64) from rfl,
          show 4 * M_ρ * eta64 = M_ρ * (4 * eta64) by ac_rfl]
        exact r_mr hrhoM (r_mn (r_n0 4) r_eta_nn)
    have h2 : 4 * u64 * (f64ValRat rhoJ * f64ValRat xxLo).abs ≤
        4 * u64 * (M_ρ * ratSq M_β) + M_ρ * eta64 := by
      have hm := r_ml hrxxAbs (r_mn (r_n0 4) r_u64_nn)
      rw [Rat.mul_add (4 * u64)] at hm
      refine r_tr hm (r_al ?_)
      rw [show 4 * u64 * (4 * M_ρ * eta64) = (4 * (4 * u64)) * (M_ρ * eta64) by ac_rfl]
      exact r_scale_le (r_tr (r_ml hu4 (r_n0 4)) (by
        rw [Rat.mul_comm 4, r_div_mul, r_nmul 1 4 4 rfl]; exact r_qle_n 4 8 1 rfl))
        (r_mn hMρ0 r_eta_nn)
    have h3 : f64ValRat rhoJ * ratSq (f64ValRat xBit) -
        8 * u64 * (M_ρ * ratSq M_β) - (5 * M_ρ + 4) * eta64 ≤ f64ValRat rxxLo := by
      have hA := r_tr (r_sub_le_sub (r_sub_le_sub h1 h2) Rat.le_refl) hrxxGe
      refine r_tr (r_le_of_eq ?_) hA
      rw [show f64ValRat rhoJ * ratSq (f64ValRat xBit) - 4 * u64 * (M_ρ * ratSq M_β) -
            4 * M_ρ * eta64 - (4 * u64 * (M_ρ * ratSq M_β) + M_ρ * eta64) - 4 * eta64 =
          f64ValRat rhoJ * ratSq (f64ValRat xBit) - (4 + 4) * u64 * (M_ρ * ratSq M_β) -
            ((4 + 1) * M_ρ + 4) * eta64 by
              rw [Rat.sub_eq_add_neg, Rat.sub_eq_add_neg, Rat.sub_eq_add_neg, Rat.sub_eq_add_neg,
                Rat.sub_eq_add_neg, Rat.sub_eq_add_neg, Rat.neg_add, Rat.add_mul (4 : Rat) 4,
                Rat.add_mul (4 * u64) (4 * u64), Rat.add_mul ((4 + 1) * M_ρ) 4,
                Rat.add_mul (4 : Rat) 1, Rat.one_mul, Rat.add_mul (4 * M_ρ) M_ρ, Rat.neg_add,
                Rat.neg_add, Rat.neg_add]; ac_rfl,
        r_nadd 4 4 8 rfl, r_nadd 4 1 5 rfl]
    have h4 : 4 * u64 * ((1 / 2) * f64ValRat rxxLo).abs ≤
        4 * u64 * (M_ρ * ratSq M_β) + (M_ρ + 1) * eta64 := by
      have hm := r_ml hhalfAbs (r_mn (r_n0 4) r_u64_nn)
      rw [Rat.mul_add (4 * u64)] at hm
      refine r_tr hm (r_al ?_)
      rw [show 4 * u64 * (4 * (M_ρ + 1) * eta64) = (4 * (4 * u64)) * ((M_ρ + 1) * eta64) by ac_rfl]
      exact r_scale_le (r_tr (r_ml hu4 (r_n0 4)) (by
        rw [Rat.mul_comm 4, r_div_mul, r_nmul 1 4 4 rfl]; exact r_qle_n 4 8 1 rfl))
        (r_mn (r_an hMρ0 r_nn) r_eta_nn)
    have h5 := r_tr (r_sub_le_sub (r_sub_le_sub (r_ml h3 (r_qnn 1 2 rfl)) h4) Rat.le_refl) hqGe
    refine r_tr ?_ h5
    rw [r_mul_sub (1 / 2 : Rat), r_mul_sub (1 / 2 : Rat),
      show 1 / 2 * (f64ValRat rhoJ * ratSq (f64ValRat xBit)) =
        (f64ValRat rhoJ / 2) * ratSq (f64ValRat xBit) by
          rw [← r_half_mul_eq (f64ValRat rhoJ)]; ac_rfl,
      show 1 / 2 * (8 * u64 * (M_ρ * ratSq M_β)) =
        (1 / 2 * 8) * (u64 * (M_ρ * ratSq M_β)) by ac_rfl,
      r_qmul_n 1 2 8 4 rfl,
      show (f64ValRat rhoJ / 2) * ratSq (f64ValRat xBit) - 4 * (u64 * (M_ρ * ratSq M_β)) -
          1 / 2 * ((5 * M_ρ + 4) * eta64) - (4 * u64 * (M_ρ * ratSq M_β) + (M_ρ + 1) * eta64) -
          4 * eta64 =
        (f64ValRat rhoJ / 2) * ratSq (f64ValRat xBit) - (4 + 4) * u64 * (M_ρ * ratSq M_β) -
          (1 / 2 * ((5 * M_ρ + 4) * eta64) + (M_ρ + 1) * eta64 + 4 * eta64) by
            rw [Rat.sub_eq_add_neg, Rat.sub_eq_add_neg, Rat.sub_eq_add_neg, Rat.sub_eq_add_neg,
              Rat.sub_eq_add_neg, Rat.sub_eq_add_neg, Rat.neg_add, Rat.neg_add, Rat.neg_add,
              Rat.add_mul (4 : Rat) 4, Rat.add_mul (4 * u64) (4 * u64), Rat.neg_add]; ac_rfl,
      r_nadd 4 4 8 rfl]
    refine r_sub_le_sub (r_sub_le_sub Rat.le_refl (r_mr (r_mr (r_nle 8 10 rfl) r_u64_nn)
      (r_mn hMρ0 (ratSq_nonneg M_β)))) ?_
    have hE1 : 1 / 2 * ((5 * M_ρ + 4) * eta64) ≤ (5 * M_ρ + 4) * eta64 :=
      r_scale_le (r_qle_n 1 2 1 rfl) (r_mn (r_an (r_mn (r_n0 5) hMρ0) r_nn) r_eta_nn)
    have hE2 := r_ar (c := (M_ρ + 1) * eta64 + 4 * eta64) hE1
    refine r_tr (r_tr (r_le_of_eq (by ac_rfl)) hE2) ?_
    rw [show (5 * M_ρ + 4) * eta64 + ((M_ρ + 1) * eta64 + 4 * eta64) =
        (5 + 1) * (M_ρ * eta64) + ((4 + 1) + 4) * eta64 by
          rw [Rat.add_mul (5 * M_ρ) 4, Rat.add_mul M_ρ 1, Rat.one_mul, Rat.add_mul (5 : Rat) 1,
            Rat.one_mul, Rat.add_mul (4 + 1 : Rat) 4, Rat.add_mul (4 : Rat) 1, Rat.one_mul]; ac_rfl,
      r_nadd 5 1 6 rfl, r_nadd 4 1 5 rfl, r_nadd 5 4 9 rfl,
      show 16 * (M_ρ + 1) * eta64 = 16 * (M_ρ * eta64) + 16 * eta64 by
        rw [Rat.mul_add 16, Rat.mul_one, Rat.add_mul (16 * M_ρ) 16]; ac_rfl]
    exact r_add_le (r_mr (r_nle 6 16 rfl) (r_mn hMρ0 r_eta_nn)) (r_mr (r_nle 9 16 rfl) r_eta_nn)
  have hmLin := r_ml hcxAbs (r_mn (r_n0 4) r_u64_nn)
  have hmSub : 4 * u64 * (f64ValRat linHi - f64ValRat qLo).abs ≤
      8 * u64 * (M_β * M_c + M_ρ * ratSq M_β) + 2 * (M_ρ + 1) * eta64 := by
    have h1 := r_ml hsubAbs (r_mn (r_n0 4) r_u64_nn)
    rw [Rat.mul_add (4 * u64),
      show 4 * u64 * (2 * (M_β * M_c + M_ρ * ratSq M_β)) =
        (4 * 2) * u64 * (M_β * M_c + M_ρ * ratSq M_β) by ac_rfl,
      r_nmul 4 2 8 rfl] at h1
    refine r_tr h1 (r_al ?_)
    rw [show 4 * u64 * (16 * (M_ρ + 1) * eta64) = (4 * u64 * 16) * ((M_ρ + 1) * eta64) by ac_rfl,
      Rat.mul_assoc 2]
    exact r_mr (r_tr (r_mr hu4 (r_n0 16)) (r_le_of_eq (r_qmul_n 1 8 16 2 rfl)))
      (r_mn (r_an hMρ0 (r_n0 1)) r_eta_nn)
  have hDiff : f64ValRat linHi - f64ValRat qLo ≤
      f64ValRat barC * f64ValRat xBit - (f64ValRat rhoJ / 2) * ratSq (f64ValRat xBit) +
      4 * u64 * (M_β * M_c) + 10 * u64 * (M_ρ * ratSq M_β) +
      4 * eta64 + 16 * (M_ρ + 1) * eta64 := by
    have h1 := r_sub_le_sub (r_tr hlinLe (r_ar (r_al hmLin))) hqLoBound
    refine r_tr h1 (r_le_of_eq ?_)
    rw [Rat.sub_eq_add_neg (f64ValRat barC * f64ValRat xBit + _ + _),
      Rat.sub_eq_add_neg ((f64ValRat rhoJ / 2) * ratSq (f64ValRat xBit) - _),
      Rat.sub_eq_add_neg ((f64ValRat rhoJ / 2) * ratSq (f64ValRat xBit)),
      Rat.sub_eq_add_neg (f64ValRat barC * f64ValRat xBit),
      Rat.neg_add, Rat.neg_add, Rat.neg_neg, Rat.neg_neg]; ac_rfl
  have hComb := r_tr hrLe (r_add3_le hDiff hmSub Rat.le_refl)
  refine r_tr hComb ?_
  rw [show f64ValRat barC * f64ValRat xBit - (f64ValRat rhoJ / 2) * ratSq (f64ValRat xBit) +
        4 * u64 * (M_β * M_c) + 10 * u64 * (M_ρ * ratSq M_β) + 4 * eta64 +
        16 * (M_ρ + 1) * eta64 +
        (8 * u64 * (M_β * M_c + M_ρ * ratSq M_β) + 2 * (M_ρ + 1) * eta64) + 4 * eta64 =
      (f64ValRat barC * f64ValRat xBit - (f64ValRat rhoJ / 2) * ratSq (f64ValRat xBit)) +
        ((4 + 8) * (u64 * (M_β * M_c)) + (10 + 8) * (u64 * (M_ρ * ratSq M_β))) +
        ((16 + 2) * ((M_ρ + 1) * eta64) + (4 + 4) * eta64) by
          rw [Rat.mul_add (8 * u64), Rat.add_mul (4 : Rat) 8, Rat.add_mul (10 : Rat) 8,
            Rat.add_mul (16 : Rat) 2, Rat.add_mul (4 : Rat) 4]; ac_rfl,
    r_nadd 4 8 12 rfl, r_nadd 10 8 18 rfl, r_nadd 16 2 18 rfl, r_nadd 4 4 8 rfl,
    show 64 * u64 * (M_β * M_c + M_ρ * ratSq M_β) =
      64 * (u64 * (M_β * M_c)) + 64 * (u64 * (M_ρ * ratSq M_β)) by
        rw [Rat.mul_add (64 * u64)]; ac_rfl,
    show 64 * (M_β + M_ρ + 1) * eta64 =
      (32 * ((M_ρ + 1) * eta64) + 32 * eta64) + (64 * (M_β * eta64) + 32 * (M_ρ * eta64)) by
        rw [Rat.mul_add 64, Rat.mul_add 64, Rat.mul_one,
          Rat.add_mul (64 * M_β + 64 * M_ρ) 64, Rat.add_mul (64 * M_β) (64 * M_ρ),
          Rat.add_mul M_ρ 1, Rat.one_mul, Rat.mul_add 32,
          show (64 : Rat) * M_ρ * eta64 = (32 + 32) * (M_ρ * eta64) by
            rw [r_nadd 32 32 64 rfl]; ac_rfl,
          show (64 : Rat) * eta64 = (32 + 32) * eta64 by rw [r_nadd 32 32 64 rfl],
          Rat.add_mul (32 : Rat) 32, Rat.add_mul (32 : Rat) 32]; ac_rfl]
  refine r_tr ?_ (r_le_add_r (r_mn (r_n0 64) (Rat.le_of_lt (pow2Z_pos (-870)))))
  refine r_add_le (r_al (r_add_le
    (r_mr (r_nle 12 64 rfl) (r_mn r_u64_nn (r_mn hMβ0 hMc0)))
    (r_mr (r_nle 18 64 rfl) (r_mn r_u64_nn (r_mn hMρ0 (ratSq_nonneg M_β)))))) ?_
  refine r_tr ?_ (r_le_add_r (r_an (r_mn (r_n0 64) (r_mn hMβ0 r_eta_nn))
    (r_mn (r_n0 32) (r_mn hMρ0 r_eta_nn))))
  exact r_add_le (r_mr (r_nle 18 32 rfl) (r_mn (r_an hMρ0 r_nn) r_eta_nn))
    (r_mr (r_nle 8 32 rfl) r_eta_nn)

private theorem halfConj_sliver {barC rhoJ a b : Rat} {M_β M_ρ : Rat}
    (_hMβ0 : 0 ≤ M_β) (ha0 : 0 ≤ a) (hab : a ≤ b) (hbM : b ≤ M_β)
    (hMρ0 : 0 ≤ M_ρ) (hrhoLo : pow2Z (-200) ≤ rhoJ) (hrhoM : rhoJ ≤ M_ρ)
    (hBarLo : rhoJ * a - 4 * u64 * (rhoJ * a) - 4 * eta64 ≤ barC)
    (hBarHi : barC ≤ rhoJ * b + 4 * u64 * (rhoJ * b) + 4 * eta64) :
    ratSq barC / (2 * rhoJ) ≤
      halfConjExact barC rhoJ a b + u64 * (M_ρ * ratSq M_β) + pow2Z (-870) := by
  have hrhoPos : 0 < rhoJ := r_lt_le (pow2Z_pos (-200)) hrhoLo
  have h2rhoPos : 0 < 2 * rhoJ := r_mp (r_nlt 0 2 rfl) hrhoPos
  have hSliverHelper : ∀ x : Rat, 0 ≤ x → x ≤ M_β →
      (barC - rhoJ * x).abs ≤ 4 * u64 * (rhoJ * x) + 4 * eta64 →
      ratSq barC / (2 * rhoJ) ≤
        barC * x - (rhoJ / 2) * ratSq x + u64 * (M_ρ * ratSq M_β) + pow2Z (-870) := by
    intro x hx0 hxM hdiff
    have hId : ratSq barC / (2 * rhoJ) - (barC * x - (rhoJ / 2) * ratSq x) =
        ratSq (barC - rhoJ * x) / (2 * rhoJ) := by
      have hne : rhoJ ≠ 0 := r_ne_of_pos hrhoPos
      have h2ne : 2 * rhoJ ≠ 0 := r_ne_of_pos h2rhoPos
      have hinv : (2 * rhoJ)⁻¹ = (2 : Rat)⁻¹ * rhoJ⁻¹ :=
        r_inv_mul (by decide : (2 : Rat) ≠ 0) hne
      unfold ratSq
      rw [r_sub_mul barC, r_mul_sub barC, r_mul_sub (rhoJ * x),
        Rat.sub_eq_add_neg (barC * barC), Rat.sub_eq_add_neg (rhoJ * x * barC),
        Rat.sub_eq_add_neg (barC * barC + _), Rat.neg_add, Rat.neg_neg,
        r_add_div, r_add_div, r_add_div,
        show barC * barC / (2 * rhoJ) + -(barC * (rhoJ * x)) / (2 * rhoJ) +
            (-(rhoJ * x * barC) / (2 * rhoJ) + rhoJ * x * (rhoJ * x) / (2 * rhoJ)) =
          barC * barC / (2 * rhoJ) +
            (-(barC * (rhoJ * x)) / (2 * rhoJ) + -(rhoJ * x * barC) / (2 * rhoJ)) +
            rhoJ * x * (rhoJ * x) / (2 * rhoJ) by ac_rfl,
        show -(barC * (rhoJ * x)) / (2 * rhoJ) + -(rhoJ * x * barC) / (2 * rhoJ) =
            -(barC * x) by
          rw [Rat.div_def, Rat.div_def, ← Rat.add_mul,
            show -(barC * (rhoJ * x)) + -(rhoJ * x * barC) = -(barC * x) * (2 * rhoJ) by
              rw [r_two_mul, Rat.mul_add (-(barC * x)), Rat.neg_mul]; ac_rfl,
            ← Rat.div_def, Rat.mul_div_cancel h2ne],
        show rhoJ * x * (rhoJ * x) / (2 * rhoJ) = (rhoJ / 2) * (x * x) by
          rw [Rat.div_def, Rat.div_def, hinv,
            show rhoJ * x * (rhoJ * x) * ((2 : Rat)⁻¹ * rhoJ⁻¹) =
              (rhoJ * rhoJ⁻¹) * (rhoJ * (2 : Rat)⁻¹ * (x * x)) by ac_rfl,
            Rat.mul_inv_cancel _ hne, Rat.one_mul],
        Rat.sub_eq_add_neg (barC * barC / (2 * rhoJ)),
        Rat.sub_eq_add_neg (barC * x), Rat.neg_add, Rat.neg_neg]; ac_rfl
    have hsub : ratSq barC / (2 * rhoJ) - (barC * x - (rhoJ / 2) * ratSq x) ≤
        u64 * (M_ρ * ratSq M_β) + pow2Z (-870) := by
      rw [hId, rat_div_le_iff h2rhoPos]
      have hsq1 := rat_sq_le_sq_of_abs_le (a := barC - rhoJ * x)
        (b := 4 * u64 * (rhoJ * x) + 4 * eta64) (by
          rw [r_abs_of_nn (r_an (r_mn (r_mn (r_n0 4) r_u64_nn) (r_mn (Rat.le_of_lt hrhoPos) hx0))
            (r_mn (r_n0 4) r_eta_nn))]
          exact hdiff)
      have hsq2 := rat_sq_add_le_two_mul (4 * u64 * (rhoJ * x)) (4 * eta64)
      have h32u : 32 * ratSq u64 ≤ 2 * u64 := by
        have h16 : 16 * u64 ≤ 1 := r_tr (r_u64_le_frac 16 4 1 1 rfl rfl rfl) (r_qle_n 1 1 1 rfl)
        rw [show 32 * ratSq u64 = (16 * u64) * (2 * u64) by
          unfold ratSq; rw [← r_nmul 16 2 32 rfl]; ac_rfl]
        exact r_scale_le h16 (r_mn (r_n0 2) r_u64_nn)
      have hrxSq : ratSq rhoJ * ratSq x ≤ M_ρ * ratSq M_β * rhoJ := by
        have hx2 : ratSq x ≤ ratSq M_β := r_mul_le hx0 hx0 hxM hxM
        have hm := r_mul_le (Rat.le_of_lt hrhoPos) (ratSq_nonneg x) hrhoM hx2
        have hm2 := r_mr hm (Rat.le_of_lt hrhoPos)
        rwa [show rhoJ * ratSq x * rhoJ = ratSq rhoJ * ratSq x by unfold ratSq; ac_rfl] at hm2
      have hA : 2 * ratSq (4 * u64 * (rhoJ * x)) ≤ u64 * (M_ρ * ratSq M_β) * (2 * rhoJ) := by
        rw [r_sq_mul, r_sq_mul, r_sq_mul,
          show ratSq (4 : Rat) = 16 by unfold ratSq; exact r_nmul 4 4 16 rfl,
          show 2 * (16 * ratSq u64 * (ratSq rhoJ * ratSq x)) =
            (2 * 16) * ratSq u64 * (ratSq rhoJ * ratSq x) by ac_rfl,
          r_nmul 2 16 32 rfl,
          show u64 * (M_ρ * ratSq M_β) * (2 * rhoJ) =
            (2 * u64) * (M_ρ * ratSq M_β * rhoJ) by ac_rfl]
        exact r_mul_le (r_mn (r_n0 32) (ratSq_nonneg u64)) (r_mn (ratSq_nonneg _) (ratSq_nonneg _))
          h32u hrxSq
      have hB : 2 * ratSq (4 * eta64) ≤ pow2Z (-870) * (2 * rhoJ) := by
        rw [r_sq_mul, show ratSq (4 : Rat) = 16 by unfold ratSq; exact r_nmul 4 4 16 rfl,
          ← Rat.mul_assoc 2 16, r_nmul 2 16 32 rfl]
        exact r_eta_sq_le_rho hrhoLo
      rw [Rat.add_mul (u64 * (M_ρ * ratSq M_β))]
      exact r_tr (r_tr hsq1 hsq2) (r_add_le hA hB)
    have h1 := r_sub_le_iff.mp hsub
    rwa [show u64 * (M_ρ * ratSq M_β) + pow2Z (-870) + (barC * x - (rhoJ / 2) * ratSq x) =
      barC * x - (rhoJ / 2) * ratSq x + u64 * (M_ρ * ratSq M_β) + pow2Z (-870) by ac_rfl] at h1
  by_cases h1 : barC < rhoJ * a
  · rw [halfConjExact_eq_lo hrhoPos hab (Rat.le_of_lt h1)]
    have hd : (barC - rhoJ * a).abs ≤ 4 * u64 * (rhoJ * a) + 4 * eta64 := by
      rw [rat_abs_le_iff]; refine ⟨?_, ?_⟩
      · rw [r_le_sub_iff, show -(4 * u64 * (rhoJ * a) + 4 * eta64) + rhoJ * a =
          rhoJ * a - 4 * u64 * (rhoJ * a) - 4 * eta64 by
            rw [Rat.neg_add, Rat.sub_eq_add_neg, Rat.sub_eq_add_neg]; ac_rfl]
        exact hBarLo
      · exact r_tr (r_sub_le_iff.mpr (by rw [Rat.zero_add]; exact Rat.le_of_lt h1))
          (r_an (r_mn (r_mn (r_n0 4) r_u64_nn) (r_mn (Rat.le_of_lt hrhoPos) ha0))
            (r_mn (r_n0 4) r_eta_nn))
    exact hSliverHelper a ha0 (r_tr hab hbM) hd
  · by_cases h2 : rhoJ * b < barC
    · rw [halfConjExact_eq_hi hrhoPos hab (Rat.le_of_lt h2)]
      have hd : (barC - rhoJ * b).abs ≤ 4 * u64 * (rhoJ * b) + 4 * eta64 := by
        rw [rat_abs_le_iff]; refine ⟨?_, ?_⟩
        · have hneg : -(4 * u64 * (rhoJ * b) + 4 * eta64) ≤ 0 := by
            have := r_neg_le_neg (r_an (r_mn (r_mn (r_n0 4) r_u64_nn)
              (r_mn (Rat.le_of_lt hrhoPos) (r_tr ha0 hab))) (r_mn (r_n0 4) r_eta_nn))
            rwa [Rat.neg_zero] at this
          exact r_tr hneg (r_le_sub_iff.mpr (by rw [Rat.zero_add]; exact Rat.le_of_lt h2))
        · rw [r_sub_le_iff, show 4 * u64 * (rhoJ * b) + 4 * eta64 + rhoJ * b =
            rhoJ * b + 4 * u64 * (rhoJ * b) + 4 * eta64 by ac_rfl]
          exact hBarHi
      exact hSliverHelper b (r_tr ha0 hab) hbM hd
    · rw [halfConjExact_eq_quad hrhoPos (r_le_of_not_lt h1) (r_le_of_not_lt h2)]
      exact r_tr (r_le_add_r (r_mn r_u64_nn (r_mn hMρ0 (ratSq_nonneg M_β))))
        (r_le_add_r (Rat.le_of_lt (pow2Z_pos (-870))))

/-- Interior branch of `bwen_half_conj_hi` (`ra_lo < bar_c < rb_hi`, `2^(-200) ≤ rho_j`). -/
private theorem halfConj_interior_ub {barC rhoJ a b raLo rbHi : BitVec 64} {M_c M_β M_ρ : Rat}
    (hMc0 : 0 ≤ M_c) (hMβ0 : 0 ≤ M_β) (hMβBd : M_β ≤ pow2Z 200)
    (ha0 : 0 ≤ f64ValRat a) (hab : f64ValRat a ≤ f64ValRat b) (hbM : f64ValRat b ≤ M_β)
    (hMρ0 : 0 ≤ M_ρ) (hMρBd : M_ρ ≤ pow2Z 200)
    (hrhoLo : pow2Z (-200) ≤ f64ValRat rhoJ) (hrhoM : f64ValRat rhoJ ≤ M_ρ)
    (hraGe : f64ValRat rhoJ * f64ValRat a -
      4 * u64 * (f64ValRat rhoJ * f64ValRat a).abs - 4 * eta64 ≤ f64ValRat raLo)
    (_hraLe : f64ValRat raLo ≤ f64ValRat rhoJ * f64ValRat a)
    (_hrbGe : f64ValRat rhoJ * f64ValRat b ≤ f64ValRat rbHi)
    (hrbLe : f64ValRat rbHi ≤ f64ValRat rhoJ * f64ValRat b +
      4 * u64 * (f64ValRat rhoJ * f64ValRat b).abs + 4 * eta64)
    (hBarGtRa : f64ValRat raLo < f64ValRat barC)
    (hBarLtRb : f64ValRat barC < f64ValRat rbHi) :
    (2 * f64ValRat rhoJ).abs ≤ pow2Z 950 ∧
    (∀ twoRhoLo : BitVec 64,
      2 * f64ValRat rhoJ - 4 * u64 * (2 * f64ValRat rhoJ).abs - 4 * eta64 ≤ f64ValRat twoRhoLo →
      f64ValRat twoRhoLo ≤ 2 * f64ValRat rhoJ →
      0 < f64ValRat twoRhoLo ∧
      (f64ValRat barC * f64ValRat barC).abs ≤ pow2Z 950 ∧
      ∀ sqHi : BitVec 64,
        f64ValRat barC * f64ValRat barC ≤ f64ValRat sqHi →
        f64ValRat sqHi ≤ f64ValRat barC * f64ValRat barC +
          4 * u64 * (f64ValRat barC * f64ValRat barC).abs + 4 * eta64 →
        (f64ValRat sqHi / f64ValRat twoRhoLo).abs ≤ pow2Z 950 ∧
        ∀ r : BitVec 64,
          f64ValRat sqHi / f64ValRat twoRhoLo ≤ f64ValRat r →
          f64ValRat r ≤ f64ValRat sqHi / f64ValRat twoRhoLo +
            4 * u64 * (f64ValRat sqHi / f64ValRat twoRhoLo).abs + 4 * eta64 →
          f64ValRat r ≤
            halfConjExact (f64ValRat barC) (f64ValRat rhoJ) (f64ValRat a) (f64ValRat b) +
            64 * u64 * (M_β * M_c + M_ρ * ratSq M_β) +
            64 * (M_β + M_ρ + 1) * eta64 + 64 * pow2Z (-870)) := by
  have hu4 := u64_4_le_one_div_8
  have hrhoPos : 0 < f64ValRat rhoJ := r_lt_le (pow2Z_pos (-200)) hrhoLo
  have hrho0 : 0 ≤ f64ValRat rhoJ := Rat.le_of_lt hrhoPos
  have h2rhoPos : 0 < 2 * f64ValRat rhoJ := r_mp (r_nlt 0 2 rfl) hrhoPos
  have h2r950 : (2 * f64ValRat rhoJ).abs ≤ pow2Z 950 := by
    rw [r_abs_of_nn (Rat.le_of_lt h2rhoPos)]
    exact r_tr (r_ml (r_tr hrhoM hMρBd) (r_n0 2)) (p2_nat_mul_le 2 1 200 950 rfl rfl)
  have heLeRhoU : 4 * eta64 ≤ 4 * u64 * (2 * f64ValRat rhoJ) := by
    have h1 : 4 * eta64 ≤ pow2Z (-250) := p2_nat_mul_le 4 2 (-1075) (-250) rfl rfl
    have h2 : pow2Z (-250) ≤ 4 * u64 * (2 * f64ValRat rhoJ) := by
      have hpow : pow2Z (-250) = 4 * u64 * (2 * pow2Z (-200)) := by
        unfold u64
        rw [show 4 * pow2Z (-53) * (2 * pow2Z (-200)) =
            (4 * 2) * (pow2Z (-53) * pow2Z (-200)) by ac_rfl,
          r_nmul 4 2 8 rfl, ← pow2Z_add,
          show (-53 : Int) + (-200) = -253 from of_decide_eq_true rfl,
          show (8 : Rat) = pow2Z ((3 : Nat) : Int) by rw [pow2Z_ofNat_eq 3]; rfl,
          ← pow2Z_add, show ((3 : Nat) : Int) + (-253) = -250 from of_decide_eq_true rfl]
      rw [hpow]; exact r_ml (r_ml hrhoLo (r_n0 2)) (r_mn (r_n0 4) r_u64_nn)
    exact r_tr h1 h2
  refine ⟨h2r950, fun twoRhoLo h2rGe h2rLe => ?_⟩
  rw [r_abs_of_nn (Rat.le_of_lt h2rhoPos)] at h2rGe
  have h2rLower : (1 - 8 * u64) * (2 * f64ValRat rhoJ) ≤ f64ValRat twoRhoLo := by
    refine r_tr ?_ h2rGe
    rw [r_sub_mul (1 : Rat), Rat.one_mul, ← r_nadd 4 4 8 rfl, Rat.add_mul (4 : Rat) 4,
      Rat.add_mul (4 * u64), Rat.sub_eq_add_neg (2 * f64ValRat rhoJ),
      Rat.sub_eq_add_neg (2 * f64ValRat rhoJ), Rat.sub_eq_add_neg, Rat.neg_add, Rat.add_assoc]
    exact r_al (r_al (r_neg_le_neg heLeRhoU))
  have h2rHalf : f64ValRat rhoJ ≤ f64ValRat twoRhoLo := by
    have h8u : 8 * u64 ≤ 1 / 2 := r_u64_le_frac 8 3 1 2 rfl rfl rfl
    have h1 : (1 / 2 : Rat) ≤ 1 - 8 * u64 := by
      have := r_sub_le_sub (Rat.le_refl (a := (1 : Rat))) h8u
      rwa [r_one_sub_q 1 2 1 rfl] at this
    have h2 := r_tr (r_mr h1 (Rat.le_of_lt h2rhoPos)) h2rLower
    rwa [← Rat.mul_assoc (1 / 2 : Rat) 2, r_qmul_n 1 2 2 1 rfl, Rat.one_mul] at h2
  have h2rPos : 0 < f64ValRat twoRhoLo := r_lt_le hrhoPos h2rHalf
  have hrbNN : 0 ≤ f64ValRat rhoJ * f64ValRat b := r_mn hrho0 (r_tr ha0 hab)
  have hraNN : 0 ≤ f64ValRat rhoJ * f64ValRat a := r_mn hrho0 ha0
  rw [r_abs_of_nn hrbNN] at hrbLe
  rw [r_abs_of_nn hraNN] at hraGe
  have hbarAbsTight : (f64ValRat barC).abs ≤ (5 / 4) * (f64ValRat rhoJ * M_β) + 4 * eta64 := by
    have hrbUb : f64ValRat rhoJ * f64ValRat b ≤ f64ValRat rhoJ * M_β := r_ml hbM hrho0
    rw [rat_abs_le_iff]; refine ⟨?_, ?_⟩
    · have h1 : -(4 * eta64) ≤ f64ValRat barC := by
        have hA : 0 ≤ f64ValRat rhoJ * f64ValRat a - 4 * u64 * (f64ValRat rhoJ * f64ValRat a) :=
          r_le_sub_iff.mpr (by
            rw [Rat.zero_add]; exact r_scale_le (r_tr hu4 (r_qle_n 1 8 1 rfl)) hraNN)
        have hB := r_sub_le_sub hA (Rat.le_refl (a := 4 * eta64))
        rw [Rat.sub_eq_add_neg (0 : Rat), Rat.zero_add] at hB
        exact r_tr (r_tr hB hraGe) (Rat.le_of_lt hBarGtRa)
      refine r_tr ?_ h1
      rw [Rat.neg_add]
      have := r_ar (c := -(4 * eta64)) (r_neg_le_neg (r_mn (r_qnn 5 4 rfl) (r_mn hrho0 hMβ0)))
      rwa [Rat.neg_zero, Rat.zero_add] at this
    · have h1 : f64ValRat barC ≤ (1 + 4 * u64) * (f64ValRat rhoJ * f64ValRat b) + 4 * eta64 := by
        rw [r_one_add_mul] at hrbLe; exact r_tr (Rat.le_of_lt hBarLtRb) hrbLe
      have h14 : 1 + 4 * u64 ≤ 5 / 4 := by
        have := r_al (c := 1) hu4; rw [r_nadd_q 1 1 8 9 rfl] at this
        exact r_tr this (r_qle 9 8 5 4 rfl)
      exact r_tr h1 (r_ar (r_tr (r_mr h14 hrbNN) (r_ml hrbUb (r_qnn 5 4 rfl))))
  have hbarSqBound : ratSq (f64ValRat barC) ≤
      4 * ratSq (f64ValRat rhoJ) * ratSq M_β + 32 * ratSq eta64 := by
    have h1' := rat_sq_le_sq_of_abs_le (a := f64ValRat barC)
      (b := (5 / 4) * (f64ValRat rhoJ * M_β) + 4 * eta64) (by
        rw [r_abs_of_nn (r_an (r_mn (r_qnn 5 4 rfl) (r_mn hrho0 hMβ0)) (r_mn (r_n0 4) r_eta_nn))]
        exact hbarAbsTight)
    have h2' := rat_sq_add_le_two_mul ((5 / 4) * (f64ValRat rhoJ * M_β)) (4 * eta64)
    have hA : 2 * ratSq ((5 / 4) * (f64ValRat rhoJ * M_β)) ≤
        4 * ratSq (f64ValRat rhoJ) * ratSq M_β := by
      rw [r_sq_mul, r_sq_mul, show ratSq (5 / 4 : Rat) = 25 / 16 by
          unfold ratSq; rw [Rat.div_def, Rat.div_def,
            show (5 : Rat) * (4 : Rat)⁻¹ * (5 * (4 : Rat)⁻¹) =
              (5 * 5) * ((4 : Rat)⁻¹ * (4 : Rat)⁻¹) by ac_rfl, r_nmul 5 5 25 rfl]
          have h16 : (4 : Rat)⁻¹ * (4 : Rat)⁻¹ = (16 : Rat)⁻¹ := by
            rw [← r_inv_mul (by decide : (4 : Rat) ≠ 0) (by decide : (4 : Rat) ≠ 0),
              r_nmul 4 4 16 rfl]
          rw [h16],
        ← Rat.mul_assoc 2, Rat.mul_assoc 4]
      exact r_mr (by
        rw [Rat.mul_comm 2, r_div_mul, r_nmul 25 2 50 rfl]; exact r_qle_n 50 16 4 rfl)
        (r_mn (ratSq_nonneg _) (ratSq_nonneg _))
    have hB : 2 * ratSq (4 * eta64) = 32 * ratSq eta64 := by
      rw [r_sq_mul, show ratSq (4 : Rat) = 16 by unfold ratSq; exact r_nmul 4 4 16 rfl,
        ← Rat.mul_assoc 2 16, r_nmul 2 16 32 rfl]
    exact r_tr (r_tr h1' h2') (hB ▸ r_ar hA)
  have hbarSqNN : 0 ≤ f64ValRat barC * f64ValRat barC := ratSq_nonneg (f64ValRat barC)
  have hbarSq950 : (f64ValRat barC * f64ValRat barC).abs ≤ pow2Z 950 := by
    rw [r_abs_of_nn hbarSqNN]
    have hrm : f64ValRat rhoJ * M_β ≤ pow2Z 400 :=
      p2_mul_le hrho0 hMβ0 (r_tr hrhoM hMρBd) hMβBd rfl
    have hrmSq : 4 * ratSq (f64ValRat rhoJ) * ratSq M_β ≤ pow2Z 802 := by
      rw [show 4 * ratSq (f64ValRat rhoJ) * ratSq M_β = 4 * ratSq (f64ValRat rhoJ * M_β) by
        rw [r_sq_mul]; ac_rfl]
      exact r_tr (r_ml (p2_mul_le (c := 800) (r_mn hrho0 hMβ0) (r_mn hrho0 hMβ0) hrm hrm rfl)
        (r_n0 4)) (p2_nat_mul_le 4 2 800 802 rfl rfl)
    have heSq : 32 * ratSq eta64 ≤ pow2Z 802 := by
      unfold ratSq eta64
      rw [← pow2Z_add, show (-1075 : Int) + (-1075) = -2150 from of_decide_eq_true rfl]
      exact p2_nat_mul_le 32 5 (-2150) 802 rfl rfl
    exact r_tr hbarSqBound (p2_sum_le (k := 802) hrmSq heSq rfl rfl rfl)
  refine ⟨h2rPos, hbarSq950, fun sqHi hsqGe hsqLe => ?_⟩
  rw [r_abs_of_nn hbarSqNN] at hsqLe
  have hsqNN : 0 ≤ f64ValRat sqHi := r_tr (ratSq_nonneg _) hsqGe
  have hdivNN : 0 ≤ f64ValRat sqHi / f64ValRat twoRhoLo := r_div_nn hsqNN h2rPos
  have hQuadUb : ratSq (f64ValRat barC) / (2 * f64ValRat rhoJ) ≤
      2 * (M_ρ * ratSq M_β) + pow2Z (-870) := by
    rw [rat_div_le_iff h2rhoPos, Rat.add_mul (2 * (M_ρ * ratSq M_β))]
    have h2 : 4 * ratSq (f64ValRat rhoJ) * ratSq M_β ≤
        2 * (M_ρ * ratSq M_β) * (2 * f64ValRat rhoJ) := by
      rw [show 4 * ratSq (f64ValRat rhoJ) * ratSq M_β =
          f64ValRat rhoJ * (4 * f64ValRat rhoJ * ratSq M_β) by unfold ratSq; ac_rfl,
        show 2 * (M_ρ * ratSq M_β) * (2 * f64ValRat rhoJ) =
          M_ρ * ((2 * 2) * f64ValRat rhoJ * ratSq M_β) by ac_rfl, r_nmul 2 2 4 rfl]
      exact r_mr hrhoM (r_mn (r_mn (r_n0 4) hrho0) (ratSq_nonneg M_β))
    exact r_tr hbarSqBound (r_add_le h2 (r_eta_sq_le_rho hrhoLo))
  have heDiv : 4 * eta64 / f64ValRat twoRhoLo ≤ 4 * pow2Z (-870) := by
    rw [rat_div_le_iff h2rPos]
    have h1 : 4 * eta64 ≤ pow2Z (-1068) := p2_nat_mul_le 4 2 (-1075) (-1068) rfl rfl
    have h2 : pow2Z (-1068) ≤ 4 * pow2Z (-870) * f64ValRat twoRhoLo := by
      have hpow : pow2Z (-1068) = 4 * pow2Z (-870) * pow2Z (-200) := by
        rw [show 4 * pow2Z (-870) * pow2Z (-200) = 4 * (pow2Z (-870) * pow2Z (-200)) by ac_rfl,
          ← pow2Z_add, show (-870 : Int) + (-200) = -1070 from of_decide_eq_true rfl,
          show (4 : Rat) = pow2Z ((2 : Nat) : Int) by rw [pow2Z_ofNat_eq 2]; rfl,
          ← pow2Z_add, show ((2 : Nat) : Int) + (-1070) = -1068 from of_decide_eq_true rfl]
      rw [hpow]; exact r_ml (r_tr hrhoLo h2rHalf) (r_mn (r_n0 4) (Rat.le_of_lt (pow2Z_pos (-870))))
    exact r_tr h1 h2
  have hInvDiv : f64ValRat sqHi / f64ValRat twoRhoLo ≤
      (1 + 16 * u64) * (ratSq (f64ValRat barC) / (2 * f64ValRat rhoJ)) + 4 * pow2Z (-870) := by
    have h1 : f64ValRat sqHi / f64ValRat twoRhoLo ≤
        ((1 + 4 * u64) * ratSq (f64ValRat barC)) / f64ValRat twoRhoLo +
          4 * eta64 / f64ValRat twoRhoLo := by
      rw [← r_add_div]; rw [r_one_add_mul] at hsqLe; exact r_div_le hsqLe h2rPos
    have h2 : ((1 + 4 * u64) * ratSq (f64ValRat barC)) / f64ValRat twoRhoLo ≤
        (1 + 16 * u64) * (ratSq (f64ValRat barC) / (2 * f64ValRat rhoJ)) := by
      have hfactor : 1 + 4 * u64 ≤ (1 + 16 * u64) * (1 - 8 * u64) := by
        have h128 : 128 * u64 ≤ 4 :=
          r_tr (r_u64_le_frac 128 7 1 1 rfl rfl rfl) (r_qle_n 1 1 4 rfl)
        have hA : 128 * (u64 * u64) ≤ 4 * u64 := by
          rw [show 128 * (u64 * u64) = (128 * u64) * u64 by ac_rfl]; exact r_mr h128 r_u64_nn
        rw [r_mul_sub (1 + 16 * u64), Rat.mul_one, Rat.add_mul (1 : Rat) (16 * u64), Rat.one_mul,
          show 16 * u64 * (8 * u64) = (16 * 8) * (u64 * u64) by ac_rfl, r_nmul 16 8 128 rfl,
          ← r_nadd 8 8 16 rfl, Rat.add_mul (8 : Rat) 8, Rat.sub_eq_add_neg (1 + _),
          Rat.neg_add, show 1 + (8 * u64 + 8 * u64) + (-(8 * u64) + -(128 * (u64 * u64))) =
            (1 + 8 * u64 - 128 * (u64 * u64)) + (8 * u64 + -(8 * u64)) by
              rw [Rat.sub_eq_add_neg]; ac_rfl,
          Rat.add_neg_cancel, Rat.add_zero]
        have hB := r_sub_le_sub (Rat.le_refl (a := 1 + 8 * u64)) hA
        refine r_tr (r_le_of_eq ?_) hB
        rw [← r_nadd 4 4 8 rfl, Rat.add_mul (4 : Rat) 4, Rat.sub_eq_add_neg,
          show 1 + (4 * u64 + 4 * u64) + -(4 * u64) =
            1 + 4 * u64 + (4 * u64 + -(4 * u64)) by ac_rfl,
          Rat.add_neg_cancel, Rat.add_zero]
      rw [rat_div_le_iff h2rPos]
      have hm1 := r_ml h2rLower (r_mn (r_an (r_n0 1) (r_mn (r_n0 16) r_u64_nn))
        (r_div_nn (ratSq_nonneg (f64ValRat barC)) h2rhoPos))
      rw [show (1 + 16 * u64) * (ratSq (f64ValRat barC) / (2 * f64ValRat rhoJ)) *
            ((1 - 8 * u64) * (2 * f64ValRat rhoJ)) =
          ((1 + 16 * u64) * (1 - 8 * u64)) *
            (ratSq (f64ValRat barC) / (2 * f64ValRat rhoJ) * (2 * f64ValRat rhoJ)) by ac_rfl,
        Rat.div_mul_cancel (r_ne_of_pos h2rhoPos)] at hm1
      exact r_tr (r_mr hfactor (ratSq_nonneg _)) hm1
    exact r_tr h1 (r_add_le h2 heDiv)
  have h16uLe1 : 16 * u64 ≤ 1 := r_tr (r_u64_le_frac 16 4 1 1 rfl rfl rfl) (r_qle_n 1 1 1 rfl)
  have h16u2 : 1 + 16 * u64 ≤ 2 := by have := r_al (c := 1) h16uLe1; rwa [r_nadd 1 1 2 rfl] at this
  have hQNN := r_div_nn (ratSq_nonneg (f64ValRat barC)) h2rhoPos
  have hdiv950 : (f64ValRat sqHi / f64ValRat twoRhoLo).abs ≤ pow2Z 950 := by
    rw [r_abs_of_nn hdivNN]
    have hMrMbSq : M_ρ * ratSq M_β ≤ pow2Z 600 :=
      p2_mul_le hMρ0 (ratSq_nonneg M_β) hMρBd (p2_mul_le (c := 400) hMβ0 hMβ0 hMβBd hMβBd rfl) rfl
    have hQ602 : ratSq (f64ValRat barC) / (2 * f64ValRat rhoJ) ≤ pow2Z 602 :=
      r_tr hQuadUb (p2_sum_le (k := 601)
        (r_tr (r_ml hMrMbSq (r_n0 2)) (p2_nat_mul_le 2 1 600 601 rfl rfl))
        (p2_le (b := 601) rfl) rfl rfl rfl)
    exact r_tr hInvDiv (p2_sum_le (k := 603)
      (r_tr (r_mr h16u2 hQNN) (r_tr (r_ml hQ602 (r_n0 2)) (p2_nat_mul_le 2 1 602 603 rfl rfl)))
      (p2_nat_mul_le 4 2 (-870) 603 rfl rfl) rfl rfl rfl)
  have hSliver := halfConj_sliver hMβ0 ha0 hab hbM hMρ0 hrhoLo hrhoM
    (r_tr hraGe (Rat.le_of_lt hBarGtRa)) (r_tr (Rat.le_of_lt hBarLtRb) hrbLe)
  refine ⟨hdiv950, fun r hrGe hrLe => ?_⟩
  rw [r_abs_of_nn hdivNN] at hrLe
  have h1 : f64ValRat sqHi / f64ValRat twoRhoLo +
      4 * u64 * (f64ValRat sqHi / f64ValRat twoRhoLo) ≤
      ratSq (f64ValRat barC) / (2 * f64ValRat rhoJ) +
      48 * u64 * (M_ρ * ratSq M_β) + 7 * pow2Z (-870) := by
    have hA : (1 + 16 * u64) * (ratSq (f64ValRat barC) / (2 * f64ValRat rhoJ)) ≤
        ratSq (f64ValRat barC) / (2 * f64ValRat rhoJ) +
        32 * u64 * (M_ρ * ratSq M_β) + pow2Z (-870) := by
      rw [Rat.add_mul (1 : Rat) (16 * u64), Rat.one_mul,
        Rat.add_assoc (ratSq (f64ValRat barC) / (2 * f64ValRat rhoJ))]
      have h16 := r_ml hQuadUb (r_mn (r_n0 16) r_u64_nn)
      rw [Rat.mul_add (16 * u64),
        show 16 * u64 * (2 * (M_ρ * ratSq M_β)) = (16 * 2) * u64 * (M_ρ * ratSq M_β) by ac_rfl,
        r_nmul 16 2 32 rfl] at h16
      exact r_al (r_tr h16 (r_al (r_scale_le h16uLe1 (Rat.le_of_lt (pow2Z_pos (-870))))))
    have hB : 4 * u64 * (f64ValRat sqHi / f64ValRat twoRhoLo) ≤
        16 * u64 * (M_ρ * ratSq M_β) + 2 * pow2Z (-870) := by
      have hm := r_ml hInvDiv (r_mn (r_n0 4) r_u64_nn)
      rw [Rat.mul_add (4 * u64)] at hm
      have hB1 : 4 * u64 * ((1 + 16 * u64) * (ratSq (f64ValRat barC) / (2 * f64ValRat rhoJ))) ≤
          16 * u64 * (M_ρ * ratSq M_β) + pow2Z (-870) := by
        have h8 := r_tr (r_ml (r_mr h16u2 hQNN) (r_mn (r_n0 4) r_u64_nn)) (by
          rw [show 4 * u64 * (2 * (ratSq (f64ValRat barC) / (2 * f64ValRat rhoJ))) =
            (4 * 2) * u64 * (ratSq (f64ValRat barC) / (2 * f64ValRat rhoJ)) by ac_rfl,
            r_nmul 4 2 8 rfl]
          exact r_ml hQuadUb (r_mn (r_n0 8) r_u64_nn))
        rw [Rat.mul_add (8 * u64),
          show 8 * u64 * (2 * (M_ρ * ratSq M_β)) = (8 * 2) * u64 * (M_ρ * ratSq M_β) by ac_rfl,
          r_nmul 8 2 16 rfl] at h8
        exact r_tr h8 (r_al (r_scale_le
          (r_tr (r_u64_le_frac 8 3 1 1 rfl rfl rfl) (r_qle_n 1 1 1 rfl))
          (Rat.le_of_lt (pow2Z_pos (-870)))))
      have hB2 : 4 * u64 * (4 * pow2Z (-870)) ≤ pow2Z (-870) := by
        rw [show 4 * u64 * (4 * pow2Z (-870)) = (4 * 4 * u64) * pow2Z (-870) by ac_rfl,
          r_nmul 4 4 16 rfl]
        exact r_scale_le h16uLe1 (Rat.le_of_lt (pow2Z_pos (-870)))
      have hC := r_tr hm (r_add_le hB1 hB2)
      rwa [Rat.add_assoc (16 * u64 * (M_ρ * ratSq M_β)), ← r_two_mul] at hC
    have hC := r_add_le (r_tr hInvDiv (r_ar hA)) hB
    refine r_tr hC (r_le_of_eq ?_)
    rw [show ratSq (f64ValRat barC) / (2 * f64ValRat rhoJ) + 32 * u64 * (M_ρ * ratSq M_β) +
          pow2Z (-870) + 4 * pow2Z (-870) + (16 * u64 * (M_ρ * ratSq M_β) + 2 * pow2Z (-870)) =
        ratSq (f64ValRat barC) / (2 * f64ValRat rhoJ) +
          (32 + 16) * (u64 * (M_ρ * ratSq M_β)) + ((1 + 4) + 2) * pow2Z (-870) by
            rw [Rat.add_mul (32 : Rat) 16, Rat.add_mul (1 + 4 : Rat) 2, Rat.add_mul (1 : Rat) 4,
              Rat.one_mul]; ac_rfl,
      r_nadd 32 16 48 rfl, r_nadd 1 4 5 rfl, r_nadd 5 2 7 rfl]; ac_rfl
  have hComb := r_tr hrLe (r_ar (c := 4 * eta64) (r_tr h1 (r_ar (c := 7 * pow2Z (-870))
    (r_ar (c := 48 * u64 * (M_ρ * ratSq M_β)) hSliver))))
  refine r_tr hComb ?_
  rw [show halfConjExact (f64ValRat barC) (f64ValRat rhoJ) (f64ValRat a) (f64ValRat b) +
        u64 * (M_ρ * ratSq M_β) + pow2Z (-870) + 48 * u64 * (M_ρ * ratSq M_β) +
        7 * pow2Z (-870) + 4 * eta64 =
      halfConjExact (f64ValRat barC) (f64ValRat rhoJ) (f64ValRat a) (f64ValRat b) +
        (1 + 48) * (u64 * (M_ρ * ratSq M_β)) + 4 * eta64 + (1 + 7) * pow2Z (-870) by
          rw [Rat.add_mul (1 : Rat) 48, Rat.one_mul, Rat.add_mul (1 : Rat) 7, Rat.one_mul]; ac_rfl,
    r_nadd 1 48 49 rfl, r_nadd 1 7 8 rfl,
    show 64 * u64 * (M_β * M_c + M_ρ * ratSq M_β) =
      64 * (u64 * (M_β * M_c)) + 64 * (u64 * (M_ρ * ratSq M_β)) by
        rw [Rat.mul_add (64 * u64)]; ac_rfl,
    show 64 * (M_β + M_ρ + 1) * eta64 = 64 * ((M_β + M_ρ) * eta64) + 64 * eta64 by
      rw [Rat.mul_add 64, Rat.mul_one, Rat.add_mul (64 * (M_β + M_ρ)) 64]; ac_rfl]
  exact r_add_le (r_add_le (r_al (r_tr (r_mr (r_nle 49 64 rfl) (r_mn r_u64_nn (r_mn hMρ0
    (ratSq_nonneg M_β)))) (r_le_add_l (r_mn (r_n0 64) (r_mn r_u64_nn (r_mn hMβ0 hMc0))))))
    (r_tr (r_mr (r_nle 4 64 rfl) r_eta_nn)
      (r_le_add_l (r_mn (r_n0 64) (r_mn (r_an hMβ0 hMρ0) r_eta_nn)))))
    (r_mr (r_nle 8 64 rfl) (Rat.le_of_lt (pow2Z_pos (-870))))

/-! ## 2. `bwen_half_conj_hi_comp_wp` -/

private theorem wp_ld {Γ : Env} {rs : List Ty} {t : Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {p : BitVec 64} {v : Val t} {k : Val t → Expr Val Cont rs} (h : loadVal m t p = some v)
    (hk : wp Γ Q X (k v) m) : wp Γ Q X (.load t (Arg.var p) k) m := ⟨v, h, hk⟩

private theorem loadVal_f64_arr64_mul8 {a j : BitVec 64} {xs : List (BitVec 64)}
    {R : Mem 64 → Prop} {m : Mem 64} (hi : j.toNat < xs.length) (h : (array64 a xs ⋆ R) m) :
    loadVal m f64 (a + j * 8#64) = some xs[j.toNat] := by
  rw [show a + j * 8#64 = a + BitVec.ofNat 64 (8 * j.toNat) from addr_mul8 a j j.toNat rfl]
  rw [array64_focus a xs hi, sep_assoc] at h
  exact loadVal_cell (t := f64) (by decide) h

private theorem halfConj_rho0_ub {M_c M_β M_ρ x r : Rat}
    (hMc0 : 0 ≤ M_c) (hMβ0 : 0 ≤ M_β) (hMρ0 : 0 ≤ M_ρ)
    (hxM : x.abs ≤ M_β * M_c) (hrLe : r ≤ x + 4 * u64 * x.abs + 4 * eta64) :
    r ≤ x + 64 * u64 * (M_β * M_c + M_ρ * ratSq M_β) +
      64 * (M_β + M_ρ + 1) * eta64 + 64 * pow2Z (-870) := by
  have hm := r_ml hxM (r_mn (r_n0 4) r_u64_nn)
  have hA : 4 * u64 * (M_β * M_c) ≤ 64 * u64 * (M_β * M_c + M_ρ * ratSq M_β) := by
    rw [Rat.mul_add (64 * u64)]
    exact r_tr (r_mr (r_mr (r_nle 4 64 rfl) r_u64_nn) (r_mn hMβ0 hMc0))
      (r_le_add_r (r_mn (r_mn (r_n0 64) r_u64_nn) (r_mn hMρ0 (ratSq_nonneg M_β))))
  have hB : 4 * eta64 ≤ 64 * (M_β + M_ρ + 1) * eta64 := by
    rw [show 64 * (M_β + M_ρ + 1) * eta64 = 64 * ((M_β + M_ρ) * eta64) + 64 * eta64 by
      rw [Rat.mul_add 64, Rat.mul_one, Rat.add_mul (64 * (M_β + M_ρ)) 64]; ac_rfl]
    exact r_tr (r_mr (r_nle 4 64 rfl) r_eta_nn)
      (r_le_add_l (r_mn (r_n0 64) (r_mn (r_an hMβ0 hMρ0) r_eta_nn)))
  exact r_tr (r_tr hrLe (r_add_le (r_al (r_tr hm hA)) hB))
    (r_le_add_r (r_mn (r_n0 64) (Rat.le_of_lt (pow2Z_pos (-870)))))

public theorem bwen_half_conj_hi_comp_wp (Γ : Env)
    (hSubHi : Γ.Has "f64_sub_hi" f64SubHiCompSpec)
    (hMulLo : Γ.Has "f64_mul_lo" f64MulLoCompSpec)
    (hMulHi : Γ.Has "f64_mul_hi" f64MulHiCompSpec)
    (hDivHi : Γ.Has "f64_div_hi" f64DivHiCompSpec) :
    ∀ xs m Q X, bwenHalfConjHiCompSpec xs m Q X → Func.wp Γ bwen_half_conj_hi_body xs m Q X := by
  rintro ⟨barC, rhoJ, a, b, ⟨⟩⟩ mem Q X
    ⟨M_c, M_β, M_ρ, hbarF, hrhoF, haF, hbF, hMc0, hMcBd, hbarBd,
      hMβ0, hMβBd, ha0, hab, hbM, hMρ0, hMρBd, hrho0, hrhoM, hrhoSep, hQ⟩
  unfold Func.wp bwen_half_conj_hi_body
  have hQp : ∃ _ : Unit, ∀ r : BitVec 64,
      (f64IsFinite r = true ∧
       (∀ x : Rat, f64ValRat a ≤ x → x ≤ f64ValRat b →
         f64ValRat barC * x - (f64ValRat rhoJ / 2) * ratSq x ≤ f64ValRat r) ∧
       f64ValRat r ≤
         halfConjExact (f64ValRat barC) (f64ValRat rhoJ) (f64ValRat a) (f64ValRat b) +
         64 * u64 * (M_β * M_c + M_ρ * ratSq M_β) +
         64 * (M_β + M_ρ + 1) * eta64 + 64 * pow2Z (-870)) →
      Q (r, ()) mem := ⟨(), fun r ⟨h1, h2, h3⟩ => hQ r h1 h2 h3⟩
  clear hQ
  have herrNN : 0 ≤ 64 * u64 * (M_β * M_c + M_ρ * ratSq M_β) +
      64 * (M_β + M_ρ + 1) * eta64 + 64 * pow2Z (-870) :=
    r_an (r_an (r_mn (r_mn (r_n0 64) r_u64_nn)
      (r_an (r_mn hMβ0 hMc0) (r_mn hMρ0 (ratSq_nonneg M_β))))
      (r_mn (r_mn (r_n0 64) (r_an (r_an hMβ0 hMρ0) r_nn)) r_eta_nn))
      (r_mn (r_n0 64) (Rat.le_of_lt (pow2Z_pos (-870))))
  have hrhoGe0 : fcmpLeaf .ge .d rhoJ 0#64 = true := (fcmpLeaf_ge_zero_iff hrhoF).mpr hrho0
  have haGe0 : fcmpLeaf .ge .d a 0#64 = true := (fcmpLeaf_ge_zero_iff haF).mpr ha0
  have habLe : fcmpLeaf .le .d a b = true := (fcmpLeaf_eq_rat_le haF hbF).mpr hab
  have hbNotNan : ¬((9218868437227405312 : BitVec 64).toNat <
    (b &&& 9223372036854775807).toNat) := by
    intro hlt
    have hnan := (f64IsNaN_iff b).mpr (by rw [BitVec.lt_def]; exact hlt)
    have hnot := isFloatNaN_of_f64IsFinite_true hbF; rw [hnan] at hnot; cases hnot
  fsteps_straight; apply wp_unroll_group; intro _ _
  fguard => _ hbarNF
  rotate_left 1
  · exact False.elim (not_iv_is_finite_false hbarF hbarNF)
  fguard => _ hrhoNF
  rotate_left 1
  · exact False.elim (not_iv_is_finite_false hrhoF hrhoNF)
  fguard => _ hrhoLt0
  rotate_left 1
  · rw [hrhoGe0] at hrhoLt0; cases hrhoLt0
  fguard => _ haNF
  rotate_left 1
  · exact False.elim (not_iv_is_finite_false haF haNF)
  fguard => hbNan _
  · exact False.elim (hbNotNan hbNan)
  fguard => _ haLt0
  rotate_left 1
  · rw [haGe0] at haLt0; cases haLt0
  fguard => _ habGt
  rotate_left 1
  · rw [habLe] at habGt; cases habGt
  fguard => hbEq0 _
  · fsteps_straight
    have hb0 : f64ValRat b = 0 := (fcmpLeaf_eq_zero_iff hbF).mp hbEq0
    have ha0' : f64ValRat a = 0 := Rat.le_antisymm (hb0 ▸ hab) ha0
    refine hQp.2 0#64 ⟨f64IsFinite_zero, fun x hax hxb => ?_, ?_⟩
    · have hx0 : x = 0 := Rat.le_antisymm (hb0 ▸ hxb) (ha0' ▸ hax)
      rw [hx0, f64ValRat_zero]; unfold ratSq
      rw [Rat.mul_zero, Rat.mul_zero, Rat.mul_zero, Rat.sub_eq_add_neg, Rat.neg_zero, Rat.add_zero]
      exact Rat.le_refl
    · rw [f64ValRat_zero, ha0', hb0]
      have h0 : halfConjExact (f64ValRat barC) (f64ValRat rhoJ) 0 0 = 0 := by
        obtain ⟨x, hx1, hx2, hxEq⟩ := halfConjExact_attained_nn hrho0 (Rat.le_refl (a := 0))
        have hxz : x = 0 := Rat.le_antisymm hx2 hx1
        rw [hxEq, hxz]; unfold ratSq
        rw [Rat.mul_zero, Rat.mul_zero, Rat.mul_zero, Rat.sub_eq_add_neg,
          Rat.neg_zero, Rat.add_zero]
      rw [h0, Rat.zero_add]; exact herrNN
  fguard => hrhoEq0 hrhoNe0
  · have hrho0' : f64ValRat rhoJ = 0 := (fcmpLeaf_eq_zero_iff hrhoF).mp hrhoEq0
    fguard => _ hbNF
    rotate_left 1
    · exact False.elim (not_iv_is_finite_false hbF hbNF)
    fguard => hbarGe0 hbarLt0
    · have hbarNN : 0 ≤ f64ValRat barC := (fcmpLeaf_ge_zero_iff hbarF).mp hbarGe0
      have hb0 : 0 ≤ f64ValRat b := r_tr ha0 hab
      have hcbM : (f64ValRat barC * f64ValRat b).abs ≤ M_β * M_c := by
        rw [rat_abs_mul, r_abs_of_nn hb0, Rat.mul_comm M_β]
        exact r_mul_le (rat_abs_nonneg _) hb0 hbarBd hbM
      have hcbAbs : (f64ValRat barC * f64ValRat b).abs ≤ pow2Z 950 :=
        r_tr hcbM (p2_mul_le hMβ0 hMc0 hMβBd hMcBd rfl)
      fsteps_straight
      refine head_wp_call (vs := (barC, b, ())) rfl
        (hMulHi (barC, b, ()) mem _ X ⟨hbarF, hbF, hcbAbs, fun r hrF hrGe hrLe => ?_⟩)
      fsteps_straight
      refine hQp.2 r ⟨hrF, fun x hax hxb => ?_, ?_⟩
      · rw [hrho0', r_qeq_n 0 2 0 rfl, Rat.zero_mul, Rat.sub_eq_add_neg, Rat.neg_zero, Rat.add_zero]
        exact r_tr (r_ml hxb hbarNN) hrGe
      · have hex : halfConjExact (f64ValRat barC) (f64ValRat rhoJ) (f64ValRat a) (f64ValRat b) =
            f64ValRat barC * f64ValRat b := by
          unfold halfConjExact; rw [hrho0', ite_eq_right Rat.lt_irrefl, ite_eq_left hbarNN]
        rw [hex]; exact halfConj_rho0_ub hMc0 hMβ0 hMρ0 hcbM hrLe
    · fguard => haEq0 _
      · fsteps_straight
        have ha0' : f64ValRat a = 0 := (fcmpLeaf_eq_zero_iff haF).mp haEq0
        have hbarLt : f64ValRat barC < 0 := by
          by_cases h : f64ValRat barC < 0
          · exact h
          · exfalso; have h1 := (fcmpLeaf_ge_zero_iff hbarF).mpr (r_le_of_not_lt h)
            rw [h1] at hbarLt0; cases hbarLt0
        refine hQp.2 0#64 ⟨f64IsFinite_zero, fun x hax _ => ?_, ?_⟩
        · rw [hrho0', f64ValRat_zero, r_qeq_n 0 2 0 rfl, Rat.zero_mul, Rat.sub_eq_add_neg,
            Rat.neg_zero, Rat.add_zero]
          have hnc : 0 ≤ -f64ValRat barC := by
            have := r_neg_le_neg (Rat.le_of_lt hbarLt); rwa [Rat.neg_zero] at this
          have hm := r_neg_le_neg (r_mn hnc (r_tr ha0 hax))
          rwa [Rat.neg_mul, Rat.neg_neg, Rat.neg_zero] at hm
        · have h0 : halfConjExact (f64ValRat barC) (f64ValRat rhoJ) (f64ValRat a) (f64ValRat b) =
              0 := by
            unfold halfConjExact
            rw [hrho0', ha0', ite_eq_right Rat.lt_irrefl, ite_eq_right (Rat.not_le.mpr hbarLt),
              Rat.mul_zero]
          rw [f64ValRat_zero, h0, Rat.zero_add]; exact herrNN
      · have hbarLt : f64ValRat barC < 0 := by
          by_cases h : f64ValRat barC < 0
          · exact h
          · exfalso; have h1 := (fcmpLeaf_ge_zero_iff hbarF).mpr (r_le_of_not_lt h)
            rw [h1] at hbarLt0; cases hbarLt0
        have hcaM : (f64ValRat barC * f64ValRat a).abs ≤ M_β * M_c := by
          rw [rat_abs_mul, r_abs_of_nn ha0, Rat.mul_comm M_β]
          exact r_mul_le (rat_abs_nonneg _) ha0 hbarBd (r_tr hab hbM)
        have hcaAbs : (f64ValRat barC * f64ValRat a).abs ≤ pow2Z 950 :=
          r_tr hcaM (p2_mul_le hMβ0 hMc0 hMβBd hMcBd rfl)
        fsteps_straight
        refine head_wp_call (vs := (barC, a, ())) rfl
          (hMulHi (barC, a, ()) mem _ X ⟨hbarF, haF, hcaAbs, fun r hrF hrGe hrLe => ?_⟩)
        fsteps_straight
        refine hQp.2 r ⟨hrF, fun x hax _ => ?_, ?_⟩
        · rw [hrho0', r_qeq_n 0 2 0 rfl, Rat.zero_mul, Rat.sub_eq_add_neg,
            Rat.neg_zero, Rat.add_zero]
          have hnc : 0 ≤ -f64ValRat barC := by
            have := r_neg_le_neg (Rat.le_of_lt hbarLt); rwa [Rat.neg_zero] at this
          have hm := r_neg_le_neg (r_ml hax hnc)
          rw [Rat.neg_mul, Rat.neg_mul, Rat.neg_neg, Rat.neg_neg] at hm
          exact r_tr hm hrGe
        · have hex : halfConjExact (f64ValRat barC) (f64ValRat rhoJ) (f64ValRat a) (f64ValRat b) =
              f64ValRat barC * f64ValRat a := by
            unfold halfConjExact
            rw [hrho0', ite_eq_right Rat.lt_irrefl, ite_eq_right (Rat.not_le.mpr hbarLt)]
          rw [hex]; exact halfConj_rho0_ub hMc0 hMβ0 hMρ0 hcaM hrLe
  have hrhoPos : 0 < f64ValRat rhoJ := by
    by_cases h : 0 < f64ValRat rhoJ
    · exact h
    · exfalso
      have h1 := (fcmpLeaf_eq_zero_iff hrhoF).mpr (Rat.le_antisymm (r_le_of_not_lt h) hrho0)
      rw [h1] at hrhoNe0; cases hrhoNe0
  have hrhoLo : pow2Z (-200) ≤ f64ValRat rhoJ := by
    rcases hrhoSep with h0 | hlo
    · exact absurd h0 (r_ne_of_pos hrhoPos)
    · exact hlo
  have hraAbs : (f64ValRat rhoJ * f64ValRat a).abs ≤ pow2Z 950 := by
    rw [r_abs_of_nn (r_mn hrho0 ha0)]
    exact p2_mul_le hrho0 ha0 (r_tr hrhoM hMρBd) (r_tr (r_tr hab hbM) hMβBd) rfl
  fsteps_straight
  refine head_wp_call (vs := (rhoJ, a, ())) rfl
    (hMulLo (rhoJ, a, ()) mem _ X ⟨hrhoF, haF, hraAbs, fun raLo hraF hraGe hraLe => ?_⟩)
  fsteps_straight; apply wp_unroll_group; intro J hJ
  have hAfterLeft : ∃ _ : Unit, f64ValRat raLo < f64ValRat barC → J () mem := ⟨(), by
    intro hBarGtRa
    apply hJ () mem
    fsteps_straight; apply wp_unroll_group; intro J2 hJ2
    have hJquad : ∃ _ : Unit, (∃ rbHi : BitVec 64,
        f64ValRat rhoJ * f64ValRat b ≤ f64ValRat rbHi ∧
        f64ValRat rbHi ≤ f64ValRat rhoJ * f64ValRat b +
          4 * u64 * (f64ValRat rhoJ * f64ValRat b).abs + 4 * eta64 ∧
        f64ValRat barC < f64ValRat rbHi) → J2 () mem := ⟨(), by
      rintro ⟨rbHi, hrbGe, hrbLe, hBarLtRb⟩
      apply hJ2 () mem
      have hInt := halfConj_interior_ub hMc0 hMβ0 hMβBd ha0 hab hbM hMρ0 hMρBd
        hrhoLo hrhoM hraGe hraLe hrbGe hrbLe hBarGtRa hBarLtRb
      fsteps_straight
      refine head_wp_call (vs := (0x4000000000000000#64, rhoJ, ())) rfl
        (hMulLo (0x4000000000000000#64, rhoJ, ()) mem _ X ⟨f64IsFinite_two, hrhoF,
          by rw [f64ValRat_two]; exact hInt.1, fun twoRhoLo h2rF h2rGe h2rLe => ?_⟩)
      rw [f64ValRat_two] at h2rGe h2rLe
      obtain ⟨h2rPos, hsq950, hStepSq⟩ := hInt.2 twoRhoLo h2rGe h2rLe
      fsteps_straight; apply wp_unroll_group; intro _ _
      fguard => _ h2rNF
      rotate_left 1
      · exact False.elim (not_iv_is_finite_false h2rF h2rNF)
      fguard => _ h2rLe0
      rotate_left 1
      · have hgt := (fcmpLeaf_gt_zero_iff h2rF).mpr h2rPos
        rw [hgt] at h2rLe0; cases h2rLe0
      fsteps_straight
      refine head_wp_call (vs := (barC, barC, ())) rfl
        (hMulHi (barC, barC, ()) mem _ X ⟨hbarF, hbarF, hsq950, fun sqHi hsqF hsqGe hsqLe => ?_⟩)
      obtain ⟨hdiv950, hStepDiv⟩ := hStepSq sqHi hsqGe hsqLe
      fsteps_straight
      refine head_wp_call (vs := (sqHi, twoRhoLo, ())) rfl
        (hDivHi (sqHi, twoRhoLo, ()) mem _ X ⟨hsqF, h2rF, r_ne_of_pos h2rPos, hdiv950,
          fun r hrF hrGe hrLe => ?_⟩)
      have hrUb := hStepDiv r hrGe hrLe
      fsteps_straight
      refine hQp.2 r ⟨hrF, fun x hax _ => ?_, hrUb⟩
      have h1 := halfConj_fenchel_ineq_quad (c := f64ValRat barC) (bar_c := f64ValRat barC)
        (x := x) hrhoPos Rat.le_refl (r_tr ha0 hax)
      have h2 : ratSq (f64ValRat barC) / (2 * f64ValRat rhoJ) ≤
          ratSq (f64ValRat barC) / f64ValRat twoRhoLo := by
        have h := r_ml (rat_one_div_le_one_div h2rPos h2rLe) (ratSq_nonneg (f64ValRat barC))
        rwa [r_mul_div, r_mul_div, Rat.mul_one] at h
      have h3 : ratSq (f64ValRat barC) / f64ValRat twoRhoLo ≤ f64ValRat sqHi / f64ValRat twoRhoLo :=
        r_div_le hsqGe h2rPos
      exact r_tr h1 (r_tr h2 (r_tr h3 hrGe))⟩
    clear hJ2
    fguard => _ hbNF
    rotate_left 1
    · exact False.elim (not_iv_is_finite_false hbF hbNF)
    have hb0 : 0 ≤ f64ValRat b := r_tr ha0 hab
    have hrbAbs : (f64ValRat rhoJ * f64ValRat b).abs ≤ pow2Z 950 := by
      rw [r_abs_of_nn (r_mn hrho0 hb0)]
      exact p2_mul_le hrho0 hb0 (r_tr hrhoM hMρBd) (r_tr hbM hMβBd) rfl
    fsteps_straight
    refine head_wp_call (vs := (rhoJ, b, ())) rfl
      (hMulHi (rhoJ, b, ()) mem _ X ⟨hrhoF, hbF, hrbAbs, fun rbHi hrbF hrbGe hrbLe => ?_⟩)
    fguard => _ hrbNF
    rotate_left 1
    · exact False.elim (not_iv_is_finite_false hrbF hrbNF)
    fguard => hbarGeRb hbarLtRb
    · have hrbLeBar : f64ValRat rbHi ≤ f64ValRat barC := (fcmpLeaf_eq_rat_ge hbarF hrbF).mp hbarGeRb
      have hEp := halfConj_endpoint_ub hMc0 hMcBd hbarBd hMβ0 hMβBd hb0 hbM hMρ0 hMρBd hrho0 hrhoM
      fsteps_straight
      refine head_wp_call (vs := (barC, b, ())) rfl
        (hMulHi (barC, b, ()) mem _ X ⟨hbarF, hbF, hEp.1, fun linHi hlinF hlinGe hlinLe => ?_⟩)
      fsteps_straight
      refine head_wp_call (vs := (b, b, ())) rfl
        (hMulLo (b, b, ()) mem _ X ⟨hbF, hbF, hEp.2.1, fun bbLo hbbF hbbGe hbbLe => ?_⟩)
      obtain ⟨hrbb950, hStepRbb⟩ := hEp.2.2 linHi hlinGe hlinLe bbLo hbbGe hbbLe
      fsteps_straight
      refine head_wp_call (vs := (rhoJ, bbLo, ())) rfl
        (hMulLo (rhoJ, bbLo, ()) mem _ X ⟨hrhoF, hbbF, hrbb950,
          fun rbbLo hrbbF hrbbGe hrbbLe => ?_⟩)
      obtain ⟨hq950, hStepQ⟩ := hStepRbb rbbLo hrbbGe hrbbLe
      fsteps_straight
      refine head_wp_call (vs := (0x3FE0000000000000#64, rbbLo, ())) rfl
        (hMulLo (0x3FE0000000000000#64, rbbLo, ()) mem _ X ⟨f64IsFinite_half, hrbbF,
          by rw [f64ValRat_half]; exact hq950, fun qLo hqF hqGe hqLe => ?_⟩)
      rw [f64ValRat_half] at hqGe hqLe
      obtain ⟨hsub950, hStepR⟩ := hStepQ qLo hqGe hqLe
      fsteps_straight
      refine head_wp_call (vs := (linHi, qLo, ())) rfl
        (hSubHi (linHi, qLo, ()) mem _ X ⟨hlinF, hqF, hsub950, fun r hrF hrGe hrLe => ?_⟩)
      have hrUb := hStepR r hrGe hrLe
      fsteps_straight
      refine hQp.2 r ⟨hrF, fun x hax hxb => ?_, ?_⟩
      · have h1 := halfConj_fenchel_ineq_hi (c := f64ValRat barC) (bar_c := f64ValRat barC)
          hrho0 Rat.le_refl (r_tr ha0 hax) hxb (r_tr hrbGe hrbLeBar)
        have hqBd : f64ValRat qLo ≤ (f64ValRat rhoJ / 2) * ratSq (f64ValRat b) := by
          have hA := r_tr hqLe (r_ml (r_tr hrbbLe (r_ml hbbLe hrho0)) (r_qnn 1 2 rfl))
          rwa [show (1 / 2 : Rat) * (f64ValRat rhoJ * (f64ValRat b * f64ValRat b)) =
            (f64ValRat rhoJ / 2) * ratSq (f64ValRat b) by
              unfold ratSq; rw [← r_half_mul_eq (f64ValRat rhoJ)]; ac_rfl] at hA
        exact r_tr h1 (r_tr (r_sub_le_sub hlinGe hqBd) hrGe)
      · rw [halfConjExact_eq_hi hrhoPos hab (r_tr hrbGe hrbLeBar)]; exact hrUb
    · fsteps_straight
      have hlt : f64ValRat barC < f64ValRat rbHi := by
        by_cases h : f64ValRat barC < f64ValRat rbHi
        · exact h
        · exfalso; have h1 := (fcmpLeaf_eq_rat_ge hbarF hrbF).mpr (r_le_of_not_lt h)
          rw [h1] at hbarLtRb; cases hbarLtRb
      exact hJquad.2 ⟨rbHi, hrbGe, hrbLe, hlt⟩⟩
  clear hJ
  fguard => _ hraNF
  rotate_left 1
  · exact False.elim (not_iv_is_finite_false hraF hraNF)
  fguard => hbarLeRa0 hbarGtRa0
  · have hbarLeRa : f64ValRat barC ≤ f64ValRat raLo := (fcmpLeaf_eq_rat_le hbarF hraF).mp hbarLeRa0
    fguard => haEq0 _
    · fsteps_straight
      have ha0' : f64ValRat a = 0 := (fcmpLeaf_eq_zero_iff haF).mp haEq0
      refine hQp.2 0#64 ⟨f64IsFinite_zero, fun x hax _ => ?_, ?_⟩
      · have h1 := halfConj_fenchel_ineq_lo (c := f64ValRat barC) (bar_c := f64ValRat barC)
          (a := 0) (x := x) hrho0 Rat.le_refl Rat.le_refl (ha0' ▸ hax)
          (by have := r_tr hbarLeRa hraLe; rwa [ha0'] at this)
        rw [f64ValRat_zero]
        rwa [show f64ValRat barC * 0 - f64ValRat rhoJ / 2 * ratSq 0 = 0 by
          unfold ratSq; rw [Rat.mul_zero, Rat.mul_zero, Rat.mul_zero, Rat.sub_eq_add_neg,
            Rat.neg_zero, Rat.add_zero]] at h1
      · rw [f64ValRat_zero, halfConjExact_eq_lo hrhoPos hab (r_tr hbarLeRa hraLe), ha0',
          show ratSq (0 : Rat) = 0 by unfold ratSq; exact Rat.mul_zero 0,
          Rat.mul_zero, Rat.mul_zero, Rat.sub_eq_add_neg, Rat.neg_zero, Rat.add_zero, Rat.zero_add]
        exact herrNN
    · have hEp := halfConj_endpoint_ub hMc0 hMcBd hbarBd hMβ0 hMβBd ha0 (r_tr hab hbM) hMρ0 hMρBd
        hrho0 hrhoM
      fsteps_straight
      refine head_wp_call (vs := (barC, a, ())) rfl
        (hMulHi (barC, a, ()) mem _ X ⟨hbarF, haF, hEp.1, fun linHi hlinF hlinGe hlinLe => ?_⟩)
      fsteps_straight
      refine head_wp_call (vs := (a, a, ())) rfl
        (hMulLo (a, a, ()) mem _ X ⟨haF, haF, hEp.2.1, fun aaLo haaF haaGe haaLe => ?_⟩)
      obtain ⟨hraa950, hStepRaa⟩ := hEp.2.2 linHi hlinGe hlinLe aaLo haaGe haaLe
      fsteps_straight
      refine head_wp_call (vs := (rhoJ, aaLo, ())) rfl
        (hMulLo (rhoJ, aaLo, ()) mem _ X ⟨hrhoF, haaF, hraa950,
          fun raaLo hraaF hraaGe hraaLe => ?_⟩)
      obtain ⟨hq950, hStepQ⟩ := hStepRaa raaLo hraaGe hraaLe
      fsteps_straight
      refine head_wp_call (vs := (0x3FE0000000000000#64, raaLo, ())) rfl
        (hMulLo (0x3FE0000000000000#64, raaLo, ()) mem _ X ⟨f64IsFinite_half, hraaF,
          by rw [f64ValRat_half]; exact hq950, fun qLo hqF hqGe hqLe => ?_⟩)
      rw [f64ValRat_half] at hqGe hqLe
      obtain ⟨hsub950, hStepR⟩ := hStepQ qLo hqGe hqLe
      fsteps_straight
      refine head_wp_call (vs := (linHi, qLo, ())) rfl
        (hSubHi (linHi, qLo, ()) mem _ X ⟨hlinF, hqF, hsub950, fun r hrF hrGe hrLe => ?_⟩)
      have hrUb := hStepR r hrGe hrLe
      fsteps_straight
      refine hQp.2 r ⟨hrF, fun x hax _ => ?_, ?_⟩
      · have h1 := halfConj_fenchel_ineq_lo hrho0 Rat.le_refl ha0 hax (r_tr hbarLeRa hraLe)
        have hqBd : f64ValRat qLo ≤ (f64ValRat rhoJ / 2) * ratSq (f64ValRat a) := by
          have hA := r_tr hqLe (r_ml (r_tr hraaLe (r_ml haaLe hrho0)) (r_qnn 1 2 rfl))
          rwa [show (1 / 2 : Rat) * (f64ValRat rhoJ * (f64ValRat a * f64ValRat a)) =
            (f64ValRat rhoJ / 2) * ratSq (f64ValRat a) by
              unfold ratSq; rw [← r_half_mul_eq (f64ValRat rhoJ)]; ac_rfl] at hA
        exact r_tr h1 (r_tr (r_sub_le_sub hlinGe hqBd) hrGe)
      · rw [halfConjExact_eq_lo hrhoPos hab (r_tr hbarLeRa hraLe)]; exact hrUb
  · fsteps_straight
    have hgt : f64ValRat raLo < f64ValRat barC := by
      by_cases h : f64ValRat raLo < f64ValRat barC
      · exact h
      · exfalso; have h1 := (fcmpLeaf_eq_rat_le hbarF hraF).mpr (r_le_of_not_lt h)
        rw [h1] at hbarGtRa0; cases hbarGtRa0
    exact hAfterLeft.2 hgt

/-! ## 3. `bwen_coord_conj_hi_p_comp_wp` -/

private theorem regime_M_dual_v_le_644 {n p : Nat} {B : BwenProblem n p} (R : BwenBoxRegime B) :
    R.M_dual_v ≤ pow2Z 644 ∧ R.δ_dual_v ≤ pow2Z 616 := by
  have hnM := R.hDims.2.1; have hpM := R.hDims.2.2.2
  have hn20 : (n : Rat) ≤ pow2Z ((20 : Nat) : Int) := by
    rw [pow2Z_ofNat_eq 20]; exact Rat.natCast_le_natCast.mpr hnM
  have hp20 : (p : Rat) ≤ pow2Z ((20 : Nat) : Int) := by
    rw [pow2Z_ofNat_eq 20]; exact Rat.natCast_le_natCast.mpr hpM
  have hMr421 : R.M_r ≤ pow2Z 421 := by
    unfold BwenBoxRegime.M_r
    have hXB : R.M_X * R.M_β ≤ pow2Z 400 :=
      p2_mul_le R.hMX R.hMβ R.hNoOverflow.1 R.hNoOverflow.2.2.1 rfl
    have hpXB : (p : Rat) * (R.M_X * R.M_β) ≤ pow2Z 420 :=
      p2_mul_le r_nn (r_mn R.hMX R.hMβ) hp20 hXB rfl
    rw [Rat.mul_assoc (p : Rat)]
    exact p2_sum_le (k := 420) R.hNoOverflow.2.1 hpXB rfl rfl rfl
  have hMrHat422 : R.M_rHat ≤ pow2Z 422 := by
    unfold BwenBoxRegime.M_rHat BwenBoxRegime.δ_rMax
    have hpu : 12 * (p : Rat) * u64 ≤ 1 / 2 := by
      have hp1 : (p : Rat) * u64 ≤ pow2Z (-33) :=
        p2_mul_le r_nn r_u64_nn hp20 u64_le_pow2Z_z rfl
      rw [Rat.mul_assoc 12]
      exact r_tr (r_ml hp1 (r_n0 12))
        (r_tr (p2_nat_mul_le 12 4 (-33) (-29) rfl rfl) (p2_le_frac (-29) 12 1 2 rfl rfl))
    have hpe : 6 * (p : Rat) * eta64 ≤ pow2Z 420 := by
      have hp1 : (p : Rat) * eta64 ≤ pow2Z (-1055) :=
        p2_mul_le r_nn r_eta_nn hp20 eta64_le_pow2Z_z rfl
      rw [Rat.mul_assoc 6]
      exact r_tr (r_ml hp1 (r_n0 6)) (p2_nat_mul_le 6 3 (-1055) 420 rfl rfl)
    have hδ : 12 * (p : Rat) * u64 * R.M_r + 6 * (p : Rat) * eta64 ≤ pow2Z 421 := by
      have h1 : 12 * (p : Rat) * u64 * R.M_r ≤ pow2Z 420 := by
        have hA := r_mr hpu R.M_r_nonneg
        have hB := r_ml hMr421 (r_qnn 1 2 rfl)
        have hC : (1 / 2 : Rat) * pow2Z 421 = pow2Z 420 := by
          rw [show (421 : Int) = 420 + 1 from rfl, pow2Z_add_one, ← Rat.mul_assoc,
            r_qmul_n 1 2 2 1 rfl, Rat.one_mul]
        exact r_tr (r_tr hA hB) (r_le_of_eq hC)
      exact p2_sum1 420 h1 hpe rfl rfl
    exact p2_sum1 421 hMr421 hδ rfl rfl
  have hMdv : R.M_dual_v ≤ pow2Z 642 := by
    unfold BwenBoxRegime.M_dual_v
    exact p2_mul_le (r_mn r_nn R.hMX) R.M_rHat_nonneg
      (p2_mul_le (c := 220) r_nn R.hMX hn20 R.hNoOverflow.1 rfl) hMrHat422 rfl
  have hδdv : R.δ_dual_v ≤ pow2Z 616 := by
    unfold BwenBoxRegime.δ_dual_v
    have hnu : 64 * (n : Rat) * u64 ≤ pow2Z (-27) := by
      rw [Rat.mul_assoc 64]
      exact r_tr (r_ml (p2_mul_le (c := -33) r_nn r_u64_nn hn20 u64_le_pow2Z_z rfl) (r_n0 64))
        (p2_nat_mul_le 64 6 (-33) (-27) rfl rfl)
    have h1 : 64 * (n : Rat) * (n : Rat) * u64 * R.M_X * R.M_rHat ≤ pow2Z 615 := by
      rw [show 64 * (n : Rat) * (n : Rat) * u64 * R.M_X * R.M_rHat =
        (64 * (n : Rat) * u64) * R.M_dual_v by unfold BwenBoxRegime.M_dual_v; ac_rfl]
      exact p2_mul_le (r_mn (r_mn (r_n0 64) r_nn) r_u64_nn) R.M_dual_v_nonneg hnu hMdv rfl
    have h2 : 128 * (n : Rat) * (n : Rat) * u64 * (R.M_X + R.M_rHat + 1) * pow2Z (-537) ≤
        pow2Z 610 := by
      have hnn : (n : Rat) * (n : Rat) ≤ pow2Z 40 := p2_mul_le r_nn r_nn hn20 hn20 rfl
      have hsum : R.M_X + R.M_rHat + 1 ≤ pow2Z 424 :=
        p2_sum_le (k := 423) (p2_sum1 422 R.hNoOverflow.1 hMrHat422 rfl rfl)
          (p2_one_le (b := 423) rfl) rfl rfl rfl
      have hcoeff : 128 * u64 * pow2Z (-537) ≤ pow2Z (-583) := by
        rw [Rat.mul_assoc 128]
        exact r_tr (r_ml (p2_mul_le (c := -590) r_u64_nn (Rat.le_of_lt (pow2Z_pos (-537)))
          u64_le_pow2Z_z Rat.le_refl rfl) (r_n0 128)) (p2_nat_mul_le 128 7 (-590) (-583) rfl rfl)
      rw [show 128 * (n : Rat) * (n : Rat) * u64 * (R.M_X + R.M_rHat + 1) * pow2Z (-537) =
        ((n : Rat) * (n : Rat) * (R.M_X + R.M_rHat + 1)) * (128 * u64 * pow2Z (-537)) by ac_rfl]
      exact p2_mul_le (r_mn (r_mn r_nn r_nn) (r_an (r_an R.hMX R.M_rHat_nonneg) r_nn))
        (r_mn (r_mn (r_n0 128) r_u64_nn) (Rat.le_of_lt (pow2Z_pos (-537))))
        (p2_mul_le (c := 464) (r_mn r_nn r_nn)
          (r_an (r_an R.hMX R.M_rHat_nonneg) r_nn) hnn hsum rfl)
        hcoeff rfl
    have h3 : 64 * (n : Rat) * eta64 ≤ pow2Z 610 := by
      rw [Rat.mul_assoc 64]
      exact r_tr (r_ml (p2_mul_le (c := -1055) r_nn r_eta_nn hn20 eta64_le_pow2Z_z rfl) (r_n0 64))
        (p2_nat_mul_le 64 6 (-1055) 610 rfl rfl)
    have hSum := p2_sum_le (k := 615) (c := 616) (p2_sum1 610 h2 h3 rfl rfl) h1 rfl rfl rfl
    rwa [show 128 * (n : Rat) * (n : Rat) * u64 * (R.M_X + R.M_rHat + 1) * pow2Z (-537) +
        64 * (n : Rat) * eta64 + 64 * (n : Rat) * (n : Rat) * u64 * R.M_X * R.M_rHat =
      64 * (n : Rat) * (n : Rat) * u64 * R.M_X * R.M_rHat +
        128 * (n : Rat) * (n : Rat) * u64 * (R.M_X + R.M_rHat + 1) * pow2Z (-537) +
        64 * (n : Rat) * eta64 by ac_rfl] at hSum
  exact ⟨r_tr hMdv (p2_le rfl), hδdv⟩

private theorem coordConj_half_to_conjCoord_pos {n p : Nat} {B : BwenProblem n p}
    (j : Fin p) (v aPos : Rat)
    (haPos : aPos = if 0 < B.lo j then B.lo j else 0) (hhiNN : 0 ≤ B.hi j) :
    0 ≤ aPos ∧ aPos ≤ B.hi j ∧
    halfConjExact (v - B.lamPos j) (B.rho j) aPos (B.hi j) ≤ B.conjCoord j v := by
  have hloLeHi := B.hbox j
  have ha0 : 0 ≤ aPos := by
    rw [haPos]; by_cases h : 0 < B.lo j
    · rw [ite_eq_left h]; exact Rat.le_of_lt h
    · rw [ite_eq_right h]; exact Rat.le_refl
  have hab : aPos ≤ B.hi j := by
    rw [haPos]; by_cases h : 0 < B.lo j
    · rw [ite_eq_left h]; exact hloLeHi
    · rw [ite_eq_right h]; exact hhiNN
  refine ⟨ha0, hab, ?_⟩
  obtain ⟨x, hax, hxb, hxEq⟩ := halfConjExact_attained_nn (c := v - B.lamPos j) (B.hrho j) hab
  have hloX : B.lo j ≤ x := by
    rw [haPos] at hax; by_cases h : 0 < B.lo j
    · rw [ite_eq_left h] at hax; exact hax
    · rw [ite_eq_right h] at hax; exact r_tr (r_le_of_not_lt h) hax
  have hf := B.penCoord_fenchel_ineq j v ⟨hloX, hxb⟩
  have hx0 : 0 ≤ x := r_tr ha0 hax
  have hpen : B.penCoord j x = B.lamPos j * x + (B.rho j / 2) * ratSq x := by
    unfold BwenProblem.penCoord ratPosPart ratNegPart
    by_cases hz : x ≤ 0
    · have hxEq0 : x = 0 := Rat.le_antisymm hz hx0
      rw [hxEq0, ite_eq_left Rat.le_refl, ite_eq_left Rat.le_refl, Rat.neg_zero]
      unfold ratSq; rw [Rat.mul_zero, Rat.mul_zero, Rat.mul_zero, Rat.mul_zero, Rat.add_zero,
        Rat.add_zero]
    · rw [ite_eq_left hx0, ite_eq_right hz, Rat.mul_zero, Rat.add_zero]
  rw [hxEq]; rw [hpen] at hf
  have h1 := r_sub_le_iff.mpr (by rw [Rat.add_comm]; exact hf)
  rwa [show v * x - (B.lamPos j * x + (B.rho j / 2) * ratSq x) =
    (v - B.lamPos j) * x - (B.rho j / 2) * ratSq x by
      rw [r_sub_mul, Rat.sub_eq_add_neg (v * x), Rat.sub_eq_add_neg (v * x),
        Rat.sub_eq_add_neg (v * x + _), Rat.neg_add]; ac_rfl] at h1

private theorem coordConj_half_to_conjCoord_neg {n p : Nat} {B : BwenProblem n p}
    (j : Fin p) (v aNeg : Rat)
    (haNeg : aNeg = if B.hi j < 0 then -B.hi j else 0) (hloNP : B.lo j ≤ 0) :
    0 ≤ aNeg ∧ aNeg ≤ -B.lo j ∧
    halfConjExact (-v - B.lamNeg j) (B.rho j) aNeg (-B.lo j) ≤ B.conjCoord j v := by
  have hloLeHi := B.hbox j
  have ha0 : 0 ≤ aNeg := by
    rw [haNeg]; by_cases h : B.hi j < 0
    · rw [ite_eq_left h]
      have := r_neg_le_neg (Rat.le_of_lt h); rwa [Rat.neg_zero] at this
    · rw [ite_eq_right h]; exact Rat.le_refl
  have hab : aNeg ≤ -B.lo j := by
    rw [haNeg]; by_cases h : B.hi j < 0
    · rw [ite_eq_left h]; exact r_neg_le_neg hloLeHi
    · rw [ite_eq_right h]
      have := r_neg_le_neg hloNP; rwa [Rat.neg_zero] at this
  refine ⟨ha0, hab, ?_⟩
  obtain ⟨y, hay, hyb, hyEq⟩ := halfConjExact_attained_nn (c := -v - B.lamNeg j) (B.hrho j) hab
  have hhiY : -y ≤ B.hi j := by
    rw [haNeg] at hay; by_cases h : B.hi j < 0
    · rw [ite_eq_left h] at hay
      have := r_neg_le_neg hay; rwa [Rat.neg_neg] at this
    · rw [ite_eq_right h] at hay
      have h1 := r_neg_le_neg hay; rw [Rat.neg_zero] at h1
      exact r_tr h1 (r_le_of_not_lt h)
  have hloY : B.lo j ≤ -y := by
    have := r_neg_le_neg hyb; rwa [Rat.neg_neg] at this
  have hf := B.penCoord_fenchel_ineq j v ⟨hloY, hhiY⟩
  have hy0 : 0 ≤ y := r_tr ha0 hay
  have hpen : B.penCoord j (-y) = B.lamNeg j * y + (B.rho j / 2) * ratSq y := by
    unfold BwenProblem.penCoord ratPosPart ratNegPart
    have hsq : ratSq (-y) = ratSq y := by unfold ratSq; rw [Rat.neg_mul, Rat.mul_neg, Rat.neg_neg]
    have hny : -y ≤ 0 := by have := r_neg_le_neg hy0; rwa [Rat.neg_zero] at this
    by_cases hz : 0 ≤ -y
    · have hyz : y = 0 := by
        have := Rat.le_antisymm hny hz
        have h2 := congrArg (-·) this; rwa [Rat.neg_neg, Rat.neg_zero] at h2
      rw [hyz, Rat.neg_zero, ite_eq_left Rat.le_refl, ite_eq_left Rat.le_refl, Rat.neg_zero]
      unfold ratSq; rw [Rat.mul_zero, Rat.mul_zero, Rat.mul_zero, Rat.mul_zero, Rat.add_zero,
        Rat.add_zero]
    · rw [ite_eq_right hz, ite_eq_left hny, Rat.neg_neg, Rat.mul_zero, Rat.zero_add, hsq]
  rw [hyEq]; rw [hpen] at hf
  have h1 := r_sub_le_iff.mpr (by rw [Rat.add_comm]; exact hf)
  rwa [show v * -y - (B.lamNeg j * y + (B.rho j / 2) * ratSq y) =
    (-v - B.lamNeg j) * y - (B.rho j / 2) * ratSq y by
      rw [r_sub_mul, Rat.mul_neg, Rat.neg_mul, Rat.sub_eq_add_neg (-(v * y)),
        Rat.sub_eq_add_neg (-(v * y)),
        Rat.sub_eq_add_neg (-(v * y) + _), Rat.neg_add]; ac_rfl] at h1

@[expose] public def coordConjDeltaGen (M_β M_lam M_ρ M_v δ_v : Rat) : Rat :=
  4 * M_β * δ_v +
  128 * u64 * (M_β * (M_v + M_lam) + M_ρ * ratSq M_β) +
  128 * (M_β + M_ρ + 1) * eta64 + 128 * pow2Z (-870)

@[expose] public def bwenCoordConjHiPGenCompSpec : Spec [i64, i64, f64, f64] [f64] :=
  fun (probPtr, j, vLo, vHi, ()) m Q _ =>
    ∃ (ps : BwenProbStruct) (pb : ProbBufs) (P : UnifiedProb)
      (loVal hiVal : RVec P.p)
      (hlo : ∀ c, P.lo c = some (loVal c)) (hhi : ∀ c, P.hi c = some (hiVal c))
      (hcurv : ∀ c : Fin P.p, 0 < finSum (fun i => ratSq (P.X i c)) + P.rho c)
      (Reg : BwenBoxRegime (P.toBwenProblem loVal hiVal hlo hhi hcurv))
      (hj : j.toNat < P.p) (v M_v δ_v : Rat) (Rm : Mem 64 → Prop),
      (ProbMem probPtr ps pb ⋆ Rm) m ∧
      ValidatedProb ps pb P ∧ Reg.RhoWellSeparated ∧
      0 ≤ M_v ∧ M_v ≤ pow2Z 644 ∧ 0 ≤ δ_v ∧ δ_v ≤ pow2Z 616 ∧
      f64IsFinite vLo = true ∧ f64IsFinite vHi = true ∧
      v.abs ≤ M_v ∧
      f64ValRat vLo ≤ v ∧ v ≤ f64ValRat vHi ∧
      f64ValRat vHi - f64ValRat vLo ≤ 2 * δ_v ∧
      let B := P.toBwenProblem loVal hiVal hlo hhi hcurv
      ∀ r : BitVec 64,
        f64IsFinite r = true →
        (∀ v' z : Rat, f64ValRat vLo ≤ v' → v' ≤ f64ValRat vHi →
          loSat (P.lo ⟨j.toNat, hj⟩) z → hiSat (P.hi ⟨j.toNat, hj⟩) z →
          v' * z ≤ P.penCoord ⟨j.toNat, hj⟩ z + f64ValRat r) →
        B.conjCoord ⟨j.toNat, hj⟩ v ≤ f64ValRat r →
        f64ValRat r ≤ B.conjCoord ⟨j.toNat, hj⟩ v +
          coordConjDeltaGen Reg.M_β Reg.M_lam Reg.M_ρ M_v δ_v →
        Q (r, ()) m

private theorem coordConj_sub_to_δ_conj_gen {n p : Nat} {B : BwenProblem n p} (R : BwenBoxRegime B)
    {v vBound lam a b M_v δ_v : Rat} {vBit lamBit : BitVec 64}
    (hMv0 : 0 ≤ M_v) (hδv0 : 0 ≤ δ_v)
    (hvAbs : v.abs ≤ M_v)
    (hvGe : v ≤ f64ValRat vBit) (hvLe : f64ValRat vBit ≤ v + 2 * δ_v)
    (hlam0 : 0 ≤ f64ValRat lamBit) (hlamM : f64ValRat lamBit ≤ R.M_lam)
    (hlamEq : f64ValRat lamBit = lam)
    (hMv644 : M_v ≤ pow2Z 644) (hδv616 : δ_v ≤ pow2Z 616)
    (ha0 : 0 ≤ a) (hab : a ≤ b) (hbM : b ≤ R.M_β) (hρ0 : 0 ≤ vBound) :
    let M_c := (5 / 4) * (M_v + R.M_lam) + 3 * δ_v + 4 * eta64
    (f64ValRat vBit - f64ValRat lamBit).abs ≤ pow2Z 950 ∧
    0 ≤ M_c ∧ M_c ≤ pow2Z 650 ∧
    ∀ barC : BitVec 64,
      f64ValRat vBit - f64ValRat lamBit ≤ f64ValRat barC →
      f64ValRat barC ≤ f64ValRat vBit - f64ValRat lamBit +
        4 * u64 * (f64ValRat vBit - f64ValRat lamBit).abs + 4 * eta64 →
      (f64ValRat barC).abs ≤ M_c ∧
      ∀ r : BitVec 64,
        f64ValRat r ≤ halfConjExact (f64ValRat barC) vBound a b +
          64 * u64 * (R.M_β * M_c + R.M_ρ * ratSq R.M_β) +
          64 * (R.M_β + R.M_ρ + 1) * eta64 + 64 * pow2Z (-870) →
        f64ValRat r ≤ halfConjExact (v - lam) vBound a b +
          coordConjDeltaGen R.M_β R.M_lam R.M_ρ M_v δ_v := by
  intro M_c
  have hMlam0 := R.hMlam; have hMβ0 := R.hMβ; have hMρ0 := R.hMρ
  have hvlAbs : (f64ValRat vBit - f64ValRat lamBit).abs ≤ M_v + 2 * δ_v + R.M_lam := by
    have ⟨hvL, hvH⟩ := rat_abs_le_iff.mp hvAbs
    rw [rat_abs_le_iff]; refine ⟨?_, ?_⟩
    · rw [Rat.neg_add, Rat.neg_add]
      have h1 := r_sub_le_sub (r_tr hvL hvGe) hlamM
      rw [Rat.sub_eq_add_neg (-M_v)] at h1
      refine r_tr ?_ h1
      have h2 := r_ar (c := -R.M_lam) (r_al (c := -M_v) (by
        have := r_neg_le_neg (r_mn (r_n0 2) hδv0); rwa [Rat.neg_zero] at this))
      rwa [Rat.add_zero] at h2
    · have h1 := r_sub_le_sub (r_tr hvLe (r_ar hvH)) hlam0
      rw [Rat.sub_eq_add_neg _ 0, Rat.neg_zero, Rat.add_zero] at h1
      exact r_tr h1 (r_le_add_r hMlam0)
  have hMcNN : 0 ≤ M_c :=
    r_an (r_an (r_mn (r_qnn 5 4 rfl) (r_an hMv0 hMlam0)) (r_mn (r_n0 3) hδv0))
      (r_mn (r_n0 4) r_eta_nn)
  have hMc650 : M_c ≤ pow2Z 650 := by
    dsimp only [M_c]
    have hA : (5 / 4) * (M_v + R.M_lam) ≤ pow2Z 646 :=
      r_tr (r_mr (r_qle_n 5 4 2 rfl) (r_an hMv0 hMlam0))
        (r_tr (r_ml (p2_sum1 644 hMv644 R.hNoOverflow.2.2.2.1 rfl rfl) (r_n0 2))
          (p2_nat_mul_le 2 1 645 646 rfl rfl))
    have hB : 3 * δ_v + 4 * eta64 ≤ pow2Z 646 :=
      p2_sum_le (k := 645) (r_tr (r_ml hδv616 (r_n0 3)) (p2_nat_mul_le 3 2 616 645 rfl rfl))
        (p2_nat_mul_le 4 2 (-1075) 645 rfl rfl) rfl rfl rfl
    rw [Rat.add_assoc ((5 / 4) * (M_v + R.M_lam))]
    exact p2_sum_le (k := 646) hA hB rfl rfl rfl
  have h950 : (f64ValRat vBit - f64ValRat lamBit).abs ≤ pow2Z 950 := by
    have hle : M_v + 2 * δ_v + R.M_lam ≤ M_c := by
      dsimp only [M_c]
      rw [show M_v + 2 * δ_v + R.M_lam = 1 * (M_v + R.M_lam) + 2 * δ_v by
        rw [Rat.one_mul]; ac_rfl]
      exact r_tr (r_add_le (r_mr (r_qle 4 4 5 4 rfl |> fun h => by rwa [r_qeq_n 4 4 1 rfl] at h)
        (r_an hMv0 hMlam0)) (r_mr (r_nle 2 3 rfl) hδv0)) (r_le_add_r (r_mn (r_n0 4) r_eta_nn))
    exact r_tr (r_tr hvlAbs hle) (r_tr hMc650 (p2_le rfl))
  refine ⟨h950, hMcNN, hMc650, fun barC hbarGe hbarLe => ?_⟩
  have hbarAbs : (f64ValRat barC).abs ≤ M_c := by
    have hA := r_round_abs_le (r_tr (r_sub_le_sub (r_sub_le_sub Rat.le_refl
      (r_mn (r_mn (r_n0 4) r_u64_nn) (rat_abs_nonneg _)) |> fun h =>
        by rwa [Rat.sub_eq_add_neg _ 0, Rat.neg_zero, Rat.add_zero] at h)
      (r_mn (r_n0 4) r_eta_nn) |> fun h =>
        by rwa [Rat.sub_eq_add_neg _ 0, Rat.neg_zero, Rat.add_zero] at h) hbarGe) hbarLe
    have hB := r_tr hA (r_ar (r_ml hvlAbs (r_qnn 9 8 rfl)))
    dsimp only [M_c]
    refine r_tr hB (r_ar ?_)
    rw [show M_v + 2 * δ_v + R.M_lam = (M_v + R.M_lam) + 2 * δ_v by ac_rfl,
      Rat.mul_add (9 / 8 : Rat)]
    refine r_add_le (r_mr (r_qle 9 8 5 4 rfl) (r_an hMv0 hMlam0)) ?_
    rw [show (9 / 8 : Rat) * (2 * δ_v) = (9 / 8 * 2) * δ_v by ac_rfl]
    exact r_mr (by rw [r_div_mul, r_nmul 9 2 18 rfl]; exact r_qle_n 18 8 3 rfl) hδv0
  refine ⟨hbarAbs, fun r hrUb => ?_⟩
  have hLip := halfConjExact_lipschitz hρ0 ha0 hab hbM (c1 := v - lam) (c2 := f64ValRat barC)
    (by rw [← hlamEq]; exact r_tr (r_sub_le_sub hvGe Rat.le_refl) hbarGe)
  have hbarDiff : f64ValRat barC - (v - lam) ≤
      2 * δ_v + 4 * u64 * (M_v + 2 * δ_v + R.M_lam) + 4 * eta64 := by
    have hm := r_ml hvlAbs (r_mn (r_n0 4) r_u64_nn)
    rw [← hlamEq]
    have h1 := r_sub_le_sub (r_tr hbarLe (r_ar (r_al hm)))
      (Rat.le_refl (a := v - f64ValRat lamBit))
    refine r_tr h1 ?_
    rw [show f64ValRat vBit - f64ValRat lamBit + 4 * u64 * (M_v + 2 * δ_v + R.M_lam) + 4 * eta64 -
        (v - f64ValRat lamBit) =
      (f64ValRat vBit - v) + 4 * u64 * (M_v + 2 * δ_v + R.M_lam) + 4 * eta64 by
        rw [Rat.sub_eq_add_neg (f64ValRat vBit), Rat.sub_eq_add_neg v,
          Rat.sub_eq_add_neg (_ + _), Rat.neg_add, Rat.neg_neg, Rat.sub_eq_add_neg (f64ValRat vBit),
          show f64ValRat vBit + -f64ValRat lamBit + 4 * u64 * (M_v + 2 * δ_v + R.M_lam) +
              4 * eta64 + (-v + f64ValRat lamBit) =
            f64ValRat vBit + -v + 4 * u64 * (M_v + 2 * δ_v + R.M_lam) + 4 * eta64 +
              (-f64ValRat lamBit + f64ValRat lamBit) by ac_rfl,
          Rat.neg_add_cancel, Rat.add_zero]]
    exact r_ar (r_ar (r_sub_le_iff.mpr (by rw [Rat.add_comm]; exact hvLe)))
  have hmLip := r_ml hbarDiff hMβ0
  have h256u : 256 * u64 ≤ 1 := r_tr (r_u64_le_frac 256 8 1 1 rfl rfl rfl) (r_qle_n 1 1 1 rfl)
  have h200u : 200 * u64 ≤ 1 := r_tr (r_mr (r_nle 200 256 rfl) r_u64_nn) h256u
  have hDist : R.M_β * (2 * δ_v + 4 * u64 * (M_v + 2 * δ_v + R.M_lam) + 4 * eta64) =
      2 * R.M_β * δ_v + 4 * u64 * (R.M_β * (M_v + R.M_lam)) +
      (8 * u64) * (R.M_β * δ_v) + 4 * R.M_β * eta64 := by
    rw [show M_v + 2 * δ_v + R.M_lam = (M_v + R.M_lam) + 2 * δ_v by ac_rfl,
      Rat.mul_add (4 * u64), Rat.mul_add R.M_β, Rat.mul_add R.M_β, Rat.mul_add R.M_β,
      show R.M_β * (4 * u64 * (2 * δ_v)) = ((4 * 2) * u64) * (R.M_β * δ_v) by ac_rfl,
      r_nmul 4 2 8 rfl]; ac_rfl
  have hDist2 : 64 * u64 * (R.M_β * M_c) =
      80 * u64 * (R.M_β * (M_v + R.M_lam)) +
      (192 * u64) * (R.M_β * δ_v) + (256 * u64) * (R.M_β * eta64) := by
    dsimp only [M_c]
    rw [Rat.mul_add R.M_β, Rat.mul_add R.M_β, Rat.mul_add (64 * u64), Rat.mul_add (64 * u64),
      show 64 * u64 * (R.M_β * ((5 / 4) * (M_v + R.M_lam))) =
        ((5 / 4 * 64) * u64) * (R.M_β * (M_v + R.M_lam)) by ac_rfl, r_qmul_n 5 4 64 80 rfl,
      show 64 * u64 * (R.M_β * (3 * δ_v)) = ((64 * 3) * u64) * (R.M_β * δ_v) by ac_rfl,
      r_nmul 64 3 192 rfl,
      show 64 * u64 * (R.M_β * (4 * eta64)) = ((64 * 4) * u64) * (R.M_β * eta64) by ac_rfl,
      r_nmul 64 4 256 rfl]
  rw [hDist] at hmLip
  rw [Rat.mul_add (64 * u64), hDist2] at hrUb
  have h1 := r_tr hrUb (r_ar (c := 64 * pow2Z (-870)) (r_ar (c := 64 * (R.M_β + R.M_ρ + 1) * eta64)
    (r_ar (c := 80 * u64 * (R.M_β * (M_v + R.M_lam)) + 192 * u64 * (R.M_β * δ_v) +
      256 * u64 * (R.M_β * eta64) + 64 * u64 * (R.M_ρ * ratSq R.M_β))
      (r_tr hLip (r_al hmLip)))))
  unfold coordConjDeltaGen
  refine r_tr h1 ?_
  rw [show halfConjExact (v - lam) vBound a b +
        (2 * R.M_β * δ_v + 4 * u64 * (R.M_β * (M_v + R.M_lam)) +
          8 * u64 * (R.M_β * δ_v) + 4 * R.M_β * eta64) +
        (80 * u64 * (R.M_β * (M_v + R.M_lam)) + 192 * u64 * (R.M_β * δ_v) +
          256 * u64 * (R.M_β * eta64) + 64 * u64 * (R.M_ρ * ratSq R.M_β)) +
        64 * (R.M_β + R.M_ρ + 1) * eta64 + 64 * pow2Z (-870) =
      halfConjExact (v - lam) vBound a b +
        (2 * R.M_β * δ_v + (8 + 192) * u64 * (R.M_β * δ_v)) +
        ((4 + 80) * (u64 * (R.M_β * (M_v + R.M_lam))) + 64 * (u64 * (R.M_ρ * ratSq R.M_β))) +
        (64 * (R.M_β + R.M_ρ + 1) * eta64 + 4 * (R.M_β * eta64) + 256 * u64 * (R.M_β * eta64)) +
        64 * pow2Z (-870) by
          rw [Rat.add_mul (8 : Rat) 192, Rat.add_mul (8 * u64), Rat.add_mul (4 : Rat) 80]; ac_rfl,
    r_nadd 8 192 200 rfl, r_nadd 4 80 84 rfl]
  have hT1 : 2 * R.M_β * δ_v + 200 * u64 * (R.M_β * δ_v) ≤ 4 * R.M_β * δ_v := by
    have hA := r_al (c := 2 * R.M_β * δ_v) (r_scale_le h200u (r_mn hMβ0 hδv0))
    refine r_tr hA ?_
    rw [show 2 * R.M_β * δ_v + R.M_β * δ_v = (2 + 1) * (R.M_β * δ_v) by
        rw [Rat.add_mul (2 : Rat) 1, Rat.one_mul]; ac_rfl,
      r_nadd 2 1 3 rfl, Rat.mul_assoc 4]
    exact r_mr (r_nle 3 4 rfl) (r_mn hMβ0 hδv0)
  have hT2 : 84 * (u64 * (R.M_β * (M_v + R.M_lam))) + 64 * (u64 * (R.M_ρ * ratSq R.M_β)) ≤
      128 * u64 * (R.M_β * (M_v + R.M_lam) + R.M_ρ * ratSq R.M_β) := by
    rw [show 128 * u64 * (R.M_β * (M_v + R.M_lam) + R.M_ρ * ratSq R.M_β) =
      128 * (u64 * (R.M_β * (M_v + R.M_lam))) + 128 * (u64 * (R.M_ρ * ratSq R.M_β)) by
        rw [Rat.mul_add (128 * u64)]; ac_rfl]
    exact r_add_le (r_mr (r_nle 84 128 rfl) (r_mn r_u64_nn (r_mn hMβ0 (r_an hMv0 hMlam0))))
      (r_mr (r_nle 64 128 rfl) (r_mn r_u64_nn (r_mn hMρ0 (ratSq_nonneg R.M_β))))
  have hT3 : 64 * (R.M_β + R.M_ρ + 1) * eta64 + 4 * (R.M_β * eta64) +
      256 * u64 * (R.M_β * eta64) ≤ 128 * (R.M_β + R.M_ρ + 1) * eta64 := by
    have hA := r_al (c := 64 * (R.M_β + R.M_ρ + 1) * eta64 + 4 * (R.M_β * eta64))
      (r_scale_le h256u (r_mn hMβ0 r_eta_nn))
    refine r_tr hA ?_
    rw [show 64 * (R.M_β + R.M_ρ + 1) * eta64 + 4 * (R.M_β * eta64) + R.M_β * eta64 =
        64 * (R.M_β + R.M_ρ + 1) * eta64 + (4 + 1) * (R.M_β * eta64) by
          rw [Rat.add_mul (4 : Rat) 1, Rat.one_mul]; ac_rfl,
      r_nadd 4 1 5 rfl,
      show 128 * (R.M_β + R.M_ρ + 1) * eta64 =
        64 * (R.M_β + R.M_ρ + 1) * eta64 + 64 * (R.M_β + R.M_ρ + 1) * eta64 by
          rw [← r_nadd 64 64 128 rfl, Rat.add_mul (64 : Rat) 64,
            Rat.add_mul (64 * (R.M_β + R.M_ρ + 1))]]
    refine r_al (r_tr (r_mr (r_nle 5 64 rfl) (r_mn hMβ0 r_eta_nn)) ?_)
    rw [show 64 * (R.M_β + R.M_ρ + 1) * eta64 =
      64 * (R.M_β * eta64) + 64 * ((R.M_ρ + 1) * eta64) by
        rw [Rat.add_assoc R.M_β, Rat.mul_add 64, Rat.add_mul (64 * R.M_β)]; ac_rfl]
    exact r_le_add_r (r_mn (r_n0 64) (r_mn (r_an hMρ0 r_nn) r_eta_nn))
  have hT4 : 64 * pow2Z (-870) ≤ 128 * pow2Z (-870) :=
    r_mr (r_nle 64 128 rfl) (Rat.le_of_lt (pow2Z_pos (-870)))
  have hFinal :=
    r_add_le (r_add3_le (r_al (c := halfConjExact (v - lam) vBound a b) hT1) hT2 hT3) hT4
  exact r_tr (r_le_of_eq (by ac_rfl)) (r_tr hFinal (r_le_of_eq (by ac_rfl)))

private theorem decodeLoBound_some_fin {w : BitVec 64} {r : Rat}
    (h : decodeLoBound w = some (some r)) : f64IsFinite w = true ∧ f64ValRat w = r := by
  unfold decodeLoBound at h
  by_cases hf : f64IsFinite w = true
  · rw [ite_eq_left hf] at h; exact ⟨hf, Option.some.inj (Option.some.inj h)⟩
  · rw [ite_eq_right hf] at h
    by_cases hneg : (w == 0xFFF0000000000000#64) = true
    · rw [ite_eq_left hneg] at h; cases Option.some.inj h
    · rw [ite_eq_right hneg] at h; cases h

private theorem decodeHiBound_some_fin {w : BitVec 64} {r : Rat}
    (h : decodeHiBound w = some (some r)) : f64IsFinite w = true ∧ f64ValRat w = r := by
  unfold decodeHiBound at h
  by_cases hf : f64IsFinite w = true
  · rw [ite_eq_left hf] at h; exact ⟨hf, Option.some.inj (Option.some.inj h)⟩
  · rw [ite_eq_right hf] at h
    by_cases hpos : (w == 0x7FF0000000000000#64) = true
    · rw [ite_eq_left hpos] at h; cases Option.some.inj h
    · rw [ite_eq_right hpos] at h; cases h

/-- `bwen_coord_conj_hi_p` satisfies `bwenCoordConjHiPGenCompSpec` for arbitrary shifted `w` bounds
`M_v ≤ 2^644`, `δ_v ≤ 2^616` (`<= std3`, zero `sorry`). -/
public theorem bwen_coord_conj_hi_p_gen_comp_wp (Γ : Env)
    (hSubHi : Γ.Has "f64_sub_hi" f64SubHiCompSpec)
    (hHalf : Γ.Has "bwen_half_conj_hi" bwenHalfConjHiCompSpec) :
    ∀ xs m Q X, bwenCoordConjHiPGenCompSpec xs m Q X →
      Func.wp Γ bwen_coord_conj_hi_p_body xs m Q X := by
  rintro ⟨probPtr, j, vLo, vHi, ⟨⟩⟩ mem Q X
    ⟨ps, pb, P, loVal, hiVal, hlo, hhi, hcurv, Reg, hj, v, M_v, δ_v, R, hm, hVal, hRhoSep,
      hMv0, hMdv644, hδv0, hδdv616, hvloF, hvhiF, hvAbs, hvLoLe, hvHiGe, hvWidth, hQ⟩
  unfold Func.wp bwen_coord_conj_hi_p_body
  let B := P.toBwenProblem loVal hiVal hlo hhi hcurv
  let jF : Fin P.p := ⟨j.toNat, hj⟩
  let δC := coordConjDeltaGen Reg.M_β Reg.M_lam Reg.M_ρ M_v δ_v
  have hQp : ∀ r : BitVec 64,
      (f64IsFinite r = true ∧
       (∀ v' z : Rat, f64ValRat vLo ≤ v' → v' ≤ f64ValRat vHi →
         loSat (P.lo jF) z → hiSat (P.hi jF) z → v' * z ≤ P.penCoord jF z + f64ValRat r) ∧
       B.conjCoord jF v ≤ f64ValRat r ∧
       f64ValRat r ≤ B.conjCoord jF v + δC) →
      Q (r, ()) mem := fun r ⟨h1, h2, h3, h4⟩ => hQ r h1 h2 h3 h4
  clear hQ
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, hLpL, hLnL, hRhoL, hLoL, hHiL, _, _, _, hCoord,
    _⟩ := hVal
  have hjLp : j.toNat < pb.lpWs.length := hLpL.symm ▸ hj
  have hjLn : j.toNat < pb.lnWs.length := hLnL.symm ▸ hj
  have hjRho : j.toNat < pb.rhoWs.length := hRhoL.symm ▸ hj
  have hjLo : j.toNat < pb.loWs.length := hLoL.symm ▸ hj
  have hjHi : j.toNat < pb.hiWs.length := hHiL.symm ▸ hj
  have hCj := hCoord jF
  rcases hCj with ⟨hlpF, hlpV, hlnF, hlnV, hrhoF, hrhoV, hloDec, hhiDec⟩
  rw [hlo jF] at hloDec; rw [hhi jF] at hhiDec
  obtain ⟨hloF, hloV⟩ := decodeLoBound_some_fin hloDec
  obtain ⟨hhiF, hhiV⟩ := decodeHiBound_some_fin hhiDec
  have hloLeHi : loVal jF ≤ hiVal jF := B.hbox jF
  have hFinish : ∃ _ : Unit, ∀ r : BitVec 64,
      f64IsFinite r = true →
      (∀ v' z : Rat, f64ValRat vLo ≤ v' → v' ≤ f64ValRat vHi →
        loSat (P.lo jF) z → hiSat (P.hi jF) z → v' * z ≤ P.penCoord jF z + f64ValRat r) →
      f64ValRat r ≤ B.conjCoord jF v + δC →
      Q (r, ()) mem := ⟨(), by
    intro r hrF hSnd hrUb
    obtain ⟨zStar, hzBox, hzEq⟩ := B.conjCoord_attained jF v
    have hloS : loSat (P.lo jF) zStar := by rw [hlo jF]; exact hzBox.1
    have hhiS : hiSat (P.hi jF) zStar := by rw [hhi jF]; exact hzBox.2
    have hle := hSnd v zStar hvLoLe hvHiGe hloS hhiS
    have hpenEq : P.penCoord jF zStar = B.penCoord jF zStar := rfl
    exact hQp r ⟨hrF, hSnd, by
      rw [hzEq, ← hpenEq]; exact r_sub_le_iff.mpr (by rw [Rat.add_comm]; exact hle), hrUb⟩⟩
  clear hQp
  unfold ProbMem BwenProbMem BwenProbStruct.toWords at hm
  have hmProb : (array64 probPtr [ps.n, ps.p, ps.nGroups, ps.pX, ps.pY, ps.pLamPos, ps.pLamNeg,
      ps.pRho, ps.pLo, ps.pHi, ps.pGroupPtr, ps.pGroupKind, ps.pGroupW] ⋆ _) mem := fperm% hm
  fsteps_straight; apply wp_unroll_group; intro _ _
  fguard => _ hvloNF
  rotate_left 1
  · exact False.elim (not_iv_is_finite_false hvloF hvloNF)
  fguard => _ hvhiNF
  rotate_left 1
  · exact False.elim (not_iv_is_finite_false hvhiF hvhiNF)
  fsteps_straight
  refine wp_ld (loadVal_array64 (i := 5) (by dsimp only [List.length]; decide) hmProb) ?_
  fsteps_straight
  refine wp_ld (loadVal_f64_arr64_mul8 (a := ps.pLamPos) (xs := pb.lpWs) (j := j)
    hjLp (fperm% hm)) ?_; fsteps_straight
  refine wp_ld (loadVal_array64 (i := 6) (by dsimp only [List.length]; decide) hmProb) ?_
  fsteps_straight
  refine wp_ld (loadVal_f64_arr64_mul8 (a := ps.pLamNeg) (xs := pb.lnWs) (j := j)
    hjLn (fperm% hm)) ?_; fsteps_straight
  refine wp_ld (loadVal_array64 (i := 7) (by dsimp only [List.length]; decide) hmProb) ?_
  fsteps_straight
  refine wp_ld (loadVal_f64_arr64_mul8 (a := ps.pRho) (xs := pb.rhoWs) (j := j)
    hjRho (fperm% hm)) ?_; fsteps_straight
  refine wp_ld (loadVal_array64 (i := 8) (by dsimp only [List.length]; decide) hmProb) ?_
  fsteps_straight
  refine wp_ld (loadVal_f64_arr64_mul8 (a := ps.pLo) (xs := pb.loWs) (j := j)
    hjLo (fperm% hm)) ?_; fsteps_straight
  refine wp_ld (loadVal_array64 (i := 9) (by dsimp only [List.length]; decide) hmProb) ?_
  fsteps_straight
  refine wp_ld (loadVal_f64_arr64_mul8 (a := ps.pHi) (xs := pb.hiWs) (j := j)
    hjHi (fperm% hm)) ?_; fsteps_straight
  clear hm hmProb
  apply wp_unroll_group; intro Jpos hJpos0
  have hlpEq := getElem_eq_getD pb.lpWs 0#64 (i := j.toNat) (j := j.toNat) hjLp rfl
  have hlnEq := getElem_eq_getD pb.lnWs 0#64 (i := j.toNat) (j := j.toNat) hjLn rfl
  have hrhoEq := getElem_eq_getD pb.rhoWs 0#64 (i := j.toNat) (j := j.toNat) hjRho rfl
  have hloEq := getElem_eq_getD pb.loWs 0#64 (i := j.toNat) (j := j.toNat) hjLo rfl
  have hhiEq := getElem_eq_getD pb.hiWs 0#64 (i := j.toNat) (j := j.toNat) hjHi rfl
  let lj : BitVec 64 := pb.loWs.getD j.toNat 0#64
  let hjW : BitVec 64 := pb.hiWs.getD j.toNat 0#64
  have hNoPos : fcmpLeaf .ge .d hjW 0#64 = false →
      ∀ z : Rat, 0 ≤ z → hiSat (P.hi jF) z → False := by
    intro hgeF z hz hhiS; rw [hhi jF] at hhiS; dsimp only [hiSat] at hhiS
    have := (fcmpLeaf_ge_zero_iff hhiF).mpr (hhiV.symm ▸ r_tr hz hhiS)
    rw [hgeF] at this; cases this
  have hNoNeg : fcmpLeaf .le .d lj 0#64 = false →
      ∀ y : Rat, 0 ≤ y → loSat (P.lo jF) (-y) → False := by
    intro hleF y hy hloS; rw [hlo jF] at hloS; dsimp only [loSat] at hloS
    have hny : -y ≤ 0 := by have := r_neg_le_neg hy; rwa [Rat.neg_zero] at this
    have := (fcmpLeaf_le_zero_iff hloF).mpr (hloV.symm ▸ r_tr hloS hny)
    rw [hleF] at this; cases this
  have hJpos : ∀ psiPos : BitVec 64,
      (fcmpLeaf .ge .d hjW 0#64 = true →
        f64IsFinite psiPos = true ∧ f64ValRat psiPos ≤ B.conjCoord jF v + δC ∧
        ∀ v' z : Rat, f64ValRat vLo ≤ v' → v' ≤ f64ValRat vHi →
          0 ≤ z → loSat (P.lo jF) z → hiSat (P.hi jF) z →
          (v' - P.lamPos jF) * z - (P.rho jF / 2) * ratSq z ≤ f64ValRat psiPos) →
      Jpos (psiPos, ()) mem := by
    intro psiPos hPosBd
    apply hJpos0 (psiPos, ()) mem
    fsteps_straight; apply wp_unroll_group; intro Jneg hJneg0
    have hJneg : ∀ psiNeg : BitVec 64,
        (fcmpLeaf .le .d lj 0#64 = true →
          f64IsFinite psiNeg = true ∧ f64ValRat psiNeg ≤ B.conjCoord jF v + δC ∧
          ∀ v' y : Rat, f64ValRat vLo ≤ v' → v' ≤ f64ValRat vHi →
            0 ≤ y → loSat (P.lo jF) (-y) → hiSat (P.hi jF) (-y) →
            (-v' - P.lamNeg jF) * y - (P.rho jF / 2) * ratSq y ≤ f64ValRat psiNeg) →
        Jneg (psiNeg, ()) mem := by
      intro psiNeg hNegBd
      apply hJneg0 (psiNeg, ()) mem
      fguard => hgeT hgeF
      · fguard => hleT hleF
        · rw [hhiEq] at hgeT; rw [hloEq] at hleT
          obtain ⟨hpF, hpUb, hpB⟩ := hPosBd hgeT
          obtain ⟨hnF, hnUb, hnB⟩ := hNegBd hleT
          fguard => hnanP _
          · have hnan := isFloatNaN_of_f64IsFinite_true hpF
            have hnan' := (f64IsNaN_iff psiPos).mpr (by rw [BitVec.lt_def]; exact hnanP)
            rw [hnan] at hnan'; cases hnan'
          fguard => hnanN _
          · have hnan := isFloatNaN_of_f64IsFinite_true hnF
            have hnan' := (f64IsNaN_iff psiNeg).mpr (by rw [BitVec.lt_def]; exact hnanN)
            rw [hnan] at hnan'; cases hnan'
          fguard => hgtT hgtF
          · fsteps_straight
            have hleN := Rat.le_of_lt ((fcmpLeaf_eq_rat_gt hpF hnF).mp hgtT)
            exact hFinish.2 psiPos hpF (fun v' z hvl hvh hloS hhiS =>
              P.coordConj_split jF v' (f64ValRat psiPos)
                (fun z' hz' hlo' hhi' => hpB v' z' hvl hvh hz' hlo' hhi')
                (fun y' hy' hlo' hhi' => r_tr (hnB v' y' hvl hvh hy' hlo' hhi') hleN)
                z hloS hhiS) hpUb
          · fsteps_straight
            have hleP : f64ValRat psiPos ≤ f64ValRat psiNeg := by
              by_cases h : f64ValRat psiPos ≤ f64ValRat psiNeg
              · exact h
              · exfalso; have h1 := (fcmpLeaf_eq_rat_gt hpF hnF).mpr (r_lt_of_not_le h)
                rw [h1] at hgtF; cases hgtF
            exact hFinish.2 psiNeg hnF (fun v' z hvl hvh hloS hhiS =>
              P.coordConj_split jF v' (f64ValRat psiNeg)
                (fun z' hz' hlo' hhi' => r_tr (hpB v' z' hvl hvh hz' hlo' hhi') hleP)
                (fun y' hy' hlo' hhi' => hnB v' y' hvl hvh hy' hlo' hhi')
                z hloS hhiS) hnUb
        · fsteps_straight; apply wp_unroll_group; intro _ _; fguard => _ hcF
          rotate_left 1
          · rw [hgeT] at hcF; cases hcF
          fsteps_straight
          rw [hhiEq] at hgeT; rw [hloEq] at hleF
          obtain ⟨hpF, hpUb, hpB⟩ := hPosBd hgeT
          exact hFinish.2 psiPos hpF (fun v' z hvl hvh hloS hhiS =>
            P.coordConj_split jF v' (f64ValRat psiPos)
              (fun z' hz' hlo' hhi' => hpB v' z' hvl hvh hz' hlo' hhi')
              (fun y' hy' hlo' _ => False.elim (hNoNeg hleF y' hy' hlo'))
              z hloS hhiS) hpUb
      · fsteps_straight; apply wp_unroll_group; intro _ _; fguard => hcT _
        · rw [hgeF] at hcT; cases hcT
        fsteps_straight
        rw [hhiEq] at hgeF
        have hhiLt0 : hiVal jF < 0 := by
          by_cases h : hiVal jF < 0
          · exact h
          · exfalso; have := (fcmpLeaf_ge_zero_iff hhiF).mpr (by rw [hhiV]; exact r_le_of_not_lt h)
            rw [hgeF] at this; cases this
        have hleT : fcmpLeaf .le .d lj 0#64 = true :=
          (fcmpLeaf_le_zero_iff hloF).mpr (by rw [hloV]; exact r_tr hloLeHi (Rat.le_of_lt hhiLt0))
        obtain ⟨hnF, hnUb, hnB⟩ := hNegBd hleT
        exact hFinish.2 psiNeg hnF (fun v' z hvl hvh hloS hhiS =>
          P.coordConj_split jF v' (f64ValRat psiNeg)
            (fun z' hz' _ hhi' => False.elim (hNoPos hgeF z' hz' hhi'))
            (fun y' hy' hlo' hhi' => hnB v' y' hvl hvh hy' hlo' hhi')
            z hloS hhiS) hnUb
    clear hJneg0
    fguard => hleT hleF
    · fsteps_straight; apply wp_unroll_group; intro Janeg hJaneg0
      rw [hloEq] at hleT
      have hloNP : loVal jF ≤ 0 := hloV ▸ (fcmpLeaf_le_zero_iff hloF).mp hleT
      have hJaneg : ∃ _ : Unit, ∀ aNeg : BitVec 64,
          (f64IsFinite aNeg = true ∧
          f64ValRat aNeg = (if hiVal jF < 0 then -hiVal jF else 0) ∧
          (∀ y : Rat, 0 ≤ y → hiSat (P.hi jF) (-y) → f64ValRat aNeg ≤ y)) →
          Janeg (aNeg, ()) mem := ⟨(), by
        intro aNeg ⟨haNegF, haNegEq, haNegBd⟩
        apply hJaneg0 (aNeg, ()) mem
        have hNegP := coordConj_half_to_conjCoord_neg (B := B) jF v (f64ValRat aNeg) haNegEq hloNP
        have hnvloF : f64IsFinite (vLo ^^^ 0x8000000000000000#64) = true := by
          rwa [f64IsFinite_fneg]
        have hnvloV : f64ValRat (vLo ^^^ 0x8000000000000000#64) = -f64ValRat vLo :=
          f64ValRat_neg vLo
        have hnegLoLe : -loVal jF ≤ Reg.M_β := by
          have h1 := (rat_abs_le_iff.mp (Reg.hbox jF).1).1
          have h2 := r_neg_le_neg h1; rwa [Rat.neg_neg] at h2
        have hSubPrep := coordConj_sub_to_δ_conj_gen Reg (v := -v) (vBound := B.rho jF)
          (lam := B.lamNeg jF) (a := f64ValRat aNeg) (b := -loVal jF) (M_v := M_v) (δ_v := δ_v)
          (vBit := vLo ^^^ 0x8000000000000000#64) (lamBit := pb.lnWs.getD j.toNat 0#64)
          hMv0 hδv0 (by rw [rat_abs_neg]; exact hvAbs)
          (by rw [hnvloV]; exact r_neg_le_neg hvLoLe)
          (by
            rw [hnvloV]
            have h1 := r_sub_le_iff.mp hvWidth
            have h2 := r_tr hvHiGe h1
            have h3 := r_ar (c := -f64ValRat vLo) (r_al (c := -v) h2)
            rwa [show -v + v + -f64ValRat vLo = -f64ValRat vLo by
                rw [Rat.neg_add_cancel, Rat.zero_add],
              show -v + (2 * δ_v + f64ValRat vLo) + -f64ValRat vLo = -v + 2 * δ_v by
                rw [show -v + (2 * δ_v + f64ValRat vLo) + -f64ValRat vLo =
                  -v + 2 * δ_v + (f64ValRat vLo + -f64ValRat vLo) by ac_rfl,
                  Rat.add_neg_cancel, Rat.add_zero]] at h3)
          (by rw [hlnV]; exact (Reg.hlamNN jF).2)
          (by rw [hlnV]; exact (Reg.hlam jF).2) hlnV hMdv644 hδdv616 hNegP.1 hNegP.2.1
          hnegLoLe (B.hrho jF)
        fsteps_straight
        refine head_wp_call (vs := (vLo ^^^ 0x8000000000000000#64, pb.lnWs[j.toNat]'hjLn, ())) rfl
          (hSubHi (vLo ^^^ 0x8000000000000000#64, pb.lnWs[j.toNat]'hjLn, ()) mem _ X
            ⟨hnvloF, hlnEq.symm ▸ hlnF, hlnEq.symm ▸ hSubPrep.1,
              fun barCn hbcF hbcGe hbcLe => ?_⟩)
        rw [hlnEq] at hbcGe hbcLe
        obtain ⟨hbcAbs, hStepR⟩ := hSubPrep.2.2.2 barCn hbcGe hbcLe
        have hbNegF : f64IsFinite ((pb.loWs[j.toNat]'hjLo) ^^^ 0x8000000000000000#64) =
            true := by rw [f64IsFinite_fneg, hloEq]; exact hloF
        have hbNegV : f64ValRat ((pb.loWs[j.toNat]'hjLo) ^^^ 0x8000000000000000#64) =
            -loVal jF := by rw [f64ValRat_neg, hloEq, hloV]
        fsteps_straight
        refine head_wp_call (vs := (barCn, pb.rhoWs[j.toNat]'hjRho, aNeg,
          (pb.loWs[j.toNat]'hjLo) ^^^ 0x8000000000000000#64, ())) rfl
          (hHalf (barCn, pb.rhoWs[j.toNat]'hjRho, aNeg,
            (pb.loWs[j.toNat]'hjLo) ^^^ 0x8000000000000000#64, ()) mem _ X
            ⟨(5 / 4) * (M_v + Reg.M_lam) + 3 * δ_v + 4 * eta64, Reg.M_β, Reg.M_ρ, hbcF,
              hrhoEq.symm ▸ hrhoF, haNegF, hbNegF, hSubPrep.2.1, hSubPrep.2.2.1, hbcAbs,
              Reg.hMβ, Reg.hNoOverflow.2.2.1, hNegP.1, hbNegV.symm ▸ hNegP.2.1,
              hbNegV.symm ▸ hnegLoLe,
              Reg.hMρ, Reg.hNoOverflow.2.2.2.2.1,
              by rw [hrhoEq, hrhoV]; exact B.hrho jF,
              by rw [hrhoEq, hrhoV]; exact Reg.hrhoHi jF,
              by rw [hrhoEq, hrhoV]; exact hRhoSep jF,
              fun psiNeg hpsiF hpsiSnd hpsiUb => ?_⟩)
        fguard => _ hpsiNF
        rotate_left 1
        · exact False.elim (not_iv_is_finite_false hpsiF hpsiNF)
        fsteps_straight
        refine hJneg psiNeg fun _ => ⟨hpsiF, ?_, fun v' y hvl hvh hy hloS hhiS => ?_⟩
        · rw [hrhoEq, hrhoV, hbNegV] at hpsiUb
          exact r_tr (hStepR psiNeg hpsiUb) (r_ar hNegP.2.2)
        · have hle : -v' - P.lamNeg jF ≤ f64ValRat barCn := by
            rw [hnvloV, hlnV] at hbcGe
            exact r_tr (r_sub_le_sub (r_neg_le_neg hvl) Rat.le_refl) hbcGe
          have hhiNeg : y ≤ f64ValRat ((pb.loWs[j.toNat]'hjLo) ^^^ 0x8000000000000000#64) := by
            rw [hbNegV]; rw [hlo jF] at hloS; dsimp only [loSat] at hloS
            have := r_neg_le_neg hloS; rwa [Rat.neg_neg] at this
          have h1 := hpsiSnd y (haNegBd y hy hhiS) hhiNeg
          rw [hrhoEq, hrhoV] at h1
          exact r_tr (r_sub_le_sub (r_mr hle hy) Rat.le_refl) h1⟩
      clear hJaneg0
      fguard => hltT hltF
      · fsteps_straight
        have hhiLt : hiVal jF < 0 := hhiV ▸ (fcmpLeaf_lt_zero_iff hhiF).mp (hhiEq ▸ hltT)
        exact hJaneg.2 ((pb.hiWs[j.toNat]'hjHi) ^^^ 0x8000000000000000#64)
          ⟨by rw [f64IsFinite_fneg, hhiEq]; exact hhiF,
           by rw [f64ValRat_neg, hhiEq, hhiV, ite_eq_left hhiLt],
           fun y _ hhiS => by
             rw [f64ValRat_neg, hhiEq, hhiV]; rw [hhi jF] at hhiS
             dsimp only [hiSat] at hhiS
             have := r_neg_le_neg hhiS; rwa [Rat.neg_neg] at this⟩
      · fsteps_straight
        have hhiGe : ¬(hiVal jF < 0) := fun h => by
          have h1 := (fcmpLeaf_lt_zero_iff hhiF).mpr (hhiV.symm ▸ h)
          rw [hhiEq] at hltF; exact Bool.false_ne_true (hltF.symm.trans h1)
        exact hJaneg.2 0#64 ⟨f64IsFinite_zero, by rw [f64ValRat_zero, ite_eq_right hhiGe],
          fun y hy _ => by rw [f64ValRat_zero]; exact hy⟩
    · fsteps_straight
      refine hJneg _ fun hleT => ?_
      rw [hloEq] at hleF; dsimp only [lj] at hleT; rw [hleF] at hleT; cases hleT
  clear hJpos0
  fguard => hgeT hgeF
  · fsteps_straight; apply wp_unroll_group; intro Japos hJapos0
    rw [hhiEq] at hgeT
    have hhiNN : 0 ≤ hiVal jF := hhiV ▸ (fcmpLeaf_ge_zero_iff hhiF).mp hgeT
    have hJapos : ∃ _ : Unit, ∀ aPos : BitVec 64,
        (f64IsFinite aPos = true ∧
        f64ValRat aPos = (if 0 < loVal jF then loVal jF else 0) ∧
        (∀ z : Rat, 0 ≤ z → loSat (P.lo jF) z → f64ValRat aPos ≤ z)) →
        Japos (aPos, ()) mem := ⟨(), by
      intro aPos ⟨haPosF, haPosEq, haPosBd⟩
      apply hJapos0 (aPos, ()) mem
      have hPosP := coordConj_half_to_conjCoord_pos (B := B) jF v (f64ValRat aPos) haPosEq hhiNN
      have hhiLeMβ : hiVal jF ≤ Reg.M_β := (rat_abs_le_iff.mp (Reg.hbox jF).2).2
      have hSubPrep := coordConj_sub_to_δ_conj_gen Reg (v := v) (vBound := B.rho jF)
        (lam := B.lamPos jF) (a := f64ValRat aPos) (b := hiVal jF) (M_v := M_v) (δ_v := δ_v)
        (vBit := vHi) (lamBit := pb.lpWs.getD j.toNat 0#64)
        hMv0 hδv0 hvAbs hvHiGe
        (r_tr (r_sub_le_iff.mp hvWidth) (by rw [Rat.add_comm]; exact r_ar hvLoLe))
        (by rw [hlpV]; exact (Reg.hlamNN jF).1)
        (by rw [hlpV]; exact (Reg.hlam jF).1) hlpV hMdv644 hδdv616 hPosP.1 hPosP.2.1
        hhiLeMβ (B.hrho jF)
      fsteps_straight
      refine head_wp_call (vs := (vHi, pb.lpWs[j.toNat]'hjLp, ())) rfl
        (hSubHi (vHi, pb.lpWs[j.toNat]'hjLp, ()) mem _ X ⟨hvhiF, hlpEq.symm ▸ hlpF,
          hlpEq.symm ▸ hSubPrep.1, fun barCp hbcF hbcGe hbcLe => ?_⟩)
      rw [hlpEq] at hbcGe hbcLe
      obtain ⟨hbcAbs, hStepR⟩ := hSubPrep.2.2.2 barCp hbcGe hbcLe
      fsteps_straight
      refine head_wp_call (vs := (barCp, pb.rhoWs[j.toNat]'hjRho, aPos,
        pb.hiWs[j.toNat]'hjHi, ())) rfl
        (hHalf (barCp, pb.rhoWs[j.toNat]'hjRho, aPos, pb.hiWs[j.toNat]'hjHi, ()) mem _ X
          ⟨(5 / 4) * (M_v + Reg.M_lam) + 3 * δ_v + 4 * eta64, Reg.M_β, Reg.M_ρ, hbcF,
            hrhoEq.symm ▸ hrhoF, haPosF, hhiEq.symm ▸ hhiF, hSubPrep.2.1, hSubPrep.2.2.1, hbcAbs,
            Reg.hMβ, Reg.hNoOverflow.2.2.1, hPosP.1,
            by rw [hhiEq, hhiV]; exact hPosP.2.1,
            by rw [hhiEq, hhiV]; exact hhiLeMβ,
            Reg.hMρ, Reg.hNoOverflow.2.2.2.2.1,
            by rw [hrhoEq, hrhoV]; exact B.hrho jF,
            by rw [hrhoEq, hrhoV]; exact Reg.hrhoHi jF,
            by rw [hrhoEq, hrhoV]; exact hRhoSep jF,
            fun psiPos hpsiF hpsiSnd hpsiUb => ?_⟩)
      fguard => _ hpsiNF
      rotate_left 1
      · exact False.elim (not_iv_is_finite_false hpsiF hpsiNF)
      fsteps_straight; refine hJpos psiPos fun _ => ⟨hpsiF, ?_, fun v' z hvl hvh hz hloS hhiS => ?_⟩
      · rw [hrhoEq, hrhoV, hhiEq, hhiV] at hpsiUb
        exact r_tr (hStepR psiPos hpsiUb) (r_ar hPosP.2.2)
      · have hle : v' - P.lamPos jF ≤ f64ValRat barCp := by
          rw [hlpV] at hbcGe; exact r_tr (r_sub_le_sub hvh Rat.le_refl) hbcGe
        have hhiPos : z ≤ f64ValRat (pb.hiWs[j.toNat]'hjHi) := by
          rw [hhiEq, hhiV]; rw [hhi jF] at hhiS; dsimp only [hiSat] at hhiS; exact hhiS
        have h1 := hpsiSnd z (haPosBd z hz hloS) hhiPos
        rw [hrhoEq, hrhoV] at h1
        exact r_tr (r_sub_le_sub (r_mr hle hz) Rat.le_refl) h1⟩
    clear hJapos0
    fguard => hgtT hgtF
    · fsteps_straight
      have hloGt : 0 < loVal jF := hloV ▸ (fcmpLeaf_gt_zero_iff hloF).mp (hloEq ▸ hgtT)
      exact hJapos.2 (pb.loWs[j.toNat]'hjLo)
        ⟨hloEq.symm ▸ hloF, by rw [hloEq, hloV, ite_eq_left hloGt],
         fun z _ hloS => by rw [hloEq, hloV]; rw [hlo jF] at hloS; exact hloS⟩
    · fsteps_straight
      have hloNg : ¬(0 < loVal jF) := fun h => by
        have h1 := (fcmpLeaf_gt_zero_iff hloF).mpr (hloV.symm ▸ h)
        rw [hloEq] at hgtF; exact Bool.false_ne_true (hgtF.symm.trans h1)
      exact hJapos.2 0#64 ⟨f64IsFinite_zero, by rw [f64ValRat_zero, ite_eq_right hloNg],
        fun z hz _ => by rw [f64ValRat_zero]; exact hz⟩
  · fsteps_straight
    refine hJpos _ fun hgeT => ?_
    rw [hhiEq] at hgeF; dsimp only [hjW] at hgeT; rw [hgeF] at hgeT; cases hgeT

#assert_std3 bwen_half_conj_hi_comp_wp
#assert_std3 bwen_coord_conj_hi_p_gen_comp_wp

/-- `bwen_coord_conj_hi_p` satisfies `bwenCoordConjHiPCompSpec` (`<= std3`, zero `sorry`). -/
public theorem bwen_coord_conj_hi_p_comp_wp (Γ : Env)
    (hSubHi : Γ.Has "f64_sub_hi" f64SubHiCompSpec)
    (hHalf : Γ.Has "bwen_half_conj_hi" bwenHalfConjHiCompSpec) :
    ∀ xs m Q X, bwenCoordConjHiPCompSpec xs m Q X →
      Func.wp Γ bwen_coord_conj_hi_p_body xs m Q X := by
  rintro ⟨probPtr, j, vLo, vHi, ⟨⟩⟩ mem Q X
    ⟨ps, pb, P, loVal, hiVal, hlo, hhi, hcurv, Reg, hj, v, R, hm, hVal, hRhoSep,
      hvloF, hvhiF, hvAbs, hvLoLe, hvHiGe, hvWidth, hQ⟩
  obtain ⟨hMdv644, hδdv616⟩ := regime_M_dual_v_le_644 Reg
  exact bwen_coord_conj_hi_p_gen_comp_wp Γ hSubHi hHalf (probPtr, j, vLo, vHi, ()) mem Q X
    ⟨ps, pb, P, loVal, hiVal, hlo, hhi, hcurv, Reg, hj, v, Reg.M_dual_v, Reg.δ_dual_v, R,
      hm, hVal, hRhoSep, Reg.M_dual_v_nonneg, hMdv644, Reg.δ_dual_v_nonneg, hδdv616,
      hvloF, hvhiF, hvAbs, hvLoLe, hvHiGe, hvWidth, hQ⟩

#assert_std3 bwen_coord_conj_hi_p_comp_wp

end LeanQbe.T.Examples.NumOpt.Proofs.DualGap.DualHalfCoordComp
