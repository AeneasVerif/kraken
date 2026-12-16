/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.NumOpt.Proofs.Convex.DualGap.Specs
import LeanQbe.T.Examples.NumOpt.Proofs.Convex.DualGap.Iv64ScalarComp
import LeanQbe.T.Examples.NumOpt.Proofs.Convex.DualGap.Iv64DotComp
import LeanQbe.T.Examples.NumOpt.Proofs.Convex.CheckerHelpers
import LeanQbe.T.FlatLemmas
import LeanQbe.T.Examples.GrindCheckers.Common.ProofPrelude

/-!
# `NumOpt.Proofs.DualGap.DualLowerCompMath`: Pure Bounds for `DualLowerComp` (`<= std3`)
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.NumOpt.Proofs.DualGap.DualLowerCompMath

open LeanQbe.T LeanQbe.T.Examples.NumOpt.Spec
open LeanQbe.T.Examples.NumOpt.Proofs
open LeanQbe.T.Examples.NumOpt.Proofs.CheckerSpecs
open LeanQbe.T.Examples.NumOpt.Proofs.CheckerHelpers
open LeanQbe.T.Examples.NumOpt.Proofs.DualGap.Specs
open LeanQbe.T.Examples.NumOpt.Proofs.DualGap.Iv64ScalarComp
open LeanQbe.T.Examples.NumOpt.Proofs.DualGap.Iv64DotComp
open LeanQbe.T.Examples.GrindCheckers.Common

/-! ## 0. Private Pure-Kernel `Rat` & `pow2Z` Micro-Kit -/

private local instance : Std.Associative (α := Rat) (· + ·) := ⟨Rat.add_assoc⟩
private local instance : Std.Commutative (α := Rat) (· + ·) := ⟨Rat.add_comm⟩
private local instance : Std.Associative (α := Rat) (· * ·) := ⟨Rat.mul_assoc⟩
private local instance : Std.Commutative (α := Rat) (· * ·) := ⟨Rat.mul_comm⟩
private theorem r_mn {a b : Rat} (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ a * b := Rat.mul_nonneg ha hb
private theorem r_an {a b : Rat} (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ a + b := Rat.add_nonneg ha hb
private theorem r_tr {a b c : Rat} (h1 : a ≤ b) (h2 : b ≤ c) : a ≤ c := Rat.le_trans h1 h2
private theorem r_nn {n : Nat} : (0 : Rat) ≤ (n : Rat) := Rat.natCast_nonneg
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
private theorem r_sub_le {a b c d : Rat} (h1 : a ≤ b) (h2 : d ≤ c) : a - c ≤ b - d := by
  rw [Rat.sub_eq_add_neg, Rat.sub_eq_add_neg]; exact r_add_le h1 (Rat.neg_le_neg h2)
private theorem r_sub_nn {a b : Rat} (h : b ≤ a) : 0 ≤ a - b := by
  have := r_sub_le h (Rat.le_refl (a := b)); rwa [Rat.sub_self] at this
private theorem r_le_add_r {a b : Rat} (hb : 0 ≤ b) : a ≤ a + b := by
  have := Rat.add_le_add_left (c := a).mpr hb; rwa [Rat.add_zero] at this
private theorem r_le_add_l {a b : Rat} (ha : 0 ≤ a) : b ≤ a + b := by
  have := Rat.add_le_add_right (c := b).mpr ha; rwa [Rat.zero_add] at this
private theorem r_sub_le_self {a b : Rat} (hb : 0 ≤ b) : a - b ≤ a := by
  rw [Rat.sub_right_le_iff_le_add]; exact r_le_add_r hb
private theorem r_lt_le {a b c : Rat} (h1 : a < b) (h2 : b ≤ c) : a < c :=
  Rat.not_le.mp fun h => Rat.not_le.mpr h1 (r_tr h2 h)
private theorem r_le_lt {a b c : Rat} (h1 : a ≤ b) (h2 : b < c) : a < c :=
  Rat.not_le.mp fun h => Rat.not_le.mpr h2 (r_tr h h1)
private theorem r_lt_of_not_le {a b : Rat} (h : ¬a ≤ b) : b < a := Rat.not_le.mp h
private theorem r_le_of_not_lt {a b : Rat} (h : ¬a < b) : b ≤ a := Rat.not_lt.mp h
private theorem r_eq_of_le_le {a b : Rat} (h1 : a ≤ b) (h2 : b ≤ a) : a = b :=
  Rat.le_antisymm h1 h2
private theorem r_ne_of_pos {a : Rat} (h : 0 < a) : a ≠ 0 := Rat.ne_of_gt h
private theorem r_n0 (n : Nat) : (0 : Rat) ≤ OfNat.ofNat n := @r_nn n
private theorem r_mul_ne_zero {a b : Rat} (ha : a ≠ 0) (hb : b ≠ 0) : a * b ≠ 0 := fun h => by
  have h1 := congrArg (· * b⁻¹) h
  rw [Rat.mul_assoc, Rat.mul_inv_cancel _ hb, Rat.mul_one, Rat.zero_mul] at h1; exact ha h1
private theorem r_inv_mul_inv {a b : Rat} (ha : a ≠ 0) (hb : b ≠ 0) : a⁻¹ * b⁻¹ = (a * b)⁻¹ := by
  have h1 : (a * b) * (a⁻¹ * b⁻¹) = 1 := by
    rw [show a * b * (a⁻¹ * b⁻¹) = (a * a⁻¹) * (b * b⁻¹) by ac_rfl,
      Rat.mul_inv_cancel _ ha, Rat.mul_inv_cancel _ hb, Rat.mul_one]
  have h2 := congrArg ((a * b)⁻¹ * ·) h1
  rwa [← Rat.mul_assoc, Rat.inv_mul_cancel _ (r_mul_ne_zero ha hb), Rat.one_mul, Rat.mul_one] at h2
private theorem r_div_mul_div {a b c d : Rat} (hb : b ≠ 0) (hd : d ≠ 0) :
    (a / b) * (c / d) = (a * c) / (b * d) := by
  rw [Rat.div_def, Rat.div_def, Rat.div_def, ← r_inv_mul_inv hb hd]; ac_rfl
private theorem r_div_self {a : Rat} (ha : a ≠ 0) : a / a = 1 := by
  rw [Rat.div_def, Rat.mul_inv_cancel _ ha]
private theorem r_div_add_div {a b c d : Rat} (hb : b ≠ 0) (hd : d ≠ 0) :
    a / b + c / d = (a * d + c * b) / (b * d) := by
  rw [Rat.div_def (a * d + c * b), Rat.add_mul, ← Rat.div_def, ← Rat.div_def,
    ← r_div_mul_div hb hd, r_div_self hd, Rat.mul_one, Rat.mul_comm b d,
    ← r_div_mul_div hd hb, r_div_self hb, Rat.mul_one]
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
    (0 : Rat) ≤ OfNat.ofNat a / OfNat.ofNat b :=
  rat_div_nonneg (@r_nn a) (r_nat_pos hb)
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
private theorem r_nle_q (c a b : Nat) (h : (Nat.ble 1 b && Nat.ble (c * b) a) = true) :
    OfNat.ofNat (α := Rat) c ≤ OfNat.ofNat a / OfNat.ofNat b := by
  have ⟨hb, hle⟩ := Bool.and_eq_true_iff.mp h; change (c : Rat) ≤ (a : Rat) / (b : Rat)
  rw [rat_le_div_iff (r_nat_pos hb), ← Rat.natCast_mul]
  exact Rat.natCast_le_natCast.mpr (Nat.le_of_ble_eq_true hle)
private theorem r_qeq (a b c d : Nat)
    (h : (Nat.ble 1 b && Nat.ble 1 d && (a * d == c * b)) = true) :
    OfNat.ofNat (α := Rat) a / OfNat.ofNat b = OfNat.ofNat c / OfNat.ofNat d := by
  have ⟨h1, heq⟩ := Bool.and_eq_true_iff.mp h; have ⟨hb, hd⟩ := Bool.and_eq_true_iff.mp h1
  have h12 := beq_iff_eq.mp heq
  exact r_eq_of_le_le
    (r_qle a b c d (Bool.and_eq_true_iff.mpr ⟨h1, Nat.ble_eq.mpr (h12 ▸ Nat.le_refl _)⟩))
    (r_qle c d a b (Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨hd, hb⟩,
      Nat.ble_eq.mpr (h12 ▸ Nat.le_refl _)⟩))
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
private theorem r_qmul_q (a b c d e f : Nat)
    (h : (Nat.ble 1 b && Nat.ble 1 d && Nat.ble 1 f && (a * c * f == e * (b * d))) = true) :
    OfNat.ofNat (α := Rat) a / OfNat.ofNat b * (OfNat.ofNat c / OfNat.ofNat d) =
      OfNat.ofNat e / OfNat.ofNat f := by
  have ⟨h1, heq⟩ := Bool.and_eq_true_iff.mp h; have ⟨h2, hf⟩ := Bool.and_eq_true_iff.mp h1
  have ⟨hb, hd⟩ := Bool.and_eq_true_iff.mp h2
  change (a : Rat) / (b : Rat) * ((c : Rat) / (d : Rat)) = (e : Rat) / (f : Rat)
  rw [r_div_mul_div (r_nat_ne hb) (r_nat_ne hd), ← Rat.natCast_mul, ← Rat.natCast_mul]
  exact r_qeq (a * c) (b * d) e f (Bool.and_eq_true_iff.mpr
    ⟨Bool.and_eq_true_iff.mpr ⟨Nat.ble_eq.mpr (Nat.mul_pos (Nat.le_of_ble_eq_true hb)
      (Nat.le_of_ble_eq_true hd)), hf⟩, heq⟩)
private theorem r_qmul_q_n (a b c d e : Nat)
    (h : (Nat.ble 1 b && Nat.ble 1 d && (a * c == e * (b * d))) = true) :
    OfNat.ofNat (α := Rat) a / OfNat.ofNat b * (OfNat.ofNat c / OfNat.ofNat d) =
      OfNat.ofNat e := by
  have ⟨h1, heq⟩ := Bool.and_eq_true_iff.mp h; have ⟨hb, hd⟩ := Bool.and_eq_true_iff.mp h1
  change (a : Rat) / (b : Rat) * ((c : Rat) / (d : Rat)) = (e : Rat)
  rw [r_div_mul_div (r_nat_ne hb) (r_nat_ne hd), ← Rat.natCast_mul, ← Rat.natCast_mul]
  exact r_qeq_n (a * c) (b * d) e (Bool.and_eq_true_iff.mpr
    ⟨Nat.ble_eq.mpr (Nat.mul_pos (Nat.le_of_ble_eq_true hb) (Nat.le_of_ble_eq_true hd)), heq⟩)
private theorem r_qmul_q_le (a b c d e f : Nat)
    (h : (Nat.ble 1 b && Nat.ble 1 d && Nat.ble 1 f && Nat.ble (a * c * f) (e * (b * d))) = true) :
    OfNat.ofNat (α := Rat) a / OfNat.ofNat b * (OfNat.ofNat c / OfNat.ofNat d) ≤
      OfNat.ofNat e / OfNat.ofNat f := by
  have ⟨h1, hle⟩ := Bool.and_eq_true_iff.mp h; have ⟨h2, hf⟩ := Bool.and_eq_true_iff.mp h1
  have ⟨hb, hd⟩ := Bool.and_eq_true_iff.mp h2
  change (a : Rat) / (b : Rat) * ((c : Rat) / (d : Rat)) ≤ (e : Rat) / (f : Rat)
  rw [r_div_mul_div (r_nat_ne hb) (r_nat_ne hd), ← Rat.natCast_mul, ← Rat.natCast_mul]
  exact r_qle (a * c) (b * d) e f (Bool.and_eq_true_iff.mpr
    ⟨Bool.and_eq_true_iff.mpr ⟨Nat.ble_eq.mpr (Nat.mul_pos (Nat.le_of_ble_eq_true hb)
      (Nat.le_of_ble_eq_true hd)), hf⟩, hle⟩)
private theorem r_qmul_q_le_n (a b c d e : Nat)
    (h : (Nat.ble 1 b && Nat.ble 1 d && Nat.ble (a * c) (e * (b * d))) = true) :
    OfNat.ofNat (α := Rat) a / OfNat.ofNat b * (OfNat.ofNat c / OfNat.ofNat d) ≤
      OfNat.ofNat e := by
  have ⟨h1, hle⟩ := Bool.and_eq_true_iff.mp h; have ⟨hb, hd⟩ := Bool.and_eq_true_iff.mp h1
  change (a : Rat) / (b : Rat) * ((c : Rat) / (d : Rat)) ≤ (e : Rat)
  rw [r_div_mul_div (r_nat_ne hb) (r_nat_ne hd), ← Rat.natCast_mul, ← Rat.natCast_mul]
  exact r_qle_n (a * c) (b * d) e (Bool.and_eq_true_iff.mpr
    ⟨Nat.ble_eq.mpr (Nat.mul_pos (Nat.le_of_ble_eq_true hb) (Nat.le_of_ble_eq_true hd)), hle⟩)
private theorem r_qmul_n_le (a b c d : Nat) (h : (Nat.ble 1 b && Nat.ble (a * c) (d * b)) = true) :
    OfNat.ofNat (α := Rat) a / OfNat.ofNat b * OfNat.ofNat c ≤ OfNat.ofNat d := by
  change (a : Rat) / (b : Rat) * (c : Rat) ≤ (d : Rat)
  rw [Rat.div_def, Rat.mul_assoc, Rat.mul_comm ((b : Rat)⁻¹), ← Rat.mul_assoc, ← Rat.div_def,
    ← Rat.natCast_mul]
  exact r_qle_n (a * c) b d h
private theorem r_qmul_n_le_q (a b c e f : Nat)
    (h : (Nat.ble 1 b && Nat.ble 1 f && Nat.ble (a * c * f) (e * b)) = true) :
    OfNat.ofNat (α := Rat) a / OfNat.ofNat b * OfNat.ofNat c ≤ OfNat.ofNat e / OfNat.ofNat f := by
  change (a : Rat) / (b : Rat) * (c : Rat) ≤ (e : Rat) / (f : Rat)
  rw [Rat.div_def, Rat.mul_assoc, Rat.mul_comm ((b : Rat)⁻¹), ← Rat.mul_assoc, ← Rat.div_def,
    ← Rat.natCast_mul]
  exact r_qle (a * c) b e f h
private theorem r_qadd_q (a b c d e f : Nat)
    (h : (Nat.ble 1 b && Nat.ble 1 d && Nat.ble 1 f &&
      ((a * d + c * b) * f == e * (b * d))) = true) :
    OfNat.ofNat (α := Rat) a / OfNat.ofNat b + OfNat.ofNat c / OfNat.ofNat d =
      OfNat.ofNat e / OfNat.ofNat f := by
  have ⟨h1, heq⟩ := Bool.and_eq_true_iff.mp h; have ⟨h2, hf⟩ := Bool.and_eq_true_iff.mp h1
  have ⟨hb, hd⟩ := Bool.and_eq_true_iff.mp h2
  change (a : Rat) / (b : Rat) + (c : Rat) / (d : Rat) = (e : Rat) / (f : Rat)
  rw [r_div_add_div (r_nat_ne hb) (r_nat_ne hd), ← Rat.natCast_mul, ← Rat.natCast_mul,
    ← Rat.natCast_add, ← Rat.natCast_mul]
  exact r_qeq (a * d + c * b) (b * d) e f (Bool.and_eq_true_iff.mpr
    ⟨Bool.and_eq_true_iff.mpr ⟨Nat.ble_eq.mpr (Nat.mul_pos (Nat.le_of_ble_eq_true hb)
      (Nat.le_of_ble_eq_true hd)), hf⟩, heq⟩)
private theorem r_qadd_q_le (a b c d e f : Nat)
    (h : (Nat.ble 1 b && Nat.ble 1 d && Nat.ble 1 f &&
      Nat.ble ((a * d + c * b) * f) (e * (b * d))) = true) :
    OfNat.ofNat (α := Rat) a / OfNat.ofNat b + OfNat.ofNat c / OfNat.ofNat d ≤
      OfNat.ofNat e / OfNat.ofNat f := by
  have ⟨h1, hle⟩ := Bool.and_eq_true_iff.mp h; have ⟨h2, hf⟩ := Bool.and_eq_true_iff.mp h1
  have ⟨hb, hd⟩ := Bool.and_eq_true_iff.mp h2
  change (a : Rat) / (b : Rat) + (c : Rat) / (d : Rat) ≤ (e : Rat) / (f : Rat)
  rw [r_div_add_div (r_nat_ne hb) (r_nat_ne hd), ← Rat.natCast_mul, ← Rat.natCast_mul,
    ← Rat.natCast_add, ← Rat.natCast_mul]
  exact r_qle (a * d + c * b) (b * d) e f (Bool.and_eq_true_iff.mpr
    ⟨Bool.and_eq_true_iff.mpr ⟨Nat.ble_eq.mpr (Nat.mul_pos (Nat.le_of_ble_eq_true hb)
      (Nat.le_of_ble_eq_true hd)), hf⟩, hle⟩)
private theorem r_qadd_q_le_n (a b c d e : Nat)
    (h : (Nat.ble 1 b && Nat.ble 1 d && Nat.ble (a * d + c * b) (e * (b * d))) = true) :
    OfNat.ofNat (α := Rat) a / OfNat.ofNat b + OfNat.ofNat c / OfNat.ofNat d ≤ OfNat.ofNat e := by
  have ⟨h1, hle⟩ := Bool.and_eq_true_iff.mp h; have ⟨hb, hd⟩ := Bool.and_eq_true_iff.mp h1
  change (a : Rat) / (b : Rat) + (c : Rat) / (d : Rat) ≤ (e : Rat)
  rw [r_div_add_div (r_nat_ne hb) (r_nat_ne hd), ← Rat.natCast_mul, ← Rat.natCast_mul,
    ← Rat.natCast_add, ← Rat.natCast_mul]
  exact r_qle_n (a * d + c * b) (b * d) e (Bool.and_eq_true_iff.mpr
    ⟨Nat.ble_eq.mpr (Nat.mul_pos (Nat.le_of_ble_eq_true hb) (Nat.le_of_ble_eq_true hd)), hle⟩)
private theorem r_nadd_q (c a b e : Nat) (h : (Nat.ble 1 b && (c * b + a == e)) = true) :
    OfNat.ofNat (α := Rat) c + OfNat.ofNat a / OfNat.ofNat b = OfNat.ofNat e / OfNat.ofNat b := by
  have ⟨hb, heq⟩ := Bool.and_eq_true_iff.mp h
  change (c : Rat) + (a : Rat) / (b : Rat) = (e : Rat) / (b : Rat)
  have hc : (c : Rat) = ((c * b : Nat) : Rat) / (b : Rat) :=
    (r_qeq_n (c * b) b c (Bool.and_eq_true_iff.mpr ⟨hb, beq_iff_eq.mpr rfl⟩)).symm
  rw [hc, Rat.div_def, Rat.div_def, Rat.div_def, ← Rat.add_mul, ← Rat.natCast_add,
    beq_iff_eq.mp heq]
private theorem r_qadd_n (a b c e : Nat) (h : (Nat.ble 1 b && (c * b + a == e)) = true) :
    OfNat.ofNat (α := Rat) a / OfNat.ofNat b + OfNat.ofNat c = OfNat.ofNat e / OfNat.ofNat b := by
  rw [Rat.add_comm]; exact r_nadd_q c a b e h
private theorem r_nsub_q (c a b e : Nat) (h : (Nat.ble 1 b && (e + a == c * b)) = true) :
    OfNat.ofNat (α := Rat) c - OfNat.ofNat a / OfNat.ofNat b = OfNat.ofNat e / OfNat.ofNat b := by
  have ⟨hb, heq⟩ := Bool.and_eq_true_iff.mp h
  have h1 : OfNat.ofNat (α := Rat) c =
      OfNat.ofNat e / OfNat.ofNat b + OfNat.ofNat a / OfNat.ofNat b := by
    change (c : Rat) = (e : Rat) / (b : Rat) + (a : Rat) / (b : Rat)
    rw [Rat.div_def, Rat.div_def, ← Rat.add_mul, ← Rat.natCast_add, ← Rat.div_def]
    exact (r_qeq_n (e + a) b c (Bool.and_eq_true_iff.mpr ⟨hb, heq⟩)).symm
  rw [h1, Rat.sub_eq_add_neg, Rat.add_assoc, Rat.add_neg_cancel, Rat.add_zero]
private theorem r_qsub_n (a b c e : Nat) (h : (Nat.ble 1 b && (e + c * b == a)) = true) :
    OfNat.ofNat (α := Rat) a / OfNat.ofNat b - OfNat.ofNat c = OfNat.ofNat e / OfNat.ofNat b := by
  have ⟨hb, heq⟩ := Bool.and_eq_true_iff.mp h
  have h1 : OfNat.ofNat (α := Rat) a / OfNat.ofNat b =
      OfNat.ofNat e / OfNat.ofNat b + OfNat.ofNat c := by
    rw [r_qadd_n e b c a (Bool.and_eq_true_iff.mpr ⟨hb, by
      rw [Nat.add_comm]; exact heq⟩)]
  rw [h1, Rat.sub_eq_add_neg, Rat.add_assoc, Rat.add_neg_cancel, Rat.add_zero]
private theorem r_le_of_eq {a b : Rat} (h : a = b) : a ≤ b := h ▸ Rat.le_refl
private theorem r_sub_add_cancel (a b : Rat) : a - b + b = a := by
  rw [Rat.sub_eq_add_neg, Rat.add_assoc, Rat.neg_add_cancel, Rat.add_zero]
private theorem r_add_sub_cancel (a b : Rat) : a + b - b = a := by
  rw [Rat.sub_eq_add_neg, Rat.add_assoc, Rat.add_neg_cancel, Rat.add_zero]
private theorem r_add_sub_left (a b : Rat) : a + b - a = b := by
  rw [Rat.add_comm a b, r_add_sub_cancel]
private theorem r_scale_le {c x : Rat} (hc : c ≤ 1) (hx : 0 ≤ x) : c * x ≤ x := by
  have := r_mr hc hx; rwa [Rat.one_mul] at this
private theorem r_le_scale {c x : Rat} (hc : 1 ≤ c) (hx : 0 ≤ x) : x ≤ c * x := by
  have := r_mr hc hx; rwa [Rat.one_mul] at this
private theorem r_div_le_mul_of_ge {x d c : Rat} (hx : 0 ≤ x) (hd : 0 < d)
    (h1 : 1 ≤ c * d) : x / d ≤ c * x := by
  rw [rat_div_le_iff hd, show c * x * d = (c * d) * x by ac_rfl]; exact r_le_scale h1 hx
private theorem r_sub_mul (a b c : Rat) : (a - b) * c = a * c - b * c := by
  rw [Rat.sub_eq_add_neg, Rat.add_mul, Rat.neg_mul, ← Rat.sub_eq_add_neg]
private theorem r_mul_sub (a b c : Rat) : a * (b - c) = a * b - a * c := by
  rw [Rat.sub_eq_add_neg, Rat.mul_add, Rat.mul_neg, ← Rat.sub_eq_add_neg]
private theorem r_one_add_mul (c x : Rat) : x + c * x = (1 + c) * x := by
  rw [Rat.add_mul, Rat.one_mul]
private theorem r_one_sub_mul (c x : Rat) : x - c * x = (1 - c) * x := by
  rw [r_sub_mul, Rat.one_mul]
private theorem r_div_mul_cancel {a b : Rat} (hb : b ≠ 0) : a / b * b = a := by
  rw [Rat.div_def, Rat.mul_assoc, Rat.inv_mul_cancel _ hb, Rat.mul_one]
private theorem r_u64_nn : 0 ≤ u64 := Rat.le_of_lt u64_pos
private theorem r_eta_nn : 0 ≤ eta64 := Rat.le_of_lt eta64_pos
private theorem r_abs_nn {x : Rat} (hx : 0 ≤ x) : x.abs = x := by
  rw [rat_abs_eq, ite_eq_left hx]
private theorem r_abs_sub_le {a b : Rat} : (a - b).abs ≤ a.abs + b.abs := by
  have h := rat_abs_add_le a (-b)
  rwa [rat_abs_neg, ← Rat.sub_eq_add_neg] at h
private theorem r_abs_of_band {x e M d : Rat} (he : e.abs ≤ M)
    (hlo : e - d ≤ x) (hhi : x ≤ e + d) : x.abs ≤ M + d := by
  have ⟨he1, he2⟩ := rat_abs_le_iff.mp he
  refine rat_abs_le_iff.mpr ⟨?_, r_tr hhi (r_ar he2)⟩
  rw [Rat.neg_add, ← Rat.sub_eq_add_neg]; exact r_tr (r_sub_le he1 Rat.le_refl) hlo
private theorem r_two_mul (a : Rat) : 2 * a = a + a := by
  rw [← r_nadd 1 1 2 rfl, Rat.add_mul, Rat.one_mul]
private theorem r_sq_add_ge {a b : Rat} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    ratSq a + ratSq b ≤ ratSq (a + b) := by
  unfold ratSq; rw [Rat.add_mul, Rat.mul_add, Rat.mul_add, Rat.mul_comm b a,
    show a * a + a * b + (a * b + b * b) = (a * a + b * b) + (a * b + a * b) by ac_rfl]
  exact r_le_add_r (r_an (r_mn ha hb) (r_mn ha hb))
private theorem r_sq_lt_of_lt_nn {a b : Rat} (ha : 0 ≤ a) (h : a < b) : ratSq a < ratSq b := by
  have hba : 0 < b - a := by
    have := Rat.add_lt_add_right (c := -a).mpr h
    rwa [Rat.add_neg_cancel, ← Rat.sub_eq_add_neg] at this
  have hsum : 0 < b + a := r_lt_le (r_le_lt ha h) (r_le_add_r ha)
  have hprod : 0 < (b - a) * (b + a) := rat_mul_pos hba hsum
  have heq : (b - a) * (b + a) = ratSq b - ratSq a := by
    unfold ratSq; rw [r_sub_mul, Rat.mul_add, Rat.mul_add, Rat.mul_comm a b,
      Rat.sub_eq_add_neg, Rat.neg_add, ← Rat.add_assoc, Rat.add_assoc (b * b),
      Rat.add_neg_cancel, Rat.add_zero, ← Rat.sub_eq_add_neg]
  rw [heq] at hprod
  have := Rat.add_lt_add_right (c := ratSq a).mpr hprod
  rwa [Rat.zero_add, r_sub_add_cancel] at this
private theorem r_le_of_sq_le_nn {a b : Rat} (hb : 0 ≤ b) (h : ratSq a ≤ ratSq b) : a ≤ b := by
  by_cases hle : a ≤ b
  · exact hle
  · exact absurd h (Rat.not_le.mpr (r_sq_lt_of_lt_nn hb (r_lt_of_not_le hle)))
private theorem p2_le {a b : Int} (h : decide (a ≤ b) = true) : pow2Z a ≤ pow2Z b :=
  pow2Z_le_of_le (of_decide_eq_true h)
private theorem p2_one_le {b : Int} (h : decide (0 ≤ b) = true) : (1 : Rat) ≤ pow2Z b :=
  pow2Z_zero ▸ p2_le h
private theorem p2_le_one {a : Int} (h : decide (a ≤ 0) = true) : pow2Z a ≤ 1 :=
  pow2Z_zero ▸ p2_le h
private theorem p2_mul_le {x y : Rat} {a b c : Int} (hx0 : 0 ≤ x) (hy0 : 0 ≤ y)
    (hx : x ≤ pow2Z a) (hy : y ≤ pow2Z b) (hc : decide (a + b ≤ c) = true) : x * y ≤ pow2Z c :=
  r_tr (pow2Z_add a b ▸ rat_mul_le_mul hx0 hy0 hx hy) (p2_le hc)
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
private theorem r_dim20 {d : Nat} (hd : d ≤ bwenMaxDim) : (d : Rat) ≤ pow2Z 20 := by
  change (d : Rat) ≤ pow2Z ((20 : Nat) : Int)
  rw [pow2Z_ofNat_eq 20]; exact Rat.natCast_le_natCast.mpr hd
private theorem r_dim_u64 {d : Nat} (hd : d ≤ bwenMaxDim) : (d : Rat) * u64 ≤ pow2Z (-33) :=
  p2_mul_le r_nn r_u64_nn (r_dim20 hd) Rat.le_refl rfl
private theorem r_dim_eta {d : Nat} (hd : d ≤ bwenMaxDim) : (d : Rat) * eta64 ≤ pow2Z (-1055) :=
  p2_mul_le r_nn r_eta_nn (r_dim20 hd) Rat.le_refl rfl
private theorem r_u64_le_frac (c k num den : Nat)
    (hck : Nat.ble c (2 ^ k) = true)
    (h1 : decide ((k : Int) + (-53) + (12 : Int) ≤ 0) = true)
    (h2 : (Nat.ble 1 den && Nat.ble den (num * 2 ^ 12)) = true) :
    OfNat.ofNat (α := Rat) c * u64 ≤ OfNat.ofNat num / OfNat.ofNat den := by
  have hc : (c : Rat) ≤ pow2Z (k : Int) := by
    rw [pow2Z_ofNat_eq k]; exact Rat.natCast_le_natCast.mpr (Nat.le_of_ble_eq_true hck)
  have hm := p2_mul_le (c := (k : Int) + (-53)) r_nn r_u64_nn hc Rat.le_refl
    (decide_eq_true (Int.le_refl _))
  exact r_tr hm (p2_le_frac _ 12 num den h1 h2)
private theorem r_eta_mul_le_p2 (c k : Nat) (b : Int)
    (hck : Nat.ble c (2 ^ k) = true) (hab : decide ((k : Int) + (-1075) ≤ b) = true) :
    OfNat.ofNat (α := Rat) c * eta64 ≤ pow2Z b := p2_nat_mul_le c k (-1075) b hck hab
private theorem r_eta_le_frac (c k num den : Nat)
    (hck : Nat.ble c (2 ^ k) = true)
    (h1 : decide ((k : Int) + (-1075) + (12 : Int) ≤ 0) = true)
    (h2 : (Nat.ble 1 den && Nat.ble den (num * 2 ^ 12)) = true) :
    OfNat.ofNat (α := Rat) c * eta64 ≤ OfNat.ofNat num / OfNat.ofNat den := by
  have hc : (c : Rat) ≤ pow2Z (k : Int) := by
    rw [pow2Z_ofNat_eq k]; exact Rat.natCast_le_natCast.mpr (Nat.le_of_ble_eq_true hck)
  have hm := p2_mul_le (c := (k : Int) + (-1075)) r_nn r_eta_nn hc Rat.le_refl
    (decide_eq_true (Int.le_refl _))
  exact r_tr hm (p2_le_frac _ 12 num den h1 h2)

/-! ## 1. Pure Bounds for `bwen_group_conj_hi` & `bwen_dual_lower` -/

private theorem u64_4_le_one_div_8 : 4 * u64 ≤ (1 : Rat) / 8 :=
  r_u64_le_frac 4 2 1 8 rfl rfl rfl

private theorem u64_4_le_one_div_16 : 4 * u64 ≤ (1 : Rat) / 16 :=
  r_u64_le_frac 4 2 1 16 rfl rfl rfl

private theorem u64_4_le_one_div_32 : 4 * u64 ≤ (1 : Rat) / 32 :=
  r_u64_le_frac 4 2 1 32 rfl rfl rfl

public theorem regime_M_rHat_le_422 {n p : Nat} {B : BwenProblem n p} (R : BwenBoxRegime B) :
    R.M_rHat ≤ pow2Z 422 := by
  have hp20 := r_dim20 R.hDims.2.2.2
  have hXB : R.M_X * R.M_β ≤ pow2Z 400 :=
    p2_mul_le R.hMX R.hMβ R.hNoOverflow.1 R.hNoOverflow.2.2.1 rfl
  have hpXB : (p : Rat) * R.M_X * R.M_β ≤ pow2Z 420 := by
    rw [Rat.mul_assoc]; exact p2_mul_le r_nn (r_mn R.hMX R.hMβ) hp20 hXB rfl
  have hMr421 : R.M_r ≤ pow2Z 421 :=
    p2_sum_le (k := 420) R.hNoOverflow.2.1 hpXB rfl rfl rfl
  have hpu : 12 * (p : Rat) * u64 ≤ 1 / 2 := by
    rw [Rat.mul_assoc]
    exact r_tr (r_ml (r_dim_u64 R.hDims.2.2.2) r_nn)
      (r_tr (p2_nat_mul_le 12 4 (-33) (-29) rfl rfl) (p2_le_frac (-29) 1 1 2 rfl rfl))
  have hm1 : 12 * (p : Rat) * u64 * R.M_r ≤ pow2Z 420 := by
    refine r_tr (r_mr hpu R.M_r_nonneg) (r_tr (r_ml hMr421 (r_qnn 1 2 rfl)) ?_)
    rw [show pow2Z 421 = 2 * pow2Z 420 from pow2Z_add_one 420, ← Rat.mul_assoc,
      r_qmul_n 1 2 2 1 rfl, Rat.one_mul]
    exact Rat.le_refl
  have hpe : 6 * (p : Rat) * eta64 ≤ pow2Z 420 := by
    rw [Rat.mul_assoc]
    exact r_tr (r_ml (r_dim_eta R.hDims.2.2.2) r_nn) (p2_nat_mul_le 6 3 (-1055) 420 rfl rfl)
  have hδ : R.δ_rMax ≤ pow2Z 421 := p2_sum_le (k := 420) hm1 hpe rfl rfl rfl
  exact p2_sum_le (k := 421) hMr421 hδ rfl rfl rfl

private theorem regime_M_conj_le_868 {n p : Nat} {B : BwenProblem n p} (R : BwenBoxRegime B) :
    R.M_conj ≤ pow2Z 868 ∧ R.M_dfit ≤ pow2Z 866 := by
  have hn20 := r_dim20 R.hDims.2.1
  have hp20 := r_dim20 R.hDims.2.2.2
  have hMrH := regime_M_rHat_le_422 R
  have hnMX : (n : Rat) * R.M_X ≤ pow2Z 220 := p2_mul_le r_nn R.hMX hn20 R.hNoOverflow.1 rfl
  have hMdv : R.M_dual_v ≤ pow2Z 642 :=
    p2_mul_le (r_mn r_nn R.hMX) R.M_rHat_nonneg hnMX hMrH rfl
  have hMconj : R.M_conj ≤ pow2Z 868 := by
    have h1 : R.M_β * (R.M_dual_v + R.M_lam) ≤ pow2Z 843 :=
      p2_mul_le R.hMβ (r_an R.M_dual_v_nonneg R.hMlam) R.hNoOverflow.2.2.1
        (p2_sum1 642 hMdv R.hNoOverflow.2.2.2.1 rfl rfl) rfl
    have hB2 : ratSq R.M_β ≤ pow2Z 400 :=
      p2_mul_le R.hMβ R.hMβ R.hNoOverflow.2.2.1 R.hNoOverflow.2.2.1 rfl
    have h2 : R.M_ρ * ratSq R.M_β ≤ pow2Z 600 :=
      p2_mul_le R.hMρ (ratSq_nonneg _) R.hNoOverflow.2.2.2.2.1 hB2 rfl
    exact p2_mul_le r_nn
      (r_an (r_mn R.hMβ (r_an R.M_dual_v_nonneg R.hMlam)) (r_mn R.hMρ (ratSq_nonneg _)))
      hp20 (p2_sum1 843 h1 h2 rfl rfl) rfl
  have hMdfit : R.M_dfit ≤ pow2Z 866 := by
    have h1 : R.M_y * R.M_rHat ≤ pow2Z 622 :=
      p2_mul_le R.hMy R.M_rHat_nonneg R.hNoOverflow.2.1 hMrH rfl
    have h2 : ratSq R.M_rHat ≤ pow2Z 844 :=
      p2_mul_le R.M_rHat_nonneg R.M_rHat_nonneg hMrH hMrH rfl
    exact p2_mul_le r_nn (r_an (r_mn R.hMy R.M_rHat_nonneg) (ratSq_nonneg _))
      hn20 (p2_sum1 844 h1 h2 rfl rfl) rfl
  exact ⟨hMconj, hMdfit⟩

/-- Pure square-root-free square upper bound directly from `f64SqrtHiCompSpec`! -/
private theorem f64Sqrt_sq_ub {x r : BitVec 64}
    (hxNN : 0 ≤ f64ValRat x) (hrNN : 0 ≤ f64ValRat r)
    (hSqrtUb : ∀ B : Rat, 0 ≤ B → f64ValRat x ≤ ratSq B →
      f64ValRat r ≤ (1 + 8 * u64) * B + 8 * eta64) :
    ratSq (f64ValRat r) ≤ (5 / 4) * f64ValRat x + 256 * eta64 := by
  by_cases hle : ratSq (f64ValRat r) ≤ (5 / 4) * f64ValRat x + 256 * eta64
  · exact hle
  · exfalso
    have hgt : (5 / 4) * f64ValRat x + 256 * eta64 < ratSq (f64ValRat r) := r_lt_of_not_le hle
    let B : Rat := (15 / 16) * f64ValRat r
    have hB0 : 0 ≤ B := r_mn (r_qnn 15 16 rfl) hrNN
    have hBsq : f64ValRat x ≤ ratSq B := by
      have heq : ratSq B = (225 / 256) * ratSq (f64ValRat r) := by
        dsimp only [B]; unfold ratSq
        rw [show (15 / 16 : Rat) * f64ValRat r * ((15 / 16) * f64ValRat r) =
          ((15 / 16) * (15 / 16)) * (f64ValRat r * f64ValRat r) by ac_rfl,
          r_qmul_q 15 16 15 16 225 256 rfl]
      have h1 : (5 / 4) * f64ValRat x ≤ ratSq (f64ValRat r) :=
        r_tr (r_le_add_r (r_mn r_nn r_eta_nn)) (Rat.le_of_lt hgt)
      have h2 := r_ml h1 (r_qnn 4 5 rfl)
      rw [← Rat.mul_assoc, r_qmul_q_n 4 5 5 4 1 rfl, Rat.one_mul] at h2
      rw [heq]; exact r_tr h2 (r_mr (r_qle 4 5 225 256 rfl) (ratSq_nonneg _))
    have hrLe := hSqrtUb B hB0 hBsq
    have hu8 : 8 * u64 ≤ (1 : Rat) / 30 := r_u64_le_frac 8 3 1 30 rfl rfl rfl
    have hcoeff : (1 + 8 * u64) * (15 / 16) ≤ (31 : Rat) / 32 := by
      have h1 := r_mr (r_al (c := 1) hu8) (r_qnn 15 16 rfl)
      rw [r_nadd_q 1 1 30 31 rfl] at h1
      exact r_tr h1 (r_qmul_q_le 31 30 15 16 31 32 rfl)
    have h31 : f64ValRat r ≤ (31 / 32) * f64ValRat r + 8 * eta64 := by
      dsimp only [B] at hrLe; rw [← Rat.mul_assoc] at hrLe
      exact r_tr hrLe (r_ar (r_mr hcoeff hrNN))
    have hrSmall : f64ValRat r ≤ 256 * eta64 := by
      have h1 := r_sub_le h31 (Rat.le_refl (a := (31 / 32) * f64ValRat r))
      rw [r_add_sub_left, r_one_sub_mul, r_nsub_q 1 31 32 1 rfl] at h1
      have h2 := r_ml h1 (r_n0 32)
      rw [← Rat.mul_assoc, r_nmul_q 32 1 32 1 rfl, Rat.one_mul,
        ← Rat.mul_assoc, r_nmul 32 8 256 rfl] at h2
      exact h2
    have hsqSmall : ratSq (f64ValRat r) ≤ 256 * eta64 := by
      have h1 : ratSq (f64ValRat r) ≤ (256 * eta64) * (256 * eta64) :=
        rat_mul_le_mul hrNN hrNN hrSmall hrSmall
      exact r_tr h1 (r_scale_le (r_tr (r_eta_mul_le_p2 256 8 (-1067) rfl rfl) (p2_le_one rfl))
        (r_mn r_nn r_eta_nn))
    exact Rat.not_le.mpr hgt (r_tr hsqSmall (r_le_add_l (r_mn (r_qnn 5 4 rfl) hxNN)))

private theorem r_one_sub_round_ge_3_4 {x y : Rat} (hx0 : 0 ≤ x) (hx : x ≤ 1 / 8)
    (hy : 1 - x - 4 * u64 * (1 - x) - 4 * eta64 ≤ y) : (3 : Rat) / 4 ≤ y := by
  have hx1 : 0 ≤ 1 - x := r_sub_nn (r_tr hx (r_qle_n 1 8 1 rfl))
  have h1 : 4 * u64 * (1 - x) ≤ 1 / 16 := by
    have := r_tr (r_mr u64_4_le_one_div_16 hx1) (r_ml (r_sub_le_self hx0) (r_qnn 1 16 rfl))
    rwa [Rat.mul_one] at this
  have h2 : 4 * eta64 ≤ 1 / 16 := r_eta_le_frac 4 2 1 16 rfl rfl rfl
  have h3 : (3 : Rat) / 4 ≤ 1 - x - 4 * u64 * (1 - x) - 4 * eta64 := by
    have h4 := r_sub_le (r_sub_le (r_sub_le (Rat.le_refl (a := (1 : Rat))) hx) h1) h2
    have h5 : (1 : Rat) - 1 / 8 - 1 / 16 - 1 / 16 = 3 / 4 := by
      rw [Rat.sub_eq_add_neg, Rat.sub_eq_add_neg, Rat.sub_eq_add_neg, Rat.add_assoc,
        Rat.add_assoc, ← Rat.neg_add, ← Rat.neg_add, r_qadd_q 1 16 1 16 1 8 rfl,
        r_qadd_q 1 8 1 8 1 4 rfl, ← Rat.sub_eq_add_neg, r_nsub_q 1 1 4 3 rfl]
    rwa [h5] at h4
  exact r_tr h3 hy

/-- Pre-loop scalar chain bounds for `bwen_group_conj_hi_comp_wp`. -/

public theorem grpComp_scalar_chain {n : Nat} {M_rHat : Rat} {tauHi : BitVec 64}
    (hn1 : 1 ≤ n) (hnM : n ≤ bwenMaxDim) (hMrH0 : 0 ≤ M_rHat) (hMrH422 : M_rHat ≤ pow2Z 422)
    (htauNN : 0 ≤ f64ValRat tauHi)
    (htauSqUb : ratSq (f64ValRat tauHi) ≤ 2 * (n : Rat) * ratSq M_rHat + 300 * (n : Rat) * eta64) :
    ((n : Rat) * u64).abs ≤ pow2Z 950 ∧
    ((n : Rat) * (2 * eta64)).abs ≤ pow2Z 950 ∧
    ∀ nuHi : BitVec 64,
      (n : Rat) * u64 ≤ f64ValRat nuHi →
      f64ValRat nuHi ≤ (n : Rat) * u64 + 4 * u64 * ((n : Rat) * u64).abs + 4 * eta64 →
      (1 - f64ValRat nuHi).abs ≤ pow2Z 950 ∧
      ∀ denomLo : BitVec 64,
        1 - f64ValRat nuHi - 4 * u64 * (1 - f64ValRat nuHi).abs - 4 * eta64 ≤ f64ValRat denomLo →
        f64ValRat denomLo ≤ 1 - f64ValRat nuHi →
        (3 : Rat) / 4 ≤ f64ValRat denomLo ∧
        (f64ValRat nuHi / f64ValRat denomLo).abs ≤ pow2Z 950 ∧
        ∀ coeffHi : BitVec 64,
          f64ValRat nuHi / f64ValRat denomLo ≤ f64ValRat coeffHi →
          f64ValRat coeffHi ≤ f64ValRat nuHi / f64ValRat denomLo +
            4 * u64 * (f64ValRat nuHi / f64ValRat denomLo).abs + 4 * eta64 →
          0 ≤ f64ValRat coeffHi ∧ f64ValRat coeffHi ≤ (7 / 4) * (n : Rat) * u64 ∧
          (1 - f64ValRat coeffHi).abs ≤ pow2Z 950 ∧
          (f64ValRat coeffHi * f64ValRat tauHi).abs ≤ pow2Z 950 ∧
          ∀ nEtaHi : BitVec 64,
            (n : Rat) * (2 * eta64) ≤ f64ValRat nEtaHi →
            f64ValRat nEtaHi ≤ (n : Rat) * (2 * eta64) +
              4 * u64 * ((n : Rat) * (2 * eta64)).abs + 4 * eta64 →
            (f64ValRat nEtaHi / f64ValRat denomLo).abs ≤ pow2Z 950 ∧
            ∀ etaN : BitVec 64,
              f64ValRat nEtaHi / f64ValRat denomLo ≤ f64ValRat etaN →
              f64ValRat etaN ≤ f64ValRat nEtaHi / f64ValRat denomLo +
                4 * u64 * (f64ValRat nEtaHi / f64ValRat denomLo).abs + 4 * eta64 →
              0 ≤ f64ValRat etaN ∧ f64ValRat etaN ≤ 14 * (n : Rat) * eta64 ∧
              f64ValRat etaN ≤ pow2Z 450 ∧
              ∀ oneMcLo : BitVec 64,
                1 - f64ValRat coeffHi - 4 * u64 * (1 - f64ValRat coeffHi).abs - 4 * eta64 ≤
                  f64ValRat oneMcLo →
                f64ValRat oneMcLo ≤ 1 - f64ValRat coeffHi →
                (3 : Rat) / 4 ≤ f64ValRat oneMcLo ∧
                (1 / f64ValRat oneMcLo).abs ≤ pow2Z 950 ∧
                ∀ inv1mcHi : BitVec 64,
                  1 / f64ValRat oneMcLo ≤ f64ValRat inv1mcHi →
                  f64ValRat inv1mcHi ≤ 1 / f64ValRat oneMcLo +
                    4 * u64 * (1 / f64ValRat oneMcLo).abs + 4 * eta64 →
                  0 ≤ f64ValRat inv1mcHi ∧ f64ValRat inv1mcHi ≤ (3 : Rat) / 2 ∧
                  ∀ ctHi : BitVec 64,
                    f64ValRat coeffHi * f64ValRat tauHi ≤ f64ValRat ctHi →
                    f64ValRat ctHi ≤ f64ValRat coeffHi * f64ValRat tauHi +
                      4 * u64 * (f64ValRat coeffHi * f64ValRat tauHi).abs + 4 * eta64 →
                    0 ≤ f64ValRat ctHi ∧
                    f64ValRat ctHi ≤ 2 * (n : Rat) * u64 * f64ValRat tauHi + 4 * eta64 ∧
                    f64ValRat ctHi ≤ pow2Z 450 := by
  have hn1R : (1 : Rat) ≤ (n : Rat) := Rat.natCast_le_natCast.mpr hn1
  have hn20 := r_dim20 hnM
  have hnuNN0 : 0 ≤ (n : Rat) * u64 := r_mn r_nn r_u64_nn
  have hneNN0 : 0 ≤ (n : Rat) * eta64 := r_mn r_nn r_eta_nn
  have h2eNN : 0 ≤ 2 * eta64 := r_mn r_nn r_eta_nn
  have hn2eNN : 0 ≤ (n : Rat) * (2 * eta64) := r_mn r_nn h2eNN
  have hnu33 : (n : Rat) * u64 ≤ pow2Z (-33) := r_dim_u64 hnM
  have hne1055 : (n : Rat) * eta64 ≤ pow2Z (-1055) := r_dim_eta hnM
  have hne1054 : (n : Rat) * (2 * eta64) ≤ pow2Z (-1054) := by
    rw [show (n : Rat) * (2 * eta64) = 2 * ((n : Rat) * eta64) by ac_rfl]
    exact r_tr (r_ml hne1055 r_nn) (p2_nat_mul_le 2 1 (-1055) (-1054) rfl rfl)
  have he4Le : 4 * eta64 ≤ (1 / 16) * ((n : Rat) * u64) := by
    have h1 : 4 * eta64 ≤ pow2Z (-57) := r_eta_mul_le_p2 4 2 (-57) rfl rfl
    have h2 : pow2Z (-57) = (1 / 16) * u64 := by
      have h16 : (1 : Rat) / 16 = pow2Z (-4) := by
        rw [show (-4 : Int) = -((4 : Nat) : Int) from rfl, pow2Z_neg, pow2Z_ofNat_eq 4]; rfl
      unfold u64; rw [h16, ← pow2Z_add]; rfl
    rw [h2] at h1
    exact r_tr h1 (r_ml (r_le_scale hn1R r_u64_nn) (r_qnn 1 16 rfl))
  have htau440 : f64ValRat tauHi ≤ pow2Z 440 := by
    refine r_le_of_sq_le_nn (Rat.le_of_lt (pow2Z_pos 440)) ?_
    have h880 : ratSq (pow2Z 440) = pow2Z 880 := by unfold ratSq; rw [← pow2Z_add]; rfl
    rw [h880]
    have hMrSq : ratSq M_rHat ≤ pow2Z 844 := p2_mul_le hMrH0 hMrH0 hMrH422 hMrH422 rfl
    have h1 : 2 * (n : Rat) * ratSq M_rHat ≤ pow2Z 865 := by
      rw [Rat.mul_assoc]
      exact r_tr (r_ml (p2_mul_le r_nn (ratSq_nonneg _) hn20 hMrSq rfl) r_nn)
        (p2_nat_mul_le 2 1 864 865 rfl rfl)
    have h2 : 300 * (n : Rat) * eta64 ≤ pow2Z 865 := by
      rw [Rat.mul_assoc]
      exact r_tr (r_ml hne1055 r_nn) (p2_nat_mul_le 300 9 (-1055) 865 rfl rfl)
    exact r_tr htauSqUb (p2_sum_le (k := 865) h1 h2 rfl rfl rfl)
  have h33le : pow2Z (-33) ≤ (1 : Rat) / 16 := p2_le_frac (-33) 4 1 16 rfl rfl
  have hnu16 : (n : Rat) * u64 ≤ 1 / 16 := r_tr hnu33 h33le
  have h1le950 : (1 : Rat) ≤ pow2Z 950 := p2_one_le rfl
  refine ⟨by rw [r_abs_nn hnuNN0]; exact r_tr hnu33 (p2_le rfl),
    by rw [r_abs_nn hn2eNN]; exact r_tr hne1054 (p2_le rfl), fun nuHi hnuGe hnuLe => ?_⟩
  rw [r_abs_nn hnuNN0] at hnuLe
  have hnuNN : 0 ≤ f64ValRat nuHi := r_tr hnuNN0 hnuGe
  have hnuUb : f64ValRat nuHi ≤ (19 / 16) * ((n : Rat) * u64) := by
    have h1 := r_tr hnuLe (r_add3_le Rat.le_refl (r_mr u64_4_le_one_div_8 hnuNN0) he4Le)
    rw [r_one_add_mul, r_nadd_q 1 1 8 9 rfl, ← Rat.add_mul] at h1
    exact r_tr h1 (r_mr (r_qadd_q_le 9 8 1 16 19 16 rfl) hnuNN0)
  have hnu8 : f64ValRat nuHi ≤ 1 / 8 :=
    r_tr hnuUb (r_tr (r_ml hnu16 (r_qnn 19 16 rfl)) (r_qmul_q_le 19 16 1 16 1 8 rfl))
  have h1mnuNN : 0 ≤ 1 - f64ValRat nuHi := r_sub_nn (r_tr hnu8 (r_qle_n 1 8 1 rfl))
  refine ⟨by rw [r_abs_nn h1mnuNN]; exact r_tr (r_sub_le_self hnuNN) h1le950,
    fun denomLo hdenGe _ => ?_⟩
  rw [r_abs_nn h1mnuNN] at hdenGe
  have hden34 : (3 : Rat) / 4 ≤ f64ValRat denomLo := r_one_sub_round_ge_3_4 hnuNN hnu8 hdenGe
  have hdenPos : 0 < f64ValRat denomLo := r_lt_le (r_qpos 3 4 rfl) hden34
  have hdivNN : 0 ≤ f64ValRat nuHi / f64ValRat denomLo := rat_div_nonneg hnuNN hdenPos
  have hdivUb : f64ValRat nuHi / f64ValRat denomLo ≤ (4 / 3) * f64ValRat nuHi :=
    r_div_le_mul_of_ge hnuNN hdenPos (r_tr (r_le_of_eq (r_qmul_q_n 4 3 3 4 1 rfl).symm)
      (r_ml hden34 (r_qnn 4 3 rfl)))
  have hdivLe1 : f64ValRat nuHi / f64ValRat denomLo ≤ 1 :=
    r_tr hdivUb (r_tr (r_ml hnu8 (r_qnn 4 3 rfl)) (r_qmul_q_le_n 4 3 1 8 1 rfl))
  refine ⟨hden34, by rw [r_abs_nn hdivNN]; exact r_tr hdivLe1 h1le950,
    fun coeffHi hcGe hcLe => ?_⟩
  rw [r_abs_nn hdivNN] at hcLe
  have hcNN : 0 ≤ f64ValRat coeffHi := r_tr hdivNN hcGe
  have hcUb : f64ValRat coeffHi ≤ (7 / 4) * (n : Rat) * u64 := by
    have h1 : f64ValRat nuHi / f64ValRat denomLo ≤ (19 / 12) * ((n : Rat) * u64) := by
      have hA := r_tr hdivUb (r_ml hnuUb (r_qnn 4 3 rfl))
      rw [← Rat.mul_assoc] at hA
      exact r_tr hA (r_mr (r_qmul_q_le 4 3 19 16 19 12 rfl) hnuNN0)
    have h2 := r_tr hcLe (r_add3_le Rat.le_refl (r_mr u64_4_le_one_div_16 hdivNN) he4Le)
    rw [r_one_add_mul, r_nadd_q 1 1 16 17 rfl] at h2
    have h3 := r_tr h2 (r_ar (r_ml h1 (r_qnn 17 16 rfl)))
    rw [← Rat.mul_assoc, r_qmul_q 17 16 19 12 323 192 rfl, ← Rat.add_mul] at h3
    rw [Rat.mul_assoc]
    exact r_tr h3 (r_mr (r_qadd_q_le 323 192 1 16 7 4 rfl) hnuNN0)
  have hcTiny : f64ValRat coeffHi ≤ (1 : Rat) / 8 := by
    rw [Rat.mul_assoc] at hcUb
    exact r_tr hcUb (r_tr (r_ml hnu16 (r_qnn 7 4 rfl)) (r_qmul_q_le 7 4 1 16 1 8 rfl))
  have h1mcNN : 0 ≤ 1 - f64ValRat coeffHi := r_sub_nn (r_tr hcTiny (r_qle_n 1 8 1 rfl))
  have hctProd : f64ValRat coeffHi * f64ValRat tauHi ≤ pow2Z 440 :=
    r_tr (r_scale_le (r_tr hcTiny (r_qle_n 1 8 1 rfl)) htauNN) htau440
  refine ⟨hcNN, hcUb, by rw [r_abs_nn h1mcNN]; exact r_tr (r_sub_le_self hcNN) h1le950,
    by rw [r_abs_nn (r_mn hcNN htauNN)]; exact r_tr hctProd (p2_le rfl),
    fun nEtaHi hneGe hneLe => ?_⟩
  rw [r_abs_nn hn2eNN] at hneLe
  have hneNN : 0 ≤ f64ValRat nEtaHi := r_tr hn2eNN hneGe
  have h4eLeN : 4 * eta64 ≤ 4 * ((n : Rat) * eta64) := r_ml (r_le_scale hn1R r_eta_nn) r_nn
  have hneUb : f64ValRat nEtaHi ≤ 7 * (n : Rat) * eta64 := by
    have h1 := r_tr hneLe (r_add3_le Rat.le_refl (r_mr u64_4_le_one_div_8 hn2eNN) h4eLeN)
    rw [show (n : Rat) * (2 * eta64) = 2 * ((n : Rat) * eta64) by ac_rfl,
      ← Rat.mul_assoc (1 / 8), ← Rat.add_mul, ← Rat.add_mul] at h1
    rw [Rat.mul_assoc]
    have hc : (2 : Rat) + 1 / 8 * 2 + 4 ≤ 7 := by
      have hA : (1 / 8 : Rat) * 2 ≤ 1 := r_qmul_n_le 1 8 2 1 rfl
      have hB := r_ar (c := 4) (r_al (c := 2) hA)
      rwa [r_nadd 2 1 3 rfl, r_nadd 3 4 7 rfl] at hB
    exact r_tr h1 (r_mr hc hneNN0)
  have heDivNN : 0 ≤ f64ValRat nEtaHi / f64ValRat denomLo := rat_div_nonneg hneNN hdenPos
  have heDivUb : f64ValRat nEtaHi / f64ValRat denomLo ≤ (4 / 3) * f64ValRat nEtaHi :=
    r_div_le_mul_of_ge hneNN hdenPos (r_tr (r_le_of_eq (r_qmul_q_n 4 3 3 4 1 rfl).symm)
      (r_ml hden34 (r_qnn 4 3 rfl)))
  have heDiv10 : f64ValRat nEtaHi / f64ValRat denomLo ≤ (28 / 3) * ((n : Rat) * eta64) := by
    have h1 := r_tr heDivUb (r_ml hneUb (r_qnn 4 3 rfl))
    rw [Rat.mul_assoc, ← Rat.mul_assoc (4 / 3)] at h1
    exact r_tr h1 (r_mr (r_qmul_n_le_q 4 3 7 28 3 rfl) hneNN0)
  have heDiv445 : f64ValRat nEtaHi / f64ValRat denomLo ≤ pow2Z 445 :=
    r_tr heDiv10 (r_tr (r_mr (r_qle_n 28 3 10 rfl) hneNN0)
      (r_tr (r_ml hne1055 r_nn) (p2_nat_mul_le 10 4 (-1055) 445 rfl rfl)))
  refine ⟨by rw [r_abs_nn heDivNN]; exact r_tr heDiv445 (p2_le rfl),
    fun etaN hetaGe hetaLe => ?_⟩
  rw [r_abs_nn heDivNN] at hetaLe
  have hetaNN : 0 ≤ f64ValRat etaN := r_tr heDivNN hetaGe
  have hetaUb : f64ValRat etaN ≤ 14 * (n : Rat) * eta64 := by
    have h1 := r_tr hetaLe (r_add3_le Rat.le_refl (r_mr u64_4_le_one_div_16 heDivNN) h4eLeN)
    rw [r_one_add_mul, r_nadd_q 1 1 16 17 rfl] at h1
    have h2 := r_tr h1 (r_ar (r_ml heDiv10 (r_qnn 17 16 rfl)))
    rw [← Rat.mul_assoc, r_qmul_q 17 16 28 3 119 12 rfl, ← Rat.add_mul,
      r_qadd_n 119 12 4 167 rfl] at h2
    rw [Rat.mul_assoc]
    exact r_tr h2 (r_mr (r_qle_n 167 12 14 rfl) hneNN0)
  have heta450 : f64ValRat etaN ≤ pow2Z 450 := by
    rw [Rat.mul_assoc] at hetaUb
    exact r_tr hetaUb (r_tr (r_ml hne1055 r_nn) (p2_nat_mul_le 14 4 (-1055) 450 rfl rfl))
  refine ⟨hetaNN, hetaUb, heta450, fun oneMcLo homcGe _ => ?_⟩
  rw [r_abs_nn h1mcNN] at homcGe
  have homc34 : (3 : Rat) / 4 ≤ f64ValRat oneMcLo := r_one_sub_round_ge_3_4 hcNN hcTiny homcGe
  have homcPos : 0 < f64ValRat oneMcLo := r_lt_le (r_qpos 3 4 rfl) homc34
  have hinvDivNN : 0 ≤ 1 / f64ValRat oneMcLo := rat_div_nonneg r_nn homcPos
  have hinvDivUb : 1 / f64ValRat oneMcLo ≤ (4 : Rat) / 3 := by
    rw [rat_div_le_iff homcPos]
    exact r_tr (r_le_of_eq (r_qmul_q_n 4 3 3 4 1 rfl).symm) (r_ml homc34 (r_qnn 4 3 rfl))
  have hinvDiv950 : 1 / f64ValRat oneMcLo ≤ pow2Z 950 :=
    r_tr hinvDivUb (r_tr (r_qle_n 4 3 2 rfl)
      (r_tr (show (2 : Rat) ≤ pow2Z 1 by
        rw [show pow2Z 1 = 2 * pow2Z 0 from pow2Z_add_one 0, pow2Z_zero, Rat.mul_one]
        exact Rat.le_refl) (p2_le rfl)))
  refine ⟨homc34, by rw [r_abs_nn hinvDivNN]; exact hinvDiv950, fun inv1mcHi hinvGe hinvLe => ?_⟩
  rw [r_abs_nn hinvDivNN] at hinvLe
  have hinvNN : 0 ≤ f64ValRat inv1mcHi := r_tr hinvDivNN hinvGe
  have hinv32 : f64ValRat inv1mcHi ≤ (3 : Rat) / 2 := by
    have h1 := r_tr hinvLe (r_add3_le Rat.le_refl (r_mr u64_4_le_one_div_16 hinvDivNN)
      (r_eta_le_frac 4 2 1 12 rfl rfl rfl))
    rw [r_one_add_mul, r_nadd_q 1 1 16 17 rfl] at h1
    have h2 := r_tr h1 (r_ar (r_ml hinvDivUb (r_qnn 17 16 rfl)))
    rw [r_qmul_q 17 16 4 3 17 12 rfl] at h2
    exact r_tr h2 (r_qadd_q_le 17 12 1 12 3 2 rfl)
  refine ⟨hinvNN, hinv32, fun ctHi hctGe hctLe => ?_⟩
  rw [r_abs_nn (r_mn hcNN htauNN)] at hctLe
  have hctNN : 0 ≤ f64ValRat ctHi := r_tr (r_mn hcNN htauNN) hctGe
  have hctUb : f64ValRat ctHi ≤ 2 * (n : Rat) * u64 * f64ValRat tauHi + 4 * eta64 := by
    have h1 := r_tr hctLe (r_ar (r_al (r_mr u64_4_le_one_div_8 (r_mn hcNN htauNN))))
    rw [r_one_add_mul, r_nadd_q 1 1 8 9 rfl] at h1
    have h2 := r_tr h1 (r_ar (r_ml (r_mr hcUb htauNN) (r_qnn 9 8 rfl)))
    rw [show (9 / 8 : Rat) * ((7 / 4) * (n : Rat) * u64 * f64ValRat tauHi) =
      ((9 / 8) * (7 / 4)) * ((n : Rat) * u64 * f64ValRat tauHi) by ac_rfl] at h2
    have h3 : ((9 / 8 : Rat) * (7 / 4)) * ((n : Rat) * u64 * f64ValRat tauHi) ≤
        2 * (n : Rat) * u64 * f64ValRat tauHi := by
      rw [show 2 * (n : Rat) * u64 * f64ValRat tauHi = 2 * ((n : Rat) * u64 * f64ValRat tauHi)
        by ac_rfl]
      exact r_mr (r_qmul_q_le_n 9 8 7 4 2 rfl) (r_mn hnuNN0 htauNN)
    exact r_tr h2 (r_ar h3)
  have hct450 : f64ValRat ctHi ≤ pow2Z 450 := by
    have h1 : 2 * (n : Rat) * u64 * f64ValRat tauHi ≤ pow2Z 440 := by
      have h2nu : 2 * (n : Rat) * u64 ≤ 1 := by
        rw [Rat.mul_assoc, Rat.mul_comm 2]; exact r_tr (r_mr hnu16 r_nn) (r_qmul_n_le 1 16 2 1 rfl)
      exact r_tr (r_scale_le h2nu htauNN) htau440
    exact r_tr hctUb (p2_sum_le (k := 440) h1 (r_eta_mul_le_p2 4 2 440 rfl rfl) rfl rfl rfl)
  exact ⟨hctNN, hctUb, hct450⟩

private theorem grpComp_fast_path_exists_Ca {n : Nat} {M_X M_rHat : Rat}
    {a20 inv1mcHi ctHi etaN tauHi : BitVec 64}
    (hn1R : (1 : Rat) ≤ (n : Rat)) (hMX0 : 0 ≤ M_X) (hMrH0 : 0 ≤ M_rHat)
    (htauSqUb : ratSq (f64ValRat tauHi) ≤ 2 * (n : Rat) * ratSq M_rHat + 300 * (n : Rat) * eta64)
    (hinvNN : 0 ≤ f64ValRat inv1mcHi) (ha2NN : 0 ≤ f64ValRat a20) (hetaNN : 0 ≤ f64ValRat etaN)
    (hctUb : f64ValRat ctHi ≤ 2 * (n : Rat) * u64 * f64ValRat tauHi + 4 * eta64)
    (hInvProd : f64ValRat inv1mcHi * (f64ValRat a20 + f64ValRat etaN) ≤
      2 * (n : Rat) * ratSq M_X + 24 * (n : Rat) * eta64) :
    ∃ Ca : Rat, 0 ≤ Ca ∧
      f64ValRat inv1mcHi * (f64ValRat a20 + f64ValRat etaN) ≤ ratSq Ca ∧
      2 * f64ValRat ctHi * Ca ≤
        9 * (n : Rat) * (n : Rat) * u64 * M_X * M_rHat +
        75 * (n : Rat) * (n : Rat) * u64 * (M_X + M_rHat + 1) * pow2Z (-537) +
        4 * (n : Rat) * eta64 := by
  have hp537 := pow2Z_pos (-537)
  have hp537NN : 0 ≤ pow2Z (-537) := Rat.le_of_lt hp537
  have hEtaSq : eta64 = (1 / 2) * ratSq (pow2Z (-537)) := by
    unfold ratSq eta64
    rw [← pow2Z_add, show (-537 : Int) + (-537) = (-1075) + 1 from of_decide_eq_true rfl,
      pow2Z_add_one, ← Rat.mul_assoc, r_qmul_n 1 2 2 1 rfl, Rat.one_mul]
  have hnn : 0 ≤ (n : Rat) * (n : Rat) * u64 := r_mn (r_mn r_nn r_nn) r_u64_nn
  have h3NN : 0 ≤ (n : Rat) * eta64 := r_mn r_nn r_eta_nn
  by_cases hSmall : f64ValRat tauHi ≤ pow2Z (-537)
  · let Ca : Rat := 2 * (n : Rat) * M_X + 6 * (n : Rat) * pow2Z (-537)
    have hCa0 : 0 ≤ Ca :=
      r_an (r_mn (r_mn r_nn r_nn) hMX0) (r_mn (r_mn r_nn r_nn) hp537NN)
    have hCaSq : f64ValRat inv1mcHi * (f64ValRat a20 + f64ValRat etaN) ≤ ratSq Ca := by
      have hnSq : (n : Rat) ≤ ratSq (n : Rat) := r_le_scale hn1R r_nn
      have h1 : ratSq (2 * (n : Rat) * M_X) + ratSq (6 * (n : Rat) * pow2Z (-537)) ≤ ratSq Ca :=
        r_sq_add_ge (r_mn (r_mn r_nn r_nn) hMX0) (r_mn (r_mn r_nn r_nn) hp537NN)
      have hA : 2 * (n : Rat) * ratSq M_X ≤ ratSq (2 * (n : Rat) * M_X) := by
        have hEq : ratSq (2 * (n : Rat) * M_X) = 4 * (ratSq (n : Rat) * ratSq M_X) := by
          unfold ratSq; rw [show (2 : Rat) * (n : Rat) * M_X * (2 * (n : Rat) * M_X) =
            (2 * 2) * ((n : Rat) * (n : Rat) * (M_X * M_X)) by ac_rfl,
            r_nmul 2 2 4 rfl]
        rw [hEq, Rat.mul_assoc]
        exact r_tr (r_mr (r_nle 2 4 rfl) (r_mn r_nn (ratSq_nonneg _)))
          (r_ml (r_mr hnSq (ratSq_nonneg _)) r_nn)
      have hB : 24 * (n : Rat) * eta64 ≤ ratSq (6 * (n : Rat) * pow2Z (-537)) := by
        rw [hEtaSq, show 24 * (n : Rat) * ((1 / 2) * ratSq (pow2Z (-537))) =
          (24 * (1 / 2)) * ((n : Rat) * ratSq (pow2Z (-537))) by ac_rfl,
          r_nmul_q 24 1 2 12 rfl]
        have hEq : ratSq (6 * (n : Rat) * pow2Z (-537)) =
            36 * (ratSq (n : Rat) * ratSq (pow2Z (-537))) := by
          unfold ratSq
          rw [show (6 : Rat) * (n : Rat) * pow2Z (-537) * (6 * (n : Rat) * pow2Z (-537)) =
            (6 * 6) * ((n : Rat) * (n : Rat) * (pow2Z (-537) * pow2Z (-537))) by ac_rfl,
            r_nmul 6 6 36 rfl]
        rw [hEq]
        exact r_tr (r_mr (r_nle 12 36 rfl) (r_mn r_nn (ratSq_nonneg _)))
          (r_ml (r_mr hnSq (ratSq_nonneg _)) r_nn)
      exact r_tr hInvProd (r_tr (r_add_le hA hB) h1)
    refine ⟨Ca, hCa0, hCaSq, ?_⟩
    have hctS : f64ValRat ctHi ≤ 2 * (n : Rat) * u64 * pow2Z (-537) + 4 * eta64 :=
      r_tr hctUb (r_ar (r_ml hSmall (r_mn (r_mn r_nn r_nn) r_u64_nn)))
    have heLeU : 8 * eta64 ≤ 2 * (n : Rat) * u64 * pow2Z (-537) := by
      have h1 : 8 * eta64 ≤ pow2Z (-589) := r_eta_mul_le_p2 8 3 (-589) rfl rfl
      have h2 : pow2Z (-589) = 2 * u64 * pow2Z (-537) := by
        unfold u64
        rw [show (-589 : Int) = (-53) + (-537) + 1 from of_decide_eq_true rfl, pow2Z_add_one,
          pow2Z_add, Rat.mul_assoc]
      rw [h2] at h1
      rw [show 2 * (n : Rat) * u64 * pow2Z (-537) = (n : Rat) * (2 * u64 * pow2Z (-537))
        by ac_rfl]
      exact r_tr h1 (r_le_scale hn1R (r_mn (r_mn r_nn r_u64_nn) hp537NN))
    have hctS2 : 2 * f64ValRat ctHi ≤ 6 * (n : Rat) * u64 * pow2Z (-537) := by
      have h1 := r_ml hctS (r_n0 2)
      rw [Rat.mul_add, ← Rat.mul_assoc 2, ← Rat.mul_assoc 2, ← Rat.mul_assoc 2,
        r_nmul 2 2 4 rfl, ← Rat.mul_assoc 2 4, r_nmul 2 4 8 rfl] at h1
      have h2 := r_tr h1 (r_al heLeU)
      rw [show 4 * (n : Rat) * u64 * pow2Z (-537) + 2 * (n : Rat) * u64 * pow2Z (-537) =
        (4 + 2) * ((n : Rat) * u64 * pow2Z (-537)) by rw [Rat.add_mul]; ac_rfl,
        r_nadd 4 2 6 rfl] at h2
      rwa [show 6 * ((n : Rat) * u64 * pow2Z (-537)) = 6 * (n : Rat) * u64 * pow2Z (-537)
        by ac_rfl] at h2
    have hm2 := r_mr hctS2 hCa0
    have hExp : 6 * (n : Rat) * u64 * pow2Z (-537) * Ca =
        12 * ((n : Rat) * (n : Rat) * u64 * (M_X * pow2Z (-537))) +
        36 * ((n : Rat) * (n : Rat) * u64 * ratSq (pow2Z (-537))) := by
      dsimp only [Ca]; unfold ratSq; rw [Rat.mul_add]
      rw [show 6 * (n : Rat) * u64 * pow2Z (-537) * (2 * (n : Rat) * M_X) =
        (6 * 2) * ((n : Rat) * (n : Rat) * u64 * (M_X * pow2Z (-537))) by ac_rfl,
        show 6 * (n : Rat) * u64 * pow2Z (-537) * (6 * (n : Rat) * pow2Z (-537)) =
        (6 * 6) * ((n : Rat) * (n : Rat) * u64 * (pow2Z (-537) * pow2Z (-537))) by ac_rfl,
        r_nmul 6 2 12 rfl, r_nmul 6 6 36 rfl]
    rw [hExp] at hm2
    have hSqLe : ratSq (pow2Z (-537)) ≤ pow2Z (-537) := r_scale_le (p2_le_one rfl) hp537NN
    have hSum : 12 * ((n : Rat) * (n : Rat) * u64 * (M_X * pow2Z (-537))) +
        36 * ((n : Rat) * (n : Rat) * u64 * ratSq (pow2Z (-537))) ≤
        75 * (n : Rat) * (n : Rat) * u64 * (M_X + M_rHat + 1) * pow2Z (-537) := by
      have hA : 12 * ((n : Rat) * (n : Rat) * u64 * (M_X * pow2Z (-537))) ≤
          75 * ((n : Rat) * (n : Rat) * u64 * (M_X * pow2Z (-537))) :=
        r_mr (r_nle 12 75 rfl) (r_mn hnn (r_mn hMX0 hp537NN))
      have hB : 36 * ((n : Rat) * (n : Rat) * u64 * ratSq (pow2Z (-537))) ≤
          75 * ((n : Rat) * (n : Rat) * u64 * pow2Z (-537)) :=
        r_tr (r_ml (r_ml hSqLe hnn) r_nn) (r_mr (r_nle 36 75 rfl) (r_mn hnn hp537NN))
      have hC : 75 * ((n : Rat) * (n : Rat) * u64 * (M_X * pow2Z (-537))) +
          75 * ((n : Rat) * (n : Rat) * u64 * pow2Z (-537)) ≤
          75 * (n : Rat) * (n : Rat) * u64 * (M_X + M_rHat + 1) * pow2Z (-537) := by
        rw [show 75 * (n : Rat) * (n : Rat) * u64 * (M_X + M_rHat + 1) * pow2Z (-537) =
          (75 * ((n : Rat) * (n : Rat) * u64 * (M_X * pow2Z (-537))) +
           75 * ((n : Rat) * (n : Rat) * u64 * pow2Z (-537))) +
          75 * ((n : Rat) * (n : Rat) * u64 * (M_rHat * pow2Z (-537))) by
            rw [Rat.mul_add, Rat.mul_add, Rat.add_mul, Rat.add_mul, Rat.mul_one]; ac_rfl]
        exact r_le_add_r (r_mn r_nn (r_mn hnn (r_mn hMrH0 hp537NN)))
      exact r_tr (r_add_le hA hB) hC
    exact r_tr hm2 (r_tr hSum
      (r_tr (r_le_add_l (r_mn (r_mn (r_mn (r_mn (r_mn r_nn r_nn) r_nn) r_u64_nn) hMX0) hMrH0))
        (r_le_add_r (r_mn (r_mn r_nn r_nn) r_eta_nn))))
  · have htauGt : pow2Z (-537) < f64ValRat tauHi := r_lt_of_not_le hSmall
    have htauPos : 0 < f64ValRat tauHi := r_lt_le hp537 (Rat.le_of_lt htauGt)
    have htauNe : f64ValRat tauHi ≠ 0 := r_ne_of_pos htauPos
    let C : Rat :=
      2 * (n : Rat) * M_X * M_rHat + 18 * (n : Rat) * (M_X + M_rHat + 1) * pow2Z (-537)
    have hSumM0 : 0 ≤ M_X + M_rHat + 1 := r_an (r_an hMX0 hMrH0) r_nn
    have hC0 : 0 ≤ C := r_an (r_mn (r_mn (r_mn r_nn r_nn) hMX0) hMrH0)
      (r_mn (r_mn (r_mn r_nn r_nn) hSumM0) hp537NN)
    let Ca : Rat := C / f64ValRat tauHi
    have hCa0 : 0 ≤ Ca := rat_div_nonneg hC0 htauPos
    have hCaSq : f64ValRat inv1mcHi * (f64ValRat a20 + f64ValRat etaN) ≤ ratSq Ca := by
      have hratSqDiv : ratSq Ca = ratSq C / ratSq (f64ValRat tauHi) := by
        dsimp only [Ca]; unfold ratSq
        exact r_div_mul_div htauNe htauNe
      rw [hratSqDiv, rat_le_div_iff (show 0 < ratSq (f64ValRat tauHi) from
        rat_mul_pos htauPos htauPos)]
      have hLHS := rat_mul_le_mul (r_mn hinvNN (r_an ha2NN hetaNN)) (ratSq_nonneg _)
        hInvProd htauSqUb
      have hProdExp : (2 * (n : Rat) * ratSq M_X + 24 * (n : Rat) * eta64) *
          (2 * (n : Rat) * ratSq M_rHat + 300 * (n : Rat) * eta64) =
          4 * ratSq (n : Rat) * ratSq M_X * ratSq M_rHat +
          300 * (ratSq (n : Rat) * ratSq M_X * ratSq (pow2Z (-537))) +
          24 * (ratSq (n : Rat) * ratSq M_rHat * ratSq (pow2Z (-537))) +
          ratSq (n : Rat) * (1800 * ratSq (ratSq (pow2Z (-537)))) := by
        rw [hEtaSq]; unfold ratSq
        rw [Rat.add_mul, Rat.mul_add, Rat.mul_add]
        have h1 : 2 * (n : Rat) * (M_X * M_X) * (2 * (n : Rat) * (M_rHat * M_rHat)) =
            4 * ((n : Rat) * (n : Rat)) * (M_X * M_X) * (M_rHat * M_rHat) := by
          rw [show (2 : Rat) * (n : Rat) * (M_X * M_X) * (2 * (n : Rat) * (M_rHat * M_rHat)) =
            (2 * 2) * ((n : Rat) * (n : Rat)) * (M_X * M_X) * (M_rHat * M_rHat) by ac_rfl,
            r_nmul 2 2 4 rfl]
        have h2 : 2 * (n : Rat) * (M_X * M_X) *
            (300 * (n : Rat) * (1 / 2 * (pow2Z (-537) * pow2Z (-537)))) =
            300 * ((n : Rat) * (n : Rat) * (M_X * M_X) * (pow2Z (-537) * pow2Z (-537))) := by
          rw [show 2 * (n : Rat) * (M_X * M_X) *
            (300 * (n : Rat) * (1 / 2 * (pow2Z (-537) * pow2Z (-537)))) =
            (2 * (1 / 2)) * 300 *
              ((n : Rat) * (n : Rat) * (M_X * M_X) * (pow2Z (-537) * pow2Z (-537))) by ac_rfl,
            r_nmul_q 2 1 2 1 rfl, Rat.one_mul]
        have h3 : 24 * (n : Rat) * (1 / 2 * (pow2Z (-537) * pow2Z (-537))) *
            (2 * (n : Rat) * (M_rHat * M_rHat)) =
            24 * ((n : Rat) * (n : Rat) * (M_rHat * M_rHat) * (pow2Z (-537) * pow2Z (-537))) := by
          rw [show 24 * (n : Rat) * (1 / 2 * (pow2Z (-537) * pow2Z (-537))) *
            (2 * (n : Rat) * (M_rHat * M_rHat)) =
            24 * ((1 / 2) * 2) *
              ((n : Rat) * (n : Rat) * (M_rHat * M_rHat) * (pow2Z (-537) * pow2Z (-537))) by ac_rfl,
            r_qmul_n 1 2 2 1 rfl, Rat.mul_one]
        have h4 : 24 * (n : Rat) * (1 / 2 * (pow2Z (-537) * pow2Z (-537))) *
            (300 * (n : Rat) * (1 / 2 * (pow2Z (-537) * pow2Z (-537)))) =
            (n : Rat) * (n : Rat) *
              (1800 * (pow2Z (-537) * pow2Z (-537) * (pow2Z (-537) * pow2Z (-537)))) := by
          rw [show 24 * (n : Rat) * (1 / 2 * (pow2Z (-537) * pow2Z (-537))) *
            (300 * (n : Rat) * (1 / 2 * (pow2Z (-537) * pow2Z (-537)))) =
            (n : Rat) * (n : Rat) * (((24 * (1 / 2)) * (300 * (1 / 2))) *
              (pow2Z (-537) * pow2Z (-537) * (pow2Z (-537) * pow2Z (-537)))) by ac_rfl,
            r_nmul_q 24 1 2 12 rfl, r_nmul_q 300 1 2 150 rfl, r_nmul 12 150 1800 rfl]
        rw [h1, h2, h3, h4]; ac_rfl
      have h4th : 1800 * ratSq (ratSq (pow2Z (-537))) ≤ 324 * ratSq (pow2Z (-537)) := by
        have h1074 : ratSq (pow2Z (-537)) = pow2Z (-1074) := by unfold ratSq; rw [← pow2Z_add]; rfl
        have h1800 : 1800 * pow2Z (-1074) ≤ 324 :=
          r_tr (p2_nat_mul_le 1800 11 (-1074) 0 rfl rfl) (by rw [pow2Z_zero]; exact r_nle 1 324 rfl)
        unfold ratSq; rw [← Rat.mul_assoc]; change (1800 * ratSq (pow2Z (-537))) * _ ≤ _
        rw [h1074]; exact r_mr h1800 (ratSq_nonneg _)
      have hCsq : 4 * ratSq (n : Rat) * ratSq M_X * ratSq M_rHat +
          324 * (ratSq (n : Rat) * ratSq M_X * ratSq (pow2Z (-537))) +
          324 * (ratSq (n : Rat) * ratSq M_rHat * ratSq (pow2Z (-537))) +
          324 * (ratSq (n : Rat) * ratSq (pow2Z (-537))) ≤ ratSq C := by
        have h1 : ratSq (2 * (n : Rat) * M_X * M_rHat) +
            ratSq (18 * (n : Rat) * (M_X + M_rHat + 1) * pow2Z (-537)) ≤ ratSq C :=
          r_sq_add_ge (r_mn (r_mn (r_mn r_nn r_nn) hMX0) hMrH0)
            (r_mn (r_mn (r_mn r_nn r_nn) hSumM0) hp537NN)
        have h2 : ratSq M_X + ratSq M_rHat + 1 ≤ ratSq (M_X + M_rHat + 1) := by
          have hA := r_sq_add_ge hMX0 hMrH0
          have hB := r_sq_add_ge (r_an hMX0 hMrH0) (r_n0 1)
          rw [show ratSq (1 : Rat) = 1 from Rat.mul_one 1] at hB
          exact r_tr (r_ar hA) hB
        have hA : ratSq (2 * (n : Rat) * M_X * M_rHat) =
            4 * ratSq (n : Rat) * ratSq M_X * ratSq M_rHat := by
          unfold ratSq
          rw [show 2 * (n : Rat) * M_X * M_rHat * (2 * (n : Rat) * M_X * M_rHat) =
            (2 * 2) * ((n : Rat) * (n : Rat)) * (M_X * M_X) * (M_rHat * M_rHat) by ac_rfl,
            r_nmul 2 2 4 rfl]
        have hB : ratSq (18 * (n : Rat) * (M_X + M_rHat + 1) * pow2Z (-537)) =
            (324 * ratSq (n : Rat) * ratSq (pow2Z (-537))) * ratSq (M_X + M_rHat + 1) := by
          unfold ratSq
          rw [show 18 * (n : Rat) * (M_X + M_rHat + 1) * pow2Z (-537) *
            (18 * (n : Rat) * (M_X + M_rHat + 1) * pow2Z (-537)) =
            ((18 * 18) * ((n : Rat) * (n : Rat)) * (pow2Z (-537) * pow2Z (-537))) *
              ((M_X + M_rHat + 1) * (M_X + M_rHat + 1)) by ac_rfl,
            r_nmul 18 18 324 rfl]
        have hm := r_ml h2 (r_mn (r_mn (r_n0 324) (ratSq_nonneg (n : Rat)))
          (ratSq_nonneg (pow2Z (-537))))
        rw [← hB] at hm
        rw [Rat.mul_add, Rat.mul_add, Rat.mul_one] at hm
        have hLHS2 : 324 * (ratSq (n : Rat) * ratSq M_X * ratSq (pow2Z (-537))) +
            324 * (ratSq (n : Rat) * ratSq M_rHat * ratSq (pow2Z (-537))) +
            324 * (ratSq (n : Rat) * ratSq (pow2Z (-537))) =
            324 * ratSq (n : Rat) * ratSq (pow2Z (-537)) * ratSq M_X +
            324 * ratSq (n : Rat) * ratSq (pow2Z (-537)) * ratSq M_rHat +
            324 * ratSq (n : Rat) * ratSq (pow2Z (-537)) := by
          congr 1; · congr 1 <;> ac_rfl
          · ac_rfl
        rw [Rat.add_assoc, Rat.add_assoc,
          ← Rat.add_assoc (324 * (ratSq (n : Rat) * ratSq M_X * ratSq (pow2Z (-537)))),
          hLHS2, ← hA]
        exact r_tr (r_al hm) h1
      rw [hProdExp] at hLHS
      exact r_tr hLHS (r_tr (r_add_le
        (r_add3_le Rat.le_refl
          (r_mr (r_nle 300 324 rfl)
            (r_mn (r_mn (ratSq_nonneg _) (ratSq_nonneg _)) (ratSq_nonneg _)))
          (r_mr (r_nle 24 324 rfl)
            (r_mn (r_mn (ratSq_nonneg _) (ratSq_nonneg _)) (ratSq_nonneg _))))
        (by
          have h := r_ml h4th (ratSq_nonneg (n : Rat))
          rwa [show ratSq (n : Rat) * (324 * ratSq (pow2Z (-537))) =
            324 * (ratSq (n : Rat) * ratSq (pow2Z (-537))) by ac_rfl] at h)) hCsq)
    refine ⟨Ca, hCa0, hCaSq, ?_⟩
    have hCancel : 2 * (2 * (n : Rat) * u64 * f64ValRat tauHi) * Ca =
        4 * (n : Rat) * u64 * C := by
      dsimp only [Ca]
      rw [show 2 * (2 * (n : Rat) * u64 * f64ValRat tauHi) * (C / f64ValRat tauHi) =
        ((2 * 2) * (n : Rat) * u64) * (C / f64ValRat tauHi * f64ValRat tauHi) by ac_rfl,
        r_div_mul_cancel htauNe, r_nmul 2 2 4 rfl]
    have hEtaCaTight : 8 * eta64 * Ca ≤ (1 / 8) * ((n : Rat) * u64 * C) := by
      have h1 : 8 * eta64 / f64ValRat tauHi ≤ (1 / 8) * ((n : Rat) * u64) := by
        rw [rat_div_le_iff htauPos]
        have h8e : 8 * eta64 ≤ pow2Z (-593) := r_eta_mul_le_p2 8 3 (-593) rfl rfl
        have hlo : pow2Z (-593) ≤ (1 / 8) * ((n : Rat) * u64) * f64ValRat tauHi := by
          have h1' : pow2Z (-593) = (1 / 8) * u64 * pow2Z (-537) := by
            have h8 : (1 : Rat) / 8 = pow2Z (-3) := by
              rw [show (-3 : Int) = -((3 : Nat) : Int) from rfl, pow2Z_neg, pow2Z_ofNat_eq 3]; rfl
            unfold u64; rw [h8, ← pow2Z_add, ← pow2Z_add]; rfl
          rw [h1']
          have hm1 : (1 / 8) * u64 ≤ (1 / 8) * ((n : Rat) * u64) :=
            r_ml (r_le_scale hn1R r_u64_nn) (r_qnn 1 8 rfl)
          exact rat_mul_le_mul (r_mn (r_qnn 1 8 rfl) r_u64_nn) hp537NN hm1 (Rat.le_of_lt htauGt)
        exact r_tr h8e hlo
      have hm := r_mr h1 hC0
      rwa [show 8 * eta64 / f64ValRat tauHi * C = 8 * eta64 * Ca by
          dsimp only [Ca]; rw [Rat.div_def, Rat.div_def]; ac_rfl,
        show (1 / 8) * ((n : Rat) * u64) * C = (1 / 8) * ((n : Rat) * u64 * C) by ac_rfl] at hm
    have hct2 : 2 * f64ValRat ctHi ≤ 2 * (2 * (n : Rat) * u64 * f64ValRat tauHi) + 8 * eta64 := by
      have h := r_ml hctUb (r_n0 2)
      rwa [Rat.mul_add, ← Rat.mul_assoc 2 4, r_nmul 2 4 8 rfl] at h
    have hm := r_mr hct2 hCa0
    rw [Rat.add_mul, hCancel] at hm
    have hm2 := r_tr hm (r_al hEtaCaTight)
    rw [show 4 * (n : Rat) * u64 * C + 1 / 8 * ((n : Rat) * u64 * C) =
      (4 + 1 / 8) * ((n : Rat) * u64 * C) by rw [Rat.add_mul]; ac_rfl,
      r_nadd_q 4 1 8 33 rfl] at hm2
    have hExpC2 : (33 / 8) * ((n : Rat) * u64 * C) =
        (33 / 4) * ((n : Rat) * (n : Rat) * u64 * M_X * M_rHat) +
        (297 / 4) * ((n : Rat) * (n : Rat) * u64 * (M_X + M_rHat + 1) * pow2Z (-537)) := by
      dsimp only [C]; rw [Rat.mul_add, Rat.mul_add]
      have hA : (33 / 8 : Rat) * 2 = 33 / 4 := by
        rw [show (2 : Rat) = 2 / 1 from by
          have := r_qeq_n 2 1 2 rfl; exact this.symm, r_qmul_q 33 8 2 1 33 4 rfl]
      have hB : (33 / 8 : Rat) * 18 = 297 / 4 := by
        rw [show (18 : Rat) = 18 / 1 from by
          have := r_qeq_n 18 1 18 rfl; exact this.symm, r_qmul_q 33 8 18 1 297 4 rfl]
      rw [show 33 / 8 * ((n : Rat) * u64 * (2 * (n : Rat) * M_X * M_rHat)) =
        (33 / 8 * 2) * ((n : Rat) * (n : Rat) * u64 * M_X * M_rHat) by ac_rfl,
        show 33 / 8 * ((n : Rat) * u64 * (18 * (n : Rat) * (M_X + M_rHat + 1) * pow2Z (-537))) =
        (33 / 8 * 18) * ((n : Rat) * (n : Rat) * u64 * (M_X + M_rHat + 1) * pow2Z (-537)) by ac_rfl,
        hA, hB]
    rw [hExpC2] at hm2
    have h1 : (33 / 4) * ((n : Rat) * (n : Rat) * u64 * M_X * M_rHat) ≤
        9 * (n : Rat) * (n : Rat) * u64 * M_X * M_rHat := by
      rw [show 9 * (n : Rat) * (n : Rat) * u64 * M_X * M_rHat =
        9 * ((n : Rat) * (n : Rat) * u64 * M_X * M_rHat) by ac_rfl]
      exact r_mr (r_qle_n 33 4 9 rfl) (r_mn (r_mn hnn hMX0) hMrH0)
    have h2 : (297 / 4) * ((n : Rat) * (n : Rat) * u64 * (M_X + M_rHat + 1) * pow2Z (-537)) ≤
        75 * (n : Rat) * (n : Rat) * u64 * (M_X + M_rHat + 1) * pow2Z (-537) := by
      rw [show 75 * (n : Rat) * (n : Rat) * u64 * (M_X + M_rHat + 1) * pow2Z (-537) =
        75 * ((n : Rat) * (n : Rat) * u64 * (M_X + M_rHat + 1) * pow2Z (-537)) by ac_rfl]
      exact r_mr (r_qle_n 297 4 75 rfl) (r_mn (r_mn hnn hSumM0) hp537NN)
    exact r_tr hm2 (r_tr (r_add_le h1 h2) (r_le_add_r (r_mn (r_mn r_nn r_nn) r_eta_nn)))

/-- Fast-path error bound for `iv_dot_and_norm_f64` + `iv_norm_enclose_pair` (`hi' - lo' ≤ 2
δ_dual_v`). -/
public theorem grpComp_fast_path_width {n p : Nat} {B : BwenProblem n p} (R : BwenBoxRegime B)
    {j : Fin p} {θ : RVec n} {s0 a20 inv1mcHi ctHi etaN tauHi lo' hi' : BitVec 64}
    (hθBd : ∀ i : Fin n, (θ i).abs ≤ R.M_rHat)
    (_htauNN : 0 ≤ f64ValRat tauHi)
    (htauSqUb : ratSq (f64ValRat tauHi) ≤ 2 * (n : Rat) * ratSq R.M_rHat + 300 * (n : Rat) * eta64)
    (hinvNN : 0 ≤ f64ValRat inv1mcHi) (hinv32 : f64ValRat inv1mcHi ≤ (3 : Rat) / 2)
    (hetaNN : 0 ≤ f64ValRat etaN) (hetaUb : f64ValRat etaN ≤ 14 * (n : Rat) * eta64)
    (hctNN : 0 ≤ f64ValRat ctHi)
    (hctUb : f64ValRat ctHi ≤ 2 * (n : Rat) * u64 * f64ValRat tauHi + 4 * eta64)
    (ha2NN : 0 ≤ f64ValRat a20)
    (hS : ∃ d c_eta, d ≤ n ∧ c_eta ≤ (n : Rat) * ratPow (1 + u64) d ∧
      (f64ValRat s0 - dot (fun i => B.X i j) θ).abs ≤
        (ratPow (1 + u64) d - 1) * finSum (fun i => (B.X i j * θ i).abs) + c_eta * eta64)
    (hX : ∃ d c_eta, d ≤ n ∧ c_eta ≤ (n : Rat) * ratPow (1 + u64) d ∧
      (f64ValRat a20 - normSq (fun i => B.X i j)).abs ≤
        (ratPow (1 + u64) d - 1) * normSq (fun i => B.X i j) + c_eta * eta64) :
    (f64ValRat s0).abs ≤ pow2Z 880 ∧
    f64ValRat a20 + f64ValRat etaN ≤ pow2Z 880 ∧
    ((∀ Ca : Rat, 0 ≤ Ca → f64ValRat inv1mcHi * (f64ValRat a20 + f64ValRat etaN) ≤ ratSq Ca →
      let errBd := 2 * f64ValRat ctHi * Ca + 2 * f64ValRat etaN +
        16 * f64ValRat ctHi * pow2Z (-537) + 16 * eta64
      errBd ≤ pow2Z 880 →
      f64ValRat s0 - errBd - 4 * u64 * ((f64ValRat s0).abs + errBd) - 4 * eta64 ≤ f64ValRat lo' ∧
      f64ValRat hi' ≤ f64ValRat s0 + errBd + 4 * u64 * ((f64ValRat s0).abs + errBd) + 4 * eta64) →
      f64ValRat hi' - f64ValRat lo' ≤ 2 * R.δ_dual_v) := by
  have hn1 := R.hDims.1; have hnM := R.hDims.2.1
  have hn1R : (1 : Rat) ≤ (n : Rat) := Rat.natCast_le_natCast.mpr hn1
  have hn20 := r_dim20 hnM
  have hMrH0 := R.M_rHat_nonneg; have hMrH422 := regime_M_rHat_le_422 R
  have hMX0 := R.hMX; have hMX200 := R.hNoOverflow.1
  have hneNN : 0 ≤ (n : Rat) * eta64 := r_mn r_nn r_eta_nn
  have hne1055 : (n : Rat) * eta64 ≤ pow2Z (-1055) := r_dim_eta hnM
  have hAbsSum : finSum (fun i : Fin n => (B.X i j * θ i).abs) ≤ R.M_dual_v := by
    unfold BwenBoxRegime.M_dual_v
    rw [Rat.mul_assoc, ← finSum_const (n := n)]
    refine finSum_le fun i => ?_
    rw [rat_abs_mul]
    exact rat_mul_le_mul (rat_abs_nonneg _) (rat_abs_nonneg _) (R.hX i j) (hθBd i)
  have hNormX : normSq (fun i : Fin n => B.X i j) ≤ (n : Rat) * ratSq R.M_X := by
    unfold normSq; rw [← finSum_const (n := n)]
    refine finSum_le fun i =>
      rat_sq_le_sq_of_abs_le (by rw [r_abs_nn hMX0]; exact R.hX i j)
  have hDotAbs : (dot (fun i : Fin n => B.X i j) θ).abs ≤ R.M_dual_v := by
    unfold dot; have h1 := finSum_abs_le_l1 (fun i : Fin n => B.X i j * θ i)
    unfold l1Norm at h1; exact r_tr h1 hAbsSum
  have hs0Abs : (f64ValRat s0).abs ≤ 2 * R.M_dual_v + 2 * (n : Rat) * eta64 := by
    rcases hS with ⟨d, c_eta, hdLe, hcLe, hsErr⟩
    have hpow := ratPow_one_add_u64_le_5_4 (k := d) (Nat.le_trans hdLe hnM)
    have hpowSub : ratPow (1 + u64) d - 1 ≤ 1 :=
      r_tr (r_sub_le hpow Rat.le_refl)
        (r_tr (r_le_of_eq (r_qsub_n 5 4 1 1 rfl)) (r_qle_n 1 4 1 rfl))
    have hm1 := r_tr (r_mr hpowSub (finSum_nonneg fun _ => rat_abs_nonneg _))
      (by rw [Rat.one_mul]; exact hAbsSum)
    have hm2 : c_eta * eta64 ≤ 2 * (n : Rat) * eta64 := by
      have hA := r_tr hcLe (r_ml (r_tr hpow (r_qle_n 5 4 2 rfl)) r_nn)
      rw [Rat.mul_comm (n : Rat) 2] at hA; exact r_mr hA r_eta_nn
    have htri := rat_abs_add_le (f64ValRat s0 - dot (fun i => B.X i j) θ)
      (dot (fun i => B.X i j) θ)
    rw [r_sub_add_cancel] at htri
    have h1 := r_tr htri (r_add_le (r_tr hsErr (r_add_le hm1 hm2)) hDotAbs)
    rwa [show R.M_dual_v + 2 * (n : Rat) * eta64 + R.M_dual_v =
      2 * R.M_dual_v + 2 * (n : Rat) * eta64 by
        rw [r_two_mul R.M_dual_v]; ac_rfl] at h1
  have ha2Ub : f64ValRat a20 ≤ (5 / 4) * (n : Rat) * ratSq R.M_X + 2 * (n : Rat) * eta64 := by
    rcases hX with ⟨d, c_eta, hdLe, hcLe, hxErr⟩
    have hpow := ratPow_one_add_u64_le_5_4 (k := d) (Nat.le_trans hdLe hnM)
    have hpowSub : ratPow (1 + u64) d - 1 ≤ 1 / 4 := by
      have h1 := r_sub_le hpow (Rat.le_refl (a := (1 : Rat)))
      rwa [r_qsub_n 5 4 1 1 rfl] at h1
    have hm1 := r_mr hpowSub (normSq_nonneg (fun i => B.X i j))
    have hm2 : c_eta * eta64 ≤ 2 * (n : Rat) * eta64 := by
      have hA := r_tr hcLe (r_ml (r_tr hpow (r_qle_n 5 4 2 rfl)) r_nn)
      rw [Rat.mul_comm (n : Rat) 2] at hA; exact r_mr hA r_eta_nn
    have hhi := (rat_abs_le_iff.mp hxErr).2
    have h1 : f64ValRat a20 ≤ (5 / 4) * normSq (fun i => B.X i j) + 2 * (n : Rat) * eta64 := by
      have hA := r_ar (c := normSq (fun i => B.X i j)) (r_tr hhi (r_add_le hm1 hm2))
      rw [r_sub_add_cancel, show (1 / 4) * normSq (fun i => B.X i j) + 2 * (n : Rat) * eta64 +
        normSq (fun i => B.X i j) = (1 + 1 / 4) * normSq (fun i => B.X i j) +
        2 * (n : Rat) * eta64 by rw [Rat.add_mul, Rat.one_mul]; ac_rfl,
        r_nadd_q 1 1 4 5 rfl] at hA
      exact hA
    rw [Rat.mul_assoc]; exact r_tr h1 (r_ar (r_ml hNormX (r_qnn 5 4 rfl)))
  have hMdv642 : R.M_dual_v ≤ pow2Z 642 :=
    p2_mul_le (r_mn r_nn hMX0) hMrH0 (p2_mul_le (c := 220) r_nn hMX0 hn20 hMX200 rfl) hMrH422 rfl
  have hs0_880 : (f64ValRat s0).abs ≤ pow2Z 880 := by
    have h1 : 2 * R.M_dual_v ≤ pow2Z 643 :=
      r_tr (r_ml hMdv642 r_nn) (p2_nat_mul_le 2 1 642 643 rfl rfl)
    have h2 : 2 * (n : Rat) * eta64 ≤ pow2Z 643 := by
      rw [Rat.mul_assoc]
      exact r_tr (r_ml hne1055 r_nn) (p2_nat_mul_le 2 1 (-1055) 643 rfl rfl)
    exact r_tr hs0Abs (p2_sum_le (k := 643) h1 h2 rfl rfl rfl)
  have ha2Eta_880 : f64ValRat a20 + f64ValRat etaN ≤ pow2Z 880 := by
    have hX2 : (n : Rat) * ratSq R.M_X ≤ pow2Z 420 :=
      p2_mul_le r_nn (ratSq_nonneg _) hn20 (p2_mul_le (c := 400) hMX0 hMX0 hMX200 hMX200 rfl) rfl
    have h1 : (5 / 4) * (n : Rat) * ratSq R.M_X ≤ pow2Z 421 := by
      rw [Rat.mul_assoc]
      exact r_tr (r_ml hX2 (r_qnn 5 4 rfl))
        (r_tr (r_mr (r_qle_n 5 4 2 rfl) (Rat.le_of_lt (pow2Z_pos 420)))
          (p2_nat_mul_le 2 1 420 421 rfl rfl))
    have h2 : 16 * (n : Rat) * eta64 ≤ pow2Z 421 := by
      rw [Rat.mul_assoc]
      exact r_tr (r_ml hne1055 r_nn) (p2_nat_mul_le 16 4 (-1055) 421 rfl rfl)
    have hsum := r_add_le ha2Ub hetaUb
    rw [Rat.add_assoc, show 2 * (n : Rat) * eta64 + 14 * (n : Rat) * eta64 =
      (2 + 14) * (n : Rat) * eta64 by rw [Rat.add_mul, Rat.add_mul],
      r_nadd 2 14 16 rfl] at hsum
    exact r_tr hsum (p2_sum_le (k := 421) h1 h2 rfl rfl rfl)
  refine ⟨hs0_880, ha2Eta_880, fun hEnc => ?_⟩
  have hInvProd : f64ValRat inv1mcHi * (f64ValRat a20 + f64ValRat etaN) ≤
      2 * (n : Rat) * ratSq R.M_X + 24 * (n : Rat) * eta64 := by
    have h1 := r_mr hinv32 (r_an ha2NN hetaNN)
    have h2 := r_add_le ha2Ub hetaUb
    rw [Rat.add_assoc, show 2 * (n : Rat) * eta64 + 14 * (n : Rat) * eta64 =
      (2 + 14) * ((n : Rat) * eta64) by rw [Rat.add_mul]; ac_rfl,
      r_nadd 2 14 16 rfl] at h2
    have h3 := r_tr h1 (r_ml h2 (r_qnn 3 2 rfl))
    rw [Rat.mul_add (3 / 2), Rat.mul_assoc (5 / 4), ← Rat.mul_assoc (3 / 2),
      ← Rat.mul_assoc (3 / 2), r_qmul_n 3 2 16 24 rfl, ← Rat.mul_assoc 24] at h3
    have hA : (3 / 2 : Rat) * (5 / 4) * ((n : Rat) * ratSq R.M_X) ≤
        2 * (n : Rat) * ratSq R.M_X := by
      rw [Rat.mul_assoc 2]
      exact r_mr (r_qmul_q_le_n 3 2 5 4 2 rfl) (r_mn r_nn (ratSq_nonneg _))
    exact r_tr h3 (r_ar hA)
  obtain ⟨Ca, hCa0, hCaSq, h2ctCa⟩ :=
    grpComp_fast_path_exists_Ca hn1R hMX0 hMrH0 htauSqUb hinvNN ha2NN hetaNN hctUb hInvProd
  let errBd := 2 * f64ValRat ctHi * Ca + 2 * f64ValRat etaN +
    16 * f64ValRat ctHi * pow2Z (-537) + 16 * eta64
  have hp537NN : 0 ≤ pow2Z (-537) := Rat.le_of_lt (pow2Z_pos (-537))
  have hSumM0 : 0 ≤ R.M_X + R.M_rHat + 1 := r_an (r_an hMX0 hMrH0) r_nn
  have hnn : 0 ≤ (n : Rat) * (n : Rat) * u64 := r_mn (r_mn r_nn r_nn) r_u64_nn
  have h16ct : 16 * f64ValRat ctHi * pow2Z (-537) ≤
      49 * (n : Rat) * (n : Rat) * u64 * (R.M_X + R.M_rHat + 1) * pow2Z (-537) +
      (n : Rat) * eta64 := by
    have htauLe : f64ValRat tauHi ≤
        (3 / 2) * (n : Rat) * R.M_rHat + 13 * (n : Rat) * pow2Z (-537) := by
      let T := (3 / 2) * (n : Rat) * R.M_rHat + 13 * (n : Rat) * pow2Z (-537)
      have hT0 : 0 ≤ T :=
        r_an (r_mn (r_mn (r_qnn 3 2 rfl) r_nn) hMrH0) (r_mn (r_mn r_nn r_nn) hp537NN)
      refine r_le_of_sq_le_nn hT0 (r_tr htauSqUb ?_)
      have hnSq : (n : Rat) ≤ ratSq (n : Rat) := r_le_scale hn1R r_nn
      have hEtaSq : eta64 = (1 / 2) * ratSq (pow2Z (-537)) := by
        unfold ratSq eta64
        rw [← pow2Z_add, show (-537 : Int) + (-537) = (-1075) + 1 from of_decide_eq_true rfl,
          pow2Z_add_one, ← Rat.mul_assoc, r_qmul_n 1 2 2 1 rfl, Rat.one_mul]
      have hA : 2 * (n : Rat) * ratSq R.M_rHat ≤ ratSq ((3 / 2) * (n : Rat) * R.M_rHat) := by
        have hEq : ratSq ((3 / 2) * (n : Rat) * R.M_rHat) =
            (9 / 4) * (ratSq (n : Rat) * ratSq R.M_rHat) := by
          unfold ratSq
          rw [show (3 / 2 : Rat) * (n : Rat) * R.M_rHat * ((3 / 2) * (n : Rat) * R.M_rHat) =
            ((3 / 2) * (3 / 2)) * ((n : Rat) * (n : Rat) * (R.M_rHat * R.M_rHat)) by ac_rfl,
            r_qmul_q 3 2 3 2 9 4 rfl]
        rw [hEq, Rat.mul_assoc]
        exact r_tr (r_mr (r_nle_q 2 9 4 rfl) (r_mn r_nn (ratSq_nonneg _)))
          (r_ml (r_mr hnSq (ratSq_nonneg _)) (r_qnn 9 4 rfl))
      have hB : 300 * (n : Rat) * eta64 ≤ ratSq (13 * (n : Rat) * pow2Z (-537)) := by
        rw [hEtaSq, show 300 * (n : Rat) * ((1 / 2) * ratSq (pow2Z (-537))) =
          (300 * (1 / 2)) * ((n : Rat) * ratSq (pow2Z (-537))) by ac_rfl,
          r_nmul_q 300 1 2 150 rfl]
        have hEq : ratSq (13 * (n : Rat) * pow2Z (-537)) =
            169 * (ratSq (n : Rat) * ratSq (pow2Z (-537))) := by
          unfold ratSq
          rw [show (13 : Rat) * (n : Rat) * pow2Z (-537) * (13 * (n : Rat) * pow2Z (-537)) =
            (13 * 13) * ((n : Rat) * (n : Rat) * (pow2Z (-537) * pow2Z (-537))) by ac_rfl,
            r_nmul 13 13 169 rfl]
        rw [hEq]
        exact r_tr (r_mr (r_nle 150 169 rfl) (r_mn r_nn (ratSq_nonneg _)))
          (r_ml (r_mr hnSq (ratSq_nonneg _)) r_nn)
      exact r_tr (r_add_le hA hB)
        (r_sq_add_ge (r_mn (r_mn (r_qnn 3 2 rfl) r_nn) hMrH0) (r_mn (r_mn r_nn r_nn) hp537NN))
    have hctS : f64ValRat ctHi ≤ 3 * (n : Rat) * (n : Rat) * u64 * R.M_rHat +
        26 * (n : Rat) * (n : Rat) * u64 * pow2Z (-537) + 4 * eta64 := by
      have h1 := r_tr hctUb (r_ar (r_ml htauLe (r_mn (r_mn r_nn r_nn) r_u64_nn)))
      rw [Rat.mul_add] at h1
      rwa [show 2 * (n : Rat) * u64 * (3 / 2 * (n : Rat) * R.M_rHat) =
        (2 * (3 / 2)) * ((n : Rat) * (n : Rat) * u64 * R.M_rHat) by ac_rfl,
        show 2 * (n : Rat) * u64 * (13 * (n : Rat) * pow2Z (-537)) =
        (2 * 13) * ((n : Rat) * (n : Rat) * u64 * pow2Z (-537)) by ac_rfl,
        r_nmul_q 2 3 2 3 rfl, r_nmul 2 13 26 rfl,
        show 3 * ((n : Rat) * (n : Rat) * u64 * R.M_rHat) =
          3 * (n : Rat) * (n : Rat) * u64 * R.M_rHat by ac_rfl,
        show 26 * ((n : Rat) * (n : Rat) * u64 * pow2Z (-537)) =
          26 * (n : Rat) * (n : Rat) * u64 * pow2Z (-537) by ac_rfl] at h1
    have hm1 := r_mr hctS (r_mn (r_n0 16) hp537NN)
    rw [show f64ValRat ctHi * (16 * pow2Z (-537)) = 16 * f64ValRat ctHi * pow2Z (-537) by ac_rfl,
      Rat.add_mul, Rat.add_mul] at hm1
    have h416p : 416 * pow2Z (-537) ≤ 1 :=
      r_tr (p2_nat_mul_le 416 9 (-537) 0 rfl rfl) (by rw [pow2Z_zero]; exact Rat.le_refl)
    have hT1 : 3 * (n : Rat) * (n : Rat) * u64 * R.M_rHat * (16 * pow2Z (-537)) ≤
        49 * ((n : Rat) * (n : Rat) * u64 * (R.M_rHat * pow2Z (-537))) := by
      rw [show 3 * (n : Rat) * (n : Rat) * u64 * R.M_rHat * (16 * pow2Z (-537)) =
        (3 * 16) * ((n : Rat) * (n : Rat) * u64 * (R.M_rHat * pow2Z (-537))) by ac_rfl,
        r_nmul 3 16 48 rfl]
      exact r_mr (r_nle 48 49 rfl) (r_mn hnn (r_mn hMrH0 hp537NN))
    have hT2 : 26 * (n : Rat) * (n : Rat) * u64 * pow2Z (-537) * (16 * pow2Z (-537)) ≤
        49 * ((n : Rat) * (n : Rat) * u64 * pow2Z (-537)) := by
      rw [show 26 * (n : Rat) * (n : Rat) * u64 * pow2Z (-537) * (16 * pow2Z (-537)) =
        ((26 * 16) * pow2Z (-537)) * ((n : Rat) * (n : Rat) * u64 * pow2Z (-537)) by ac_rfl,
        r_nmul 26 16 416 rfl]
      exact r_mr (r_tr h416p (r_nle 1 49 rfl)) (r_mn hnn hp537NN)
    have hT3 : 4 * eta64 * (16 * pow2Z (-537)) ≤ (n : Rat) * eta64 := by
      rw [show 4 * eta64 * (16 * pow2Z (-537)) = ((4 * 16) * pow2Z (-537)) * eta64 by ac_rfl,
        r_nmul 4 16 64 rfl]
      have h64 : 64 * pow2Z (-537) ≤ 1 :=
        r_tr (p2_nat_mul_le 64 6 (-537) 0 rfl rfl) (by rw [pow2Z_zero]; exact Rat.le_refl)
      exact r_tr (r_scale_le h64 r_eta_nn) (r_le_scale hn1R r_eta_nn)
    have hComb : 49 * ((n : Rat) * (n : Rat) * u64 * (R.M_rHat * pow2Z (-537))) +
        49 * ((n : Rat) * (n : Rat) * u64 * pow2Z (-537)) ≤
        49 * (n : Rat) * (n : Rat) * u64 * (R.M_X + R.M_rHat + 1) * pow2Z (-537) := by
      rw [show 49 * (n : Rat) * (n : Rat) * u64 * (R.M_X + R.M_rHat + 1) * pow2Z (-537) =
        (49 * ((n : Rat) * (n : Rat) * u64 * (R.M_rHat * pow2Z (-537))) +
         49 * ((n : Rat) * (n : Rat) * u64 * pow2Z (-537))) +
        49 * ((n : Rat) * (n : Rat) * u64 * (R.M_X * pow2Z (-537))) by
          rw [Rat.mul_add, Rat.mul_add, Rat.add_mul, Rat.add_mul, Rat.mul_one]; ac_rfl]
      exact r_le_add_r (r_mn r_nn (r_mn hnn (r_mn hMX0 hp537NN)))
    exact r_tr hm1 (r_add_le (r_tr (r_add_le hT1 hT2) hComb) hT3)
  have herrNN : 0 ≤ errBd :=
    r_an (r_an (r_an (r_mn (r_mn r_nn hctNN) hCa0) (r_mn r_nn hetaNN))
      (r_mn (r_mn r_nn hctNN) hp537NN)) (r_mn r_nn r_eta_nn)
  have herrUb : errBd ≤
      9 * (n : Rat) * (n : Rat) * u64 * R.M_X * R.M_rHat +
      124 * (n : Rat) * (n : Rat) * u64 * (R.M_X + R.M_rHat + 1) * pow2Z (-537) +
      49 * (n : Rat) * eta64 := by
    have h2e : 2 * f64ValRat etaN ≤ 28 * (n : Rat) * eta64 := by
      have h := r_ml hetaUb (r_n0 2)
      rwa [← Rat.mul_assoc, ← Rat.mul_assoc, r_nmul 2 14 28 rfl] at h
    have h16e : 16 * eta64 ≤ 16 * (n : Rat) * eta64 := by
      rw [Rat.mul_assoc]; exact r_ml (r_le_scale hn1R r_eta_nn) r_nn
    have hS := r_add_le (r_add3_le h2ctCa h2e h16ct) h16e
    dsimp only [errBd]
    refine r_tr hS ?_
    rw [show 9 * (n : Rat) * (n : Rat) * u64 * R.M_X * R.M_rHat +
        75 * (n : Rat) * (n : Rat) * u64 * (R.M_X + R.M_rHat + 1) * pow2Z (-537) +
        4 * (n : Rat) * eta64 + 28 * (n : Rat) * eta64 +
        (49 * (n : Rat) * (n : Rat) * u64 * (R.M_X + R.M_rHat + 1) * pow2Z (-537) +
          (n : Rat) * eta64) + 16 * (n : Rat) * eta64 =
      9 * (n : Rat) * (n : Rat) * u64 * R.M_X * R.M_rHat +
        (75 + 49) * ((n : Rat) * (n : Rat) * u64 * (R.M_X + R.M_rHat + 1) * pow2Z (-537)) +
        (((4 + 28) + 1) + 16) * ((n : Rat) * eta64) by
          rw [Rat.add_mul, Rat.add_mul, Rat.add_mul, Rat.add_mul, Rat.one_mul]; ac_rfl,
      r_nadd 75 49 124 rfl, r_nadd 4 28 32 rfl, r_nadd 32 1 33 rfl, r_nadd 33 16 49 rfl]
    rw [show 124 * ((n : Rat) * (n : Rat) * u64 * (R.M_X + R.M_rHat + 1) * pow2Z (-537)) =
        124 * (n : Rat) * (n : Rat) * u64 * (R.M_X + R.M_rHat + 1) * pow2Z (-537) by ac_rfl,
      show 49 * ((n : Rat) * eta64) = 49 * (n : Rat) * eta64 by ac_rfl]
    exact Rat.le_refl
  have herrLeδ : errBd ≤ R.δ_dual_v := by
    unfold BwenBoxRegime.δ_dual_v
    refine r_tr herrUb (r_add3_le ?_ ?_ ?_)
    · rw [show 9 * (n : Rat) * (n : Rat) * u64 * R.M_X * R.M_rHat =
          9 * ((n : Rat) * (n : Rat) * u64 * R.M_X * R.M_rHat) by ac_rfl,
        show 64 * (n : Rat) * (n : Rat) * u64 * R.M_X * R.M_rHat =
          64 * ((n : Rat) * (n : Rat) * u64 * R.M_X * R.M_rHat) by ac_rfl]
      exact r_mr (r_nle 9 64 rfl) (r_mn (r_mn hnn hMX0) hMrH0)
    · rw [show 124 * (n : Rat) * (n : Rat) * u64 * (R.M_X + R.M_rHat + 1) * pow2Z (-537) =
          124 * ((n : Rat) * (n : Rat) * u64 * (R.M_X + R.M_rHat + 1) * pow2Z (-537)) by ac_rfl,
        show 128 * (n : Rat) * (n : Rat) * u64 * (R.M_X + R.M_rHat + 1) * pow2Z (-537) =
          128 * ((n : Rat) * (n : Rat) * u64 * (R.M_X + R.M_rHat + 1) * pow2Z (-537)) by ac_rfl]
      exact r_mr (r_nle 124 128 rfl) (r_mn (r_mn hnn hSumM0) hp537NN)
    · rw [Rat.mul_assoc 49, Rat.mul_assoc 64]; exact r_mr (r_nle 49 64 rfl) hneNN
  have herr880 : errBd ≤ pow2Z 880 := by
    have hnnU : (n : Rat) * (n : Rat) * u64 ≤ 1 := by
      have h1 : (n : Rat) * (n : Rat) ≤ pow2Z 40 := p2_mul_le r_nn r_nn hn20 hn20 rfl
      exact r_tr (p2_mul_le (r_mn r_nn r_nn) r_u64_nn h1 Rat.le_refl (c := -13) rfl) (p2_le_one rfl)
    have hXM : R.M_X * R.M_rHat ≤ pow2Z 622 := p2_mul_le hMX0 hMrH0 hMX200 hMrH422 rfl
    have hSum : (R.M_X + R.M_rHat + 1) * pow2Z (-537) ≤ pow2Z 622 := by
      have h1 : R.M_X + R.M_rHat + 1 ≤ pow2Z 424 :=
        p2_sum_le (k := 423) (p2_sum1 422 hMX200 hMrH422 rfl rfl)
          (p2_one_le (b := 423) rfl) rfl rfl rfl
      exact r_tr (r_mr h1 hp537NN) (p2_mul_le (Rat.le_of_lt (pow2Z_pos 424)) hp537NN
        Rat.le_refl Rat.le_refl rfl)
    have hT1 : 64 * (n : Rat) * (n : Rat) * u64 * R.M_X * R.M_rHat ≤ pow2Z 628 := by
      rw [show 64 * (n : Rat) * (n : Rat) * u64 * R.M_X * R.M_rHat =
        64 * (((n : Rat) * (n : Rat) * u64) * (R.M_X * R.M_rHat)) by ac_rfl]
      exact r_tr (r_ml (r_tr (r_scale_le hnnU (r_mn hMX0 hMrH0)) hXM) r_nn)
        (p2_nat_mul_le 64 6 622 628 rfl rfl)
    have hT2 : 128 * (n : Rat) * (n : Rat) * u64 * (R.M_X + R.M_rHat + 1) * pow2Z (-537) ≤
        pow2Z 629 := by
      rw [show 128 * (n : Rat) * (n : Rat) * u64 * (R.M_X + R.M_rHat + 1) * pow2Z (-537) =
        128 * (((n : Rat) * (n : Rat) * u64) * ((R.M_X + R.M_rHat + 1) * pow2Z (-537))) by ac_rfl]
      exact r_tr (r_ml (r_tr (r_scale_le hnnU (r_mn hSumM0 hp537NN)) hSum) r_nn)
        (p2_nat_mul_le 128 7 622 629 rfl rfl)
    have hT3 : 64 * (n : Rat) * eta64 ≤ pow2Z 629 := by
      rw [Rat.mul_assoc]
      exact r_tr (r_ml hne1055 r_nn) (p2_nat_mul_le 64 6 (-1055) 629 rfl rfl)
    unfold BwenBoxRegime.δ_dual_v at herrLeδ
    exact r_tr herrLeδ (p2_sum_le (k := 630) (p2_sum1 629 hT1 hT2 rfl rfl) hT3
      rfl rfl rfl)
  have ⟨hlo, hhi⟩ := hEnc Ca hCa0 hCaSq herr880
  have hDiff : f64ValRat hi' - f64ValRat lo' ≤
      2 * (errBd + 4 * u64 * ((f64ValRat s0).abs + errBd) + 4 * eta64) := by
    have h1 := r_sub_le hhi hlo
    rwa [show f64ValRat s0 + errBd + 4 * u64 * ((f64ValRat s0).abs + errBd) + 4 * eta64 -
      (f64ValRat s0 - errBd - 4 * u64 * ((f64ValRat s0).abs + errBd) - 4 * eta64) =
      2 * (errBd + 4 * u64 * ((f64ValRat s0).abs + errBd) + 4 * eta64) by
        rw [r_two_mul, Rat.sub_eq_add_neg, Rat.sub_eq_add_neg, Rat.sub_eq_add_neg,
          Rat.sub_eq_add_neg, Rat.neg_add, Rat.neg_add, Rat.neg_add, Rat.neg_neg, Rat.neg_neg,
          Rat.neg_neg, show f64ValRat s0 + errBd + 4 * u64 * ((f64ValRat s0).abs + errBd) +
          4 * eta64 + (-f64ValRat s0 + errBd + 4 * u64 * ((f64ValRat s0).abs + errBd) +
          4 * eta64) = (f64ValRat s0 + -f64ValRat s0) +
          ((errBd + 4 * u64 * ((f64ValRat s0).abs + errBd) + 4 * eta64) +
          (errBd + 4 * u64 * ((f64ValRat s0).abs + errBd) + 4 * eta64)) by ac_rfl,
          Rat.add_neg_cancel, Rat.zero_add]] at h1
  refine r_tr hDiff (r_ml ?_ r_nn)
  have hS0A : 4 * u64 * (2 * R.M_dual_v) ≤ 8 * (n : Rat) * (n : Rat) * u64 * R.M_X * R.M_rHat := by
    have hnSq : (n : Rat) ≤ (n : Rat) * (n : Rat) := r_le_scale hn1R r_nn
    unfold BwenBoxRegime.M_dual_v
    rw [show 4 * u64 * (2 * ((n : Rat) * R.M_X * R.M_rHat)) =
        (n : Rat) * (8 * u64 * R.M_X * R.M_rHat) by
          rw [← r_nmul 4 2 8 rfl]; ac_rfl,
      show 8 * (n : Rat) * (n : Rat) * u64 * R.M_X * R.M_rHat =
        ((n : Rat) * (n : Rat)) * (8 * u64 * R.M_X * R.M_rHat) by ac_rfl]
    exact r_mr hnSq (r_mn (r_mn (r_mn r_nn r_u64_nn) hMX0) hMrH0)
  have hS0B : 4 * u64 * (2 * (n : Rat) * eta64) ≤ (n : Rat) * eta64 := by
    rw [show 4 * u64 * (2 * (n : Rat) * eta64) = ((4 * u64) * 2) * ((n : Rat) * eta64) by ac_rfl]
    exact r_scale_le (r_tr (r_mr u64_4_le_one_div_32 r_nn) (r_qmul_n_le 1 32 2 1 rfl)) hneNN
  have h4uS0 : 4 * u64 * (f64ValRat s0).abs ≤
      8 * (n : Rat) * (n : Rat) * u64 * R.M_X * R.M_rHat + (n : Rat) * eta64 := by
    have h1 := r_ml hs0Abs (r_mn (r_n0 4) r_u64_nn)
    rw [Rat.mul_add] at h1; exact r_tr h1 (r_add_le hS0A hS0B)
  have h4uErr : 4 * u64 * errBd ≤ (1 / 32) * R.δ_dual_v :=
    r_tr (r_mr u64_4_le_one_div_32 herrNN) (r_ml herrLeδ (r_qnn 1 32 rfl))
  have h4eN : 4 * eta64 ≤ 4 * (n : Rat) * eta64 := by
    rw [Rat.mul_assoc]; exact r_ml (r_le_scale hn1R r_eta_nn) r_nn
  rw [Rat.mul_add, ← Rat.add_assoc errBd]
  have hAll := r_add_le (r_add3_le herrUb h4uS0 h4uErr) h4eN
  unfold BwenBoxRegime.δ_dual_v at hAll ⊢
  refine r_tr hAll ?_
  rw [Rat.mul_add (1 / 32), Rat.mul_add (1 / 32)]
  rw [show 9 * (n : Rat) * (n : Rat) * u64 * R.M_X * R.M_rHat +
      124 * (n : Rat) * (n : Rat) * u64 * (R.M_X + R.M_rHat + 1) * pow2Z (-537) +
      49 * (n : Rat) * eta64 +
      (8 * (n : Rat) * (n : Rat) * u64 * R.M_X * R.M_rHat + (n : Rat) * eta64) +
      (1 / 32 * (64 * (n : Rat) * (n : Rat) * u64 * R.M_X * R.M_rHat) +
        1 / 32 * (128 * (n : Rat) * (n : Rat) * u64 * (R.M_X + R.M_rHat + 1) * pow2Z (-537)) +
        1 / 32 * (64 * (n : Rat) * eta64)) + 4 * (n : Rat) * eta64 =
      ((9 + 8) + 1 / 32 * 64) * ((n : Rat) * (n : Rat) * u64 * R.M_X * R.M_rHat) +
      (124 + 1 / 32 * 128) * ((n : Rat) * (n : Rat) * u64 * (R.M_X + R.M_rHat + 1) * pow2Z (-537)) +
      (((49 + 1) + 1 / 32 * 64) + 4) * ((n : Rat) * eta64) by
        rw [Rat.add_mul, Rat.add_mul, Rat.add_mul, Rat.add_mul, Rat.add_mul, Rat.add_mul,
          Rat.one_mul]; ac_rfl,
    r_nadd 9 8 17 rfl, r_qmul_n 1 32 64 2 rfl, r_nadd 17 2 19 rfl,
    r_qmul_n 1 32 128 4 rfl, r_nadd 124 4 128 rfl,
    r_nadd 49 1 50 rfl, r_nadd 50 2 52 rfl, r_nadd 52 4 56 rfl]
  refine r_add3_le ?_ ?_ ?_
  · rw [show 64 * (n : Rat) * (n : Rat) * u64 * R.M_X * R.M_rHat =
      64 * ((n : Rat) * (n : Rat) * u64 * R.M_X * R.M_rHat) by ac_rfl]
    exact r_mr (r_nle 19 64 rfl) (r_mn (r_mn hnn hMX0) hMrH0)
  · rw [show 128 * (n : Rat) * (n : Rat) * u64 * (R.M_X + R.M_rHat + 1) * pow2Z (-537) =
      128 * ((n : Rat) * (n : Rat) * u64 * (R.M_X + R.M_rHat + 1) * pow2Z (-537)) by ac_rfl]
    exact Rat.le_refl
  · rw [Rat.mul_assoc 64]; exact r_mr (r_nle 56 64 rfl) hneNN

/-! ## 2. Pure Accumulation Bounds for `bwen_group_conj_hi` & `bwen_dual_lower` -/

private theorem regime_conjCoord_abs_le {n p : Nat} {B : BwenProblem n p} (R : BwenBoxRegime B)
    {θ : RVec n} (hθBd : ∀ i : Fin n, (θ i).abs ≤ R.M_rHat) (c : Fin p) :
    (B.conjCoord c (B.xtVec θ c)).abs ≤
      R.M_β * (R.M_dual_v + R.M_lam) + R.M_ρ * ratSq R.M_β := by
  obtain ⟨z, hzBox, hzEq⟩ := B.conjCoord_attained c (B.xtVec θ c)
  have hzAbs : z.abs ≤ R.M_β := by
    have ⟨hl, hh⟩ := R.hbox c
    exact rat_abs_le_iff.mpr ⟨r_tr (rat_abs_le_iff.mp hl).1 hzBox.1,
      r_tr hzBox.2 (rat_abs_le_iff.mp hh).2⟩
  have hvAbs : (B.xtVec θ c).abs ≤ R.M_dual_v := by
    unfold BwenProblem.xtVec BwenProblem.col dot BwenBoxRegime.M_dual_v
    have h1 := finSum_abs_le_l1 (fun i : Fin n => B.X i c * θ i); unfold l1Norm at h1
    have h2 : finSum (fun i : Fin n => (B.X i c * θ i).abs) ≤
        finSum (fun _ : Fin n => R.M_X * R.M_rHat) := by
      refine finSum_le fun i => ?_; rw [rat_abs_mul]
      exact rat_mul_le_mul (rat_abs_nonneg _) (rat_abs_nonneg _) (R.hX i c) (hθBd i)
    rw [finSum_const, ← Rat.mul_assoc] at h2; exact r_tr h1 h2
  have hvz : (B.xtVec θ c * z).abs ≤ R.M_β * R.M_dual_v := by
    rw [rat_abs_mul, Rat.mul_comm R.M_β]
    exact rat_mul_le_mul (rat_abs_nonneg _) (rat_abs_nonneg _) hvAbs hzAbs
  have hpos : 0 ≤ ratPosPart z ∧ ratPosPart z ≤ R.M_β := by
    unfold ratPosPart
    by_cases h0 : 0 ≤ z
    · rw [ite_eq_left h0]; exact ⟨h0, (rat_abs_le_iff.mp hzAbs).2⟩
    · rw [ite_eq_right h0]; exact ⟨Rat.le_refl, R.hMβ⟩
  have hneg : 0 ≤ ratNegPart z ∧ ratNegPart z ≤ R.M_β := by
    unfold ratNegPart
    by_cases h0 : z ≤ 0
    · simp only [h0, ↓reduceIte]
      have hnn : 0 ≤ -z := by
        have := Rat.neg_le_neg h0; rwa [Rat.neg_zero] at this
      have hle : -z ≤ R.M_β := by
        have := Rat.neg_le_neg (rat_abs_le_iff.mp hzAbs).1; rwa [Rat.neg_neg] at this
      exact ⟨hnn, hle⟩
    · simp only [h0, ↓reduceIte]; exact ⟨Rat.le_refl, R.hMβ⟩
  have hpenNN : 0 ≤ B.penCoord c z := by
    unfold BwenProblem.penCoord
    exact r_an (r_an (r_mn (R.hlamNN c).1 hpos.1) (r_mn (R.hlamNN c).2 hneg.1))
      (r_mn (rat_div_nonneg (B.hrho c) (r_nlt 0 2 rfl)) (ratSq_nonneg z))
  have hpenUb : B.penCoord c z ≤ R.M_β * R.M_lam + R.M_ρ * ratSq R.M_β := by
    have h1 := R.hlam c; have h2 := R.hlamNN c; have h3 := R.hrhoHi c; have h4 := B.hrho c
    have hlpB := rat_mul_le_mul h2.1 hpos.1 h1.1 hpos.2
    have hlnB := rat_mul_le_mul h2.2 hneg.1 h1.2 hneg.2
    have hl1 : B.lamPos c * ratPosPart z + B.lamNeg c * ratNegPart z ≤ R.M_β * R.M_lam := by
      rw [Rat.mul_comm R.M_β]
      unfold ratPosPart at hlpB ⊢; unfold ratNegPart at hlnB ⊢
      by_cases h0 : 0 ≤ z
      · by_cases h0' : z ≤ 0
        · have hz0 : z = 0 := r_eq_of_le_le h0' h0
          rw [hz0]; simp only [Rat.le_refl, ↓reduceIte, Rat.neg_zero,
            Rat.mul_zero, Rat.add_zero]
          exact r_mn R.hMlam R.hMβ
        · simp only [h0, h0', ↓reduceIte, Rat.mul_zero, Rat.add_zero] at hlpB ⊢; exact hlpB
      · have h0' : z ≤ 0 := Rat.le_of_lt (r_lt_of_not_le h0)
        simp only [h0, h0', ↓reduceIte, Rat.mul_zero, Rat.zero_add] at hlnB ⊢; exact hlnB
    have hz2 : ratSq z ≤ ratSq R.M_β :=
      rat_sq_le_sq_of_abs_le (by rw [r_abs_nn R.hMβ]; exact hzAbs)
    have hrB : (B.rho c / 2) * ratSq z ≤ R.M_ρ * ratSq R.M_β := by
      have hA := rat_mul_le_mul h4 (ratSq_nonneg z) h3 hz2
      rw [Rat.div_def, show B.rho c * (2 : Rat)⁻¹ * ratSq z = (1 / 2) * (B.rho c * ratSq z) by
        rw [Rat.div_def, Rat.one_mul]; ac_rfl]
      exact r_tr (r_scale_le (r_qle_n 1 2 1 rfl) (r_mn h4 (ratSq_nonneg z))) hA
    unfold BwenProblem.penCoord; exact r_add_le hl1 hrB
  have htri : (B.xtVec θ c * z - B.penCoord c z).abs ≤
      (B.xtVec θ c * z).abs + (B.penCoord c z).abs := r_abs_sub_le
  rw [r_abs_nn hpenNN] at htri
  rw [hzEq, Rat.mul_add, Rat.add_assoc]
  exact r_tr htri (r_add_le hvz hpenUb)

private theorem regime_δ_conj_le_860 {n p : Nat} {B : BwenProblem n p} (R : BwenBoxRegime B) :
    0 ≤ R.δ_conj ∧ (p : Rat) * R.δ_conj ≤ pow2Z 860 := by
  have hn20 := r_dim20 R.hDims.2.1; have hp20 := r_dim20 R.hDims.2.2.2
  have hMrH0 := R.M_rHat_nonneg; have hMrH422 := regime_M_rHat_le_422 R
  have hMX0 := R.hMX; have hMX200 := R.hNoOverflow.1
  have hMβ0 := R.hMβ; have hMβ200 := R.hNoOverflow.2.2.1
  have hMρ0 := R.hMρ; have hMρ200 := R.hNoOverflow.2.2.2.2.1
  have hMlam0 := R.hMlam; have hMlam200 := R.hNoOverflow.2.2.2.1
  have hδdvNN := R.δ_dual_v_nonneg; have hδcNN := R.δ_conj_nonneg
  have hp537NN : 0 ≤ pow2Z (-537) := Rat.le_of_lt (pow2Z_pos (-537))
  have hSumM0 : 0 ≤ R.M_X + R.M_rHat + 1 := r_an (r_an hMX0 hMrH0) r_nn
  have hδdv630 : R.δ_dual_v ≤ pow2Z 630 := by
    have hnnU : (n : Rat) * (n : Rat) * u64 ≤ 1 := by
      have h1 : (n : Rat) * (n : Rat) ≤ pow2Z 40 := p2_mul_le r_nn r_nn hn20 hn20 rfl
      exact r_tr (p2_mul_le (r_mn r_nn r_nn) r_u64_nn h1 Rat.le_refl (c := -13) rfl) (p2_le_one rfl)
    have hXM : R.M_X * R.M_rHat ≤ pow2Z 622 := p2_mul_le hMX0 hMrH0 hMX200 hMrH422 rfl
    have hSum : (R.M_X + R.M_rHat + 1) * pow2Z (-537) ≤ pow2Z 622 := by
      have h1 : R.M_X + R.M_rHat + 1 ≤ pow2Z 424 :=
        p2_sum_le (k := 423) (p2_sum1 422 hMX200 hMrH422 rfl rfl)
          (p2_one_le (b := 423) rfl) rfl rfl rfl
      exact r_tr (r_mr h1 hp537NN) (p2_mul_le (Rat.le_of_lt (pow2Z_pos 424)) hp537NN
        Rat.le_refl Rat.le_refl rfl)
    have hT1 : 64 * (n : Rat) * (n : Rat) * u64 * R.M_X * R.M_rHat ≤ pow2Z 628 := by
      rw [show 64 * (n : Rat) * (n : Rat) * u64 * R.M_X * R.M_rHat =
        64 * (((n : Rat) * (n : Rat) * u64) * (R.M_X * R.M_rHat)) by ac_rfl]
      exact r_tr (r_ml (r_tr (r_scale_le hnnU (r_mn hMX0 hMrH0)) hXM) r_nn)
        (p2_nat_mul_le 64 6 622 628 rfl rfl)
    have hT2 : 128 * (n : Rat) * (n : Rat) * u64 * (R.M_X + R.M_rHat + 1) * pow2Z (-537) ≤
        pow2Z 629 := by
      rw [show 128 * (n : Rat) * (n : Rat) * u64 * (R.M_X + R.M_rHat + 1) * pow2Z (-537) =
        128 * (((n : Rat) * (n : Rat) * u64) * ((R.M_X + R.M_rHat + 1) * pow2Z (-537))) by ac_rfl]
      exact r_tr (r_ml (r_tr (r_scale_le hnnU (r_mn hSumM0 hp537NN)) hSum) r_nn)
        (p2_nat_mul_le 128 7 622 629 rfl rfl)
    have hT3 : 64 * (n : Rat) * eta64 ≤ pow2Z 628 := by
      rw [Rat.mul_assoc]
      exact r_tr (r_ml (r_dim_eta R.hDims.2.1) r_nn) (p2_nat_mul_le 64 6 (-1055) 628 rfl rfl)
    unfold BwenBoxRegime.δ_dual_v
    rw [show 64 * (n : Rat) * (n : Rat) * u64 * R.M_X * R.M_rHat +
        128 * (n : Rat) * (n : Rat) * u64 * (R.M_X + R.M_rHat + 1) * pow2Z (-537) +
        64 * (n : Rat) * eta64 =
      (64 * (n : Rat) * (n : Rat) * u64 * R.M_X * R.M_rHat + 64 * (n : Rat) * eta64) +
        128 * (n : Rat) * (n : Rat) * u64 * (R.M_X + R.M_rHat + 1) * pow2Z (-537) by ac_rfl]
    exact p2_sum_le (k := 629) (p2_sum1 628 hT1 hT3 rfl rfl) hT2 rfl rfl rfl
  have hδc840 : R.δ_conj ≤ pow2Z 840 := by
    have h1 : 4 * R.M_β * R.δ_dual_v ≤ pow2Z 832 := by
      rw [Rat.mul_assoc]
      exact r_tr (r_ml (p2_mul_le (c := 830) hMβ0 hδdvNN hMβ200 hδdv630 rfl) r_nn)
        (p2_nat_mul_le 4 2 830 832 rfl rfl)
    have hMdv642 : R.M_dual_v ≤ pow2Z 642 :=
      p2_mul_le (r_mn r_nn hMX0) hMrH0 (p2_mul_le (c := 220) r_nn hMX0 hn20 hMX200 rfl) hMrH422 rfl
    have h2 : 128 * u64 * (R.M_β * (R.M_dual_v + R.M_lam) + R.M_ρ * ratSq R.M_β) ≤ pow2Z 832 := by
      have hA : R.M_β * (R.M_dual_v + R.M_lam) ≤ pow2Z 843 :=
        p2_mul_le hMβ0 (r_an R.M_dual_v_nonneg hMlam0) hMβ200
          (p2_sum1 642 hMdv642 hMlam200 rfl rfl) rfl
      have hB : R.M_ρ * ratSq R.M_β ≤ pow2Z 600 :=
        p2_mul_le hMρ0 (ratSq_nonneg _) hMρ200
          (p2_mul_le (c := 400) hMβ0 hMβ0 hMβ200 hMβ200 rfl) rfl
      exact p2_mul_le (r_mn r_nn r_u64_nn)
        (r_an (r_mn hMβ0 (r_an R.M_dual_v_nonneg hMlam0)) (r_mn hMρ0 (ratSq_nonneg _)))
        (p2_nat_mul_le 128 7 (-53) (-46) rfl rfl) (p2_sum1 843 hA hB rfl rfl) rfl
    have h3 : 128 * (R.M_β + R.M_ρ + 1) * eta64 ≤ pow2Z 832 := by
      have hS : R.M_β + R.M_ρ + 1 ≤ pow2Z 202 :=
        p2_sum_le (k := 201) (p2_sum1 200 hMβ200 hMρ200 rfl rfl)
          (p2_one_le (b := 201) rfl) rfl rfl rfl
      rw [show 128 * (R.M_β + R.M_ρ + 1) * eta64 = (R.M_β + R.M_ρ + 1) * (128 * eta64) by ac_rfl]
      exact p2_mul_le (r_an (r_an hMβ0 hMρ0) r_nn) (r_mn r_nn r_eta_nn)
        hS (r_eta_mul_le_p2 128 7 (-1068) rfl rfl) rfl
    have h4 : 128 * pow2Z (-870) ≤ pow2Z 832 := p2_nat_mul_le 128 7 (-870) 832 rfl rfl
    unfold BwenBoxRegime.δ_conj
    rw [Rat.add_assoc (4 * R.M_β * R.δ_dual_v +
      128 * u64 * (R.M_β * (R.M_dual_v + R.M_lam) + R.M_ρ * ratSq R.M_β))]
    exact p2_sum_le (k := 833) (p2_sum1 832 h1 h2 rfl rfl)
      (p2_sum1 832 h3 h4 rfl rfl) rfl rfl rfl
  exact ⟨hδcNN, p2_mul_le r_nn hδcNN hp20 hδc840 rfl⟩

public theorem grpComp_sum_step {n p : Nat} {B : BwenProblem n p} (R : BwenBoxRegime B)
    {θ : RVec n} {j : Nat} {sumHi cj : BitVec 64}
    (hjLt : j < p)
    (hθBd : ∀ i : Fin n, (θ i).abs ≤ R.M_rHat)
    (hSumLo : rangeSum 0 j (fun c => B.conjCoord c (B.xtVec θ c)) ≤ f64ValRat sumHi)
    (hSumUb : f64ValRat sumHi ≤ rangeSum 0 j (fun c => B.conjCoord c (B.xtVec θ c)) +
      (j : Rat) * ((3 / 2) * R.δ_conj + 16 * u64 * R.M_conj + 16 * eta64))
    (hcjLo : B.conjCoord ⟨j, hjLt⟩ (B.xtVec θ ⟨j, hjLt⟩) ≤ f64ValRat cj)
    (hcjUb : f64ValRat cj ≤ B.conjCoord ⟨j, hjLt⟩ (B.xtVec θ ⟨j, hjLt⟩) + R.δ_conj) :
    (f64ValRat sumHi + f64ValRat cj).abs ≤ pow2Z 950 ∧
    ∀ sumHi' : BitVec 64,
      f64ValRat sumHi + f64ValRat cj ≤ f64ValRat sumHi' →
      f64ValRat sumHi' ≤ f64ValRat sumHi + f64ValRat cj +
        4 * u64 * (f64ValRat sumHi + f64ValRat cj).abs + 4 * eta64 →
      rangeSum 0 (j + 1) (fun c => B.conjCoord c (B.xtVec θ c)) ≤ f64ValRat sumHi' ∧
      f64ValRat sumHi' ≤ rangeSum 0 (j + 1) (fun c => B.conjCoord c (B.xtVec θ c)) +
        ((j + 1 : Nat) : Rat) * ((3 / 2) * R.δ_conj + 16 * u64 * R.M_conj + 16 * eta64) := by
  have hpM := R.hDims.2.2.2
  have ⟨hMconj868, _⟩ := regime_M_conj_le_868 R
  have ⟨hδcNN, hpδc860⟩ := regime_δ_conj_le_860 R
  have hMconjNN := R.M_conj_nonneg
  have hSumAbs : (rangeSum 0 (j + 1) (fun c => B.conjCoord c (B.xtVec θ c))).abs ≤ R.M_conj := by
    unfold rangeSum BwenBoxRegime.M_conj
    have h1 := finSum_abs_le_l1
      (fun c : Fin p => if 0 ≤ c.val ∧ c.val < j + 1 then B.conjCoord c (B.xtVec θ c) else 0)
    unfold l1Norm at h1
    have h2 : finSum (fun c : Fin p =>
        (if 0 ≤ c.val ∧ c.val < j + 1 then B.conjCoord c (B.xtVec θ c) else 0).abs) ≤
        finSum (fun _ : Fin p => R.M_β * (R.M_dual_v + R.M_lam) + R.M_ρ * ratSq R.M_β) := by
      refine finSum_le fun c => ?_
      by_cases hc : 0 ≤ c.val ∧ c.val < j + 1
      · simp only [hc, and_self, ↓reduceIte]; exact regime_conjCoord_abs_le R hθBd c
      · simp only [hc, ↓reduceIte, show (0 : Rat).abs = 0 from rfl]
        exact r_an (r_mn R.hMβ (r_an R.M_dual_v_nonneg R.hMlam)) (r_mn R.hMρ (ratSq_nonneg _))
    rw [finSum_const] at h2; exact r_tr h1 h2
  have hStepEq :=
    rangeSum_step (p := p) (f := fun c => B.conjCoord c (B.xtVec θ c)) (Nat.zero_le j) hjLt
  have hj1LeP : ((j + 1 : Nat) : Rat) ≤ (p : Rat) :=
    Rat.natCast_le_natCast.mpr (Nat.succ_le_of_lt hjLt)
  have hpu33 : (p : Rat) * u64 ≤ pow2Z (-33) := r_dim_u64 hpM
  have h16pu : 16 * (p : Rat) * u64 ≤ 1 := by
    rw [Rat.mul_assoc]
    exact r_tr (r_ml hpu33 r_nn) (r_tr (p2_nat_mul_le 16 4 (-33) 0 rfl rfl) (p2_le_one rfl))
  let stepE := (3 / 2) * R.δ_conj + 16 * u64 * R.M_conj + 16 * eta64
  have hErrNN : 0 ≤ stepE :=
    r_an (r_an (r_mn (r_qnn 3 2 rfl) hδcNN) (r_mn (r_mn r_nn r_u64_nn) hMconjNN))
      (r_mn r_nn r_eta_nn)
  have hLoSum : rangeSum 0 (j + 1) (fun c => B.conjCoord c (B.xtVec θ c)) ≤
      f64ValRat sumHi + f64ValRat cj := by
    rw [hStepEq]; exact r_add_le hSumLo hcjLo
  have hHiSum : f64ValRat sumHi + f64ValRat cj ≤
      rangeSum 0 (j + 1) (fun c => B.conjCoord c (B.xtVec θ c)) +
        ((j : Rat) * stepE + R.δ_conj) := by
    have h1 := r_add_le hSumUb hcjUb
    rw [hStepEq]
    rwa [show rangeSum 0 j (fun c => B.conjCoord c (B.xtVec θ c)) + (j : Rat) * stepE +
      (B.conjCoord ⟨j, hjLt⟩ (B.xtVec θ ⟨j, hjLt⟩) + R.δ_conj) =
      (rangeSum 0 j (fun c => B.conjCoord c (B.xtVec θ c)) +
        B.conjCoord ⟨j, hjLt⟩ (B.xtVec θ ⟨j, hjLt⟩)) + ((j : Rat) * stepE + R.δ_conj) by ac_rfl]
      at h1
  have hSumTotAbs : (f64ValRat sumHi + f64ValRat cj).abs ≤ R.M_conj + (p : Rat) * stepE := by
    have h2 : (j : Rat) * stepE + R.δ_conj ≤ ((j + 1 : Nat) : Rat) * stepE := by
      rw [Rat.natCast_add, show ((1 : Nat) : Rat) = 1 from rfl, Rat.add_mul, Rat.one_mul]
      refine r_al (r_tr (r_le_scale (r_nle_q 1 3 2 rfl) hδcNN) ?_)
      exact r_tr (r_le_add_r (r_mn (r_mn r_nn r_u64_nn) hMconjNN))
        (r_le_add_r (r_mn r_nn r_eta_nn))
    have h3 : (j : Rat) * stepE + R.δ_conj ≤ (p : Rat) * stepE := r_tr h2 (r_mr hj1LeP hErrNN)
    exact r_abs_of_band hSumAbs (r_tr (r_sub_le_self (r_mn r_nn hErrNN)) hLoSum)
      (r_tr hHiSum (r_al h3))
  have hAbsLe2 : (f64ValRat sumHi + f64ValRat cj).abs ≤
      2 * R.M_conj + (3 / 2) * ((p : Rat) * R.δ_conj) + 16 * (p : Rat) * eta64 := by
    have hdist : (p : Rat) * stepE = (3 / 2) * ((p : Rat) * R.δ_conj) +
        (16 * (p : Rat) * u64) * R.M_conj + 16 * (p : Rat) * eta64 := by
      dsimp only [stepE]; rw [Rat.mul_add, Rat.mul_add]
      congr 1; · congr 1 <;> ac_rfl
      · ac_rfl
    rw [hdist] at hSumTotAbs
    have h1 := r_tr hSumTotAbs (r_al (r_ar (r_al (r_scale_le h16pu hMconjNN))))
    rwa [show R.M_conj + ((3 / 2) * ((p : Rat) * R.δ_conj) + R.M_conj + 16 * (p : Rat) * eta64) =
      2 * R.M_conj + (3 / 2) * ((p : Rat) * R.δ_conj) + 16 * (p : Rat) * eta64 by
        rw [r_two_mul]; ac_rfl] at h1
  have h950 : (f64ValRat sumHi + f64ValRat cj).abs ≤ pow2Z 950 := by
    have h1 : 2 * R.M_conj ≤ pow2Z 869 :=
      r_tr (r_ml hMconj868 r_nn) (p2_nat_mul_le 2 1 868 869 rfl rfl)
    have h2 : (3 / 2) * ((p : Rat) * R.δ_conj) ≤ pow2Z 861 :=
      r_tr (r_ml hpδc860 (r_qnn 3 2 rfl))
        (r_tr (r_mr (r_qle_n 3 2 2 rfl) (Rat.le_of_lt (pow2Z_pos 860)))
          (p2_nat_mul_le 2 1 860 861 rfl rfl))
    have h3 : 16 * (p : Rat) * eta64 ≤ pow2Z 861 := by
      rw [Rat.mul_assoc]
      exact r_tr (r_ml (r_dim_eta hpM) r_nn) (p2_nat_mul_le 16 4 (-1055) 861 rfl rfl)
    exact r_tr hAbsLe2 (p2_sum_le (k := 870) (p2_sum1 869 h1 h2 rfl rfl) h3 rfl rfl rfl)
  refine ⟨h950, fun sumHi' hGe hLe => ⟨r_tr hLoSum hGe, ?_⟩⟩
  have h4u := r_ml hAbsLe2 (r_mn (r_n0 4) r_u64_nn)
  rw [Rat.mul_add, Rat.mul_add] at h4u
  have hTermM : 4 * u64 * (2 * R.M_conj) ≤ 16 * u64 * R.M_conj := by
    rw [show 4 * u64 * (2 * R.M_conj) = (4 * 2) * (u64 * R.M_conj) by ac_rfl,
      r_nmul 4 2 8 rfl, show 16 * u64 * R.M_conj = 16 * (u64 * R.M_conj) by ac_rfl]
    exact r_mr (r_nle 8 16 rfl) (r_mn r_u64_nn hMconjNN)
  have hTermδ : 4 * u64 * ((3 / 2) * ((p : Rat) * R.δ_conj)) ≤ (1 / 2) * R.δ_conj := by
    have h6pu : 6 * (p : Rat) * u64 ≤ 1 / 2 := by
      rw [Rat.mul_assoc]
      exact r_tr (r_ml hpu33 r_nn)
        (r_tr (p2_nat_mul_le 6 3 (-33) (-30) rfl rfl) (p2_le_frac (-30) 1 1 2 rfl rfl))
    rw [show 4 * u64 * ((3 / 2) * ((p : Rat) * R.δ_conj)) =
      ((4 * (3 / 2)) * (p : Rat) * u64) * R.δ_conj by ac_rfl,
      r_nmul_q 4 3 2 6 rfl]
    exact r_mr h6pu hδcNN
  have hTermE : 4 * u64 * (16 * (p : Rat) * eta64) ≤ 4 * eta64 := by
    rw [show 4 * u64 * (16 * (p : Rat) * eta64) = (16 * (p : Rat) * u64) * (4 * eta64) by ac_rfl]
    exact r_scale_le h16pu (r_mn r_nn r_eta_nn)
  have h4uBd : 4 * u64 * (f64ValRat sumHi + f64ValRat cj).abs ≤
      16 * u64 * R.M_conj + (1 / 2) * R.δ_conj + 4 * eta64 :=
    r_tr h4u (r_add3_le hTermM hTermδ hTermE)
  have hStep := r_tr hLe (r_add3_le hHiSum h4uBd Rat.le_refl)
  refine r_tr hStep ?_
  rw [Rat.natCast_add, show ((1 : Nat) : Rat) = 1 from rfl, Rat.add_mul, Rat.one_mul,
    show rangeSum 0 (j + 1) (fun c => B.conjCoord c (B.xtVec θ c)) +
      ((j : Rat) * stepE + R.δ_conj) +
      (16 * u64 * R.M_conj + (1 / 2) * R.δ_conj + 4 * eta64) + 4 * eta64 =
      rangeSum 0 (j + 1) (fun c => B.conjCoord c (B.xtVec θ c)) +
      ((j : Rat) * stepE + ((1 + 1 / 2) * R.δ_conj + 16 * u64 * R.M_conj + (4 + 4) * eta64)) by
        rw [Rat.add_mul, Rat.one_mul, Rat.add_mul]; ac_rfl,
    r_nadd_q 1 1 2 3 rfl, r_nadd 4 4 8 rfl]
  exact r_al (r_al (r_al (r_mr (r_nle 8 16 rfl) r_eta_nn)))

public theorem dualLowerComp_fit_ub {n p : Nat} {B : BwenProblem n p} (R : BwenBoxRegime B)
    {θ : RVec n} {lo1 hi2 tauHi : BitVec 64}
    (hθBd : ∀ i : Fin n, (θ i).abs ≤ R.M_rHat)
    (hlo1Lo : dot B.y θ - (32 * (n : Rat) * u64 * ((n : Rat) * R.M_y * R.M_rHat) +
      32 * (n : Rat) * eta64) ≤ f64ValRat lo1)
    (hlo1Hi : f64ValRat lo1 ≤ dot B.y θ)
    (hhi2Lo : normSq θ ≤ f64ValRat hi2)
    (hhi2Hi : f64ValRat hi2 ≤ normSq θ +
      (32 * (n : Rat) * u64 * ((n : Rat) * ratSq R.M_rHat) + 32 * (n : Rat) * eta64))
    (htauNN : 0 ≤ f64ValRat tauHi)
    (htauSqrtUb : ∀ Bb : Rat, 0 ≤ Bb → f64ValRat hi2 ≤ ratSq Bb →
      f64ValRat tauHi ≤ (1 + 8 * u64) * Bb + 8 * eta64) :
    ratSq (f64ValRat tauHi) ≤ 2 * (n : Rat) * ratSq R.M_rHat + 300 * (n : Rat) * eta64 ∧
    ((1 / 2) * f64ValRat hi2).abs ≤ pow2Z 950 ∧
    ∀ halfTt : BitVec 64,
      (1 / 2) * f64ValRat hi2 ≤ f64ValRat halfTt →
      f64ValRat halfTt ≤ (1 / 2) * f64ValRat hi2 +
        4 * u64 * ((1 / 2) * f64ValRat hi2).abs + 4 * eta64 →
      (f64ValRat lo1 - f64ValRat halfTt).abs ≤ pow2Z 950 ∧
      ∀ dualFitLo : BitVec 64,
        f64ValRat lo1 - f64ValRat halfTt -
          4 * u64 * (f64ValRat lo1 - f64ValRat halfTt).abs - 4 * eta64 ≤ f64ValRat dualFitLo →
        f64ValRat dualFitLo ≤ f64ValRat lo1 - f64ValRat halfTt →
        f64ValRat dualFitLo ≤ dot B.y θ - (1 / 2) * normSq θ ∧
        dot B.y θ - (1 / 2) * normSq θ - 80 * ((n : Rat) + 1) * u64 * R.M_dfit -
          80 * ((n : Rat) + 1) * eta64 ≤ f64ValRat dualFitLo ∧
        (f64ValRat dualFitLo).abs ≤ 4 * R.M_dfit + 80 * ((n : Rat) + 1) * eta64 := by
  have hn1 := R.hDims.1; have hnM := R.hDims.2.1
  have hn1R : (1 : Rat) ≤ (n : Rat) := Rat.natCast_le_natCast.mpr hn1
  have ⟨_, hMdfit866⟩ := regime_M_conj_le_868 R
  have hMrH0 := R.M_rHat_nonneg
  have hMdfitNN : 0 ≤ R.M_dfit := R.M_dfit_nonneg
  have hneNN : 0 ≤ (n : Rat) * eta64 := r_mn r_nn r_eta_nn
  have hnu33 : (n : Rat) * u64 ≤ pow2Z (-33) := r_dim_u64 hnM
  have hne1055 : (n : Rat) * eta64 ≤ pow2Z (-1055) := r_dim_eta hnM
  have hDotAbs : (dot B.y θ).abs ≤ (n : Rat) * R.M_y * R.M_rHat := by
    unfold dot; have h1 := finSum_abs_le_l1 (fun i : Fin n => B.y i * θ i); unfold l1Norm at h1
    have h2 : finSum (fun i : Fin n => (B.y i * θ i).abs) ≤
        finSum (fun _ : Fin n => R.M_y * R.M_rHat) := by
      refine finSum_le fun i => ?_; rw [rat_abs_mul]
      exact rat_mul_le_mul (rat_abs_nonneg _) (rat_abs_nonneg _) (R.hy i) (hθBd i)
    rw [finSum_const, ← Rat.mul_assoc] at h2; exact r_tr h1 h2
  have hNormUb : normSq θ ≤ (n : Rat) * ratSq R.M_rHat := by
    unfold normSq; rw [← finSum_const (n := n)]
    refine finSum_le fun i => rat_sq_le_sq_of_abs_le (by rw [r_abs_nn hMrH0]; exact hθBd i)
  have hYleDfit : (n : Rat) * R.M_y * R.M_rHat ≤ R.M_dfit := by
    unfold BwenBoxRegime.M_dfit; rw [Rat.mul_add, ← Rat.mul_assoc]
    exact r_le_add_r (r_mn r_nn (ratSq_nonneg _))
  have hRleDfit : (n : Rat) * ratSq R.M_rHat ≤ R.M_dfit := by
    unfold BwenBoxRegime.M_dfit; rw [Rat.mul_add]
    exact r_le_add_l (r_mn r_nn (r_mn R.hMy hMrH0))
  have h32nu : 32 * (n : Rat) * u64 ≤ 1 / 2 := by
    rw [Rat.mul_assoc]
    exact r_tr (r_ml hnu33 r_nn)
      (r_tr (p2_nat_mul_le 32 5 (-33) (-28) rfl rfl) (p2_le_frac (-28) 1 1 2 rfl rfl))
  have hhi2NN : 0 ≤ f64ValRat hi2 := r_tr (normSq_nonneg θ) hhi2Lo
  have hhi2Bd : f64ValRat hi2 ≤
      (3 / 2) * ((n : Rat) * ratSq R.M_rHat) + 32 * (n : Rat) * eta64 := by
    have h1 := r_tr hhi2Hi (r_add_le hNormUb (r_ar (r_mr h32nu (r_mn r_nn (ratSq_nonneg _)))))
    rwa [← Rat.add_assoc, show (n : Rat) * ratSq R.M_rHat + (1 / 2) * ((n : Rat) * ratSq R.M_rHat) =
      (1 + 1 / 2) * ((n : Rat) * ratSq R.M_rHat) by rw [Rat.add_mul, Rat.one_mul],
      r_nadd_q 1 1 2 3 rfl] at h1
  have htauSqUb : ratSq (f64ValRat tauHi) ≤
      2 * (n : Rat) * ratSq R.M_rHat + 300 * (n : Rat) * eta64 := by
    have hsq := f64Sqrt_sq_ub hhi2NN htauNN htauSqrtUb
    have h1 := r_tr hsq (r_ar (r_ml hhi2Bd (r_qnn 5 4 rfl)))
    rw [Rat.mul_add, ← Rat.mul_assoc (5 / 4), Rat.mul_assoc 32, ← Rat.mul_assoc (5 / 4)] at h1
    have h256 : 256 * eta64 ≤ 256 * ((n : Rat) * eta64) :=
      r_ml (r_le_scale hn1R r_eta_nn) r_nn
    have h2 := r_tr h1 (r_al h256)
    rw [Rat.add_assoc, ← Rat.add_mul, r_qmul_n 5 4 32 40 rfl, r_nadd 40 256 296 rfl] at h2
    rw [Rat.mul_assoc 2, Rat.mul_assoc 300]
    exact r_tr h2 (r_add_le
      (r_mr (r_qmul_q_le_n 5 4 3 2 2 rfl) (r_mn r_nn (ratSq_nonneg _)))
      (r_mr (r_nle 296 300 rfl) hneNN))
  have hhalfNN : 0 ≤ (1 / 2) * f64ValRat hi2 := r_mn (r_qnn 1 2 rfl) hhi2NN
  have hhi2Dfit : f64ValRat hi2 ≤ (3 / 2) * R.M_dfit + 32 * (n : Rat) * eta64 :=
    r_tr hhi2Bd (r_ar (r_ml hRleDfit (r_qnn 3 2 rfl)))
  have hhalf950 : ((1 / 2) * f64ValRat hi2).abs ≤ pow2Z 950 := by
    rw [r_abs_nn hhalfNN]
    have h1 : (3 / 2) * R.M_dfit ≤ pow2Z 867 :=
      r_tr (r_ml hMdfit866 (r_qnn 3 2 rfl))
        (r_tr (r_mr (r_qle_n 3 2 2 rfl) (Rat.le_of_lt (pow2Z_pos 866)))
          (p2_nat_mul_le 2 1 866 867 rfl rfl))
    have h2 : 32 * (n : Rat) * eta64 ≤ pow2Z 867 := by
      rw [Rat.mul_assoc]
      exact r_tr (r_ml hne1055 r_nn) (p2_nat_mul_le 32 5 (-1055) 867 rfl rfl)
    exact r_tr (r_scale_le (r_qle_n 1 2 1 rfl) hhi2NN)
      (r_tr hhi2Dfit (p2_sum_le (k := 867) h1 h2 rfl rfl rfl))
  refine ⟨htauSqUb, hhalf950, fun halfTt hhGe hhLe => ?_⟩
  rw [r_abs_nn hhalfNN] at hhLe
  have hhhNN : 0 ≤ f64ValRat halfTt := r_tr hhalfNN hhGe
  have hn1NN : 0 ≤ (n : Rat) + 1 := r_an r_nn r_nn
  have hhhUb : f64ValRat halfTt ≤ (1 / 2) * normSq θ +
      20 * ((n : Rat) + 1) * u64 * R.M_dfit + 24 * ((n : Rat) + 1) * eta64 := by
    have hhalfHi : (1 / 2) * f64ValRat hi2 ≤
        (1 / 2) * normSq θ + 16 * (n : Rat) * u64 * R.M_dfit + 16 * (n : Rat) * eta64 := by
      have h1 := r_ml hhi2Hi (r_qnn 1 2 rfl)
      rw [Rat.mul_add, Rat.mul_add, ← Rat.add_assoc] at h1
      have hA : (1 / 2) * (32 * (n : Rat) * u64 * ((n : Rat) * ratSq R.M_rHat)) ≤
          16 * (n : Rat) * u64 * R.M_dfit := by
        rw [show (1 / 2) * (32 * (n : Rat) * u64 * ((n : Rat) * ratSq R.M_rHat)) =
          ((1 / 2) * 32) * ((n : Rat) * u64 * ((n : Rat) * ratSq R.M_rHat)) by ac_rfl,
          r_qmul_n 1 2 32 16 rfl, Rat.mul_assoc 16, Rat.mul_assoc 16]
        exact r_ml (r_ml hRleDfit (r_mn r_nn r_u64_nn)) r_nn
      have hB : (1 / 2) * (32 * (n : Rat) * eta64) = 16 * (n : Rat) * eta64 := by
        rw [show (1 / 2) * (32 * (n : Rat) * eta64) = ((1 / 2) * 32) * (n : Rat) * eta64 by ac_rfl,
          r_qmul_n 1 2 32 16 rfl]
      rw [hB] at h1; exact r_tr h1 (r_ar (r_al hA))
    have h4uH : 4 * u64 * ((1 / 2) * f64ValRat hi2) ≤
        3 * u64 * R.M_dfit + 4 * (n : Rat) * eta64 := by
      rw [show 4 * u64 * ((1 / 2) * f64ValRat hi2) = (2 * u64) * f64ValRat hi2 by
        rw [show (4 : Rat) * u64 * ((1 / 2) * f64ValRat hi2) =
          (4 * (1 / 2)) * u64 * f64ValRat hi2 by ac_rfl, r_nmul_q 4 1 2 2 rfl]]
      have h1 := r_ml hhi2Dfit (r_mn (r_n0 2) r_u64_nn)
      rw [Rat.mul_add] at h1
      have hA : 2 * u64 * ((3 / 2) * R.M_dfit) = 3 * u64 * R.M_dfit := by
        rw [show 2 * u64 * ((3 / 2) * R.M_dfit) = (2 * (3 / 2)) * u64 * R.M_dfit by ac_rfl,
          r_nmul_q 2 3 2 3 rfl]
      have hB : 2 * u64 * (32 * (n : Rat) * eta64) ≤ 4 * (n : Rat) * eta64 := by
        rw [show 2 * u64 * (32 * (n : Rat) * eta64) =
          (4 * u64 * 16) * ((n : Rat) * eta64) by
            rw [show (4 : Rat) * u64 * 16 * ((n : Rat) * eta64) =
                (4 * 16) * (u64 * ((n : Rat) * eta64)) by ac_rfl,
              show 2 * u64 * (32 * (n : Rat) * eta64) =
                (2 * 32) * (u64 * ((n : Rat) * eta64)) by ac_rfl,
              r_nmul 4 16 64 rfl, r_nmul 2 32 64 rfl],
          Rat.mul_assoc 4 (n : Rat)]
        exact r_mr (r_tr (r_mr u64_4_le_one_div_8 r_nn) (r_qmul_n_le 1 8 16 4 rfl)) hneNN
      rw [hA] at h1; exact r_tr h1 (r_al hB)
    have hComb := r_tr hhLe (r_add3_le hhalfHi h4uH Rat.le_refl)
    refine r_tr hComb ?_
    rw [show (1 / 2) * normSq θ + 16 * (n : Rat) * u64 * R.M_dfit + 16 * (n : Rat) * eta64 +
        (3 * u64 * R.M_dfit + 4 * (n : Rat) * eta64) + 4 * eta64 =
      (1 / 2) * normSq θ + (16 * ((n : Rat) * (u64 * R.M_dfit)) + 3 * (u64 * R.M_dfit)) +
        ((16 + 4) * ((n : Rat) * eta64) + 4 * eta64) by rw [Rat.add_mul]; ac_rfl,
      r_nadd 16 4 20 rfl,
      show 20 * ((n : Rat) + 1) * u64 * R.M_dfit =
        20 * ((n : Rat) * (u64 * R.M_dfit)) + 20 * (u64 * R.M_dfit) by
          rw [Rat.mul_add, Rat.mul_one, Rat.add_mul, Rat.add_mul]; ac_rfl,
      show 24 * ((n : Rat) + 1) * eta64 = 24 * ((n : Rat) * eta64) + 24 * eta64 by
        rw [Rat.mul_add, Rat.mul_one, Rat.add_mul]; ac_rfl]
    exact r_add3_le Rat.le_refl
      (r_add_le (r_mr (r_nle 16 20 rfl) (r_mn r_nn (r_mn r_u64_nn hMdfitNN)))
        (r_mr (r_nle 3 20 rfl) (r_mn r_u64_nn hMdfitNN)))
      (r_add_le (r_mr (r_nle 20 24 rfl) hneNN) (r_mr (r_nle 4 24 rfl) r_eta_nn))
  have hlo1Abs : (f64ValRat lo1).abs ≤ (3 / 2) * R.M_dfit + 32 * (n : Rat) * eta64 := by
    have hE : 32 * (n : Rat) * u64 * ((n : Rat) * R.M_y * R.M_rHat) + 32 * (n : Rat) * eta64 ≤
        (1 / 2) * R.M_dfit + 32 * (n : Rat) * eta64 :=
      r_ar (r_tr (r_ml hYleDfit (r_mn (r_mn r_nn r_nn) r_u64_nn)) (r_mr h32nu hMdfitNN))
    have h1 := r_abs_of_band (r_tr hDotAbs hYleDfit) (r_tr (r_sub_le Rat.le_refl hE) hlo1Lo)
      (r_tr hlo1Hi (r_le_add_r (r_an (r_mn (r_qnn 1 2 rfl) hMdfitNN)
        (r_mn (r_mn r_nn r_nn) r_eta_nn))))
    rwa [← Rat.add_assoc, r_one_add_mul, r_nadd_q 1 1 2 3 rfl] at h1
  have h80nu : 80 * ((n : Rat) + 1) * u64 ≤ 1 := by
    have hn1_2n : (n : Rat) + 1 ≤ 2 * (n : Rat) := by
      rw [r_two_mul]; exact r_al hn1R
    have h1 : 80 * ((n : Rat) + 1) * u64 ≤ 160 * ((n : Rat) * u64) := by
      rw [show 160 * ((n : Rat) * u64) = 80 * (2 * (n : Rat)) * u64 by
        rw [(r_nmul 80 2 160 rfl).symm]; ac_rfl]
      exact r_mr (r_ml hn1_2n r_nn) r_u64_nn
    exact r_tr h1 (r_tr (r_ml hnu33 r_nn) (r_tr (p2_nat_mul_le 160 8 (-33) 0 rfl rfl)
      (p2_le_one rfl)))
  have hhhAbs : (f64ValRat halfTt).abs ≤ (3 / 2) * R.M_dfit + 24 * ((n : Rat) + 1) * eta64 := by
    rw [r_abs_nn hhhNN]
    have h20 : 20 * ((n : Rat) + 1) * u64 ≤ 1 :=
      r_tr (r_mr (r_mr (r_nle 20 80 rfl) hn1NN) r_u64_nn) h80nu
    have h1 : (1 / 2) * normSq θ + 20 * ((n : Rat) + 1) * u64 * R.M_dfit ≤ (3 / 2) * R.M_dfit := by
      have hA := r_ml (r_tr hNormUb hRleDfit) (r_qnn 1 2 rfl)
      have hB := r_scale_le h20 hMdfitNN
      have hC := r_add_le hA hB
      rwa [Rat.add_comm ((1 / 2) * R.M_dfit), r_one_add_mul,
        r_nadd_q 1 1 2 3 rfl] at hC
    exact r_tr hhhUb (r_ar h1)
  have hDiffAbs : (f64ValRat lo1 - f64ValRat halfTt).abs ≤
      3 * R.M_dfit + 56 * ((n : Rat) + 1) * eta64 := by
    have h1 := r_tr r_abs_sub_le (r_add_le hlo1Abs hhhAbs)
    have h32 : 32 * (n : Rat) * eta64 ≤ 32 * ((n : Rat) + 1) * eta64 :=
      r_mr (r_ml (r_le_add_r r_nn) r_nn) r_eta_nn
    have h2 := r_tr h1 (r_ar (r_al h32))
    rwa [show (3 / 2) * R.M_dfit + 32 * ((n : Rat) + 1) * eta64 +
      ((3 / 2) * R.M_dfit + 24 * ((n : Rat) + 1) * eta64) =
      (3 / 2 + 3 / 2) * R.M_dfit + (32 + 24) * (((n : Rat) + 1) * eta64) by
        rw [Rat.add_mul, Rat.add_mul]; ac_rfl,
      r_qadd_q 3 2 3 2 6 2 rfl, r_qeq_n 6 2 3 rfl, r_nadd 32 24 56 rfl,
      ← Rat.mul_assoc 56] at h2
  have hDiff950 : (f64ValRat lo1 - f64ValRat halfTt).abs ≤ pow2Z 950 := by
    have h1 : 3 * R.M_dfit ≤ pow2Z 868 :=
      r_tr (r_ml hMdfit866 r_nn) (p2_nat_mul_le 3 2 866 868 rfl rfl)
    have h2 : 56 * ((n : Rat) + 1) * eta64 ≤ pow2Z 868 := by
      have hn1_2n : (n : Rat) + 1 ≤ 2 * (n : Rat) := by rw [r_two_mul]; exact r_al hn1R
      have hA : 56 * ((n : Rat) + 1) * eta64 ≤ 112 * ((n : Rat) * eta64) := by
        rw [show 112 * ((n : Rat) * eta64) = 56 * (2 * (n : Rat)) * eta64 by
          rw [(r_nmul 56 2 112 rfl).symm]; ac_rfl]
        exact r_mr (r_ml hn1_2n r_nn) r_eta_nn
      exact r_tr hA (r_tr (r_ml hne1055 r_nn) (p2_nat_mul_le 112 7 (-1055) 868 rfl rfl))
    exact r_tr hDiffAbs (p2_sum_le (k := 868) h1 h2 rfl rfl rfl)
  refine ⟨hDiff950, fun dualFitLo hdfGe hdfLe => ?_⟩
  have hdfUb : f64ValRat dualFitLo ≤ dot B.y θ - (1 / 2) * normSq θ :=
    r_tr hdfLe (r_sub_le hlo1Hi (r_tr (r_ml hhi2Lo (r_qnn 1 2 rfl)) hhGe))
  have hdfLo : dot B.y θ - (1 / 2) * normSq θ - 80 * ((n : Rat) + 1) * u64 * R.M_dfit -
      80 * ((n : Rat) + 1) * eta64 ≤ f64ValRat dualFitLo := by
    have hlo1Dfit : dot B.y θ - (32 * (n : Rat) * u64 * R.M_dfit + 32 * (n : Rat) * eta64) ≤
        f64ValRat lo1 :=
      r_tr (r_sub_le Rat.le_refl (r_ar (r_ml hYleDfit (r_mn (r_mn r_nn r_nn) r_u64_nn))))
        hlo1Lo
    have h4uDiff : 4 * u64 * (f64ValRat lo1 - f64ValRat halfTt).abs ≤
        12 * u64 * R.M_dfit + 7 * ((n : Rat) + 1) * eta64 := by
      have h1 := r_ml hDiffAbs (r_mn (r_n0 4) r_u64_nn)
      rw [Rat.mul_add] at h1
      have hA : 4 * u64 * (3 * R.M_dfit) = 12 * u64 * R.M_dfit := by
        rw [show 4 * u64 * (3 * R.M_dfit) = (4 * 3) * u64 * R.M_dfit by ac_rfl,
          r_nmul 4 3 12 rfl]
      have hB : 4 * u64 * (56 * ((n : Rat) + 1) * eta64) ≤ 7 * ((n : Rat) + 1) * eta64 := by
        rw [show 4 * u64 * (56 * ((n : Rat) + 1) * eta64) =
          (4 * u64 * 56) * (((n : Rat) + 1) * eta64) by ac_rfl, Rat.mul_assoc 7]
        exact r_mr (r_tr (r_mr u64_4_le_one_div_8 r_nn) (r_qmul_n_le 1 8 56 7 rfl))
          (r_mn hn1NN r_eta_nn)
      rw [hA] at h1; exact r_tr h1 (r_al hB)
    have hSub1 := r_sub_le (r_sub_le (r_sub_le hlo1Dfit hhhUb) h4uDiff)
      (Rat.le_refl (a := 4 * eta64))
    have hStep := r_tr hSub1 hdfGe
    refine r_tr ?_ hStep
    have hErrLe : 32 * (n : Rat) * u64 * R.M_dfit + 32 * (n : Rat) * eta64 +
        (20 * ((n : Rat) + 1) * u64 * R.M_dfit + 24 * ((n : Rat) + 1) * eta64) +
        (12 * u64 * R.M_dfit + 7 * ((n : Rat) + 1) * eta64) + 4 * eta64 ≤
        80 * ((n : Rat) + 1) * u64 * R.M_dfit + 80 * ((n : Rat) + 1) * eta64 := by
      have hU : 32 * (n : Rat) * u64 * R.M_dfit + 20 * ((n : Rat) + 1) * u64 * R.M_dfit +
          12 * u64 * R.M_dfit ≤ 80 * ((n : Rat) + 1) * u64 * R.M_dfit := by
        have h32 : 32 * (n : Rat) * u64 * R.M_dfit ≤ 32 * ((n : Rat) + 1) * u64 * R.M_dfit :=
          r_mr (r_mr (r_ml (r_le_add_r r_nn) r_nn) r_u64_nn) hMdfitNN
        have h12 : 12 * u64 * R.M_dfit ≤ 12 * ((n : Rat) + 1) * u64 * R.M_dfit := by
          rw [show 12 * u64 * R.M_dfit = 12 * 1 * u64 * R.M_dfit by rw [Rat.mul_one]]
          exact r_mr (r_mr (r_ml (r_le_add_l r_nn) r_nn) r_u64_nn) hMdfitNN
        refine r_tr (r_add3_le h32 Rat.le_refl h12) ?_
        rw [show 32 * ((n : Rat) + 1) * u64 * R.M_dfit + 20 * ((n : Rat) + 1) * u64 * R.M_dfit +
            12 * ((n : Rat) + 1) * u64 * R.M_dfit =
          (32 + 20 + 12) * (((n : Rat) + 1) * u64 * R.M_dfit) by
            rw [Rat.add_mul, Rat.add_mul]; ac_rfl,
          r_nadd 32 20 52 rfl, r_nadd 52 12 64 rfl,
          show 80 * ((n : Rat) + 1) * u64 * R.M_dfit =
            80 * (((n : Rat) + 1) * u64 * R.M_dfit) by ac_rfl]
        exact r_mr (r_nle 64 80 rfl) (r_mn (r_mn hn1NN r_u64_nn) hMdfitNN)
      have hE : 32 * (n : Rat) * eta64 + 24 * ((n : Rat) + 1) * eta64 +
          7 * ((n : Rat) + 1) * eta64 + 4 * eta64 ≤ 80 * ((n : Rat) + 1) * eta64 := by
        have h32 : 32 * (n : Rat) * eta64 ≤ 32 * ((n : Rat) + 1) * eta64 :=
          r_mr (r_ml (r_le_add_r r_nn) r_nn) r_eta_nn
        have h4 : 4 * eta64 ≤ 4 * ((n : Rat) + 1) * eta64 := by
          rw [show 4 * eta64 = 4 * 1 * eta64 by rw [Rat.mul_one]]
          exact r_mr (r_ml (r_le_add_l r_nn) r_nn) r_eta_nn
        refine r_tr (r_add_le (r_add3_le h32 Rat.le_refl Rat.le_refl) h4) ?_
        rw [show 32 * ((n : Rat) + 1) * eta64 + 24 * ((n : Rat) + 1) * eta64 +
            7 * ((n : Rat) + 1) * eta64 + 4 * ((n : Rat) + 1) * eta64 =
          (32 + 24 + 7 + 4) * (((n : Rat) + 1) * eta64) by
            rw [Rat.add_mul, Rat.add_mul, Rat.add_mul]; ac_rfl,
          r_nadd 32 24 56 rfl, r_nadd 56 7 63 rfl, r_nadd 63 4 67 rfl,
          Rat.mul_assoc 80]
        exact r_mr (r_nle 67 80 rfl) (r_mn hn1NN r_eta_nn)
      have hComb := r_add_le hU hE
      rwa [show 32 * (n : Rat) * u64 * R.M_dfit + 20 * ((n : Rat) + 1) * u64 * R.M_dfit +
          12 * u64 * R.M_dfit + (32 * (n : Rat) * eta64 + 24 * ((n : Rat) + 1) * eta64 +
          7 * ((n : Rat) + 1) * eta64 + 4 * eta64) =
        32 * (n : Rat) * u64 * R.M_dfit + 32 * (n : Rat) * eta64 +
          (20 * ((n : Rat) + 1) * u64 * R.M_dfit + 24 * ((n : Rat) + 1) * eta64) +
          (12 * u64 * R.M_dfit + 7 * ((n : Rat) + 1) * eta64) + 4 * eta64 by ac_rfl] at hComb
    have hRew := r_sub_le (Rat.le_refl (a := dot B.y θ - (1 / 2) * normSq θ)) hErrLe
    rw [show dot B.y θ - (1 / 2) * normSq θ -
        (80 * ((n : Rat) + 1) * u64 * R.M_dfit + 80 * ((n : Rat) + 1) * eta64) =
      dot B.y θ - (1 / 2) * normSq θ - 80 * ((n : Rat) + 1) * u64 * R.M_dfit -
        80 * ((n : Rat) + 1) * eta64 by
          simp only [Rat.sub_eq_add_neg, Rat.neg_add]; ac_rfl,
      show dot B.y θ - (1 / 2) * normSq θ -
        (32 * (n : Rat) * u64 * R.M_dfit + 32 * (n : Rat) * eta64 +
          (20 * ((n : Rat) + 1) * u64 * R.M_dfit + 24 * ((n : Rat) + 1) * eta64) +
          (12 * u64 * R.M_dfit + 7 * ((n : Rat) + 1) * eta64) + 4 * eta64) =
      dot B.y θ - (32 * (n : Rat) * u64 * R.M_dfit + 32 * (n : Rat) * eta64) -
        ((1 / 2) * normSq θ + 20 * ((n : Rat) + 1) * u64 * R.M_dfit +
          24 * ((n : Rat) + 1) * eta64) -
        (12 * u64 * R.M_dfit + 7 * ((n : Rat) + 1) * eta64) - 4 * eta64 by
          simp only [Rat.sub_eq_add_neg, Rat.neg_add]; ac_rfl] at hRew
    exact hRew
  have hdfAbs : (f64ValRat dualFitLo).abs ≤ 4 * R.M_dfit + 80 * ((n : Rat) + 1) * eta64 := by
    have hExactAbs : (dot B.y θ - (1 / 2) * normSq θ).abs ≤ 2 * R.M_dfit := by
      have hHalfAbs : ((1 / 2) * normSq θ).abs ≤ R.M_dfit := by
        rw [r_abs_nn (r_mn (r_qnn 1 2 rfl) (normSq_nonneg θ))]
        exact r_tr (r_scale_le (r_qle_n 1 2 1 rfl) (normSq_nonneg θ)) (r_tr hNormUb hRleDfit)
      have h1 := r_tr r_abs_sub_le (r_add_le (r_tr hDotAbs hYleDfit) hHalfAbs)
      rwa [← r_two_mul] at h1
    have hBand := r_abs_of_band hExactAbs
      (by
        have h1 : 80 * ((n : Rat) + 1) * u64 * R.M_dfit + 80 * ((n : Rat) + 1) * eta64 ≤
            R.M_dfit + 80 * ((n : Rat) + 1) * eta64 := r_ar (r_scale_le h80nu hMdfitNN)
        have h2 := r_sub_le (Rat.le_refl (a := dot B.y θ - (1 / 2) * normSq θ)) h1
        rw [show dot B.y θ - (1 / 2) * normSq θ -
          (80 * ((n : Rat) + 1) * u64 * R.M_dfit + 80 * ((n : Rat) + 1) * eta64) =
          dot B.y θ - (1 / 2) * normSq θ - 80 * ((n : Rat) + 1) * u64 * R.M_dfit -
            80 * ((n : Rat) + 1) * eta64 by
              simp only [Rat.sub_eq_add_neg, Rat.neg_add]; ac_rfl] at h2
        exact r_tr h2 hdfLo)
      (r_tr hdfUb (r_le_add_r (r_an hMdfitNN (r_mn (r_mn r_nn hn1NN) r_eta_nn))))
    refine r_tr hBand ?_
    rw [← Rat.add_assoc, show 2 * R.M_dfit + R.M_dfit = (2 + 1) * R.M_dfit by
      rw [Rat.add_mul, Rat.one_mul], r_nadd 2 1 3 rfl]
    exact r_ar (r_mr (r_nle 3 4 rfl) hMdfitNN)
  exact ⟨hdfUb, hdfLo, hdfAbs⟩

public theorem dualLowerComp_final_ub {n p : Nat} {B : BwenProblem n p} (R : BwenBoxRegime B)
    {θ : RVec n} {dualFitLo ogHi : BitVec 64}
    (hθBd : ∀ i : Fin n, (θ i).abs ≤ R.M_rHat)
    (hdfUb : f64ValRat dualFitLo ≤ dot B.y θ - (1 / 2) * normSq θ)
    (hdfLo : dot B.y θ - (1 / 2) * normSq θ - 80 * ((n : Rat) + 1) * u64 * R.M_dfit -
      80 * ((n : Rat) + 1) * eta64 ≤ f64ValRat dualFitLo)
    (hdfAbs : (f64ValRat dualFitLo).abs ≤ 4 * R.M_dfit + 80 * ((n : Rat) + 1) * eta64)
    (hogLo : finSum (fun c => B.conjCoord c (B.xtVec θ c)) ≤ f64ValRat ogHi)
    (hogUb : f64ValRat ogHi ≤ finSum (fun c => B.conjCoord c (B.xtVec θ c)) +
      (3 / 2) * (p : Rat) * R.δ_conj + 16 * ((p : Rat) + 1) * u64 * R.M_conj +
      16 * ((p : Rat) + 1) * eta64) :
    (0 + f64ValRat ogHi).abs ≤ pow2Z 950 ∧
    ∀ omHi : BitVec 64,
      0 + f64ValRat ogHi ≤ f64ValRat omHi →
      f64ValRat omHi ≤ 0 + f64ValRat ogHi + 4 * u64 * (0 + f64ValRat ogHi).abs + 4 * eta64 →
      (f64ValRat dualFitLo - f64ValRat omHi).abs ≤ pow2Z 950 ∧
      ∀ dLo : BitVec 64,
        f64ValRat dualFitLo - f64ValRat omHi -
          4 * u64 * (f64ValRat dualFitLo - f64ValRat omHi).abs - 4 * eta64 ≤ f64ValRat dLo →
        f64ValRat dLo ≤ f64ValRat dualFitLo - f64ValRat omHi →
        B.dualObj θ - R.E_dual_lo ≤ f64ValRat dLo ∧ f64ValRat dLo ≤ B.dualObj θ := by
  have hnM := R.hDims.2.1; have hpM := R.hDims.2.2.2
  have hp1R : (1 : Rat) ≤ (p : Rat) := Rat.natCast_le_natCast.mpr R.hDims.2.2.1
  have ⟨hMconj868, hMdfit866⟩ := regime_M_conj_le_868 R
  have ⟨hδcNN, hpδc860⟩ := regime_δ_conj_le_860 R
  have hMconjNN := R.M_conj_nonneg; have hMdfitNN := R.M_dfit_nonneg
  have hp1NN : 0 ≤ (p : Rat) + 1 := r_an r_nn r_nn
  have hnp1NN : 0 ≤ (n : Rat) + (p : Rat) + 1 := r_an (r_an r_nn r_nn) r_nn
  have hp1_2p : (p : Rat) + 1 ≤ 2 * (p : Rat) := by rw [r_two_mul]; exact r_al hp1R
  have hSumAbs : (finSum (fun c : Fin p => B.conjCoord c (B.xtVec θ c))).abs ≤ R.M_conj := by
    have h1 := finSum_abs_le_l1 (fun c : Fin p => B.conjCoord c (B.xtVec θ c)); unfold l1Norm at h1
    have h2 : finSum (fun c : Fin p => (B.conjCoord c (B.xtVec θ c)).abs) ≤
        finSum (fun _ : Fin p => R.M_β * (R.M_dual_v + R.M_lam) + R.M_ρ * ratSq R.M_β) :=
      finSum_le fun c => regime_conjCoord_abs_le R hθBd c
    rw [finSum_const] at h2; unfold BwenBoxRegime.M_conj; exact r_tr h1 h2
  have h24pu : 24 * ((p : Rat) + 1) * u64 ≤ 1 := by
    have h1 : 24 * ((p : Rat) + 1) * u64 ≤ 48 * ((p : Rat) * u64) := by
      rw [show 48 * ((p : Rat) * u64) = 24 * (2 * (p : Rat)) * u64 by
        rw [(r_nmul 24 2 48 rfl).symm]; ac_rfl]
      exact r_mr (r_ml hp1_2p r_nn) r_u64_nn
    exact r_tr h1 (r_tr (r_ml (r_dim_u64 hpM) r_nn)
      (r_tr (p2_nat_mul_le 48 6 (-33) 0 rfl rfl) (p2_le_one rfl)))
  have h16pu : 16 * ((p : Rat) + 1) * u64 ≤ 1 :=
    r_tr (r_mr (r_mr (r_nle 16 24 rfl) hp1NN) r_u64_nn) h24pu
  have hOgAbs : (f64ValRat ogHi).abs ≤
      2 * R.M_conj + (3 / 2) * (p : Rat) * R.δ_conj + 16 * ((p : Rat) + 1) * eta64 := by
    have hE : (3 / 2) * (p : Rat) * R.δ_conj + 16 * ((p : Rat) + 1) * u64 * R.M_conj +
        16 * ((p : Rat) + 1) * eta64 ≤
        R.M_conj + (3 / 2) * (p : Rat) * R.δ_conj + 16 * ((p : Rat) + 1) * eta64 := by
      rw [Rat.add_comm R.M_conj]
      exact r_ar (r_al (r_scale_le h16pu hMconjNN))
    have hNN : 0 ≤ R.M_conj + (3 / 2) * (p : Rat) * R.δ_conj + 16 * ((p : Rat) + 1) * eta64 :=
      r_an (r_an hMconjNN (r_mn (r_mn (r_qnn 3 2 rfl) r_nn) hδcNN))
        (r_mn (r_mn r_nn hp1NN) r_eta_nn)
    have hB := r_abs_of_band hSumAbs (r_tr (r_sub_le_self hNN) hogLo)
      (by
        rw [Rat.add_assoc (finSum _), Rat.add_assoc (finSum _)] at hogUb
        exact r_tr hogUb (r_al hE))
    rwa [show R.M_conj + (R.M_conj + (3 / 2) * (p : Rat) * R.δ_conj +
        16 * ((p : Rat) + 1) * eta64) =
      2 * R.M_conj + (3 / 2) * (p : Rat) * R.δ_conj + 16 * ((p : Rat) + 1) * eta64 by
        rw [r_two_mul]; ac_rfl] at hB
  have h80e : 80 * ((n : Rat) + (p : Rat) + 1) * eta64 ≤ pow2Z 866 := by
    have hnp22 : (n : Rat) + (p : Rat) + 1 ≤ pow2Z 22 :=
      p2_sum_le (k := 21) (p2_sum1 20 (r_dim20 hnM) (r_dim20 hpM) rfl rfl)
        (p2_one_le (b := 21) rfl) rfl rfl rfl
    have h1 := p2_mul_le hnp1NN r_eta_nn hnp22 Rat.le_refl (c := -1053) rfl
    rw [Rat.mul_assoc]
    exact r_tr (r_ml h1 r_nn) (p2_nat_mul_le 80 7 (-1053) 866 rfl rfl)
  have h16pe866 : 16 * ((p : Rat) + 1) * eta64 ≤ pow2Z 866 := by
    have h1 : 16 * ((p : Rat) + 1) * eta64 ≤ 80 * ((n : Rat) + (p : Rat) + 1) * eta64 :=
      r_mr (rat_mul_le_mul r_nn hp1NN (r_nle 16 80 rfl)
        (by rw [Rat.add_assoc (n : Rat)]; exact r_le_add_l r_nn)) r_eta_nn
    exact r_tr h1 h80e
  have hog950 : (0 + f64ValRat ogHi).abs ≤ pow2Z 950 := by
    rw [Rat.zero_add]
    have h1 : 2 * R.M_conj ≤ pow2Z 869 :=
      r_tr (r_ml hMconj868 r_nn) (p2_nat_mul_le 2 1 868 869 rfl rfl)
    have h2 : (3 / 2) * (p : Rat) * R.δ_conj ≤ pow2Z 861 := by
      rw [Rat.mul_assoc]
      exact r_tr (r_ml hpδc860 (r_qnn 3 2 rfl))
        (r_tr (r_mr (r_qle_n 3 2 2 rfl) (Rat.le_of_lt (pow2Z_pos 860)))
          (p2_nat_mul_le 2 1 860 861 rfl rfl))
    exact r_tr hOgAbs (p2_sum_le (k := 870) (p2_sum1 869 h1 h2 rfl rfl)
      h16pe866 rfl rfl rfl)
  refine ⟨hog950, fun omHi homGe homLe => ?_⟩
  rw [Rat.zero_add] at homGe homLe
  have hpδNN : 0 ≤ (p : Rat) * R.δ_conj := r_mn r_nn hδcNN
  have h4uOg : 4 * u64 * (f64ValRat ogHi).abs ≤
      8 * u64 * R.M_conj + (3 / 16) * (p : Rat) * R.δ_conj + 2 * ((p : Rat) + 1) * eta64 := by
    have h1 := r_ml hOgAbs (r_mn (r_n0 4) r_u64_nn)
    rw [Rat.mul_add, Rat.mul_add] at h1
    have hA : 4 * u64 * (2 * R.M_conj) = 8 * u64 * R.M_conj := by
      rw [show 4 * u64 * (2 * R.M_conj) = (4 * 2) * u64 * R.M_conj by ac_rfl,
        r_nmul 4 2 8 rfl]
    have hB : 4 * u64 * ((3 / 2) * (p : Rat) * R.δ_conj) ≤ (3 / 16) * (p : Rat) * R.δ_conj := by
      rw [show 4 * u64 * ((3 / 2) * (p : Rat) * R.δ_conj) =
          (4 * u64 * (3 / 2)) * ((p : Rat) * R.δ_conj) by ac_rfl, Rat.mul_assoc (3 / 16)]
      exact r_mr (r_tr (r_mr u64_4_le_one_div_8 (r_qnn 3 2 rfl))
        (r_qmul_q_le 1 8 3 2 3 16 rfl)) hpδNN
    have hC : 4 * u64 * (16 * ((p : Rat) + 1) * eta64) ≤ 2 * ((p : Rat) + 1) * eta64 := by
      rw [show 4 * u64 * (16 * ((p : Rat) + 1) * eta64) =
          (4 * u64 * 16) * (((p : Rat) + 1) * eta64) by ac_rfl, Rat.mul_assoc 2]
      exact r_mr (r_tr (r_mr u64_4_le_one_div_8 r_nn) (r_qmul_n_le 1 8 16 2 rfl))
        (r_mn hp1NN r_eta_nn)
    rw [hA] at h1; exact r_tr h1 (r_add3_le Rat.le_refl hB hC)
  have homUb : f64ValRat omHi ≤ finSum (fun c => B.conjCoord c (B.xtVec θ c)) +
      (14 / 8) * (p : Rat) * R.δ_conj + 24 * ((p : Rat) + 1) * u64 * R.M_conj +
      22 * ((p : Rat) + 1) * eta64 := by
    have hStep := r_tr homLe (r_add3_le hogUb h4uOg Rat.le_refl)
    have h8u : 8 * u64 * R.M_conj ≤ 8 * ((p : Rat) + 1) * u64 * R.M_conj := by
      rw [show 8 * u64 * R.M_conj = 8 * 1 * u64 * R.M_conj by rw [Rat.mul_one]]
      exact r_mr (r_mr (r_ml (r_le_add_l r_nn) r_nn) r_u64_nn) hMconjNN
    have h4e : 4 * eta64 ≤ 4 * ((p : Rat) + 1) * eta64 := by
      rw [show 4 * eta64 = 4 * 1 * eta64 by rw [Rat.mul_one]]
      exact r_mr (r_ml (r_le_add_l r_nn) r_nn) r_eta_nn
    refine r_tr hStep ?_
    rw [show finSum (fun c => B.conjCoord c (B.xtVec θ c)) + (3 / 2) * (p : Rat) * R.δ_conj +
        16 * ((p : Rat) + 1) * u64 * R.M_conj + 16 * ((p : Rat) + 1) * eta64 +
        (8 * u64 * R.M_conj + (3 / 16) * (p : Rat) * R.δ_conj + 2 * ((p : Rat) + 1) * eta64) +
        4 * eta64 =
      finSum (fun c => B.conjCoord c (B.xtVec θ c)) +
        ((3 / 2 + 3 / 16) * ((p : Rat) * R.δ_conj)) +
        (16 * ((p : Rat) + 1) * u64 * R.M_conj + 8 * u64 * R.M_conj) +
        ((16 + 2) * (((p : Rat) + 1) * eta64) + 4 * eta64) by
          rw [Rat.add_mul, Rat.add_mul]; ac_rfl]
    refine r_add_le (r_add3_le Rat.le_refl ?_ ?_) ?_
    · rw [Rat.mul_assoc (14 / 8)]; exact r_mr (r_qadd_q_le 3 2 3 16 14 8 rfl) hpδNN
    · refine r_tr (r_al h8u) ?_
      rw [show 16 * ((p : Rat) + 1) * u64 * R.M_conj + 8 * ((p : Rat) + 1) * u64 * R.M_conj =
          (16 + 8) * (((p : Rat) + 1) * u64 * R.M_conj) by rw [Rat.add_mul]; ac_rfl,
        r_nadd 16 8 24 rfl]
      rw [show 24 * (((p : Rat) + 1) * u64 * R.M_conj) =
        24 * ((p : Rat) + 1) * u64 * R.M_conj by ac_rfl]
      exact Rat.le_refl
    · refine r_tr (r_al h4e) ?_
      rw [show (16 + 2) * (((p : Rat) + 1) * eta64) + 4 * ((p : Rat) + 1) * eta64 =
          ((16 + 2) + 4) * (((p : Rat) + 1) * eta64) by
            rw [Rat.mul_assoc 4, Rat.add_mul (16 + 2) 4],
        r_nadd 16 2 18 rfl, r_nadd 18 4 22 rfl, ← Rat.mul_assoc 22]
      exact Rat.le_refl
  have homAbs : (f64ValRat omHi).abs ≤
      3 * R.M_conj + 2 * (p : Rat) * R.δ_conj + 22 * ((p : Rat) + 1) * eta64 := by
    have hE : (14 / 8) * (p : Rat) * R.δ_conj + 24 * ((p : Rat) + 1) * u64 * R.M_conj +
        22 * ((p : Rat) + 1) * eta64 ≤
        2 * R.M_conj + 2 * (p : Rat) * R.δ_conj + 22 * ((p : Rat) + 1) * eta64 := by
      have hA : (14 / 8) * (p : Rat) * R.δ_conj ≤ 2 * (p : Rat) * R.δ_conj := by
        rw [Rat.mul_assoc (14 / 8), Rat.mul_assoc 2]; exact r_mr (r_qle_n 14 8 2 rfl) hpδNN
      have hB : 24 * ((p : Rat) + 1) * u64 * R.M_conj ≤ 2 * R.M_conj :=
        r_tr (r_scale_le h24pu hMconjNN) (r_le_scale (r_nle 1 2 rfl) hMconjNN)
      rw [Rat.add_comm (2 * R.M_conj)]; exact r_ar (r_add_le hA hB)
    have hNN : 0 ≤ 2 * R.M_conj + 2 * (p : Rat) * R.δ_conj + 22 * ((p : Rat) + 1) * eta64 :=
      r_an (r_an (r_mn r_nn hMconjNN) (r_mn (r_mn r_nn r_nn) hδcNN))
        (r_mn (r_mn r_nn hp1NN) r_eta_nn)
    have hB := r_abs_of_band hSumAbs (r_tr (r_sub_le_self hNN) (r_tr hogLo homGe))
      (by
        rw [Rat.add_assoc (finSum _), Rat.add_assoc (finSum _)] at homUb
        exact r_tr homUb (r_al hE))
    rwa [show R.M_conj + (2 * R.M_conj + 2 * (p : Rat) * R.δ_conj + 22 * ((p : Rat) + 1) * eta64) =
      (1 + 2) * R.M_conj + 2 * (p : Rat) * R.δ_conj + 22 * ((p : Rat) + 1) * eta64 by
        rw [Rat.add_mul, Rat.one_mul]; ac_rfl, r_nadd 1 2 3 rfl] at hB
  have hSubAbs : (f64ValRat dualFitLo - f64ValRat omHi).abs ≤
      4 * R.M_dfit + 3 * R.M_conj + 2 * (p : Rat) * R.δ_conj +
      80 * ((n : Rat) + (p : Rat) + 1) * eta64 := by
    have h1 := r_tr r_abs_sub_le (r_add_le hdfAbs homAbs)
    have hEta : 80 * ((n : Rat) + 1) * eta64 + 22 * ((p : Rat) + 1) * eta64 ≤
        80 * ((n : Rat) + (p : Rat) + 1) * eta64 := by
      have h22 : 22 * ((p : Rat) + 1) * eta64 ≤ 44 * (p : Rat) * eta64 := by
        rw [show 44 * (p : Rat) * eta64 = 22 * (2 * (p : Rat)) * eta64 by
          rw [(r_nmul 22 2 44 rfl).symm]; ac_rfl]
        exact r_mr (r_ml hp1_2p r_nn) r_eta_nn
      have hA := r_al h22 (c := 80 * ((n : Rat) + 1) * eta64)
      refine r_tr hA ?_
      rw [show 80 * ((n : Rat) + 1) * eta64 + 44 * (p : Rat) * eta64 =
          80 * ((n : Rat) * eta64 + eta64) + 44 * ((p : Rat) * eta64) by
            rw [Rat.mul_add, Rat.mul_one, Rat.add_mul, Rat.mul_add 80]; ac_rfl,
        show 80 * ((n : Rat) + (p : Rat) + 1) * eta64 =
          80 * ((n : Rat) * eta64 + eta64) + 80 * ((p : Rat) * eta64) by
            rw [Rat.mul_add, Rat.mul_add, Rat.mul_one, Rat.add_mul, Rat.add_mul,
              Rat.mul_add 80]; ac_rfl]
      exact r_al (r_mr (r_nle 44 80 rfl) (r_mn r_nn r_eta_nn))
    refine r_tr h1 ?_
    rw [show 4 * R.M_dfit + 80 * ((n : Rat) + 1) * eta64 +
        (3 * R.M_conj + 2 * (p : Rat) * R.δ_conj + 22 * ((p : Rat) + 1) * eta64) =
      (4 * R.M_dfit + 3 * R.M_conj + 2 * (p : Rat) * R.δ_conj) +
        (80 * ((n : Rat) + 1) * eta64 + 22 * ((p : Rat) + 1) * eta64) by ac_rfl]
    exact r_al hEta
  have hSub950 : (f64ValRat dualFitLo - f64ValRat omHi).abs ≤ pow2Z 950 := by
    have h1 : 4 * R.M_dfit ≤ pow2Z 868 :=
      r_tr (r_ml hMdfit866 r_nn) (p2_nat_mul_le 4 2 866 868 rfl rfl)
    have h2 : 3 * R.M_conj ≤ pow2Z 870 :=
      r_tr (r_ml hMconj868 r_nn) (p2_nat_mul_le 3 2 868 870 rfl rfl)
    have h3 : 2 * (p : Rat) * R.δ_conj ≤ pow2Z 861 := by
      rw [Rat.mul_assoc]; exact r_tr (r_ml hpδc860 r_nn) (p2_nat_mul_le 2 1 860 861 rfl rfl)
    rw [Rat.add_assoc (4 * R.M_dfit + 3 * R.M_conj)] at hSubAbs
    exact r_tr hSubAbs (p2_sum_le (k := 871) (p2_sum1 870 h1 h2 rfl rfl)
      (p2_sum1 866 h3 h80e rfl rfl) rfl rfl rfl)
  refine ⟨hSub950, fun dLo hdGe hdLe => ?_⟩
  have hUb : f64ValRat dLo ≤ B.dualObj θ := by
    unfold BwenProblem.dualObj
    exact r_tr hdLe (r_sub_le hdfUb (r_tr hogLo homGe))
  refine ⟨?_, hUb⟩
  have h4uSub : 4 * u64 * (f64ValRat dualFitLo - f64ValRat omHi).abs ≤
      16 * u64 * R.M_dfit + 12 * u64 * R.M_conj + (1 / 4) * (p : Rat) * R.δ_conj +
      10 * ((n : Rat) + (p : Rat) + 1) * eta64 := by
    have h1 := r_ml hSubAbs (r_mn (r_n0 4) r_u64_nn)
    rw [Rat.mul_add, Rat.mul_add, Rat.mul_add] at h1
    have hA : 4 * u64 * (4 * R.M_dfit) = 16 * u64 * R.M_dfit := by
      rw [show 4 * u64 * (4 * R.M_dfit) = (4 * 4) * u64 * R.M_dfit by ac_rfl,
        r_nmul 4 4 16 rfl]
    have hB : 4 * u64 * (3 * R.M_conj) = 12 * u64 * R.M_conj := by
      rw [show 4 * u64 * (3 * R.M_conj) = (4 * 3) * u64 * R.M_conj by ac_rfl,
        r_nmul 4 3 12 rfl]
    have hC : 4 * u64 * (2 * (p : Rat) * R.δ_conj) ≤ (1 / 4) * (p : Rat) * R.δ_conj := by
      rw [show 4 * u64 * (2 * (p : Rat) * R.δ_conj) =
          (4 * u64 * 2) * ((p : Rat) * R.δ_conj) by ac_rfl, Rat.mul_assoc (1 / 4)]
      exact r_mr (r_tr (r_mr u64_4_le_one_div_8 r_nn) (r_qmul_n_le_q 1 8 2 1 4 rfl)) hpδNN
    have hD : 4 * u64 * (80 * ((n : Rat) + (p : Rat) + 1) * eta64) ≤
        10 * ((n : Rat) + (p : Rat) + 1) * eta64 := by
      rw [show 4 * u64 * (80 * ((n : Rat) + (p : Rat) + 1) * eta64) =
          (4 * u64 * 80) * (((n : Rat) + (p : Rat) + 1) * eta64) by ac_rfl, Rat.mul_assoc 10]
      exact r_mr (r_tr (r_mr u64_4_le_one_div_8 r_nn) (r_qmul_n_le 1 8 80 10 rfl))
        (r_mn hnp1NN r_eta_nn)
    rw [hA, hB] at h1; exact r_tr h1 (r_add_le (r_add3_le Rat.le_refl Rat.le_refl hC) hD)
  have hStep := r_tr (r_sub_le (r_sub_le (r_sub_le hdfLo homUb) h4uSub)
    (Rat.le_refl (a := 4 * eta64))) hdGe
  refine r_tr ?_ hStep
  have hErrLe : 80 * ((n : Rat) + 1) * u64 * R.M_dfit + 80 * ((n : Rat) + 1) * eta64 +
      ((14 / 8) * (p : Rat) * R.δ_conj + 24 * ((p : Rat) + 1) * u64 * R.M_conj +
        22 * ((p : Rat) + 1) * eta64) +
      (16 * u64 * R.M_dfit + 12 * u64 * R.M_conj + (1 / 4) * (p : Rat) * R.δ_conj +
        10 * ((n : Rat) + (p : Rat) + 1) * eta64) + 4 * eta64 ≤ R.E_dual_lo := by
    unfold BwenBoxRegime.E_dual_lo
    have hTδ : (14 / 8) * (p : Rat) * R.δ_conj + (1 / 4) * (p : Rat) * R.δ_conj ≤
        2 * (p : Rat) * R.δ_conj := by
      rw [Rat.mul_assoc (14 / 8), Rat.mul_assoc (1 / 4), ← Rat.add_mul, Rat.mul_assoc 2]
      exact r_mr (r_qadd_q_le_n 14 8 1 4 2 rfl) hpδNN
    have hTD : 80 * ((n : Rat) + 1) * u64 * R.M_dfit + 16 * u64 * R.M_dfit ≤
        128 * ((n : Rat) + 1) * u64 * R.M_dfit := by
      have h16 : 16 * u64 * R.M_dfit ≤ 16 * ((n : Rat) + 1) * u64 * R.M_dfit := by
        rw [show 16 * u64 * R.M_dfit = 16 * 1 * u64 * R.M_dfit by rw [Rat.mul_one]]
        exact r_mr (r_mr (r_ml (r_le_add_l r_nn) r_nn) r_u64_nn) hMdfitNN
      refine r_tr (r_al h16) ?_
      rw [show 80 * ((n : Rat) + 1) * u64 * R.M_dfit + 16 * ((n : Rat) + 1) * u64 * R.M_dfit =
          (80 + 16) * (((n : Rat) + 1) * u64 * R.M_dfit) by rw [Rat.add_mul]; ac_rfl,
        r_nadd 80 16 96 rfl,
        show 128 * ((n : Rat) + 1) * u64 * R.M_dfit =
          128 * (((n : Rat) + 1) * u64 * R.M_dfit) by ac_rfl]
      exact r_mr (r_nle 96 128 rfl) (r_mn (r_mn (r_an r_nn r_nn) r_u64_nn) hMdfitNN)
    have hTC : 24 * ((p : Rat) + 1) * u64 * R.M_conj + 12 * u64 * R.M_conj ≤
        64 * ((p : Rat) + 1) * u64 * R.M_conj := by
      have h12 : 12 * u64 * R.M_conj ≤ 12 * ((p : Rat) + 1) * u64 * R.M_conj := by
        rw [show 12 * u64 * R.M_conj = 12 * 1 * u64 * R.M_conj by rw [Rat.mul_one]]
        exact r_mr (r_mr (r_ml (r_le_add_l r_nn) r_nn) r_u64_nn) hMconjNN
      refine r_tr (r_al h12) ?_
      rw [show 24 * ((p : Rat) + 1) * u64 * R.M_conj + 12 * ((p : Rat) + 1) * u64 * R.M_conj =
          (24 + 12) * (((p : Rat) + 1) * u64 * R.M_conj) by rw [Rat.add_mul]; ac_rfl,
        r_nadd 24 12 36 rfl,
        show 64 * ((p : Rat) + 1) * u64 * R.M_conj =
          64 * (((p : Rat) + 1) * u64 * R.M_conj) by ac_rfl]
      exact r_mr (r_nle 36 64 rfl) (r_mn (r_mn hp1NN r_u64_nn) hMconjNN)
    have hTE : 80 * ((n : Rat) + 1) * eta64 + 22 * ((p : Rat) + 1) * eta64 +
        10 * ((n : Rat) + (p : Rat) + 1) * eta64 + 4 * eta64 ≤
        128 * ((n : Rat) + (p : Rat) + 1) * eta64 := by
      have h80 : 80 * ((n : Rat) + 1) * eta64 ≤ 80 * ((n : Rat) + (p : Rat) + 1) * eta64 := by
        have h : (n : Rat) + 1 ≤ (n : Rat) + (p : Rat) + 1 := by
          rw [show (n : Rat) + (p : Rat) + 1 = ((n : Rat) + 1) + (p : Rat) by ac_rfl]
          exact r_le_add_r r_nn
        exact r_mr (r_ml h r_nn) r_eta_nn
      have h22 : 22 * ((p : Rat) + 1) * eta64 ≤ 22 * ((n : Rat) + (p : Rat) + 1) * eta64 :=
        r_mr (r_ml (by rw [Rat.add_assoc (n : Rat)]; exact r_le_add_l r_nn) r_nn) r_eta_nn
      have h4 : 4 * eta64 ≤ 4 * ((n : Rat) + (p : Rat) + 1) * eta64 := by
        rw [show 4 * eta64 = 4 * 1 * eta64 by rw [Rat.mul_one]]
        exact r_mr (r_ml (r_le_add_l (r_an r_nn r_nn)) r_nn) r_eta_nn
      refine r_tr (r_add_le (r_add3_le h80 h22 Rat.le_refl) h4) ?_
      rw [show 80 * ((n : Rat) + (p : Rat) + 1) * eta64 + 22 * ((n : Rat) + (p : Rat) + 1) * eta64 +
          10 * ((n : Rat) + (p : Rat) + 1) * eta64 + 4 * ((n : Rat) + (p : Rat) + 1) * eta64 =
          (80 + 22 + 10 + 4) * (((n : Rat) + (p : Rat) + 1) * eta64) by
            rw [Rat.add_mul, Rat.add_mul, Rat.add_mul]; ac_rfl,
        r_nadd 80 22 102 rfl, r_nadd 102 10 112 rfl, r_nadd 112 4 116 rfl,
        Rat.mul_assoc 128]
      exact r_mr (r_nle 116 128 rfl) (r_mn hnp1NN r_eta_nn)
    have hComb := r_add_le (r_add3_le hTδ hTD hTC) hTE
    rw [show (14 / 8) * (p : Rat) * R.δ_conj + (1 / 4) * (p : Rat) * R.δ_conj +
        (80 * ((n : Rat) + 1) * u64 * R.M_dfit + 16 * u64 * R.M_dfit) +
        (24 * ((p : Rat) + 1) * u64 * R.M_conj + 12 * u64 * R.M_conj) +
        (80 * ((n : Rat) + 1) * eta64 + 22 * ((p : Rat) + 1) * eta64 +
          10 * ((n : Rat) + (p : Rat) + 1) * eta64 + 4 * eta64) =
      80 * ((n : Rat) + 1) * u64 * R.M_dfit + 80 * ((n : Rat) + 1) * eta64 +
        ((14 / 8) * (p : Rat) * R.δ_conj + 24 * ((p : Rat) + 1) * u64 * R.M_conj +
          22 * ((p : Rat) + 1) * eta64) +
        (16 * u64 * R.M_dfit + 12 * u64 * R.M_conj + (1 / 4) * (p : Rat) * R.δ_conj +
          10 * ((n : Rat) + (p : Rat) + 1) * eta64) + 4 * eta64 by ac_rfl] at hComb
    exact r_tr hComb (by
      rw [show 2 * (p : Rat) * R.δ_conj + 128 * ((n : Rat) + 1) * u64 * R.M_dfit +
          64 * ((p : Rat) + 1) * u64 * R.M_conj + 128 * ((n : Rat) + (p : Rat) + 1) * eta64 =
        128 * ((n : Rat) + 1) * u64 * R.M_dfit + 2 * (p : Rat) * R.δ_conj +
          64 * ((p : Rat) + 1) * u64 * R.M_conj + 128 * ((n : Rat) + (p : Rat) + 1) * eta64
        by ac_rfl]
      exact Rat.le_refl)
  have hRew := r_sub_le (Rat.le_refl (a := B.dualObj θ)) hErrLe
  unfold BwenProblem.dualObj at hRew ⊢
  rwa [show dot B.y θ - (1 / 2) * normSq θ - finSum (fun c => B.conjCoord c (B.xtVec θ c)) -
      (80 * ((n : Rat) + 1) * u64 * R.M_dfit + 80 * ((n : Rat) + 1) * eta64 +
        ((14 / 8) * (p : Rat) * R.δ_conj + 24 * ((p : Rat) + 1) * u64 * R.M_conj +
          22 * ((p : Rat) + 1) * eta64) +
        (16 * u64 * R.M_dfit + 12 * u64 * R.M_conj + (1 / 4) * (p : Rat) * R.δ_conj +
          10 * ((n : Rat) + (p : Rat) + 1) * eta64) + 4 * eta64) =
    dot B.y θ - (1 / 2) * normSq θ - 80 * ((n : Rat) + 1) * u64 * R.M_dfit -
      80 * ((n : Rat) + 1) * eta64 -
      (finSum (fun c => B.conjCoord c (B.xtVec θ c)) + (14 / 8) * (p : Rat) * R.δ_conj +
        24 * ((p : Rat) + 1) * u64 * R.M_conj + 22 * ((p : Rat) + 1) * eta64) -
      (16 * u64 * R.M_dfit + 12 * u64 * R.M_conj + (1 / 4) * (p : Rat) * R.δ_conj +
        10 * ((n : Rat) + (p : Rat) + 1) * eta64) - 4 * eta64 by
          simp only [Rat.sub_eq_add_neg, Rat.neg_add]; ac_rfl] at hRew


end LeanQbe.T.Examples.NumOpt.Proofs.DualGap.DualLowerCompMath
