/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.NumOpt.Proofs.Convex.DualGap.Tier2Specs
public import LeanQbe.T.Examples.NumOpt.Proofs.Convex.DualGap.Tier2GroupCommon
public import LeanQbe.T.Examples.NumOpt.Proofs.Convex.DualGap.Tier2GroupSglActive
import LeanQbe.T.Examples.NumOpt.Proofs.Convex.DualGap.Tier2Math
import LeanQbe.T.Examples.NumOpt.Proofs.Convex.DualGap.Iv64ScalarComp
import LeanQbe.T.Examples.NumOpt.Proofs.Convex.DualGap.Tier2PrimalComp
import LeanQbe.T.Examples.NumOpt.Proofs.Convex.Solver.Tier2RateHelpers
meta import LeanQbe.T.Native.Std3Guard

/-!
# `NumOpt.Proofs.DualGap.Tier2GroupSglActiveExit`: Active SGL Exit & Gap Math
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.NumOpt.Proofs.DualGap.Tier2GroupSglActiveExit

open LeanQbe.T.Examples.NumOpt.Spec
open LeanQbe.T.Examples.NumOpt.Proofs
open LeanQbe.T.Examples.NumOpt.Proofs.CheckerSpecs
open LeanQbe.T.Examples.NumOpt.Proofs.Solver.Tier2RateHelpers
open LeanQbe.T.Examples.NumOpt.Proofs.DualGap.Specs
open LeanQbe.T.Examples.NumOpt.Proofs.DualGap.DualHalfCoordComp
open LeanQbe.T.Examples.NumOpt.Proofs.DualGap.Iv64ScalarComp
open LeanQbe.T.Examples.NumOpt.Proofs.DualGap.Tier2Specs
open LeanQbe.T.Examples.NumOpt.Proofs.DualGap.Tier2Math
open LeanQbe.T.Examples.NumOpt.Proofs.DualGap.Tier2PrimalComp
open LeanQbe.T.Examples.NumOpt.Proofs.DualGap.Tier2GroupCommon
open LeanQbe.T.Examples.NumOpt.Proofs.DualGap.Tier2GroupSglActive
open Float.Model

/-! ## 0. Private Pure-Kernel `Rat` & `pow2Z` Micro-Kit -/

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
private theorem r_sub_pos {a b : Rat} (h : b < a) : 0 < a - b := by
  have h1 := Rat.add_lt_add_right (c := -b).mpr h
  rwa [Rat.add_neg_cancel, ← Rat.sub_eq_add_neg] at h1
private theorem r_le_add_r {a b : Rat} (hb : 0 ≤ b) : a ≤ a + b := by
  have h := r_al (c := a) hb; rwa [Rat.add_zero] at h
private theorem r_le_add_l {a b : Rat} (ha : 0 ≤ a) : b ≤ a + b := by
  have h := r_ar (c := b) ha; rwa [Rat.zero_add] at h
private theorem r_sub_le_self {a b : Rat} (hb : 0 ≤ b) : a - b ≤ a := by
  rw [Rat.sub_right_le_iff_le_add]; exact r_le_add_r hb
private theorem r_sub_add_cancel (a b : Rat) : a - b + b = a := by
  rw [Rat.sub_eq_add_neg, Rat.add_assoc, Rat.neg_add_cancel, Rat.add_zero]
private theorem r_sub_mul (a b c : Rat) : (a - b) * c = a * c - b * c := by
  rw [Rat.sub_eq_add_neg, Rat.add_mul, Rat.neg_mul, ← Rat.sub_eq_add_neg]
private theorem r_mul_sub (a b c : Rat) : a * (b - c) = a * b - a * c := by
  rw [Rat.sub_eq_add_neg, Rat.mul_add, Rat.mul_neg, ← Rat.sub_eq_add_neg]
private theorem r_sub_zero (a : Rat) : a - 0 = a := by
  rw [Rat.sub_eq_add_neg, Rat.neg_zero, Rat.add_zero]
private theorem r_lt_le {a b c : Rat} (h1 : a < b) (h2 : b ≤ c) : a < c :=
  Rat.not_le.mp fun h => Rat.not_le.mpr h1 (r_tr h2 h)
private theorem r_le_lt {a b c : Rat} (h1 : a ≤ b) (h2 : b < c) : a < c :=
  Rat.not_le.mp fun h => Rat.not_le.mpr h2 (r_tr h h1)
private theorem r_abs_nn {x : Rat} (hx : 0 ≤ x) : x.abs = x := by
  rw [rat_abs_eq, ite_eq_left hx]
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
  exact Rat.le_antisymm
    (r_qle a b c d (Bool.and_eq_true_iff.mpr ⟨h1, Nat.ble_eq.mpr (h12 ▸ Nat.le_refl _)⟩))
    (r_qle c d a b (Bool.and_eq_true_iff.mpr
      ⟨Bool.and_eq_true_iff.mpr ⟨hd, hb⟩, Nat.ble_eq.mpr (h12 ▸ Nat.le_refl _)⟩))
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
private theorem r_div_mul_div {a b c d : Rat} (hb : b ≠ 0) (hd : d ≠ 0) :
    (a / b) * (c / d) = (a * c) / (b * d) := by
  rw [Rat.div_def, Rat.div_def, Rat.div_def, r_inv_mul hb hd]; ac_rfl
private theorem r_qadd_q (a b c d e f : Nat)
    (h : (Nat.ble 1 b && Nat.ble 1 d && Nat.ble 1 f &&
      ((a * d + c * b) * f == e * (b * d))) = true) :
    OfNat.ofNat (α := Rat) a / OfNat.ofNat b + OfNat.ofNat c / OfNat.ofNat d =
      OfNat.ofNat e / OfNat.ofNat f := by
  have ⟨h1, heq⟩ := Bool.and_eq_true_iff.mp h; have ⟨h2, hf⟩ := Bool.and_eq_true_iff.mp h1
  have ⟨hb, hd⟩ := Bool.and_eq_true_iff.mp h2
  change (a : Rat) / (b : Rat) + (c : Rat) / (d : Rat) = (e : Rat) / (f : Rat)
  have hadd : (a : Rat) / (b : Rat) + (c : Rat) / (d : Rat) =
      ((a : Rat) * (d : Rat) + (c : Rat) * (b : Rat)) / ((b : Rat) * (d : Rat)) := by
    rw [Rat.div_def ((a : Rat) * (d : Rat) + (c : Rat) * (b : Rat)), Rat.add_mul,
      ← Rat.div_def, ← Rat.div_def, ← r_div_mul_div (r_nat_ne hb) (r_nat_ne hd),
      Rat.div_def (d : Rat), Rat.mul_inv_cancel _ (r_nat_ne hd), Rat.mul_one,
      Rat.mul_comm (b : Rat) (d : Rat), ← r_div_mul_div (r_nat_ne hd) (r_nat_ne hb),
      Rat.div_def (b : Rat), Rat.mul_inv_cancel _ (r_nat_ne hb), Rat.mul_one]
  rw [hadd, ← Rat.natCast_mul, ← Rat.natCast_mul, ← Rat.natCast_add, ← Rat.natCast_mul]
  exact r_qeq (a * d + c * b) (b * d) e f (Bool.and_eq_true_iff.mpr
    ⟨Bool.and_eq_true_iff.mpr ⟨Nat.ble_eq.mpr (Nat.mul_pos (Nat.le_of_ble_eq_true hb)
      (Nat.le_of_ble_eq_true hd)), hf⟩, heq⟩)
private theorem r_qadd_q_n (a b c d e : Nat)
    (h : (Nat.ble 1 b && Nat.ble 1 d && (a * d + c * b == e * (b * d))) = true) :
    OfNat.ofNat (α := Rat) a / OfNat.ofNat b + OfNat.ofNat c / OfNat.ofNat d = OfNat.ofNat e := by
  have ⟨h1, heq⟩ := Bool.and_eq_true_iff.mp h
  rw [r_qadd_q a b c d e 1 (Bool.and_eq_true_iff.mpr
    ⟨Bool.and_eq_true_iff.mpr ⟨h1, rfl⟩, by rw [Nat.mul_one]; exact heq⟩),
    r_qeq_n e 1 e (Bool.and_eq_true_iff.mpr ⟨rfl, by rw [Nat.mul_one]; exact beq_iff_eq.mpr rfl⟩)]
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
    OfNat.ofNat (α := Rat) a / OfNat.ofNat b * (OfNat.ofNat c / OfNat.ofNat d) ≤ OfNat.ofNat e := by
  have ⟨h1, hle⟩ := Bool.and_eq_true_iff.mp h; have ⟨hb, hd⟩ := Bool.and_eq_true_iff.mp h1
  change (a : Rat) / (b : Rat) * ((c : Rat) / (d : Rat)) ≤ (e : Rat)
  rw [r_div_mul_div (r_nat_ne hb) (r_nat_ne hd), ← Rat.natCast_mul, ← Rat.natCast_mul]
  exact r_qle_n (a * c) (b * d) e (Bool.and_eq_true_iff.mpr
    ⟨Nat.ble_eq.mpr (Nat.mul_pos (Nat.le_of_ble_eq_true hb) (Nat.le_of_ble_eq_true hd)), hle⟩)
private theorem r_qmul_n_q (a b c e : Nat) (h : (Nat.ble 1 b && (a * c == e)) = true) :
    OfNat.ofNat (α := Rat) a / OfNat.ofNat b * OfNat.ofNat c = OfNat.ofNat e / OfNat.ofNat b := by
  have ⟨_, heq⟩ := Bool.and_eq_true_iff.mp h
  change (a : Rat) / (b : Rat) * (c : Rat) = (e : Rat) / (b : Rat)
  rw [Rat.div_def, Rat.mul_assoc, Rat.mul_comm ((b : Rat)⁻¹), ← Rat.mul_assoc, ← Rat.div_def,
    ← Rat.natCast_mul, beq_iff_eq.mp heq]
private theorem pow2Z_mul_c (c k : Nat) (e target : Int)
    (hc : (c == 2 ^ k) = true) (h : ((k : Int) + e == target) = true) :
    OfNat.ofNat (α := Rat) c * pow2Z e = pow2Z target := by
  change (c : Rat) * pow2Z e = pow2Z target
  rw [beq_iff_eq.mp hc, ← pow2Z_ofNat_eq k, ← pow2Z_add, beq_iff_eq.mp h]
private theorem pow2Z_half_eq (e e' : Int) (h : (e + 1 == e') = true) :
    (1 : Rat) / 2 * pow2Z e' = pow2Z e := by
  rw [← beq_iff_eq.mp h, pow2Z_add_one e, ← Rat.mul_assoc, r_qmul_n 1 2 2 1 rfl, Rat.one_mul]
private theorem u64_le_1_100k : 100000 * u64 ≤ 1 := by
  have h131 : (131072 : Rat) * u64 = pow2Z (-36) := by
    unfold u64; exact pow2Z_mul_c 131072 17 (-53) (-36) rfl rfl
  have hle : pow2Z (-36) ≤ 1 := by rw [← pow2Z_zero]; exact pow2Z_le_of_le (by decide)
  exact r_tr (r_mr (r_nle 100000 131072 rfl) r_u64_nn) (h131 ▸ hle)
private theorem u64_c_le {c b : Rat} (hc : 0 ≤ c) (h : c ≤ 100000 * b) : c * u64 ≤ b := by
  have h1 : c * u64 ≤ 100000 * b * u64 := r_mr h r_u64_nn
  rw [show 100000 * b * u64 = (100000 * u64) * b by ac_rfl] at h1
  have hb0 : 0 ≤ b := by
    by_cases hneg : b < 0
    · exfalso
      have hm := Rat.mul_lt_mul_of_pos_left hneg (by decide : (0 : Rat) < 100000)
      rw [Rat.mul_zero] at hm; exact Rat.not_le.mpr (r_le_lt hc (r_le_lt h hm)) Rat.le_refl
    · exact Rat.not_lt.mp hneg
  have h2 := r_mr u64_le_1_100k hb0; rw [Rat.one_mul] at h2
  exact r_tr h1 h2
private theorem u64_sq_scale_le {c d : Rat} (hc : 0 ≤ c) (h : c ≤ 100000 * d) :
    c * (u64 * u64) ≤ d * u64 := by
  rw [← Rat.mul_assoc]; exact r_mr (u64_c_le hc h) r_u64_nn
private theorem one_sub_u64_le_half {c : Rat} (hc : 0 ≤ c) (h : c ≤ 50000) :
    (1 : Rat) / 2 ≤ 1 - c * u64 := by
  have h1 : c * u64 ≤ 1 / 2 := u64_c_le hc (by
    have h2 : 100000 * ((1 : Rat) / 2) = 50000 := by
      rw [Rat.mul_comm]; exact r_qmul_n 1 2 100000 50000 rfl
    rwa [h2])
  have ha := r_al (c := 1) (Rat.neg_le_neg h1)
  rw [← Rat.sub_eq_add_neg, ← Rat.sub_eq_add_neg] at ha
  have hhalf : (1 : Rat) - 1 / 2 = 1 / 2 := by
    have h12 := congrArg (· - (1 : Rat) / 2) (r_qadd_q_n 1 2 1 2 1 rfl)
    rw [Rat.sub_eq_add_neg, Rat.add_assoc, Rat.add_neg_cancel, Rat.add_zero] at h12
    exact h12.symm
  rwa [hhalf] at ha
private theorem one_sub_cu64_pos {c : Rat} (hc : 0 ≤ c) (h : c ≤ 50000) : 0 < 1 - c * u64 :=
  r_lt_le (r_qpos 1 2 rfl) (one_sub_u64_le_half hc h)
private theorem one_sub_u64_mul_le {a b c : Rat} (ha0 : 0 ≤ a) (hb0 : 0 ≤ b)
    (hab : a * b ≤ 100) (hc : c + (1 : Rat) / 1000 ≤ a + b) :
    (1 - a * u64) * (1 - b * u64) ≤ 1 - c * u64 := by
  have hsq : (a * b) * (u64 * u64) ≤ ((1 : Rat) / 1000) * u64 :=
    u64_sq_scale_le (r_mn ha0 hb0) (by
      have h100 : 100000 * ((1 : Rat) / 1000) = 100 := by
        rw [Rat.mul_comm]; exact r_qmul_n 1 1000 100000 100 rfl
      rwa [h100])
  have hexp : (1 - a * u64) * (1 - b * u64) =
      1 - (a + b) * u64 + (a * b) * (u64 * u64) := by
    rw [r_sub_mul, Rat.one_mul, r_mul_sub, Rat.mul_one, Rat.sub_eq_add_neg, Rat.sub_eq_add_neg,
      Rat.sub_eq_add_neg, Rat.sub_eq_add_neg, Rat.neg_add, Rat.neg_neg, Rat.add_mul, Rat.neg_add,
      show a * u64 * (b * u64) = (a * b) * (u64 * u64) by ac_rfl]; ac_rfl
  have hdiff : 1 - (a + b) * u64 + ((1 : Rat) / 1000) * u64 ≤ 1 - c * u64 := by
    have hm := r_mr hc r_u64_nn
    rw [Rat.add_mul] at hm
    have hn := r_al (c := 1) (Rat.neg_le_neg hm)
    rw [Rat.neg_add] at hn
    have h1 := r_ar (c := (1 : Rat) / 1000 * u64) hn
    rw [show 1 + (-(c * u64) + -((1 : Rat) / 1000 * u64)) + (1 : Rat) / 1000 * u64 =
      1 + -(c * u64) + (-((1 : Rat) / 1000 * u64) + (1 : Rat) / 1000 * u64) by ac_rfl,
      Rat.neg_add_cancel, Rat.add_zero] at h1
    rwa [Rat.sub_eq_add_neg, Rat.sub_eq_add_neg]
  rw [hexp]; exact r_tr (r_al hsq) hdiff

/-- Post-loop `usq_hi` & `unorm_hi = f64_sqrt_hi(usq_hi)` bounds for active `GROUP_SGL`
(`m ≤ 4`, `<= std3`). -/
public theorem t2_sgl_act_usq_exit {P : UnifiedProb} (T2 : Tier2DualGapRegime P)
    (gF : Fin P.effNg) (hKind : P.gKind gF = .groupSgl) (hgwPos : 0 < P.gWeight gF)
    (hm4 : P.g1 gF - P.g0 gF ≤ 4) {S2 : Rat} (hS2nn : 0 ≤ S2) {sc usq : BitVec 64}
    (hScS2Lo : (1 / 2) * ratSq (P.gWeight gF) ≤ ratSq (f64ValRat sc) * S2)
    (hScS2Hi : ratSq (f64ValRat sc) * S2 ≤ 2 * ratSq (P.gWeight gF))
    (husqLo : (1 - (2005 / 1000) * u64) * (ratSq (f64ValRat sc) * S2) -
        ((P.g1 gF - P.g0 gF : Nat) : Rat) * pow2Z (-969) ≤ f64ValRat usq)
    (husqUb : f64ValRat usq ≤
        (1 + ((53 / 10) + (32 / 10) * ((P.g1 gF - P.g0 gF : Nat) : Rat)) * u64) *
          (ratSq (f64ValRat sc) * S2) +
        ((P.g1 gF - P.g0 gF : Nat) : Rat) * pow2Z (-968)) :
    f64ValRat usq ≤ pow2Z 900 ∧
    (1 - (201 / 100) * u64) * (ratSq (f64ValRat sc) * S2) ≤ f64ValRat usq ∧
    f64ValRat usq ≤ (1 + 19 * u64) * (ratSq (f64ValRat sc) * S2) ∧
    ∀ unorm : BitVec 64,
      0 ≤ f64ValRat unorm →
      f64ValRat usq ≤ ratSq (f64ValRat unorm) →
      (∀ B : Rat, 0 ≤ B → f64ValRat usq ≤ ratSq B →
        f64ValRat unorm ≤ (1 + 5 * u64) * B + 8 * eta64) →
      0 < f64ValRat unorm ∧
      (1 - (201 / 100) * u64) * (ratSq (f64ValRat sc) * S2) ≤ ratSq (f64ValRat unorm) ∧
      (ratSq (f64ValRat sc) * S2 ≤ (1 + 30 * u64) * ratSq (P.gWeight gF) →
        f64ValRat unorm ≤ (1 + 32 * u64) * P.gWeight gF) ∧
      (ratSq (f64ValRat sc) * S2 ≤ ratSq ((1 - (149 / 10) * u64) * P.gWeight gF) →
        f64ValRat unorm ≤ P.gWeight gF) := by
  have hgwLo : pow2Z (-50) ≤ P.gWeight gF :=
    r_tr T2.R.hNoOverflow.2.2.2.2.2.2.2.1 (T2.R.hgwLo gF hKind hgwPos)
  have hgwHi : P.gWeight gF ≤ pow2Z 100 := r_tr (T2.R.hgwHi gF) T2.R.hNoOverflow.2.2.2.2.2.1
  have hgwSqLo : pow2Z (-100) ≤ ratSq (P.gWeight gF) := by
    have h1 : ratSq (pow2Z (-50)) ≤ ratSq (P.gWeight gF) :=
      rat_sq_le_sq_of_abs_le (by
        rw [r_abs_nn (Rat.le_of_lt (pow2Z_pos (-50))), r_abs_nn (Rat.le_of_lt hgwPos)]; exact hgwLo)
    unfold ratSq at h1 ⊢; rwa [← pow2Z_add] at h1
  have hgwSqHi : ratSq (P.gWeight gF) ≤ pow2Z 200 := by
    have h1 : ratSq (P.gWeight gF) ≤ ratSq (pow2Z 100) :=
      rat_sq_le_sq_of_abs_le (by
        rw [r_abs_nn (Rat.le_of_lt hgwPos), r_abs_nn (Rat.le_of_lt (pow2Z_pos 100))]; exact hgwHi)
    unfold ratSq at h1 ⊢; rwa [← pow2Z_add] at h1
  have hScS2Pos : pow2Z (-101) ≤ ratSq (f64ValRat sc) * S2 := by
    have h2 := r_ml hgwSqLo (r_qnn 1 2 rfl)
    rw [pow2Z_half_eq (-101) (-100) rfl] at h2
    exact r_tr h2 hScS2Lo
  have hScS2NN : 0 ≤ ratSq (f64ValRat sc) * S2 := r_mn (ratSq_nonneg _) hS2nn
  have hmLe4 : ((P.g1 gF - P.g0 gF : Nat) : Rat) ≤ 4 := Rat.natCast_le_natCast.mpr hm4
  have h968 : ((P.g1 gF - P.g0 gF : Nat) : Rat) * pow2Z (-968) ≤
      (1 / 10) * u64 * (ratSq (f64ValRat sc) * S2) := by
    have h1 : ((P.g1 gF - P.g0 gF : Nat) : Rat) * pow2Z (-968) ≤ pow2Z (-966) := by
      have hm := r_mr hmLe4 (Rat.le_of_lt (pow2Z_pos (-968)))
      rwa [pow2Z_mul_c 4 2 (-968) (-966) rfl rfl] at hm
    have h2 : pow2Z (-158) ≤ (1 / 10) * u64 * (ratSq (f64ValRat sc) * S2) := by
      have hq : pow2Z (-4) ≤ (1 : Rat) / 10 := by
        rw [show (-4 : Int) = -((4 : Nat) : Int) from rfl, pow2Z_neg, pow2Z_ofNat_eq 4]
        exact r_qle 1 16 1 10 rfl
      have hu := rat_mul_le_mul_nn (Rat.le_of_lt (pow2Z_pos (-4))) (Rat.le_of_lt (pow2Z_pos (-53)))
        hq (Rat.le_refl : pow2Z (-53) ≤ u64)
      rw [← pow2Z_add] at hu
      have hm := rat_mul_le_mul_nn (Rat.le_of_lt (pow2Z_pos (-57)))
        (Rat.le_of_lt (pow2Z_pos (-101))) hu hScS2Pos
      rwa [← pow2Z_add] at hm
    exact r_tr h1 (r_tr (pow2Z_le_of_le (by decide)) h2)
  have h969 : ((P.g1 gF - P.g0 gF : Nat) : Rat) * pow2Z (-969) ≤
      (5 / 1000) * u64 * (ratSq (f64ValRat sc) * S2) := by
    have h1 : ((P.g1 gF - P.g0 gF : Nat) : Rat) * pow2Z (-969) ≤ pow2Z (-967) := by
      have hm := r_mr hmLe4 (Rat.le_of_lt (pow2Z_pos (-969)))
      rwa [pow2Z_mul_c 4 2 (-969) (-967) rfl rfl] at hm
    have h2 : pow2Z (-162) ≤ (5 / 1000) * u64 * (ratSq (f64ValRat sc) * S2) := by
      have hq : pow2Z (-8) ≤ (5 : Rat) / 1000 := by
        rw [show (-8 : Int) = -((8 : Nat) : Int) from rfl, pow2Z_neg, pow2Z_ofNat_eq 8]
        exact r_qle 1 256 5 1000 rfl
      have hu := rat_mul_le_mul_nn (Rat.le_of_lt (pow2Z_pos (-8))) (Rat.le_of_lt (pow2Z_pos (-53)))
        hq (Rat.le_refl : pow2Z (-53) ≤ u64)
      rw [← pow2Z_add] at hu
      have hm := rat_mul_le_mul_nn (Rat.le_of_lt (pow2Z_pos (-61)))
        (Rat.le_of_lt (pow2Z_pos (-101))) hu hScS2Pos
      rwa [← pow2Z_add] at hm
    exact r_tr h1 (r_tr (pow2Z_le_of_le (by decide)) h2)
  have husqLo' : (1 - (201 / 100) * u64) * (ratSq (f64ValRat sc) * S2) ≤ f64ValRat usq := by
    have hsub := r_sub_le (Rat.le_refl (a := (1 - (2005 / 1000) * u64) *
      (ratSq (f64ValRat sc) * S2))) h969
    have heq : (1 - (2005 / 1000) * u64) * (ratSq (f64ValRat sc) * S2) -
        (5 / 1000) * u64 * (ratSq (f64ValRat sc) * S2) =
        (1 - (201 / 100) * u64) * (ratSq (f64ValRat sc) * S2) := by
      rw [← r_sub_mul, Rat.sub_eq_add_neg, Rat.sub_eq_add_neg, Rat.add_assoc, ← Rat.neg_add,
        ← Rat.add_mul, r_qadd_q 2005 1000 5 1000 201 100 rfl, ← Rat.sub_eq_add_neg]
    exact r_tr (heq ▸ hsub) husqLo
  have husqUb' : f64ValRat usq ≤ (1 + 19 * u64) * (ratSq (f64ValRat sc) * S2) := by
    have hc1 : (53 : Rat) / 10 + (32 / 10) * ((P.g1 gF - P.g0 gF : Nat) : Rat) ≤ 181 / 10 := by
      have hm := r_ml hmLe4 (r_qnn 32 10 rfl)
      rw [r_qmul_n_q 32 10 4 128 rfl] at hm
      have ha := r_al (c := (53 : Rat) / 10) hm
      rwa [r_qadd_q 53 10 128 10 181 10 rfl] at ha
    have h2 := r_mr (r_al (c := 1) (r_mr hc1 r_u64_nn)) hScS2NN
    have htot := r_tr husqUb (r_add_le h2 h968)
    have h182 : (1 + (181 / 10) * u64) * (ratSq (f64ValRat sc) * S2) +
        (1 / 10) * u64 * (ratSq (f64ValRat sc) * S2) ≤
        (1 + 19 * u64) * (ratSq (f64ValRat sc) * S2) := by
      rw [← Rat.add_mul, Rat.add_assoc, ← Rat.add_mul, r_qadd_q 181 10 1 10 182 10 rfl]
      exact r_mr (r_al (r_mr (r_qle_n 182 10 19 rfl) r_u64_nn)) hScS2NN
    exact r_tr htot h182
  have husq900 : f64ValRat usq ≤ pow2Z 900 := by
    have h1 : 1 + 19 * u64 ≤ 2 := by
      have h := r_al (c := 1) (u64_c_le (by decide : (0 : Rat) ≤ 19)
        (by rw [Rat.mul_one]; exact r_nle 19 100000 rfl))
      rwa [r_nadd 1 1 2 rfl] at h
    have h2 := rat_mul_le_mul_nn (r_an (by decide) (r_mn (by decide) r_u64_nn)) hScS2NN h1 hScS2Hi
    rw [← Rat.mul_assoc 2, r_nmul 2 2 4 rfl] at h2
    have h3 := r_ml hgwSqHi (by decide : (0 : Rat) ≤ 4)
    rw [pow2Z_mul_c 4 2 200 202 rfl rfl] at h3
    exact r_tr husqUb' (r_tr h2 (r_tr h3 (pow2Z_le_of_le (by decide))))
  refine ⟨husq900, husqLo', husqUb', fun unorm hunNN hunSq hunUb => ?_⟩
  have hunPos : 0 < f64ValRat unorm := by
    have h1u : 0 < 1 - (201 / 100) * u64 :=
      one_sub_cu64_pos (r_qnn 201 100 rfl) (r_qle_n 201 100 50000 rfl)
    have h1 : 0 < (1 - (201 / 100) * u64) * (ratSq (f64ValRat sc) * S2) :=
      r_mp h1u (r_lt_le (pow2Z_pos (-101)) hScS2Pos)
    by_cases hz : f64ValRat unorm = 0
    · exfalso; rw [hz] at hunSq; unfold ratSq at hunSq; rw [Rat.zero_mul] at hunSq
      exact Rat.not_le.mpr h1 (r_tr husqLo' hunSq)
    · exact Rat.not_le.mp fun hle => hz (Rat.le_antisymm hle hunNN)
  refine ⟨hunPos, r_tr husqLo' hunSq, fun h30 => ?_, fun h149 => ?_⟩
  · have hprod : (1 + 19 * u64) * (1 + 30 * u64) ≤ ratSq (1 + 25 * u64) := by
      have h570 : 570 * (u64 * u64) ≤ u64 := by
        have h := u64_sq_scale_le (by decide : (0 : Rat) ≤ 570)
          (by rw [Rat.mul_one]; exact r_nle 570 100000 rfl)
        rwa [Rat.one_mul] at h
      have hl : (1 + 19 * u64) * (1 + 30 * u64) = 1 + 49 * u64 + 570 * (u64 * u64) := by
        rw [Rat.add_mul, Rat.one_mul, Rat.mul_add, Rat.mul_one, ← Rat.add_assoc,
          Rat.add_assoc 1 (30 * u64) (19 * u64), ← Rat.add_mul 30 19, r_nadd 30 19 49 rfl,
          show 19 * u64 * (30 * u64) = (19 * 30) * (u64 * u64) by ac_rfl, r_nmul 19 30 570 rfl]
      have hr : ratSq (1 + 25 * u64) = (1 + 50 * u64) + 625 * (u64 * u64) := by
        unfold ratSq
        rw [Rat.add_mul, Rat.one_mul, Rat.mul_add, Rat.mul_one, ← Rat.add_assoc,
          Rat.add_assoc 1 (25 * u64) (25 * u64), ← Rat.add_mul 25 25, r_nadd 25 25 50 rfl,
          show 25 * u64 * (25 * u64) = (25 * 25) * (u64 * u64) by ac_rfl, r_nmul 25 25 625 rfl]
      have h50 : 1 + 49 * u64 + 570 * (u64 * u64) ≤ 1 + 50 * u64 := by
        have h := r_al (c := 1 + 49 * u64) h570
        rwa [Rat.add_assoc 1 (49 * u64) u64,
          show 49 * u64 + u64 = (49 + 1) * u64 by rw [Rat.add_mul, Rat.one_mul],
          r_nadd 49 1 50 rfl] at h
      rw [hl, hr]
      exact r_tr h50 (r_le_add_r (r_mn (by decide : (0 : Rat) ≤ 625) (r_mn r_u64_nn r_u64_nn)))
    have hB : f64ValRat usq ≤ ratSq ((1 + 25 * u64) * P.gWeight gF) := by
      have h1 := r_ml h30 (r_an (by decide : (0 : Rat) ≤ 1)
        (r_mn (by decide : (0 : Rat) ≤ 19) r_u64_nn))
      rw [← Rat.mul_assoc (1 + 19 * u64) (1 + 30 * u64)] at h1
      have h2 := r_mr hprod (ratSq_nonneg (P.gWeight gF))
      have heq : ratSq ((1 + 25 * u64) * P.gWeight gF) =
          ratSq (1 + 25 * u64) * ratSq (P.gWeight gF) := by unfold ratSq; ac_rfl
      rw [heq]; exact r_tr husqUb' (r_tr h1 h2)
    have hun1 := hunUb ((1 + 25 * u64) * P.gWeight gF)
      (r_mn (r_an (by decide : (0 : Rat) ≤ 1)
        (r_mn (by decide : (0 : Rat) ≤ 25) r_u64_nn)) (Rat.le_of_lt hgwPos)) hB
    have h8e : 8 * eta64 ≤ u64 * P.gWeight gF := by
      have h1 : 8 * eta64 = pow2Z (-1072) := by
        unfold eta64; exact pow2Z_mul_c 8 3 (-1075) (-1072) rfl rfl
      have h2 : pow2Z (-103) ≤ u64 * P.gWeight gF := by
        have hm := rat_mul_le_mul_nn (Rat.le_of_lt (pow2Z_pos (-53)))
          (Rat.le_of_lt (pow2Z_pos (-50))) (Rat.le_refl : pow2Z (-53) ≤ u64) hgwLo
        rwa [← pow2Z_add] at hm
      rw [h1]; exact r_tr (pow2Z_le_of_le (by decide)) h2
    have hcoeff : (1 + 5 * u64) * (1 + 25 * u64) + u64 ≤ 1 + 32 * u64 := by
      have h125 : 125 * (u64 * u64) ≤ u64 := by
        have h := u64_sq_scale_le (by decide : (0 : Rat) ≤ 125)
          (by rw [Rat.mul_one]; exact r_nle 125 100000 rfl)
        rwa [Rat.one_mul] at h
      have hexp : (1 + 5 * u64) * (1 + 25 * u64) + u64 = 1 + 31 * u64 + 125 * (u64 * u64) := by
        rw [Rat.add_mul, Rat.one_mul, Rat.mul_add, Rat.mul_one, ← Rat.add_assoc,
          Rat.add_assoc 1 (25 * u64) (5 * u64), ← Rat.add_mul 25 5, r_nadd 25 5 30 rfl,
          show 5 * u64 * (25 * u64) = (5 * 25) * (u64 * u64) by ac_rfl, r_nmul 5 25 125 rfl,
          show 1 + 30 * u64 + 125 * (u64 * u64) + u64 =
            1 + (30 * u64 + u64) + 125 * (u64 * u64) by ac_rfl,
          show 30 * u64 + u64 = (30 + 1) * u64 by rw [Rat.add_mul, Rat.one_mul],
          r_nadd 30 1 31 rfl]
      rw [hexp]
      have h1 := r_al (c := 1 + 31 * u64) h125
      rwa [Rat.add_assoc 1 (31 * u64) u64,
        show 31 * u64 + u64 = (31 + 1) * u64 by rw [Rat.add_mul, Rat.one_mul],
        r_nadd 31 1 32 rfl] at h1
    have hmul := r_mr hcoeff (Rat.le_of_lt hgwPos)
    rw [Rat.add_mul, Rat.mul_assoc (1 + 5 * u64)] at hmul
    exact r_tr hun1 (r_tr (r_al h8e) hmul)
  · exact sgl_active_unorm_le_gw_after_6 (sc := (f64ValRat sc).abs) hgwLo (rat_abs_nonneg _) hS2nn
      (by rwa [rat_abs_sq])
      (by rw [rat_abs_sq]; exact r_tr husqUb' (r_le_add_r (r_mn (by decide) r_eta_nn))) hunUb

private theorem t2_sgl_shrink5_fac :
    (1 + (2 / 100) * u64) * ratSq (ratPow (1 - (299 / 100) * u64) 5) ≤
      ratSq (1 - (149 / 10) * u64) := by
  have h299NN : 0 ≤ 1 - (299 / 100) * u64 :=
    Rat.le_of_lt (one_sub_cu64_pos (r_qnn 299 100 rfl) (r_qle_n 299 100 50000 rfl))
  have hpowNN : ∀ k, 0 ≤ ratPow (1 - (299 / 100) * u64) k := fun k => by
    induction k with
    | zero => unfold ratPow; decide
    | succ k ih => unfold ratPow; exact r_mn h299NN ih
  have hp2 : ratPow (1 - (299 / 100) * u64) 2 ≤ 1 - (5979 / 1000) * u64 := by
    simp only [ratPow, Rat.mul_one]
    exact one_sub_u64_mul_le (r_qnn 299 100 rfl) (r_qnn 299 100 rfl)
      (r_qmul_q_le_n 299 100 299 100 100 rfl)
      (by rw [r_qadd_q 5979 1000 1 1000 598 100 rfl, r_qadd_q 299 100 299 100 598 100 rfl]
          exact Rat.le_refl)
  have hp3 : ratPow (1 - (299 / 100) * u64) 3 ≤ 1 - (8968 / 1000) * u64 :=
    r_tr (r_ml hp2 h299NN) (one_sub_u64_mul_le (r_qnn 299 100 rfl) (r_qnn 5979 1000 rfl)
      (r_qmul_q_le_n 299 100 5979 1000 100 rfl)
      (by rw [r_qadd_q 8968 1000 1 1000 8969 1000 rfl, r_qadd_q 299 100 5979 1000 8969 1000 rfl]
          exact Rat.le_refl))
  have hp4 : ratPow (1 - (299 / 100) * u64) 4 ≤ 1 - (11957 / 1000) * u64 :=
    r_tr (r_ml hp3 h299NN) (one_sub_u64_mul_le (r_qnn 299 100 rfl) (r_qnn 8968 1000 rfl)
      (r_qmul_q_le_n 299 100 8968 1000 100 rfl)
      (by rw [r_qadd_q 11957 1000 1 1000 11958 1000 rfl, r_qadd_q 299 100 8968 1000 11958 1000 rfl]
          exact Rat.le_refl))
  have hp5 : ratPow (1 - (299 / 100) * u64) 5 ≤ 1 - (1494 / 100) * u64 :=
    r_tr (r_ml hp4 h299NN) (one_sub_u64_mul_le (r_qnn 299 100 rfl) (r_qnn 11957 1000 rfl)
      (r_qmul_q_le_n 299 100 11957 1000 100 rfl)
      (by rw [r_qadd_q 1494 100 1 1000 14941 1000 rfl, r_qadd_q 299 100 11957 1000 14947 1000 rfl]
          exact r_qle 14941 1000 14947 1000 rfl))
  have h1494NN : 0 ≤ 1 - (1494 / 100) * u64 :=
    Rat.le_of_lt (one_sub_cu64_pos (r_qnn 1494 100 rfl) (r_qle_n 1494 100 50000 rfl))
  have hsq5 : ratSq (ratPow (1 - (299 / 100) * u64) 5) ≤ ratSq (1 - (1494 / 100) * u64) :=
    rat_sq_le_sq_of_abs_le (by rw [r_abs_nn (hpowNN 5), r_abs_nn h1494NN]; exact hp5)
  have hsq1494 : ratSq (1 - (1494 / 100) * u64) ≤ 1 - (2987 / 100) * u64 := by
    have hu2 : ((1494 / 100) * (1494 / 100)) * (u64 * u64) ≤ ((1 : Rat) / 100) * u64 :=
      u64_sq_scale_le (r_mn (r_qnn 1494 100 rfl) (r_qnn 1494 100 rfl)) (by
        have h1000 : 100000 * ((1 : Rat) / 100) = 1000 := by
          rw [Rat.mul_comm]; exact r_qmul_n 1 100 100000 1000 rfl
        rw [h1000]; exact r_qmul_q_le_n 1494 100 1494 100 1000 rfl)
    have hexp : ratSq (1 - (1494 / 100) * u64) =
        1 - (2988 / 100) * u64 + ((1494 / 100) * (1494 / 100)) * (u64 * u64) := by
      unfold ratSq
      rw [r_sub_mul, Rat.one_mul, r_mul_sub, Rat.mul_one, Rat.sub_eq_add_neg,
        Rat.sub_eq_add_neg, Rat.sub_eq_add_neg, Rat.neg_add, Rat.neg_neg, ← Rat.add_assoc,
        Rat.add_assoc 1 (-((1494 / 100) * u64)) (-((1494 / 100) * u64)), ← Rat.neg_add,
        ← Rat.add_mul (1494 / 100) (1494 / 100), r_qadd_q 1494 100 1494 100 2988 100 rfl,
        show (1494 / 100) * u64 * ((1494 / 100) * u64) =
          ((1494 / 100) * (1494 / 100)) * (u64 * u64) by ac_rfl, Rat.sub_eq_add_neg]
    rw [hexp]
    have h1 := r_al (c := 1 - (2988 / 100) * u64) hu2
    have h2987 : 1 - (2988 / 100) * u64 + ((1 : Rat) / 100) * u64 = 1 - (2987 / 100) * u64 := by
      have ha : (2987 : Rat) / 100 * u64 + (1 / 100) * u64 = (2988 / 100) * u64 := by
        rw [← Rat.add_mul, r_qadd_q 2987 100 1 100 2988 100 rfl]
      rw [Rat.sub_eq_add_neg, Rat.sub_eq_add_neg, Rat.add_assoc, ← ha, Rat.neg_add,
        Rat.add_assoc, Rat.neg_add_cancel, Rat.add_zero]
    rwa [h2987] at h1
  have hm1 := r_ml hsq1494 (r_an (by decide : (0 : Rat) ≤ 1) (r_mn (r_qnn 2 100 rfl) r_u64_nn))
  have hm2 : (1 + (2 / 100) * u64) * (1 - (2987 / 100) * u64) ≤ 1 - (2985 / 100) * u64 := by
    have hexp : (1 + (2 / 100) * u64) * (1 - (2987 / 100) * u64) =
        1 - (2985 / 100) * u64 - (2 / 100) * u64 * ((2987 / 100) * u64) := by
      rw [Rat.add_mul, Rat.one_mul, r_mul_sub, Rat.mul_one, Rat.sub_eq_add_neg,
        Rat.sub_eq_add_neg, Rat.sub_eq_add_neg, Rat.sub_eq_add_neg,
        show 1 + -((2987 / 100) * u64) +
            ((2 / 100) * u64 + -((2 / 100) * u64 * ((2987 / 100) * u64))) =
          1 + (-((2987 / 100) * u64) + (2 / 100) * u64) +
            -((2 / 100) * u64 * ((2987 / 100) * u64)) by ac_rfl]
      congr 2
      have ha : (2985 : Rat) / 100 * u64 + (2 / 100) * u64 = (2987 / 100) * u64 := by
        rw [← Rat.add_mul, r_qadd_q 2985 100 2 100 2987 100 rfl]
      rw [← ha, Rat.neg_add, Rat.add_assoc, Rat.neg_add_cancel, Rat.add_zero]
    rw [hexp]
    exact r_sub_le_self (r_mn (r_mn (r_qnn 2 100 rfl) r_u64_nn)
      (r_mn (r_qnn 2987 100 rfl) r_u64_nn))
  have hm3 : 1 - (2985 / 100) * u64 ≤ ratSq (1 - (149 / 10) * u64) := by
    have hexp : ratSq (1 - (149 / 10) * u64) =
        (1 - (298 / 10) * u64) + ratSq ((149 / 10) * u64) := by
      unfold ratSq
      rw [r_sub_mul, Rat.one_mul, r_mul_sub, Rat.mul_one, Rat.sub_eq_add_neg,
        Rat.sub_eq_add_neg, Rat.sub_eq_add_neg, Rat.neg_add, Rat.neg_neg, ← Rat.add_assoc,
        Rat.add_assoc 1 (-((149 / 10) * u64)) (-((149 / 10) * u64)), ← Rat.neg_add,
        ← Rat.add_mul (149 / 10) (149 / 10), r_qadd_q 149 10 149 10 298 10 rfl,
        Rat.sub_eq_add_neg]
    rw [hexp]
    exact r_tr (r_sub_le Rat.le_refl (r_mr (r_qle 298 10 2985 100 rfl) r_u64_nn))
      (r_le_add_r (ratSq_nonneg _))
  exact r_tr (r_ml hsq5 (r_an (by decide : (0 : Rat) ≤ 1) (r_mn (r_qnn 2 100 rfl) r_u64_nn)))
    (r_tr hm1 (r_tr hm2 hm3))

/-- One shrink try `scale' = f64_next_dn(f64_mul_lo(scale, f64_div_lo(gw, unorm_hi)))` for active
`GROUP_SGL` (`t < 6`, `<= std3`). After try `t = 5`, `sc'² * S2 ≤ ((1 - 14.9*u64)*gw)²`! -/
public theorem t2_sgl_act_try_shrink {P : UnifiedProb} (T2 : Tier2DualGapRegime P)
    (gF : Fin P.effNg) (hKind : P.gKind gF = .groupSgl) (hgwPos : 0 < P.gWeight gF)
    {t : Nat} (ht : t < 6) {S2 : Rat} (hS2lo : pow2Z (-202) ≤ S2) (hS2hi : S2 ≤ pow2Z 240)
    {gw sc unorm : BitVec 64} (hgwV : f64ValRat gw = P.gWeight gF)
    (hscLo : pow2Z (-250) ≤ f64ValRat sc) (hscHi : f64ValRat sc ≤ pow2Z 250)
    (hunGt : f64ValRat gw < f64ValRat unorm)
    (hunUb : f64ValRat unorm ≤ (1 + 32 * u64) * P.gWeight gF)
    (hunSqLo : (1 - (201 / 100) * u64) * (ratSq (f64ValRat sc) * S2) ≤ ratSq (f64ValRat unorm))
    (hScSqLo : (1 - (30 + 90 * (t : Rat)) * u64) * ratSq (P.gWeight gF) ≤ ratSq (f64ValRat sc) * S2)
    (_hScSqUb : ratSq (f64ValRat sc) * S2 ≤ (1 + 30 * u64) * ratSq (P.gWeight gF))
    (hShrinkPrev : 1 ≤ t →
      ratSq (f64ValRat sc) * S2 ≤
        (1 + (2 / 100) * u64) * ratSq (ratPow (1 - (299 / 100) * u64) (t - 1) * P.gWeight gF)) :
    f64ValRat unorm ≠ 0 ∧ (f64ValRat gw / f64ValRat unorm).abs ≤ pow2Z 950 ∧
    ∀ q : BitVec 64,
      f64IsFinite q = true →
      f64ValRat gw / f64ValRat unorm - 4 * u64 * (f64ValRat gw / f64ValRat unorm).abs - 4 * eta64 ≤
        f64ValRat q →
      f64ValRat q ≤ f64ValRat gw / f64ValRat unorm →
      pow2Z (-900) ≤ f64ValRat sc ∧ f64ValRat sc ≤ pow2Z 900 ∧
      pow2Z (-10) ≤ f64ValRat q ∧ f64ValRat q ≤ 1 - u64 ∧
      ∀ p : BitVec 64,
        f64IsFinite p = true →
        f64ValRat sc * f64ValRat q - 4 * u64 * (f64ValRat sc * f64ValRat q).abs - 4 * eta64 ≤
          f64ValRat p →
        f64ValRat p ≤ f64ValRat sc * f64ValRat q →
        f64ValRat p ≤ (1 - 2 * u64) * f64ValRat sc →
        let sc' := ivNextDn p
        (f64ValRat p).abs ≤ pow2Z 1000 ∧
        f64IsFinite sc' = true ∧
        pow2Z (-250) ≤ f64ValRat sc' ∧ f64ValRat sc' ≤ pow2Z 250 ∧
        (1 - (30 + 90 * ((t + 1 : Nat) : Rat)) * u64) * ratSq (P.gWeight gF) ≤
          ratSq (f64ValRat sc') * S2 ∧
        ratSq (f64ValRat sc') * S2 ≤ (1 + 30 * u64) * ratSq (P.gWeight gF) ∧
        ratSq (f64ValRat sc') * S2 ≤
          (1 + (2 / 100) * u64) * ratSq (ratPow (1 - (299 / 100) * u64) t * P.gWeight gF) ∧
        (t = 5 → ratSq (f64ValRat sc') * S2 ≤ ratSq ((1 - (149 / 10) * u64) * P.gWeight gF)) := by
  have hgwLo : pow2Z (-50) ≤ P.gWeight gF :=
    r_tr T2.R.hNoOverflow.2.2.2.2.2.2.2.1 (T2.R.hgwLo gF hKind hgwPos)
  have hscPos : 0 < f64ValRat sc := r_lt_le (pow2Z_pos (-250)) hscLo
  have hscNN : 0 ≤ f64ValRat sc := Rat.le_of_lt hscPos
  have hunPos : 0 < f64ValRat unorm := r_le_lt (hgwV.symm ▸ Rat.le_of_lt hgwPos) hunGt
  have hS2pos : 0 < S2 := r_lt_le (pow2Z_pos (-202)) hS2lo
  have hS2nn : 0 ≤ S2 := Rat.le_of_lt hS2pos
  have hratLt1 : f64ValRat gw / f64ValRat unorm < 1 := by
    by_cases h1 : 1 ≤ f64ValRat gw / f64ValRat unorm
    · exfalso; rw [rat_le_div_iff hunPos, Rat.one_mul] at h1
      exact Rat.not_le.mpr hunGt h1
    · exact Rat.not_le.mp h1
  have hratGe : 1 - 32 * u64 ≤ f64ValRat gw / f64ValRat unorm := by
    rw [rat_le_div_iff hunPos, hgwV]
    have h1 : (1 - 32 * u64) * (1 + 32 * u64) ≤ 1 := by
      have hexp : (1 - 32 * u64) * (1 + 32 * u64) = 1 - (32 * 32) * (u64 * u64) := by
        rw [r_sub_mul, Rat.one_mul, Rat.mul_add, Rat.mul_one, Rat.sub_eq_add_neg,
          Rat.sub_eq_add_neg, Rat.neg_add,
          show 1 + 32 * u64 + (-(32 * u64) + -(32 * u64 * (32 * u64))) =
            1 + (32 * u64 + -(32 * u64)) + -(32 * 32 * (u64 * u64)) by ac_rfl,
          Rat.add_neg_cancel, Rat.add_zero]
      rw [hexp]; exact r_sub_le_self (r_mn (r_mn (by decide) (by decide)) (r_mn r_u64_nn r_u64_nn))
    have h32nn : 0 ≤ 1 - 32 * u64 :=
      Rat.le_of_lt (one_sub_cu64_pos (by decide) (r_nle 32 50000 rfl))
    have h2 := r_ml hunUb h32nn
    rw [← Rat.mul_assoc] at h2
    have h3 := r_mr h1 (Rat.le_of_lt hgwPos); rw [Rat.one_mul] at h3
    exact r_tr h2 h3
  have hratNN : 0 ≤ f64ValRat gw / f64ValRat unorm :=
    rat_div_nonneg (hgwV.symm ▸ Rat.le_of_lt hgwPos) hunPos
  have hratAbs950 : (f64ValRat gw / f64ValRat unorm).abs ≤ pow2Z 950 := by
    rw [r_abs_nn hratNN]
    exact r_tr (Rat.le_of_lt hratLt1) (by rw [← pow2Z_zero]; exact pow2Z_le_of_le (by decide))
  refine ⟨Rat.ne_of_gt hunPos, hratAbs950, fun q hqF hqLo hqHi => ?_⟩
  rw [r_abs_nn hratNN] at hqLo
  have hqLe1u : f64ValRat q ≤ 1 - u64 := f64_lt_one_le_one_sub_u64 hqF (r_le_lt hqHi hratLt1)
  have h4eU : 4 * eta64 ≤ u64 := by
    have h4 : (4 : Rat) * eta64 = pow2Z (-1073) := by
      unfold eta64; exact pow2Z_mul_c 4 2 (-1075) (-1073) rfl rfl
    rw [h4]; unfold u64; exact pow2Z_le_of_le (by decide)
  have hqLo37 : 1 - 37 * u64 ≤ f64ValRat q := by
    have h1 := r_ml (Rat.le_of_lt hratLt1) (r_mn (by decide : (0 : Rat) ≤ 4) r_u64_nn)
    rw [Rat.mul_one] at h1
    have h2 := r_sub_le (r_sub_le hratGe h1) h4eU
    have heq : 1 - 32 * u64 - 4 * u64 - u64 = 1 - 37 * u64 := by
      rw [Rat.sub_eq_add_neg, Rat.sub_eq_add_neg, Rat.sub_eq_add_neg, Rat.sub_eq_add_neg,
        Rat.add_assoc 1, Rat.add_assoc 1, ← Rat.neg_add, ← Rat.neg_add,
        show 32 * u64 + 4 * u64 + u64 = (32 + 4 + 1) * u64 by
          rw [Rat.add_mul, Rat.add_mul, Rat.one_mul],
        r_nadd 32 4 36 rfl, r_nadd 36 1 37 rfl]
    exact r_tr (heq ▸ h2) hqLo
  have hqLo10 : pow2Z (-10) ≤ f64ValRat q := by
    have h1 : pow2Z (-10) ≤ 1 / 2 := by rw [← pow2Z_neg_one]; exact pow2Z_le_of_le (by decide)
    exact r_tr h1 (r_tr (one_sub_u64_le_half (by decide) (r_nle 37 50000 rfl)) hqLo37)
  have hsc900L : pow2Z (-900) ≤ f64ValRat sc := r_tr (pow2Z_le_of_le (by decide)) hscLo
  have hsc900H : f64ValRat sc ≤ pow2Z 900 := r_tr hscHi (pow2Z_le_of_le (by decide))
  refine ⟨hsc900L, hsc900H, hqLo10, hqLe1u, fun p hpF hpLo hpHi hpShrink => ?_⟩
  have hqPos : 0 < f64ValRat q := r_lt_le (pow2Z_pos (-10)) hqLo10
  have hscqPos : 0 ≤ f64ValRat sc * f64ValRat q := r_mn hscNN (Rat.le_of_lt hqPos)
  rw [r_abs_nn hscqPos] at hpLo
  have h4eSc : 4 * eta64 ≤ u64 * f64ValRat sc := by
    have h1 : 4 * eta64 = pow2Z (-1073) := by
      unfold eta64; exact pow2Z_mul_c 4 2 (-1075) (-1073) rfl rfl
    have h2 : pow2Z (-303) ≤ u64 * f64ValRat sc := by
      have hm := rat_mul_le_mul_nn (Rat.le_of_lt (pow2Z_pos (-53)))
        (Rat.le_of_lt (pow2Z_pos (-250))) (Rat.le_refl : pow2Z (-53) ≤ u64) hscLo
      rwa [← pow2Z_add] at hm
    rw [h1]; exact r_tr (pow2Z_le_of_le (by decide)) h2
  have hpLo42 : (1 - 42 * u64) * f64ValRat sc ≤ f64ValRat p := by
    have h1 := r_ml hqLo37 hscNN
    have hq1 : f64ValRat q ≤ 1 := r_tr hqLe1u (r_sub_le_self r_u64_nn)
    have h2 := r_ml hq1 hscNN; rw [Rat.mul_one] at h2
    have h3 := r_ml h2 (r_mn (by decide : (0 : Rat) ≤ 4) r_u64_nn)
    have hsub := r_sub_le (r_sub_le h1 h3) h4eSc
    have heq : f64ValRat sc * (1 - 37 * u64) - 4 * u64 * f64ValRat sc - u64 * f64ValRat sc =
        (1 - 42 * u64) * f64ValRat sc := by
      rw [Rat.mul_comm (f64ValRat sc), ← r_sub_mul, ← r_sub_mul, Rat.sub_eq_add_neg,
        Rat.sub_eq_add_neg, Rat.sub_eq_add_neg, Rat.sub_eq_add_neg, Rat.add_assoc 1,
        Rat.add_assoc 1, ← Rat.neg_add, ← Rat.neg_add,
        show 37 * u64 + 4 * u64 + u64 = (37 + 4 + 1) * u64 by
          rw [Rat.add_mul, Rat.add_mul, Rat.one_mul],
        r_nadd 37 4 41 rfl, r_nadd 41 1 42 rfl]
    exact r_tr (heq ▸ hsub) hpLo
  have hpPos : pow2Z (-900) ≤ f64ValRat p := by
    have h1 : (1 / 2) * pow2Z (-250) ≤ (1 - 42 * u64) * f64ValRat sc :=
      rat_mul_le_mul_nn (r_qnn 1 2 rfl) (Rat.le_of_lt (pow2Z_pos (-250)))
        (one_sub_u64_le_half (by decide) (r_nle 42 50000 rfl)) hscLo
    rw [pow2Z_half_eq (-251) (-250) rfl] at h1
    exact r_tr (pow2Z_le_of_le (by decide : (-900 : Int) ≤ -251)) (r_tr h1 hpLo42)
  have hpNN : 0 ≤ f64ValRat p := Rat.le_of_lt (r_lt_le (pow2Z_pos (-900)) hpPos)
  have hpLeSc : f64ValRat p ≤ f64ValRat sc := by
    have h1 := r_mr (r_sub_le_self (a := 1) (r_mn (by decide : (0 : Rat) ≤ 2) r_u64_nn)) hscNN
    rw [Rat.one_mul] at h1; exact r_tr hpShrink h1
  have hpAbs1000 : (f64ValRat p).abs ≤ pow2Z 1000 := by
    rw [r_abs_nn hpNN]
    exact r_tr hpLeSc (r_tr hscHi (pow2Z_le_of_le (by decide)))
  have hdn := ivNextDn_finite_and_err hpF hpAbs1000
  have hdnShrink := ivNextDn_normal_shrink hpF hpPos
  let sc' := ivNextDn p
  have hsc'Lo45 : (1 - 45 * u64) * f64ValRat sc ≤ f64ValRat sc' := by
    have h1 := hdn.2.2; rw [r_abs_nn hpNN] at h1
    have h1' : f64ValRat p - 2 * u64 * f64ValRat p - 2 * eta64 ≤ f64ValRat sc' := by
      have hge := r_ar (c := f64ValRat sc' - (2 * u64 * f64ValRat p + 2 * eta64)) h1
      rw [show f64ValRat p - f64ValRat sc' + (f64ValRat sc' - (2 * u64 * f64ValRat p + 2 * eta64)) =
          f64ValRat p - 2 * u64 * f64ValRat p - 2 * eta64 by
        rw [Rat.sub_eq_add_neg, Rat.sub_eq_add_neg, Rat.sub_eq_add_neg, Rat.sub_eq_add_neg,
          Rat.neg_add,
          show f64ValRat p + -f64ValRat sc' +
              (f64ValRat sc' + (-(2 * u64 * f64ValRat p) + -(2 * eta64))) =
            f64ValRat p + (-f64ValRat sc' + f64ValRat sc') +
              -(2 * u64 * f64ValRat p) + -(2 * eta64) by ac_rfl,
          Rat.neg_add_cancel, Rat.add_zero],
        show 2 * u64 * f64ValRat p + 2 * eta64 +
            (f64ValRat sc' - (2 * u64 * f64ValRat p + 2 * eta64)) = f64ValRat sc' by
          rw [Rat.sub_eq_add_neg, show (2 * u64 * f64ValRat p + 2 * eta64) +
              (f64ValRat sc' + -(2 * u64 * f64ValRat p + 2 * eta64)) =
            f64ValRat sc' + ((2 * u64 * f64ValRat p + 2 * eta64) +
              -(2 * u64 * f64ValRat p + 2 * eta64)) by ac_rfl,
            Rat.add_neg_cancel, Rat.add_zero]] at hge
      exact hge
    have h3 := r_ml hpLeSc (r_mn (by decide : (0 : Rat) ≤ 2) r_u64_nn)
    have h4 : 2 * eta64 ≤ u64 * f64ValRat sc := r_tr (r_mr (r_nle 2 4 rfl) r_eta_nn) h4eSc
    have hsub := r_sub_le (r_sub_le hpLo42 h3) h4
    have heq : (1 - 42 * u64) * f64ValRat sc - 2 * u64 * f64ValRat sc - u64 * f64ValRat sc =
        (1 - 45 * u64) * f64ValRat sc := by
      rw [← r_sub_mul, ← r_sub_mul, Rat.sub_eq_add_neg, Rat.sub_eq_add_neg, Rat.sub_eq_add_neg,
        Rat.sub_eq_add_neg, Rat.add_assoc 1, Rat.add_assoc 1, ← Rat.neg_add, ← Rat.neg_add,
        show 42 * u64 + 2 * u64 + u64 = (42 + 2 + 1) * u64 by
          rw [Rat.add_mul, Rat.add_mul, Rat.one_mul],
        r_nadd 42 2 44 rfl, r_nadd 44 1 45 rfl]
    exact r_tr (heq ▸ hsub) h1'
  have h45nn : 0 ≤ 1 - 45 * u64 :=
    Rat.le_of_lt (one_sub_cu64_pos (by decide) (r_nle 45 50000 rfl))
  have hsc'NN : 0 ≤ f64ValRat sc' := r_tr (r_mn h45nn hscNN) hsc'Lo45
  have hsc'SqLo : (1 - (30 + 90 * ((t + 1 : Nat) : Rat)) * u64) * ratSq (P.gWeight gF) ≤
      ratSq (f64ValRat sc') * S2 := by
    have hsq1 : ratSq ((1 - 45 * u64) * f64ValRat sc) ≤ ratSq (f64ValRat sc') :=
      rat_sq_le_sq_of_abs_le (by
        rw [r_abs_nn (r_mn h45nn hscNN), r_abs_nn hsc'NN]; exact hsc'Lo45)
    have hsq2 : (1 - 90 * u64) * ratSq (f64ValRat sc) ≤ ratSq (f64ValRat sc') := by
      have h1 : 1 - 90 * u64 ≤ ratSq (1 - 45 * u64) := by
        have hexp : ratSq (1 - 45 * u64) = (1 - 90 * u64) + ratSq (45 * u64) := by
          unfold ratSq
          rw [r_sub_mul, Rat.one_mul, r_mul_sub, Rat.mul_one, Rat.sub_eq_add_neg,
            Rat.sub_eq_add_neg, Rat.sub_eq_add_neg, Rat.neg_add, Rat.neg_neg, ← Rat.add_assoc,
            Rat.add_assoc 1 (-(45 * u64)) (-(45 * u64)), ← Rat.neg_add, ← Rat.add_mul 45 45,
            r_nadd 45 45 90 rfl, Rat.sub_eq_add_neg]
        rw [hexp]; exact r_le_add_r (ratSq_nonneg _)
      have hm := r_mr h1 (ratSq_nonneg (f64ValRat sc))
      have heq : ratSq ((1 - 45 * u64) * f64ValRat sc) =
          ratSq (1 - 45 * u64) * ratSq (f64ValRat sc) := by unfold ratSq; ac_rfl
      exact r_tr hm (heq ▸ hsq1)
    have hm1 := r_mr hsq2 hS2nn; rw [Rat.mul_assoc] at hm1
    have h90nn : 0 ≤ 1 - 90 * u64 :=
      Rat.le_of_lt (one_sub_cu64_pos (by decide) (r_nle 90 50000 rfl))
    have hm2 := r_ml hScSqLo h90nn; rw [← Rat.mul_assoc] at hm2
    have hcast : ((t + 1 : Nat) : Rat) = (t : Rat) + 1 := by
      rw [Rat.natCast_add, show ((1 : Nat) : Rat) = 1 from rfl]
    have hfac : 1 - (30 + 90 * ((t : Rat) + 1)) * u64 ≤
        (1 - 90 * u64) * (1 - (30 + 90 * (t : Rat)) * u64) := by
      have htermNN : 0 ≤ 90 * u64 * ((30 + 90 * (t : Rat)) * u64) :=
        r_mn (r_mn (by decide) r_u64_nn)
          (r_mn (r_an (by decide) (r_mn (by decide) Rat.natCast_nonneg)) r_u64_nn)
      have hexp : (1 - 90 * u64) * (1 - (30 + 90 * (t : Rat)) * u64) =
          (1 - (30 + 90 * ((t : Rat) + 1)) * u64) + 90 * u64 * ((30 + 90 * (t : Rat)) * u64) := by
        rw [r_sub_mul, Rat.one_mul, r_mul_sub, Rat.mul_one, Rat.sub_eq_add_neg,
          Rat.sub_eq_add_neg, Rat.sub_eq_add_neg, Rat.sub_eq_add_neg, Rat.neg_add, Rat.neg_neg,
          ← Rat.add_assoc, Rat.add_assoc 1 (-((30 + 90 * (t : Rat)) * u64)) (-(90 * u64)),
          ← Rat.neg_add, ← Rat.add_mul (30 + 90 * (t : Rat)) 90 u64,
          Rat.mul_add 90 (t : Rat) 1, Rat.mul_one, Rat.add_assoc 30 (90 * (t : Rat)) 90]
      rw [hexp]; exact r_le_add_r htermNN
    have hm3 := r_mr hfac (ratSq_nonneg (P.gWeight gF))
    rw [hcast]; exact r_tr hm3 (r_tr hm2 hm1)
  have hsc'250L : pow2Z (-250) ≤ f64ValRat sc' := by
    have hgwSqLo : pow2Z (-100) ≤ ratSq (P.gWeight gF) := by
      have h1 : ratSq (pow2Z (-50)) ≤ ratSq (P.gWeight gF) :=
        rat_sq_le_sq_of_abs_le (by
          rw [r_abs_nn (Rat.le_of_lt (pow2Z_pos (-50))), r_abs_nn (Rat.le_of_lt hgwPos)]
          exact hgwLo)
      unfold ratSq at h1 ⊢; rwa [← pow2Z_add] at h1
    have htLe : ((t + 1 : Nat) : Rat) ≤ 6 := Rat.natCast_le_natCast.mpr (Nat.succ_le_of_lt ht)
    have h30_90 : 30 + 90 * ((t + 1 : Nat) : Rat) ≤ 50000 := by
      have h1 := r_al (c := 30) (r_ml htLe (by decide : (0 : Rat) ≤ 90))
      rw [r_nmul 90 6 540 rfl, r_nadd 30 540 570 rfl] at h1
      exact r_tr h1 (r_nle 570 50000 rfl)
    have hhalf : (1 / 2 : Rat) ≤ 1 - (30 + 90 * ((t + 1 : Nat) : Rat)) * u64 :=
      one_sub_u64_le_half (r_an (by decide) (r_mn (by decide) Rat.natCast_nonneg)) h30_90
    have h1 := rat_mul_le_mul_nn (r_qnn 1 2 rfl) (Rat.le_of_lt (pow2Z_pos (-100))) hhalf hgwSqLo
    rw [pow2Z_half_eq (-101) (-100) rfl] at h1
    have h2 : pow2Z (-101) ≤ ratSq (f64ValRat sc') * S2 := r_tr h1 hsc'SqLo
    have h3 : pow2Z (-500) * S2 ≤ pow2Z (-101) := by
      have hm := r_ml hS2hi (Rat.le_of_lt (pow2Z_pos (-500)))
      rw [← pow2Z_add] at hm; exact r_tr hm (pow2Z_le_of_le (by decide))
    have h4 : ratSq (pow2Z (-250)) ≤ ratSq (f64ValRat sc') := by
      have hp : ratSq (pow2Z (-250)) = pow2Z (-500) := by unfold ratSq; rw [← pow2Z_add]; rfl
      rw [hp]
      by_cases hle : pow2Z (-500) ≤ ratSq (f64ValRat sc')
      · exact hle
      · exfalso
        have hlt := Rat.not_le.mp hle
        have hm := r_mp (r_sub_pos hlt) hS2pos
        rw [r_sub_mul] at hm
        have hcontra := r_tr h3 h2
        have hle0 : pow2Z (-500) * S2 - ratSq (f64ValRat sc') * S2 ≤ 0 := by
          have h := r_sub_le hcontra (Rat.le_refl (a := ratSq (f64ValRat sc') * S2))
          rwa [Rat.sub_self] at h
        exact Rat.not_le.mpr hm hle0
    exact rat_le_of_sq_le (Rat.le_of_lt (pow2Z_pos (-250))) hsc'NN h4
  have hsc'250H : f64ValRat sc' ≤ pow2Z 250 :=
    r_tr (Rat.le_of_lt hdn.2.1) (r_tr hpLeSc hscHi)
  have h1uNN : 0 ≤ 1 - u64 := Rat.le_of_lt (by
    have h := one_sub_cu64_pos (by decide : (0 : Rat) ≤ 1) (r_nle 1 50000 rfl)
    rwa [Rat.one_mul] at h)
  have h299NN : 0 ≤ 1 - (299 / 100) * u64 :=
    Rat.le_of_lt (one_sub_cu64_pos (r_qnn 299 100 rfl) (r_qle_n 299 100 50000 rfl))
  have hsc'Shrink : ratSq (f64ValRat sc') * S2 ≤
      (1 + (2 / 100) * u64) * ratSq (ratPow (1 - (299 / 100) * u64) t * P.gWeight gF) := by
    by_cases ht0 : t = 0
    · subst ht0; simp only [ratPow, Rat.one_mul]
      have hle : f64ValRat sc' ≤ (1 - u64) * (f64ValRat sc * (P.gWeight gF / f64ValRat unorm)) := by
        have h1 : f64ValRat p ≤ f64ValRat sc * (P.gWeight gF / f64ValRat unorm) := by
          have hm := r_ml hqHi hscNN; rw [hgwV] at hm; exact r_tr hpHi hm
        exact r_tr hdnShrink (r_ml h1 h1uNN)
      have hsq1 : ratSq (f64ValRat sc') ≤
          ratSq ((1 - u64) * (f64ValRat sc * (P.gWeight gF / f64ValRat unorm))) :=
        rat_sq_le_sq_of_abs_le (by
          rw [r_abs_nn hsc'NN,
            r_abs_nn (r_mn h1uNN (r_mn hscNN (rat_div_nonneg (Rat.le_of_lt hgwPos) hunPos)))]
          exact hle)
      have hm := r_mr hsq1 hS2nn
      have heq : ratSq ((1 - u64) * (f64ValRat sc * (P.gWeight gF / f64ValRat unorm))) * S2 =
          ratSq (1 - u64) * ((ratSq (f64ValRat sc) * S2) / ratSq (f64ValRat unorm)) *
            ratSq (P.gWeight gF) := by
        unfold ratSq
        rw [Rat.div_def (P.gWeight gF), Rat.div_def (f64ValRat sc * f64ValRat sc * S2),
          r_inv_mul (Rat.ne_of_gt hunPos) (Rat.ne_of_gt hunPos)]; ac_rfl
      rw [heq] at hm
      have h201Pos : 0 < 1 - (201 / 100) * u64 :=
        one_sub_cu64_pos (r_qnn 201 100 rfl) (r_qle_n 201 100 50000 rfl)
      have h201Ne : 1 - (201 / 100) * u64 ≠ 0 := Rat.ne_of_gt h201Pos
      have hratio : (ratSq (f64ValRat sc) * S2) / ratSq (f64ValRat unorm) ≤
          1 / (1 - (201 / 100) * u64) := by
        have hunSqPos : 0 < ratSq (f64ValRat unorm) := r_mp hunPos hunPos
        rw [rat_div_le_iff hunSqPos]
        have h1 := rat_div_le_div_of_nonneg_right hunSqLo h201Pos
        have hcan : (1 - (201 / 100) * u64) * (ratSq (f64ValRat sc) * S2) /
            (1 - (201 / 100) * u64) = ratSq (f64ValRat sc) * S2 := by
          rw [Rat.mul_comm, Rat.mul_div_cancel h201Ne]
        rw [hcan] at h1
        rwa [Rat.div_def 1, Rat.one_mul, Rat.mul_comm _ (ratSq (f64ValRat unorm)), ← Rat.div_def]
      have hfrac : ratSq (1 - u64) ≤ (1 + (2 / 100) * u64) * (1 - (201 / 100) * u64) := by
        have hu2 : (1 + (2 / 100) * (201 / 100)) * (u64 * u64) ≤ ((1 : Rat) / 100) * u64 :=
          u64_sq_scale_le (r_an (by decide) (r_mn (r_qnn 2 100 rfl) (r_qnn 201 100 rfl))) (by
            have h1 : (2 : Rat) / 100 * (201 / 100) ≤ 1 := r_qmul_q_le_n 2 100 201 100 1 rfl
            have h2 := r_al (c := 1) h1; rw [r_nadd 1 1 2 rfl] at h2
            have h1000 : 100000 * ((1 : Rat) / 100) = 1000 := by
              rw [Rat.mul_comm]; exact r_qmul_n 1 100 100000 1000 rfl
            rw [h1000]; exact r_tr h2 (r_nle 2 1000 rfl))
        have hl : ratSq (1 - u64) = 1 - 2 * u64 + u64 * u64 := by
          unfold ratSq
          rw [r_sub_mul, Rat.one_mul, r_mul_sub, Rat.mul_one, Rat.sub_eq_add_neg,
            Rat.sub_eq_add_neg, Rat.sub_eq_add_neg, Rat.neg_add, Rat.neg_neg, ← Rat.add_assoc,
            Rat.add_assoc 1 (-u64) (-u64), ← Rat.neg_add,
            show u64 + u64 = 2 * u64 by rw [← r_nadd 1 1 2 rfl, Rat.add_mul, Rat.one_mul],
            Rat.sub_eq_add_neg]
        have hr : (1 + (2 / 100) * u64) * (1 - (201 / 100) * u64) =
            1 - (199 / 100) * u64 - (2 / 100) * (201 / 100) * (u64 * u64) := by
          rw [Rat.add_mul, Rat.one_mul, r_mul_sub, Rat.mul_one, Rat.sub_eq_add_neg,
            Rat.sub_eq_add_neg, Rat.sub_eq_add_neg, Rat.sub_eq_add_neg,
            show 1 + -(201 / 100 * u64) + (2 / 100 * u64 + -(2 / 100 * u64 * (201 / 100 * u64))) =
              1 + (-(201 / 100 * u64) + 2 / 100 * u64) + -((2 / 100) * (201 / 100) * (u64 * u64))
                by ac_rfl]
          congr 2
          have h201 : (199 : Rat) / 100 * u64 + 2 / 100 * u64 = 201 / 100 * u64 := by
            rw [← Rat.add_mul, r_qadd_q 199 100 2 100 201 100 rfl]
          rw [← h201, Rat.neg_add, Rat.add_assoc, Rat.neg_add_cancel, Rat.add_zero]
        rw [hl, hr]
        have hstep := r_al (c := 1 - 2 * u64) hu2
        rw [Rat.add_mul (1 : Rat), Rat.one_mul, ← Rat.add_assoc] at hstep
        have h199 : 1 - 2 * u64 + ((1 : Rat) / 100) * u64 = 1 - (199 / 100) * u64 := by
          have h2 : (199 : Rat) / 100 * u64 + (1 / 100) * u64 = 2 * u64 := by
            rw [← Rat.add_mul, r_qadd_q_n 199 100 1 100 2 rfl]
          rw [Rat.sub_eq_add_neg, Rat.sub_eq_add_neg, Rat.add_assoc, ← h2, Rat.neg_add,
            Rat.add_assoc, Rat.neg_add_cancel, Rat.add_zero]
        rw [h199] at hstep
        have hsub := r_ar (c := -((2 / 100) * (201 / 100) * (u64 * u64))) hstep
        rwa [Rat.add_assoc, Rat.add_neg_cancel, Rat.add_zero, ← Rat.sub_eq_add_neg] at hsub
      have hdivLe : ratSq (1 - u64) * (1 / (1 - (201 / 100) * u64)) ≤ 1 + (2 / 100) * u64 := by
        have h1 := rat_div_le_div_of_nonneg_right hfrac h201Pos
        rw [Rat.mul_div_cancel h201Ne] at h1
        rwa [Rat.div_def 1, Rat.one_mul, ← Rat.div_def]
      have hm1 := r_ml hratio (ratSq_nonneg (1 - u64))
      have hm2 := r_mr (r_tr hm1 hdivLe) (ratSq_nonneg (P.gWeight gF))
      exact r_tr hm hm2
    · have ht1 : 1 ≤ t := Nat.pos_of_ne_zero ht0
      have hprev := hShrinkPrev ht1
      have hle : f64ValRat sc' ≤ (1 - (299 / 100) * u64) * f64ValRat sc := by
        have h1 := r_ml hpShrink h1uNN; rw [← Rat.mul_assoc] at h1
        have hfac : (1 - u64) * (1 - 2 * u64) ≤ 1 - (299 / 100) * u64 := by
          have h := one_sub_u64_mul_le (a := 1) (b := 2) (c := 299 / 100)
            (by decide) (by decide) (by rw [Rat.one_mul]; exact r_nle 2 100 rfl)
            (by rw [r_nadd 1 2 3 rfl, r_qadd_q 299 100 1 1000 2991 1000 rfl]
                exact r_qle_n 2991 1000 3 rfl)
          rwa [Rat.one_mul] at h
        exact r_tr hdnShrink (r_tr h1 (r_mr hfac hscNN))
      have hsq1 : ratSq (f64ValRat sc') ≤ ratSq ((1 - (299 / 100) * u64) * f64ValRat sc) :=
        rat_sq_le_sq_of_abs_le (by
          rw [r_abs_nn hsc'NN, r_abs_nn (r_mn h299NN hscNN)]; exact hle)
      have hm1 := r_mr hsq1 hS2nn
      have hm2 := r_ml hprev (ratSq_nonneg (1 - (299 / 100) * u64))
      have hpow : ratPow (1 - (299 / 100) * u64) t =
          (1 - (299 / 100) * u64) * ratPow (1 - (299 / 100) * u64) (t - 1) := by
        have he : t = (t - 1) + 1 := (Nat.sub_add_cancel ht1).symm
        conv => lhs; rw [he]
        rfl
      rw [hpow]
      have heq1 : ratSq ((1 - (299 / 100) * u64) * f64ValRat sc) * S2 =
          ratSq (1 - (299 / 100) * u64) * (ratSq (f64ValRat sc) * S2) := by unfold ratSq; ac_rfl
      have heq2 : (1 + (2 / 100) * u64) * ratSq ((1 - (299 / 100) * u64) *
            ratPow (1 - (299 / 100) * u64) (t - 1) * P.gWeight gF) =
          ratSq (1 - (299 / 100) * u64) * ((1 + (2 / 100) * u64) *
            ratSq (ratPow (1 - (299 / 100) * u64) (t - 1) * P.gWeight gF)) := by
        unfold ratSq; ac_rfl
      rw [heq1] at hm1; rw [heq2]; exact r_tr hm1 hm2
  have hpowLe1 : ∀ k,
      0 ≤ ratPow (1 - (299 / 100) * u64) k ∧ ratPow (1 - (299 / 100) * u64) k ≤ 1 := by
    intro k; induction k with
    | zero => unfold ratPow; exact ⟨by decide, by decide⟩
    | succ k ih =>
      unfold ratPow
      refine ⟨r_mn h299NN ih.1, ?_⟩
      have hm := rat_mul_le_mul_nn h299NN ih.1
        (r_sub_le_self (r_mn (r_qnn 299 100 rfl) r_u64_nn)) ih.2
      rwa [Rat.one_mul] at hm
  have hsc'Sq30 : ratSq (f64ValRat sc') * S2 ≤ (1 + 30 * u64) * ratSq (P.gWeight gF) := by
    have h1 : ratSq (ratPow (1 - (299 / 100) * u64) t * P.gWeight gF) ≤ ratSq (P.gWeight gF) :=
      rat_sq_le_sq_of_abs_le (by
        rw [r_abs_nn (r_mn (hpowLe1 t).1 (Rat.le_of_lt hgwPos)), r_abs_nn (Rat.le_of_lt hgwPos)]
        have hm := r_mr (hpowLe1 t).2 (Rat.le_of_lt hgwPos); rwa [Rat.one_mul] at hm)
    have h2 := r_ml h1 (r_an (by decide : (0 : Rat) ≤ 1) (r_mn (r_qnn 2 100 rfl) r_u64_nn))
    have h3 := r_mr (r_al (c := 1) (r_mr (r_qle_n 2 100 30 rfl) r_u64_nn))
      (ratSq_nonneg (P.gWeight gF))
    exact r_tr hsc'Shrink (r_tr h2 h3)
  refine ⟨hpAbs1000, hdn.1, hsc'250L, hsc'250H, hsc'SqLo, hsc'Sq30, hsc'Shrink, fun ht5 => ?_⟩
  subst ht5
  have h2 := r_mr t2_sgl_shrink5_fac (ratSq_nonneg (P.gWeight gF))
  have heq1 : (1 + (2 / 100) * u64) * ratSq (ratPow (1 - (299 / 100) * u64) 5 * P.gWeight gF) =
      (1 + (2 / 100) * u64) * ratSq (ratPow (1 - (299 / 100) * u64) 5) * ratSq (P.gWeight gF) := by
    unfold ratSq; ac_rfl
  have heq2 : ratSq ((1 - (149 / 10) * u64) * P.gWeight gF) =
      ratSq (1 - (149 / 10) * u64) * ratSq (P.gWeight gF) := by unfold ratSq; ac_rfl
  rw [heq1] at hsc'Shrink; rw [heq2]; exact r_tr hsc'Shrink h2

private theorem r_sq_add_le (a b : Rat) : ratSq (a + b) ≤ 2 * ratSq a + 2 * ratSq b := by
  have h0 := ratSq_nonneg (a - b)
  have h2m : ∀ x : Rat, 2 * x = x + x := fun x => by
    rw [← r_nadd 1 1 2 rfl, Rat.add_mul, Rat.one_mul]
  have heq : 2 * ratSq a + 2 * ratSq b = ratSq (a + b) + ratSq (a - b) := by
    unfold ratSq
    rw [Rat.add_mul a b, Rat.mul_add a, Rat.mul_add b, r_sub_mul a b, r_mul_sub a, r_mul_sub b,
      Rat.sub_eq_add_neg, Rat.sub_eq_add_neg, Rat.sub_eq_add_neg, Rat.neg_add, Rat.neg_neg,
      show a * a + a * b + (b * a + b * b) + (a * a + -(a * b) + (-(b * a) + b * b)) =
        (a * a + a * a) + (b * b + b * b) + ((a * b + -(a * b)) + (b * a + -(b * a))) by ac_rfl,
      Rat.add_neg_cancel, Rat.add_neg_cancel, Rat.add_zero, Rat.add_zero, h2m, h2m]
  rw [heq]; exact r_le_add_r h0

private theorem t2_sgl_act_final_coord_kkt {P : UnifiedProb} (T2 : Tier2DualGapRegime P)
    (gF : Fin P.effNg) (hKind : P.gKind gF = .groupSgl) (hgwPos : 0 < P.gWeight gF)
    (hsPos : 0 < T2.sStar gF) {β u : RVec P.p} {θ : RVec P.n} {sc : BitVec 64} {sHat : Rat}
    (hscEq : f64ValRat sc = P.gWeight gF / sHat)
    (h130uLe2 : 1 + 30 * u64 ≤ 2)
    (hScSqUb : ratSq (f64ValRat sc) * rangeSum (P.g0 gF) (P.g1 gF) (fun c => ratSq (β c)) ≤
      (1 + 30 * u64) * ratSq (P.gWeight gF))
    (huErr : ∀ j : Fin P.p, P.g0 gF ≤ j.val → j.val < P.g1 gF →
      (u j - f64ValRat sc * β j).abs ≤ u64 * (f64ValRat sc * β j).abs + eta64)
    (j : Fin P.p) (hj0 : P.g0 gF ≤ j.val) (hj1 : j.val < P.g1 gF) :
    P.penCoord j (T2.βstar j) + T2.toBwen.conjCoord j (P.xtVec θ j - u j) -
      T2.βstar j * P.xtVec θ j ≤
      -((P.gWeight gF / sHat) * (T2.βstar j * β j)) +
      T2.C_coord_global * (normSq (vecSub β T2.βstar) + normSq (vecSub θ (P.res β))) +
      (2 / T2.R.ρMin) * ratSq ((P.gWeight gF / sHat) * β j -
        (P.gWeight gF / T2.sStar gF) * T2.βstar j) +
      (2 * u64 * T2.M_conj_t2 + T2.R.M_β * eta64) +
      (4 * ratSq (2 * T2.δ_w_v + 8 * u64 * (T2.M_w_v + T2.R.M_lam +
        T2.R.M_w * T2.R.M_β / T2.δ_sc) + 8 * eta64)) / T2.R.ρMin := by
  let S2 := rangeSum (P.g0 gF) (P.g1 gF) (fun c => ratSq (β c))
  have hgwLeMw : P.gWeight gF ≤ T2.R.M_w := T2.R.hgwHi gF
  have hgwNN : 0 ≤ P.gWeight gF := Rat.le_of_lt hgwPos
  have hδPos := T2.hsc.1; have hρMin := T2.R.hρMinPos
  have hMwv0 := (t2_pow2_bounds T2).2.2.2.2.2.2.1
  have hδwv0 := (t2_pow2_bounds T2).2.2.2.2.2.2.2.2.1
  have hMh10 := (t2_pow2_bounds T2).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hkkt := t2_coord_kkt_perturb T2 gF j hj0 hj1 β θ (u j)
  have hsplitEq : tier2KktSplit P T2.βstar T2.sStar gF j =
      (P.gWeight gF / T2.sStar gF) * T2.βstar j := by
    unfold tier2KktSplit; rw [hKind]; simp only [hgwPos, hsPos, ↓reduceIte]
  rw [hsplitEq] at hkkt
  have hbjSqLe : ratSq (β j) ≤ S2 := by
    dsimp only [S2]; unfold rangeSum
    have := finSum_ite_eq j (ratSq (β j))
    rw [← this]; exact finSum_le fun c => by
      split
      · rename_i hc; subst hc; simp only [hj0, hj1, and_self, ↓reduceIte]; exact Rat.le_refl
      · split; exact ratSq_nonneg _; exact Rat.le_refl
  have hscBjAbs : (f64ValRat sc * β j).abs ≤ 2 * P.gWeight gF := by
    have hsq : ratSq (f64ValRat sc * β j) ≤ 2 * ratSq (P.gWeight gF) := by
      rw [show ratSq (f64ValRat sc * β j) = ratSq (f64ValRat sc) * ratSq (β j) by
        unfold ratSq; ac_rfl]
      have hm := r_ml hbjSqLe (ratSq_nonneg (f64ValRat sc))
      have h2 := r_mr h130uLe2 (ratSq_nonneg (P.gWeight gF))
      exact r_tr hm (r_tr hScSqUb h2)
    have h4 : 2 * ratSq (P.gWeight gF) ≤ ratSq (2 * P.gWeight gF) := by
      have heq : ratSq (2 * P.gWeight gF) = 4 * ratSq (P.gWeight gF) := by
        unfold ratSq; rw [show 2 * P.gWeight gF * (2 * P.gWeight gF) =
          (2 * 2) * (P.gWeight gF * P.gWeight gF) by ac_rfl, r_nmul 2 2 4 rfl]
      rw [heq]; exact r_mr (r_nle 2 4 rfl) (ratSq_nonneg _)
    exact rat_le_of_sq_le (rat_abs_nonneg _) (r_mn (by decide) hgwNN) (by
      rw [rat_abs_sq]; exact r_tr hsq h4)
  have huErrJ := huErr j hj0 hj1
  have hMwLeMu : 2 * P.gWeight gF ≤ T2.M_u := by
    unfold Tier2DualGapRegime.M_u
    have hinner : P.gWeight gF ≤ (P.p : Rat) * T2.R.M_w * T2.R.M_β + T2.R.M_w +
        T2.boxReg.M_dual_v + 1 :=
      r_tr hgwLeMw (r_tr (r_le_add_l (r_mn (r_mn Rat.natCast_nonneg T2.R.hMw) T2.R.hMβ))
        (r_tr (r_le_add_r T2.boxReg.M_dual_v_nonneg) (r_le_add_r (by decide))))
    exact r_ml hinner (by decide)
  have hMuLeMwv : T2.M_u ≤ T2.M_w_v := by
    unfold Tier2DualGapRegime.M_w_v
    exact r_tr (r_le_add_l T2.boxReg.M_dual_v_nonneg) (r_le_add_r (by decide))
  have huDiffLe : (u j - (P.gWeight gF / sHat) * β j).abs ≤ 2 * u64 * T2.M_w_v + eta64 := by
    rw [← hscEq]
    have hm := r_ml (r_tr hscBjAbs (r_tr hMwLeMu hMuLeMwv)) r_u64_nn
    have h2 := r_mr (r_nle 1 2 rfl) (r_mn r_u64_nn hMwv0)
    rw [Rat.one_mul, ← Rat.mul_assoc 2] at h2
    exact r_tr huErrJ (r_ar (r_tr hm h2))
  have hlinErr : -(u j * T2.βstar j) ≤ -((P.gWeight gF / sHat) * (T2.βstar j * β j)) +
      (2 * u64 * T2.M_conj_t2 + T2.R.M_β * eta64) := by
    have hβsAbs : (T2.βstar j).abs ≤ T2.R.M_β := (t2_pen_coord_bd T2 T2.hsc.2.1 j).1
    have h1 : -(u j - (P.gWeight gF / sHat) * β j) * T2.βstar j ≤
        (u j - (P.gWeight gF / sHat) * β j).abs * (T2.βstar j).abs := by
      have hle := (rat_abs_le_iff.mp (Rat.le_refl :
        (-(u j - (P.gWeight gF / sHat) * β j) * T2.βstar j).abs ≤ _)).2
      rw [rat_abs_mul, rat_abs_neg] at hle; exact hle
    have h2 := rat_mul_le_mul_nn (rat_abs_nonneg _) (rat_abs_nonneg _) huDiffLe hβsAbs
    have hMβMwv : T2.R.M_β * T2.M_w_v ≤ T2.M_conj_t2 := by
      unfold Tier2DualGapRegime.M_conj_t2
      have hp1 : (1 : Rat) ≤ (P.p : Rat) := Rat.natCast_le_natCast.mpr P.hp.1
      have hinner : T2.R.M_β * T2.M_w_v ≤ T2.R.M_β * (T2.M_w_v + T2.R.M_lam) +
          T2.R.M_ρ * ratSq T2.R.M_β + T2.M_h1 :=
        r_tr (r_ml (r_le_add_r T2.R.hMlam) T2.R.hMβ)
          (r_tr (r_le_add_r (r_mn T2.R.hMρ (ratSq_nonneg T2.R.M_β))) (r_le_add_r hMh10))
      have hm := r_mr hp1 (r_tr (r_mn T2.R.hMβ hMwv0) hinner); rw [Rat.one_mul] at hm
      exact r_tr hinner (r_tr hm (r_le_add_r (by decide)))
    have h3 := r_ml hMβMwv (r_mn (by decide : (0 : Rat) ≤ 2) r_u64_nn)
    have hprod : (2 * u64 * T2.M_w_v + eta64) * T2.R.M_β ≤
        2 * u64 * T2.M_conj_t2 + T2.R.M_β * eta64 := by
      rw [Rat.add_mul, show 2 * u64 * T2.M_w_v * T2.R.M_β = 2 * u64 * (T2.R.M_β * T2.M_w_v)
        by ac_rfl, Rat.mul_comm eta64 T2.R.M_β]
      exact r_ar h3
    have hsplit : -(u j * T2.βstar j) = -((P.gWeight gF / sHat) * (T2.βstar j * β j)) +
        -(u j - (P.gWeight gF / sHat) * β j) * T2.βstar j := by
      rw [Rat.neg_mul, r_sub_mul, Rat.sub_eq_add_neg, Rat.neg_add, Rat.neg_neg,
        show -(P.gWeight gF / sHat * (T2.βstar j * β j)) +
            (-(u j * T2.βstar j) + P.gWeight gF / sHat * β j * T2.βstar j) =
          -(u j * T2.βstar j) + (-(P.gWeight gF / sHat * (T2.βstar j * β j)) +
            P.gWeight gF / sHat * (T2.βstar j * β j)) by ac_rfl,
        Rat.neg_add_cancel, Rat.add_zero]
    rw [hsplit]; exact r_al (r_tr h1 (r_tr h2 hprod))
  have hqSplit : ratSq (u j - (P.gWeight gF / T2.sStar gF) * T2.βstar j) / T2.R.ρMin ≤
      (2 / T2.R.ρMin) * ratSq ((P.gWeight gF / sHat) * β j -
        (P.gWeight gF / T2.sStar gF) * T2.βstar j) +
      (4 * ratSq (2 * T2.δ_w_v + 8 * u64 * (T2.M_w_v + T2.R.M_lam +
        T2.R.M_w * T2.R.M_β / T2.δ_sc) + 8 * eta64)) / T2.R.ρMin := by
    have h2 : ratSq (u j - (P.gWeight gF / T2.sStar gF) * T2.βstar j) ≤
        2 * ratSq ((P.gWeight gF / sHat) * β j - (P.gWeight gF / T2.sStar gF) * T2.βstar j) +
        2 * ratSq (u j - (P.gWeight gF / sHat) * β j) := by
      have h := r_sq_add_le
        ((P.gWeight gF / sHat) * β j - (P.gWeight gF / T2.sStar gF) * T2.βstar j)
        (u j - (P.gWeight gF / sHat) * β j)
      rwa [show ((P.gWeight gF / sHat) * β j - (P.gWeight gF / T2.sStar gF) * T2.βstar j) +
          (u j - (P.gWeight gF / sHat) * β j) =
        u j - (P.gWeight gF / T2.sStar gF) * T2.βstar j by
        rw [Rat.sub_eq_add_neg, Rat.sub_eq_add_neg, Rat.sub_eq_add_neg,
          show P.gWeight gF / sHat * β j + -(P.gWeight gF / T2.sStar gF * T2.βstar j) +
              (u j + -(P.gWeight gF / sHat * β j)) =
            u j + -(P.gWeight gF / T2.sStar gF * T2.βstar j) +
              (P.gWeight gF / sHat * β j + -(P.gWeight gF / sHat * β j)) by ac_rfl,
          Rat.add_neg_cancel, Rat.add_zero]] at h
    have hbigNN : 0 ≤ 2 * T2.δ_w_v + 8 * u64 * (T2.M_w_v + T2.R.M_lam +
        T2.R.M_w * T2.R.M_β / T2.δ_sc) + 8 * eta64 :=
      r_an (r_an (r_mn (by decide) hδwv0)
        (r_mn (r_mn (by decide) r_u64_nn)
          (r_an (r_an hMwv0 T2.R.hMlam) (rat_div_nonneg (r_mn T2.R.hMw T2.R.hMβ) hδPos))))
        (r_mn (by decide) r_eta_nn)
    have hsqDiff : ratSq (u j - (P.gWeight gF / sHat) * β j) ≤
        ratSq (2 * T2.δ_w_v + 8 * u64 * (T2.M_w_v + T2.R.M_lam +
          T2.R.M_w * T2.R.M_β / T2.δ_sc) + 8 * eta64) := by
      have hle : 2 * u64 * T2.M_w_v + eta64 ≤
          2 * T2.δ_w_v + 8 * u64 * (T2.M_w_v + T2.R.M_lam + T2.R.M_w * T2.R.M_β / T2.δ_sc) +
            8 * eta64 := by
        have hdm := rat_div_nonneg (r_mn T2.R.hMw T2.R.hMβ) hδPos
        have ha : 2 * u64 * T2.M_w_v ≤ 8 * u64 * (T2.M_w_v + T2.R.M_lam +
            T2.R.M_w * T2.R.M_β / T2.δ_sc) :=
          rat_mul_le_mul_nn (r_mn (by decide) r_u64_nn) hMwv0
            (r_mr (r_nle 2 8 rfl) r_u64_nn) (r_tr (r_le_add_r T2.R.hMlam) (r_le_add_r hdm))
        have hb : eta64 ≤ 8 * eta64 := by
          have h := r_mr (r_nle 1 8 rfl) r_eta_nn; rwa [Rat.one_mul] at h
        exact r_add_le (r_tr ha (r_le_add_l (r_mn (by decide) hδwv0))) hb
      exact rat_sq_le_sq_of_abs_le (by rw [r_abs_nn hbigNN]; exact r_tr huDiffLe hle)
    have h4sq : 2 * ratSq (u j - (P.gWeight gF / sHat) * β j) ≤
        4 * ratSq (2 * T2.δ_w_v + 8 * u64 * (T2.M_w_v + T2.R.M_lam +
          T2.R.M_w * T2.R.M_β / T2.δ_sc) + 8 * eta64) :=
      rat_mul_le_mul_nn (by decide) (ratSq_nonneg _) (r_nle 2 4 rfl) hsqDiff
    have hdiv := rat_div_le_div_of_nonneg_right (r_tr h2 (r_al h4sq)) hρMin
    rwa [Rat.div_def (_ + _), Rat.add_mul, ← Rat.div_def (2 * _), ← Rat.div_def (4 * _),
      show 2 * ratSq ((P.gWeight gF / sHat) * β j - (P.gWeight gF / T2.sStar gF) * T2.βstar j) /
          T2.R.ρMin =
        (2 / T2.R.ρMin) * ratSq ((P.gWeight gF / sHat) * β j -
          (P.gWeight gF / T2.sStar gF) * T2.βstar j) by
        rw [Rat.div_def (2 * _), Rat.div_def 2]; ac_rfl] at hdiv
  have hcomb := r_add_le (r_ar (c := T2.C_coord_global * (normSq (vecSub β T2.βstar) +
    normSq (vecSub θ (P.res β)))) hlinErr) hqSplit
  rw [show -((P.gWeight gF / sHat) * (T2.βstar j * β j)) +
        (2 * u64 * T2.M_conj_t2 + T2.R.M_β * eta64) +
        T2.C_coord_global * (normSq (vecSub β T2.βstar) + normSq (vecSub θ (P.res β))) +
        ((2 / T2.R.ρMin) * ratSq ((P.gWeight gF / sHat) * β j -
          (P.gWeight gF / T2.sStar gF) * T2.βstar j) +
        4 * ratSq (2 * T2.δ_w_v + 8 * u64 * (T2.M_w_v + T2.R.M_lam +
          T2.R.M_w * T2.R.M_β / T2.δ_sc) + 8 * eta64) / T2.R.ρMin) =
      -((P.gWeight gF / sHat) * (T2.βstar j * β j)) +
        T2.C_coord_global * (normSq (vecSub β T2.βstar) + normSq (vecSub θ (P.res β))) +
        (2 / T2.R.ρMin) * ratSq ((P.gWeight gF / sHat) * β j -
          (P.gWeight gF / T2.sStar gF) * T2.βstar j) +
        (2 * u64 * T2.M_conj_t2 + T2.R.M_β * eta64) +
        4 * ratSq (2 * T2.δ_w_v + 8 * u64 * (T2.M_w_v + T2.R.M_lam +
          T2.R.M_w * T2.R.M_β / T2.δ_sc) + 8 * eta64) / T2.R.ρMin by ac_rfl] at hcomb
  exact r_tr hkkt hcomb

private theorem t2_sgl_act_final_coeff_bounds {P : UnifiedProb} (T2 : Tier2DualGapRegime P)
    (gF : Fin P.effNg) (hgwPos : 0 < P.gWeight gF) (hsPos : 0 < T2.sStar gF)
    {sHat : Rat} (hsHatPos : 0 < sHat) (hsHatGeδ : T2.δ_sc / 2 ≤ sHat)
    (hratioLe3 : 1 + T2.sStar gF / sHat ≤ 3) :
    let pb1 : Rat := (P.p : Rat) * T2.R.M_β + 1
    let Δ : Rat := 1200 * u64 * ratSq pb1
    P.gWeight gF / (2 * sHat) +
      (2 / T2.R.ρMin) * (4 * ratSq (P.gWeight gF) / ratSq (T2.δ_sc / 2)) ≤ T2.C_blk_dual ∧
    (P.gWeight gF / (2 * sHat)) * Δ +
      (2 / T2.R.ρMin) * (4 * ratSq (P.gWeight gF) / ratSq (T2.δ_sc / 2)) *
        (Δ * (1 + T2.sStar gF / sHat)) ≤ T2.E_blk_dual_fp ∧
    (T2.δ_conj_t2 + 16 * u64 * T2.M_conj_t2 + 4 * eta64) +
      (2 * u64 * T2.M_conj_t2 + T2.R.M_β * eta64) +
      (4 * ratSq (2 * T2.δ_w_v + 8 * u64 * (T2.M_w_v + T2.R.M_lam +
        T2.R.M_w * T2.R.M_β / T2.δ_sc) + 8 * eta64)) / T2.R.ρMin ≤ T2.E_coord_dual_fp := by
  intro pb1 Δ
  have hgwLeMw : P.gWeight gF ≤ T2.R.M_w := T2.R.hgwHi gF
  have hgwNN : 0 ≤ P.gWeight gF := Rat.le_of_lt hgwPos
  have hsNN : 0 ≤ T2.sStar gF := Rat.le_of_lt hsPos
  have hδPos := T2.hsc.1; have hρMin := T2.R.hρMinPos
  have hMwv0 := (t2_pow2_bounds T2).2.2.2.2.2.2.1
  have hδwv0 := (t2_pow2_bounds T2).2.2.2.2.2.2.2.2.1
  have hMh10 := (t2_pow2_bounds T2).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hMconj0 := (t2_pow2_bounds T2).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hΔNN : 0 ≤ Δ := r_mn (r_mn (by decide) r_u64_nn) (ratSq_nonneg _)
  have hC1 : P.gWeight gF / (2 * sHat) ≤ T2.R.M_w / T2.δ_sc := by
    have h2sPos : 0 < 2 * sHat := r_mp (by decide) hsHatPos
    have h1 := rat_div_le_div_of_nonneg_right hgwLeMw h2sPos
    have hδLe2s : T2.δ_sc ≤ 2 * sHat := by
      have h := r_ml hsHatGeδ (by decide : (0 : Rat) ≤ 2)
      rwa [Rat.mul_comm 2 (T2.δ_sc / 2), Rat.div_def, Rat.mul_assoc,
        Rat.inv_mul_cancel _ (by decide : (2 : Rat) ≠ 0), Rat.mul_one] at h
    have h2 := r_ml (rat_one_div_le_one_div hδPos hδLe2s) T2.R.hMw
    rw [Rat.div_def 1 (2 * sHat), Rat.one_mul, ← Rat.div_def,
      Rat.div_def 1 T2.δ_sc, Rat.one_mul, ← Rat.div_def] at h2
    exact r_tr h1 h2
  have hδSqPos : 0 < ratSq T2.δ_sc := r_mp hδPos hδPos
  have hC2 : (2 / T2.R.ρMin) * (4 * ratSq (P.gWeight gF) / ratSq (T2.δ_sc / 2)) ≤
      (256 * ratSq T2.R.M_w / ratSq T2.δ_sc) / T2.R.ρMin := by
    have hgwSq : ratSq (P.gWeight gF) ≤ ratSq T2.R.M_w :=
      rat_sq_le_sq_of_abs_le (by rw [r_abs_nn hgwNN, r_abs_nn T2.R.hMw]; exact hgwLeMw)
    have hδ2Ne : T2.δ_sc * T2.δ_sc ≠ 0 := Rat.ne_of_gt hδSqPos
    have heq : (2 / T2.R.ρMin) * (4 * ratSq (P.gWeight gF) / ratSq (T2.δ_sc / 2)) =
        (32 * ratSq (P.gWeight gF) / ratSq T2.δ_sc) / T2.R.ρMin := by
      unfold ratSq
      rw [Rat.div_def T2.δ_sc 2,
        show T2.δ_sc * 2⁻¹ * (T2.δ_sc * 2⁻¹) = (T2.δ_sc * T2.δ_sc) * (2⁻¹ * 2⁻¹) by ac_rfl,
        ← r_inv_mul (by decide : (2 : Rat) ≠ 0) (by decide : (2 : Rat) ≠ 0), r_nmul 2 2 4 rfl,
        Rat.div_def 2 T2.R.ρMin, Rat.div_def (4 * (P.gWeight gF * P.gWeight gF)),
        Rat.div_def (32 * (P.gWeight gF * P.gWeight gF)), Rat.div_def _ T2.R.ρMin,
        r_inv_mul hδ2Ne (by
          intro h; have h1 := congrArg (4 * ·) h
          rw [Rat.mul_inv_cancel _ (by decide : (4 : Rat) ≠ 0), Rat.mul_zero] at h1
          exact absurd h1 (by decide)),
        Rat.inv_inv,
        show 2 * T2.R.ρMin⁻¹ * (4 * (P.gWeight gF * P.gWeight gF) *
            ((T2.δ_sc * T2.δ_sc)⁻¹ * 4)) =
          ((2 * 4 * 4) * (P.gWeight gF * P.gWeight gF) * (T2.δ_sc * T2.δ_sc)⁻¹) *
            T2.R.ρMin⁻¹ by ac_rfl,
        r_nmul 2 4 8 rfl, r_nmul 8 4 32 rfl]
    rw [heq]
    have h32 : 32 * ratSq (P.gWeight gF) ≤ 256 * ratSq T2.R.M_w :=
      rat_mul_le_mul_nn (by decide) (ratSq_nonneg _) (r_nle 32 256 rfl) hgwSq
    exact rat_div_le_div_of_nonneg_right (rat_div_le_div_of_nonneg_right h32 hδSqPos) hρMin
  have hCblk : P.gWeight gF / (2 * sHat) +
      (2 / T2.R.ρMin) * (4 * ratSq (P.gWeight gF) / ratSq (T2.δ_sc / 2)) ≤ T2.C_blk_dual := by
    unfold Tier2DualGapRegime.C_blk_dual
    have h1 : 0 ≤ (P.p : Rat) * T2.R.M_w / 2 :=
      rat_div_nonneg (r_mn Rat.natCast_nonneg T2.R.hMw) (by decide)
    have h2 : 0 ≤ 4 * (P.p : Rat) * (P.p : Rat) * ratSq T2.R.M_w / T2.R.ρMin :=
      rat_div_nonneg (r_mn (r_mn (r_mn (by decide) Rat.natCast_nonneg) Rat.natCast_nonneg)
        (ratSq_nonneg _)) hρMin
    have heq : (4 * (P.p : Rat) * (P.p : Rat) * ratSq T2.R.M_w +
        256 * ratSq T2.R.M_w / ratSq T2.δ_sc) / T2.R.ρMin =
        4 * (P.p : Rat) * (P.p : Rat) * ratSq T2.R.M_w / T2.R.ρMin +
          (256 * ratSq T2.R.M_w / ratSq T2.δ_sc) / T2.R.ρMin := by
      rw [Rat.div_def, Rat.add_mul, ← Rat.div_def, ← Rat.div_def]
    rw [heq]
    exact r_add_le (r_tr hC1 (r_le_add_l h1)) (r_tr hC2 (r_le_add_l h2))
  have hEblk : (P.gWeight gF / (2 * sHat)) * Δ +
      (2 / T2.R.ρMin) * (4 * ratSq (P.gWeight gF) / ratSq (T2.δ_sc / 2)) *
        (Δ * (1 + T2.sStar gF / sHat)) ≤ T2.E_blk_dual_fp := by
    have hp1 : (1 : Rat) ≤ (P.p : Rat) := Rat.natCast_le_natCast.mpr P.hp.1
    have hpSq1 : (1 : Rat) ≤ (P.p : Rat) * (P.p : Rat) := by
      have hm := rat_mul_le_mul_nn (by decide : (0 : Rat) ≤ 1) (by decide : (0 : Rat) ≤ 1) hp1 hp1
      rwa [Rat.one_mul] at hm
    have ht1 : (P.gWeight gF / (2 * sHat)) * Δ ≤
        (4096 * (P.p : Rat) * (P.p : Rat) * u64 * T2.R.M_w * ratSq pb1) / T2.δ_sc := by
      have hm1 := r_mr hC1 hΔNN
      have hm2 := r_mr hpSq1 (r_mn r_u64_nn (r_mn T2.R.hMw (ratSq_nonneg pb1)))
      rw [Rat.one_mul] at hm2
      have hle : (T2.R.M_w / T2.δ_sc) * Δ = (1200 * u64 * T2.R.M_w * ratSq pb1) / T2.δ_sc := by
        dsimp only [Δ]; rw [Rat.div_def, Rat.div_def]; ac_rfl
      have h4096 : 1200 * u64 * T2.R.M_w * ratSq pb1 ≤
          4096 * (P.p : Rat) * (P.p : Rat) * u64 * T2.R.M_w * ratSq pb1 := by
        have h := rat_mul_le_mul_nn (by decide)
          (r_mn r_u64_nn (r_mn T2.R.hMw (ratSq_nonneg pb1))) (r_nle 1200 4096 rfl) hm2
        rw [show 1200 * (u64 * (T2.R.M_w * ratSq pb1)) =
              1200 * u64 * T2.R.M_w * ratSq pb1 by ac_rfl,
          show 4096 * ((P.p : Rat) * (P.p : Rat) * (u64 * (T2.R.M_w * ratSq pb1))) =
            4096 * (P.p : Rat) * (P.p : Rat) * u64 * T2.R.M_w * ratSq pb1 by ac_rfl] at h
        exact h
      exact r_tr hm1 (hle ▸ rat_div_le_div_of_nonneg_right h4096 hδPos)
    have ht2 : (2 / T2.R.ρMin) * (4 * ratSq (P.gWeight gF) / ratSq (T2.δ_sc / 2)) *
        (Δ * (1 + T2.sStar gF / sHat)) ≤
        (2097152 * u64 * ratSq T2.R.M_w * ratSq pb1) / (T2.R.ρMin * ratSq T2.δ_sc) := by
      have h1 := r_ml hratioLe3 hΔNN
      have hδ2Pos : 0 < T2.δ_sc / 2 := rat_div_pos hδPos (by decide)
      have h2 := rat_mul_le_mul_nn
        (r_mn (rat_div_nonneg (by decide) hρMin)
          (rat_div_nonneg (r_mn (by decide) (ratSq_nonneg _)) (r_mp hδ2Pos hδ2Pos)))
        (r_mn hΔNN (r_an (by decide) (rat_div_nonneg hsNN hsHatPos))) hC2 h1
      have hdenPos : 0 < T2.R.ρMin * ratSq T2.δ_sc := r_mp hρMin hδSqPos
      have heq : (256 * ratSq T2.R.M_w / ratSq T2.δ_sc) / T2.R.ρMin * (Δ * 3) =
          (921600 * u64 * ratSq T2.R.M_w * ratSq pb1) / (T2.R.ρMin * ratSq T2.δ_sc) := by
        dsimp only [Δ]
        rw [Rat.div_def (256 * ratSq T2.R.M_w), Rat.div_def _ T2.R.ρMin,
          Rat.div_def (921600 * u64 * ratSq T2.R.M_w * ratSq pb1),
          r_inv_mul (Rat.ne_of_gt hρMin) (Rat.ne_of_gt hδSqPos),
          show 256 * ratSq T2.R.M_w * (ratSq T2.δ_sc)⁻¹ * T2.R.ρMin⁻¹ *
              (1200 * u64 * ratSq pb1 * 3) =
            ((256 * 1200 * 3) * u64 * ratSq T2.R.M_w * ratSq pb1) *
              (T2.R.ρMin⁻¹ * (ratSq T2.δ_sc)⁻¹) by ac_rfl,
          r_nmul 256 1200 307200 rfl, r_nmul 307200 3 921600 rfl]
      have h921 : 921600 * u64 * ratSq T2.R.M_w * ratSq pb1 ≤
          2097152 * u64 * ratSq T2.R.M_w * ratSq pb1 := by
        have h := r_mr (r_nle 921600 2097152 rfl)
          (r_mn r_u64_nn (r_mn (ratSq_nonneg T2.R.M_w) (ratSq_nonneg pb1)))
        rwa [show 921600 * (u64 * (ratSq T2.R.M_w * ratSq pb1)) =
            921600 * u64 * ratSq T2.R.M_w * ratSq pb1 by ac_rfl,
          show 2097152 * (u64 * (ratSq T2.R.M_w * ratSq pb1)) =
            2097152 * u64 * ratSq T2.R.M_w * ratSq pb1 by ac_rfl] at h
      rw [heq] at h2
      exact r_tr h2 (rat_div_le_div_of_nonneg_right h921 hdenPos)
    unfold Tier2DualGapRegime.E_blk_dual_fp
    have hwMinPos := T2.R.hwMinPos
    have hp1NN : 0 ≤ (P.p : Rat) + 1 := r_an Rat.natCast_nonneg (by decide)
    have hn1 : 0 ≤ 64 * ((P.p : Rat) + 1) * u64 * (T2.M_h1 + T2.M_conj_t2 + 1) :=
      r_mn (r_mn (r_mn (by decide) hp1NN) r_u64_nn) (r_an (r_an hMh10 hMconj0) (by decide))
    have hn2 : 0 ≤ (64 * (P.p : Rat) * u64 * ratSq T2.R.M_w * ratSq pb1) / T2.R.ρMin :=
      rat_div_nonneg (r_mn (r_mn (r_mn (r_mn (by decide) Rat.natCast_nonneg) r_u64_nn)
        (ratSq_nonneg _)) (ratSq_nonneg _)) hρMin
    have hn3 : 0 ≤ (65536 * ((P.p : Rat) + 1) * (ratSq T2.R.M_w + T2.R.M_w + T2.R.M_β + 1) *
        eta64) / (T2.R.wMin * T2.R.ρMin * ratSq T2.δ_sc) :=
      rat_div_nonneg (r_mn (r_mn (r_mn (by decide) hp1NN)
        (r_an (r_an (r_an (ratSq_nonneg T2.R.M_w) T2.R.hMw) T2.R.hMβ) (by decide))) r_eta_nn)
        (r_mp (r_mp hwMinPos hρMin) hδSqPos)
    have hn4 : 0 ≤ (65536 * ((P.p : Rat) + 1) * (T2.R.M_w + T2.R.M_β + 1) * eta64) /
        (T2.R.wMin * T2.R.ρMin) :=
      rat_div_nonneg (r_mn (r_mn (r_mn (by decide) hp1NN)
        (r_an (r_an T2.R.hMw T2.R.hMβ) (by decide))) r_eta_nn) (r_mp hwMinPos hρMin)
    dsimp only [pb1] at ht1 ht2 hn2 ⊢
    have hmid := r_add_le (r_tr ht1 (r_le_add_l hn1)) (r_tr ht2 (r_le_add_l hn2))
    have hfin := r_tr hmid (r_tr (r_le_add_r hn3) (r_le_add_r hn4))
    rwa [← Rat.add_assoc (64 * ((P.p : Rat) + 1) * u64 * (T2.M_h1 + T2.M_conj_t2 + 1) + _)] at hfin
  have hEcoord : (T2.δ_conj_t2 + 16 * u64 * T2.M_conj_t2 + 4 * eta64) +
      (2 * u64 * T2.M_conj_t2 + T2.R.M_β * eta64) +
      (4 * ratSq (2 * T2.δ_w_v + 8 * u64 * (T2.M_w_v + T2.R.M_lam +
        T2.R.M_w * T2.R.M_β / T2.δ_sc) + 8 * eta64)) / T2.R.ρMin ≤ T2.E_coord_dual_fp := by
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
    have h2 : 16 * u64 * T2.M_conj_t2 + 2 * u64 * T2.M_conj_t2 ≤ 32 * u64 * T2.M_conj_t2 := by
      rw [show 16 * u64 * T2.M_conj_t2 + 2 * u64 * T2.M_conj_t2 =
        (16 + 2) * (u64 * T2.M_conj_t2) by rw [Rat.add_mul, Rat.mul_assoc 16, Rat.mul_assoc 2],
        r_nadd 16 2 18 rfl, Rat.mul_assoc 32]
      exact r_mr (r_nle 18 32 rfl) (r_mn r_u64_nn hMconj0)
    have h3 : 4 * eta64 + T2.R.M_β * eta64 ≤ 64 * (T2.R.M_w + T2.R.M_β + 1) * eta64 := by
      have hA : 4 * eta64 ≤ 4 * (T2.R.M_w + T2.R.M_β + 1) * eta64 :=
        r_mr (by
          have h := r_ml (r_le_add_l (r_an T2.R.hMw T2.R.hMβ) : (1 : Rat) ≤ T2.R.M_w + T2.R.M_β + 1)
            (by decide : (0 : Rat) ≤ 4)
          rwa [Rat.mul_one] at h) r_eta_nn
      have hB : T2.R.M_β * eta64 ≤ (T2.R.M_w + T2.R.M_β + 1) * eta64 :=
        r_mr (r_tr (r_le_add_l T2.R.hMw) (r_le_add_r (by decide))) r_eta_nn
      have hsum := r_add_le hA hB
      let mwb := (T2.R.M_w + T2.R.M_β + 1) * eta64
      have hsum' : 4 * eta64 + T2.R.M_β * eta64 ≤ 5 * mwb := by
        have h5 : 4 * (T2.R.M_w + T2.R.M_β + 1) * eta64 + (T2.R.M_w + T2.R.M_β + 1) * eta64 =
            5 * mwb := by
          dsimp only [mwb]
          rw [show 4 * (T2.R.M_w + T2.R.M_β + 1) * eta64 + (T2.R.M_w + T2.R.M_β + 1) * eta64 =
              (4 + 1) * ((T2.R.M_w + T2.R.M_β + 1) * eta64) by
            rw [Rat.add_mul 4 1, Rat.one_mul, Rat.mul_assoc 4], r_nadd 4 1 5 rfl]
        exact h5 ▸ hsum
      rw [Rat.mul_assoc 64]
      exact r_tr hsum' (r_mr (r_nle 5 64 rfl)
        (r_mn (r_an (r_an T2.R.hMw T2.R.hMβ) (by decide)) r_eta_nn))
    have hcomb := r_add_le (r_add_le (r_add_le h1 h2) (Rat.le_refl (a :=
      (4 * ratSq (2 * T2.δ_w_v + 8 * u64 * (T2.M_w_v + T2.R.M_lam +
        T2.R.M_w * T2.R.M_β / T2.δ_sc) + 8 * eta64)) / T2.R.ρMin))) h3
    rwa [show T2.δ_conj_t2 + (16 * u64 * T2.M_conj_t2 + 2 * u64 * T2.M_conj_t2) +
          (4 * ratSq (2 * T2.δ_w_v + 8 * u64 * (T2.M_w_v + T2.R.M_lam +
            T2.R.M_w * T2.R.M_β / T2.δ_sc) + 8 * eta64)) / T2.R.ρMin +
          (4 * eta64 + T2.R.M_β * eta64) =
        (T2.δ_conj_t2 + 16 * u64 * T2.M_conj_t2 + 4 * eta64) +
          (2 * u64 * T2.M_conj_t2 + T2.R.M_β * eta64) +
          (4 * ratSq (2 * T2.δ_w_v + 8 * u64 * (T2.M_w_v + T2.R.M_lam +
            T2.R.M_w * T2.R.M_β / T2.δ_sc) + 8 * eta64)) / T2.R.ρMin by ac_rfl] at hcomb
  exact ⟨hCblk, hEblk, hEcoord⟩

/-- **Final Active `GROUP_SGL` Dual-Gap Bound (`<= std3`):**
Combines `tier2_sgl_active_cancel_approx`, `tier2_sgl_unit_dir_lipschitz_approx`, and
`t2_coord_kkt_perturb` at `sHat := P.gWeight gF / f64ValRat sc`! -/
public theorem t2_sgl_act_final_gap {P : UnifiedProb} (T2 : Tier2DualGapRegime P)
    (gF : Fin P.effNg) (hKind : P.gKind gF = .groupSgl) (hgwPos : 0 < P.gWeight gF)
    (hsPos : 0 < T2.sStar gF) {β : RVec P.p} {θ : RVec P.n} (hBox : P.BoxFeas β)
    (hβNear : normSq (vecSub β T2.βstar) ≤
      min (ratSq (T2.δ_sc / 2)) (ratSq (T2.δ_sc / (4 * T2.L_ident))))
    {sc : BitVec 64} (hscPos : 0 < f64ValRat sc)
    (hScSqLo : (1 - 600 * u64) * ratSq (P.gWeight gF) ≤
      ratSq (f64ValRat sc) * rangeSum (P.g0 gF) (P.g1 gF) (fun c => ratSq (β c)))
    (hScSqUb : ratSq (f64ValRat sc) * rangeSum (P.g0 gF) (P.g1 gF) (fun c => ratSq (β c)) ≤
      (1 + 30 * u64) * ratSq (P.gWeight gF))
    {u : RVec P.p}
    (huErr : ∀ j : Fin P.p, P.g0 gF ≤ j.val → j.val < P.g1 gF →
      (u j - f64ValRat sc * β j).abs ≤ u64 * (f64ValRat sc * β j).abs + eta64)
    {h2Val : Rat}
    (h2Ub : h2Val ≤ rangeSum (P.g0 gF) (P.g1 gF) (fun j =>
      T2.toBwen.conjCoord j (P.xtVec θ j - u j)) +
      ((P.g1 gF - P.g0 gF : Nat) : Rat) * (T2.δ_conj_t2 + 16 * u64 * T2.M_conj_t2 + 4 * eta64)) :
    P.blockPen gF T2.βstar (T2.sStar gF) + h2Val -
        rangeSum (P.g0 gF) (P.g1 gF) (fun j => T2.βstar j * P.xtVec θ j) ≤
      T2.C_blk_dual * rangeSum (P.g0 gF) (P.g1 gF) (fun j => ratSq (β j - T2.βstar j)) +
      ((P.g1 gF - P.g0 gF : Nat) : Rat) *
        (T2.C_coord_global * (normSq (vecSub β T2.βstar) + normSq (vecSub θ (P.res β))) +
          T2.E_coord_dual_fp) +
      T2.E_blk_dual_fp := by
  let S2 := rangeSum (P.g0 gF) (P.g1 gF) (fun c => ratSq (β c))
  obtain ⟨hδLeS, hsEq, hS2ge, _, hS2ub, _⟩ :=
    t2_sgl_act_S2_bounds T2 gF hKind hgwPos hsPos hBox hβNear
  have hgwLeMw : P.gWeight gF ≤ T2.R.M_w := T2.R.hgwHi gF
  have hδPos := T2.hsc.1
  have hρMin := T2.R.hρMinPos
  have hgwNN : 0 ≤ P.gWeight gF := Rat.le_of_lt hgwPos
  have hsNN : 0 ≤ T2.sStar gF := Rat.le_of_lt hsPos
  have hδNN : 0 ≤ T2.δ_sc := Rat.le_of_lt hδPos
  let sHat : Rat := P.gWeight gF / f64ValRat sc
  have hsHatPos : 0 < sHat := rat_div_pos hgwPos hscPos
  have hsHatNN : 0 ≤ sHat := Rat.le_of_lt hsHatPos
  have hscNe : f64ValRat sc ≠ 0 := Rat.ne_of_gt hscPos
  have hgwNe : P.gWeight gF ≠ 0 := Rat.ne_of_gt hgwPos
  have hscEq : f64ValRat sc = P.gWeight gF / sHat := by
    dsimp only [sHat]
    rw [Rat.div_def (P.gWeight gF) (P.gWeight gF / f64ValRat sc),
      Rat.div_def (P.gWeight gF) (f64ValRat sc),
      r_inv_mul hgwNe (fun h => hscNe (by
        have h1 := congrArg (f64ValRat sc * ·) h
        rw [Rat.mul_inv_cancel _ hscNe, Rat.mul_zero] at h1
        exact absurd h1 (by decide))),
      Rat.inv_inv, ← Rat.mul_assoc, Rat.mul_inv_cancel _ hgwNe, Rat.one_mul]
  have hscSqPos : 0 < ratSq (f64ValRat sc) := r_mp hscPos hscPos
  have hscSqNe : ratSq (f64ValRat sc) ≠ 0 := Rat.ne_of_gt hscSqPos
  have hsHatSqBounds : (1 - 600 * u64) * ratSq sHat ≤ S2 ∧ S2 ≤ (1 + 30 * u64) * ratSq sHat := by
    have h1 := rat_div_le_div_of_nonneg_right hScSqLo hscSqPos
    have h2 := rat_div_le_div_of_nonneg_right hScSqUb hscSqPos
    have heq1 : ratSq (P.gWeight gF) / ratSq (f64ValRat sc) = ratSq sHat := by
      dsimp only [sHat]; unfold ratSq
      rw [Rat.div_def, Rat.div_def, r_inv_mul hscNe hscNe]; ac_rfl
    have heq2 : (ratSq (f64ValRat sc) * S2) / ratSq (f64ValRat sc) = S2 := by
      rw [Rat.mul_comm, Rat.mul_div_cancel hscSqNe]
    have heq3 : (1 - 600 * u64) * ratSq (P.gWeight gF) / ratSq (f64ValRat sc) =
        (1 - 600 * u64) * ratSq sHat := by
      rw [← heq1, Rat.div_def, Rat.div_def, Rat.mul_assoc]
    have heq4 : (1 + 30 * u64) * ratSq (P.gWeight gF) / ratSq (f64ValRat sc) =
        (1 + 30 * u64) * ratSq sHat := by
      rw [← heq1, Rat.div_def, Rat.div_def, Rat.mul_assoc]
    rw [heq3, heq2] at h1; rw [heq2, heq4] at h2; exact ⟨h1, h2⟩
  have h130uLe2 : 1 + 30 * u64 ≤ 2 := by
    have h := r_al (c := 1) (u64_c_le (by decide : (0 : Rat) ≤ 30)
      (by rw [Rat.mul_one]; exact r_nle 30 100000 rfl))
    rwa [r_nadd 1 1 2 rfl] at h
  have hsHatGeHalf : T2.sStar gF / 2 ≤ sHat := by
    have h1 : ratSq (T2.sStar gF / 2) ≤ ratSq sHat := by
      have h916 : ratSq ((3 / 4) * T2.sStar gF) = (9 / 16) * ratSq (T2.sStar gF) := by
        unfold ratSq
        rw [show (3 : Rat) / 4 * T2.sStar gF * ((3 / 4) * T2.sStar gF) =
            ((3 / 4) * (3 / 4)) * (T2.sStar gF * T2.sStar gF) by ac_rfl,
          r_div_mul_div (by decide : (4 : Rat) ≠ 0) (by decide : (4 : Rat) ≠ 0),
          r_nmul 3 3 9 rfl, r_nmul 4 4 16 rfl]
      have h14 : ratSq (T2.sStar gF / 2) = (1 / 4) * ratSq (T2.sStar gF) := by
        unfold ratSq
        rw [Rat.div_def (T2.sStar gF) 2,
          show T2.sStar gF * 2⁻¹ * (T2.sStar gF * 2⁻¹) =
            (2⁻¹ * 2⁻¹) * (T2.sStar gF * T2.sStar gF) by ac_rfl,
          ← r_inv_mul (by decide : (2 : Rat) ≠ 0) (by decide : (2 : Rat) ≠ 0), r_nmul 2 2 4 rfl,
          Rat.div_def 1 4, Rat.one_mul]
      have hfac : (1 + 30 * u64) * (1 / 4) ≤ 9 / 16 := by
        have h := r_mr h130uLe2 (r_qnn 1 4 rfl)
        rw [Rat.mul_comm 2, r_qmul_n_q 1 4 2 2 rfl] at h
        exact r_tr h (r_qle 2 4 9 16 rfl)
      have hm := r_mr hfac (ratSq_nonneg (T2.sStar gF))
      rw [Rat.mul_assoc, ← h14, ← h916] at hm
      have hle : (1 + 30 * u64) * ratSq (T2.sStar gF / 2) ≤ (1 + 30 * u64) * ratSq sHat :=
        r_tr hm (r_tr hS2ge hsHatSqBounds.2)
      have hpos : 0 < 1 + 30 * u64 := r_lt_le (by decide : (0 : Rat) < 1)
        (r_le_add_r (r_mn (by decide) r_u64_nn))
      by_cases hgt : ratSq sHat < ratSq (T2.sStar gF / 2)
      · exfalso
        have hmp := r_mp hpos (r_sub_pos hgt); rw [r_mul_sub] at hmp
        have hsub0 : (1 + 30 * u64) * ratSq (T2.sStar gF / 2) -
            (1 + 30 * u64) * ratSq sHat ≤ 0 := by
          have h := r_sub_le hle (Rat.le_refl (a := (1 + 30 * u64) * ratSq sHat))
          rwa [Rat.sub_self] at h
        exact Rat.not_le.mpr hmp hsub0
      · exact Rat.not_lt.mp hgt
    exact rat_le_of_sq_le (rat_div_nonneg hsNN (by decide)) hsHatNN h1
  have hsHatGeδ : T2.δ_sc / 2 ≤ sHat :=
    r_tr (rat_div_le_div_of_nonneg_right hδLeS (by decide)) hsHatGeHalf
  have hratioLe3 : 1 + T2.sStar gF / sHat ≤ 3 := by
    have h1 : T2.sStar gF / sHat ≤ 2 := by
      rw [rat_div_le_iff hsHatPos]
      have h2 := r_ml hsHatGeHalf (by decide : (0 : Rat) ≤ 2)
      rw [Rat.mul_comm 2 (T2.sStar gF / 2), Rat.div_def, Rat.mul_assoc,
        Rat.inv_mul_cancel _ (by decide : (2 : Rat) ≠ 0), Rat.mul_one] at h2
      exact h2
    have h2 := r_al (c := 1) h1; rwa [r_nadd 1 2 3 rfl] at h2
  let pb1 : Rat := (P.p : Rat) * T2.R.M_β + 1
  have hpb1NN : 0 ≤ pb1 := r_an (r_mn Rat.natCast_nonneg T2.R.hMβ) (by decide)
  let Δ : Rat := 1200 * u64 * ratSq pb1
  have hΔNN : 0 ≤ Δ := r_mn (r_mn (by decide) r_u64_nn) (ratSq_nonneg _)
  have hΔBd : (ratSq sHat - S2).abs ≤ Δ := by
    have hS2pb1 : S2 ≤ ratSq pb1 := by
      have h1 : ratSq ((P.p : Rat) * T2.R.M_β) ≤ ratSq pb1 :=
        rat_sq_le_sq_of_abs_le (by
          rw [r_abs_nn (r_mn Rat.natCast_nonneg T2.R.hMβ), r_abs_nn hpb1NN]
          exact r_le_add_r (by decide))
      exact r_tr hS2ub h1
    have hsHatSq2 : ratSq sHat ≤ 2 * ratSq pb1 := by
      have h1 := r_mr (one_sub_u64_le_half (by decide) (r_nle 600 50000 rfl)) (ratSq_nonneg sHat)
      have h2 := r_ml (r_tr h1 (r_tr hsHatSqBounds.1 hS2pb1)) (by decide : (0 : Rat) ≤ 2)
      rwa [← Rat.mul_assoc 2, Rat.mul_comm 2, r_qmul_n 1 2 2 1 rfl, Rat.one_mul] at h2
    have hA : 600 * u64 * ratSq sHat ≤ Δ := by
      have hm := r_ml hsHatSq2 (r_mn (by decide : (0 : Rat) ≤ 600) r_u64_nn)
      rwa [show 600 * u64 * (2 * ratSq pb1) = 1200 * u64 * ratSq pb1 by
        rw [show 600 * u64 * (2 * ratSq pb1) = (600 * 2) * u64 * ratSq pb1 by ac_rfl,
          r_nmul 600 2 1200 rfl]] at hm
    have hB : 30 * u64 * ratSq sHat ≤ 600 * u64 * ratSq sHat := by
      have h := r_mr (r_nle 30 600 rfl) (r_mn r_u64_nn (ratSq_nonneg sHat))
      rwa [← Rat.mul_assoc 30, ← Rat.mul_assoc 600] at h
    rw [rat_abs_le_iff]
    refine ⟨?_, ?_⟩
    · have hlo := hsHatSqBounds.2
      rw [Rat.add_mul, Rat.one_mul] at hlo
      exact r_tr (Rat.neg_le_neg (r_tr hB hA)) (by
        have h' := r_al (c := ratSq sHat) (Rat.neg_le_neg hlo)
        rwa [Rat.neg_add, ← Rat.add_assoc, Rat.add_neg_cancel, Rat.zero_add,
          ← Rat.sub_eq_add_neg] at h')
    · have hlo := hsHatSqBounds.1
      rw [r_sub_mul, Rat.one_mul] at hlo
      have h1 : ratSq sHat - S2 ≤ 600 * u64 * ratSq sHat := by
        have h := r_al (c := ratSq sHat) (Rat.neg_le_neg hlo)
        rw [Rat.sub_eq_add_neg, Rat.neg_add, Rat.neg_neg, ← Rat.add_assoc, Rat.add_neg_cancel,
          Rat.zero_add, ← Rat.sub_eq_add_neg] at h
        exact h
      exact r_tr h1 hA
  have hCancel := tier2_sgl_active_cancel_approx (p := P.p) (g0 := P.g0 gF) (g1 := P.g1 gF)
    (β := β) (βstar := T2.βstar) hgwNN hsHatPos (rat_abs_le_iff.mp hΔBd).2 hsEq
  have hLip := tier2_sgl_unit_dir_lipschitz_approx (p := P.p) (g0 := P.g0 gF) (g1 := P.g1 gF)
    (β := β) (βstar := T2.βstar) (m := T2.δ_sc / 2) hgwNN
    (rat_div_pos hδPos (by decide)) hsHatGeδ
    (r_tr (rat_div_le_div_of_nonneg_right hδLeS (by decide))
      (by
        have h := r_mr (r_qle_n 1 2 1 rfl) hsNN; rw [Rat.one_mul, Rat.div_def 1 2, Rat.one_mul,
          Rat.mul_comm 2⁻¹, ← Rat.div_def] at h; exact h))
    hΔNN hΔBd hsEq
  have hCoord := t2_sgl_act_final_coord_kkt T2 gF hKind hgwPos hsPos (θ := θ)
    hscEq h130uLe2 hScSqUb huErr
  have hSum := rangeSum_le hCoord
  have hbpEq : P.blockPen gF T2.βstar (T2.sStar gF) =
      rangeSum (P.g0 gF) (P.g1 gF) (fun j => P.penCoord j (T2.βstar j)) +
        P.gWeight gF * T2.sStar gF := by
    unfold UnifiedProb.blockPen; rw [hKind]
  have hLhsEq : rangeSum (P.g0 gF) (P.g1 gF)
      (fun j => P.penCoord j (T2.βstar j) + T2.toBwen.conjCoord j (P.xtVec θ j - u j) -
        T2.βstar j * P.xtVec θ j) =
      rangeSum (P.g0 gF) (P.g1 gF) (fun j => P.penCoord j (T2.βstar j)) +
      rangeSum (P.g0 gF) (P.g1 gF) (fun j => T2.toBwen.conjCoord j (P.xtVec θ j - u j)) -
      rangeSum (P.g0 gF) (P.g1 gF) (fun j => T2.βstar j * P.xtVec θ j) := by
    unfold rangeSum; rw [← finSum_add, ← finSum_sub]
    exact finSum_congr fun j => by
      by_cases h : P.g0 gF ≤ j.val ∧ j.val < P.g1 gF
      · simp only [h, and_self, ↓reduceIte]
      · simp only [h, ↓reduceIte, Rat.add_zero, r_sub_zero]
  have hg01 : P.g0 gF ≤ P.g1 gF := Nat.le_of_lt (P.hgPtrMono gF)
  have hg1p : P.g1 gF ≤ P.p := P.g1_le_p gF
  let cConst : Rat :=
    T2.C_coord_global * (normSq (vecSub β T2.βstar) + normSq (vecSub θ (P.res β))) +
    (2 * u64 * T2.M_conj_t2 + T2.R.M_β * eta64) +
    (4 * ratSq (2 * T2.δ_w_v + 8 * u64 * (T2.M_w_v + T2.R.M_lam + T2.R.M_w * T2.R.M_β / T2.δ_sc) +
      8 * eta64)) / T2.R.ρMin
  have hRhsEq : rangeSum (P.g0 gF) (P.g1 gF) (fun j =>
      -((P.gWeight gF / sHat) * (T2.βstar j * β j)) +
      T2.C_coord_global * (normSq (vecSub β T2.βstar) + normSq (vecSub θ (P.res β))) +
      (2 / T2.R.ρMin) * ratSq ((P.gWeight gF / sHat) * β j -
        (P.gWeight gF / T2.sStar gF) * T2.βstar j) +
      (2 * u64 * T2.M_conj_t2 + T2.R.M_β * eta64) +
      (4 * ratSq (2 * T2.δ_w_v + 8 * u64 * (T2.M_w_v + T2.R.M_lam + T2.R.M_w * T2.R.M_β / T2.δ_sc) +
        8 * eta64)) / T2.R.ρMin) =
      -(P.gWeight gF / sHat) * rangeSum (P.g0 gF) (P.g1 gF) (fun j => T2.βstar j * β j) +
      (2 / T2.R.ρMin) * rangeSum (P.g0 gF) (P.g1 gF)
        (fun j => ratSq ((P.gWeight gF / sHat) * β j - (P.gWeight gF / T2.sStar gF) * T2.βstar j)) +
      ((P.g1 gF - P.g0 gF : Nat) : Rat) * cConst := by
    have hconst : rangeSum (P.g0 gF) (P.g1 gF) (fun _ : Fin P.p => cConst) =
        ((P.g1 gF - P.g0 gF : Nat) : Rat) * cConst :=
      rangeSum_const hg01 hg1p cConst
    rw [← hconst]; unfold rangeSum
    rw [← finSum_mul_left, ← finSum_mul_left, ← finSum_add, ← finSum_add]
    exact finSum_congr fun j => by
      dsimp only [cConst]
      by_cases h : P.g0 gF ≤ j.val ∧ j.val < P.g1 gF
      · simp only [h, and_self, ↓reduceIte, Rat.neg_mul]; ac_rfl
      · simp only [h, ↓reduceIte, Rat.mul_zero, Rat.add_zero]
  rw [hLhsEq, hRhsEq] at hSum
  obtain ⟨hCblk, hEblk, hEcoord⟩ :=
    t2_sgl_act_final_coeff_bounds T2 gF hgwPos hsPos hsHatPos hsHatGeδ hratioLe3
  have hLipMul := r_ml hLip (rat_div_nonneg (by decide : (0 : Rat) ≤ 2) hρMin)
  rw [← Rat.mul_assoc (2 / T2.R.ρMin) (4 * ratSq (P.gWeight gF) / ratSq (T2.δ_sc / 2)),
    Rat.mul_add] at hLipMul
  have hDiffNN : 0 ≤ rangeSum (P.g0 gF) (P.g1 gF) (fun j => ratSq (β j - T2.βstar j)) :=
    rangeSum_nonneg fun _ _ _ => ratSq_nonneg _
  have hCblkMul := r_mr hCblk hDiffNN
  rw [Rat.add_mul] at hCblkMul
  have hLhsAdd : P.blockPen gF T2.βstar (T2.sStar gF) + h2Val -
      rangeSum (P.g0 gF) (P.g1 gF) (fun j => T2.βstar j * P.xtVec θ j) ≤
      (P.gWeight gF * T2.sStar gF -
        (P.gWeight gF / sHat) * rangeSum (P.g0 gF) (P.g1 gF) (fun j => T2.βstar j * β j)) +
      (2 / T2.R.ρMin) * rangeSum (P.g0 gF) (P.g1 gF) (fun j =>
        ratSq ((P.gWeight gF / sHat) * β j - (P.gWeight gF / T2.sStar gF) * T2.βstar j)) +
      ((P.g1 gF - P.g0 gF : Nat) : Rat) *
        (cConst + (T2.δ_conj_t2 + 16 * u64 * T2.M_conj_t2 + 4 * eta64)) := by
    rw [hbpEq]
    have hstep1 := r_sub_le (r_al (c := rangeSum (P.g0 gF) (P.g1 gF) (fun j =>
      P.penCoord j (T2.βstar j)) + P.gWeight gF * T2.sStar gF) h2Ub)
      (Rat.le_refl (a := rangeSum (P.g0 gF) (P.g1 gF) (fun j => T2.βstar j * P.xtVec θ j)))
    have hstep2 := r_al (c := P.gWeight gF * T2.sStar gF)
      (r_ar (c := ((P.g1 gF - P.g0 gF : Nat) : Rat) *
        (T2.δ_conj_t2 + 16 * u64 * T2.M_conj_t2 + 4 * eta64)) hSum)
    rw [show rangeSum (P.g0 gF) (P.g1 gF) (fun j => P.penCoord j (T2.βstar j)) +
          P.gWeight gF * T2.sStar gF +
          (rangeSum (P.g0 gF) (P.g1 gF) (fun j => T2.toBwen.conjCoord j (P.xtVec θ j - u j)) +
            ((P.g1 gF - P.g0 gF : Nat) : Rat) *
              (T2.δ_conj_t2 + 16 * u64 * T2.M_conj_t2 + 4 * eta64)) -
          rangeSum (P.g0 gF) (P.g1 gF) (fun j => T2.βstar j * P.xtVec θ j) =
        P.gWeight gF * T2.sStar gF +
          ((rangeSum (P.g0 gF) (P.g1 gF) (fun j => P.penCoord j (T2.βstar j)) +
            rangeSum (P.g0 gF) (P.g1 gF) (fun j => T2.toBwen.conjCoord j (P.xtVec θ j - u j)) -
            rangeSum (P.g0 gF) (P.g1 gF) (fun j => T2.βstar j * P.xtVec θ j)) +
          ((P.g1 gF - P.g0 gF : Nat) : Rat) *
            (T2.δ_conj_t2 + 16 * u64 * T2.M_conj_t2 + 4 * eta64)) by
      rw [Rat.sub_eq_add_neg, Rat.sub_eq_add_neg]; ac_rfl] at hstep1
    have hstep3 := r_tr hstep1 hstep2
    rwa [show P.gWeight gF * T2.sStar gF +
          (-(P.gWeight gF / sHat) * rangeSum (P.g0 gF) (P.g1 gF) (fun j => T2.βstar j * β j) +
            (2 / T2.R.ρMin) * rangeSum (P.g0 gF) (P.g1 gF) (fun j =>
              ratSq ((P.gWeight gF / sHat) * β j - (P.gWeight gF / T2.sStar gF) * T2.βstar j)) +
            ((P.g1 gF - P.g0 gF : Nat) : Rat) * cConst +
          ((P.g1 gF - P.g0 gF : Nat) : Rat) *
            (T2.δ_conj_t2 + 16 * u64 * T2.M_conj_t2 + 4 * eta64)) =
        (P.gWeight gF * T2.sStar gF -
          (P.gWeight gF / sHat) * rangeSum (P.g0 gF) (P.g1 gF) (fun j => T2.βstar j * β j)) +
        (2 / T2.R.ρMin) * rangeSum (P.g0 gF) (P.g1 gF) (fun j =>
          ratSq ((P.gWeight gF / sHat) * β j - (P.gWeight gF / T2.sStar gF) * T2.βstar j)) +
        ((P.g1 gF - P.g0 gF : Nat) : Rat) *
          (cConst + (T2.δ_conj_t2 + 16 * u64 * T2.M_conj_t2 + 4 * eta64)) by
      rw [Rat.sub_eq_add_neg, Rat.neg_mul,
        Rat.mul_add ((P.g1 gF - P.g0 gF : Nat) : Rat) cConst]; ac_rfl] at hstep3
  have hConstLe : ((P.g1 gF - P.g0 gF : Nat) : Rat) *
      (cConst + (T2.δ_conj_t2 + 16 * u64 * T2.M_conj_t2 + 4 * eta64)) ≤
      ((P.g1 gF - P.g0 gF : Nat) : Rat) *
        (T2.C_coord_global * (normSq (vecSub β T2.βstar) + normSq (vecSub θ (P.res β))) +
          T2.E_coord_dual_fp) := by
    dsimp only [cConst]
    rw [show T2.C_coord_global * (normSq (vecSub β T2.βstar) + normSq (vecSub θ (P.res β))) +
          (2 * u64 * T2.M_conj_t2 + T2.R.M_β * eta64) +
          4 * ratSq (2 * T2.δ_w_v + 8 * u64 * (T2.M_w_v + T2.R.M_lam +
            T2.R.M_w * T2.R.M_β / T2.δ_sc) + 8 * eta64) / T2.R.ρMin +
          (T2.δ_conj_t2 + 16 * u64 * T2.M_conj_t2 + 4 * eta64) =
        T2.C_coord_global * (normSq (vecSub β T2.βstar) + normSq (vecSub θ (P.res β))) +
          ((T2.δ_conj_t2 + 16 * u64 * T2.M_conj_t2 + 4 * eta64) +
            (2 * u64 * T2.M_conj_t2 + T2.R.M_β * eta64) +
            4 * ratSq (2 * T2.δ_w_v + 8 * u64 * (T2.M_w_v + T2.R.M_lam +
              T2.R.M_w * T2.R.M_β / T2.δ_sc) + 8 * eta64) / T2.R.ρMin) by ac_rfl]
    exact r_ml (r_al hEcoord) (Rat.natCast_nonneg (a := P.g1 gF - P.g0 gF))
  have hCanLip := r_add_le hCancel hLipMul
  rw [Rat.mul_add (P.gWeight gF / (2 * sHat))] at hCanLip
  rw [show P.gWeight gF / (2 * sHat) *
          rangeSum (P.g0 gF) (P.g1 gF) (fun j => ratSq (β j - T2.βstar j)) +
        P.gWeight gF / (2 * sHat) * Δ +
        (2 / T2.R.ρMin * (4 * ratSq (P.gWeight gF) / ratSq (T2.δ_sc / 2)) *
            rangeSum (P.g0 gF) (P.g1 gF) (fun j => ratSq (β j - T2.βstar j)) +
          2 / T2.R.ρMin * (4 * ratSq (P.gWeight gF) / ratSq (T2.δ_sc / 2)) *
            (Δ * (1 + T2.sStar gF / sHat))) =
      (P.gWeight gF / (2 * sHat) *
          rangeSum (P.g0 gF) (P.g1 gF) (fun j => ratSq (β j - T2.βstar j)) +
        2 / T2.R.ρMin * (4 * ratSq (P.gWeight gF) / ratSq (T2.δ_sc / 2)) *
          rangeSum (P.g0 gF) (P.g1 gF) (fun j => ratSq (β j - T2.βstar j))) +
      (P.gWeight gF / (2 * sHat) * Δ +
        2 / T2.R.ρMin * (4 * ratSq (P.gWeight gF) / ratSq (T2.δ_sc / 2)) *
          (Δ * (1 + T2.sStar gF / sHat))) by ac_rfl] at hCanLip
  have hMain := r_add_le (r_tr hCanLip (r_add_le hCblkMul hEblk)) hConstLe
  rw [show T2.C_blk_dual * rangeSum (P.g0 gF) (P.g1 gF) (fun j => ratSq (β j - T2.βstar j)) +
        T2.E_blk_dual_fp +
        ((P.g1 gF - P.g0 gF : Nat) : Rat) *
          (T2.C_coord_global * (normSq (vecSub β T2.βstar) + normSq (vecSub θ (P.res β))) +
            T2.E_coord_dual_fp) =
      T2.C_blk_dual * rangeSum (P.g0 gF) (P.g1 gF) (fun j => ratSq (β j - T2.βstar j)) +
        ((P.g1 gF - P.g0 gF : Nat) : Rat) *
          (T2.C_coord_global * (normSq (vecSub β T2.βstar) + normSq (vecSub θ (P.res β))) +
            T2.E_coord_dual_fp) +
        T2.E_blk_dual_fp by ac_rfl] at hMain
  exact r_tr hLhsAdd hMain


#assert_std3 t2_sgl_act_usq_exit
#assert_std3 t2_sgl_act_try_shrink
#assert_std3 t2_sgl_act_final_gap

end LeanQbe.T.Examples.NumOpt.Proofs.DualGap.Tier2GroupSglActiveExit
