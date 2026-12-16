/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.NumOpt.Proofs.Convex.DualGap.Specs
import LeanQbe.T.Examples.NumOpt.Proofs.Convex.DualGap.Iv64ScalarComp
import LeanQbe.T.Examples.NumOpt.Proofs.Convex.DualGap.Iv64DotComp
import LeanQbe.T.Examples.NumOpt.Proofs.Convex.CheckerHelpers
public import LeanQbe.T.Examples.NumOpt.Proofs.PrimalResMath
import LeanQbe.T.Examples.NumOpt.Interval.VecF64LoopKit
import LeanQbe.T.FlatLemmas
import LeanQbe.T.Examples.GrindCheckers.Common.ProofPrelude
meta import LeanQbe.T.Native.Std3Guard

/-!
# `NumOpt.Proofs.DualGap.PrimalCompMath`: Pure Accuracy Lemmas for `bwen_primal_upper` (`<= std3`)
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.NumOpt.Proofs.DualGap.PrimalCompMath

open Std Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.FC.Ext FC.Head LeanQbe.T.Frontend.C0
open LeanQbe.T.Examples.NumOpt.Spec
open LeanQbe.T.Examples.NumOpt.Src.Checker
open LeanQbe.T.Examples.NumOpt.Proofs
open LeanQbe.T.Examples.NumOpt.Proofs.CheckerSpecs
open LeanQbe.T.Examples.NumOpt.Proofs.CheckerHelpers
open LeanQbe.T.Examples.NumOpt.Proofs.PrimalResMath
open LeanQbe.T.Examples.NumOpt.Proofs.VecF64LoopKit
open LeanQbe.T.Examples.NumOpt.Proofs.DualGap.Specs
open LeanQbe.T.Examples.NumOpt.Proofs.DualGap.Iv64ScalarComp
open LeanQbe.T.Examples.NumOpt.Proofs.DualGap.Iv64DotComp
open LeanQbe.T.Examples.GrindCheckers.Common
open Float.Model

/-! ## 0. Private Pure-Kernel `Rat` & `pow2Z` Micro-Kit -/

private local instance : Std.Associative (α := Rat) (· + ·) := ⟨Rat.add_assoc⟩
private local instance : Std.Commutative (α := Rat) (· + ·) := ⟨Rat.add_comm⟩
private local instance : Std.Associative (α := Rat) (· * ·) := ⟨Rat.mul_assoc⟩
private local instance : Std.Commutative (α := Rat) (· * ·) := ⟨Rat.mul_comm⟩
private theorem r_mn {a b : Rat} (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ a * b := Rat.mul_nonneg ha hb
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
private theorem r_eq_of_le_le {a b : Rat} (h1 : a ≤ b) (h2 : b ≤ a) : a = b :=
  Rat.le_antisymm h1 h2
private theorem r_ne_of_pos {a : Rat} (h : 0 < a) : a ≠ 0 := Rat.ne_of_gt h
private theorem r_le_of_eq {a b : Rat} (h : a = b) : a ≤ b := h ▸ Rat.le_refl
private theorem r_u64_nn : 0 ≤ u64 := Rat.le_of_lt u64_pos
private theorem r_eta_nn : 0 ≤ eta64 := Rat.le_of_lt eta64_pos
private theorem r_abs_nn {x : Rat} (hx : 0 ≤ x) : x.abs = x := by rw [rat_abs_eq, ite_eq_left hx]
private theorem r_abs_sub_le {a b : Rat} : (a - b).abs ≤ a.abs + b.abs := by
  have h := rat_abs_add_le a (-b); rwa [rat_abs_neg, ← Rat.sub_eq_add_neg] at h
private theorem r_sub_add_cancel (a b : Rat) : a - b + b = a := by
  rw [Rat.sub_eq_add_neg, Rat.add_assoc, Rat.neg_add_cancel, Rat.add_zero]
private theorem r_sub_sub_eq (a b c : Rat) : a - (b + c) = a - b - c := by
  simp only [Rat.sub_eq_add_neg, Rat.neg_add, Rat.add_assoc]
private theorem r_sub_mul (a b c : Rat) : (a - b) * c = a * c - b * c := by
  rw [Rat.sub_eq_add_neg, Rat.add_mul, Rat.neg_mul, ← Rat.sub_eq_add_neg]
private theorem r_one_add_mul (c x : Rat) : x + c * x = (1 + c) * x := by
  rw [Rat.add_mul, Rat.one_mul]
private theorem r_scale_le {c x : Rat} (hc : c ≤ 1) (hx : 0 ≤ x) : c * x ≤ x := by
  have := r_mr hc hx; rwa [Rat.one_mul] at this
private theorem r_le_scale {c x : Rat} (hc : 1 ≤ c) (hx : 0 ≤ x) : x ≤ c * x := by
  have := r_mr hc hx; rwa [Rat.one_mul] at this
private theorem r_div_le_mul_of_ge {x d c : Rat} (hx : 0 ≤ x) (hd : 0 < d)
    (h1 : 1 ≤ c * d) : x / d ≤ c * x := by
  rw [rat_div_le_iff hd, show c * x * d = (c * d) * x by ac_rfl]; exact r_le_scale h1 hx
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
private theorem r_qnn (a b : Nat) (hb : Nat.ble 1 b = true) :
    (0 : Rat) ≤ OfNat.ofNat a / OfNat.ofNat b := rat_div_nonneg (@r_nn a) (r_nat_pos hb)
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
private theorem r_qmul_n_q (a b c e f : Nat)
    (h : (Nat.ble 1 b && Nat.ble 1 f && (a * c * f == e * b)) = true) :
    OfNat.ofNat (α := Rat) a / OfNat.ofNat b * OfNat.ofNat c = OfNat.ofNat e / OfNat.ofNat f := by
  change (a : Rat) / (b : Rat) * (c : Rat) = (e : Rat) / (f : Rat)
  rw [Rat.div_def, Rat.mul_assoc, Rat.mul_comm ((b : Rat)⁻¹), ← Rat.mul_assoc, ← Rat.div_def,
    ← Rat.natCast_mul]
  exact r_qeq (a * c) b e f h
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
private theorem r_two_mul (a : Rat) : 2 * a = a + a := by
  rw [← r_nadd 1 1 2 rfl, Rat.add_mul, Rat.one_mul]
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
private theorem r_dim1_21 {d : Nat} (hd : d ≤ bwenMaxDim) : (d : Rat) + 1 ≤ pow2Z 21 :=
  p2_sum1 20 (r_dim20 hd) (p2_one_le (b := 20) rfl) rfl rfl
private theorem r_dim_u64 {d : Nat} (hd : d ≤ bwenMaxDim) : (d : Rat) * u64 ≤ pow2Z (-33) :=
  p2_mul_le r_nn r_u64_nn (r_dim20 hd) Rat.le_refl rfl
private theorem r_dim1_u64 {d : Nat} (hd : d ≤ bwenMaxDim) :
    ((d : Rat) + 1) * u64 ≤ pow2Z (-32) :=
  p2_mul_le (r_an r_nn r_nn) r_u64_nn (r_dim1_21 hd) Rat.le_refl rfl
private theorem r_dim_eta {d : Nat} (hd : d ≤ bwenMaxDim) : (d : Rat) * eta64 ≤ pow2Z (-1055) :=
  p2_mul_le r_nn r_eta_nn (r_dim20 hd) Rat.le_refl rfl
private theorem r_dim1_eta {d : Nat} (hd : d ≤ bwenMaxDim) :
    ((d : Rat) + 1) * eta64 ≤ pow2Z (-1054) :=
  p2_mul_le (r_an r_nn r_nn) r_eta_nn (r_dim1_21 hd) Rat.le_refl rfl
private theorem r_u64_le_frac (c k num den : Nat)
    (hck : Nat.ble c (2 ^ k) = true)
    (h1 : decide ((k : Int) + (-53) + (12 : Int) ≤ 0) = true)
    (h2 : (Nat.ble 1 den && Nat.ble den (num * 2 ^ 12)) = true) :
    OfNat.ofNat (α := Rat) c * u64 ≤ OfNat.ofNat num / OfNat.ofNat den := by
  have hc : (c : Rat) ≤ pow2Z (k : Int) := by
    rw [pow2Z_ofNat_eq k]; exact Rat.natCast_le_natCast.mpr (Nat.le_of_ble_eq_true hck)
  exact r_tr (p2_mul_le (c := (k : Int) + (-53)) r_nn r_u64_nn hc Rat.le_refl
    (decide_eq_true (Int.le_refl _))) (p2_le_frac _ 12 num den h1 h2)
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
  exact r_tr (p2_mul_le (c := (k : Int) + (-1075)) r_nn r_eta_nn hc Rat.le_refl
    (decide_eq_true (Int.le_refl _))) (p2_le_frac _ 12 num den h1 h2)
private theorem u64_4_le_16 : 4 * u64 ≤ (1 : Rat) / 16 := r_u64_le_frac 4 2 1 16 rfl rfl rfl
private theorem r_one_sub_round_ge_3_4 {x y : Rat} (hx0 : 0 ≤ x) (hx : x ≤ 1 / 8)
    (hy : 1 - x - 4 * u64 * (1 - x) - 4 * eta64 ≤ y) : (3 : Rat) / 4 ≤ y := by
  have hx1 : 0 ≤ 1 - x := r_sub_nn (r_tr hx (r_qle_n 1 8 1 rfl))
  have h1 : 4 * u64 * (1 - x) ≤ 1 / 16 := by
    have := r_tr (r_mr u64_4_le_16 hx1) (r_ml (r_sub_le_self hx0) (r_qnn 1 16 rfl))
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

/-! ## 1. Bounded Per-Row & Column Residual Invariants -/

/-- Bounded-finiteness companion to `PrimalResRowState`: guarantees `rBit` and `aBit` remain
finite and tracks both lower and upper relative-error bounds on `aBit` and `Pabs`. -/
@[expose] public def PrimalResRowComp (rBit aBit : BitVec 64) (nnz : Nat)
    (exactR M_y M_X M_β : Rat) : Prop :=
  ∃ Sp Pabs : Rat,
    f64IsFinite rBit = true ∧ f64IsFinite aBit = true ∧
    0 ≤ Pabs ∧ Sp.abs ≤ Pabs ∧
    Pabs ≤ M_y + (nnz : Rat) * ((1 + u64) * (M_X * M_β) + eta64) ∧
    (nnz = 0 → Sp = exactR) ∧
    0 ≤ f64ValRat aBit ∧
    (f64ValRat rBit - Sp).abs ≤ (ratPow (1 + u64) nnz - 1) * Pabs ∧
    ratPow (1 - u64) nnz * Pabs ≤ f64ValRat aBit ∧
    f64ValRat aBit ≤ ratPow (1 + u64) nnz * Pabs ∧
    (Sp - exactR).abs ≤ (u64 / (1 - u64)) * Pabs + ((nnz : Rat) / (1 - u64)) * eta64

@[expose] public def PrimalResOuterComp (P : UnifiedProb) (β : RVec P.p) (M_y M_X M_β : Rat)
    (j nnz : Nat) (rWs aWs : List (BitVec 64)) : Prop :=
  j ≤ P.p ∧ nnz ≤ j ∧ rWs.length = P.n ∧ aWs.length = P.n ∧
  ∀ i : Fin P.n,
    PrimalResRowComp (rWs.getD i.val 0#64) (aWs.getD i.val 0#64) nnz
      (P.y i - rangeSum 0 j (fun c => P.X i c * β c)) M_y M_X M_β

@[expose] public def PrimalResColComp (P : UnifiedProb) (β : RVec P.p) (M_y M_X M_β : Rat)
    (j nnz k : Nat) (rWs aWs : List (BitVec 64)) : Prop :=
  rWs.length = P.n ∧ aWs.length = P.n ∧
  ∀ i : Fin P.n,
    if i.val < k then
      PrimalResRowComp (rWs.getD i.val 0#64) (aWs.getD i.val 0#64) (nnz + 1)
        (P.y i - rangeSum 0 (j + 1) (fun c => P.X i c * β c)) M_y M_X M_β
    else
      PrimalResRowComp (rWs.getD i.val 0#64) (aWs.getD i.val 0#64) nnz
        (P.y i - rangeSum 0 j (fun c => P.X i c * β c)) M_y M_X M_β

public theorem primalResRowComp_to_state {rBit aBit : BitVec 64} {nnz : Nat}
    {exactR M_y M_X M_β : Rat}
    (h : PrimalResRowComp rBit aBit nnz exactR M_y M_X M_β) :
    PrimalResRowState rBit aBit nnz exactR := by
  rcases h with ⟨Sp, Pabs, _, _, hPnn, hSpAbs, _, h0, haNN, hsErr, haLo, _, hprod⟩
  exact ⟨Sp, Pabs, hPnn, hSpAbs, h0, fun _ => ⟨haNN, hsErr, haLo, hprod⟩⟩

public theorem u64_le_one : u64 ≤ 1 := p2_le_one rfl

public theorem u64_lt_one : u64 < 1 := by
  have h1 : u64 ≤ 1 / 2 := p2_le_frac (-53) 12 1 2 rfl rfl
  have h2 : (1 : Rat) / 2 < 1 := by
    have hp : (0 : Rat) < 1 - 1 / 2 := (r_nsub_q 1 1 2 1 rfl).symm ▸ r_qpos 1 2 rfl
    have := Rat.add_lt_add_right (c := (1 : Rat) / 2).mpr hp
    rwa [Rat.zero_add, r_sub_add_cancel] at this
  exact r_le_lt h1 h2

public theorem u64_4_le_one_div_8 : 4 * u64 ≤ (1 : Rat) / 8 :=
  r_u64_le_frac 4 2 1 8 rfl rfl rfl

public theorem pow2Z_20_mul_u64 : pow2Z ((20 : Nat) : Int) * u64 = pow2Z (-33) := by
  unfold u64; rw [← pow2Z_add]; rfl

public theorem pow2Z_20_mul_eta64 : pow2Z ((20 : Nat) : Int) * eta64 = pow2Z (-1055) := by
  unfold eta64; rw [← pow2Z_add]; rfl

public theorem primalResRowComp_init {yBit : BitVec 64} {M_y M_X M_β : Rat}
    (hyF : f64IsFinite yBit = true) (hyBd : (f64ValRat yBit).abs ≤ M_y) :
    PrimalResRowComp yBit (yBit &&& ivAbsMask) 0 (f64ValRat yBit) M_y M_X M_β := by
  have hnn := rat_abs_nonneg (f64ValRat yBit)
  have h1muPos : 0 < 1 - u64 := by
    have := Rat.add_lt_add_right (c := -u64).mpr u64_lt_one
    rwa [Rat.add_neg_cancel, ← Rat.sub_eq_add_neg] at this
  have hmul : 0 ≤ (u64 / (1 - u64)) * (f64ValRat yBit).abs :=
    r_mn (rat_div_nonneg r_u64_nn h1muPos) hnn
  have habsF : f64IsFinite (yBit &&& ivAbsMask) = true := by
    unfold ivAbsMask; rwa [f64IsFinite_fabs]
  refine ⟨f64ValRat yBit, (f64ValRat yBit).abs, hyF, habsF, hnn, Rat.le_refl,
    by rw [show ((0 : Nat) : Rat) = 0 from rfl, Rat.zero_mul, Rat.add_zero]; exact hyBd,
    fun _ => rfl, ?_, ?_, ?_, ?_, ?_⟩
  · rw [ivAbsMask, f64ValRat_fabs]; exact hnn
  · rw [ratPow_zero, Rat.sub_self, show (0 : Rat).abs = 0 from rfl, Rat.sub_self, Rat.zero_mul]
    exact Rat.le_refl
  · rw [ratPow_zero, ivAbsMask, f64ValRat_fabs, Rat.one_mul]; exact Rat.le_refl
  · rw [ratPow_zero, ivAbsMask, f64ValRat_fabs, Rat.one_mul]; exact Rat.le_refl
  · rw [Rat.sub_self, show (0 : Rat).abs = 0 from rfl, show ((0 : Nat) : Rat) = 0 from rfl,
      Rat.div_def 0, Rat.zero_mul, Rat.zero_mul, Rat.add_zero]
    exact hmul

public theorem fsub_finite_of_abs_le {x y : BitVec 64} {bx by_ : Rat}
    (hxF : f64IsFinite x = true) (hyF : f64IsFinite y = true)
    (hxA : (f64ValRat x).abs ≤ bx) (hyA : (f64ValRat y).abs ≤ by_)
    (hsum : bx + by_ ≤ pow2Z 890) :
    (UnpackedFloat.sub .binary64 (unpackFloat .d x) (unpackFloat .d y)).isNaN = false ∧
    f64IsFinite (f64Sub x y) = true := by
  have ⟨hnan, hno⟩ := fsub_nearestOrOverflow hxF hyF
  have htri : (f64ValRat x - f64ValRat y).abs ≤ bx + by_ := r_tr r_abs_sub_le (r_add_le hxA hyA)
  have hlt := pow2Z_le_lt_maxFinP_1000 (r_tr htri hsum) (of_decide_eq_true rfl)
  exact ⟨hnan, f64IsFinite_of_nearestOrOverflow_lt hno hlt⟩

public theorem fadd_finite_of_abs_le {x y : BitVec 64} {bx by_ : Rat}
    (hxF : f64IsFinite x = true) (hyF : f64IsFinite y = true)
    (hxA : (f64ValRat x).abs ≤ bx) (hyA : (f64ValRat y).abs ≤ by_)
    (hsum : bx + by_ ≤ pow2Z 890) :
    (UnpackedFloat.add .binary64 (unpackFloat .d x) (unpackFloat .d y)).isNaN = false ∧
    f64IsFinite (f64Add x y) = true := by
  have ⟨hnan, hno⟩ := fadd_nearestOrOverflow hxF hyF
  have htri : (f64ValRat x + f64ValRat y).abs ≤ bx + by_ :=
    r_tr (rat_abs_add_le _ _) (r_add_le hxA hyA)
  have hlt := pow2Z_le_lt_maxFinP_1000 (r_tr htri hsum) (of_decide_eq_true rfl)
  exact ⟨hnan, f64IsFinite_of_nearestOrOverflow_lt hno hlt⟩

public theorem primalResRowComp_step {rOld aOld xBit bBit pNew rNew aNew : BitVec 64}
    {nnz : Nat} {exactOld M_y M_X M_β : Rat}
    (hnnzM : nnz + 1 ≤ bwenMaxDim)
    (_hMy0 : 0 ≤ M_y) (hMX0 : 0 ≤ M_X) (hMβ0 : 0 ≤ M_β)
    (hMyBd : M_y ≤ pow2Z 200) (hMXBd : M_X ≤ pow2Z 200) (hMβBd : M_β ≤ pow2Z 200)
    (hxF : f64IsFinite xBit = true) (hbF : f64IsFinite bBit = true)
    (hxBd : (f64ValRat xBit).abs ≤ M_X) (hbBd : (f64ValRat bBit).abs ≤ M_β)
    (hOld : PrimalResRowComp rOld aOld nnz exactOld M_y M_X M_β)
    (hpRel : floatResultRel .d (UnpackedFloat.mul .binary64
      (unpackFloat .d xBit) (unpackFloat .d bBit)) pNew)
    (hrRel : floatResultRel .d (UnpackedFloat.sub .binary64
      (unpackFloat .d rOld) (unpackFloat .d pNew)) rNew)
    (haRel : floatResultRel .d (UnpackedFloat.add .binary64
      (unpackFloat .d aOld) (unpackFloat .d (pNew &&& ivAbsMask))) aNew) :
    PrimalResRowComp rNew aNew (nnz + 1) (exactOld - f64ValRat xBit * f64ValRat bBit)
      M_y M_X M_β := by
  rcases hOld with ⟨SpOld, PabsOld, hrOldF, haOldF, hPnn, hSpAbs, hPbd, _, haOldNN,
    hsErr, haLo, haHi, hprodOld⟩
  have hnnzLe : nnz ≤ bwenMaxDim := Nat.le_trans (Nat.le_succ nnz) hnnzM
  have hXB : M_X * M_β ≤ pow2Z 400 := p2_mul_le hMX0 hMβ0 hMXBd hMβBd rfl
  have hXB870 : M_X * M_β ≤ pow2Z 870 := r_tr hXB (p2_le rfl)
  have ⟨hpNan, hpF⟩ : (UnpackedFloat.mul .binary64 (unpackFloat .d xBit)
      (unpackFloat .d bBit)).isNaN = false ∧ f64IsFinite (f64Mul xBit bBit) = true := by
    have ⟨hnan, hno⟩ := fmul_nearestOrOverflow hxF hbF
    have habs : (f64ValRat xBit * f64ValRat bBit).abs ≤ pow2Z 870 := by
      rw [rat_abs_mul]
      exact r_tr (rat_mul_le_mul (rat_abs_nonneg _) (rat_abs_nonneg _) hxBd hbBd) hXB870
    exact ⟨hnan, f64IsFinite_of_nearestOrOverflow_lt hno
      (pow2Z_le_lt_maxFinP_1000 habs (of_decide_eq_true rfl))⟩
  have hpEq : pNew = f64Mul xBit bBit := floatResultRel_eq_pack_of_res_not_nan hpRel hpNan
  have hpNewF : f64IsFinite pNew = true := hpEq ▸ hpF
  have hpAbsF : f64IsFinite (pNew &&& ivAbsMask) = true := by
    unfold ivAbsMask; rwa [f64IsFinite_fabs]
  have hmix := fmul_mixedRnErr hxF hbF hpF
  let prodR : Rat := f64ValRat (f64Mul xBit bBit)
  have hpAbs : prodR.abs ≤ (1 + u64) * (M_X * M_β) + eta64 := by
    have htri := rat_abs_add_le (prodR - f64ValRat xBit * f64ValRat bBit)
      (f64ValRat xBit * f64ValRat bBit)
    rw [r_sub_add_cancel] at htri
    have hxb : (f64ValRat xBit * f64ValRat bBit).abs ≤ M_X * M_β := by
      rw [rat_abs_mul]; exact rat_mul_le_mul (rat_abs_nonneg _) (rat_abs_nonneg _) hxBd hbBd
    unfold MixedRnErr at hmix
    have h1 := r_tr htri (r_add_le (r_tr hmix (r_ar (r_ml hxb r_u64_nn))) hxb)
    rwa [show u64 * (M_X * M_β) + eta64 + M_X * M_β = (1 + u64) * (M_X * M_β) + eta64 by
      rw [Rat.add_mul, Rat.one_mul]; ac_rfl] at h1
  have hu1 := u64_le_one
  have h1u : 1 + u64 ≤ 2 := by
    have := r_al (c := 1) hu1; rwa [r_nadd 1 1 2 rfl] at this
  have hTermNN : 0 ≤ (1 + u64) * (M_X * M_β) + eta64 :=
    r_an (r_mn (r_an r_nn r_u64_nn) (r_mn hMX0 hMβ0)) r_eta_nn
  have hTermLe : (1 + u64) * (M_X * M_β) + eta64 ≤ pow2Z 402 :=
    p2_sum_le (k := 401)
      (r_tr (r_mr h1u (r_mn hMX0 hMβ0)) (r_tr (r_ml hXB r_nn) (p2_nat_mul_le 2 1 400 401 rfl rfl)))
      (p2_le (a := -1075) (b := 401) rfl) rfl rfl rfl
  have hPabs430 : PabsOld ≤ pow2Z 430 :=
    r_tr hPbd (p2_sum_le (k := 422) hMyBd
      (p2_mul_le (c := 422) r_nn hTermNN (r_dim20 hnnzLe) hTermLe rfl) rfl rfl rfl)
  have hpow2 : ratPow (1 + u64) nnz ≤ 2 :=
    r_tr (ratPow_one_add_u64_le_5_4 (k := nnz) hnnzLe) (r_qle_n 5 4 2 rfl)
  have hrOldAbs : (f64ValRat rOld).abs ≤ 2 * PabsOld := by
    have htri := rat_abs_add_le (f64ValRat rOld - SpOld) SpOld
    rw [r_sub_add_cancel] at htri
    have h1 := r_tr htri (r_add_le hsErr hSpAbs)
    rw [show (ratPow (1 + u64) nnz - 1) * PabsOld + PabsOld = ratPow (1 + u64) nnz * PabsOld by
      rw [r_sub_mul, Rat.one_mul, r_sub_add_cancel]] at h1
    exact r_tr h1 (r_mr hpow2 hPnn)
  have haOldAbs : (f64ValRat aOld).abs ≤ 2 * PabsOld := by
    rw [r_abs_nn haOldNN]; exact r_tr haHi (r_mr hpow2 hPnn)
  have hSum890 : 2 * PabsOld + ((1 + u64) * (M_X * M_β) + eta64) ≤ pow2Z 890 :=
    p2_sum_le (k := 431)
      (r_tr (r_ml hPabs430 r_nn) (p2_nat_mul_le 2 1 430 431 rfl rfl)) hTermLe rfl rfl rfl
  have ⟨hrNan, hrF⟩ := fsub_finite_of_abs_le hrOldF hpNewF hrOldAbs (hpEq ▸ hpAbs) hSum890
  have ⟨haNan, haF⟩ := fadd_finite_of_abs_le haOldF hpAbsF haOldAbs
    (by rw [ivAbsMask, f64ValRat_fabs, r_abs_nn (rat_abs_nonneg _), hpEq]; exact hpAbs)
    hSum890
  have hrEq : rNew = f64Sub rOld pNew := floatResultRel_eq_pack_of_res_not_nan hrRel hrNan
  have haEq : aNew = f64Add aOld (pNew &&& ivAbsMask) :=
    floatResultRel_eq_pack_of_res_not_nan haRel haNan
  have hrNewF : f64IsFinite rNew = true := hrEq ▸ hrF
  have haNewF : f64IsFinite aNew = true := haEq ▸ haF
  have hsubErr := fsub_exact_subnormal_relErr hrOldF hpNewF hrF
  have haddErr := fadd_exact_subnormal_relErr haOldF hpAbsF haF
  rw [← hrEq, hpEq] at hsubErr
  rw [← haEq, ivAbsMask, f64ValRat_fabs, hpEq] at haddErr
  have haNewNN : 0 ≤ f64ValRat aNew := by
    rw [haEq]; exact fadd_nonneg_of_nonneg haOldF hpAbsF haF haOldNN (f64ValRat_nonneg_of_fabs pNew)
  have hsumNew : (f64ValRat rNew - (SpOld - prodR)).abs ≤
      (ratPow (1 + u64) (nnz + 1) - 1) * (PabsOld + prodR.abs) := by
    have hc := pureRelAdd_combine (dL := nnz) (dR := 0) (sL := f64ValRat rOld) (sR := -prodR)
      (E_L := SpOld) (E_R := -prodR) (A_L := PabsOld) (A_R := prodR.abs) (s := f64ValRat rNew)
      r_u64_nn hPnn (rat_abs_nonneg prodR) hSpAbs
      (by rw [rat_abs_neg]; exact Rat.le_refl) hsErr
      (by rw [ratPow_zero, Rat.sub_self, Rat.sub_self, show (0 : Rat).abs = 0 from rfl,
        Rat.zero_mul]; exact Rat.le_refl)
      (by rw [← Rat.sub_eq_add_neg]; exact hsubErr)
    rw [Nat.max_eq_left (Nat.zero_le _), ← Rat.sub_eq_add_neg] at hc
    exact hc
  have habsLoNew : ratPow (1 - u64) (nnz + 1) * (PabsOld + prodR.abs) ≤ f64ValRat aNew := by
    have hc := pureRelAbsAdd_combine (dL := nnz) (dR := 0) (aL := f64ValRat aOld) (aR := prodR.abs)
      (A_L := PabsOld) (A_R := prodR.abs) (a := f64ValRat aNew)
      r_u64_nn hu1 hPnn (rat_abs_nonneg prodR) haLo
      (by rw [ratPow_zero, Rat.one_mul]; exact Rat.le_refl) haddErr
    rw [Nat.max_eq_left (Nat.zero_le _)] at hc; exact hc
  have habsHiNew : f64ValRat aNew ≤ ratPow (1 + u64) (nnz + 1) * (PabsOld + prodR.abs) := by
    have hpowGe : 1 ≤ ratPow (1 + u64) nnz := by
      have := ratPow_mono_of_ge_one (r_le_add_r r_u64_nn) (Nat.zero_le nnz)
      rwa [ratPow_zero] at this
    have hsumLe : f64ValRat aOld + prodR.abs ≤ ratPow (1 + u64) nnz * (PabsOld + prodR.abs) := by
      rw [Rat.mul_add]; exact r_add_le haHi (r_le_scale hpowGe (rat_abs_nonneg prodR))
    rw [r_abs_nn (r_an haOldNN (rat_abs_nonneg prodR))] at haddErr
    have haLe : f64ValRat aNew ≤ (1 + u64) * (f64ValRat aOld + prodR.abs) := by
      have h1 := r_ar (c := f64ValRat aOld + prodR.abs) (rat_abs_le_iff.mp haddErr).2
      rwa [r_sub_add_cancel, Rat.add_comm (u64 * _), r_one_add_mul] at h1
    have hm2 := r_ml hsumLe (r_an (r_n0 1) r_u64_nn)
    rw [← Rat.mul_assoc, ← ratPow_succ] at hm2
    exact r_tr haLe hm2
  have hprodNew : ((SpOld - prodR) - (exactOld - f64ValRat xBit * f64ValRat bBit)).abs ≤
      (u64 / (1 - u64)) * (PabsOld + prodR.abs) +
      (((nnz + 1 : Nat) : Rat) / (1 - u64)) * eta64 := by
    have hinv := mixedRnErr_inv_bound r_u64_nn u64_lt_one hmix
    have htri := rat_abs_add_le (SpOld - exactOld) (-(prodR - f64ValRat xBit * f64ValRat bBit))
    rw [rat_abs_neg,
      show SpOld - exactOld + -(prodR - f64ValRat xBit * f64ValRat bBit) =
        (SpOld - prodR) - (exactOld - f64ValRat xBit * f64ValRat bBit) by
          simp only [Rat.sub_eq_add_neg, Rat.neg_add, Rat.neg_neg]; ac_rfl] at htri
    dsimp only [prodR] at htri hinv ⊢
    have h1 := r_tr htri (r_add_le hprodOld hinv)
    refine r_tr h1 ?_
    rw [Rat.natCast_add, show ((1 : Nat) : Rat) = 1 from rfl,
      Rat.div_def ((nnz : Rat) + 1), Rat.add_mul, ← Rat.div_def, ← Rat.div_def,
      Rat.add_mul ((nnz : Rat) / (1 - u64)), Rat.mul_add (u64 / (1 - u64))]
    rw [show u64 / (1 - u64) * PabsOld + (nnz : Rat) / (1 - u64) * eta64 +
        (u64 / (1 - u64) * (f64ValRat (f64Mul xBit bBit)).abs + 1 / (1 - u64) * eta64) =
      u64 / (1 - u64) * PabsOld + u64 / (1 - u64) * (f64ValRat (f64Mul xBit bBit)).abs +
        ((nnz : Rat) / (1 - u64) * eta64 + 1 / (1 - u64) * eta64) by ac_rfl]
    exact Rat.le_refl
  have hSpNew : (SpOld - prodR).abs ≤ PabsOld + prodR.abs :=
    r_tr r_abs_sub_le (r_ar hSpAbs)
  have hPbdNew : PabsOld + prodR.abs ≤
      M_y + ((nnz + 1 : Nat) : Rat) * ((1 + u64) * (M_X * M_β) + eta64) := by
    rw [Rat.natCast_add, show ((1 : Nat) : Rat) = 1 from rfl, Rat.add_mul, Rat.one_mul,
      ← Rat.add_assoc]
    exact r_add_le hPbd hpAbs
  exact ⟨SpOld - prodR, PabsOld + prodR.abs, hrNewF, haNewF,
    r_an hPnn (rat_abs_nonneg prodR), hSpNew, hPbdNew, fun h => absurd h (Nat.succ_ne_zero nnz),
    haNewNN, hsumNew, habsLoNew, habsHiNew, hprodNew⟩

public theorem primalResOuterComp_of_init {P : UnifiedProb} {β : RVec P.p}
    {M_y M_X M_β : Rat} {yWs rWs aWs : List (BitVec 64)}
    (hrL : rWs.length = P.n) (haL : aWs.length = P.n)
    (hY : ∀ i : Fin P.n, f64IsFinite (yWs.getD i.val 0#64) = true ∧
      f64ValRat (yWs.getD i.val 0#64) = P.y i)
    (hYbd : ∀ i : Fin P.n, (P.y i).abs ≤ M_y)
    (hInit : ∀ i : Fin P.n,
      rWs.getD i.val 0#64 = yWs.getD i.val 0#64 ∧
      aWs.getD i.val 0#64 = (yWs.getD i.val 0#64) &&& ivAbsMask) :
    PrimalResOuterComp P β M_y M_X M_β 0 0 rWs aWs := by
  refine ⟨Nat.zero_le _, Nat.le_refl _, hrL, haL, fun i => ?_⟩
  rw [rangeSum_empty, Rat.sub_eq_add_neg, Rat.neg_zero, Rat.add_zero,
    ← (hY i).2, (hInit i).1, (hInit i).2]
  exact primalResRowComp_init (hY i).1 ((hY i).2.symm ▸ hYbd i)

public theorem primalResOuterComp_step_zero {P : UnifiedProb} {β : RVec P.p}
    {M_y M_X M_β : Rat} {j nnz : Nat} {rWs aWs : List (BitVec 64)}
    (hj : j < P.p) (hInv : PrimalResOuterComp P β M_y M_X M_β j nnz rWs aWs)
    (hb0 : β ⟨j, hj⟩ = 0) :
    PrimalResOuterComp P β M_y M_X M_β (j + 1) nnz rWs aWs := by
  rcases hInv with ⟨_, hnnzLe, hrL, haL, hrows⟩
  refine ⟨Nat.succ_le_of_lt hj, Nat.le_succ_of_le hnnzLe, hrL, haL, fun i => ?_⟩
  rw [rangeSum_step (Nat.zero_le j) hj, hb0, Rat.mul_zero, Rat.add_zero]
  exact hrows i

public theorem primalResColComp_of_outer {P : UnifiedProb} {β : RVec P.p}
    {M_y M_X M_β : Rat} {j nnz : Nat} {rWs aWs : List (BitVec 64)}
    (hInv : PrimalResOuterComp P β M_y M_X M_β j nnz rWs aWs) :
    PrimalResColComp P β M_y M_X M_β j nnz 0 rWs aWs :=
  ⟨hInv.2.2.1, hInv.2.2.2.1, fun i =>
    by simp only [Nat.not_lt_zero, ↓reduceIte]; exact hInv.2.2.2.2 i⟩

public theorem primalResOuterComp_of_col_done {P : UnifiedProb} {β : RVec P.p}
    {M_y M_X M_β : Rat} {j nnz : Nat} {rWs aWs : List (BitVec 64)}
    (hj : j < P.p) (hnnzLe : nnz ≤ j)
    (hCol : PrimalResColComp P β M_y M_X M_β j nnz P.n rWs aWs) :
    PrimalResOuterComp P β M_y M_X M_β (j + 1) (nnz + 1) rWs aWs :=
  ⟨Nat.succ_le_of_lt hj, Nat.add_le_add_right hnnzLe 1, hCol.1, hCol.2.1, fun i => by
    have h := hCol.2.2 i; simp only [i.isLt, ↓reduceIte] at h; exact h⟩

public theorem primalResColComp_step1 {P : UnifiedProb} {β : RVec P.p}
    {M_y M_X M_β : Rat} {j nnz k : Nat} {rWs aWs : List (BitVec 64)}
    {xBit bBit pNew rNew aNew : BitVec 64}
    (hj : j < P.p) (hk : k < P.n) (hnnzM : nnz + 1 ≤ bwenMaxDim)
    (hMy0 : 0 ≤ M_y) (hMX0 : 0 ≤ M_X) (hMβ0 : 0 ≤ M_β)
    (hMyBd : M_y ≤ pow2Z 200) (hMXBd : M_X ≤ pow2Z 200) (hMβBd : M_β ≤ pow2Z 200)
    (hxF : f64IsFinite xBit = true) (hbF : f64IsFinite bBit = true)
    (hxVal : f64ValRat xBit = P.X ⟨k, hk⟩ ⟨j, hj⟩) (hbVal : f64ValRat bBit = β ⟨j, hj⟩)
    (hxBd : (P.X ⟨k, hk⟩ ⟨j, hj⟩).abs ≤ M_X) (hbBd : (β ⟨j, hj⟩).abs ≤ M_β)
    (hInv : PrimalResColComp P β M_y M_X M_β j nnz k rWs aWs)
    (hpRel : floatResultRel .d (UnpackedFloat.mul .binary64
      (unpackFloat .d xBit) (unpackFloat .d bBit)) pNew)
    (hrRel : floatResultRel .d (UnpackedFloat.sub .binary64
      (unpackFloat .d (rWs.getD k 0#64)) (unpackFloat .d pNew)) rNew)
    (haRel : floatResultRel .d (UnpackedFloat.add .binary64
      (unpackFloat .d (aWs.getD k 0#64)) (unpackFloat .d (pNew &&& ivAbsMask))) aNew) :
    PrimalResColComp P β M_y M_X M_β j nnz (k + 1) (rWs.set k rNew) (aWs.set k aNew) := by
  rcases hInv with ⟨hrL, haL, hrows⟩
  refine ⟨by rw [List.length_set, hrL], by rw [List.length_set, haL], fun i => ?_⟩
  by_cases hik : i.val = k
  · have hiEq : i = ⟨k, hk⟩ := Fin.ext hik; subst hiEq
    simp only [Nat.lt_succ_self, ↓reduceIte]
    rw [getD_set_self rWs k rNew 0#64 (hrL.symm ▸ hk),
      getD_set_self aWs k aNew 0#64 (haL.symm ▸ hk)]
    have hprev := hrows ⟨k, hk⟩; simp only [Nat.lt_irrefl, ↓reduceIte] at hprev
    have hstep := primalResRowComp_step hnnzM hMy0 hMX0 hMβ0 hMyBd hMXBd hMβBd
      hxF hbF (hxVal.symm ▸ hxBd) (hbVal.symm ▸ hbBd) hprev hpRel hrRel haRel
    rw [hxVal, hbVal] at hstep
    rw [rangeSum_step (Nat.zero_le j) hj, r_sub_sub_eq]
    exact hstep
  · rw [getD_set_ne rWs k i.val rNew 0#64 hik, getD_set_ne aWs k i.val aNew 0#64 hik]
    have hprev := hrows i
    by_cases hlt : i.val < k
    · simp only [hlt, Nat.lt_succ_of_lt hlt, ↓reduceIte] at hprev ⊢; exact hprev
    · have hnot : ¬(i.val < k + 1) := fun h => hlt (Nat.lt_of_le_of_ne (Nat.le_of_lt_succ h) hik)
      simp only [hlt, hnot, ↓reduceIte] at hprev ⊢; exact hprev

public theorem primalResColComp_step4_pk {P : UnifiedProb} {β : RVec P.p}
    {M_y M_X M_β : Rat} {j nnz k : Nat}
    {rW aW pr0 pr1 pr2 pr3 pa0 pa1 pa2 pa3 : List (BitVec 64)}
    {x0 x1 x2 x3 bBit p0 p1 p2 p3 r0 r1 r2 r3 a0 a1 a2 a3 : BitVec 64}
    (hj : j < P.p) (hk3 : k + 3 < P.n) (hnnzM : nnz + 1 ≤ bwenMaxDim)
    (hMy0 : 0 ≤ M_y) (hMX0 : 0 ≤ M_X) (hMβ0 : 0 ≤ M_β)
    (hMyBd : M_y ≤ pow2Z 200) (hMXBd : M_X ≤ pow2Z 200) (hMβBd : M_β ≤ pow2Z 200)
    (hInv : PrimalResColComp P β M_y M_X M_β j nnz k rW aW)
    (hx0F : f64IsFinite x0 = true) (hx1F : f64IsFinite x1 = true)
    (hx2F : f64IsFinite x2 = true) (hx3F : f64IsFinite x3 = true)
    (hbF : f64IsFinite bBit = true)
    (hx0 : f64ValRat x0 = P.X ⟨k, by omega⟩ ⟨j, hj⟩)
    (hx1 : f64ValRat x1 = P.X ⟨k + 1, by omega⟩ ⟨j, hj⟩)
    (hx2 : f64ValRat x2 = P.X ⟨k + 2, by omega⟩ ⟨j, hj⟩)
    (hx3 : f64ValRat x3 = P.X ⟨k + 3, by omega⟩ ⟨j, hj⟩)
    (hbVal : f64ValRat bBit = β ⟨j, hj⟩)
    (hxBd : ∀ idx : Fin P.n, (P.X idx ⟨j, hj⟩).abs ≤ M_X) (hbBd : (β ⟨j, hj⟩).abs ≤ M_β)
    (hp0 : floatResultRel .d (UnpackedFloat.mul .binary64 (unpackFloat .d x0) (unpackFloat .d bBit))
      p0)
    (hp1 : floatResultRel .d (UnpackedFloat.mul .binary64 (unpackFloat .d x1) (unpackFloat .d bBit))
      p1)
    (hp2 : floatResultRel .d (UnpackedFloat.mul .binary64 (unpackFloat .d x2) (unpackFloat .d bBit))
      p2)
    (hp3 : floatResultRel .d (UnpackedFloat.mul .binary64 (unpackFloat .d x3) (unpackFloat .d bBit))
      p3)
    (hpr0 : pr0 = rW.set k r0) (hpr1 : pr1 = pr0.set (k + 1) r1)
    (hpr2 : pr2 = pr1.set (k + 2) r2) (hpr3 : pr3 = pr2.set (k + 3) r3)
    (hpa0 : pa0 = aW.set k a0) (hpa1 : pa1 = pa0.set (k + 1) a1)
    (hpa2 : pa2 = pa1.set (k + 2) a2) (hpa3 : pa3 = pa2.set (k + 3) a3)
    (hr0 : floatResultRel .d (UnpackedFloat.sub .binary64
      (unpackFloat .d (rW[k]'(by have := hInv.1; omega))) (unpackFloat .d p0)) r0)
    (hr1 : floatResultRel .d (UnpackedFloat.sub .binary64
      (unpackFloat .d ((rW.set k r0)[k + 1]'(by have := hInv.1; simp; omega)))
      (unpackFloat .d p1)) r1)
    (hr2 : floatResultRel .d (UnpackedFloat.sub .binary64
      (unpackFloat .d ((pr0.set (k + 1) r1)[k + 2]'(by have := hInv.1; simp [hpr0]; omega)))
      (unpackFloat .d p2)) r2)
    (hr3 : floatResultRel .d (UnpackedFloat.sub .binary64
      (unpackFloat .d ((pr1.set (k + 2) r2)[k + 3]'(by have := hInv.1; simp [hpr1, hpr0]; omega)))
      (unpackFloat .d p3)) r3)
    (ha0 : floatResultRel .d (UnpackedFloat.add .binary64
      (unpackFloat .d (aW[k]'(by have := hInv.2.1; omega)))
      (unpackFloat .d (p0 &&& ivAbsMask))) a0)
    (ha1 : floatResultRel .d (UnpackedFloat.add .binary64
      (unpackFloat .d ((aW.set k a0)[k + 1]'(by have := hInv.2.1; simp; omega)))
      (unpackFloat .d (p1 &&& ivAbsMask))) a1)
    (ha2 : floatResultRel .d (UnpackedFloat.add .binary64
      (unpackFloat .d ((pa0.set (k + 1) a1)[k + 2]'(by have := hInv.2.1; simp [hpa0]; omega)))
      (unpackFloat .d (p2 &&& ivAbsMask))) a2)
    (ha3 : floatResultRel .d (UnpackedFloat.add .binary64
      (unpackFloat .d ((pa1.set (k + 2) a2)[k + 3]'(by have := hInv.2.1; simp [hpa1, hpa0]; omega)))
      (unpackFloat .d (p3 &&& ivAbsMask))) a3) :
    PrimalResColComp P β M_y M_X M_β j nnz (k + 4) pr3 pa3 := by
  have hrL := hInv.1; have haL := hInv.2.1
  have hk0 : k < P.n := Nat.lt_of_le_of_lt (Nat.le_add_right k 3) hk3
  have hk1 : k + 1 < P.n := Nat.lt_of_le_of_lt (Nat.add_le_add_left (by decide : 1 ≤ 3) k) hk3
  have hk2 : k + 2 < P.n := Nat.lt_of_le_of_lt (Nat.add_le_add_left (by decide : 2 ≤ 3) k) hk3
  subst hpr3 hpr2 hpr1 hpr0 hpa3 hpa2 hpa1 hpa0
  rw [getElem_eq_getD rW 0#64 (hrL.symm ▸ hk0) rfl] at hr0
  rw [getElem_eq_getD (rW.set k r0) 0#64 (by rw [List.length_set, hrL]; exact hk1) rfl] at hr1
  rw [getElem_eq_getD ((rW.set k r0).set (k + 1) r1) 0#64
    (by rw [List.length_set, List.length_set, hrL]; exact hk2) rfl] at hr2
  rw [getElem_eq_getD (((rW.set k r0).set (k + 1) r1).set (k + 2) r2) 0#64
    (by rw [List.length_set, List.length_set, List.length_set, hrL]; exact hk3) rfl] at hr3
  rw [getElem_eq_getD aW 0#64 (haL.symm ▸ hk0) rfl] at ha0
  rw [getElem_eq_getD (aW.set k a0) 0#64 (by rw [List.length_set, haL]; exact hk1) rfl] at ha1
  rw [getElem_eq_getD ((aW.set k a0).set (k + 1) a1) 0#64
    (by rw [List.length_set, List.length_set, haL]; exact hk2) rfl] at ha2
  rw [getElem_eq_getD (((aW.set k a0).set (k + 1) a1).set (k + 2) a2) 0#64
    (by rw [List.length_set, List.length_set, List.length_set, haL]; exact hk3) rfl] at ha3
  have h1 := primalResColComp_step1 hj hk0 hnnzM hMy0 hMX0 hMβ0 hMyBd hMXBd hMβBd
    hx0F hbF hx0 hbVal (hxBd _) hbBd hInv hp0 hr0 ha0
  have h2 := primalResColComp_step1 hj hk1 hnnzM hMy0 hMX0 hMβ0 hMyBd hMXBd hMβBd
    hx1F hbF hx1 hbVal (hxBd _) hbBd h1 hp1 hr1 ha1
  have h3 := primalResColComp_step1 hj hk2 hnnzM hMy0 hMX0 hMβ0 hMyBd hMXBd hMβBd
    hx2F hbF hx2 hbVal (hxBd _) hbBd h2 hp2 hr2 ha2
  exact primalResColComp_step1 hj hk3 hnnzM hMy0 hMX0 hMβ0 hMyBd hMXBd hMβBd
    hx3F hbF hx3 hbVal (hxBd _) hbBd h3 hp3 hr3 ha3

public theorem primalResColComp_stepVec {d : Nat} {P : UnifiedProb} {β : RVec P.p}
    {M_y M_X M_β : Rat} {j nnz k : Nat} {xjWs rW aW : List (BitVec 64)} {bBit : BitVec 64}
    {vbj vp vr' va' : Val (Ty.vec d f64)}
    (hj : j < P.p) (hk : k + 2 ^ d ≤ P.n) (hnnzM : nnz + 1 ≤ bwenMaxDim)
    (hxjL : xjWs.length = P.n)
    (hMy0 : 0 ≤ M_y) (hMX0 : 0 ≤ M_X) (hMβ0 : 0 ≤ M_β)
    (hMyBd : M_y ≤ pow2Z 200) (hMXBd : M_X ≤ pow2Z 200) (hMβBd : M_β ≤ pow2Z 200)
    (hCol : PrimalResColComp P β M_y M_X M_β j nnz k rW aW)
    (hxjGet : ∀ (idx : Nat) (hi : idx < P.n),
      f64IsFinite (xjWs[idx]'(by omega)) = true ∧
      f64ValRat (xjWs[idx]'(by omega)) = P.X ⟨idx, hi⟩ ⟨j, hj⟩)
    (hbF : f64IsFinite bBit = true) (hbVal : f64ValRat bBit = β ⟨j, hj⟩)
    (hxBd : ∀ idx : Fin P.n, (P.X idx ⟨j, hj⟩).abs ≤ M_X) (hbBd : (β ⟨j, hj⟩).abs ≤ M_β)
    (hvbj : ∀ l : Fin (2 ^ d), lane d vbj l.val = bBit)
    (hpRel : vecFloatRel2 UnpackedFloat.mul d
      (vecF64OfList d ((xjWs.drop k).take (2 ^ d))) vbj vp)
    (hrRel : vecFloatRel2 UnpackedFloat.sub d
      (vecF64OfList d ((rW.drop k).take (2 ^ d))) vp vr')
    (haRel : vecFloatRel2 UnpackedFloat.add d
      (vecF64OfList d ((aW.drop k).take (2 ^ d)))
      (vecF64Map (· &&& 0x7FFFFFFFFFFFFFFF#64) d vp) va') :
    PrimalResColComp P β M_y M_X M_β j nnz (k + 2 ^ d)
      (rW.take k ++ vecF64ToList d vr' ++ rW.drop (k + 2 ^ d))
      (aW.take k ++ vecF64ToList d va' ++ aW.drop (k + 2 ^ d)) := by
  rcases hCol with ⟨hrL, haL, hrows⟩
  have hkle : k ≤ P.n := Nat.le_trans (Nat.le_add_right k (2 ^ d)) hk
  have hNewR : (rW.take k ++ vecF64ToList d vr' ++ rW.drop (k + 2 ^ d)).length = P.n := by
    rw [List.length_append, List.length_append, List.length_take, List.length_drop,
      vecF64ToList_length, hrL, Nat.min_eq_left hkle, Nat.add_sub_of_le hk]
  have hNewA : (aW.take k ++ vecF64ToList d va' ++ aW.drop (k + 2 ^ d)).length = P.n := by
    rw [List.length_append, List.length_append, List.length_take, List.length_drop,
      vecF64ToList_length, haL, Nat.min_eq_left hkle, Nat.add_sub_of_le hk]
  refine ⟨hNewR, hNewA, fun idx => ?_⟩
  rw [array64_splice_vecF64_getD (hrL.symm ▸ hk) (hrL.symm ▸ idx.isLt),
    array64_splice_vecF64_getD (haL.symm ▸ hk) (haL.symm ▸ idx.isLt)]
  by_cases hmid : k ≤ idx.val ∧ idx.val < k + 2 ^ d
  · simp only [hmid, and_self, ↓reduceIte]
    let l : Fin (2 ^ d) := ⟨idx.val - k, Nat.sub_lt_left_of_lt_add hmid.1 hmid.2⟩
    have hidxEq : k + l.val = idx.val := Nat.add_sub_of_le hmid.1
    have hprev := hrows idx
    have hnot : ¬(idx.val < k) := Nat.not_lt.mpr hmid.1
    simp only [hnot, ↓reduceIte] at hprev
    have hp := vecFloatRel2_lane UnpackedFloat.mul d _ vbj vp hpRel l.val
    have hr := vecFloatRel2_lane UnpackedFloat.sub d _ vp vr' hrRel l.val
    have ha := vecFloatRel2_lane UnpackedFloat.add d _ _ va' haRel l.val
    rw [lane_vecF64OfList_slice (hxjL.symm ▸ hk) l.isLt, hvbj l, hidxEq] at hp
    rw [lane_vecF64OfList_slice (hrL.symm ▸ hk) l.isLt, hidxEq] at hr
    rw [lane_vecF64OfList_slice (haL.symm ▸ hk) l.isLt, vecF64Map_lane, hidxEq] at ha
    have hxEq : xjWs.getD idx.val 0#64 = xjWs[idx.val]'(hxjL.symm ▸ idx.isLt) :=
      (getElem_eq_getD xjWs 0#64 (hxjL.symm ▸ idx.isLt) rfl).symm
    have hstep := primalResRowComp_step hnnzM hMy0 hMX0 hMβ0 hMyBd hMXBd hMβBd
      (hxEq.symm ▸ (hxjGet idx.val idx.isLt).1) hbF
      (by rw [hxEq, (hxjGet idx.val idx.isLt).2]; exact hxBd idx)
      (hbVal.symm ▸ hbBd) hprev hp hr ha
    rw [hxEq, (hxjGet idx.val idx.isLt).2, hbVal] at hstep
    rw [rangeSum_step (Nat.zero_le j) hj, r_sub_sub_eq]
    exact hstep
  · simp only [hmid, ↓reduceIte]
    have hprev := hrows idx
    by_cases hlt : idx.val < k
    · have hlt2 : idx.val < k + 2 ^ d := Nat.lt_of_lt_of_le hlt (Nat.le_add_right k (2 ^ d))
      simp only [hlt, hlt2, ↓reduceIte] at hprev ⊢; exact hprev
    · have hnot2 : ¬(idx.val < k + 2 ^ d) := fun h => hmid ⟨Nat.le_of_not_lt hlt, h⟩
      simp only [hlt, hnot2, ↓reduceIte] at hprev ⊢; exact hprev

/-! ## 2. Pure Rump Fit, Regularizer, & Final `P_hi` Accuracy Lemmas -/

/-- Completeness-enriched Rump coefficient predicate for `bwen_primal_upper`. -/
@[expose] public def PrimalRumpCoeffsComp (nnz : Nat) (coeff_hi eta_term_hi : BitVec 64) : Prop :=
  f64IsFinite coeff_hi = true ∧ f64IsFinite eta_term_hi = true ∧
  PrimalRumpCoeffs nnz coeff_hi eta_term_hi ∧
  (0 < nnz →
    0 ≤ f64ValRat coeff_hi ∧
    f64ValRat coeff_hi ≤ (5 / 2) * ((nnz + 1 : Nat) : Rat) * u64 ∧
    0 ≤ f64ValRat eta_term_hi ∧
    f64ValRat eta_term_hi ≤ 7 * (nnz : Rat) * eta64)

public theorem primalComp_rump_coeffs_bounds {nnz : Nat}
    {ku_hi two_ku_hi denom_lo coeff_hi eta_term_hi : BitVec 64}
    (hnnz1 : 1 ≤ nnz) (hnnzM : nnz ≤ bwenMaxDim)
    (hkuGe : ((nnz + 1 : Nat) : Rat) * u64 ≤ f64ValRat ku_hi)
    (hkuLe : f64ValRat ku_hi ≤ ((nnz + 1 : Nat) : Rat) * u64 +
      4 * u64 * (((nnz + 1 : Nat) : Rat) * u64) + 4 * eta64)
    (h2kuGe : 2 * f64ValRat ku_hi ≤ f64ValRat two_ku_hi)
    (h2kuLe : f64ValRat two_ku_hi ≤ 2 * f64ValRat ku_hi +
      4 * u64 * (2 * f64ValRat ku_hi) + 4 * eta64)
    (hdenGe : 1 - f64ValRat two_ku_hi - 4 * u64 * (1 - f64ValRat two_ku_hi) - 4 * eta64 ≤
      f64ValRat denom_lo)
    (hcoeffGe : f64ValRat ku_hi / f64ValRat denom_lo ≤ f64ValRat coeff_hi)
    (hcoeffLe : f64ValRat coeff_hi ≤ f64ValRat ku_hi / f64ValRat denom_lo +
      4 * u64 * (f64ValRat ku_hi / f64ValRat denom_lo) + 4 * eta64)
    (hetaGe : (nnz : Rat) * (2 * eta64) ≤ f64ValRat eta_term_hi)
    (hetaLe : f64ValRat eta_term_hi ≤ (nnz : Rat) * (2 * eta64) +
      4 * u64 * ((nnz : Rat) * (2 * eta64)) + 4 * eta64) :
    (3 : Rat) / 4 ≤ f64ValRat denom_lo ∧
    0 ≤ f64ValRat coeff_hi ∧
    f64ValRat coeff_hi ≤ (5 / 2) * ((nnz + 1 : Nat) : Rat) * u64 ∧
    0 ≤ f64ValRat eta_term_hi ∧
    f64ValRat eta_term_hi ≤ 7 * (nnz : Rat) * eta64 := by
  have h1le : (1 : Rat) ≤ ((nnz + 1 : Nat) : Rat) :=
    Rat.natCast_le_natCast.mpr (Nat.succ_le_succ (Nat.zero_le nnz))
  have h1leN : (1 : Rat) ≤ (nnz : Rat) := Rat.natCast_le_natCast.mpr hnnz1
  have hku32 : ((nnz + 1 : Nat) : Rat) * u64 ≤ pow2Z (-32) := by
    rw [Rat.natCast_add, show ((1 : Nat) : Rat) = 1 from rfl]; exact r_dim1_u64 hnnzM
  have hkuNN0 : 0 ≤ ((nnz + 1 : Nat) : Rat) * u64 := r_mn r_nn r_u64_nn
  have he4Le : 4 * eta64 ≤ (1 / 8) * (((nnz + 1 : Nat) : Rat) * u64) := by
    have h1 : 4 * eta64 ≤ (1 / 8) * u64 := by
      have hA : 4 * eta64 ≤ pow2Z (-56) := r_eta_mul_le_p2 4 2 (-56) rfl rfl
      have hB : pow2Z (-56) = (1 / 8) * u64 := by
        unfold u64; rw [show (-56 : Int) = -(3 : Nat) + (-53) from of_decide_eq_true rfl,
          pow2Z_add, pow2Z_neg, pow2Z_ofNat_eq 3, show ((2 ^ 3 : Nat) : Rat) = 8 from rfl]
      exact hB ▸ hA
    rw [← Rat.mul_assoc, Rat.mul_comm (1 / 8 : Rat), Rat.mul_assoc]
    exact r_tr h1 (r_le_scale h1le (r_mn (r_qnn 1 8 rfl) r_u64_nn))
  have hkuNN : 0 ≤ f64ValRat ku_hi := r_tr hkuNN0 hkuGe
  have hkuUp : f64ValRat ku_hi ≤ (5 / 4) * (((nnz + 1 : Nat) : Rat) * u64) := by
    have h1 := r_tr hkuLe (r_add3_le Rat.le_refl (r_mr u64_4_le_16 hkuNN0) he4Le)
    rw [r_one_add_mul, ← Rat.add_mul, r_nadd_q 1 1 16 17 rfl] at h1
    exact r_tr h1 (r_mr (r_qadd_q_le 17 16 1 8 5 4 rfl) hkuNN0)
  have h2kuNN : 0 ≤ f64ValRat two_ku_hi := r_tr (r_mn (r_n0 2) hkuNN) h2kuGe
  have h2kuTiny : f64ValRat two_ku_hi ≤ (1 : Rat) / 8 := by
    have h1 := r_tr h2kuLe (r_add3_le Rat.le_refl (r_mr u64_4_le_16 (r_mn (r_n0 2) hkuNN)) he4Le)
    rw [r_one_add_mul, r_nadd_q 1 1 16 17 rfl] at h1
    have h2 : (17 / 16) * (2 * f64ValRat ku_hi) ≤ (85 / 32) * (((nnz + 1 : Nat) : Rat) * u64) := by
      have hA := r_ml (r_ml hkuUp (r_n0 2)) (r_qnn 17 16 rfl)
      rwa [show (17 / 16 : Rat) * (2 * (5 / 4 * (((nnz + 1 : Nat) : Rat) * u64))) =
        ((17 / 16) * (5 / 2)) * (((nnz + 1 : Nat) : Rat) * u64) by
          rw [← Rat.mul_assoc 2 (5 / 4), show (2 : Rat) * (5 / 4) = 5 / 2 by
            rw [Rat.mul_comm 2 (5 / 4)]; exact r_qmul_n_q 5 4 2 5 2 rfl]; ac_rfl,
        r_qmul_q 17 16 5 2 85 32 rfl] at hA
    have h3 := r_tr h1 (r_ar h2)
    rw [← Rat.add_mul, r_qadd_q 85 32 1 8 89 32 rfl] at h3
    exact r_tr h3 (r_tr (r_ml (r_tr hku32 (p2_le_frac (-32) 12 1 32 rfl rfl)) (r_qnn 89 32 rfl))
      (r_qmul_q_le 89 32 1 32 1 8 rfl))
  have hden34 : (3 : Rat) / 4 ≤ f64ValRat denom_lo :=
    r_one_sub_round_ge_3_4 h2kuNN h2kuTiny hdenGe
  have hdenPos : 0 < f64ValRat denom_lo := r_lt_le (r_qpos 3 4 rfl) hden34
  have hdivNN : 0 ≤ f64ValRat ku_hi / f64ValRat denom_lo := rat_div_nonneg hkuNN hdenPos
  have hd1 : f64ValRat ku_hi / f64ValRat denom_lo ≤ (4 / 3) * f64ValRat ku_hi :=
    r_div_le_mul_of_ge hkuNN hdenPos
      (r_tr (r_le_of_eq (r_qmul_q_n 4 3 3 4 1 rfl).symm) (r_ml hden34 (r_qnn 4 3 rfl)))
  have hcoeffNN : 0 ≤ f64ValRat coeff_hi := r_tr hdivNN hcoeffGe
  have hcoeffBd : f64ValRat coeff_hi ≤ (5 / 2) * ((nnz + 1 : Nat) : Rat) * u64 := by
    have h1 := r_tr hcoeffLe (r_add3_le Rat.le_refl (r_mr u64_4_le_16 hdivNN) he4Le)
    rw [r_one_add_mul, r_nadd_q 1 1 16 17 rfl] at h1
    have h2 : f64ValRat ku_hi / f64ValRat denom_lo ≤ (5 / 3) * (((nnz + 1 : Nat) : Rat) * u64) := by
      have hA := r_tr hd1 (r_ml hkuUp (r_qnn 4 3 rfl))
      rwa [← Rat.mul_assoc, r_qmul_q 4 3 5 4 5 3 rfl] at hA
    have h3 := r_tr h1 (r_ar (r_ml h2 (r_qnn 17 16 rfl)))
    rw [← Rat.mul_assoc, r_qmul_q 17 16 5 3 85 48 rfl, ← Rat.add_mul] at h3
    rw [Rat.mul_assoc]
    exact r_tr h3 (r_mr (r_qadd_q_le 85 48 1 8 5 2 rfl) hkuNN0)
  have hneNN : 0 ≤ (nnz : Rat) * (2 * eta64) := r_mn r_nn (r_mn r_nn r_eta_nn)
  have hetaUb : f64ValRat eta_term_hi ≤ 7 * (nnz : Rat) * eta64 := by
    have h4e : 4 * eta64 ≤ 4 * ((nnz : Rat) * eta64) := r_ml (r_le_scale h1leN r_eta_nn) r_nn
    have h1 := r_tr hetaLe (r_add3_le Rat.le_refl (r_mr u64_4_le_16 hneNN) h4e)
    rw [show (nnz : Rat) * (2 * eta64) = 2 * ((nnz : Rat) * eta64) by ac_rfl,
      ← Rat.mul_assoc (1 / 16), ← Rat.add_mul, ← Rat.add_mul,
      r_qmul_n_q 1 16 2 1 8 rfl, r_nadd_q 2 1 8 17 rfl, r_qadd_n 17 8 4 49 rfl] at h1
    rw [Rat.mul_assoc]
    exact r_tr h1 (r_mr (r_qle_n 49 8 7 rfl) (r_mn r_nn r_eta_nn))
  exact ⟨hden34, hcoeffNN, hcoeffBd, r_tr hneNN hetaGe, hetaUb⟩

public theorem primalComp_pre_rump {nnz : Nat} {ku_hi : BitVec 64}
    (_hnnz1 : 1 ≤ nnz) (hnnzM : nnz ≤ bwenMaxDim)
    (hkuGe : ((nnz + 1 : Nat) : Rat) * u64 ≤ f64ValRat ku_hi)
    (hkuLe : f64ValRat ku_hi ≤ ((nnz + 1 : Nat) : Rat) * u64 +
      4 * u64 * (((nnz + 1 : Nat) : Rat) * u64) + 4 * eta64) :
    0 ≤ f64ValRat ku_hi ∧
    (2 * f64ValRat ku_hi).abs ≤ pow2Z 950 ∧
    (∀ two_ku_hi : BitVec 64,
      2 * f64ValRat ku_hi ≤ f64ValRat two_ku_hi →
      f64ValRat two_ku_hi ≤ 2 * f64ValRat ku_hi + 4 * u64 * (2 * f64ValRat ku_hi) + 4 * eta64 →
      f64ValRat two_ku_hi ≤ (1 : Rat) / 2 ∧
      (1 - f64ValRat two_ku_hi).abs ≤ pow2Z 950 ∧
      (∀ denom_lo : BitVec 64,
        1 - f64ValRat two_ku_hi - 4 * u64 * (1 - f64ValRat two_ku_hi) - 4 * eta64 ≤
          f64ValRat denom_lo →
        (1 : Rat) / 4 ≤ f64ValRat denom_lo ∧
        (f64ValRat ku_hi / f64ValRat denom_lo).abs ≤ pow2Z 950)) := by
  have hku32 : ((nnz + 1 : Nat) : Rat) * u64 ≤ pow2Z (-32) := by
    rw [Rat.natCast_add, show ((1 : Nat) : Rat) = 1 from rfl]; exact r_dim1_u64 hnnzM
  have he4 : 4 * eta64 ≤ pow2Z (-32) := r_eta_mul_le_p2 4 2 (-32) rfl rfl
  have hkuNN0 : 0 ≤ ((nnz + 1 : Nat) : Rat) * u64 := r_mn r_nn r_u64_nn
  have hkuNN : 0 ≤ f64ValRat ku_hi := r_tr hkuNN0 hkuGe
  have hku3 : f64ValRat ku_hi ≤ pow2Z (-30) := by
    have h1 := r_tr hkuLe (r_add3_le Rat.le_refl (r_mr u64_4_le_one_div_8 hkuNN0) he4)
    rw [r_one_add_mul, r_nadd_q 1 1 8 9 rfl] at h1
    have hA : (9 / 8) * (((nnz + 1 : Nat) : Rat) * u64) ≤ pow2Z (-31) :=
      r_tr (r_ml hku32 (r_qnn 9 8 rfl))
        (r_tr (r_mr (r_qle_n 9 8 2 rfl) (Rat.le_of_lt (pow2Z_pos (-32))))
          (p2_nat_mul_le 2 1 (-32) (-31) rfl rfl))
    exact r_tr h1 (p2_sum_le (k := -31) hA Rat.le_refl rfl rfl rfl)
  have h2ku29 : 2 * f64ValRat ku_hi ≤ pow2Z (-29) :=
    r_tr (r_ml hku3 r_nn) (p2_nat_mul_le 2 1 (-30) (-29) rfl rfl)
  refine ⟨hkuNN, by rw [r_abs_nn (r_mn (r_n0 2) hkuNN)]; exact r_tr h2ku29 (p2_le rfl),
    fun two_ku_hi h2kuGe h2kuLe => ?_⟩
  have h2kuNN : 0 ≤ f64ValRat two_ku_hi := r_tr (r_mn (r_n0 2) hkuNN) h2kuGe
  have h2ku8 : f64ValRat two_ku_hi ≤ (1 : Rat) / 8 := by
    have h1 := r_tr h2kuLe
      (r_add3_le Rat.le_refl (r_mr u64_4_le_one_div_8 (r_mn (r_n0 2) hkuNN)) he4)
    rw [r_one_add_mul, r_nadd_q 1 1 8 9 rfl] at h1
    have hA : (9 / 8) * (2 * f64ValRat ku_hi) ≤ pow2Z (-28) :=
      r_tr (r_ml h2ku29 (r_qnn 9 8 rfl))
        (r_tr (r_mr (r_qle_n 9 8 2 rfl) (Rat.le_of_lt (pow2Z_pos (-29))))
          (p2_nat_mul_le 2 1 (-29) (-28) rfl rfl))
    exact r_tr h1 (r_tr (p2_sum_le (k := -28) hA Rat.le_refl rfl rfl (c := -27) rfl)
      (p2_le_frac (-27) 12 1 8 rfl rfl))
  have h2kuHalf : f64ValRat two_ku_hi ≤ (1 : Rat) / 2 := r_tr h2ku8 (r_qle 1 8 1 2 rfl)
  have h1mNN : 0 ≤ 1 - f64ValRat two_ku_hi := r_sub_nn (r_tr h2kuHalf (r_qle_n 1 2 1 rfl))
  refine ⟨h2kuHalf,
    by rw [r_abs_nn h1mNN]; exact r_tr (r_sub_le_self h2kuNN) (p2_one_le rfl),
    fun denom_lo hdenGe => ?_⟩
  have hden34 : (3 : Rat) / 4 ≤ f64ValRat denom_lo := r_one_sub_round_ge_3_4 h2kuNN h2ku8 hdenGe
  have hdenQ : (1 : Rat) / 4 ≤ f64ValRat denom_lo := r_tr (r_qle 1 4 3 4 rfl) hden34
  have hdenPos : 0 < f64ValRat denom_lo := r_lt_le (r_qpos 1 4 rfl) hdenQ
  have hdivLe : f64ValRat ku_hi / f64ValRat denom_lo ≤ 4 * f64ValRat ku_hi :=
    r_div_le_mul_of_ge hkuNN hdenPos
      (r_tr (r_le_of_eq (r_nmul_q 4 1 4 1 rfl).symm) (r_ml hdenQ r_nn))
  exact ⟨hdenQ, by
    rw [r_abs_nn (rat_div_nonneg hkuNN hdenPos)]
    exact r_tr hdivLe (r_tr (r_ml hku3 r_nn) (p2_nat_mul_le 4 2 (-30) 950 rfl rfl))⟩

/-- Per-row magnitude & error bounds before and after `r_abs_hi` in Loop 4. -/
public theorem primalComp_row_rAbs_ub {p nnz : Nat} {exactR M_y M_X M_β : Rat}
    {rBit aBit coeff_hi eta_term_hi : BitVec 64}
    (hp1 : 1 ≤ p) (hpM : p ≤ bwenMaxDim) (hnnzLe : nnz ≤ p)
    (hMy0 : 0 ≤ M_y) (hMX0 : 0 ≤ M_X) (hMβ0 : 0 ≤ M_β)
    (hMyBd : M_y ≤ pow2Z 200) (hMXBd : M_X ≤ pow2Z 200) (hMβBd : M_β ≤ pow2Z 200)
    (hRow : PrimalResRowComp rBit aBit nnz exactR M_y M_X M_β)
    (hExBd : exactR.abs ≤ M_y + (p : Rat) * M_X * M_β)
    (hCoeffs : PrimalRumpCoeffsComp nnz coeff_hi eta_term_hi)
    (hnnzPos : 0 < nnz) :
    let M_r := M_y + (p : Rat) * M_X * M_β
    (f64ValRat coeff_hi * f64ValRat aBit).abs ≤ pow2Z 950 ∧
    (∀ ca : BitVec 64,
      f64ValRat coeff_hi * f64ValRat aBit ≤ f64ValRat ca →
      f64ValRat ca ≤ f64ValRat coeff_hi * f64ValRat aBit +
        4 * u64 * (f64ValRat coeff_hi * f64ValRat aBit).abs + 4 * eta64 →
      (f64ValRat ca + f64ValRat eta_term_hi).abs ≤ pow2Z 950 ∧
      (∀ err_i : BitVec 64,
        f64ValRat ca + f64ValRat eta_term_hi ≤ f64ValRat err_i →
        f64ValRat err_i ≤ f64ValRat ca + f64ValRat eta_term_hi +
          4 * u64 * (f64ValRat ca + f64ValRat eta_term_hi).abs + 4 * eta64 →
        ((f64ValRat rBit).abs + f64ValRat err_i).abs ≤ pow2Z 950 ∧
        (∀ rAbsHi : BitVec 64,
          (f64ValRat rBit).abs + f64ValRat err_i ≤ f64ValRat rAbsHi →
          f64ValRat rAbsHi ≤ (f64ValRat rBit).abs + f64ValRat err_i +
            4 * u64 * ((f64ValRat rBit).abs + f64ValRat err_i).abs + 4 * eta64 →
          0 ≤ f64ValRat rAbsHi ∧
          exactR.abs ≤ f64ValRat rAbsHi ∧
          f64ValRat rAbsHi ≤ exactR.abs + 20 * ((p : Rat) + 1) * u64 * M_r +
            28 * ((p : Rat) + 1) * eta64 ∧
          (f64ValRat rAbsHi * f64ValRat rAbsHi).abs ≤ pow2Z 950))) := by
  intro M_r
  rcases hRow with ⟨Sp, Pabs, hrF, haF, hPnn, hSpAbs, hPbd, _, haNN, hsErr, haLo, haHi, hprod⟩
  rcases hCoeffs with ⟨hcoeffF, hetaF, hC_sound, hC_ub⟩
  obtain ⟨hcNN, hcUb, heNN, heUb⟩ := hC_ub hnnzPos
  have hMrNN : 0 ≤ M_r := r_an hMy0 (r_mn (r_mn r_nn hMX0) hMβ0)
  have hp1NN : 0 ≤ (p : Rat) + 1 := r_an r_nn r_nn
  have h1leP : (1 : Rat) ≤ (p : Rat) := Rat.natCast_le_natCast.mpr hp1
  have hpuNN : 0 ≤ ((p : Rat) + 1) * u64 := r_mn hp1NN r_u64_nn
  have hpeNN : 0 ≤ ((p : Rat) + 1) * eta64 := r_mn hp1NN r_eta_nn
  have hpEtaNN : 0 ≤ (p : Rat) * eta64 := r_mn r_nn r_eta_nn
  have hMr430 : M_r ≤ pow2Z 430 := by
    have hXB : M_X * M_β ≤ pow2Z 400 := p2_mul_le hMX0 hMβ0 hMXBd hMβBd rfl
    have hpXB : (p : Rat) * M_X * M_β ≤ pow2Z 420 := by
      rw [Rat.mul_assoc]; exact p2_mul_le r_nn (r_mn hMX0 hMβ0) (r_dim20 hpM) hXB rfl
    exact p2_sum_le (k := 420) hMyBd hpXB rfl rfl rfl
  have h1u : 1 + u64 ≤ (6 : Rat) / 5 := by
    have := r_al (c := 1) (p2_le_frac (-53) 12 1 5 rfl rfl)
    rwa [r_nadd_q 1 1 5 6 rfl] at this
  have hnnzR : (nnz : Rat) ≤ (p : Rat) := Rat.natCast_le_natCast.mpr hnnzLe
  have hp1R : ((nnz + 1 : Nat) : Rat) ≤ (p : Rat) + 1 := by
    rw [Rat.natCast_add, show ((1 : Nat) : Rat) = 1 from rfl]; exact r_ar hnnzR
  have hpu32 : ((p : Rat) + 1) * u64 ≤ pow2Z (-32) := r_dim1_u64 hpM
  have hpEta : (p : Rat) * eta64 ≤ pow2Z (-1055) := r_dim_eta hpM
  have hpe1054 : ((p : Rat) + 1) * eta64 ≤ pow2Z (-1054) := r_dim1_eta hpM
  have hPabsLe : Pabs ≤ (6 / 5) * M_r + (p : Rat) * eta64 := by
    have hTermNN : 0 ≤ (1 + u64) * (M_X * M_β) + eta64 :=
      r_an (r_mn (r_an r_nn r_u64_nn) (r_mn hMX0 hMβ0)) r_eta_nn
    have h1 := r_tr hPbd (r_al (r_mr hnnzR hTermNN))
    rw [Rat.mul_add] at h1
    have h2 : M_y ≤ (6 / 5) * M_y := r_le_scale (r_qle 5 5 6 5 rfl |> fun h => by
      rwa [r_qeq_n 5 5 1 rfl] at h) hMy0
    have h3 : (p : Rat) * ((1 + u64) * (M_X * M_β)) ≤ (6 / 5) * ((p : Rat) * M_X * M_β) := by
      rw [show (p : Rat) * ((1 + u64) * (M_X * M_β)) = (1 + u64) * ((p : Rat) * M_X * M_β) by
        ac_rfl]
      exact r_mr h1u (r_mn (r_mn r_nn hMX0) hMβ0)
    have h4 := r_tr h1 (r_add_le h2 (r_ar h3))
    rwa [← Rat.add_assoc, ← Rat.mul_add] at h4
  have hpow54 : ratPow (1 + u64) nnz ≤ (5 : Rat) / 4 :=
    ratPow_one_add_u64_le_5_4 (Nat.le_trans hnnzLe hpM)
  have haUb : f64ValRat aBit ≤ (3 / 2) * M_r + 2 * (p : Rat) * eta64 := by
    have h1 := r_tr haHi (r_tr (r_mr hpow54 hPnn) (r_ml hPabsLe (r_qnn 5 4 rfl)))
    rw [Rat.mul_add (5 / 4 : Rat), ← Rat.mul_assoc (5 / 4 : Rat)] at h1
    rw [Rat.mul_assoc 2]
    exact r_tr h1 (r_add_le (r_mr (r_qmul_q_le 5 4 6 5 3 2 rfl) hMrNN)
      (r_mr (r_qle_n 5 4 2 rfl) hpEtaNN))
  have hcUbP : f64ValRat coeff_hi ≤ (5 / 2) * ((p : Rat) + 1) * u64 :=
    r_tr hcUb (r_mr (r_ml hp1R (r_qnn 5 2 rfl)) r_u64_nn)
  have hcaProd : f64ValRat coeff_hi * f64ValRat aBit ≤
      4 * ((p : Rat) + 1) * u64 * M_r + (p : Rat) * eta64 := by
    have h1 := rat_mul_le_mul hcNN haNN hcUbP haUb
    rw [Rat.mul_add ((5 / 2) * ((p : Rat) + 1) * u64)] at h1
    have hA : (5 / 2) * ((p : Rat) + 1) * u64 * ((3 / 2) * M_r) ≤
        4 * ((p : Rat) + 1) * u64 * M_r := by
      rw [show (5 / 2) * ((p : Rat) + 1) * u64 * ((3 / 2) * M_r) =
          ((5 / 2) * (3 / 2)) * (((p : Rat) + 1) * u64 * M_r) by ac_rfl,
        show 4 * ((p : Rat) + 1) * u64 * M_r = 4 * (((p : Rat) + 1) * u64 * M_r) by ac_rfl]
      exact r_mr (r_qmul_q_le_n 5 2 3 2 4 rfl) (r_mn hpuNN hMrNN)
    have hB : (5 / 2) * ((p : Rat) + 1) * u64 * (2 * (p : Rat) * eta64) ≤ (p : Rat) * eta64 := by
      have hc : 5 * (((p : Rat) + 1) * u64) ≤ 1 :=
        r_tr (r_ml (r_tr hpu32 (p2_le_frac (-32) 12 1 32 rfl rfl)) r_nn)
          (by rw [Rat.mul_comm 5 (1 / 32)]; exact r_qmul_n_le 1 32 5 1 rfl)
      rw [show (5 / 2) * ((p : Rat) + 1) * u64 * (2 * (p : Rat) * eta64) =
        (((5 / 2) * 2) * (((p : Rat) + 1) * u64)) * ((p : Rat) * eta64) by ac_rfl,
        r_qmul_n 5 2 2 5 rfl]
      exact r_scale_le hc hpEtaNN
    exact r_tr h1 (r_add_le hA hB)
  have h435 : 4 * ((p : Rat) + 1) * u64 * M_r + (p : Rat) * eta64 ≤ pow2Z 435 := by
    have hA : 4 * ((p : Rat) + 1) * u64 * M_r ≤ pow2Z 430 := by
      rw [show 4 * ((p : Rat) + 1) * u64 * M_r = (4 * (((p : Rat) + 1) * u64)) * M_r by ac_rfl]
      have hc : 4 * (((p : Rat) + 1) * u64) ≤ 1 :=
        r_tr (r_ml (r_tr hpu32 (p2_le_frac (-32) 12 1 4 rfl rfl)) r_nn)
          (r_le_of_eq (r_nmul_q 4 1 4 1 rfl))
      exact r_tr (r_scale_le hc hMrNN) hMr430
    exact p2_sum_le (k := 430) hA (r_tr hpEta (p2_le (b := 430) rfl)) rfl rfl rfl
  have hcaAbs950 : (f64ValRat coeff_hi * f64ValRat aBit).abs ≤ pow2Z 950 := by
    rw [r_abs_nn (r_mn hcNN haNN)]; exact r_tr (r_tr hcaProd h435) (p2_le rfl)
  refine ⟨hcaAbs950, fun ca hcaGe hcaLe => ?_⟩
  rw [r_abs_nn (r_mn hcNN haNN)] at hcaLe
  have hcaNN : 0 ≤ f64ValRat ca := r_tr (r_mn hcNN haNN) hcaGe
  have h4eP : 4 * eta64 ≤ 4 * (((p : Rat) + 1) * eta64) :=
    r_ml (r_le_scale (r_le_add_l r_nn) r_eta_nn) r_nn
  have hcaUb : f64ValRat ca ≤ 5 * ((p : Rat) + 1) * u64 * M_r + 6 * ((p : Rat) + 1) * eta64 := by
    have h1 := r_tr hcaLe (r_add3_le Rat.le_refl (r_mr u64_4_le_one_div_8 (r_mn hcNN haNN)) h4eP)
    rw [r_one_add_mul, r_nadd_q 1 1 8 9 rfl] at h1
    have h2 := r_tr h1 (r_ar (r_ml hcaProd (r_qnn 9 8 rfl)))
    rw [Rat.mul_add (9 / 8 : Rat), Rat.add_assoc] at h2
    have hA : (9 / 8) * (4 * ((p : Rat) + 1) * u64 * M_r) ≤ 5 * ((p : Rat) + 1) * u64 * M_r := by
      rw [show (9 / 8 : Rat) * (4 * ((p : Rat) + 1) * u64 * M_r) =
          ((9 / 8) * 4) * (((p : Rat) + 1) * u64 * M_r) by ac_rfl,
        show 5 * ((p : Rat) + 1) * u64 * M_r = 5 * (((p : Rat) + 1) * u64 * M_r) by ac_rfl]
      exact r_mr (r_qmul_n_le 9 8 4 5 rfl) (r_mn hpuNN hMrNN)
    have hB : (9 / 8) * ((p : Rat) * eta64) + 4 * (((p : Rat) + 1) * eta64) ≤
        6 * ((p : Rat) + 1) * eta64 := by
      have hB1 : (9 / 8) * ((p : Rat) * eta64) ≤ 2 * (((p : Rat) + 1) * eta64) :=
        r_tr (r_mr (r_qle_n 9 8 2 rfl) hpEtaNN) (r_ml (r_mr (r_le_add_r r_nn) r_eta_nn) r_nn)
      have hB2 := r_ar (c := 4 * (((p : Rat) + 1) * eta64)) hB1
      rwa [← Rat.add_mul, r_nadd 2 4 6 rfl, ← Rat.mul_assoc 6] at hB2
    exact r_tr h2 (r_add_le hA hB)
  have heUbP : f64ValRat eta_term_hi ≤ 7 * ((p : Rat) + 1) * eta64 :=
    r_tr heUb (r_mr (r_ml (r_tr hnnzR (r_le_add_r r_nn)) r_nn) r_eta_nn)
  have hsumUb : f64ValRat ca + f64ValRat eta_term_hi ≤
      5 * ((p : Rat) + 1) * u64 * M_r + 13 * ((p : Rat) + 1) * eta64 := by
    have h1 := r_add_le hcaUb heUbP
    rwa [Rat.add_assoc, Rat.mul_assoc 6, Rat.mul_assoc 7, ← Rat.add_mul, r_nadd 6 7 13 rfl,
      ← Rat.mul_assoc 13] at h1
  have hsum440 : f64ValRat ca + f64ValRat eta_term_hi ≤ pow2Z 440 := by
    have hA : 5 * ((p : Rat) + 1) * u64 * M_r ≤ pow2Z 430 := by
      have hc : 5 * (((p : Rat) + 1) * u64) ≤ 1 :=
        r_tr (r_ml (r_tr hpu32 (p2_le_frac (-32) 12 1 8 rfl rfl)) r_nn)
          (by rw [Rat.mul_comm 5 (1 / 8)]; exact r_qmul_n_le 1 8 5 1 rfl)
      rw [show 5 * ((p : Rat) + 1) * u64 * M_r = (5 * (((p : Rat) + 1) * u64)) * M_r by ac_rfl]
      exact r_tr (r_scale_le hc hMrNN) hMr430
    have hB : 13 * ((p : Rat) + 1) * eta64 ≤ pow2Z 430 := by
      rw [Rat.mul_assoc 13]
      exact r_tr (r_ml hpe1054 r_nn) (p2_nat_mul_le 13 4 (-1054) 430 rfl rfl)
    exact r_tr hsumUb (p2_sum_le (k := 430) hA hB rfl rfl rfl)
  refine ⟨by rw [r_abs_nn (r_an hcaNN heNN)]; exact r_tr hsum440 (p2_le rfl),
    fun err_i herrGe herrLe => ?_⟩
  rw [r_abs_nn (r_an hcaNN heNN)] at herrLe
  have herrNN : 0 ≤ f64ValRat err_i := r_tr (r_an hcaNN heNN) herrGe
  have herrUb : f64ValRat err_i ≤
      6 * ((p : Rat) + 1) * u64 * M_r + 19 * ((p : Rat) + 1) * eta64 := by
    have h1 := r_tr herrLe (r_add3_le Rat.le_refl (r_mr u64_4_le_one_div_8 (r_an hcaNN heNN)) h4eP)
    rw [r_one_add_mul, r_nadd_q 1 1 8 9 rfl] at h1
    have h2 := r_tr h1 (r_ar (r_ml hsumUb (r_qnn 9 8 rfl)))
    rw [Rat.mul_add (9 / 8 : Rat), Rat.add_assoc] at h2
    have hA : (9 / 8) * (5 * ((p : Rat) + 1) * u64 * M_r) ≤ 6 * ((p : Rat) + 1) * u64 * M_r := by
      rw [show (9 / 8 : Rat) * (5 * ((p : Rat) + 1) * u64 * M_r) =
          ((9 / 8) * 5) * (((p : Rat) + 1) * u64 * M_r) by ac_rfl,
        show 6 * ((p : Rat) + 1) * u64 * M_r = 6 * (((p : Rat) + 1) * u64 * M_r) by ac_rfl]
      exact r_mr (r_qmul_n_le 9 8 5 6 rfl) (r_mn hpuNN hMrNN)
    have hB : (9 / 8) * (13 * ((p : Rat) + 1) * eta64) + 4 * (((p : Rat) + 1) * eta64) ≤
        19 * ((p : Rat) + 1) * eta64 := by
      rw [show (9 / 8 : Rat) * (13 * ((p : Rat) + 1) * eta64) + 4 * (((p : Rat) + 1) * eta64) =
        ((9 / 8) * 13 + 4) * (((p : Rat) + 1) * eta64) by
          rw [Rat.add_mul ((9 / 8 : Rat) * 13) 4]; ac_rfl,
        r_qmul_n_q 9 8 13 117 8 rfl, r_qadd_n 117 8 4 149 rfl, Rat.mul_assoc 19]
      exact r_mr (r_qle_n 149 8 19 rfl) hpeNN
    exact r_tr h2 (r_add_le hA hB)
  have hriDiff : (f64ValRat rBit - exactR).abs ≤
      5 * ((p : Rat) + 1) * u64 * M_r + 3 * ((p : Rat) + 1) * eta64 := by
    have hnu : (nnz : Rat) * u64 ≤ 1 / 2 :=
      r_tr (r_mr (r_tr hnnzR (r_le_add_r r_nn)) r_u64_nn)
        (r_tr hpu32 (p2_le_frac (-32) 12 1 2 rfl rfl))
    have h12lt1 : (1 : Rat) / 2 < 1 := by
      have hp : (0 : Rat) < 1 - 1 / 2 := (r_nsub_q 1 1 2 1 rfl).symm ▸ r_qpos 1 2 rfl
      have := Rat.add_lt_add_right (c := (1 : Rat) / 2).mpr hp
      rwa [Rat.zero_add, r_sub_add_cancel] at this
    have hgam := one_add_pow_sub_one_le_gamma r_u64_nn nnz (r_le_lt hnu h12lt1)
    have hden : (1 : Rat) / 2 ≤ 1 - (nnz : Rat) * u64 := by
      have := r_sub_le (Rat.le_refl (a := (1 : Rat))) hnu; rwa [r_nsub_q 1 1 2 1 rfl] at this
    have hgamLe : ratPow (1 + u64) nnz - 1 ≤ 2 * (p : Rat) * u64 := by
      have hdiv := r_div_le_mul_of_ge (r_mn (r_nn (n := nnz)) r_u64_nn)
        (r_lt_le (r_qpos 1 2 rfl) hden)
        (r_tr (r_le_of_eq (r_nmul_q 2 1 2 1 rfl).symm) (r_ml hden r_nn))
      rw [← Rat.mul_assoc] at hdiv
      exact r_tr hgam (r_tr hdiv (r_mr (r_ml hnnzR r_nn) r_u64_nn))
    have h1mu : (1 : Rat) / 2 ≤ 1 - u64 := by
      have := r_sub_le (Rat.le_refl (a := (1 : Rat))) (p2_le_frac (-53) 12 1 2 rfl rfl)
      rwa [r_nsub_q 1 1 2 1 rfl] at this
    have h1muPos : 0 < 1 - u64 := r_lt_le (r_qpos 1 2 rfl) h1mu
    have h2ge : (1 : Rat) ≤ 2 * (1 - u64) :=
      r_tr (r_le_of_eq (r_nmul_q 2 1 2 1 rfl).symm) (r_ml h1mu r_nn)
    have hinvU : u64 / (1 - u64) ≤ 2 * u64 := r_div_le_mul_of_ge r_u64_nn h1muPos h2ge
    have hinvN : (nnz : Rat) / (1 - u64) ≤ 2 * (p : Rat) :=
      r_tr (r_div_le_mul_of_ge r_nn h1muPos h2ge) (r_ml hnnzR r_nn)
    have htri := rat_abs_add_le (f64ValRat rBit - Sp) (Sp - exactR)
    rw [show f64ValRat rBit - Sp + (Sp - exactR) = f64ValRat rBit - exactR by
      simp only [Rat.sub_eq_add_neg]
      rw [show f64ValRat rBit + -Sp + (Sp + -exactR) = f64ValRat rBit + -exactR + (Sp + -Sp) by
        ac_rfl, Rat.add_neg_cancel, Rat.add_zero]] at htri
    have h1 : (f64ValRat rBit - exactR).abs ≤
        2 * ((p : Rat) + 1) * u64 * Pabs + 2 * (p : Rat) * eta64 := by
      have hA := r_tr htri (r_add_le hsErr hprod)
      rw [show (ratPow (1 + u64) nnz - 1) * Pabs +
          (u64 / (1 - u64) * Pabs + (nnz : Rat) / (1 - u64) * eta64) =
        ((ratPow (1 + u64) nnz - 1) + u64 / (1 - u64)) * Pabs + (nnz : Rat) / (1 - u64) * eta64
          by rw [Rat.add_mul]; ac_rfl] at hA
      have hB : (ratPow (1 + u64) nnz - 1) + u64 / (1 - u64) ≤ 2 * ((p : Rat) + 1) * u64 := by
        have := r_add_le hgamLe hinvU
        rwa [show 2 * (p : Rat) * u64 + 2 * u64 = 2 * ((p : Rat) + 1) * u64 by
          rw [Rat.mul_add 2, Rat.mul_one, Rat.add_mul]] at this
      exact r_tr hA (r_add_le (r_mr hB hPnn) (r_mr hinvN r_eta_nn))
    have h2 := r_ml hPabsLe (r_mn (r_n0 2) hpuNN)
    rw [Rat.mul_add (2 * (((p : Rat) + 1) * u64))] at h2
    have hA : 2 * (((p : Rat) + 1) * u64) * ((6 / 5) * M_r) ≤ 5 * ((p : Rat) + 1) * u64 * M_r := by
      rw [show 2 * (((p : Rat) + 1) * u64) * ((6 / 5) * M_r) =
          ((6 / 5) * 2) * (((p : Rat) + 1) * u64 * M_r) by ac_rfl,
        show 5 * ((p : Rat) + 1) * u64 * M_r = 5 * (((p : Rat) + 1) * u64 * M_r) by ac_rfl]
      exact r_mr (r_qmul_n_le 6 5 2 5 rfl) (r_mn hpuNN hMrNN)
    have hB : 2 * (((p : Rat) + 1) * u64) * ((p : Rat) * eta64) ≤ (p : Rat) * eta64 := by
      have hc : 2 * (((p : Rat) + 1) * u64) ≤ 1 :=
        r_tr (r_ml (r_tr hpu32 (p2_le_frac (-32) 12 1 2 rfl rfl)) r_nn)
          (r_le_of_eq (r_nmul_q 2 1 2 1 rfl))
      exact r_scale_le hc hpEtaNN
    have h3 := r_tr h1 (r_ar (by
      have h2' := r_tr h2 (r_add_le hA hB)
      rwa [← Rat.mul_assoc 2 ((p : Rat) + 1) u64] at h2'))
    rw [Rat.add_assoc, show (p : Rat) * eta64 + 2 * (p : Rat) * eta64 =
      (1 + 2) * ((p : Rat) * eta64) by rw [Rat.add_mul, Rat.one_mul]; ac_rfl,
      r_nadd 1 2 3 rfl] at h3
    rw [Rat.mul_assoc 3]
    exact r_tr h3 (r_al (r_ml (r_mr (r_le_add_r r_nn) r_eta_nn) r_nn))
  have hriAbs : (f64ValRat rBit).abs ≤ exactR.abs +
      5 * ((p : Rat) + 1) * u64 * M_r + 3 * ((p : Rat) + 1) * eta64 := by
    have htri := rat_abs_add_le (f64ValRat rBit - exactR) exactR
    rw [r_sub_add_cancel] at htri
    have h1 := r_tr htri (r_ar hriDiff)
    rwa [show 5 * ((p : Rat) + 1) * u64 * M_r + 3 * ((p : Rat) + 1) * eta64 + exactR.abs =
      exactR.abs + 5 * ((p : Rat) + 1) * u64 * M_r + 3 * ((p : Rat) + 1) * eta64 by ac_rfl] at h1
  have hArgExact : (f64ValRat rBit).abs + f64ValRat err_i ≤
      exactR.abs + 11 * ((p : Rat) + 1) * u64 * M_r + 22 * ((p : Rat) + 1) * eta64 := by
    have h1 := r_add_le hriAbs herrUb
    rwa [show exactR.abs + 5 * ((p : Rat) + 1) * u64 * M_r + 3 * ((p : Rat) + 1) * eta64 +
        (6 * ((p : Rat) + 1) * u64 * M_r + 19 * ((p : Rat) + 1) * eta64) =
      exactR.abs + (5 + 6) * (((p : Rat) + 1) * u64 * M_r) + (3 + 19) * (((p : Rat) + 1) * eta64)
        by rw [Rat.add_mul (5 : Rat) 6, Rat.add_mul (3 : Rat) 19]; ac_rfl,
      r_nadd 5 6 11 rfl, r_nadd 3 19 22 rfl,
      show 11 * (((p : Rat) + 1) * u64 * M_r) = 11 * ((p : Rat) + 1) * u64 * M_r by ac_rfl,
      ← Rat.mul_assoc 22] at h1
  have hArg445 : (f64ValRat rBit).abs + f64ValRat err_i ≤
      2 * M_r + 22 * ((p : Rat) + 1) * eta64 := by
    have h11 : 11 * (((p : Rat) + 1) * u64) ≤ 1 :=
      r_tr (r_ml (r_tr hpu32 (p2_le_frac (-32) 12 1 16 rfl rfl)) r_nn)
        (by rw [Rat.mul_comm 11 (1 / 16)]; exact r_qmul_n_le 1 16 11 1 rfl)
    have h1 : exactR.abs + 11 * ((p : Rat) + 1) * u64 * M_r ≤ 2 * M_r := by
      rw [show 11 * ((p : Rat) + 1) * u64 * M_r = (11 * (((p : Rat) + 1) * u64)) * M_r by ac_rfl,
        r_two_mul]
      exact r_add_le hExBd (r_scale_le h11 hMrNN)
    exact r_tr hArgExact (r_ar h1)
  have hArg450 : (f64ValRat rBit).abs + f64ValRat err_i ≤ pow2Z 450 := by
    have hA : 2 * M_r ≤ pow2Z 431 := r_tr (r_ml hMr430 r_nn) (p2_nat_mul_le 2 1 430 431 rfl rfl)
    have hB : 22 * ((p : Rat) + 1) * eta64 ≤ pow2Z 431 := by
      rw [Rat.mul_assoc 22]
      exact r_tr (r_ml hpe1054 r_nn) (p2_nat_mul_le 22 5 (-1054) 431 rfl rfl)
    exact r_tr hArg445 (p2_sum_le (k := 431) hA hB rfl rfl rfl)
  have hArgNN : 0 ≤ (f64ValRat rBit).abs + f64ValRat err_i := r_an (rat_abs_nonneg _) herrNN
  refine ⟨by rw [r_abs_nn hArgNN]; exact r_tr hArg450 (p2_le rfl),
    fun rAbsHi hrabsGe hrabsLe => ?_⟩
  rw [r_abs_nn hArgNN] at hrabsLe
  have hrabsNN : 0 ≤ f64ValRat rAbsHi := r_tr hArgNN hrabsGe
  have hExLe : exactR.abs ≤ f64ValRat rAbsHi := by
    obtain ⟨ku_hi, two_ku_hi, denom_lo, hdenPos, hku, h2ku, hden, hcoeff, heta⟩ := hC_sound hnnzPos
    have hRowS := primalResRowComp_to_state
      ⟨Sp, Pabs, hrF, haF, hPnn, hSpAbs, hPbd, fun h => absurd h (Nat.ne_of_gt hnnzPos),
        haNN, hsErr, haLo, haHi, hprod⟩
    have hnnz51 : nnz + 1 < 2 ^ 51 :=
      Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.le_trans hnnzLe hpM) 1)
        (by decide : bwenMaxDim + 1 < 2 ^ 51)
    exact (primalResRowState_rump_upper hnnzPos hnnz51 hRowS hrF haF
      hku h2ku hden hdenPos (hcoeff hcoeffF) (heta hetaF) (r_tr (r_ar hcaGe) herrGe) hrabsGe).1
  have hrabsUb : f64ValRat rAbsHi ≤
      exactR.abs + 20 * ((p : Rat) + 1) * u64 * M_r + 28 * ((p : Rat) + 1) * eta64 := by
    have h4u : 4 * u64 * ((f64ValRat rBit).abs + f64ValRat err_i) ≤
        8 * ((p : Rat) + 1) * u64 * M_r + ((p : Rat) + 1) * eta64 := by
      have h1 := r_ml hArg445 (r_mn (r_n0 4) r_u64_nn)
      rw [Rat.mul_add (4 * u64) (2 * M_r)] at h1
      have hA : 4 * u64 * (2 * M_r) ≤ 8 * ((p : Rat) + 1) * u64 * M_r := by
        rw [show 4 * u64 * (2 * M_r) = (4 * 2) * (u64 * M_r) by ac_rfl, r_nmul 4 2 8 rfl,
          show 8 * ((p : Rat) + 1) * u64 * M_r = ((p : Rat) + 1) * (8 * (u64 * M_r)) by ac_rfl]
        exact r_le_scale (r_le_add_l r_nn) (r_mn r_nn (r_mn r_u64_nn hMrNN))
      have hB : 4 * u64 * (22 * ((p : Rat) + 1) * eta64) ≤ ((p : Rat) + 1) * eta64 := by
        rw [show 4 * u64 * (22 * ((p : Rat) + 1) * eta64) =
          ((4 * 22) * u64) * (((p : Rat) + 1) * eta64) by ac_rfl, r_nmul 4 22 88 rfl]
        exact r_scale_le (r_tr (r_u64_le_frac 88 7 1 1 rfl rfl rfl) (r_qle_n 1 1 1 rfl)) hpeNN
      exact r_tr h1 (r_add_le hA hB)
    have hComb := r_tr hrabsLe (r_add3_le hArgExact h4u h4eP)
    refine r_tr hComb ?_
    rw [show exactR.abs + 11 * ((p : Rat) + 1) * u64 * M_r + 22 * ((p : Rat) + 1) * eta64 +
        (8 * ((p : Rat) + 1) * u64 * M_r + ((p : Rat) + 1) * eta64) +
        4 * (((p : Rat) + 1) * eta64) =
      exactR.abs + (11 + 8) * (((p : Rat) + 1) * u64 * M_r) +
        ((22 + 1) + 4) * (((p : Rat) + 1) * eta64) by
          rw [Rat.add_mul (11 : Rat) 8, Rat.add_mul (22 + 1 : Rat) 4, Rat.add_mul (22 : Rat) 1,
            Rat.one_mul]; ac_rfl,
      r_nadd 11 8 19 rfl, r_nadd 22 1 23 rfl, r_nadd 23 4 27 rfl,
      show 20 * ((p : Rat) + 1) * u64 * M_r = 20 * (((p : Rat) + 1) * u64 * M_r) by ac_rfl,
      Rat.mul_assoc 28]
    exact r_add_le (r_al (r_mr (r_nle 19 20 rfl) (r_mn hpuNN hMrNN)))
      (r_mr (r_nle 27 28 rfl) hpeNN)
  have hsq950 : (f64ValRat rAbsHi * f64ValRat rAbsHi).abs ≤ pow2Z 950 := by
    have hrabs452 : f64ValRat rAbsHi ≤ pow2Z 452 := by
      have h1 := r_tr hrabsLe (r_add3_le Rat.le_refl (r_mr u64_4_le_one_div_8 hArgNN)
        (r_eta_mul_le_p2 4 2 450 rfl rfl))
      rw [r_one_add_mul, r_nadd_q 1 1 8 9 rfl] at h1
      have hA : (9 / 8) * ((f64ValRat rBit).abs + f64ValRat err_i) ≤ pow2Z 451 :=
        r_tr (r_ml hArg450 (r_qnn 9 8 rfl))
          (r_tr (r_mr (r_qle_n 9 8 2 rfl) (Rat.le_of_lt (pow2Z_pos 450)))
            (p2_nat_mul_le 2 1 450 451 rfl rfl))
      exact r_tr h1 (p2_sum_le (k := 451) hA Rat.le_refl rfl rfl rfl)
    rw [r_abs_nn (r_mn hrabsNN hrabsNN)]
    exact p2_mul_le hrabsNN hrabsNN hrabs452 hrabs452 rfl
  exact ⟨hrabsNN, hExLe, hrabsUb, hsq950⟩

/-- Row squaring upper bound (`f64_mul_hi rAbsHi rAbsHi`). -/
public theorem primalComp_row_sq_ub {p : Nat} {exactR M_r : Rat} {rAbsHi sq : BitVec 64}
    (_hp1 : 1 ≤ p) (hpM : p ≤ bwenMaxDim) (hMr0 : 0 ≤ M_r)
    (hExBd : exactR.abs ≤ M_r) (hrabsNN : 0 ≤ f64ValRat rAbsHi)
    (hExLe : exactR.abs ≤ f64ValRat rAbsHi)
    (hrabsUb : f64ValRat rAbsHi ≤ exactR.abs + 20 * ((p : Rat) + 1) * u64 * M_r +
      28 * ((p : Rat) + 1) * eta64)
    (hsqGe : f64ValRat rAbsHi * f64ValRat rAbsHi ≤ f64ValRat sq)
    (hsqLe : f64ValRat sq ≤ f64ValRat rAbsHi * f64ValRat rAbsHi +
      4 * u64 * (f64ValRat rAbsHi * f64ValRat rAbsHi).abs + 4 * eta64) :
    ratSq exactR ≤ f64ValRat sq ∧
    f64ValRat sq ≤ ratSq exactR +
      64 * ((p : Rat) + 1) * u64 * ratSq M_r +
      88 * ((p : Rat) + 1) * (M_r + 1) * eta64 := by
  have hp1NN : 0 ≤ (p : Rat) + 1 := r_an r_nn r_nn
  have hMr1NN : 0 ≤ M_r + 1 := r_an hMr0 r_nn
  have hpu32 : ((p : Rat) + 1) * u64 ≤ pow2Z (-32) := r_dim1_u64 hpM
  have hpe : ((p : Rat) + 1) * eta64 ≤ pow2Z (-1054) := r_dim1_eta hpM
  have hpeNN : 0 ≤ ((p : Rat) + 1) * eta64 := r_mn hp1NN r_eta_nn
  have hpuM2 : 0 ≤ ((p : Rat) + 1) * u64 * ratSq M_r := r_mn (r_mn hp1NN r_u64_nn) (ratSq_nonneg _)
  have hpeM : 0 ≤ ((p : Rat) + 1) * (M_r + 1) * eta64 := r_mn (r_mn hp1NN hMr1NN) r_eta_nn
  have hLo : ratSq exactR ≤ f64ValRat sq :=
    r_tr (rat_sq_le_sq_of_abs_le (by rw [r_abs_nn hrabsNN]; exact hExLe)) hsqGe
  let δ := 20 * ((p : Rat) + 1) * u64 * M_r + 28 * ((p : Rat) + 1) * eta64
  have hδNN : 0 ≤ δ :=
    r_an (r_mn (r_mn (r_mn r_nn hp1NN) r_u64_nn) hMr0) (r_mn (r_mn r_nn hp1NN) r_eta_nn)
  have hSq1 : f64ValRat rAbsHi * f64ValRat rAbsHi ≤
      ratSq exactR + 2 * M_r * δ + δ * δ := by
    have hm := rat_mul_le_mul hrabsNN hrabsNN hrabsUb hrabsUb
    have heq : (exactR.abs + δ) * (exactR.abs + δ) = ratSq exactR + 2 * exactR.abs * δ + δ * δ := by
      rw [Rat.add_mul exactR.abs δ, Rat.mul_add exactR.abs exactR.abs δ,
        Rat.mul_add δ exactR.abs δ, ← rat_abs_sq, r_two_mul, Rat.add_mul exactR.abs exactR.abs δ]
      unfold ratSq; ac_rfl
    rw [Rat.add_assoc exactR.abs] at hm
    rw [heq] at hm
    exact r_tr hm (r_ar (r_al (r_mr (r_ml hExBd r_nn) hδNN)))
  have h20q : 20 * (((p : Rat) + 1) * u64) ≤ (1 : Rat) / 4 :=
    r_tr (r_ml (r_tr hpu32 (p2_le_frac (-32) 12 1 128 rfl rfl)) r_nn)
      (by rw [Rat.mul_comm 20 (1 / 128)]; exact r_qmul_n_le_q 1 128 20 1 4 rfl)
  have hδSmall : δ ≤ (1 / 4) * M_r + 28 * ((p : Rat) + 1) * eta64 := by
    dsimp only [δ]
    rw [show 20 * ((p : Rat) + 1) * u64 * M_r = (20 * (((p : Rat) + 1) * u64)) * M_r by ac_rfl]
    exact r_ar (r_mr h20q hMr0)
  have hδSq : δ * δ ≤ 8 * ((p : Rat) + 1) * u64 * ratSq M_r +
      20 * ((p : Rat) + 1) * (M_r + 1) * eta64 := by
    have hm := r_ml hδSmall hδNN
    dsimp only [δ] at hm
    rw [Rat.add_mul (20 * ((p : Rat) + 1) * u64 * M_r) (28 * ((p : Rat) + 1) * eta64)
        ((1 / 4) * M_r + 28 * ((p : Rat) + 1) * eta64),
      Rat.mul_add (20 * ((p : Rat) + 1) * u64 * M_r) ((1 / 4) * M_r),
      Rat.mul_add (28 * ((p : Rat) + 1) * eta64) ((1 / 4) * M_r)] at hm
    have hT1 : 20 * ((p : Rat) + 1) * u64 * M_r * ((1 / 4) * M_r) ≤
        8 * ((p : Rat) + 1) * u64 * ratSq M_r := by
      rw [show 20 * ((p : Rat) + 1) * u64 * M_r * ((1 / 4) * M_r) =
          ((1 / 4) * 20) * (((p : Rat) + 1) * u64 * ratSq M_r) by unfold ratSq; ac_rfl,
        r_qmul_n 1 4 20 5 rfl,
        show 8 * ((p : Rat) + 1) * u64 * ratSq M_r = 8 * (((p : Rat) + 1) * u64 * ratSq M_r) by
          ac_rfl]
      exact r_mr (r_nle 5 8 rfl) hpuM2
    have hT2 : 20 * ((p : Rat) + 1) * u64 * M_r * (28 * ((p : Rat) + 1) * eta64) ≤
        7 * (((p : Rat) + 1) * (M_r * eta64)) := by
      rw [show 20 * ((p : Rat) + 1) * u64 * M_r * (28 * ((p : Rat) + 1) * eta64) =
        (28 * (20 * (((p : Rat) + 1) * u64))) * (((p : Rat) + 1) * (M_r * eta64)) by ac_rfl]
      exact r_mr (r_tr (r_ml h20q r_nn) (r_le_of_eq (r_nmul_q 28 1 4 7 rfl)))
        (r_mn hp1NN (r_mn hMr0 r_eta_nn))
    have hT3 : 28 * ((p : Rat) + 1) * eta64 * ((1 / 4) * M_r) =
        7 * (((p : Rat) + 1) * (M_r * eta64)) := by
      rw [show 28 * ((p : Rat) + 1) * eta64 * ((1 / 4) * M_r) =
        ((1 / 4) * 28) * (((p : Rat) + 1) * (M_r * eta64)) by ac_rfl, r_qmul_n 1 4 28 7 rfl]
    have hT4 : 28 * ((p : Rat) + 1) * eta64 * (28 * ((p : Rat) + 1) * eta64) ≤
        14 * (((p : Rat) + 1) * eta64) := by
      have h28h : 28 * (((p : Rat) + 1) * eta64) ≤ 1 / 2 :=
        r_tr (r_ml hpe r_nn) (r_tr (p2_nat_mul_le 28 5 (-1054) (-1049) rfl rfl)
          (p2_le_frac (-1049) 12 1 2 rfl rfl))
      rw [show 28 * ((p : Rat) + 1) * eta64 * (28 * ((p : Rat) + 1) * eta64) =
        (28 * (28 * (((p : Rat) + 1) * eta64))) * (((p : Rat) + 1) * eta64) by ac_rfl]
      exact r_mr (r_tr (r_ml h28h r_nn) (r_le_of_eq (r_nmul_q 28 1 2 14 rfl))) hpeNN
    have hT234 : 20 * ((p : Rat) + 1) * u64 * M_r * (28 * ((p : Rat) + 1) * eta64) +
        (28 * ((p : Rat) + 1) * eta64 * ((1 / 4) * M_r) +
          28 * ((p : Rat) + 1) * eta64 * (28 * ((p : Rat) + 1) * eta64)) ≤
        20 * ((p : Rat) + 1) * (M_r + 1) * eta64 := by
      rw [hT3]
      have h1 := r_add_le hT2 (r_al (c := 7 * (((p : Rat) + 1) * (M_r * eta64))) hT4)
      refine r_tr h1 ?_
      rw [show 7 * (((p : Rat) + 1) * (M_r * eta64)) +
          (7 * (((p : Rat) + 1) * (M_r * eta64)) + 14 * (((p : Rat) + 1) * eta64)) =
        (7 + 7) * (((p : Rat) + 1) * (M_r * eta64)) + 14 * (((p : Rat) + 1) * eta64) by
          rw [Rat.add_mul (7 : Rat) 7]; ac_rfl,
        r_nadd 7 7 14 rfl,
        show 14 * (((p : Rat) + 1) * (M_r * eta64)) + 14 * (((p : Rat) + 1) * eta64) =
          14 * (((p : Rat) + 1) * (M_r + 1) * eta64) by
            rw [Rat.mul_add ((p : Rat) + 1) M_r 1, Rat.mul_one,
              Rat.add_mul (((p : Rat) + 1) * M_r), Rat.mul_add 14]; ac_rfl,
        show 20 * ((p : Rat) + 1) * (M_r + 1) * eta64 =
          20 * (((p : Rat) + 1) * (M_r + 1) * eta64) by ac_rfl]
      exact r_mr (r_nle 14 20 rfl) hpeM
    rw [Rat.add_assoc (20 * ((p : Rat) + 1) * u64 * M_r * ((1 / 4) * M_r))] at hm
    exact r_tr hm (r_add_le hT1 hT234)
  have hSq2 : f64ValRat rAbsHi * f64ValRat rAbsHi ≤ ratSq exactR +
      48 * ((p : Rat) + 1) * u64 * ratSq M_r + 76 * ((p : Rat) + 1) * (M_r + 1) * eta64 := by
    have h2m : 2 * M_r * δ ≤
        40 * ((p : Rat) + 1) * u64 * ratSq M_r + 56 * ((p : Rat) + 1) * (M_r + 1) * eta64 := by
      dsimp only [δ]
      rw [Rat.mul_add (2 * M_r), show 2 * M_r * (20 * ((p : Rat) + 1) * u64 * M_r) =
          (2 * 20) * ((p : Rat) + 1) * u64 * ratSq M_r by unfold ratSq; ac_rfl,
        r_nmul 2 20 40 rfl,
        show 2 * M_r * (28 * ((p : Rat) + 1) * eta64) =
          (2 * 28) * ((p : Rat) + 1) * M_r * eta64 by ac_rfl,
        r_nmul 2 28 56 rfl]
      exact r_al (r_mr (r_ml (r_le_add_r r_nn) (r_mn r_nn hp1NN)) r_eta_nn)
    have h1 := r_tr hSq1 (r_add_le (r_al h2m) hδSq)
    rwa [show ratSq exactR +
        (40 * ((p : Rat) + 1) * u64 * ratSq M_r + 56 * ((p : Rat) + 1) * (M_r + 1) * eta64) +
        (8 * ((p : Rat) + 1) * u64 * ratSq M_r + 20 * ((p : Rat) + 1) * (M_r + 1) * eta64) =
      ratSq exactR + (40 + 8) * (((p : Rat) + 1) * u64 * ratSq M_r) +
        (56 + 20) * (((p : Rat) + 1) * (M_r + 1) * eta64) by
          rw [Rat.add_mul (40 : Rat) 8, Rat.add_mul (56 : Rat) 20]; ac_rfl,
      r_nadd 40 8 48 rfl, r_nadd 56 20 76 rfl,
      show 48 * (((p : Rat) + 1) * u64 * ratSq M_r) = 48 * ((p : Rat) + 1) * u64 * ratSq M_r by
        ac_rfl,
      show 76 * (((p : Rat) + 1) * (M_r + 1) * eta64) = 76 * ((p : Rat) + 1) * (M_r + 1) * eta64 by
        ac_rfl] at h1
  rw [r_abs_nn (r_mn hrabsNN hrabsNN)] at hsqLe
  have hExSq : ratSq exactR ≤ ratSq M_r :=
    rat_sq_le_sq_of_abs_le (by rw [r_abs_nn hMr0]; exact hExBd)
  have h4uProd : 4 * u64 * (f64ValRat rAbsHi * f64ValRat rAbsHi) ≤
      16 * ((p : Rat) + 1) * u64 * ratSq M_r + 8 * ((p : Rat) + 1) * (M_r + 1) * eta64 := by
    have h48u : 48 * (((p : Rat) + 1) * u64) ≤ 1 :=
      r_tr (r_ml (r_tr hpu32 (p2_le_frac (-32) 12 1 64 rfl rfl)) r_nn)
        (by rw [Rat.mul_comm 48 (1 / 64)]; exact r_qmul_n_le 1 64 48 1 rfl)
    have hSq3 : f64ValRat rAbsHi * f64ValRat rAbsHi ≤
        2 * ratSq M_r + 76 * ((p : Rat) + 1) * (M_r + 1) * eta64 := by
      refine r_tr hSq2 (r_ar ?_)
      rw [show 48 * ((p : Rat) + 1) * u64 * ratSq M_r = (48 * (((p : Rat) + 1) * u64)) * ratSq M_r
        by ac_rfl, r_two_mul]
      exact r_add_le hExSq (r_scale_le h48u (ratSq_nonneg _))
    have h1 := r_ml hSq3 (r_mn (r_n0 4) r_u64_nn)
    rw [Rat.mul_add (4 * u64)] at h1
    have hA : 4 * u64 * (2 * ratSq M_r) ≤ 16 * ((p : Rat) + 1) * u64 * ratSq M_r := by
      rw [show 4 * u64 * (2 * ratSq M_r) = (4 * 2) * (u64 * ratSq M_r) by ac_rfl, r_nmul 4 2 8 rfl,
        show 16 * ((p : Rat) + 1) * u64 * ratSq M_r =
          (16 * ((p : Rat) + 1)) * (u64 * ratSq M_r) by ac_rfl]
      exact r_mr (r_tr (r_nle 8 16 rfl) (by
        have := r_le_scale (r_le_add_l (a := (p : Rat)) r_nn) (r_n0 16)
        rwa [Rat.mul_comm] at this)) (r_mn r_u64_nn (ratSq_nonneg _))
    have hB : 4 * u64 * (76 * ((p : Rat) + 1) * (M_r + 1) * eta64) ≤
        8 * ((p : Rat) + 1) * (M_r + 1) * eta64 := by
      rw [show 4 * u64 * (76 * ((p : Rat) + 1) * (M_r + 1) * eta64) =
          ((4 * 76) * u64) * (((p : Rat) + 1) * (M_r + 1) * eta64) by ac_rfl, r_nmul 4 76 304 rfl,
        show 8 * ((p : Rat) + 1) * (M_r + 1) * eta64 =
          8 * (((p : Rat) + 1) * (M_r + 1) * eta64) by ac_rfl]
      exact r_mr (r_tr (r_u64_le_frac 304 9 1 1 rfl rfl rfl) (r_qle_n 1 1 8 rfl)) hpeM
    exact r_tr h1 (r_add_le hA hB)
  have h4eLe : 4 * eta64 ≤ 4 * ((p : Rat) + 1) * (M_r + 1) * eta64 := by
    have h1 : (1 : Rat) ≤ ((p : Rat) + 1) * (M_r + 1) := by
      have := rat_mul_le_mul (r_n0 1) (r_n0 1) (r_le_add_l (r_nn (n := p))) (r_le_add_l hMr0)
      rwa [Rat.one_mul] at this
    rw [show 4 * ((p : Rat) + 1) * (M_r + 1) * eta64 =
      (((p : Rat) + 1) * (M_r + 1)) * (4 * eta64) by ac_rfl]
    exact r_le_scale h1 (r_mn r_nn r_eta_nn)
  refine ⟨hLo, r_tr (r_tr hsqLe (r_add3_le hSq2 h4uProd h4eLe)) ?_⟩
  rw [show ratSq exactR + 48 * ((p : Rat) + 1) * u64 * ratSq M_r +
      76 * ((p : Rat) + 1) * (M_r + 1) * eta64 +
      (16 * ((p : Rat) + 1) * u64 * ratSq M_r + 8 * ((p : Rat) + 1) * (M_r + 1) * eta64) +
      4 * ((p : Rat) + 1) * (M_r + 1) * eta64 =
    ratSq exactR + (48 + 16) * (((p : Rat) + 1) * u64 * ratSq M_r) +
      ((76 + 8) + 4) * (((p : Rat) + 1) * (M_r + 1) * eta64) by
        rw [Rat.add_mul (48 : Rat) 16, Rat.add_mul (76 + 8 : Rat) 4, Rat.add_mul (76 : Rat) 8];
        ac_rfl,
    r_nadd 48 16 64 rfl, r_nadd 76 8 84 rfl, r_nadd 84 4 88 rfl,
    show 64 * (((p : Rat) + 1) * u64 * ratSq M_r) = 64 * ((p : Rat) + 1) * u64 * ratSq M_r by
      ac_rfl,
    show 88 * (((p : Rat) + 1) * (M_r + 1) * eta64) = 88 * ((p : Rat) + 1) * (M_r + 1) * eta64 by
      ac_rfl]
  exact Rat.le_refl

/-- Loop 4 accumulation step: `r2_hi = f64_add_hi(r2_hi, sq)` stays finite and within linear error.
-/
public theorem primalComp_r2_step {n p i : Nat} {M_r sumPrev sqV : Rat}
    {r2Old sq : BitVec 64}
    (hnM : n ≤ bwenMaxDim) (hp1 : 1 ≤ p) (hpM : p ≤ bwenMaxDim) (hi : i < n)
    (hMr0 : 0 ≤ M_r) (hMr430 : M_r ≤ pow2Z 430)
    (hSumNN : 0 ≤ sumPrev) (hSumBd : sumPrev ≤ (i : Rat) * ratSq M_r)
    (hSqNN : 0 ≤ sqV) (hSqBd : sqV ≤ ratSq M_r)
    (hr2Lo : sumPrev ≤ f64ValRat r2Old)
    (hr2Ub : f64ValRat r2Old ≤ sumPrev +
      (i : Rat) * (16 * (n : Rat) + 64 * ((p : Rat) + 1)) * u64 * ratSq M_r +
      (i : Rat) * 96 * ((p : Rat) + 1) * (M_r + 1) * eta64)
    (hsqLo : sqV ≤ f64ValRat sq)
    (hsqUb : f64ValRat sq ≤ sqV +
      64 * ((p : Rat) + 1) * u64 * ratSq M_r +
      88 * ((p : Rat) + 1) * (M_r + 1) * eta64) :
    (f64ValRat r2Old + f64ValRat sq).abs ≤ pow2Z 950 ∧
    (∀ r2New : BitVec 64,
      f64ValRat r2Old + f64ValRat sq ≤ f64ValRat r2New →
      f64ValRat r2New ≤ f64ValRat r2Old + f64ValRat sq +
        4 * u64 * (f64ValRat r2Old + f64ValRat sq).abs + 4 * eta64 →
      sumPrev + sqV ≤ f64ValRat r2New ∧
      f64ValRat r2New ≤ (sumPrev + sqV) +
        ((i + 1 : Nat) : Rat) * (16 * (n : Rat) + 64 * ((p : Rat) + 1)) * u64 * ratSq M_r +
        ((i + 1 : Nat) : Rat) * 96 * ((p : Rat) + 1) * (M_r + 1) * eta64) := by
  have _ := hp1
  have hArgNN : 0 ≤ f64ValRat r2Old + f64ValRat sq := r_an (r_tr hSumNN hr2Lo) (r_tr hSqNN hsqLo)
  have hp1NN : 0 ≤ (p : Rat) + 1 := r_an r_nn r_nn
  have hMr1NN : 0 ≤ M_r + 1 := r_an hMr0 r_nn
  have hn20 := r_dim20 hnM; have hp21 := r_dim1_21 hpM
  have hi1LeN : ((i + 1 : Nat) : Rat) ≤ (n : Rat) :=
    Rat.natCast_le_natCast.mpr (Nat.succ_le_of_lt hi)
  have hpeM : 0 ≤ ((p : Rat) + 1) * (M_r + 1) * eta64 := r_mn (r_mn hp1NN hMr1NN) r_eta_nn
  have hBigU : (n : Rat) * (16 * (n : Rat) + 64 * ((p : Rat) + 1)) * u64 ≤ 1 := by
    have h1 : 16 * (n : Rat) + 64 * ((p : Rat) + 1) ≤ pow2Z 28 :=
      p2_sum_le (k := 27)
        (r_tr (r_ml hn20 r_nn) (p2_nat_mul_le 16 4 20 27 rfl rfl))
        (r_tr (r_ml hp21 r_nn) (p2_nat_mul_le 64 6 21 27 rfl rfl)) rfl rfl rfl
    have h2 : (n : Rat) * (16 * (n : Rat) + 64 * ((p : Rat) + 1)) * u64 ≤ pow2Z (-5) :=
      p2_mul_le (r_mn r_nn (r_an (r_mn r_nn r_nn) (r_mn r_nn hp1NN))) r_u64_nn
        (p2_mul_le (c := 48) r_nn (r_an (r_mn r_nn r_nn) (r_mn r_nn hp1NN)) hn20 h1 rfl)
        Rat.le_refl rfl
    exact r_tr h2 (p2_le_one rfl)
  have hArgSum : f64ValRat r2Old + f64ValRat sq ≤ (sumPrev + sqV) +
      ((i : Rat) * (16 * (n : Rat) + 64 * ((p : Rat) + 1)) + 64 * ((p : Rat) + 1)) * u64 *
        ratSq M_r +
      ((i : Rat) * 96 + 88) * ((p : Rat) + 1) * (M_r + 1) * eta64 := by
    have h1 := r_add_le hr2Ub hsqUb
    rwa [show sumPrev + (i : Rat) * (16 * (n : Rat) + 64 * ((p : Rat) + 1)) * u64 * ratSq M_r +
        (i : Rat) * 96 * ((p : Rat) + 1) * (M_r + 1) * eta64 +
        (sqV + 64 * ((p : Rat) + 1) * u64 * ratSq M_r + 88 * ((p : Rat) + 1) * (M_r + 1) * eta64) =
      (sumPrev + sqV) +
        ((i : Rat) * (16 * (n : Rat) + 64 * ((p : Rat) + 1)) + 64 * ((p : Rat) + 1)) * u64 *
          ratSq M_r +
        ((i : Rat) * 96 + 88) * ((p : Rat) + 1) * (M_r + 1) * eta64 by
          rw [Rat.add_mul ((i : Rat) * (16 * (n : Rat) + 64 * ((p : Rat) + 1))),
            Rat.add_mul ((i : Rat) * (16 * (n : Rat) + 64 * ((p : Rat) + 1)) * u64),
            Rat.add_mul ((i : Rat) * 96 : Rat) 88,
            Rat.add_mul ((i : Rat) * 96 * ((p : Rat) + 1)),
            Rat.add_mul ((i : Rat) * 96 * ((p : Rat) + 1) * (M_r + 1))]; ac_rfl] at h1
  have hArgLe : f64ValRat r2Old + f64ValRat sq ≤
      2 * (n : Rat) * ratSq M_r +
        ((i + 1 : Nat) : Rat) * 96 * ((p : Rat) + 1) * (M_r + 1) * eta64 := by
    have hS1 : sumPrev + sqV ≤ (n : Rat) * ratSq M_r := by
      have h1 := r_add_le hSumBd hSqBd
      rw [show (i : Rat) * ratSq M_r + ratSq M_r = ((i + 1 : Nat) : Rat) * ratSq M_r by
        rw [Rat.natCast_add, show ((1 : Nat) : Rat) = 1 from rfl, Rat.add_mul, Rat.one_mul]] at h1
      exact r_tr h1 (r_mr hi1LeN (ratSq_nonneg _))
    have hS2 : ((i : Rat) * (16 * (n : Rat) + 64 * ((p : Rat) + 1)) + 64 * ((p : Rat) + 1)) * u64 *
        ratSq M_r ≤ (n : Rat) * ratSq M_r := by
      have hA : (i : Rat) * (16 * (n : Rat) + 64 * ((p : Rat) + 1)) + 64 * ((p : Rat) + 1) ≤
          (n : Rat) * (16 * (n : Rat) + 64 * ((p : Rat) + 1)) := by
        have hB := r_al (c := (i : Rat) * (16 * (n : Rat) + 64 * ((p : Rat) + 1)))
          (r_le_add_l (a := 16 * (n : Rat)) (b := 64 * ((p : Rat) + 1)) (r_mn r_nn r_nn))
        rw [show (i : Rat) * (16 * (n : Rat) + 64 * ((p : Rat) + 1)) +
            (16 * (n : Rat) + 64 * ((p : Rat) + 1)) =
          ((i + 1 : Nat) : Rat) * (16 * (n : Rat) + 64 * ((p : Rat) + 1)) by
            rw [Rat.natCast_add, show ((1 : Nat) : Rat) = 1 from rfl,
              Rat.add_mul, Rat.one_mul]] at hB
        exact r_tr hB (r_mr hi1LeN (r_an (r_mn r_nn r_nn) (r_mn r_nn hp1NN)))
      have hC := r_tr (r_mr (r_mr hA r_u64_nn) (ratSq_nonneg M_r))
        (r_scale_le hBigU (ratSq_nonneg M_r))
      exact r_tr hC (r_le_scale (Rat.natCast_le_natCast.mpr (Nat.lt_of_le_of_lt (Nat.zero_le i) hi))
        (ratSq_nonneg _))
    have hS3 : ((i : Rat) * 96 + 88) * ((p : Rat) + 1) * (M_r + 1) * eta64 ≤
        ((i + 1 : Nat) : Rat) * 96 * ((p : Rat) + 1) * (M_r + 1) * eta64 := by
      rw [show ((i : Rat) * 96 + 88) * ((p : Rat) + 1) * (M_r + 1) * eta64 =
          ((i : Rat) * 96 + 88) * (((p : Rat) + 1) * (M_r + 1) * eta64) by ac_rfl,
        show ((i + 1 : Nat) : Rat) * 96 * ((p : Rat) + 1) * (M_r + 1) * eta64 =
          ((i : Rat) * 96 + 96) * (((p : Rat) + 1) * (M_r + 1) * eta64) by
            rw [Rat.natCast_add, show ((1 : Nat) : Rat) = 1 from rfl, Rat.add_mul, Rat.one_mul];
            ac_rfl]
      exact r_mr (r_al (r_nle 88 96 rfl)) hpeM
    have h1 := r_tr hArgSum (r_add3_le hS1 hS2 hS3)
    rwa [show (n : Rat) * ratSq M_r + (n : Rat) * ratSq M_r = 2 * (n : Rat) * ratSq M_r by
      rw [Rat.mul_assoc 2, r_two_mul]] at h1
  have hArg950 : (f64ValRat r2Old + f64ValRat sq).abs ≤ pow2Z 950 := by
    rw [r_abs_nn hArgNN]
    have hA : 2 * (n : Rat) * ratSq M_r ≤ pow2Z 881 := by
      rw [Rat.mul_assoc 2]
      exact r_tr (r_ml (p2_mul_le (c := 880) r_nn (ratSq_nonneg _) hn20
        (p2_mul_le (c := 860) hMr0 hMr0 hMr430 hMr430 rfl) rfl) r_nn)
        (p2_nat_mul_le 2 1 880 881 rfl rfl)
    have hB : ((i + 1 : Nat) : Rat) * 96 * ((p : Rat) + 1) * (M_r + 1) * eta64 ≤ pow2Z 881 := by
      have h1 : ((i + 1 : Nat) : Rat) * ((p : Rat) + 1) * (M_r + 1) * eta64 ≤ pow2Z (-603) :=
        p2_mul_le (r_mn (r_mn r_nn hp1NN) hMr1NN) r_eta_nn
          (p2_mul_le (c := 472) (r_mn r_nn hp1NN) hMr1NN
            (p2_mul_le (c := 41) r_nn hp1NN (r_tr hi1LeN hn20) hp21 rfl)
            (p2_sum1 430 hMr430 (p2_one_le (b := 430) rfl) rfl rfl) rfl) Rat.le_refl rfl
      rw [show ((i + 1 : Nat) : Rat) * 96 * ((p : Rat) + 1) * (M_r + 1) * eta64 =
        96 * (((i + 1 : Nat) : Rat) * ((p : Rat) + 1) * (M_r + 1) * eta64) by ac_rfl]
      exact r_tr (r_ml h1 r_nn) (p2_nat_mul_le 96 7 (-603) 881 rfl rfl)
    exact r_tr hArgLe (p2_sum_le (k := 881) hA hB rfl rfl rfl)
  refine ⟨hArg950, fun r2New hge hle => ⟨r_tr (r_add_le hr2Lo hsqLo) hge, ?_⟩⟩
  rw [r_abs_nn hArgNN] at hle
  have h4u : 4 * u64 * (f64ValRat r2Old + f64ValRat sq) ≤
      8 * (n : Rat) * u64 * ratSq M_r + 4 * ((p : Rat) + 1) * (M_r + 1) * eta64 := by
    have h1 := r_ml hArgLe (r_mn (r_n0 4) r_u64_nn)
    rw [Rat.mul_add (4 * u64) (2 * (n : Rat) * ratSq M_r)] at h1
    have hA : 4 * u64 * (2 * (n : Rat) * ratSq M_r) = 8 * (n : Rat) * u64 * ratSq M_r := by
      rw [show 4 * u64 * (2 * (n : Rat) * ratSq M_r) =
        (4 * 2) * (n : Rat) * u64 * ratSq M_r by ac_rfl, r_nmul 4 2 8 rfl]
    have hB : 4 * u64 * (((i + 1 : Nat) : Rat) * 96 * ((p : Rat) + 1) * (M_r + 1) * eta64) ≤
        4 * ((p : Rat) + 1) * (M_r + 1) * eta64 := by
      have h384 : 384 * ((n : Rat) * u64) ≤ 4 :=
        r_tr (r_ml (r_dim_u64 hnM) r_nn)
          (r_tr (p2_nat_mul_le 384 9 (-33) 0 rfl rfl) (r_tr (p2_le_one rfl) (r_nle 1 4 rfl)))
      rw [show 4 * u64 * (((i + 1 : Nat) : Rat) * 96 * ((p : Rat) + 1) * (M_r + 1) * eta64) =
          ((4 * 96) * (((i + 1 : Nat) : Rat) * u64)) * (((p : Rat) + 1) * (M_r + 1) * eta64) by
            ac_rfl,
        r_nmul 4 96 384 rfl,
        show 4 * ((p : Rat) + 1) * (M_r + 1) * eta64 =
          4 * (((p : Rat) + 1) * (M_r + 1) * eta64) by ac_rfl]
      exact r_mr (r_tr (r_ml (r_mr hi1LeN r_u64_nn) r_nn) h384) hpeM
    rw [hA] at h1; exact r_tr h1 (r_al hB)
  have h4eLe : 4 * eta64 ≤ 4 * ((p : Rat) + 1) * (M_r + 1) * eta64 := by
    have h1 : (1 : Rat) ≤ ((p : Rat) + 1) * (M_r + 1) := by
      have := rat_mul_le_mul (r_n0 1) (r_n0 1) (r_le_add_l (r_nn (n := p))) (r_le_add_l hMr0)
      rwa [Rat.one_mul] at this
    rw [show 4 * ((p : Rat) + 1) * (M_r + 1) * eta64 =
      (((p : Rat) + 1) * (M_r + 1)) * (4 * eta64) by ac_rfl]
    exact r_le_scale h1 (r_mn r_nn r_eta_nn)
  have hComb := r_tr hle (r_add3_le hArgSum h4u h4eLe)
  refine r_tr hComb ?_
  rw [Rat.natCast_add, show ((1 : Nat) : Rat) = 1 from rfl,
    show ((i : Rat) + 1) * (16 * (n : Rat) + 64 * ((p : Rat) + 1)) * u64 * ratSq M_r =
      ((i : Rat) * (16 * (n : Rat) + 64 * ((p : Rat) + 1)) + 64 * ((p : Rat) + 1)) * u64 *
        ratSq M_r + 16 * (n : Rat) * u64 * ratSq M_r by
          rw [Rat.add_mul (i : Rat) 1, Rat.one_mul,
            Rat.add_mul ((i : Rat) * (16 * (n : Rat) + 64 * ((p : Rat) + 1))),
            Rat.add_mul ((i : Rat) * (16 * (n : Rat) + 64 * ((p : Rat) + 1)) * u64),
            Rat.add_mul (16 * (n : Rat)), Rat.add_mul (16 * (n : Rat) * u64),
            Rat.add_mul ((i : Rat) * (16 * (n : Rat) + 64 * ((p : Rat) + 1))),
            Rat.add_mul ((i : Rat) * (16 * (n : Rat) + 64 * ((p : Rat) + 1)) * u64)]; ac_rfl,
    show ((i : Rat) + 1) * 96 * ((p : Rat) + 1) * (M_r + 1) * eta64 =
      ((i : Rat) * 96 + 96) * (((p : Rat) + 1) * (M_r + 1) * eta64) by
        rw [Rat.add_mul (i : Rat) 1, Rat.one_mul]; ac_rfl,
    show sumPrev + sqV +
        ((i : Rat) * (16 * (n : Rat) + 64 * ((p : Rat) + 1)) + 64 * ((p : Rat) + 1)) * u64 *
          ratSq M_r +
        ((i : Rat) * 96 + 88) * ((p : Rat) + 1) * (M_r + 1) * eta64 +
        (8 * (n : Rat) * u64 * ratSq M_r + 4 * ((p : Rat) + 1) * (M_r + 1) * eta64) +
        4 * ((p : Rat) + 1) * (M_r + 1) * eta64 =
      (sumPrev + sqV +
        (((i : Rat) * (16 * (n : Rat) + 64 * ((p : Rat) + 1)) + 64 * ((p : Rat) + 1)) * u64 *
          ratSq M_r + 8 * (n : Rat) * u64 * ratSq M_r)) +
        ((i : Rat) * 96 + ((88 + 4) + 4)) * (((p : Rat) + 1) * (M_r + 1) * eta64) by
          rw [Rat.add_mul ((i : Rat) * 96 : Rat) ((88 + 4) + 4),
            Rat.add_mul (88 + 4 : Rat) 4, Rat.add_mul (88 : Rat) 4,
            Rat.add_mul ((i : Rat) * 96 : Rat) 88,
            Rat.add_mul ((i : Rat) * 96 * ((p : Rat) + 1)),
            Rat.add_mul ((i : Rat) * 96 * ((p : Rat) + 1) * (M_r + 1))]; ac_rfl,
    r_nadd 88 4 92 rfl, r_nadd 92 4 96 rfl]
  refine r_ar (r_al (r_al ?_))
  rw [show 8 * (n : Rat) * u64 * ratSq M_r = 8 * ((n : Rat) * u64 * ratSq M_r) by ac_rfl,
    show 16 * (n : Rat) * u64 * ratSq M_r = 16 * ((n : Rat) * u64 * ratSq M_r) by ac_rfl]
  exact r_mr (r_nle 8 16 rfl) (r_mn (r_mn r_nn r_u64_nn) (ratSq_nonneg _))

/-- Tier-1 regularizer inner-loop step (`j < p`) with tight error tracking. -/
public theorem primalComp_reg_l1_ub {M_lam M_β M_reg M_ρ : Rat} {j : Nat}
    {lamBit bBit regOld : BitVec 64} {prevSum : Rat}
    (hpM : j + 1 ≤ bwenMaxDim) (hMlam : 0 ≤ M_lam) (hMβ : 0 ≤ M_β)
    (hMreg : 0 ≤ M_reg) (hMρ : 0 ≤ M_ρ)
    (hMlamBd : M_lam ≤ pow2Z 200) (hMβBd : M_β ≤ pow2Z 200)
    (hMρBd : M_ρ ≤ pow2Z 200)
    (hTermLeReg : M_lam * M_β ≤ M_reg) (hMregBd : M_reg ≤ pow2Z 625)
    (hlam0 : 0 ≤ f64ValRat lamBit) (hlamBd : f64ValRat lamBit ≤ M_lam)
    (hb0 : 0 ≤ f64ValRat bBit) (hbBd : f64ValRat bBit ≤ M_β)
    (hPrevNN : 0 ≤ prevSum) (hPrevBd : prevSum ≤ M_reg)
    (hregLo : prevSum ≤ f64ValRat regOld)
    (hregUb : f64ValRat regOld ≤ prevSum +
      (j : Rat) * (48 * u64 * M_reg + 32 * (M_ρ + 1) * eta64)) :
    (f64ValRat lamBit * f64ValRat bBit).abs ≤ pow2Z 950 ∧
    (∀ prod : BitVec 64,
      f64ValRat lamBit * f64ValRat bBit ≤ f64ValRat prod →
      f64ValRat prod ≤ f64ValRat lamBit * f64ValRat bBit +
        4 * u64 * (f64ValRat lamBit * f64ValRat bBit).abs + 4 * eta64 →
      (f64ValRat regOld + f64ValRat prod).abs ≤ pow2Z 950 ∧
      (∀ regNew : BitVec 64,
        f64ValRat regOld + f64ValRat prod ≤ f64ValRat regNew →
        f64ValRat regNew ≤ f64ValRat regOld + f64ValRat prod +
          4 * u64 * (f64ValRat regOld + f64ValRat prod).abs + 4 * eta64 →
        prevSum + f64ValRat lamBit * f64ValRat bBit ≤ f64ValRat regNew ∧
        f64ValRat regNew ≤ prevSum + f64ValRat lamBit * f64ValRat bBit +
          (j : Rat) * (48 * u64 * M_reg + 32 * (M_ρ + 1) * eta64) +
          20 * u64 * M_reg + 12 * (M_ρ + 1) * eta64)) := by
  have hjM : j ≤ bwenMaxDim := Nat.le_trans (Nat.le_succ j) hpM
  have hMρ1NN : 0 ≤ M_ρ + 1 := r_an hMρ r_nn
  have hpe : 0 ≤ (M_ρ + 1) * eta64 := r_mn hMρ1NN r_eta_nn
  have hprodNN := r_mn hlam0 hb0
  have hprodLe : f64ValRat lamBit * f64ValRat bBit ≤ M_lam * M_β :=
    rat_mul_le_mul hlam0 hb0 hlamBd hbBd
  have hprodReg : f64ValRat lamBit * f64ValRat bBit ≤ M_reg := r_tr hprodLe hTermLeReg
  have h1 : (f64ValRat lamBit * f64ValRat bBit).abs ≤ pow2Z 950 := by
    rw [r_abs_nn hprodNN]
    exact r_tr hprodLe (p2_mul_le hMlam hMβ hMlamBd hMβBd rfl)
  refine ⟨h1, fun prod hpGe hpLe => ?_⟩
  rw [r_abs_nn hprodNN] at hpLe
  have hj20 := r_dim20 hjM
  have hju33 := r_dim_u64 hjM
  have hj48u : 48 * (j : Rat) * u64 ≤ 1 := by
    rw [Rat.mul_assoc 48]
    exact r_tr (r_ml hju33 r_nn) (r_tr (p2_nat_mul_le 48 6 (-33) 0 rfl rfl) (p2_le_one rfl))
  have hj32e : 32 * (j : Rat) * (M_ρ + 1) * eta64 ≤ pow2Z (-840) := by
    have h1 : (j : Rat) * (M_ρ + 1) * eta64 ≤ pow2Z (-854) :=
      p2_mul_le (r_mn r_nn hMρ1NN) r_eta_nn
        (p2_mul_le (c := 221) r_nn hMρ1NN hj20
          (p2_sum1 200 hMρBd (p2_one_le (b := 200) rfl) rfl rfl) rfl) Rat.le_refl rfl
    rw [show 32 * (j : Rat) * (M_ρ + 1) * eta64 = 32 * ((j : Rat) * (M_ρ + 1) * eta64) by ac_rfl]
    exact r_tr (r_ml h1 r_nn) (p2_nat_mul_le 32 5 (-854) (-840) rfl rfl)
  have hsumNN : 0 ≤ f64ValRat regOld + f64ValRat prod :=
    r_an (r_tr hPrevNN hregLo) (r_tr hprodNN hpGe)
  have hsumLe : f64ValRat regOld + f64ValRat prod ≤
      4 * M_reg + (32 * (j : Rat) * (M_ρ + 1) + 4) * eta64 := by
    have hA : f64ValRat regOld ≤ 2 * M_reg + 32 * (j : Rat) * (M_ρ + 1) * eta64 := by
      rw [Rat.mul_add (j : Rat), ← Rat.add_assoc] at hregUb
      have h1 : (j : Rat) * (48 * u64 * M_reg) ≤ M_reg := by
        rw [show (j : Rat) * (48 * u64 * M_reg) = (48 * (j : Rat) * u64) * M_reg by ac_rfl]
        exact r_scale_le hj48u hMreg
      have h2 := r_tr hregUb (r_ar (r_add_le hPrevBd h1))
      rwa [← r_two_mul, show (j : Rat) * (32 * (M_ρ + 1) * eta64) =
        32 * (j : Rat) * (M_ρ + 1) * eta64 by ac_rfl] at h2
    have hB : f64ValRat prod ≤ 2 * M_reg + 4 * eta64 := by
      have h1 := r_tr hpLe (r_ar (r_add_le hprodReg
        (r_tr (r_scale_le (r_tr u64_4_le_one_div_8 (r_qle_n 1 8 1 rfl)) hprodNN) hprodReg)))
      rwa [← r_two_mul] at h1
    have h3 := r_add_le hA hB
    rwa [show 2 * M_reg + 32 * (j : Rat) * (M_ρ + 1) * eta64 + (2 * M_reg + 4 * eta64) =
      (2 + 2) * M_reg + (32 * (j : Rat) * (M_ρ + 1) + 4) * eta64 by
        rw [Rat.add_mul (2 : Rat) 2, Rat.add_mul (32 * (j : Rat) * (M_ρ + 1)) 4]; ac_rfl,
      r_nadd 2 2 4 rfl] at h3
  have hsum950 : (f64ValRat regOld + f64ValRat prod).abs ≤ pow2Z 950 := by
    rw [r_abs_nn hsumNN]
    have hA : 4 * M_reg ≤ pow2Z 627 :=
      r_tr (r_ml hMregBd r_nn) (p2_nat_mul_le 4 2 625 627 rfl rfl)
    have hB : (32 * (j : Rat) * (M_ρ + 1) + 4) * eta64 ≤ pow2Z 627 := by
      rw [Rat.add_mul]
      exact p2_sum_le (k := 626) (r_tr hj32e (p2_le (b := 626) rfl))
        (r_eta_mul_le_p2 4 2 626 rfl rfl)
        rfl rfl rfl
    exact r_tr hsumLe (p2_sum_le (k := 627) hA hB rfl rfl rfl)
  refine ⟨hsum950, fun regNew haGe haLe => ⟨r_tr (r_add_le hregLo hpGe) haGe, ?_⟩⟩
  rw [r_abs_nn hsumNN] at haLe
  have h4uBound : 4 * u64 * (f64ValRat regOld + f64ValRat prod) ≤
      16 * u64 * M_reg + 3 * (M_ρ + 1) * eta64 := by
    have h1 := r_ml hsumLe (r_mn (r_n0 4) r_u64_nn)
    rw [Rat.mul_add (4 * u64) (4 * M_reg), Rat.add_mul (32 * (j : Rat) * (M_ρ + 1)) 4,
      Rat.mul_add (4 * u64) (32 * (j : Rat) * (M_ρ + 1) * eta64)] at h1
    have hA : 4 * u64 * (4 * M_reg) = 16 * u64 * M_reg := by
      rw [show 4 * u64 * (4 * M_reg) = (4 * 4) * u64 * M_reg by ac_rfl, r_nmul 4 4 16 rfl]
    have hB : 4 * u64 * (32 * (j : Rat) * (M_ρ + 1) * eta64) ≤ 2 * ((M_ρ + 1) * eta64) := by
      have h128 : 128 * ((j : Rat) * u64) ≤ 2 :=
        r_tr (r_ml hju33 r_nn) (r_tr (p2_nat_mul_le 128 7 (-33) 0 rfl rfl)
          (r_tr (p2_le_one rfl) (r_nle 1 2 rfl)))
      rw [show 4 * u64 * (32 * (j : Rat) * (M_ρ + 1) * eta64) =
        ((4 * 32) * ((j : Rat) * u64)) * ((M_ρ + 1) * eta64) by ac_rfl, r_nmul 4 32 128 rfl]
      exact r_mr h128 hpe
    have hC : 4 * u64 * (4 * eta64) ≤ (M_ρ + 1) * eta64 := by
      rw [show 4 * u64 * (4 * eta64) = ((4 * 4) * u64) * eta64 by ac_rfl, r_nmul 4 4 16 rfl]
      exact r_tr (r_scale_le (r_tr (r_u64_le_frac 16 4 1 1 rfl rfl rfl) (r_qle_n 1 1 1 rfl))
        r_eta_nn) (r_le_scale (r_le_add_l hMρ) r_eta_nn)
    rw [hA] at h1
    have h2 := r_tr h1 (r_al (r_add_le hB hC))
    rwa [show 2 * ((M_ρ + 1) * eta64) + (M_ρ + 1) * eta64 = 3 * (M_ρ + 1) * eta64 by
      rw [show 2 * ((M_ρ + 1) * eta64) + (M_ρ + 1) * eta64 = (2 + 1) * ((M_ρ + 1) * eta64) by
        rw [Rat.add_mul (2 : Rat) 1, Rat.one_mul], r_nadd 2 1 3 rfl, ← Rat.mul_assoc]] at h2
  have h4eLe : 4 * eta64 ≤ 4 * (M_ρ + 1) * eta64 := by
    rw [show 4 * (M_ρ + 1) * eta64 = (M_ρ + 1) * (4 * eta64) by ac_rfl]
    exact r_le_scale (r_le_add_l hMρ) (r_mn r_nn r_eta_nn)
  have hprodUb : f64ValRat prod ≤
      f64ValRat lamBit * f64ValRat bBit + 4 * u64 * M_reg + 4 * (M_ρ + 1) * eta64 :=
    r_tr hpLe (r_add3_le Rat.le_refl (r_ml hprodReg (r_mn (r_n0 4) r_u64_nn)) h4eLe)
  have hComb := r_tr haLe (r_add3_le (r_add_le hregUb hprodUb) h4uBound h4eLe)
  refine r_tr hComb ?_
  rw [show prevSum + (j : Rat) * (48 * u64 * M_reg + 32 * (M_ρ + 1) * eta64) +
      (f64ValRat lamBit * f64ValRat bBit + 4 * u64 * M_reg + 4 * (M_ρ + 1) * eta64) +
      (16 * u64 * M_reg + 3 * (M_ρ + 1) * eta64) + 4 * (M_ρ + 1) * eta64 =
    prevSum + f64ValRat lamBit * f64ValRat bBit +
      (j : Rat) * (48 * u64 * M_reg + 32 * (M_ρ + 1) * eta64) +
      (4 + 16) * (u64 * M_reg) + ((4 + 3) + 4) * ((M_ρ + 1) * eta64) by
        rw [Rat.add_mul (4 : Rat) 16, Rat.add_mul (4 + 3 : Rat) 4, Rat.add_mul (4 : Rat) 3]; ac_rfl,
    r_nadd 4 16 20 rfl, r_nadd 4 3 7 rfl, r_nadd 7 4 11 rfl,
    ← Rat.mul_assoc 20, Rat.mul_assoc 12]
  exact r_al (r_mr (r_nle 11 12 rfl) hpe)

/-- Tier-1 regularizer quadratic (`(rho / 2) * b^2`) step with tight error tracking. -/
public theorem primalComp_reg_rho_ub {M_β M_ρ M_reg : Rat} {j : Nat}
    {rhoBit bBit reg1 : BitVec 64} {prevSum : Rat}
    (hpM : j + 1 ≤ bwenMaxDim) (hMβ : 0 ≤ M_β) (hMρ : 0 ≤ M_ρ) (hMreg : 0 ≤ M_reg)
    (hMβBd : M_β ≤ pow2Z 200) (hMρBd : M_ρ ≤ pow2Z 200)
    (hTermLeReg : M_ρ * ratSq M_β ≤ M_reg) (hMregBd : M_reg ≤ pow2Z 625)
    (hrho0 : 0 ≤ f64ValRat rhoBit) (hrhoBd : f64ValRat rhoBit ≤ M_ρ)
    (hbBd : (f64ValRat bBit).abs ≤ M_β)
    (hPrevNN : 0 ≤ prevSum) (hPrevBd : prevSum ≤ M_reg)
    (hregLo : prevSum ≤ f64ValRat reg1)
    (hregUb : f64ValRat reg1 ≤ prevSum +
      (j : Rat) * (48 * u64 * M_reg + 32 * (M_ρ + 1) * eta64) +
      20 * u64 * M_reg + 12 * (M_ρ + 1) * eta64) :
    (f64ValRat bBit * f64ValRat bBit).abs ≤ pow2Z 950 ∧
    (∀ b2 : BitVec 64,
      f64ValRat bBit * f64ValRat bBit ≤ f64ValRat b2 →
      f64ValRat b2 ≤ f64ValRat bBit * f64ValRat bBit +
        4 * u64 * (f64ValRat bBit * f64ValRat bBit).abs + 4 * eta64 →
      (f64ValRat rhoBit * f64ValRat b2).abs ≤ pow2Z 950 ∧
      (∀ rb2 : BitVec 64,
        f64ValRat rhoBit * f64ValRat b2 ≤ f64ValRat rb2 →
        f64ValRat rb2 ≤ f64ValRat rhoBit * f64ValRat b2 +
          4 * u64 * (f64ValRat rhoBit * f64ValRat b2).abs + 4 * eta64 →
        ((1 / 2) * f64ValRat rb2).abs ≤ pow2Z 950 ∧
        (∀ halfRb2 : BitVec 64,
          (1 / 2) * f64ValRat rb2 ≤ f64ValRat halfRb2 →
          f64ValRat halfRb2 ≤ (1 / 2) * f64ValRat rb2 +
            4 * u64 * ((1 / 2) * f64ValRat rb2).abs + 4 * eta64 →
          (f64ValRat reg1 + f64ValRat halfRb2).abs ≤ pow2Z 950 ∧
          (∀ reg2 : BitVec 64,
            f64ValRat reg1 + f64ValRat halfRb2 ≤ f64ValRat reg2 →
            f64ValRat reg2 ≤ f64ValRat reg1 + f64ValRat halfRb2 +
              4 * u64 * (f64ValRat reg1 + f64ValRat halfRb2).abs + 4 * eta64 →
            prevSum + (f64ValRat rhoBit / 2) * ratSq (f64ValRat bBit) ≤ f64ValRat reg2 ∧
            f64ValRat reg2 ≤ prevSum + (f64ValRat rhoBit / 2) * ratSq (f64ValRat bBit) +
              ((j + 1 : Nat) : Rat) * (48 * u64 * M_reg + 32 * (M_ρ + 1) * eta64))))) := by
  have hjM : j ≤ bwenMaxDim := Nat.le_trans (Nat.le_succ j) hpM
  have hMρ1NN : 0 ≤ M_ρ + 1 := r_an hMρ r_nn
  have hpe : 0 ≤ (M_ρ + 1) * eta64 := r_mn hMρ1NN r_eta_nn
  have hb2NN : 0 ≤ f64ValRat bBit * f64ValRat bBit := ratSq_nonneg (f64ValRat bBit)
  have hb2Le : f64ValRat bBit * f64ValRat bBit ≤ ratSq M_β :=
    rat_sq_le_sq_of_abs_le (by rw [r_abs_nn hMβ]; exact hbBd)
  have hrb2ExactReg : f64ValRat rhoBit * ratSq (f64ValRat bBit) ≤ M_reg :=
    r_tr (rat_mul_le_mul hrho0 hb2NN hrhoBd hb2Le) hTermLeReg
  refine ⟨by rw [r_abs_nn hb2NN]; exact r_tr hb2Le (p2_mul_le hMβ hMβ hMβBd hMβBd rfl),
    fun b2 hb2Ge hb2Le' => ?_⟩
  rw [r_abs_nn hb2NN] at hb2Le'
  have hb2NN' : 0 ≤ f64ValRat b2 := r_tr hb2NN hb2Ge
  have hrb2NN := r_mn hrho0 hb2NN'
  have hrb2Ub : f64ValRat rhoBit * f64ValRat b2 ≤
      f64ValRat rhoBit * ratSq (f64ValRat bBit) + 4 * u64 * M_reg + 4 * M_ρ * eta64 := by
    have h1 := r_ml hb2Le' hrho0
    rw [Rat.mul_add (f64ValRat rhoBit), Rat.mul_add (f64ValRat rhoBit)] at h1
    refine r_tr h1 (r_add3_le Rat.le_refl ?_ ?_)
    · rw [show f64ValRat rhoBit * (4 * u64 * (f64ValRat bBit * f64ValRat bBit)) =
        (4 * u64) * (f64ValRat rhoBit * ratSq (f64ValRat bBit)) by unfold ratSq; ac_rfl]
      exact r_ml hrb2ExactReg (r_mn (r_n0 4) r_u64_nn)
    · rw [show f64ValRat rhoBit * (4 * eta64) = f64ValRat rhoBit * (4 * eta64) from rfl,
        show 4 * M_ρ * eta64 = M_ρ * (4 * eta64) by ac_rfl]
      exact r_mr hrhoBd (r_mn r_nn r_eta_nn)
  have hrb2_605 : f64ValRat rhoBit * f64ValRat b2 ≤ 2 * M_reg + 4 * M_ρ * eta64 := by
    have h1 := r_tr hrb2Ub (r_ar (r_add_le hrb2ExactReg
      (r_scale_le (r_tr u64_4_le_one_div_8 (r_qle_n 1 8 1 rfl)) hMreg)))
    rwa [← r_two_mul] at h1
  have h4Me : 4 * M_ρ * eta64 ≤ pow2Z 625 := by
    rw [show 4 * M_ρ * eta64 = M_ρ * (4 * eta64) by ac_rfl]
    exact p2_mul_le hMρ (r_mn r_nn r_eta_nn) hMρBd (r_eta_mul_le_p2 4 2 (-1073) rfl rfl) rfl
  have hrb2_950 : (f64ValRat rhoBit * f64ValRat b2).abs ≤ pow2Z 950 := by
    rw [r_abs_nn hrb2NN]
    exact r_tr hrb2_605 (p2_sum_le (k := 626)
      (r_tr (r_ml hMregBd r_nn) (p2_nat_mul_le 2 1 625 626 rfl rfl)) h4Me rfl rfl rfl)
  refine ⟨hrb2_950, fun rb2 hrb2Ge hrb2Le => ?_⟩
  rw [r_abs_nn hrb2NN] at hrb2Le
  have hrb2NN' : 0 ≤ f64ValRat rb2 := r_tr hrb2NN hrb2Ge
  have hrb2Le' : f64ValRat rb2 ≤
      f64ValRat rhoBit * ratSq (f64ValRat bBit) + 12 * u64 * M_reg + (5 * M_ρ + 4) * eta64 := by
    have h4u : 4 * u64 * (f64ValRat rhoBit * f64ValRat b2) ≤ 8 * u64 * M_reg + M_ρ * eta64 := by
      have h1 := r_ml hrb2_605 (r_mn (r_n0 4) r_u64_nn)
      rw [Rat.mul_add (4 * u64)] at h1
      have hA : 4 * u64 * (2 * M_reg) = 8 * u64 * M_reg := by
        rw [show 4 * u64 * (2 * M_reg) = (4 * 2) * u64 * M_reg by ac_rfl, r_nmul 4 2 8 rfl]
      have hB : 4 * u64 * (4 * M_ρ * eta64) ≤ M_ρ * eta64 := by
        rw [show 4 * u64 * (4 * M_ρ * eta64) = ((4 * 4) * u64) * (M_ρ * eta64) by ac_rfl,
          r_nmul 4 4 16 rfl]
        exact r_scale_le (r_tr (r_u64_le_frac 16 4 1 1 rfl rfl rfl) (r_qle_n 1 1 1 rfl))
          (r_mn hMρ r_eta_nn)
      rw [hA] at h1; exact r_tr h1 (r_al hB)
    have h2 := r_tr hrb2Le (r_add3_le hrb2Ub h4u Rat.le_refl)
    rwa [show f64ValRat rhoBit * ratSq (f64ValRat bBit) + 4 * u64 * M_reg + 4 * M_ρ * eta64 +
        (8 * u64 * M_reg + M_ρ * eta64) + 4 * eta64 =
      f64ValRat rhoBit * ratSq (f64ValRat bBit) + (4 + 8) * (u64 * M_reg) +
        ((4 + 1) * M_ρ + 4) * eta64 by
          rw [Rat.add_mul (4 : Rat) 8, Rat.add_mul ((4 + 1) * M_ρ) 4, Rat.add_mul (4 : Rat) 1,
            Rat.one_mul, Rat.add_mul (4 * M_ρ)]; ac_rfl,
      r_nadd 4 8 12 rfl, r_nadd 4 1 5 rfl, ← Rat.mul_assoc 12] at h2
  have hrb2Le2 : f64ValRat rb2 ≤ 2 * M_reg + (5 * M_ρ + 4) * eta64 := by
    have h1 := r_tr hrb2Le' (r_ar (r_add_le hrb2ExactReg
      (r_scale_le (r_tr (r_u64_le_frac 12 4 1 1 rfl rfl rfl) (r_qle_n 1 1 1 rfl)) hMreg)))
    rwa [← r_two_mul] at h1
  have hhalfAbs950 : ((1 / 2) * f64ValRat rb2).abs ≤ pow2Z 950 := by
    rw [r_abs_nn (r_mn (r_qnn 1 2 rfl) hrb2NN')]
    refine r_tr (r_scale_le (r_qle_n 1 2 1 rfl) hrb2NN') (r_tr hrb2Le2 ?_)
    have hA : 2 * M_reg ≤ pow2Z 626 := r_tr (r_ml hMregBd r_nn) (p2_nat_mul_le 2 1 625 626 rfl rfl)
    have hB : (5 * M_ρ + 4) * eta64 ≤ pow2Z 626 := by
      rw [Rat.add_mul]
      have hB1 : 5 * M_ρ * eta64 ≤ pow2Z 625 := by
        rw [show 5 * M_ρ * eta64 = M_ρ * (5 * eta64) by ac_rfl]
        exact p2_mul_le hMρ (r_mn r_nn r_eta_nn) hMρBd (r_eta_mul_le_p2 5 3 (-1072) rfl rfl) rfl
      exact p2_sum_le (k := 625) hB1 (r_eta_mul_le_p2 4 2 625 rfl rfl) rfl rfl rfl
    exact p2_sum_le (k := 626) hA hB rfl rfl rfl
  refine ⟨hhalfAbs950, fun halfRb2 hhGe hhLe => ?_⟩
  rw [r_abs_nn (r_mn (r_qnn 1 2 rfl) hrb2NN')] at hhLe
  have hhNN : 0 ≤ f64ValRat halfRb2 := r_tr (r_mn (r_qnn 1 2 rfl) hrb2NN') hhGe
  have h4eRho : 4 * eta64 ≤ 4 * (M_ρ + 1) * eta64 := by
    rw [show 4 * (M_ρ + 1) * eta64 = (M_ρ + 1) * (4 * eta64) by ac_rfl]
    exact r_le_scale (r_le_add_l hMρ) (r_mn r_nn r_eta_nn)
  have hhUb : f64ValRat halfRb2 ≤
      (f64ValRat rhoBit / 2) * ratSq (f64ValRat bBit) + 10 * u64 * M_reg +
        7 * (M_ρ + 1) * eta64 := by
    have hHalf1 : (1 / 2) * f64ValRat rb2 ≤
        (f64ValRat rhoBit / 2) * ratSq (f64ValRat bBit) + 6 * u64 * M_reg +
          (5 / 2) * (M_ρ + 1) * eta64 := by
      have h1 := r_ml hrb2Le' (r_qnn 1 2 rfl)
      rw [Rat.mul_add (1 / 2 : Rat), Rat.mul_add (1 / 2 : Rat),
        show (1 / 2 : Rat) * (f64ValRat rhoBit * ratSq (f64ValRat bBit)) =
          (f64ValRat rhoBit / 2) * ratSq (f64ValRat bBit) by
            rw [Rat.div_def, Rat.div_def, Rat.one_mul]; ac_rfl,
        show (1 / 2 : Rat) * (12 * u64 * M_reg) = ((1 / 2) * 12) * u64 * M_reg by ac_rfl,
        r_qmul_n 1 2 12 6 rfl] at h1
      refine r_tr h1 (r_al ?_)
      have h54 : (5 * M_ρ + 4) * eta64 ≤ 5 * ((M_ρ + 1) * eta64) := by
        rw [← Rat.mul_assoc 5 (M_ρ + 1) eta64, Rat.mul_add 5, Rat.mul_one,
          Rat.add_mul (5 * M_ρ) 5, Rat.add_mul (5 * M_ρ) 4]
        exact r_al (r_mr (r_nle 4 5 rfl) r_eta_nn)
      have h2 := r_ml h54 (r_qnn 1 2 rfl)
      rwa [← Rat.mul_assoc (1 / 2 : Rat) 5, r_qmul_n_q 1 2 5 5 2 rfl, ← Rat.mul_assoc (5 / 2)] at h2
    have h4uH : 4 * u64 * ((1 / 2) * f64ValRat rb2) ≤
        4 * u64 * M_reg + (1 / 2) * (M_ρ + 1) * eta64 := by
      have h1 := r_ml hrb2Le2 (r_mn (r_n0 2) r_u64_nn)
      rw [Rat.mul_add (2 * u64)] at h1
      have h2eq : 4 * u64 * ((1 / 2) * f64ValRat rb2) = 2 * u64 * f64ValRat rb2 := by
        rw [show 4 * u64 * ((1 / 2) * f64ValRat rb2) = (4 * (1 / 2)) * u64 * f64ValRat rb2 by
            ac_rfl,
          r_nmul_q 4 1 2 2 rfl]
      rw [h2eq]
      have hA : 2 * u64 * (2 * M_reg) = 4 * u64 * M_reg := by
        rw [show 2 * u64 * (2 * M_reg) = (2 * 2) * u64 * M_reg by ac_rfl, r_nmul 2 2 4 rfl]
      have hB : 2 * u64 * ((5 * M_ρ + 4) * eta64) ≤ (1 / 2) * (M_ρ + 1) * eta64 := by
        have h54 : (5 * M_ρ + 4) * eta64 ≤ 5 * ((M_ρ + 1) * eta64) := by
          rw [← Rat.mul_assoc 5 (M_ρ + 1) eta64, Rat.mul_add 5, Rat.mul_one,
            Rat.add_mul (5 * M_ρ) 5, Rat.add_mul (5 * M_ρ) 4]
          exact r_al (r_mr (r_nle 4 5 rfl) r_eta_nn)
        have h2 := r_ml h54 (r_mn (r_n0 2) r_u64_nn)
        rw [show 2 * u64 * (5 * ((M_ρ + 1) * eta64)) = ((2 * 5) * u64) * ((M_ρ + 1) * eta64) by
          ac_rfl, r_nmul 2 5 10 rfl] at h2
        rw [Rat.mul_assoc (1 / 2)]
        exact r_tr h2 (r_mr (r_u64_le_frac 10 4 1 2 rfl rfl rfl) hpe)
      rw [hA] at h1; exact r_tr h1 (r_al hB)
    have hComb := r_tr hhLe (r_add3_le hHalf1 h4uH h4eRho)
    refine r_tr hComb ?_
    rw [show (f64ValRat rhoBit / 2) * ratSq (f64ValRat bBit) + 6 * u64 * M_reg +
        (5 / 2) * (M_ρ + 1) * eta64 + (4 * u64 * M_reg + (1 / 2) * (M_ρ + 1) * eta64) +
        4 * (M_ρ + 1) * eta64 =
      (f64ValRat rhoBit / 2) * ratSq (f64ValRat bBit) + (6 + 4) * (u64 * M_reg) +
        ((5 / 2 + 1 / 2) + 4) * ((M_ρ + 1) * eta64) by
          rw [Rat.add_mul (6 : Rat) 4, Rat.add_mul (5 / 2 + 1 / 2 : Rat) 4,
            Rat.add_mul (5 / 2 : Rat) (1 / 2)]; ac_rfl,
      r_nadd 6 4 10 rfl, r_qadd_q 5 2 1 2 6 2 rfl, r_qeq_n 6 2 3 rfl, r_nadd 3 4 7 rfl,
      ← Rat.mul_assoc 10, ← Rat.mul_assoc 7]
    exact Rat.le_refl
  have hj20 := r_dim20 hjM
  have hju33 := r_dim_u64 hjM
  have hsumNN : 0 ≤ f64ValRat reg1 + f64ValRat halfRb2 := r_an (r_tr hPrevNN hregLo) hhNN
  have hsumExact : f64ValRat reg1 + f64ValRat halfRb2 ≤
      prevSum + (f64ValRat rhoBit / 2) * ratSq (f64ValRat bBit) +
      (j : Rat) * (48 * u64 * M_reg + 32 * (M_ρ + 1) * eta64) +
      30 * u64 * M_reg + 19 * (M_ρ + 1) * eta64 := by
    have h1 := r_add_le hregUb hhUb
    rwa [show prevSum + (j : Rat) * (48 * u64 * M_reg + 32 * (M_ρ + 1) * eta64) +
        20 * u64 * M_reg + 12 * (M_ρ + 1) * eta64 +
        ((f64ValRat rhoBit / 2) * ratSq (f64ValRat bBit) + 10 * u64 * M_reg +
          7 * (M_ρ + 1) * eta64) =
      prevSum + (f64ValRat rhoBit / 2) * ratSq (f64ValRat bBit) +
        (j : Rat) * (48 * u64 * M_reg + 32 * (M_ρ + 1) * eta64) +
        (20 + 10) * (u64 * M_reg) + (12 + 7) * ((M_ρ + 1) * eta64) by
          rw [Rat.add_mul (20 : Rat) 10, Rat.add_mul (12 : Rat) 7]; ac_rfl,
      r_nadd 20 10 30 rfl, r_nadd 12 7 19 rfl, ← Rat.mul_assoc 30, ← Rat.mul_assoc 19] at h1
  have hsumLe : f64ValRat reg1 + f64ValRat halfRb2 ≤
      3 * M_reg + (32 * (j : Rat) + 19) * (M_ρ + 1) * eta64 := by
    have hHalfReg : (f64ValRat rhoBit / 2) * ratSq (f64ValRat bBit) ≤ M_reg := by
      rw [Rat.div_def, show f64ValRat rhoBit * (2 : Rat)⁻¹ * ratSq (f64ValRat bBit) =
        (1 / 2) * (f64ValRat rhoBit * ratSq (f64ValRat bBit)) by
          rw [Rat.div_def, Rat.one_mul]; ac_rfl]
      exact r_tr (r_scale_le (r_qle_n 1 2 1 rfl) (r_mn hrho0 hb2NN)) hrb2ExactReg
    have hU : 48 * ((j : Rat) * u64) + 30 * u64 ≤ 1 := by
      have h1 : 48 * ((j : Rat) * u64) ≤ 1 / 2 :=
        r_tr (r_ml hju33 r_nn) (r_tr (p2_nat_mul_le 48 6 (-33) (-27) rfl rfl)
          (p2_le_frac (-27) 12 1 2 rfl rfl))
      exact r_tr (r_add_le h1 (r_u64_le_frac 30 5 1 2 rfl rfl rfl)) (r_qadd_q_le_n 1 2 1 2 1 rfl)
    refine r_tr hsumExact ?_
    rw [Rat.mul_add (j : Rat),
      show prevSum + (f64ValRat rhoBit / 2) * ratSq (f64ValRat bBit) +
        ((j : Rat) * (48 * u64 * M_reg) + (j : Rat) * (32 * (M_ρ + 1) * eta64)) +
        30 * u64 * M_reg + 19 * (M_ρ + 1) * eta64 =
      (prevSum + (f64ValRat rhoBit / 2) * ratSq (f64ValRat bBit) +
        (48 * ((j : Rat) * u64) + 30 * u64) * M_reg) +
        (32 * (j : Rat) + 19) * (M_ρ + 1) * eta64 by
          rw [Rat.add_mul (48 * ((j : Rat) * u64)), Rat.add_mul (32 * (j : Rat)) 19,
            Rat.add_mul (32 * (j : Rat) * (M_ρ + 1))]; ac_rfl]
    refine r_ar ?_
    have h1 := r_add3_le hPrevBd hHalfReg (r_scale_le hU hMreg)
    rwa [show M_reg + M_reg + M_reg = (1 + 1 + 1) * M_reg by
        rw [Rat.add_mul, Rat.add_mul, Rat.one_mul],
      r_nadd 1 1 2 rfl, r_nadd 2 1 3 rfl] at h1
  have hsum950 : (f64ValRat reg1 + f64ValRat halfRb2).abs ≤ pow2Z 950 := by
    rw [r_abs_nn hsumNN]
    have hA : 3 * M_reg ≤ pow2Z 627 := r_tr (r_ml hMregBd r_nn) (p2_nat_mul_le 3 2 625 627 rfl rfl)
    have hB : (32 * (j : Rat) + 19) * (M_ρ + 1) * eta64 ≤ pow2Z 627 := by
      have h26 : 32 * (j : Rat) + 19 ≤ pow2Z 26 :=
        p2_sum_le (k := 25) (r_tr (r_ml hj20 r_nn) (p2_nat_mul_le 32 5 20 25 rfl rfl))
          (r_tr (r_nle 19 32 rfl) (by rw [show (32 : Rat) = pow2Z ((5 : Nat) : Int) by
            rw [pow2Z_ofNat_eq 5]; rfl]; exact p2_le (b := 25) rfl)) rfl rfl rfl
      have hMr1 : M_ρ + 1 ≤ pow2Z 201 := p2_sum1 200 hMρBd (p2_one_le (b := 200) rfl) rfl rfl
      exact p2_mul_le (r_mn (r_an (r_mn r_nn r_nn) r_nn) hMρ1NN) r_eta_nn
        (p2_mul_le (c := 227) (r_an (r_mn r_nn r_nn) r_nn) hMρ1NN h26 hMr1 rfl) Rat.le_refl rfl
    exact r_tr hsumLe (p2_sum_le (k := 627) hA hB rfl rfl rfl)
  refine ⟨hsum950, fun reg2 haGe haLe => ?_⟩
  rw [r_abs_nn hsumNN] at haLe
  have hLoChain : (f64ValRat rhoBit / 2) * ratSq (f64ValRat bBit) ≤ f64ValRat halfRb2 := by
    have h1 := r_tr (r_ml (r_tr (r_ml hb2Ge hrho0) hrb2Ge) (r_qnn 1 2 rfl)) hhGe
    rwa [show (1 / 2 : Rat) * (f64ValRat rhoBit * (f64ValRat bBit * f64ValRat bBit)) =
      (f64ValRat rhoBit / 2) * ratSq (f64ValRat bBit) by
        unfold ratSq; rw [Rat.div_def, Rat.div_def, Rat.one_mul]; ac_rfl] at h1
  refine ⟨r_tr (r_add_le hregLo hLoChain) haGe, ?_⟩
  have h4u : 4 * u64 * (f64ValRat reg1 + f64ValRat halfRb2) ≤
      12 * u64 * M_reg + 3 * (M_ρ + 1) * eta64 := by
    have h1 := r_ml hsumLe (r_mn (r_n0 4) r_u64_nn)
    rw [Rat.mul_add (4 * u64) (3 * M_reg)] at h1
    have hA : 4 * u64 * (3 * M_reg) = 12 * u64 * M_reg := by
      rw [show 4 * u64 * (3 * M_reg) = (4 * 3) * u64 * M_reg by ac_rfl, r_nmul 4 3 12 rfl]
    have hB : 4 * u64 * ((32 * (j : Rat) + 19) * (M_ρ + 1) * eta64) ≤ 3 * (M_ρ + 1) * eta64 := by
      have hc : 128 * ((j : Rat) * u64) + 76 * u64 ≤ 3 := by
        have h128 : 128 * ((j : Rat) * u64) ≤ 2 :=
          r_tr (r_ml hju33 r_nn) (r_tr (p2_nat_mul_le 128 7 (-33) 0 rfl rfl)
            (r_tr (p2_le_one rfl) (r_nle 1 2 rfl)))
        have h76 : 76 * u64 ≤ 1 := r_tr (r_u64_le_frac 76 7 1 1 rfl rfl rfl) (r_qle_n 1 1 1 rfl)
        have h2 := r_add_le h128 h76; rwa [r_nadd 2 1 3 rfl] at h2
      rw [show 4 * u64 * ((32 * (j : Rat) + 19) * (M_ρ + 1) * eta64) =
          (((4 * 32) * ((j : Rat) * u64) + (4 * 19) * u64)) * ((M_ρ + 1) * eta64) by
            rw [Rat.add_mul (32 * (j : Rat)) 19, Rat.add_mul (32 * (j : Rat) * (M_ρ + 1)),
              Rat.mul_add (4 * u64), Rat.add_mul ((4 * 32) * ((j : Rat) * u64))]; ac_rfl,
        r_nmul 4 32 128 rfl, r_nmul 4 19 76 rfl, Rat.mul_assoc 3]
      exact r_mr hc hpe
    rw [hA] at h1; exact r_tr h1 (r_al hB)
  have hComb := r_tr haLe (r_add3_le hsumExact h4u h4eRho)
  refine r_tr hComb ?_
  rw [Rat.natCast_add, show ((1 : Nat) : Rat) = 1 from rfl, Rat.add_mul (j : Rat) 1, Rat.one_mul,
    show prevSum + (f64ValRat rhoBit / 2) * ratSq (f64ValRat bBit) +
        (j : Rat) * (48 * u64 * M_reg + 32 * (M_ρ + 1) * eta64) +
        30 * u64 * M_reg + 19 * (M_ρ + 1) * eta64 +
        (12 * u64 * M_reg + 3 * (M_ρ + 1) * eta64) + 4 * (M_ρ + 1) * eta64 =
      prevSum + (f64ValRat rhoBit / 2) * ratSq (f64ValRat bBit) +
        (j : Rat) * (48 * u64 * M_reg + 32 * (M_ρ + 1) * eta64) +
        ((30 + 12) * (u64 * M_reg) + ((19 + 3) + 4) * ((M_ρ + 1) * eta64)) by
          rw [Rat.add_mul (30 : Rat) 12, Rat.add_mul (19 + 3 : Rat) 4,
            Rat.add_mul (19 : Rat) 3]; ac_rfl,
    r_nadd 30 12 42 rfl, r_nadd 19 3 22 rfl, r_nadd 22 4 26 rfl,
    ← Rat.add_assoc (prevSum + (f64ValRat rhoBit / 2) * ratSq (f64ValRat bBit))]
  refine r_al (r_add_le ?_ ?_)
  · rw [Rat.mul_assoc 48]; exact r_mr (r_nle 42 48 rfl) (r_mn r_u64_nn hMreg)
  · rw [Rat.mul_assoc 32]; exact r_mr (r_nle 26 32 rfl) hpe

public theorem regime_M_r_le_430 {n p : Nat} {B : BwenProblem n p} (R : BwenBoxRegime B) :
    R.M_r ≤ pow2Z 430 := by
  have hXB : R.M_X * R.M_β ≤ pow2Z 400 :=
    p2_mul_le R.hMX R.hMβ R.hNoOverflow.1 R.hNoOverflow.2.2.1 rfl
  have hpXB : (p : Rat) * R.M_X * R.M_β ≤ pow2Z 420 := by
    rw [Rat.mul_assoc]; exact p2_mul_le r_nn (r_mn R.hMX R.hMβ) (r_dim20 R.hDims.2.2.2) hXB rfl
  unfold BwenBoxRegime.M_r
  exact p2_sum_le (k := 420) R.hNoOverflow.2.1 hpXB rfl rfl rfl

public theorem regime_M_reg_le_625 {n p : Nat} {B : BwenProblem n p} (R : BwenBoxRegime B) :
    R.M_reg ≤ pow2Z 625 := by
  have hLB : R.M_lam * R.M_β ≤ pow2Z 400 :=
    p2_mul_le R.hMlam R.hMβ R.hNoOverflow.2.2.2.1 R.hNoOverflow.2.2.1 rfl
  have hRB2 : R.M_ρ * ratSq R.M_β ≤ pow2Z 600 :=
    p2_mul_le R.hMρ (ratSq_nonneg _) R.hNoOverflow.2.2.2.2.1
      (p2_mul_le (c := 400) R.hMβ R.hMβ R.hNoOverflow.2.2.1 R.hNoOverflow.2.2.1 rfl) rfl
  exact p2_mul_le r_nn (r_an (r_mn R.hMlam R.hMβ) (r_mn R.hMρ (ratSq_nonneg _)))
    (r_dim20 R.hDims.2.2.2) (p2_sum1 600 hLB hRB2 rfl rfl) rfl

public theorem primalComp_fit_final {n p : Nat} {B : BwenProblem n p} (R : BwenBoxRegime B)
    {r2_hi : BitVec 64} {normSqRes : Rat}
    (hnsNN : 0 ≤ normSqRes) (hnsBd : normSqRes ≤ R.M_fit)
    (hr2Lo : normSqRes ≤ f64ValRat r2_hi)
    (hr2Ub : f64ValRat r2_hi ≤ normSqRes +
      (n : Rat) * (16 * (n : Rat) + 64 * ((p : Rat) + 1)) * u64 * ratSq R.M_r +
      (n : Rat) * 96 * ((p : Rat) + 1) * (R.M_r + 1) * eta64) :
    ((1 / 2) * f64ValRat r2_hi).abs ≤ pow2Z 950 ∧
    (∀ fit_hi : BitVec 64,
      (1 / 2) * f64ValRat r2_hi ≤ f64ValRat fit_hi →
      f64ValRat fit_hi ≤ (1 / 2) * f64ValRat r2_hi +
        4 * u64 * ((1 / 2) * f64ValRat r2_hi).abs + 4 * eta64 →
      (1 / 2) * normSqRes ≤ f64ValRat fit_hi ∧
      f64ValRat fit_hi ≤ (1 / 2) * normSqRes +
        128 * ((n : Rat) + (p : Rat) + 1) * u64 * R.M_fit +
        128 * ((n : Rat) * (p : Rat) + (n : Rat) + (p : Rat) + 1) * (R.M_r + 1) * eta64) := by
  have hnM := R.hDims.2.1; have hpM := R.hDims.2.2.2
  have hn20 := r_dim20 hnM; have hp21 := r_dim1_21 hpM
  have hp1NN : 0 ≤ (p : Rat) + 1 := r_an r_nn r_nn
  have hMr0 := R.M_r_nonneg; have hMr430 := regime_M_r_le_430 R
  have hMr1NN : 0 ≤ R.M_r + 1 := r_an hMr0 r_nn
  have hMfitDef : R.M_fit = (n : Rat) * ratSq R.M_r := rfl
  have hBigU : (16 * (n : Rat) + 64 * ((p : Rat) + 1)) * u64 ≤ 1 := by
    have h1 : 16 * (n : Rat) + 64 * ((p : Rat) + 1) ≤ pow2Z 28 :=
      p2_sum_le (k := 27)
        (r_tr (r_ml hn20 r_nn) (p2_nat_mul_le 16 4 20 27 rfl rfl))
        (r_tr (r_ml hp21 r_nn) (p2_nat_mul_le 64 6 21 27 rfl rfl)) rfl rfl rfl
    exact r_tr (p2_mul_le (c := -25) (r_an (r_mn r_nn r_nn) (r_mn r_nn hp1NN)) r_u64_nn h1
      Rat.le_refl rfl) (p2_le_one rfl)
  have heqFit : (n : Rat) * (16 * (n : Rat) + 64 * ((p : Rat) + 1)) * u64 * ratSq R.M_r =
      (16 * (n : Rat) + 64 * ((p : Rat) + 1)) * u64 * R.M_fit := by rw [hMfitDef]; ac_rfl
  rw [heqFit] at hr2Ub
  have hr2Le : f64ValRat r2_hi ≤
      2 * R.M_fit + (n : Rat) * 96 * ((p : Rat) + 1) * (R.M_r + 1) * eta64 := by
    have h1 := r_tr hr2Ub (r_ar (r_add_le hnsBd (r_scale_le hBigU R.M_fit_nonneg)))
    rwa [← r_two_mul] at h1
  have hHalfNN : 0 ≤ (1 / 2) * f64ValRat r2_hi := r_mn (r_qnn 1 2 rfl) (r_tr hnsNN hr2Lo)
  have hMfit880 : R.M_fit ≤ pow2Z 880 :=
    p2_mul_le r_nn (ratSq_nonneg _) hn20 (p2_mul_le (c := 860) hMr0 hMr0 hMr430 hMr430 rfl) rfl
  have heTerm880 : (n : Rat) * 96 * ((p : Rat) + 1) * (R.M_r + 1) * eta64 ≤ pow2Z 880 := by
    have h1 : (n : Rat) * ((p : Rat) + 1) * (R.M_r + 1) * eta64 ≤ pow2Z (-603) :=
      p2_mul_le (r_mn (r_mn r_nn hp1NN) hMr1NN) r_eta_nn
        (p2_mul_le (c := 472) (r_mn r_nn hp1NN) hMr1NN
          (p2_mul_le (c := 41) r_nn hp1NN hn20 hp21 rfl)
          (p2_sum1 430 hMr430 (p2_one_le (b := 430) rfl) rfl rfl) rfl) Rat.le_refl rfl
    rw [show (n : Rat) * 96 * ((p : Rat) + 1) * (R.M_r + 1) * eta64 =
      96 * ((n : Rat) * ((p : Rat) + 1) * (R.M_r + 1) * eta64) by ac_rfl]
    exact r_tr (r_ml h1 r_nn) (p2_nat_mul_le 96 7 (-603) 880 rfl rfl)
  have h950 : ((1 / 2) * f64ValRat r2_hi).abs ≤ pow2Z 950 := by
    rw [r_abs_nn hHalfNN]
    refine r_tr (r_scale_le (r_qle_n 1 2 1 rfl) (r_tr hnsNN hr2Lo)) (r_tr hr2Le ?_)
    exact p2_sum_le (k := 881) (r_tr (r_ml hMfit880 r_nn) (p2_nat_mul_le 2 1 880 881 rfl rfl))
      heTerm880 rfl rfl rfl
  refine ⟨h950, fun fit_hi hfGe hfLe => ⟨r_tr (r_ml hr2Lo (r_qnn 1 2 rfl)) hfGe, ?_⟩⟩
  rw [r_abs_nn hHalfNN] at hfLe
  have hHalfR2 : (1 / 2) * f64ValRat r2_hi ≤ (1 / 2) * normSqRes +
      (8 * (n : Rat) + 32 * ((p : Rat) + 1)) * u64 * R.M_fit +
      48 * (n : Rat) * ((p : Rat) + 1) * (R.M_r + 1) * eta64 := by
    have h1 := r_ml hr2Ub (r_qnn 1 2 rfl)
    rw [Rat.mul_add (1 / 2 : Rat), Rat.mul_add (1 / 2 : Rat)] at h1
    rwa [show (1 / 2 : Rat) * ((16 * (n : Rat) + 64 * ((p : Rat) + 1)) * u64 * R.M_fit) =
        (((1 / 2) * 16) * (n : Rat) + ((1 / 2) * 64) * ((p : Rat) + 1)) * u64 * R.M_fit by
          rw [Rat.add_mul (16 * (n : Rat)), Rat.add_mul (16 * (n : Rat) * u64),
            Rat.mul_add (1 / 2 : Rat), Rat.add_mul (((1 / 2) * 16) * (n : Rat)),
            Rat.add_mul (((1 / 2) * 16) * (n : Rat) * u64)]; ac_rfl,
      r_qmul_n 1 2 16 8 rfl, r_qmul_n 1 2 64 32 rfl,
      show (1 / 2 : Rat) * ((n : Rat) * 96 * ((p : Rat) + 1) * (R.M_r + 1) * eta64) =
        ((1 / 2) * 96) * (n : Rat) * ((p : Rat) + 1) * (R.M_r + 1) * eta64 by ac_rfl,
      r_qmul_n 1 2 96 48 rfl] at h1
  have h2uBd : 4 * u64 * ((1 / 2) * f64ValRat r2_hi) ≤ 4 * u64 * R.M_fit +
      12 * (n : Rat) * ((p : Rat) + 1) * (R.M_r + 1) * eta64 := by
    rw [show 4 * u64 * ((1 / 2) * f64ValRat r2_hi) = (2 * u64) * f64ValRat r2_hi by
      rw [show 4 * u64 * ((1 / 2) * f64ValRat r2_hi) = (4 * (1 / 2)) * u64 * f64ValRat r2_hi by
        ac_rfl, r_nmul_q 4 1 2 2 rfl]]
    have h1 := r_ml hr2Le (r_mn (r_n0 2) r_u64_nn)
    rw [Rat.mul_add (2 * u64), show 2 * u64 * (2 * R.M_fit) = (2 * 2) * u64 * R.M_fit by ac_rfl,
      r_nmul 2 2 4 rfl] at h1
    refine r_tr h1 (r_al ?_)
    rw [show 2 * u64 * ((n : Rat) * 96 * ((p : Rat) + 1) * (R.M_r + 1) * eta64) =
        ((2 * u64) * 96) * ((n : Rat) * ((p : Rat) + 1) * (R.M_r + 1) * eta64) by ac_rfl,
      show 12 * (n : Rat) * ((p : Rat) + 1) * (R.M_r + 1) * eta64 =
        12 * ((n : Rat) * ((p : Rat) + 1) * (R.M_r + 1) * eta64) by ac_rfl]
    exact r_mr (r_tr (r_mr (r_u64_le_frac 2 1 1 8 rfl rfl rfl) r_nn) (r_qmul_n_le 1 8 96 12 rfl))
      (r_mn (r_mn (r_mn r_nn hp1NN) hMr1NN) r_eta_nn)
  have hComb := r_tr hfLe (r_add3_le hHalfR2 h2uBd Rat.le_refl)
  refine r_tr hComb ?_
  have hU1 : (8 * (n : Rat) + 32 * ((p : Rat) + 1)) * u64 * R.M_fit + 4 * u64 * R.M_fit ≤
      128 * ((n : Rat) + (p : Rat) + 1) * u64 * R.M_fit := by
    have hF := r_mn r_u64_nn R.M_fit_nonneg
    rw [show (8 * (n : Rat) + 32 * ((p : Rat) + 1)) * u64 * R.M_fit + 4 * u64 * R.M_fit =
        8 * ((n : Rat) * (u64 * R.M_fit)) + 32 * ((p : Rat) * (u64 * R.M_fit)) +
          (32 + 4) * (u64 * R.M_fit) by
            rw [Rat.mul_add 32, Rat.mul_one, Rat.add_mul (8 * (n : Rat)),
              Rat.add_mul (8 * (n : Rat) * u64), Rat.add_mul (32 * (p : Rat)) 32,
              Rat.add_mul (32 * (p : Rat) * u64), Rat.add_mul (32 : Rat) 4]; ac_rfl,
      r_nadd 32 4 36 rfl,
      show 128 * ((n : Rat) + (p : Rat) + 1) * u64 * R.M_fit =
        128 * ((n : Rat) * (u64 * R.M_fit)) + 128 * ((p : Rat) * (u64 * R.M_fit)) +
          128 * (u64 * R.M_fit) by
            rw [Rat.mul_add 128, Rat.mul_add 128, Rat.mul_one, Rat.add_mul, Rat.add_mul,
              Rat.add_mul, Rat.add_mul]; ac_rfl]
    exact r_add3_le (r_mr (r_nle 8 128 rfl) (r_mn r_nn hF))
      (r_mr (r_nle 32 128 rfl) (r_mn r_nn hF)) (r_mr (r_nle 36 128 rfl) hF)
  have hE1 : 48 * (n : Rat) * ((p : Rat) + 1) * (R.M_r + 1) * eta64 +
      12 * (n : Rat) * ((p : Rat) + 1) * (R.M_r + 1) * eta64 + 4 * eta64 ≤
      128 * ((n : Rat) * (p : Rat) + (n : Rat) + (p : Rat) + 1) * (R.M_r + 1) * eta64 := by
    have hMrE : 0 ≤ (R.M_r + 1) * eta64 := r_mn hMr1NN r_eta_nn
    have h4e : 4 * eta64 ≤ 4 * ((R.M_r + 1) * eta64) := by
      rw [show 4 * ((R.M_r + 1) * eta64) = (R.M_r + 1) * (4 * eta64) by ac_rfl]
      exact r_le_scale (r_le_add_l hMr0) (r_mn r_nn r_eta_nn)
    refine r_tr (r_al h4e) ?_
    rw [show 48 * (n : Rat) * ((p : Rat) + 1) * (R.M_r + 1) * eta64 +
        12 * (n : Rat) * ((p : Rat) + 1) * (R.M_r + 1) * eta64 + 4 * ((R.M_r + 1) * eta64) =
      (48 + 12) * ((n : Rat) * (p : Rat) * ((R.M_r + 1) * eta64)) +
        (48 + 12) * ((n : Rat) * ((R.M_r + 1) * eta64)) + 4 * ((R.M_r + 1) * eta64) by
          rw [Rat.add_mul (48 : Rat) 12, Rat.add_mul (48 : Rat) 12,
            Rat.mul_add (48 * (n : Rat)), Rat.mul_one,
            Rat.mul_add (12 * (n : Rat)), Rat.mul_one, Rat.add_mul (48 * (n : Rat) * (p : Rat)),
            Rat.add_mul (48 * (n : Rat) * (p : Rat) * (R.M_r + 1)),
            Rat.add_mul (12 * (n : Rat) * (p : Rat)),
            Rat.add_mul (12 * (n : Rat) * (p : Rat) * (R.M_r + 1))]; ac_rfl,
      r_nadd 48 12 60 rfl,
      show 128 * ((n : Rat) * (p : Rat) + (n : Rat) + (p : Rat) + 1) * (R.M_r + 1) * eta64 =
        (128 * ((n : Rat) * (p : Rat) * ((R.M_r + 1) * eta64)) +
          128 * ((n : Rat) * ((R.M_r + 1) * eta64)) + 128 * ((R.M_r + 1) * eta64)) +
        128 * ((p : Rat) * ((R.M_r + 1) * eta64)) by
          rw [Rat.mul_add 128, Rat.mul_add 128, Rat.mul_add 128, Rat.mul_one,
            Rat.add_mul, Rat.add_mul, Rat.add_mul, Rat.add_mul, Rat.add_mul, Rat.add_mul]; ac_rfl]
    exact r_tr (r_add3_le (r_mr (r_nle 60 128 rfl) (r_mn (r_mn r_nn r_nn) hMrE))
      (r_mr (r_nle 60 128 rfl) (r_mn r_nn hMrE)) (r_mr (r_nle 4 128 rfl) hMrE))
      (r_le_add_r (r_mn r_nn (r_mn r_nn hMrE)))
  rw [show (1 / 2) * normSqRes + (8 * (n : Rat) + 32 * ((p : Rat) + 1)) * u64 * R.M_fit +
      48 * (n : Rat) * ((p : Rat) + 1) * (R.M_r + 1) * eta64 +
      (4 * u64 * R.M_fit + 12 * (n : Rat) * ((p : Rat) + 1) * (R.M_r + 1) * eta64) + 4 * eta64 =
    (1 / 2) * normSqRes +
      ((8 * (n : Rat) + 32 * ((p : Rat) + 1)) * u64 * R.M_fit + 4 * u64 * R.M_fit) +
      (48 * (n : Rat) * ((p : Rat) + 1) * (R.M_r + 1) * eta64 +
        12 * (n : Rat) * ((p : Rat) + 1) * (R.M_r + 1) * eta64 + 4 * eta64) by ac_rfl]
  exact r_add3_le Rat.le_refl hU1 hE1

public theorem primalComp_final_P_hi {n p : Nat} {B : BwenProblem n p} (R : BwenBoxRegime B)
    {β : RVec p} {fit_hi reg_hi : BitVec 64}
    (hFitLo : (1 / 2) * normSq (B.res β) ≤ f64ValRat fit_hi)
    (hFitBd : (1 / 2) * normSq (B.res β) ≤ R.M_fit)
    (hFitUb : f64ValRat fit_hi ≤ (1 / 2) * normSq (B.res β) +
      128 * ((n : Rat) + (p : Rat) + 1) * u64 * R.M_fit +
      128 * ((n : Rat) * (p : Rat) + (n : Rat) + (p : Rat) + 1) * (R.M_r + 1) * eta64)
    (hRegLo : finSum (fun c => B.penCoord c (β c)) ≤ f64ValRat reg_hi)
    (hRegNN : 0 ≤ finSum (fun c => B.penCoord c (β c)))
    (hRegBd : finSum (fun c => B.penCoord c (β c)) ≤ R.M_reg)
    (hRegUb : f64ValRat reg_hi ≤ finSum (fun c => B.penCoord c (β c)) +
      (p : Rat) * (48 * u64 * R.M_reg + 32 * (R.M_ρ + 1) * eta64)) :
    (f64ValRat fit_hi + f64ValRat reg_hi).abs ≤ pow2Z 950 ∧
    (∀ pHi : BitVec 64,
      f64ValRat fit_hi + f64ValRat reg_hi ≤ f64ValRat pHi →
      f64ValRat pHi ≤ f64ValRat fit_hi + f64ValRat reg_hi +
        4 * u64 * (f64ValRat fit_hi + f64ValRat reg_hi).abs + 4 * eta64 →
      B.obj β ≤ f64ValRat pHi ∧ f64ValRat pHi ≤ B.obj β + R.E_primal_hi) := by
  have hnM := R.hDims.2.1; have hpM := R.hDims.2.2.2
  have hn20 := r_dim20 hnM; have hp20 := r_dim20 hpM
  have hMr0 := R.M_r_nonneg; have hMr430 := regime_M_r_le_430 R
  have hMfitNN := R.M_fit_nonneg; have hMregNN := R.M_reg_nonneg
  have hMfit880 : R.M_fit ≤ pow2Z 880 :=
    p2_mul_le r_nn (ratSq_nonneg _) hn20 (p2_mul_le (c := 860) hMr0 hMr0 hMr430 hMr430 rfl) rfl
  have hMreg880 : R.M_reg ≤ pow2Z 880 := r_tr (regime_M_reg_le_625 R) (p2_le rfl)
  have hFitNN : 0 ≤ f64ValRat fit_hi := r_tr (r_mn (r_qnn 1 2 rfl) (normSq_nonneg _)) hFitLo
  have hRegNN' : 0 ≤ f64ValRat reg_hi := r_tr hRegNN hRegLo
  have hnp1NN : 0 ≤ (n : Rat) + (p : Rat) + 1 := r_an (r_an r_nn r_nn) r_nn
  have hnpQuadNN : 0 ≤ (n : Rat) * (p : Rat) + (n : Rat) + (p : Rat) + 1 :=
    r_an (r_an (r_an (r_mn r_nn r_nn) r_nn) r_nn) r_nn
  have hMrMρ1NN : 0 ≤ R.M_r + R.M_ρ + 1 := r_an (r_an hMr0 R.hMρ) r_nn
  have hTotNN1 : 0 ≤ ((n : Rat) + (p : Rat) + 1) * u64 * (R.M_fit + R.M_reg) :=
    r_mn (r_mn hnp1NN r_u64_nn) (r_an hMfitNN hMregNN)
  have hTotNN2 : 0 ≤ ((n : Rat) * (p : Rat) + (n : Rat) + (p : Rat) + 1) *
      (R.M_r + R.M_ρ + 1) * eta64 := r_mn (r_mn hnpQuadNN hMrMρ1NN) r_eta_nn
  have hpLeNP1 : (p : Rat) ≤ (n : Rat) + (p : Rat) + 1 :=
    r_tr (r_le_add_l (a := (n : Rat)) r_nn) (r_le_add_r r_nn)
  have hpLeQuad : (p : Rat) ≤ (n : Rat) * (p : Rat) + (n : Rat) + (p : Rat) + 1 :=
    r_tr (r_le_add_l (a := (n : Rat) * (p : Rat) + (n : Rat)) (r_an (r_mn r_nn r_nn) r_nn))
      (r_le_add_r r_nn)
  have hMr1Le : R.M_r + 1 ≤ R.M_r + R.M_ρ + 1 := by
    rw [show R.M_r + R.M_ρ + 1 = (R.M_r + 1) + R.M_ρ by ac_rfl]; exact r_le_add_r R.hMρ
  have hMρ1Le : R.M_ρ + 1 ≤ R.M_r + R.M_ρ + 1 := by
    rw [Rat.add_assoc R.M_r]; exact r_le_add_l hMr0
  have hUsmall : 128 * ((n : Rat) + (p : Rat) + 1) * u64 ≤ 1 := by
    have h29 : 128 * ((n : Rat) + (p : Rat) + 1) ≤ pow2Z 29 :=
      r_tr (r_ml (p2_sum_le (k := 21) (p2_sum1 20 hn20 hp20 rfl rfl) (p2_one_le (b := 21) rfl)
        rfl rfl rfl) r_nn) (p2_nat_mul_le 128 7 22 29 rfl rfl)
    exact r_tr (p2_mul_le (c := -24) (r_mn r_nn hnp1NN) r_u64_nn h29 Rat.le_refl rfl)
      (p2_le_one rfl)
  have h48pu : 48 * (p : Rat) * u64 ≤ 1 := by
    rw [Rat.mul_assoc 48]
    exact r_tr (r_ml (r_dim_u64 hpM) r_nn)
      (r_tr (p2_nat_mul_le 48 6 (-33) 0 rfl rfl) (p2_le_one rfl))
  have hE3 : 128 * ((n : Rat) * (p : Rat) + (n : Rat) + (p : Rat) + 1) * (R.M_r + 1) * eta64 ≤
      128 * ((n : Rat) * (p : Rat) + (n : Rat) + (p : Rat) + 1) * (R.M_r + R.M_ρ + 1) * eta64 :=
    r_mr (r_ml hMr1Le (r_mn r_nn hnpQuadNN)) r_eta_nn
  have hE4 : (p : Rat) * (32 * (R.M_ρ + 1) * eta64) ≤
      32 * ((n : Rat) * (p : Rat) + (n : Rat) + (p : Rat) + 1) * (R.M_r + R.M_ρ + 1) * eta64 := by
    rw [show (p : Rat) * (32 * (R.M_ρ + 1) * eta64) = 32 * (p : Rat) * (R.M_ρ + 1) * eta64 by
      ac_rfl]
    exact r_mr (rat_mul_le_mul (r_mn r_nn r_nn) (r_an R.hMρ r_nn) (r_ml hpLeQuad r_nn) hMρ1Le)
      r_eta_nn
  have hSumLe : f64ValRat fit_hi + f64ValRat reg_hi ≤
      2 * (R.M_fit + R.M_reg) +
      160 * ((n : Rat) * (p : Rat) + (n : Rat) + (p : Rat) + 1) * (R.M_r + R.M_ρ + 1) * eta64 := by
    have hF : f64ValRat fit_hi ≤ 2 * R.M_fit +
        128 * ((n : Rat) * (p : Rat) + (n : Rat) + (p : Rat) + 1) *
          (R.M_r + R.M_ρ + 1) * eta64 := by
      have h1 := r_tr hFitUb (r_add3_le hFitBd (r_scale_le hUsmall hMfitNN) hE3)
      rwa [← r_two_mul] at h1
    have hG : f64ValRat reg_hi ≤ 2 * R.M_reg +
        32 * ((n : Rat) * (p : Rat) + (n : Rat) + (p : Rat) + 1) * (R.M_r + R.M_ρ + 1) * eta64 := by
      rw [Rat.mul_add (p : Rat), ← Rat.add_assoc] at hRegUb
      have h1 : (p : Rat) * (48 * u64 * R.M_reg) ≤ R.M_reg := by
        rw [show (p : Rat) * (48 * u64 * R.M_reg) = (48 * (p : Rat) * u64) * R.M_reg by ac_rfl]
        exact r_scale_le h48pu hMregNN
      have h2 := r_tr hRegUb (r_add3_le hRegBd h1 hE4)
      rwa [← r_two_mul] at h2
    have h1 := r_add_le hF hG
    rwa [show 2 * R.M_fit +
        128 * ((n : Rat) * (p : Rat) + (n : Rat) + (p : Rat) + 1) * (R.M_r + R.M_ρ + 1) * eta64 +
        (2 * R.M_reg +
          32 * ((n : Rat) * (p : Rat) + (n : Rat) + (p : Rat) + 1) * (R.M_r + R.M_ρ + 1) * eta64) =
      2 * (R.M_fit + R.M_reg) +
        (128 + 32) * (((n : Rat) * (p : Rat) + (n : Rat) + (p : Rat) + 1) *
          (R.M_r + R.M_ρ + 1) * eta64) by
            rw [Rat.mul_add 2, Rat.add_mul (128 : Rat) 32]; ac_rfl,
      r_nadd 128 32 160 rfl,
      show 160 * (((n : Rat) * (p : Rat) + (n : Rat) + (p : Rat) + 1) *
          (R.M_r + R.M_ρ + 1) * eta64) =
        160 * ((n : Rat) * (p : Rat) + (n : Rat) + (p : Rat) + 1) * (R.M_r + R.M_ρ + 1) * eta64
        by ac_rfl] at h1
  have hArg950 : (f64ValRat fit_hi + f64ValRat reg_hi).abs ≤ pow2Z 950 := by
    rw [r_abs_nn (r_an hFitNN hRegNN')]
    have hA : 2 * (R.M_fit + R.M_reg) ≤ pow2Z 882 :=
      r_tr (r_ml (p2_sum1 880 hMfit880 hMreg880 rfl rfl) r_nn) (p2_nat_mul_le 2 1 881 882 rfl rfl)
    have hB : 160 * ((n : Rat) * (p : Rat) + (n : Rat) + (p : Rat) + 1) *
        (R.M_r + R.M_ρ + 1) * eta64 ≤ pow2Z 882 := by
      have hnp : (n : Rat) * (p : Rat) + (n : Rat) + (p : Rat) + 1 ≤ pow2Z 42 := by
        rw [Rat.add_assoc ((n : Rat) * (p : Rat) + (n : Rat))]
        exact p2_sum_le (k := 41)
          (p2_sum1 40 (p2_mul_le r_nn r_nn hn20 hp20 (c := 40) rfl) hn20 rfl rfl)
          (p2_sum1 40 hp20 (p2_one_le (b := 40) rfl) rfl rfl) rfl rfl rfl
      have hMr : R.M_r + R.M_ρ + 1 ≤ pow2Z 432 :=
        p2_sum_le (k := 431) (p2_sum1 430 hMr430
          (r_tr R.hNoOverflow.2.2.2.2.1 (p2_le (b := 430) rfl)) rfl rfl)
          (p2_one_le (b := 431) rfl) rfl rfl rfl
      have h1 : ((n : Rat) * (p : Rat) + (n : Rat) + (p : Rat) + 1) *
          (R.M_r + R.M_ρ + 1) * eta64 ≤ pow2Z (-601) :=
        p2_mul_le (r_mn hnpQuadNN hMrMρ1NN) r_eta_nn
          (p2_mul_le (c := 474) hnpQuadNN hMrMρ1NN hnp hMr rfl) Rat.le_refl rfl
      rw [show 160 * ((n : Rat) * (p : Rat) + (n : Rat) + (p : Rat) + 1) *
          (R.M_r + R.M_ρ + 1) * eta64 =
        160 * (((n : Rat) * (p : Rat) + (n : Rat) + (p : Rat) + 1) *
          (R.M_r + R.M_ρ + 1) * eta64) by ac_rfl]
      exact r_tr (r_ml h1 r_nn) (p2_nat_mul_le 160 8 (-601) 882 rfl rfl)
    exact r_tr hSumLe (p2_sum_le (k := 882) hA hB rfl rfl rfl)
  refine ⟨hArg950, fun pHi hpGe hpLe => ?_⟩
  rw [r_abs_nn (r_an hFitNN hRegNN')] at hpLe
  unfold BwenProblem.obj BwenBoxRegime.E_primal_hi
  refine ⟨r_tr (r_add_le hFitLo hRegLo) hpGe, ?_⟩
  have h4u : 4 * u64 * (f64ValRat fit_hi + f64ValRat reg_hi) ≤
      8 * ((n : Rat) + (p : Rat) + 1) * u64 * (R.M_fit + R.M_reg) +
      20 * ((n : Rat) * (p : Rat) + (n : Rat) + (p : Rat) + 1) * (R.M_r + R.M_ρ + 1) * eta64 := by
    have h1 := r_ml hSumLe (r_mn (r_n0 4) r_u64_nn)
    rw [Rat.mul_add (4 * u64) (2 * (R.M_fit + R.M_reg))] at h1
    have hA : 4 * u64 * (2 * (R.M_fit + R.M_reg)) ≤
        8 * ((n : Rat) + (p : Rat) + 1) * u64 * (R.M_fit + R.M_reg) := by
      rw [show 4 * u64 * (2 * (R.M_fit + R.M_reg)) = (4 * 2) * (u64 * (R.M_fit + R.M_reg)) by
          ac_rfl, r_nmul 4 2 8 rfl,
        show 8 * ((n : Rat) + (p : Rat) + 1) * u64 * (R.M_fit + R.M_reg) =
          ((n : Rat) + (p : Rat) + 1) * (8 * (u64 * (R.M_fit + R.M_reg))) by ac_rfl]
      exact r_le_scale (r_le_add_l (r_an r_nn r_nn))
        (r_mn r_nn (r_mn r_u64_nn (r_an hMfitNN hMregNN)))
    have hB : 4 * u64 * (160 * ((n : Rat) * (p : Rat) + (n : Rat) + (p : Rat) + 1) *
        (R.M_r + R.M_ρ + 1) * eta64) ≤
        20 * ((n : Rat) * (p : Rat) + (n : Rat) + (p : Rat) + 1) * (R.M_r + R.M_ρ + 1) * eta64 := by
      rw [show 4 * u64 * (160 * ((n : Rat) * (p : Rat) + (n : Rat) + (p : Rat) + 1) *
            (R.M_r + R.M_ρ + 1) * eta64) =
          (4 * u64 * 160) * (((n : Rat) * (p : Rat) + (n : Rat) + (p : Rat) + 1) *
            (R.M_r + R.M_ρ + 1) * eta64) by ac_rfl,
        show 20 * ((n : Rat) * (p : Rat) + (n : Rat) + (p : Rat) + 1) *
            (R.M_r + R.M_ρ + 1) * eta64 =
          20 * (((n : Rat) * (p : Rat) + (n : Rat) + (p : Rat) + 1) *
            (R.M_r + R.M_ρ + 1) * eta64) by ac_rfl]
      exact r_mr (r_tr (r_mr u64_4_le_one_div_8 r_nn) (r_qmul_n_le 1 8 160 20 rfl)) hTotNN2
    exact r_tr h1 (r_add_le hA hB)
  have hE2 : 4 * eta64 ≤
      4 * ((n : Rat) * (p : Rat) + (n : Rat) + (p : Rat) + 1) * (R.M_r + R.M_ρ + 1) * eta64 := by
    have h1 : (1 : Rat) ≤
        ((n : Rat) * (p : Rat) + (n : Rat) + (p : Rat) + 1) * (R.M_r + R.M_ρ + 1) := by
      have := rat_mul_le_mul (r_n0 1) (r_n0 1)
        (r_le_add_l (r_an (r_an (r_mn (r_nn (n := n)) (r_nn (n := p))) (r_nn (n := n)))
          (r_nn (n := p))))
        (r_le_add_l (r_an hMr0 R.hMρ))
      rwa [Rat.one_mul] at this
    rw [show 4 * ((n : Rat) * (p : Rat) + (n : Rat) + (p : Rat) + 1) *
        (R.M_r + R.M_ρ + 1) * eta64 =
      (((n : Rat) * (p : Rat) + (n : Rat) + (p : Rat) + 1) * (R.M_r + R.M_ρ + 1)) * (4 * eta64) by
        ac_rfl]
    exact r_le_scale h1 (r_mn r_nn r_eta_nn)
  have hF2 : (p : Rat) * (48 * u64 * R.M_reg) ≤
      48 * ((n : Rat) + (p : Rat) + 1) * u64 * (R.M_fit + R.M_reg) := by
    rw [show (p : Rat) * (48 * u64 * R.M_reg) = 48 * (p : Rat) * u64 * R.M_reg by ac_rfl]
    exact rat_mul_le_mul (r_mn (r_mn r_nn r_nn) r_u64_nn) hMregNN
      (r_mr (r_ml hpLeNP1 r_nn) r_u64_nn) (r_le_add_l hMfitNN)
  have hF3 : 128 * ((n : Rat) + (p : Rat) + 1) * u64 * R.M_fit ≤
      128 * ((n : Rat) + (p : Rat) + 1) * u64 * (R.M_fit + R.M_reg) :=
    r_ml (r_le_add_r hMregNN) (r_mn (r_mn r_nn hnp1NN) r_u64_nn)
  rw [Rat.mul_add (p : Rat), ← Rat.add_assoc] at hRegUb
  have hComb := r_tr hpLe (r_add3_le (r_add_le (r_tr hFitUb (r_add3_le Rat.le_refl hF3 hE3))
    (r_tr hRegUb (r_add3_le Rat.le_refl hF2 hE4))) h4u hE2)
  refine r_tr hComb ?_
  rw [show (1 / 2) * normSq (B.res β) +
      128 * ((n : Rat) + (p : Rat) + 1) * u64 * (R.M_fit + R.M_reg) +
      128 * ((n : Rat) * (p : Rat) + (n : Rat) + (p : Rat) + 1) * (R.M_r + R.M_ρ + 1) * eta64 +
      (finSum (fun c => B.penCoord c (β c)) +
        48 * ((n : Rat) + (p : Rat) + 1) * u64 * (R.M_fit + R.M_reg) +
        32 * ((n : Rat) * (p : Rat) + (n : Rat) + (p : Rat) + 1) * (R.M_r + R.M_ρ + 1) * eta64) +
      (8 * ((n : Rat) + (p : Rat) + 1) * u64 * (R.M_fit + R.M_reg) +
        20 * ((n : Rat) * (p : Rat) + (n : Rat) + (p : Rat) + 1) * (R.M_r + R.M_ρ + 1) * eta64) +
      4 * ((n : Rat) * (p : Rat) + (n : Rat) + (p : Rat) + 1) * (R.M_r + R.M_ρ + 1) * eta64 =
    ((1 / 2) * normSq (B.res β) + finSum (fun c => B.penCoord c (β c))) +
      (((128 + 48) + 8) * (((n : Rat) + (p : Rat) + 1) * u64 * (R.M_fit + R.M_reg)) +
        (((128 + 32) + 20) + 4) * (((n : Rat) * (p : Rat) + (n : Rat) + (p : Rat) + 1) *
          (R.M_r + R.M_ρ + 1) * eta64)) by
            rw [Rat.add_mul (128 + 48 : Rat) 8, Rat.add_mul (128 : Rat) 48,
              Rat.add_mul ((128 + 32) + 20 : Rat) 4, Rat.add_mul (128 + 32 : Rat) 20,
              Rat.add_mul (128 : Rat) 32]; ac_rfl,
    r_nadd 128 48 176 rfl, r_nadd 176 8 184 rfl, r_nadd 128 32 160 rfl,
    r_nadd 160 20 180 rfl, r_nadd 180 4 184 rfl]
  refine r_al (r_add_le ?_ ?_)
  · rw [show 512 * ((n : Rat) + (p : Rat) + 1) * u64 * (R.M_fit + R.M_reg) =
      512 * (((n : Rat) + (p : Rat) + 1) * u64 * (R.M_fit + R.M_reg)) by ac_rfl]
    exact r_mr (r_nle 184 512 rfl) hTotNN1
  · rw [show 512 * ((n : Rat) * (p : Rat) + (n : Rat) + (p : Rat) + 1) *
        (R.M_r + R.M_ρ + 1) * eta64 =
      512 * (((n : Rat) * (p : Rat) + (n : Rat) + (p : Rat) + 1) *
        (R.M_r + R.M_ρ + 1) * eta64) by ac_rfl]
    exact r_mr (r_nle 184 512 rfl) hTotNN2


end LeanQbe.T.Examples.NumOpt.Proofs.DualGap.PrimalCompMath
