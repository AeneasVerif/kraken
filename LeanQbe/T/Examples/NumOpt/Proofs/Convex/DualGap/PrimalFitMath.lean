/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.NumOpt.Proofs.Convex.DualGap.Specs
public import LeanQbe.T.Examples.NumOpt.Proofs.Convex.DualGap.PrimalCompMath
import LeanQbe.T.Examples.NumOpt.Proofs.Convex.DualGap.Iv64ScalarComp
import LeanQbe.T.Examples.NumOpt.Proofs.Convex.DualGap.Iv64DotComp
import LeanQbe.T.Examples.NumOpt.Proofs.PrimalResMath
import LeanQbe.T.FlatLemmas
import LeanQbe.T.Examples.GrindCheckers.Common.ProofPrelude

/-!
# `NumOpt.Proofs.DualGap.PrimalFitMath`: Pure Bounds for Vectorized `bwen_primal_upper` (`<= std3`)

Pure rounding & overflow bounds for the AVX2/AVX-512 vectorized residual-norm path in
`bwen_primal_upper` (`iv_dot_and_norm_f64` + `PuNormCtx` + `f64_sqrt_hi` Cauchy–Schwarz fit bound),
discharging the exact `r2_hi` upper bound expected by `PrimalComp.pu_reg_comp_wp`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.NumOpt.Proofs.DualGap.PrimalFitMath

open LeanQbe.T LeanQbe.T.Examples.NumOpt.Spec
open LeanQbe.T.Examples.NumOpt.Proofs
open LeanQbe.T.Examples.NumOpt.Proofs.CheckerSpecs
open LeanQbe.T.Examples.NumOpt.Proofs.PrimalResMath
open LeanQbe.T.Examples.NumOpt.Proofs.DualGap.Specs
open LeanQbe.T.Examples.NumOpt.Proofs.DualGap.Iv64ScalarComp
open LeanQbe.T.Examples.NumOpt.Proofs.DualGap.Iv64DotComp
open LeanQbe.T.Examples.NumOpt.Proofs.DualGap.PrimalCompMath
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
private theorem r_lt_of_not_le {a b : Rat} (h : ¬a ≤ b) : b < a := Rat.not_le.mp h
private theorem r_eq_of_le_le {a b : Rat} (h1 : a ≤ b) (h2 : b ≤ a) : a = b :=
  Rat.le_antisymm h1 h2
private theorem r_ne_of_pos {a : Rat} (h : 0 < a) : a ≠ 0 := Rat.ne_of_gt h
private theorem r_le_of_eq {a b : Rat} (h : a = b) : a ≤ b := h ▸ Rat.le_refl
private theorem r_u64_nn : 0 ≤ u64 := Rat.le_of_lt u64_pos
private theorem r_eta_nn : 0 ≤ eta64 := Rat.le_of_lt eta64_pos
private theorem r_abs_nn {x : Rat} (hx : 0 ≤ x) : x.abs = x := by rw [rat_abs_eq, ite_eq_left hx]
private theorem r_sub_add_cancel (a b : Rat) : a - b + b = a := by
  rw [Rat.sub_eq_add_neg, Rat.add_assoc, Rat.neg_add_cancel, Rat.add_zero]
private theorem r_add_sub_cancel (a b : Rat) : a + b - b = a := by
  rw [Rat.sub_eq_add_neg, Rat.add_assoc, Rat.add_neg_cancel, Rat.add_zero]
private theorem r_add_sub_left (a b : Rat) : a + b - a = b := by
  rw [Rat.add_comm a b, r_add_sub_cancel]
private theorem r_sub_mul (a b c : Rat) : (a - b) * c = a * c - b * c := by
  rw [Rat.sub_eq_add_neg, Rat.add_mul, Rat.neg_mul, ← Rat.sub_eq_add_neg]
private theorem r_mul_sub (a b c : Rat) : a * (b - c) = a * b - a * c := by
  rw [Rat.sub_eq_add_neg, Rat.mul_add, Rat.mul_neg, ← Rat.sub_eq_add_neg]
private theorem r_one_add_mul (c x : Rat) : x + c * x = (1 + c) * x := by
  rw [Rat.add_mul, Rat.one_mul]
private theorem r_one_sub_mul (c x : Rat) : x - c * x = (1 - c) * x := by
  rw [r_sub_mul, Rat.one_mul]
private theorem r_scale_le {c x : Rat} (hc : c ≤ 1) (hx : 0 ≤ x) : c * x ≤ x := by
  have := r_mr hc hx; rwa [Rat.one_mul] at this
private theorem r_le_scale {c x : Rat} (hc : 1 ≤ c) (hx : 0 ≤ x) : x ≤ c * x := by
  have := r_mr hc hx; rwa [Rat.one_mul] at this
private theorem r_div_le_mul_of_ge {x d c : Rat} (hx : 0 ≤ x) (hd : 0 < d)
    (h1 : 1 ≤ c * d) : x / d ≤ c * x := by
  rw [rat_div_le_iff hd, show c * x * d = (c * d) * x by ac_rfl]; exact r_le_scale h1 hx
private theorem r_le_of_mul_pos_left {s x y : Rat} (hs : 0 < s) (h : s * x ≤ s * y) : x ≤ y := by
  have h1 := r_ml h (rat_div_nonneg (r_n0 1) hs)
  have hne := r_ne_of_pos hs
  rwa [Rat.div_def, Rat.one_mul, ← Rat.mul_assoc, ← Rat.mul_assoc,
    Rat.inv_mul_cancel _ hne, Rat.one_mul, Rat.one_mul] at h1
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
private theorem r_sq_sub_eq (a b : Rat) : ratSq a - ratSq b = (a - b) * (a + b) := by
  symm; unfold ratSq
  rw [r_sub_mul, Rat.mul_add a a b, Rat.mul_add b a b, Rat.mul_comm b a,
    Rat.sub_eq_add_neg (a * a + a * b), Rat.neg_add, ← Rat.add_assoc, Rat.add_assoc (a * a),
    Rat.add_neg_cancel, Rat.add_zero, ← Rat.sub_eq_add_neg]
private theorem r_am_gm2 (a b : Rat) : 2 * (a * b) ≤ ratSq a + ratSq b := by
  have h := ratSq_nonneg (a - b)
  unfold ratSq at h ⊢
  rw [r_sub_mul, r_mul_sub, r_mul_sub, Rat.mul_comm b a] at h
  have h1 := r_ar (c := 2 * (a * b)) h
  rw [Rat.zero_add] at h1
  rwa [show a * a - a * b - (a * b - b * b) + 2 * (a * b) = a * a + b * b by
    rw [r_two_mul (a * b)]
    simp only [Rat.sub_eq_add_neg, Rat.neg_add, Rat.neg_neg]
    rw [show a * a + -(a * b) + (-(a * b) + b * b) + (a * b + a * b) =
      a * a + b * b + (a * b + -(a * b)) + (a * b + -(a * b)) by ac_rfl,
      Rat.add_neg_cancel, Rat.add_zero, Rat.add_zero]] at h1
private theorem r_am_gm_scaled {a b s A B : Rat} (hs : 0 < s)
    (ha2 : ratSq a ≤ s * A) (hb2 : ratSq s * ratSq b ≤ s * B) : 2 * (a * b) ≤ A + B := by
  have h := r_am_gm2 a (s * b)
  have hsq : ratSq (s * b) = ratSq s * ratSq b := by unfold ratSq; ac_rfl
  rw [hsq] at h
  have h1 : s * (2 * (a * b)) ≤ s * (A + B) := by
    rw [show s * (2 * (a * b)) = 2 * (a * (s * b)) by ac_rfl, Rat.mul_add]
    exact r_tr h (r_add_le ha2 hb2)
  exact r_le_of_mul_pos_left hs h1
private theorem r_sq3_le (a b c : Rat) :
    ratSq (a + b + c) ≤ 3 * (ratSq a + ratSq b + ratSq c) := by
  have h1 := r_am_gm2 a b; have h2 := r_am_gm2 a c; have h3 := r_am_gm2 b c
  have hexp : ratSq (a + b + c) =
      ratSq a + ratSq b + ratSq c + (2 * (a * b) + 2 * (a * c) + 2 * (b * c)) := by
    unfold ratSq
    rw [Rat.add_mul, Rat.add_mul, Rat.mul_add, Rat.mul_add, Rat.mul_add, Rat.mul_add,
      Rat.mul_add, Rat.mul_add, r_two_mul, r_two_mul, r_two_mul]
    rw [Rat.mul_comm b a, Rat.mul_comm c a, Rat.mul_comm c b]; ac_rfl
  rw [hexp]
  have hs := r_add3_le h1 h2 h3
  have h4 := r_al (c := ratSq a + ratSq b + ratSq c) hs
  refine r_tr h4 ?_
  rw [show ratSq a + ratSq b + ratSq c + (ratSq a + ratSq b + (ratSq a + ratSq c) +
      (ratSq b + ratSq c)) =
      (1 + 1 + 1) * (ratSq a + ratSq b + ratSq c) by
        rw [Rat.add_mul, Rat.add_mul, Rat.one_mul]; ac_rfl,
    r_nadd 1 1 2 rfl, r_nadd 2 1 3 rfl]
  exact Rat.le_refl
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
private theorem r_dim1_u64 {d : Nat} (hd : d ≤ bwenMaxDim) :
    ((d : Rat) + 1) * u64 ≤ pow2Z (-32) :=
  p2_mul_le (r_an r_nn r_nn) r_u64_nn
    (p2_sum1 20 (r_dim20 hd) (p2_one_le (b := 20) rfl) rfl rfl) Rat.le_refl rfl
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

private theorem u64_le_2048 : u64 ≤ (1 : Rat) / 2048 := p2_le_frac (-53) 12 1 2048 rfl rfl
private theorem u64_le_1024 : u64 ≤ (1 : Rat) / 1024 := p2_le_frac (-53) 12 1 1024 rfl rfl
private theorem u64_le_16 : u64 ≤ (1 : Rat) / 16 := p2_le_frac (-53) 12 1 16 rfl rfl
private theorem u64_4_le_16 : 4 * u64 ≤ (1 : Rat) / 16 := r_u64_le_frac 4 2 1 16 rfl rfl rfl
private theorem u64_8_le_1024 : 8 * u64 ≤ (1 : Rat) / 1024 := r_u64_le_frac 8 3 1 1024 rfl rfl rfl
private theorem eta_4_le_u16 : 4 * eta64 ≤ (1 / 16) * u64 := by
  have h1 : 4 * eta64 ≤ pow2Z (-57) := r_eta_mul_le_p2 4 2 (-57) rfl rfl
  have h2 : pow2Z (-57) = (1 / 16) * u64 := by
    unfold u64
    rw [show (-57 : Int) = -(4 : Nat) + (-53) from of_decide_eq_true rfl, pow2Z_add,
      pow2Z_neg, pow2Z_ofNat_eq 4, show ((2 ^ 4 : Nat) : Rat) = 16 from rfl]
  exact h2 ▸ h1
private theorem eta_256_le_4 : 256 * eta64 ≤ (1 : Rat) / 4 := r_eta_le_frac 256 8 1 4 rfl rfl rfl
private theorem one_add_4u64_nn : 0 ≤ 1 + 4 * u64 := r_an r_nn (r_mn r_nn r_u64_nn)
private theorem one_add_4u64_le_257_256 : 1 + 4 * u64 ≤ (257 : Rat) / 256 := by
  have h := r_al (c := 1) (r_u64_le_frac 4 2 1 256 rfl rfl rfl)
  rwa [r_nadd_q 1 1 256 257 rfl] at h
private theorem one_add_4u64_le_9_8 : 1 + 4 * u64 ≤ (9 : Rat) / 8 :=
  r_tr one_add_4u64_le_257_256 (r_qle 257 256 9 8 rfl)
private theorem one_add_4u64_le_2 : 1 + 4 * u64 ≤ 2 :=
  r_tr one_add_4u64_le_9_8 (r_qle_n 9 8 2 rfl)
private theorem one_add_4u64_sq : (1 + 4 * u64) * (1 + 4 * u64) ≤ (129 : Rat) / 128 := by
  have h := r_al (c := 1) (r_u64_le_frac 4 2 1 512 rfl rfl rfl)
  rw [r_nadd_q 1 1 512 513 rfl] at h
  exact r_tr (rat_mul_le_mul one_add_4u64_nn one_add_4u64_nn h h)
    (r_qmul_q_le 513 512 513 512 129 128 rfl)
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
private theorem r_pow_diff_le {k d : Nat} (hk : k ≤ d) (hd : d ≤ bwenMaxDim) :
    ratPow (1 + u64) k - 1 ≤ (5 / 4) * (d : Rat) * u64 := by
  have hkd : (k : Rat) * u64 ≤ (d : Rat) * u64 :=
    r_mr (Rat.natCast_le_natCast.mpr hk) r_u64_nn
  have hku : (k : Rat) * u64 ≤ 1 / 8 :=
    r_tr hkd (r_tr (r_dim_u64 hd) (p2_le_frac (-33) 12 1 8 rfl rfl))
  have h18lt : (1 : Rat) / 8 < 1 := by
    have hp : (0 : Rat) < 1 - 1 / 8 := (r_nsub_q 1 1 8 7 rfl).symm ▸ r_qpos 7 8 rfl
    have := Rat.add_lt_add_right (c := (1 : Rat) / 8).mpr hp
    rwa [Rat.zero_add, r_sub_add_cancel] at this
  have hgam := one_add_pow_sub_one_le_gamma r_u64_nn k (r_le_lt hku h18lt)
  unfold highamGamma at hgam
  have h1mk : (7 : Rat) / 8 ≤ 1 - (k : Rat) * u64 := by
    have h := r_sub_le (Rat.le_refl (a := (1 : Rat))) hku
    rwa [r_nsub_q 1 1 8 7 rfl] at h
  have hdiv : (k : Rat) * u64 / (1 - (k : Rat) * u64) ≤ (5 / 4) * ((k : Rat) * u64) :=
    r_div_le_mul_of_ge (r_mn r_nn r_u64_nn) (r_lt_le (r_qpos 7 8 rfl) h1mk)
      (r_tr (r_nle_q 1 35 32 rfl) (r_tr (r_le_of_eq (r_qmul_q 5 4 7 8 35 32 rfl).symm)
        (r_ml h1mk (r_qnn 5 4 rfl))))
  rw [Rat.mul_assoc (5 / 4)]
  exact r_tr hgam (r_tr hdiv (r_ml hkd (r_qnn 5 4 rfl)))
private theorem r_round_hi_le {x y B : Rat} (hxB : x ≤ B)
    (hy : y ≤ x + 4 * u64 * x + 4 * eta64) : y ≤ (1 + 4 * u64) * B + 4 * eta64 := by
  rw [r_one_add_mul] at hy
  exact r_tr hy (r_ar (r_ml hxB one_add_4u64_nn))
private theorem r_round_hi_p2_of_frac {x y : Rat} {k : Int} (hk0 : decide (0 ≤ k) = true)
    (hxB : x ≤ (1 / 256) * pow2Z k) (hy : y ≤ x + 4 * u64 * x + 4 * eta64) : y ≤ pow2Z k := by
  have h1 := r_round_hi_le hxB hy
  have hA : (1 + 4 * u64) * ((1 / 256) * pow2Z k) ≤ (1 / 2) * pow2Z k := by
    rw [← Rat.mul_assoc]
    exact r_mr (r_tr (r_mr one_add_4u64_le_9_8 (r_qnn 1 256 rfl))
      (r_qmul_q_le 9 8 1 256 1 2 rfl)) (Rat.le_of_lt (pow2Z_pos k))
  have hB : 4 * eta64 ≤ (1 / 2) * pow2Z k :=
    r_tr (r_eta_le_frac 4 2 1 2 rfl rfl rfl)
      (r_le_scale (p2_one_le hk0) (r_qnn 1 2 rfl) |> fun h => by rwa [Rat.mul_comm] at h)
  have h2 := r_tr h1 (r_add_le hA hB)
  rwa [← Rat.add_mul, r_qadd_q 1 2 1 2 2 2 rfl, r_qeq_n 2 2 1 rfl, Rat.one_mul] at h2
private theorem r_round_hi_p2 {x y : Rat} {k c : Int} (hk0 : decide (0 ≤ k) = true)
    (hkc : decide (k + 1 ≤ c) = true) (hxB : x ≤ pow2Z k)
    (hy : y ≤ x + 4 * u64 * x + 4 * eta64) : y ≤ pow2Z c := by
  have h1 := r_round_hi_le hxB hy
  have hA : (1 + 4 * u64) * pow2Z k ≤ (9 / 8) * pow2Z k :=
    r_mr one_add_4u64_le_9_8 (Rat.le_of_lt (pow2Z_pos k))
  have hB : 4 * eta64 ≤ (7 / 8) * pow2Z k :=
    r_tr (r_eta_le_frac 4 2 7 8 rfl rfl rfl)
      (r_le_scale (p2_one_le hk0) (r_qnn 7 8 rfl) |> fun h => by rwa [Rat.mul_comm] at h)
  have h2 := r_tr h1 (r_add_le hA hB)
  rw [← Rat.add_mul, r_qadd_q 9 8 7 8 16 8 rfl, r_qeq_n 16 8 2 rfl, ← pow2Z_add_one] at h2
  exact r_tr h2 (p2_le hkc)

/-! ## 1. `PuNormCtx` Scalar Chain & `inv_1mc_hi` Tight Upper Bound -/

/-- Pure bounds for the 6-step `PuNormCtx` scalar prelude in `bwen_primal_upper`:
guarantees all intermediate values stay `≤ 2^950`, `n_denom_lo ≥ 3/4`, `one_m_c_lo ≥ 3/4`,
`eta_n ≤ 14 * n * eta64`, and `inv_1mc_hi ≤ 1 + 3 * n * u64 + 13 * u64`. -/
public theorem puFit_norm_scalar_chain {n : Nat} (hn1 : 1 ≤ n) (hnM : n ≤ bwenMaxDim) :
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
                  0 ≤ f64ValRat inv1mcHi ∧
                  f64ValRat inv1mcHi ≤ 1 + 3 * (n : Rat) * u64 + 13 * u64 := by
  have hn1R : (1 : Rat) ≤ (n : Rat) := Rat.natCast_le_natCast.mpr hn1
  have hnu33 : (n : Rat) * u64 ≤ pow2Z (-33) := r_dim_u64 hnM
  have hne1055 : (n : Rat) * eta64 ≤ pow2Z (-1055) := r_dim_eta hnM
  have hne1054 : (n : Rat) * (2 * eta64) ≤ pow2Z (-1054) := by
    rw [show (n : Rat) * (2 * eta64) = 2 * ((n : Rat) * eta64) by ac_rfl]
    exact r_tr (r_ml hne1055 r_nn) (p2_nat_mul_le 2 1 (-1055) (-1054) rfl rfl)
  have hnuNN0 : 0 ≤ (n : Rat) * u64 := r_mn r_nn r_u64_nn
  have hneNN0 : 0 ≤ (n : Rat) * eta64 := r_mn r_nn r_eta_nn
  have hne0 : 0 ≤ (n : Rat) * (2 * eta64) := r_mn r_nn (r_mn r_nn r_eta_nn)
  have he4Le : 4 * eta64 ≤ (1 / 16) * ((n : Rat) * u64) := by
    rw [← Rat.mul_assoc, Rat.mul_comm (1 / 16 : Rat) (n : Rat), Rat.mul_assoc]
    exact r_tr eta_4_le_u16 (r_le_scale hn1R (r_mn (r_qnn 1 16 rfl) r_u64_nn))
  have h1le950 : (1 : Rat) ≤ pow2Z 950 := p2_one_le rfl
  have hnu16 : (n : Rat) * u64 ≤ (1 : Rat) / 16 := r_tr hnu33 (p2_le_frac (-33) 12 1 16 rfl rfl)
  refine ⟨by rw [r_abs_nn hnuNN0]; exact r_tr hnu33 (p2_le rfl),
          by rw [r_abs_nn hne0]; exact r_tr hne1054 (p2_le rfl),
          fun nuHi hnuGe hnuLe => ?_⟩
  rw [r_abs_nn hnuNN0] at hnuLe
  have hnuNN : 0 ≤ f64ValRat nuHi := r_tr hnuNN0 hnuGe
  have hnuUb : f64ValRat nuHi ≤ (9 / 8) * ((n : Rat) * u64) := by
    have h1 := r_tr hnuLe (r_add3_le Rat.le_refl (r_mr u64_4_le_16 hnuNN0) he4Le)
    rwa [r_one_add_mul, ← Rat.add_mul, r_nadd_q 1 1 16 17 rfl,
      r_qadd_q 17 16 1 16 9 8 rfl] at h1
  have hnuSmall : f64ValRat nuHi ≤ (1 : Rat) / 8 :=
    r_tr hnuUb (r_tr (r_ml hnu16 (r_qnn 9 8 rfl)) (r_qmul_q_le 9 8 1 16 1 8 rfl))
  have h1mnuNN : 0 ≤ 1 - f64ValRat nuHi := r_sub_nn (r_tr hnuSmall (r_qle_n 1 8 1 rfl))
  refine ⟨by rw [r_abs_nn h1mnuNN]; exact r_tr (r_sub_le_self hnuNN) h1le950,
    fun denomLo hdenGe _ => ?_⟩
  rw [r_abs_nn h1mnuNN] at hdenGe
  have hden34 : (3 : Rat) / 4 ≤ f64ValRat denomLo := r_one_sub_round_ge_3_4 hnuNN hnuSmall hdenGe
  have hdenPos : 0 < f64ValRat denomLo := r_lt_le (r_qpos 3 4 rfl) hden34
  have hdivNN : 0 ≤ f64ValRat nuHi / f64ValRat denomLo := rat_div_nonneg hnuNN hdenPos
  have hdivLe : f64ValRat nuHi / f64ValRat denomLo ≤ (4 / 3) * f64ValRat nuHi :=
    r_div_le_mul_of_ge hnuNN hdenPos
      (r_tr (r_le_of_eq (r_qmul_q_n 4 3 3 4 1 rfl).symm) (r_ml hden34 (r_qnn 4 3 rfl)))
  have hdivLe1 : f64ValRat nuHi / f64ValRat denomLo ≤ 1 :=
    r_tr hdivLe (r_tr (r_ml hnuSmall (r_qnn 4 3 rfl)) (r_qmul_q_le_n 4 3 1 8 1 rfl))
  refine ⟨hden34, by rw [r_abs_nn hdivNN]; exact r_tr hdivLe1 h1le950,
    fun coeffHi hcoeffGe hcoeffLe => ?_⟩
  rw [r_abs_nn hdivNN] at hcoeffLe
  have hcoeffNN : 0 ≤ f64ValRat coeffHi := r_tr hdivNN hcoeffGe
  have hcoeffUb : f64ValRat coeffHi ≤ (7 / 4) * (n : Rat) * u64 := by
    have h1 : f64ValRat nuHi / f64ValRat denomLo ≤ (3 / 2) * ((n : Rat) * u64) := by
      have hA := r_tr hdivLe (r_ml hnuUb (r_qnn 4 3 rfl))
      rw [← Rat.mul_assoc] at hA
      exact r_tr hA (r_mr (r_qmul_q_le 4 3 9 8 3 2 rfl) hnuNN0)
    have h2 := r_tr hcoeffLe (r_add3_le Rat.le_refl (r_mr u64_4_le_16 hdivNN) he4Le)
    rw [r_one_add_mul, r_nadd_q 1 1 16 17 rfl] at h2
    have h3 := r_tr h2 (r_ar (r_ml h1 (r_qnn 17 16 rfl)))
    rw [← Rat.mul_assoc, r_qmul_q 17 16 3 2 51 32 rfl, ← Rat.add_mul] at h3
    rw [Rat.mul_assoc]
    exact r_tr h3 (r_mr (r_qadd_q_le 51 32 1 16 7 4 rfl) hnuNN0)
  have hcoeffSmall : f64ValRat coeffHi ≤ (1 : Rat) / 8 := by
    rw [Rat.mul_assoc] at hcoeffUb
    exact r_tr hcoeffUb (r_tr (r_ml hnu16 (r_qnn 7 4 rfl)) (r_qmul_q_le 7 4 1 16 1 8 rfl))
  have h1mcNN : 0 ≤ 1 - f64ValRat coeffHi := r_sub_nn (r_tr hcoeffSmall (r_qle_n 1 8 1 rfl))
  refine ⟨hcoeffNN, hcoeffUb, by rw [r_abs_nn h1mcNN]; exact r_tr (r_sub_le_self hcoeffNN) h1le950,
    fun nEtaHi hneGe hneLe => ?_⟩
  rw [r_abs_nn hne0] at hneLe
  have hneNN : 0 ≤ f64ValRat nEtaHi := r_tr hne0 hneGe
  have h4eLeN : 4 * eta64 ≤ 4 * ((n : Rat) * eta64) := r_ml (r_le_scale hn1R r_eta_nn) r_nn
  have hneUb : f64ValRat nEtaHi ≤ (25 / 4) * ((n : Rat) * eta64) := by
    have h1 := r_tr hneLe (r_add3_le Rat.le_refl (r_mr u64_4_le_16 hne0) h4eLeN)
    rw [show (n : Rat) * (2 * eta64) = 2 * ((n : Rat) * eta64) by ac_rfl,
      ← Rat.mul_assoc (1 / 16), ← Rat.add_mul, ← Rat.add_mul,
      r_qmul_n_q 1 16 2 1 8 rfl, r_nadd_q 2 1 8 17 rfl, r_qadd_n 17 8 4 49 rfl] at h1
    exact r_tr h1 (r_mr (r_qle 49 8 25 4 rfl) hneNN0)
  have hneDivNN : 0 ≤ f64ValRat nEtaHi / f64ValRat denomLo := rat_div_nonneg hneNN hdenPos
  have hneDivLe : f64ValRat nEtaHi / f64ValRat denomLo ≤ (4 / 3) * f64ValRat nEtaHi :=
    r_div_le_mul_of_ge hneNN hdenPos
      (r_tr (r_le_of_eq (r_qmul_q_n 4 3 3 4 1 rfl).symm) (r_ml hden34 (r_qnn 4 3 rfl)))
  have hneDivUb : f64ValRat nEtaHi / f64ValRat denomLo ≤ (25 / 3) * ((n : Rat) * eta64) := by
    have h1 := r_tr hneDivLe (r_ml hneUb (r_qnn 4 3 rfl))
    rw [← Rat.mul_assoc] at h1
    exact r_tr h1 (r_mr (r_qmul_q_le 4 3 25 4 25 3 rfl) hneNN0)
  have hneDiv950 : (f64ValRat nEtaHi / f64ValRat denomLo).abs ≤ pow2Z 950 := by
    rw [r_abs_nn hneDivNN]
    exact r_tr hneDivUb (r_tr (r_mr (r_qle_n 25 3 9 rfl) hneNN0)
      (r_tr (r_ml hne1055 r_nn) (p2_nat_mul_le 9 4 (-1055) 950 rfl rfl)))
  refine ⟨hneDiv950, fun etaN hetaGe hetaLe => ?_⟩
  rw [r_abs_nn hneDivNN] at hetaLe
  have hetaNN : 0 ≤ f64ValRat etaN := r_tr hneDivNN hetaGe
  have hetaUb : f64ValRat etaN ≤ 14 * (n : Rat) * eta64 := by
    have h1 := r_tr hetaLe (r_add3_le Rat.le_refl (r_mr u64_4_le_16 hneDivNN) h4eLeN)
    rw [r_one_add_mul, r_nadd_q 1 1 16 17 rfl] at h1
    have h2 := r_tr h1 (r_ar (r_ml hneDivUb (r_qnn 17 16 rfl)))
    rw [← Rat.mul_assoc, r_qmul_q 17 16 25 3 425 48 rfl, ← Rat.add_mul,
      r_qadd_n 425 48 4 617 rfl] at h2
    rw [Rat.mul_assoc]
    exact r_tr h2 (r_mr (r_qle_n 617 48 14 rfl) hneNN0)
  refine ⟨hetaNN, hetaUb, fun oneMcLo homcGe _ => ?_⟩
  rw [r_abs_nn h1mcNN] at homcGe
  have homc34 : (3 : Rat) / 4 ≤ f64ValRat oneMcLo :=
    r_one_sub_round_ge_3_4 hcoeffNN hcoeffSmall homcGe
  have homcPos : 0 < f64ValRat oneMcLo := r_lt_le (r_qpos 3 4 rfl) homc34
  have hinvNN0 : 0 ≤ 1 / f64ValRat oneMcLo := rat_div_nonneg r_nn homcPos
  have hinvLe43 : 1 / f64ValRat oneMcLo ≤ (4 : Rat) / 3 := by
    rw [rat_div_le_iff homcPos]
    exact r_tr (r_le_of_eq (r_qmul_q_n 4 3 3 4 1 rfl).symm) (r_ml homc34 (r_qnn 4 3 rfl))
  have hinv950 : (1 / f64ValRat oneMcLo).abs ≤ pow2Z 950 := by
    rw [r_abs_nn hinvNN0]
    exact r_tr hinvLe43 (r_tr (r_qle_n 4 3 2 rfl)
      (r_tr (by
        rw [show (2 : Rat) = pow2Z 1 by
          rw [show (1 : Int) = 0 + 1 from rfl, pow2Z_add_one, pow2Z_zero, Rat.mul_one]]
        exact Rat.le_refl)
        (p2_le rfl)))
  refine ⟨homc34, hinv950, fun inv1mcHi hinvGe hinvLe => ?_⟩
  rw [r_abs_nn hinvNN0] at hinvLe
  have hinvNN : 0 ≤ f64ValRat inv1mcHi := r_tr hinvNN0 hinvGe
  have homcLb : 1 - (7 / 4) * (n : Rat) * u64 - 5 * u64 ≤ f64ValRat oneMcLo := by
    have h1 : 4 * u64 * (1 - f64ValRat coeffHi) ≤ 4 * u64 := by
      have := r_ml (r_sub_le_self (a := 1) hcoeffNN) (r_mn (r_n0 4) r_u64_nn)
      rwa [Rat.mul_one] at this
    have h2 : 4 * eta64 ≤ u64 := r_tr eta_4_le_u16 (r_scale_le (r_qle_n 1 16 1 rfl) r_u64_nn)
    have h3 := r_sub_le (r_sub_le (r_sub_le (Rat.le_refl (a := (1 : Rat))) hcoeffUb) h1) h2
    refine r_tr ?_ (r_tr h3 homcGe)
    rw [show 1 - (7 / 4) * (n : Rat) * u64 - 4 * u64 - u64 =
        1 - (7 / 4) * (n : Rat) * u64 - (4 + 1) * u64 by
          simp only [Rat.sub_eq_add_neg, Rat.add_mul, Rat.one_mul, Rat.neg_add]; ac_rfl,
      r_nadd 4 1 5 rfl]
    exact Rat.le_refl
  have hinvDiff : 1 / f64ValRat oneMcLo ≤ 1 + (7 / 3) * (n : Rat) * u64 + 7 * u64 := by
    rw [rat_div_le_iff homcPos]
    have hmul := r_ml homc34 (r_an (r_mn (r_mn (r_qnn 7 3 rfl) (r_nn (n := n))) r_u64_nn)
      (r_mn (r_n0 7) r_u64_nn))
    have h1 : (7 / 4) * (n : Rat) * u64 + 5 * u64 ≤
        ((7 / 3) * (n : Rat) * u64 + 7 * u64) * f64ValRat oneMcLo := by
      refine r_tr ?_ hmul
      rw [Rat.add_mul, show (7 / 3 : Rat) * (n : Rat) * u64 * (3 / 4) =
          ((3 / 4) * (7 / 3)) * ((n : Rat) * u64) by ac_rfl,
        r_qmul_q 3 4 7 3 7 4 rfl, Rat.mul_assoc (7 / 4),
        show 7 * u64 * (3 / 4) = ((3 / 4) * 7) * u64 by ac_rfl]
      exact r_al (r_mr (r_nle_q 5 21 4 rfl |> fun h =>
        r_tr h (r_le_of_eq (r_qmul_n_q 3 4 7 21 4 rfl).symm)) r_u64_nn)
    have h2 : (1 : Rat) ≤ f64ValRat oneMcLo + ((7 / 4) * (n : Rat) * u64 + 5 * u64) := by
      have hA := r_ar (c := (7 / 4) * (n : Rat) * u64 + 5 * u64) homcLb
      rwa [show 1 - (7 / 4) * (n : Rat) * u64 - 5 * u64 + ((7 / 4) * (n : Rat) * u64 + 5 * u64) = 1
        by simp only [Rat.sub_eq_add_neg]; rw [show 1 + -((7 / 4) * (n : Rat) * u64) + -(5 * u64) +
          ((7 / 4) * (n : Rat) * u64 + 5 * u64) = 1 + ((7 / 4) * (n : Rat) * u64 +
            -((7 / 4) * (n : Rat) * u64)) + (5 * u64 + -(5 * u64)) by ac_rfl,
          Rat.add_neg_cancel, Rat.add_zero, Rat.add_neg_cancel, Rat.add_zero]] at hA
    have hexp : (1 + (7 / 3) * (n : Rat) * u64 + 7 * u64) * f64ValRat oneMcLo =
        f64ValRat oneMcLo + ((7 / 3) * (n : Rat) * u64 + 7 * u64) * f64ValRat oneMcLo := by
      rw [Rat.add_assoc 1, Rat.add_mul, Rat.one_mul]
    rw [hexp]; exact r_tr h2 (r_al h1)
  have hinvUb : f64ValRat inv1mcHi ≤ 1 + 3 * (n : Rat) * u64 + 13 * u64 := by
    have h4u : 4 * u64 * (1 / f64ValRat oneMcLo) ≤ (16 / 3) * u64 := by
      have h1 := r_ml hinvLe43 (r_mn (r_n0 4) r_u64_nn)
      rwa [show 4 * u64 * (4 / 3) = ((4 / 3) * 4) * u64 by ac_rfl,
        r_qmul_n_q 4 3 4 16 3 rfl] at h1
    have h1 := r_tr hinvLe (r_add3_le hinvDiff h4u eta_4_le_u16)
    refine r_tr h1 ?_
    rw [show 1 + (7 / 3) * (n : Rat) * u64 + 7 * u64 + (16 / 3) * u64 + (1 / 16) * u64 =
        1 + (7 / 3) * ((n : Rat) * u64) + ((7 + 16 / 3) + 1 / 16) * u64 by
          rw [Rat.add_mul, Rat.add_mul]; ac_rfl,
      r_nadd_q 7 16 3 37 rfl, Rat.mul_assoc 3]
    exact r_add_le (r_al (r_mr (r_qle_n 7 3 3 rfl) hnuNN0))
      (r_mr (r_qadd_q_le_n 37 3 1 16 13 rfl) r_u64_nn)
  exact ⟨hinvNN, hinvUb⟩

/-! ## 2. Row & Vector Norm Bounds from `PrimalResOuterComp` -/

private theorem puFit_M_r_le_421 {n p : Nat} {B : BwenProblem n p} (R : BwenBoxRegime B) :
    R.M_r ≤ pow2Z 421 := by
  have hp20 := r_dim20 R.hDims.2.2.2
  have hXB : R.M_X * R.M_β ≤ pow2Z 400 :=
    p2_mul_le R.hMX R.hMβ R.hNoOverflow.1 R.hNoOverflow.2.2.1 rfl
  have hpXB : (p : Rat) * R.M_X * R.M_β ≤ pow2Z 420 := by
    rw [Rat.mul_assoc]; exact p2_mul_le r_nn (r_mn R.hMX R.hMβ) hp20 hXB rfl
  unfold BwenBoxRegime.M_r
  exact p2_sum_le (k := 420) R.hNoOverflow.2.1 hpXB rfl rfl rfl

/-- Entry & norm bounds on `r_hat` and `abs_hat` produced by `PrimalResOuterComp`, establishing
the preconditions for BOTH `iv_dot_and_norm_f64` calls AND the `normSq rVec - normSq res` bound. -/
public theorem puFit_rVec_aVec_bounds {P : UnifiedProb}
    {loVal hiVal : RVec P.p}
    {hlo : ∀ c, P.lo c = some (loVal c)} {hhi : ∀ c, P.hi c = some (hiVal c)}
    {hcurv : ∀ c : Fin P.p, 0 < finSum (fun i => ratSq (P.X i c)) + P.rho c}
    (R : BwenBoxRegime (P.toBwenProblem loVal hiVal hlo hhi hcurv))
    {β : RVec P.p} {nnz : Nat} {rWs aWs : List (BitVec 64)}
    (hBox : (P.toBwenProblem loVal hiVal hlo hhi hcurv).BoxFeas β)
    (hOut : PrimalResOuterComp P β R.M_y R.M_X R.M_β P.p nnz rWs aWs) :
    let B := P.toBwenProblem loVal hiVal hlo hhi hcurv
    let rVec : RVec P.n := fun i => f64ValRat (rWs.getD i.val 0#64)
    let aVec : RVec P.n := fun i => f64ValRat (aWs.getD i.val 0#64)
    let M_ent := (5 / 4) * R.M_r + 2 * (P.p : Rat) * eta64
    0 ≤ M_ent ∧
    (P.n : Rat) * M_ent * M_ent ≤ pow2Z 870 ∧
    (∀ i : Fin P.n,
      f64IsFinite (rWs.getD i.val 0#64) = true ∧ (rVec i).abs ≤ M_ent ∧
      f64IsFinite (aWs.getD i.val 0#64) = true ∧ (aVec i).abs ≤ M_ent) ∧
    normSq rVec ≤ (8 / 5) * (P.n : Rat) * ratSq R.M_r +
      6 * (P.n : Rat) * ((P.p : Rat) + 1) * (R.M_r + 1) * eta64 ∧
    normSq aVec ≤ (8 / 5) * (P.n : Rat) * ratSq R.M_r +
      6 * (P.n : Rat) * ((P.p : Rat) + 1) * (R.M_r + 1) * eta64 ∧
    normSq rVec ≤ normSq (B.res β) +
      6 * (P.n : Rat) * ((P.p : Rat) + 1) * u64 * ratSq R.M_r +
      6 * (P.n : Rat) * ((P.p : Rat) + 1) * (R.M_r + 1) * eta64 := by
  let B := P.toBwenProblem loVal hiVal hlo hhi hcurv
  let rVec : RVec P.n := fun i => f64ValRat (rWs.getD i.val 0#64)
  let aVec : RVec P.n := fun i => f64ValRat (aWs.getD i.val 0#64)
  let M_ent := (5 / 4) * R.M_r + 2 * (P.p : Rat) * eta64
  have hnM : P.n ≤ bwenMaxDim := P.hn.2; have hpM : P.p ≤ bwenMaxDim := P.hp.2
  have hnnzLe : nnz ≤ P.p := hOut.2.1
  have hMr0 := R.M_r_nonneg; have hMr421 := puFit_M_r_le_421 R
  have hn20 := r_dim20 hnM
  have hpe1055 : (P.p : Rat) * eta64 ≤ pow2Z (-1055) := r_dim_eta hpM
  have hpeNN : 0 ≤ (P.p : Rat) * eta64 := r_mn r_nn r_eta_nn
  have hp1NN : (0 : Rat) ≤ (P.p : Rat) + 1 := r_an r_nn r_nn
  have hMent0 : 0 ≤ M_ent := r_an (r_mn (r_qnn 5 4 rfl) hMr0) (r_mn (r_mn r_nn r_nn) r_eta_nn)
  have hMent422 : M_ent ≤ pow2Z 422 := by
    have h1 : (5 / 4) * R.M_r ≤ (3 / 2) * pow2Z 421 :=
      r_tr (r_ml hMr421 (r_qnn 5 4 rfl)) (r_mr (r_qle 5 4 3 2 rfl) (Rat.le_of_lt (pow2Z_pos 421)))
    have h2 : 2 * (P.p : Rat) * eta64 ≤ (1 / 2) * pow2Z 421 := by
      rw [Rat.mul_assoc 2]
      have hA := r_tr (r_ml hpe1055 r_nn) (p2_nat_mul_le 2 1 (-1055) 420 rfl rfl)
      refine r_tr hA ?_
      rw [show pow2Z 421 = 2 * pow2Z 420 from pow2Z_add_one 420, ← Rat.mul_assoc,
        r_qmul_n 1 2 2 1 rfl, Rat.one_mul]
      exact Rat.le_refl
    have h3 := r_add_le h1 h2
    rwa [← Rat.add_mul, r_qadd_q 3 2 1 2 4 2 rfl, r_qeq_n 4 2 2 rfl, ← pow2Z_add_one] at h3
  have hMentSq : (P.n : Rat) * M_ent * M_ent ≤ pow2Z 870 := by
    rw [Rat.mul_assoc]
    exact p2_mul_le r_nn (r_mn hMent0 hMent0) hn20
      (p2_mul_le (c := 844) hMent0 hMent0 hMent422 hMent422 rfl) rfl
  have hpowDiff : ratPow (1 + u64) nnz - 1 ≤ (5 / 4) * (P.p : Rat) * u64 :=
    r_pow_diff_le hnnzLe hpM
  have hpu1 : ((P.p : Rat) + 1) * u64 ≤ (1 : Rat) / 16 :=
    r_tr (r_dim1_u64 hpM) (p2_le_frac (-32) 12 1 16 rfl rfl)
  have hpe1 : 2 * (P.p : Rat) * eta64 ≤ 1 := by
    rw [Rat.mul_assoc 2]
    exact r_tr (r_ml hpe1055 r_nn) (r_tr (p2_nat_mul_le 2 1 (-1055) 0 rfl rfl) (p2_le_one rfl))
  have hRowAll : ∀ i : Fin P.n,
      f64IsFinite (rWs.getD i.val 0#64) = true ∧ (rVec i).abs ≤ M_ent ∧
      f64IsFinite (aWs.getD i.val 0#64) = true ∧ (aVec i).abs ≤ M_ent ∧
      (rVec i - B.res β i).abs ≤
        (5 / 2) * ((P.p : Rat) + 1) * u64 * R.M_r + 2 * ((P.p : Rat) + 1) * eta64 := by
    intro i
    have hRi := hOut.2.2.2.2 i
    rw [rangeSum_full] at hRi
    rcases hRi with ⟨Sp, Pabs, hrF, haF, hPnn, hSpAbs, hPbd, _, haNN, hrErr, _, haHi, hSpErr⟩
    have hPmr : Pabs ≤ (1 + u64) * R.M_r + (P.p : Rat) * eta64 := by
      have hnnzR : (nnz : Rat) ≤ (P.p : Rat) := Rat.natCast_le_natCast.mpr hnnzLe
      have hTerm0 : 0 ≤ (1 + u64) * (R.M_X * R.M_β) + eta64 :=
        r_an (r_mn (r_an r_nn r_u64_nn) (r_mn R.hMX R.hMβ)) r_eta_nn
      have h1 := r_tr hPbd (r_al (r_mr hnnzR hTerm0))
      rw [Rat.mul_add] at h1
      have h2 : R.M_y ≤ (1 + u64) * R.M_y :=
        r_le_scale (r_le_add_r r_u64_nn) R.hMy
      have h3 := r_tr h1 (r_ar h2)
      unfold BwenBoxRegime.M_r
      rwa [show (1 + u64) * R.M_y + ((P.p : Rat) * ((1 + u64) * (R.M_X * R.M_β)) +
          (P.p : Rat) * eta64) =
          (1 + u64) * (R.M_y + (P.p : Rat) * R.M_X * R.M_β) + (P.p : Rat) * eta64 by
            rw [Rat.mul_add]; ac_rfl] at h3
    have hP16 : Pabs ≤ (17 / 16) * R.M_r + (P.p : Rat) * eta64 := by
      have h1 : 1 + u64 ≤ 17 / 16 := by
        have := r_al (c := 1) u64_le_16; rwa [r_nadd_q 1 1 16 17 rfl] at this
      exact r_tr hPmr (r_ar (r_mr h1 hMr0))
    have hpow17 : ratPow (1 + u64) nnz ≤ (17 : Rat) / 16 := by
      have h1 : (5 / 4) * (P.p : Rat) * u64 ≤ 1 / 16 := by
        rw [Rat.mul_assoc (5 / 4)]
        exact r_tr (r_ml (r_tr (r_dim_u64 hpM) (p2_le_frac (-33) 12 1 32 rfl rfl)) (r_qnn 5 4 rfl))
          (r_qmul_q_le 5 4 1 32 1 16 rfl)
      have h2 := r_ar (c := (1 : Rat)) (r_tr hpowDiff h1)
      rwa [r_sub_add_cancel, Rat.add_comm (1 / 16 : Rat) 1, r_nadd_q 1 1 16 17 rfl] at h2
    have h17P : (17 / 16) * Pabs ≤ M_ent := by
      have h1 := r_ml hP16 (r_qnn 17 16 rfl)
      rw [Rat.mul_add, ← Rat.mul_assoc] at h1
      refine r_tr h1 (r_add_le (r_mr (r_qmul_q_le 17 16 17 16 5 4 rfl) hMr0) ?_)
      rw [Rat.mul_assoc 2]; exact r_mr (r_qle_n 17 16 2 rfl) hpeNN
    have hrAbs : (rVec i).abs ≤ M_ent := by
      have htri := rat_abs_add_le (rVec i - Sp) Sp
      rw [r_sub_add_cancel] at htri
      have h1 := r_tr htri (r_add_le hrErr hSpAbs)
      rw [show (ratPow (1 + u64) nnz - 1) * Pabs + Pabs = ratPow (1 + u64) nnz * Pabs by
        rw [r_sub_mul, Rat.one_mul, r_sub_add_cancel]] at h1
      exact r_tr h1 (r_tr (r_mr hpow17 hPnn) h17P)
    have haAbs : (aVec i).abs ≤ M_ent := by
      dsimp only [aVec]; rw [r_abs_nn haNN]
      exact r_tr haHi (r_tr (r_mr hpow17 hPnn) h17P)
    have hdiff : (rVec i - B.res β i).abs ≤
        (5 / 2) * ((P.p : Rat) + 1) * u64 * R.M_r + 2 * ((P.p : Rat) + 1) * eta64 := by
      have htri := rat_abs_add_le (rVec i - Sp) (Sp - B.res β i)
      rw [show rVec i - Sp + (Sp - B.res β i) = rVec i - B.res β i by
        simp only [Rat.sub_eq_add_neg]
        rw [show rVec i + -Sp + (Sp + -B.res β i) = rVec i + -B.res β i + (Sp + -Sp) by ac_rfl,
          Rat.add_neg_cancel, Rat.add_zero]] at htri
      have h1mu : (15 : Rat) / 16 ≤ 1 - u64 := by
        have := r_sub_le (Rat.le_refl (a := (1 : Rat))) u64_le_16
        rwa [r_nsub_q 1 1 16 15 rfl] at this
      have h1muPos : 0 < 1 - u64 := r_lt_le (r_qpos 15 16 rfl) h1mu
      have h54ge : (1 : Rat) ≤ (5 / 4) * (1 - u64) :=
        r_tr (r_nle_q 1 75 64 rfl) (r_tr (r_le_of_eq (r_qmul_q 5 4 15 16 75 64 rfl).symm)
          (r_ml h1mu (r_qnn 5 4 rfl)))
      have hu1 : u64 / (1 - u64) ≤ (5 / 4) * u64 := r_div_le_mul_of_ge r_u64_nn h1muPos h54ge
      have hnnz1 : (nnz : Rat) / (1 - u64) ≤ (5 / 4) * (P.p : Rat) :=
        r_tr (r_div_le_mul_of_ge r_nn h1muPos h54ge)
          (r_ml (Rat.natCast_le_natCast.mpr hnnzLe) (r_qnn 5 4 rfl))
      have hsumC : (ratPow (1 + u64) nnz - 1) + u64 / (1 - u64) ≤
          (5 / 4) * ((P.p : Rat) + 1) * u64 := by
        have h1 := r_add_le hpowDiff hu1
        rwa [show (5 / 4) * (P.p : Rat) * u64 + (5 / 4) * u64 =
            (5 / 4) * ((P.p : Rat) + 1) * u64 by
              rw [Rat.mul_add, Rat.mul_one, Rat.add_mul]] at h1
      have hresEq : P.y i - finSum (fun c : Fin P.p => P.X i c * β c) = B.res β i := rfl
      rw [hresEq] at hSpErr
      have hA : (rVec i - B.res β i).abs ≤
          (5 / 4) * ((P.p : Rat) + 1) * u64 * Pabs + (5 / 4) * (P.p : Rat) * eta64 := by
        have h1 := r_tr htri (r_add_le hrErr hSpErr)
        rw [show (ratPow (1 + u64) nnz - 1) * Pabs +
            (u64 / (1 - u64) * Pabs + (nnz : Rat) / (1 - u64) * eta64) =
          ((ratPow (1 + u64) nnz - 1) + u64 / (1 - u64)) * Pabs +
            (nnz : Rat) / (1 - u64) * eta64 by rw [Rat.add_mul]; ac_rfl] at h1
        exact r_tr h1 (r_add_le (r_mr hsumC hPnn) (r_mr hnnz1 r_eta_nn))
      have hB := r_ml hP16 (r_mn (r_mn (r_qnn 5 4 rfl) hp1NN) r_u64_nn)
      rw [Rat.mul_add ((5 / 4) * ((P.p : Rat) + 1) * u64)] at hB
      have hB1 : (5 / 4) * ((P.p : Rat) + 1) * u64 * ((17 / 16) * R.M_r) ≤
          (5 / 2) * ((P.p : Rat) + 1) * u64 * R.M_r := by
        rw [show (5 / 4) * ((P.p : Rat) + 1) * u64 * ((17 / 16) * R.M_r) =
          ((5 / 4) * (17 / 16)) * (((P.p : Rat) + 1) * u64 * R.M_r) by ac_rfl,
          show (5 / 2) * ((P.p : Rat) + 1) * u64 * R.M_r =
          (5 / 2) * (((P.p : Rat) + 1) * u64 * R.M_r) by ac_rfl]
        exact r_mr (r_qmul_q_le 5 4 17 16 5 2 rfl) (r_mn (r_mn hp1NN r_u64_nn) hMr0)
      have hB2 : (5 / 4) * ((P.p : Rat) + 1) * u64 * ((P.p : Rat) * eta64) ≤
          (1 / 4) * ((P.p : Rat) * eta64) := by
        have hpu : (5 / 4) * ((P.p : Rat) + 1) * u64 ≤ 1 / 4 := by
          rw [Rat.mul_assoc (5 / 4)]
          exact r_tr (r_ml hpu1 (r_qnn 5 4 rfl)) (r_qmul_q_le 5 4 1 16 1 4 rfl)
        exact r_mr hpu hpeNN
      have hC := r_tr hA (r_ar (r_tr hB (r_add_le hB1 hB2)))
      rw [Rat.add_assoc, Rat.mul_assoc (5 / 4 : Rat) (P.p : Rat), ← Rat.add_mul] at hC
      refine r_tr hC (r_al ?_)
      have hD : (1 / 4 + 5 / 4) * ((P.p : Rat) * eta64) ≤ 2 * ((P.p : Rat) * eta64) :=
        r_mr (r_qadd_q_le_n 1 4 5 4 2 rfl) hpeNN
      rw [Rat.mul_assoc 2]
      exact r_tr hD (r_ml (r_mr (r_le_add_r r_nn) r_eta_nn) r_nn)
    exact ⟨hrF, hrAbs, haF, haAbs, hdiff⟩
  have hMentSqPt : ratSq M_ent ≤ (8 / 5) * ratSq R.M_r +
      6 * ((P.p : Rat) + 1) * (R.M_r + 1) * eta64 := by
    have hexp : ratSq M_ent = ((5 / 4) * (5 / 4)) * ratSq R.M_r +
        (5 / 4 * 4) * ((P.p : Rat) * (R.M_r * eta64)) +
        (2 * (P.p : Rat) * eta64) * (2 * (P.p : Rat) * eta64) := by
      have h22 : (5 / 4 : Rat) * 4 = (5 / 4) * 2 + (5 / 4) * 2 := by
        rw [r_qmul_n 5 4 4 5 rfl, r_qmul_n_q 5 4 2 5 2 rfl, r_qadd_q 5 2 5 2 10 2 rfl,
          r_qeq_n 10 2 5 rfl]
      dsimp only [M_ent]; unfold ratSq
      rw [Rat.add_mul, Rat.mul_add, Rat.mul_add, h22, Rat.add_mul (5 / 4 * 2 : Rat) (5 / 4 * 2)]
      ac_rfl
    rw [hexp, r_qmul_n 5 4 4 5 rfl]
    have hT1 : (5 / 4) * (5 / 4) * ratSq R.M_r ≤ (8 / 5) * ratSq R.M_r :=
      r_mr (r_qmul_q_le 5 4 5 4 8 5 rfl) (ratSq_nonneg _)
    have hT2 : 5 * ((P.p : Rat) * (R.M_r * eta64)) ≤ 6 * ((P.p : Rat) + 1) * R.M_r * eta64 := by
      rw [show 6 * ((P.p : Rat) + 1) * R.M_r * eta64 = 6 * (((P.p : Rat) + 1) * (R.M_r * eta64))
        by ac_rfl]
      exact rat_mul_le_mul r_nn (r_mn r_nn (r_mn hMr0 r_eta_nn)) (r_nle 5 6 rfl)
        (r_mr (r_le_add_r r_nn) (r_mn hMr0 r_eta_nn))
    have hT3 : (2 * (P.p : Rat) * eta64) * (2 * (P.p : Rat) * eta64) ≤
        6 * ((P.p : Rat) + 1) * eta64 := by
      refine r_tr (r_scale_le hpe1 (r_mn (r_mn r_nn r_nn) r_eta_nn)) ?_
      rw [Rat.mul_assoc 2, Rat.mul_assoc 6]
      exact rat_mul_le_mul r_nn hpeNN (r_nle 2 6 rfl) (r_mr (r_le_add_r r_nn) r_eta_nn)
    have hRhs : 6 * ((P.p : Rat) + 1) * R.M_r * eta64 + 6 * ((P.p : Rat) + 1) * eta64 =
        6 * ((P.p : Rat) + 1) * (R.M_r + 1) * eta64 := by
      rw [Rat.mul_add (6 * ((P.p : Rat) + 1)), Rat.mul_one, Rat.add_mul]
    rw [Rat.add_assoc, ← hRhs]
    exact r_add_le hT1 (r_add_le hT2 hT3)
  have hNormBd : ∀ v : RVec P.n, (∀ i : Fin P.n, (v i).abs ≤ M_ent) →
      normSq v ≤ (8 / 5) * (P.n : Rat) * ratSq R.M_r +
        6 * (P.n : Rat) * ((P.p : Rat) + 1) * (R.M_r + 1) * eta64 := fun v hv => by
    unfold normSq
    have h1 := finSum_le (f := fun i : Fin P.n => ratSq (v i))
      (g := fun _ : Fin P.n => ratSq M_ent) fun i =>
        rat_sq_le_sq_of_abs_le (by rw [r_abs_nn hMent0]; exact hv i)
    rw [finSum_const] at h1
    have hm := r_ml hMentSqPt (r_nn (n := P.n))
    rw [Rat.mul_add] at hm
    refine r_tr h1 (r_tr hm ?_)
    rw [show (P.n : Rat) * ((8 / 5) * ratSq R.M_r) = (8 / 5) * (P.n : Rat) * ratSq R.M_r by ac_rfl,
      show (P.n : Rat) * (6 * ((P.p : Rat) + 1) * (R.M_r + 1) * eta64) =
        6 * (P.n : Rat) * ((P.p : Rat) + 1) * (R.M_r + 1) * eta64 by ac_rfl]
    exact Rat.le_refl
  have hResDiff : normSq rVec ≤ normSq (B.res β) +
      6 * (P.n : Rat) * ((P.p : Rat) + 1) * u64 * ratSq R.M_r +
      6 * (P.n : Rat) * ((P.p : Rat) + 1) * (R.M_r + 1) * eta64 := by
    unfold normSq
    have hpt : ∀ i : Fin P.n, ratSq (rVec i) ≤ ratSq (B.res β i) +
        (6 * ((P.p : Rat) + 1) * u64 * ratSq R.M_r +
         6 * ((P.p : Rat) + 1) * (R.M_r + 1) * eta64) := fun i => by
      have hEx : (B.res β i).abs ≤ R.M_r := by
        unfold BwenProblem.res BwenProblem.matVec vecSub BwenBoxRegime.M_r
        have htri := rat_abs_add_le (B.y i) (-(finSum fun j : Fin P.p => B.X i j * β j))
        rw [rat_abs_neg, ← Rat.sub_eq_add_neg] at htri
        have ha := finSum_abs_le_l1 (fun j : Fin P.p => B.X i j * β j); unfold l1Norm at ha
        have hb : finSum (fun j : Fin P.p => (B.X i j * β j).abs) ≤
            finSum (fun _ : Fin P.p => R.M_X * R.M_β) := by
          refine finSum_le fun j => ?_; rw [rat_abs_mul]
          have hβj : (β j).abs ≤ R.M_β := by
            have ⟨hl, hh⟩ := hBox j; have ⟨hlB, hhB⟩ := R.hbox j
            exact rat_abs_le_iff.mpr ⟨r_tr (rat_abs_le_iff.mp hlB).1 hl,
              r_tr hh (rat_abs_le_iff.mp hhB).2⟩
          exact rat_mul_le_mul (rat_abs_nonneg _) (rat_abs_nonneg _) (R.hX i j) hβj
        rw [finSum_const, ← Rat.mul_assoc] at hb
        exact r_tr htri (r_add_le (R.hy i) (r_tr ha hb))
      have hrAbs := (hRowAll i).2.1
      have hdiff := (hRowAll i).2.2.2.2
      have hSqDiff : ratSq (rVec i) - ratSq (B.res β i) ≤
          (rVec i - B.res β i).abs * ((rVec i).abs + (B.res β i).abs) := by
        rw [r_sq_sub_eq]
        have h2 : (rVec i - B.res β i) * (rVec i + B.res β i) ≤
            ((rVec i - B.res β i) * (rVec i + B.res β i)).abs := (rat_abs_le_iff.mp Rat.le_refl).2
        rw [rat_abs_mul] at h2
        exact r_tr h2 (r_ml (rat_abs_add_le (rVec i) (B.res β i)) (rat_abs_nonneg _))
      have hsumBd : (rVec i).abs + (B.res β i).abs ≤ (9 / 4) * R.M_r + 2 * (P.p : Rat) * eta64 := by
        have h1 := r_add_le hrAbs hEx
        dsimp only [M_ent] at h1
        rwa [show (5 / 4) * R.M_r + 2 * (P.p : Rat) * eta64 + R.M_r =
            (5 / 4 + 1) * R.M_r + 2 * (P.p : Rat) * eta64 by
              rw [Rat.add_mul, Rat.one_mul]; ac_rfl,
          r_qadd_n 5 4 1 9 rfl] at h1
      have hmul := rat_mul_le_mul (rat_abs_nonneg _)
        (r_an (rat_abs_nonneg _) (rat_abs_nonneg _)) hdiff hsumBd
      have hpu14 : (5 / 2) * ((P.p : Rat) + 1) * u64 ≤ 1 / 4 := by
        rw [Rat.mul_assoc (5 / 2)]
        exact r_tr (r_ml hpu1 (r_qnn 5 2 rfl)) (r_qmul_q_le 5 2 1 16 1 4 rfl)
      have hProdExp : ((5 / 2) * ((P.p : Rat) + 1) * u64 * R.M_r + 2 * ((P.p : Rat) + 1) * eta64) *
          ((9 / 4) * R.M_r + 2 * (P.p : Rat) * eta64) =
          ((5 / 2) * (9 / 4)) * (((P.p : Rat) + 1) * u64 * ratSq R.M_r) +
          ((5 / 2) * ((P.p : Rat) + 1) * u64) * (2 * ((P.p : Rat) * (R.M_r * eta64))) +
          (2 * (9 / 4)) * (((P.p : Rat) + 1) * (R.M_r * eta64)) +
          (2 * (P.p : Rat) * eta64) * (2 * ((P.p : Rat) + 1) * eta64) := by
        unfold ratSq
        rw [Rat.add_mul ((5 / 2) * ((P.p : Rat) + 1) * u64 * R.M_r),
          Rat.mul_add ((5 / 2) * ((P.p : Rat) + 1) * u64 * R.M_r),
          Rat.mul_add (2 * ((P.p : Rat) + 1) * eta64)]
        ac_rfl
      rw [hProdExp] at hmul
      have hT1 : (5 / 2) * (9 / 4) * (((P.p : Rat) + 1) * u64 * ratSq R.M_r) ≤
          6 * ((P.p : Rat) + 1) * u64 * ratSq R.M_r := by
        rw [show 6 * ((P.p : Rat) + 1) * u64 * ratSq R.M_r =
          6 * (((P.p : Rat) + 1) * u64 * ratSq R.M_r) by ac_rfl]
        exact r_mr (r_qmul_q_le_n 5 2 9 4 6 rfl) (r_mn (r_mn hp1NN r_u64_nn) (ratSq_nonneg _))
      have hT2 : (5 / 2) * ((P.p : Rat) + 1) * u64 * (2 * ((P.p : Rat) * (R.M_r * eta64))) ≤
          (1 / 2) * (((P.p : Rat) + 1) * (R.M_r * eta64)) := by
        have hA := r_mr hpu14 (r_mn (r_n0 2) (r_mn (r_nn (n := P.p)) (r_mn hMr0 r_eta_nn)))
        rw [← Rat.mul_assoc (1 / 4), r_qmul_n_q 1 4 2 1 2 rfl] at hA
        exact r_tr hA (r_ml (r_mr (r_le_add_r r_nn) (r_mn hMr0 r_eta_nn)) (r_qnn 1 2 rfl))
      have hT3 : 2 * (9 / 4) * (((P.p : Rat) + 1) * (R.M_r * eta64)) =
          (9 / 2) * (((P.p : Rat) + 1) * (R.M_r * eta64)) := by
        rw [Rat.mul_comm 2 (9 / 4), r_qmul_n_q 9 4 2 9 2 rfl]
      have hT23 : (5 / 2) * ((P.p : Rat) + 1) * u64 * (2 * ((P.p : Rat) * (R.M_r * eta64))) +
          2 * (9 / 4) * (((P.p : Rat) + 1) * (R.M_r * eta64)) ≤
          6 * ((P.p : Rat) + 1) * R.M_r * eta64 := by
        rw [hT3]
        have h1 := r_ar (c := (9 / 2) * (((P.p : Rat) + 1) * (R.M_r * eta64))) hT2
        rw [← Rat.add_mul] at h1
        rw [show 6 * ((P.p : Rat) + 1) * R.M_r * eta64 =
          6 * (((P.p : Rat) + 1) * (R.M_r * eta64)) by ac_rfl]
        exact r_tr h1 (r_mr (r_qadd_q_le_n 1 2 9 2 6 rfl) (r_mn hp1NN (r_mn hMr0 r_eta_nn)))
      have hT4 : (2 * (P.p : Rat) * eta64) * (2 * ((P.p : Rat) + 1) * eta64) ≤
          6 * ((P.p : Rat) + 1) * eta64 := by
        refine r_tr (r_scale_le hpe1 (r_mn (r_mn r_nn hp1NN) r_eta_nn)) ?_
        rw [Rat.mul_assoc 2, Rat.mul_assoc 6]
        exact r_mr (r_nle 2 6 rfl) (r_mn hp1NN r_eta_nn)
      have hRhs : 6 * ((P.p : Rat) + 1) * R.M_r * eta64 + 6 * ((P.p : Rat) + 1) * eta64 =
          6 * ((P.p : Rat) + 1) * (R.M_r + 1) * eta64 := by
        rw [Rat.mul_add (6 * ((P.p : Rat) + 1)), Rat.mul_one, Rat.add_mul]
      have hDiffAll : ratSq (rVec i) - ratSq (B.res β i) ≤
          6 * ((P.p : Rat) + 1) * u64 * ratSq R.M_r +
          6 * ((P.p : Rat) + 1) * (R.M_r + 1) * eta64 := by
        rw [← hRhs, ← Rat.add_assoc (6 * ((P.p : Rat) + 1) * u64 * ratSq R.M_r)]
        refine r_tr (r_tr hSqDiff hmul) ?_
        rw [Rat.add_assoc ((5 / 2) * (9 / 4) * _)]
        exact r_add_le (r_add_le hT1 hT23) hT4
      have hFin := r_ar (c := ratSq (B.res β i)) hDiffAll
      rwa [r_sub_add_cancel, Rat.add_comm _ (ratSq (B.res β i))] at hFin
    have hsum := finSum_le hpt
    rw [finSum_add, finSum_const, Rat.mul_add, ← Rat.add_assoc] at hsum
    rwa [show (P.n : Rat) * (6 * ((P.p : Rat) + 1) * u64 * ratSq R.M_r) =
        6 * (P.n : Rat) * ((P.p : Rat) + 1) * u64 * ratSq R.M_r by ac_rfl,
      show (P.n : Rat) * (6 * ((P.p : Rat) + 1) * (R.M_r + 1) * eta64) =
        6 * (P.n : Rat) * ((P.p : Rat) + 1) * (R.M_r + 1) * eta64 by ac_rfl] at hsum
  exact ⟨hMent0, hMentSq, fun i => ⟨(hRowAll i).1, (hRowAll i).2.1, (hRowAll i).2.2.1,
      (hRowAll i).2.2.2.1⟩,
    hNormBd rVec (fun i => (hRowAll i).2.1),
    hNormBd aVec (fun i => (hRowAll i).2.2.2.1), hResDiff⟩

/-! ## 3. `r2_base` / `a2_hi` Rounding & Vectorized Cauchy–Schwarz `r2_hi` Chain -/

/-- Bounds `f64_mul_hi(inv_1mc_hi, f64_add_hi(raw, eta_n))` from `iv_dot_and_norm_f64`. -/
public theorem puFit_norm_base_ub {n p : Nat} {v : RVec n} {M_r : Rat}
    {raw etaN inv1mcHi : BitVec 64}
    (hn1 : 1 ≤ n) (hnM : n ≤ bwenMaxDim) (hp1 : 1 ≤ p) (hpM : p ≤ bwenMaxDim)
    (hMr0 : 0 ≤ M_r) (hMr421 : M_r ≤ pow2Z 421)
    (hNormBd : normSq v ≤ (8 / 5) * (n : Rat) * ratSq M_r +
      6 * (n : Rat) * ((p : Rat) + 1) * (M_r + 1) * eta64)
    (hRawNN : 0 ≤ f64ValRat raw)
    (hRawBd : ∃ d c_eta, d ≤ n ∧ c_eta ≤ (n : Rat) * ratPow (1 + u64) d ∧
      (f64ValRat raw - normSq v).abs ≤ (ratPow (1 + u64) d - 1) * normSq v + c_eta * eta64)
    (hetaNN : 0 ≤ f64ValRat etaN) (hetaUb : f64ValRat etaN ≤ 14 * (n : Rat) * eta64)
    (hinvNN : 0 ≤ f64ValRat inv1mcHi)
    (hinvUb : f64ValRat inv1mcHi ≤ 1 + 3 * (n : Rat) * u64 + 13 * u64) :
    (f64ValRat raw + f64ValRat etaN).abs ≤ pow2Z 950 ∧
    ∀ sumHi : BitVec 64,
      f64ValRat raw + f64ValRat etaN ≤ f64ValRat sumHi →
      f64ValRat sumHi ≤ f64ValRat raw + f64ValRat etaN +
        4 * u64 * (f64ValRat raw + f64ValRat etaN).abs + 4 * eta64 →
      (f64ValRat inv1mcHi * f64ValRat sumHi).abs ≤ pow2Z 950 ∧
      ∀ baseHi : BitVec 64,
        f64ValRat inv1mcHi * f64ValRat sumHi ≤ f64ValRat baseHi →
        f64ValRat baseHi ≤ f64ValRat inv1mcHi * f64ValRat sumHi +
          4 * u64 * (f64ValRat inv1mcHi * f64ValRat sumHi).abs + 4 * eta64 →
        0 ≤ f64ValRat baseHi ∧
        f64ValRat baseHi ≤ normSq v +
          (8 * (n : Rat) + 20 * ((p : Rat) + 1)) * (n : Rat) * u64 * ratSq M_r +
          16 * (n : Rat) * ((p : Rat) + 1) * (M_r + 1) * eta64 ∧
        f64ValRat baseHi ≤ (17 / 10) * (n : Rat) * ratSq M_r +
          22 * (n : Rat) * ((p : Rat) + 1) * (M_r + 1) * eta64 ∧
        f64ValRat baseHi ≤ pow2Z 890 := by
  have hn1R : (1 : Rat) ≤ (n : Rat) := Rat.natCast_le_natCast.mpr hn1
  have hp1R : (1 : Rat) ≤ (p : Rat) := Rat.natCast_le_natCast.mpr hp1
  have hn20 := r_dim20 hnM; have hp20 := r_dim20 hpM
  have hnu33 : (n : Rat) * u64 ≤ pow2Z (-33) := r_dim_u64 hnM
  have hnu1024 : (n : Rat) * u64 ≤ (1 : Rat) / 1024 :=
    r_tr hnu33 (p2_le_frac (-33) 12 1 1024 rfl rfl)
  have hnuNN : 0 ≤ (n : Rat) * u64 := r_mn r_nn r_u64_nn
  have hneNN : 0 ≤ (n : Rat) * eta64 := r_mn r_nn r_eta_nn
  have hp1NN : 0 ≤ (p : Rat) + 1 := r_an r_nn r_nn
  have hMr1NN : 0 ≤ M_r + 1 := r_an hMr0 r_nn
  rcases hRawBd with ⟨d, c_eta, hdLe, hcLe, hrawErr⟩
  have hpow54 : ratPow (1 + u64) d ≤ (5 : Rat) / 4 :=
    ratPow_one_add_u64_le_5_4 (Nat.le_trans hdLe hnM)
  have hpowDiff : ratPow (1 + u64) d - 1 ≤ (5 / 4) * (n : Rat) * u64 :=
    r_pow_diff_le hdLe hnM
  have hnv0 := normSq_nonneg v
  have hrawHi := (rat_abs_le_iff.mp hrawErr).2
  have hcEta : c_eta * eta64 ≤ (5 / 4) * (n : Rat) * eta64 := by
    have h1 := r_mr (r_tr hcLe (r_ml hpow54 r_nn)) r_eta_nn
    rwa [Rat.mul_comm (n : Rat) (5 / 4)] at h1
  have hrawLe : f64ValRat raw ≤ (1 + (5 / 4) * (n : Rat) * u64) * normSq v +
      (5 / 4) * (n : Rat) * eta64 := by
    have h1 := r_ar (c := normSq v) (r_tr hrawHi (r_add_le (r_mr hpowDiff hnv0) hcEta))
    rwa [r_sub_add_cancel, show (5 / 4) * (n : Rat) * u64 * normSq v + (5 / 4) * (n : Rat) * eta64 +
        normSq v = (1 + (5 / 4) * (n : Rat) * u64) * normSq v + (5 / 4) * (n : Rat) * eta64 by
          rw [Rat.add_mul, Rat.one_mul]; ac_rfl] at h1
  have hNorm868 : normSq v ≤ pow2Z 868 := by
    have hT1 : (8 / 5) * (n : Rat) * ratSq M_r ≤ pow2Z 863 := by
      have hA : (n : Rat) * ratSq M_r ≤ pow2Z 862 :=
        p2_mul_le r_nn (ratSq_nonneg _) hn20
          (p2_mul_le (c := 842) hMr0 hMr0 hMr421 hMr421 rfl) rfl
      rw [Rat.mul_assoc (8 / 5)]
      exact r_tr (r_ml hA (r_qnn 8 5 rfl))
        (r_tr (r_mr (r_qle_n 8 5 2 rfl) (Rat.le_of_lt (pow2Z_pos 862)))
          (p2_nat_mul_le 2 1 862 863 rfl rfl))
    have hT2 : 6 * (n : Rat) * ((p : Rat) + 1) * (M_r + 1) * eta64 ≤ pow2Z 863 := by
      have hnp : (n : Rat) * ((p : Rat) + 1) ≤ pow2Z 41 :=
        p2_mul_le r_nn hp1NN hn20 (p2_sum1 20 hp20 (p2_one_le (b := 20) rfl) rfl rfl) rfl
      have hMr1 : M_r + 1 ≤ pow2Z 422 := p2_sum1 421 hMr421 (p2_one_le (b := 421) rfl) rfl rfl
      have h1 : (n : Rat) * ((p : Rat) + 1) * (M_r + 1) * eta64 ≤ pow2Z (-612) :=
        p2_mul_le (r_mn (r_mn r_nn hp1NN) hMr1NN) r_eta_nn
          (p2_mul_le (c := 463) (r_mn r_nn hp1NN) hMr1NN hnp hMr1 rfl) Rat.le_refl rfl
      rw [show 6 * (n : Rat) * ((p : Rat) + 1) * (M_r + 1) * eta64 =
        6 * ((n : Rat) * ((p : Rat) + 1) * (M_r + 1) * eta64) by ac_rfl]
      exact r_tr (r_ml h1 r_nn) (p2_nat_mul_le 6 3 (-612) 863 rfl rfl)
    exact r_tr hNormBd (p2_sum_le (k := 863) hT1 hT2 rfl rfl rfl)
  have hne862 : (n : Rat) * eta64 ≤ pow2Z 862 := r_tr (r_dim_eta hnM) (p2_le rfl)
  have hsumArgNN : 0 ≤ f64ValRat raw + f64ValRat etaN := r_an hRawNN hetaNN
  have hsumArgLe : f64ValRat raw + f64ValRat etaN ≤
      (1 + (5 / 4) * (n : Rat) * u64) * normSq v + 16 * (n : Rat) * eta64 := by
    have h1 := r_add_le hrawLe hetaUb
    rw [Rat.add_assoc, Rat.mul_assoc (5 / 4 : Rat) (n : Rat) eta64, Rat.mul_assoc 14,
      ← Rat.add_mul] at h1
    rw [Rat.mul_assoc 16]
    exact r_tr h1 (r_al (r_mr (by rw [r_qadd_n 5 4 14 61 rfl]; exact r_qle_n 61 4 16 rfl) hneNN))
  have h54nu : (5 / 4) * (n : Rat) * u64 ≤ 1 / 4 := by
    rw [Rat.mul_assoc (5 / 4)]
    exact r_tr (r_ml hnu1024 (r_qnn 5 4 rfl)) (r_qmul_q_le 5 4 1 1024 1 4 rfl)
  have hsumArg950 : (f64ValRat raw + f64ValRat etaN).abs ≤ pow2Z 950 := by
    rw [r_abs_nn hsumArgNN]
    have hA : (1 + (5 / 4) * (n : Rat) * u64) * normSq v ≤ pow2Z 869 := by
      have hc : 1 + (5 / 4) * (n : Rat) * u64 ≤ 2 := by
        have h := r_al (c := 1) h54nu; rw [r_nadd_q 1 1 4 5 rfl] at h
        exact r_tr h (r_qle_n 5 4 2 rfl)
      exact r_tr (r_mr hc hnv0) (r_tr (r_ml hNorm868 r_nn) (p2_nat_mul_le 2 1 868 869 rfl rfl))
    have hB : 16 * (n : Rat) * eta64 ≤ pow2Z 866 := by
      rw [Rat.mul_assoc 16]
      exact r_tr (r_ml hne862 r_nn) (p2_nat_mul_le 16 4 862 866 rfl rfl)
    exact r_tr hsumArgLe (p2_sum_le (k := 869) hA hB rfl rfl rfl)
  refine ⟨hsumArg950, fun sumHi hsumGe hsumLe => ?_⟩
  rw [r_abs_nn hsumArgNN] at hsumLe
  have hsumNN : 0 ≤ f64ValRat sumHi := r_tr hsumArgNN hsumGe
  have h4eLeN : 4 * eta64 ≤ 4 * ((n : Rat) * eta64) := r_ml (r_le_scale hn1R r_eta_nn) r_nn
  have hsumUb : f64ValRat sumHi ≤
      (1 + (5 / 4) * (n : Rat) * u64 + 5 * u64) * normSq v + 22 * (n : Rat) * eta64 := by
    have h1 := r_round_hi_le hsumArgLe hsumLe
    rw [Rat.mul_add, ← Rat.mul_assoc] at h1
    have hA : (1 + 4 * u64) * (1 + (5 / 4) * (n : Rat) * u64) ≤
        1 + (5 / 4) * (n : Rat) * u64 + 5 * u64 := by
      rw [Rat.add_mul, Rat.one_mul, Rat.mul_add (4 * u64), Rat.mul_one]
      have h2 : 4 * u64 * ((5 / 4) * (n : Rat) * u64) ≤ u64 := by
        rw [show 4 * u64 * ((5 / 4) * (n : Rat) * u64) =
          (4 * ((5 / 4) * (n : Rat) * u64)) * u64 by ac_rfl]
        exact r_scale_le (r_tr (r_ml h54nu r_nn) (r_le_of_eq (r_nmul_q 4 1 4 1 rfl))) r_u64_nn
      have h3 := r_al (c := 1 + (5 / 4) * (n : Rat) * u64 + 4 * u64) h2
      rw [← Rat.add_assoc (1 + (5 / 4) * (n : Rat) * u64)]
      refine r_tr h3 ?_
      rw [Rat.add_assoc (1 + (5 / 4) * (n : Rat) * u64),
        show 4 * u64 + u64 = (4 + 1) * u64 by rw [Rat.add_mul, Rat.one_mul],
        r_nadd 4 1 5 rfl]
      exact Rat.le_refl
    have hB : (1 + 4 * u64) * (16 * (n : Rat) * eta64) + 4 * eta64 ≤ 22 * (n : Rat) * eta64 := by
      rw [Rat.mul_assoc 16, ← Rat.mul_assoc (1 + 4 * u64), Rat.mul_assoc 22]
      have hB1 : (1 + 4 * u64) * 16 ≤ 18 :=
        r_tr (r_mr one_add_4u64_le_9_8 r_nn) (r_qmul_n_le 9 8 16 18 rfl)
      have hB2 := r_add_le (r_mr hB1 hneNN) h4eLeN
      rwa [← Rat.add_mul, r_nadd 18 4 22 rfl] at hB2
    rw [Rat.add_assoc] at h1
    exact r_tr h1 (r_add_le (r_mr hA hnv0) hB)
  have h3nu13u : 3 * (n : Rat) * u64 + 13 * u64 ≤ 1 / 16 := by
    have h1 : 3 * (n : Rat) * u64 ≤ 3 / 1024 := by
      rw [Rat.mul_assoc 3]
      exact r_tr (r_ml hnu1024 r_nn) (r_le_of_eq (by
        rw [Rat.mul_comm 3 (1 / 1024)]; exact r_qmul_n_q 1 1024 3 3 1024 rfl))
    have h2 : 13 * u64 ≤ 13 / 1024 := by
      exact r_tr (r_ml u64_le_1024 r_nn) (r_le_of_eq (by
        rw [Rat.mul_comm 13 (1 / 1024)]; exact r_qmul_n_q 1 1024 13 13 1024 rfl))
    exact r_tr (r_add_le h1 h2) (r_qadd_q_le 3 1024 13 1024 1 16 rfl)
  have h54nu5u : (5 / 4) * (n : Rat) * u64 + 5 * u64 ≤ 1 / 16 := by
    have h1 : (5 / 4) * (n : Rat) * u64 ≤ 5 / 4096 := by
      rw [Rat.mul_assoc (5 / 4)]
      exact r_tr (r_ml hnu1024 (r_qnn 5 4 rfl)) (r_qmul_q_le 5 4 1 1024 5 4096 rfl)
    have h2 : 5 * u64 ≤ 5 / 1024 := by
      exact r_tr (r_ml u64_le_1024 r_nn) (r_le_of_eq (by
        rw [Rat.mul_comm 5 (1 / 1024)]; exact r_qmul_n_q 1 1024 5 5 1024 rfl))
    exact r_tr (r_add_le h1 h2) (r_qadd_q_le 5 4096 5 1024 1 16 rfl)
  have hinv32 : f64ValRat inv1mcHi ≤ (3 : Rat) / 2 := by
    rw [Rat.add_assoc 1] at hinvUb
    have h1 := r_tr hinvUb (r_al (c := 1) h3nu13u)
    rw [r_nadd_q 1 1 16 17 rfl] at h1
    exact r_tr h1 (r_qle 17 16 3 2 rfl)
  have hmul950 : (f64ValRat inv1mcHi * f64ValRat sumHi).abs ≤ pow2Z 950 := by
    rw [r_abs_nn (r_mn hinvNN hsumNN)]
    have hsum870 : f64ValRat sumHi ≤ pow2Z 870 := by
      have hA : (1 + (5 / 4) * (n : Rat) * u64 + 5 * u64) * normSq v ≤ pow2Z 869 := by
        have hc : 1 + (5 / 4) * (n : Rat) * u64 + 5 * u64 ≤ 2 := by
          rw [Rat.add_assoc 1]
          have := r_al (c := 1) h54nu5u; rw [r_nadd_q 1 1 16 17 rfl] at this
          exact r_tr this (r_qle_n 17 16 2 rfl)
        exact r_tr (r_mr hc hnv0) (r_tr (r_ml hNorm868 r_nn) (p2_nat_mul_le 2 1 868 869 rfl rfl))
      have hB : 22 * (n : Rat) * eta64 ≤ pow2Z 867 := by
        rw [Rat.mul_assoc 22]
        exact r_tr (r_ml hne862 r_nn) (p2_nat_mul_le 22 5 862 867 rfl rfl)
      exact r_tr hsumUb (p2_sum_le (k := 869) hA hB rfl rfl rfl)
    exact r_tr (rat_mul_le_mul hinvNN hsumNN hinv32 hsum870)
      (r_tr (r_mr (r_qle_n 3 2 2 rfl) (Rat.le_of_lt (pow2Z_pos 870)))
        (p2_nat_mul_le 2 1 870 950 rfl rfl))
  refine ⟨hmul950, fun baseHi hbaseGe hbaseLe => ?_⟩
  rw [r_abs_nn (r_mn hinvNN hsumNN)] at hbaseLe
  have hbaseNN : 0 ≤ f64ValRat baseHi := r_tr (r_mn hinvNN hsumNN) hbaseGe
  have hProdCoeff : (1 + 4 * u64) * (1 + 3 * (n : Rat) * u64 + 13 * u64) *
      (1 + (5 / 4) * (n : Rat) * u64 + 5 * u64) ≤ 1 + 5 * (n : Rat) * u64 + 24 * u64 := by
    let A := 3 * (n : Rat) * u64 + 13 * u64
    let B := (5 / 4) * (n : Rat) * u64 + 5 * u64
    have hA0 : 0 ≤ A := r_an (r_mn (r_mn r_nn r_nn) r_u64_nn) (r_mn r_nn r_u64_nn)
    have hB0 : 0 ≤ B := r_an (r_mn (r_mn (r_qnn 5 4 rfl) r_nn) r_u64_nn) (r_mn r_nn r_u64_nn)
    have hAB : A * B ≤ (1 / 16) * A :=
      r_ml h54nu5u hA0 |> fun h => by rwa [Rat.mul_comm A (1 / 16)] at h
    have h1 : (1 + A) * (1 + B) ≤ 1 + (17 / 16) * A + B := by
      rw [Rat.add_mul, Rat.one_mul, Rat.mul_add A, Rat.mul_one,
        show 1 + B + (A + A * B) = 1 + (A + A * B) + B by ac_rfl]
      refine r_ar (r_al ?_)
      have h2 := r_al (c := A) hAB
      rwa [r_one_add_mul, r_nadd_q 1 1 16 17 rfl] at h2
    have h2 : (1 + 4 * u64) * ((1 + A) * (1 + B)) ≤
        1 + (17 / 16) * A + B + 4 * u64 + (1 / 16) * ((17 / 16) * A + B) := by
      have hM := r_ml h1 one_add_4u64_nn
      rw [Rat.add_mul (1 : Rat) (4 * u64) (1 + (17 / 16) * A + B), Rat.one_mul,
        Rat.add_assoc 1 ((17 / 16) * A) B, Rat.mul_add (4 * u64) 1, Rat.mul_one] at hM
      refine r_tr hM ?_
      rw [show 1 + ((17 / 16) * A + B) + (4 * u64 + 4 * u64 * ((17 / 16) * A + B)) =
        1 + (17 / 16) * A + B + 4 * u64 + 4 * u64 * ((17 / 16) * A + B) by ac_rfl]
      exact r_al (r_mr u64_4_le_16 (r_an (r_mn (r_qnn 17 16 rfl) hA0) hB0))
    have h3 : (1 + 4 * u64) * (1 + A) * (1 + B) ≤
        1 + (289 / 256) * A + (17 / 16) * B + 4 * u64 := by
      rw [Rat.mul_assoc]
      refine r_tr h2 ?_
      rw [show 1 + (17 / 16) * A + B + 4 * u64 + (1 / 16) * ((17 / 16) * A + B) =
        1 + (17 / 16 + (1 / 16) * (17 / 16)) * A + (1 + 1 / 16) * B + 4 * u64 by
          rw [Rat.mul_add (1 / 16 : Rat) ((17 / 16) * A) B,
            Rat.add_mul (17 / 16 : Rat) ((1 / 16) * (17 / 16)) A,
            Rat.add_mul (1 : Rat) (1 / 16) B, Rat.one_mul, ← Rat.mul_assoc (1 / 16 : Rat)]
          ac_rfl,
        r_qmul_q 1 16 17 16 17 256 rfl, r_qadd_q 17 16 17 256 289 256 rfl,
        r_nadd_q 1 1 16 17 rfl]
      exact Rat.le_refl
    dsimp only [A, B] at h3
    rw [← Rat.add_assoc 1 (3 * (n : Rat) * u64),
      ← Rat.add_assoc 1 ((5 / 4) * (n : Rat) * u64)] at h3
    refine r_tr h3 ?_
    rw [show 1 + (289 / 256) * (3 * (n : Rat) * u64 + 13 * u64) +
        (17 / 16) * ((5 / 4) * (n : Rat) * u64 + 5 * u64) + 4 * u64 =
      1 + ((289 / 256) * 3 + (17 / 16) * (5 / 4)) * ((n : Rat) * u64) +
        (((289 / 256) * 13 + (17 / 16) * 5) + 4) * u64 by
          rw [Rat.mul_add (289 / 256 : Rat), Rat.mul_add (17 / 16 : Rat),
            Rat.add_mul ((289 / 256) * 3 : Rat),
            Rat.add_mul ((289 / 256) * 13 + (17 / 16) * 5 : Rat),
            Rat.add_mul ((289 / 256) * 13 : Rat)]; ac_rfl,
      r_qmul_n_q 289 256 3 867 256 rfl, r_qmul_q 17 16 5 4 85 64 rfl,
      r_qmul_n_q 289 256 13 3757 256 rfl, r_qmul_n_q 17 16 5 85 16 rfl,
      r_qadd_q 3757 256 85 16 5117 256 rfl, r_qadd_n 5117 256 4 6141 rfl, Rat.mul_assoc 5]
    exact r_add_le (r_al (r_mr (r_qadd_q_le_n 867 256 85 64 5 rfl) hnuNN))
      (r_mr (r_qle_n 6141 256 24 rfl) r_u64_nn)
  have hbaseStep : f64ValRat baseHi ≤ normSq v + (5 * (n : Rat) * u64 + 24 * u64) * normSq v +
      29 * (n : Rat) * eta64 := by
    have h1 := r_round_hi_le (rat_mul_le_mul hinvNN hsumNN hinvUb hsumUb) hbaseLe
    rw [Rat.mul_add (1 + 3 * (n : Rat) * u64 + 13 * u64),
      Rat.mul_add (1 + 4 * u64),
      ← Rat.mul_assoc (1 + 4 * u64) (1 + 3 * (n : Rat) * u64 + 13 * u64),
      ← Rat.mul_assoc (1 + 4 * u64) (1 + 3 * (n : Rat) * u64 + 13 * u64) (22 * (n : Rat) * eta64),
      ← Rat.mul_assoc ((1 + 4 * u64) * (1 + 3 * (n : Rat) * u64 + 13 * u64))] at h1
    have hA : (1 + 4 * u64) * (1 + 3 * (n : Rat) * u64 + 13 * u64) *
        (1 + (5 / 4) * (n : Rat) * u64 + 5 * u64) * normSq v ≤
        normSq v + (5 * (n : Rat) * u64 + 24 * u64) * normSq v := by
      have h2 := r_mr hProdCoeff hnv0
      rwa [Rat.add_assoc 1 (5 * (n : Rat) * u64) (24 * u64),
        Rat.add_mul 1 (5 * (n : Rat) * u64 + 24 * u64), Rat.one_mul] at h2
    have hB : (1 + 4 * u64) * (1 + 3 * (n : Rat) * u64 + 13 * u64) * (22 * (n : Rat) * eta64) +
        4 * eta64 ≤ 29 * (n : Rat) * eta64 := by
      have hc : (1 + 4 * u64) * (1 + 3 * (n : Rat) * u64 + 13 * u64) * 22 ≤ 25 := by
        have h17 : 1 + 3 * (n : Rat) * u64 + 13 * u64 ≤ 17 / 16 := by
          rw [Rat.add_assoc 1]; have := r_al (c := 1) h3nu13u; rwa [r_nadd_q 1 1 16 17 rfl] at this
        have h2 := rat_mul_le_mul one_add_4u64_nn
          (r_an (r_an r_nn (r_mn (r_mn r_nn r_nn) r_u64_nn)) (r_mn r_nn r_u64_nn))
          one_add_4u64_le_257_256 h17
        have h3 := r_tr h2 (r_qmul_q_le 257 256 17 16 4369 4096 rfl)
        exact r_tr (r_mr h3 r_nn) (r_qmul_n_le 4369 4096 22 25 rfl)
      rw [Rat.mul_assoc 22, ← Rat.mul_assoc ((1 + 4 * u64) * _), Rat.mul_assoc 29]
      have h4 := r_add_le (r_mr hc hneNN) h4eLeN
      rwa [← Rat.add_mul, r_nadd 25 4 29 rfl] at h4
    rw [Rat.add_assoc] at h1
    exact r_tr h1 (r_add_le hA hB)
  have hnpMrE0 : 0 ≤ (n : Rat) * ((p : Rat) + 1) * (M_r + 1) * eta64 :=
    r_mn (r_mn (r_mn r_nn hp1NN) hMr1NN) r_eta_nn
  have hcSmall : 5 * (n : Rat) * u64 + 24 * u64 ≤ (1 : Rat) / 16 := by
    have h1 : 5 * (n : Rat) * u64 ≤ 5 / 1024 := by
      rw [Rat.mul_assoc 5]
      exact r_tr (r_ml hnu1024 r_nn) (r_le_of_eq (by
        rw [Rat.mul_comm 5 (1 / 1024)]; exact r_qmul_n_q 1 1024 5 5 1024 rfl))
    have h2 : 24 * u64 ≤ 24 / 1024 :=
      r_tr (r_ml u64_le_1024 r_nn) (r_le_of_eq (by
        rw [Rat.mul_comm 24 (1 / 1024)]; exact r_qmul_n_q 1 1024 24 24 1024 rfl))
    exact r_tr (r_add_le h1 h2) (r_qadd_q_le 5 1024 24 1024 1 16 rfl)
  have hExtra : (5 * (n : Rat) * u64 + 24 * u64) * normSq v ≤
      (8 * (n : Rat) + 20 * ((p : Rat) + 1)) * (n : Rat) * u64 * ratSq M_r +
      (n : Rat) * ((p : Rat) + 1) * (M_r + 1) * eta64 := by
    have hcNN : 0 ≤ 5 * (n : Rat) * u64 + 24 * u64 :=
      r_an (r_mn (r_mn r_nn r_nn) r_u64_nn) (r_mn r_nn r_u64_nn)
    have h1 := r_ml hNormBd hcNN
    rw [Rat.mul_add] at h1
    have hA : (5 * (n : Rat) * u64 + 24 * u64) * ((8 / 5) * (n : Rat) * ratSq M_r) ≤
        (8 * (n : Rat) + 20 * ((p : Rat) + 1)) * (n : Rat) * u64 * ratSq M_r := by
      rw [Rat.add_mul, show 5 * (n : Rat) * u64 * ((8 / 5) * (n : Rat) * ratSq M_r) =
          (8 / 5 * 5) * (n : Rat) * ((n : Rat) * u64 * ratSq M_r) by ac_rfl,
        r_qmul_n 8 5 5 8 rfl,
        show 24 * u64 * ((8 / 5) * (n : Rat) * ratSq M_r) =
          (8 / 5 * 24) * ((n : Rat) * u64 * ratSq M_r) by ac_rfl,
        show (8 * (n : Rat) + 20 * ((p : Rat) + 1)) * (n : Rat) * u64 * ratSq M_r =
          8 * (n : Rat) * ((n : Rat) * u64 * ratSq M_r) +
          (20 * ((p : Rat) + 1)) * ((n : Rat) * u64 * ratSq M_r) by
            rw [Rat.add_mul, Rat.add_mul, Rat.add_mul]; ac_rfl]
      refine r_al (r_mr ?_ (r_mn (r_mn r_nn r_u64_nn) (ratSq_nonneg _)))
      have hp2 : (2 : Rat) ≤ (p : Rat) + 1 := by
        have := r_ar (c := (1 : Rat)) hp1R; rwa [r_nadd 1 1 2 rfl] at this
      have h20 : (40 : Rat) ≤ 20 * ((p : Rat) + 1) := by
        have := r_ml hp2 (r_n0 20); rwa [r_nmul 20 2 40 rfl] at this
      exact r_tr (r_qmul_n_le 8 5 24 40 rfl) h20
    have hB : (5 * (n : Rat) * u64 + 24 * u64) *
        (6 * (n : Rat) * ((p : Rat) + 1) * (M_r + 1) * eta64) ≤
        (n : Rat) * ((p : Rat) + 1) * (M_r + 1) * eta64 := by
      rw [show 6 * (n : Rat) * ((p : Rat) + 1) * (M_r + 1) * eta64 =
        6 * ((n : Rat) * ((p : Rat) + 1) * (M_r + 1) * eta64) by ac_rfl, ← Rat.mul_assoc]
      exact r_scale_le (r_tr (r_mr hcSmall r_nn) (r_qmul_n_le 1 16 6 1 rfl)) hnpMrE0
    exact r_tr h1 (r_add_le hA hB)
  have h29le : 29 * (n : Rat) * eta64 ≤ 15 * (n : Rat) * ((p : Rat) + 1) * (M_r + 1) * eta64 := by
    have hp2 : (2 : Rat) ≤ (p : Rat) + 1 := by
      have := r_ar (c := (1 : Rat)) hp1R; rwa [r_nadd 1 1 2 rfl] at this
    have h1 : (2 : Rat) ≤ ((p : Rat) + 1) * (M_r + 1) := by
      have := rat_mul_le_mul (r_n0 2) (r_n0 1) hp2 (r_le_add_l hMr0)
      rwa [Rat.mul_one] at this
    have h2 : 30 * ((n : Rat) * eta64) ≤ 15 * (n : Rat) * ((p : Rat) + 1) * (M_r + 1) * eta64 := by
      have := r_mr (r_ml h1 (r_n0 15)) hneNN
      rwa [r_nmul 15 2 30 rfl,
        show 15 * (((p : Rat) + 1) * (M_r + 1)) * ((n : Rat) * eta64) =
          15 * (n : Rat) * ((p : Rat) + 1) * (M_r + 1) * eta64 by ac_rfl] at this
    rw [Rat.mul_assoc 29]
    exact r_tr (r_mr (r_nle 29 30 rfl) hneNN) h2
  have hBaseDiff : f64ValRat baseHi ≤ normSq v +
      (8 * (n : Rat) + 20 * ((p : Rat) + 1)) * (n : Rat) * u64 * ratSq M_r +
      16 * (n : Rat) * ((p : Rat) + 1) * (M_r + 1) * eta64 := by
    have h1 := r_tr hbaseStep (r_add3_le Rat.le_refl hExtra h29le)
    refine r_tr h1 ?_
    rw [show normSq v + ((8 * (n : Rat) + 20 * ((p : Rat) + 1)) * (n : Rat) * u64 * ratSq M_r +
        (n : Rat) * ((p : Rat) + 1) * (M_r + 1) * eta64) +
        15 * (n : Rat) * ((p : Rat) + 1) * (M_r + 1) * eta64 =
      normSq v + (8 * (n : Rat) + 20 * ((p : Rat) + 1)) * (n : Rat) * u64 * ratSq M_r +
        (1 + 15) * ((n : Rat) * ((p : Rat) + 1) * (M_r + 1) * eta64) by
          rw [Rat.add_mul (1 : Rat) 15, Rat.one_mul]; ac_rfl,
      r_nadd 1 15 16 rfl,
      show 16 * (n : Rat) * ((p : Rat) + 1) * (M_r + 1) * eta64 =
        16 * ((n : Rat) * ((p : Rat) + 1) * (M_r + 1) * eta64) by ac_rfl]
    exact Rat.le_refl
  have hBaseTot : f64ValRat baseHi ≤ (17 / 10) * (n : Rat) * ratSq M_r +
      22 * (n : Rat) * ((p : Rat) + 1) * (M_r + 1) * eta64 := by
    have hBigSmall : (8 * (n : Rat) + 20 * ((p : Rat) + 1)) * u64 ≤ (1 : Rat) / 10 := by
      have hA : 8 * ((n : Rat) * u64) ≤ 8 / 1024 :=
        r_tr (r_ml hnu1024 r_nn) (r_le_of_eq (by
          rw [Rat.mul_comm 8 (1 / 1024)]; exact r_qmul_n_q 1 1024 8 8 1024 rfl))
      have hB : 20 * (((p : Rat) + 1) * u64) ≤ 20 / 1024 :=
        r_tr (r_ml (r_tr (r_dim1_u64 hpM) (p2_le_frac (-32) 12 1 1024 rfl rfl)) r_nn)
          (r_le_of_eq (by rw [Rat.mul_comm 20 (1 / 1024)]; exact r_qmul_n_q 1 1024 20 20 1024 rfl))
      rw [Rat.add_mul, Rat.mul_assoc 8, Rat.mul_assoc 20]
      exact r_tr (r_add_le hA hB) (r_qadd_q_le 8 1024 20 1024 1 10 rfl)
    have hrearr : (8 * (n : Rat) + 20 * ((p : Rat) + 1)) * (n : Rat) * u64 * ratSq M_r =
        (8 * (n : Rat) + 20 * ((p : Rat) + 1)) * u64 * ((n : Rat) * ratSq M_r) := by ac_rfl
    have h1 := r_tr hBaseDiff (r_add3_le hNormBd
      (by rw [hrearr]; exact r_mr hBigSmall (r_mn r_nn (ratSq_nonneg _))) Rat.le_refl)
    refine r_tr h1 ?_
    rw [show (8 / 5) * (n : Rat) * ratSq M_r +
        6 * (n : Rat) * ((p : Rat) + 1) * (M_r + 1) * eta64 +
        (1 / 10) * ((n : Rat) * ratSq M_r) +
        16 * (n : Rat) * ((p : Rat) + 1) * (M_r + 1) * eta64 =
      (8 / 5 + 1 / 10) * ((n : Rat) * ratSq M_r) +
        (6 + 16) * ((n : Rat) * ((p : Rat) + 1) * (M_r + 1) * eta64) by
          rw [Rat.add_mul, Rat.add_mul]; ac_rfl,
      r_qadd_q 8 5 1 10 17 10 rfl, r_nadd 6 16 22 rfl,
      ← Rat.mul_assoc (17 / 10),
      show 22 * ((n : Rat) * ((p : Rat) + 1) * (M_r + 1) * eta64) =
        22 * (n : Rat) * ((p : Rat) + 1) * (M_r + 1) * eta64 by ac_rfl]
    exact Rat.le_refl
  have hBase890 : f64ValRat baseHi ≤ pow2Z 890 := by
    have hA : normSq v + (5 * (n : Rat) * u64 + 24 * u64) * normSq v ≤ pow2Z 869 :=
      p2_sum1 868 hNorm868 (r_tr (r_scale_le (r_tr hcSmall (r_qle_n 1 16 1 rfl)) hnv0) hNorm868)
        rfl rfl
    have hB : 29 * (n : Rat) * eta64 ≤ pow2Z 867 := by
      rw [Rat.mul_assoc 29]
      exact r_tr (r_ml hne862 r_nn) (p2_nat_mul_le 29 5 862 867 rfl rfl)
    exact r_tr hbaseStep (p2_sum_le (k := 869) hA hB rfl rfl rfl)
  exact ⟨hbaseNN, hBaseDiff, hBaseTot, hBase890⟩

private theorem puFit_sqrt_sq_ub {x r : BitVec 64}
    (hxNN : 0 ≤ f64ValRat x) (hrNN : 0 ≤ f64ValRat r)
    (hSqrtUb : ∀ B : Rat, 0 ≤ B → f64ValRat x ≤ ratSq B →
      f64ValRat r ≤ (1 + 8 * u64) * B + 8 * eta64) :
    ratSq (f64ValRat r) ≤ (17 / 16) * f64ValRat x + 256 * eta64 := by
  by_cases hle : ratSq (f64ValRat r) ≤ (17 / 16) * f64ValRat x + 256 * eta64
  · exact hle
  · exfalso
    have hgt : (17 / 16) * f64ValRat x + 256 * eta64 < ratSq (f64ValRat r) := r_lt_of_not_le hle
    let B : Rat := (63 / 64) * f64ValRat r
    have hB0 : 0 ≤ B := r_mn (r_qnn 63 64 rfl) hrNN
    have hBsq : f64ValRat x ≤ ratSq B := by
      have heq : ratSq B = (3969 / 4096) * ratSq (f64ValRat r) := by
        dsimp only [B]; unfold ratSq
        rw [show (63 / 64 : Rat) * f64ValRat r * ((63 / 64) * f64ValRat r) =
          ((63 / 64) * (63 / 64)) * (f64ValRat r * f64ValRat r) by ac_rfl,
          r_qmul_q 63 64 63 64 3969 4096 rfl]
      have h1 : (17 / 16) * f64ValRat x ≤ ratSq (f64ValRat r) :=
        r_tr (r_le_add_r (r_mn r_nn r_eta_nn)) (Rat.le_of_lt hgt)
      have h2 := r_ml h1 (r_qnn 16 17 rfl)
      rw [← Rat.mul_assoc, r_qmul_q_n 16 17 17 16 1 rfl, Rat.one_mul] at h2
      rw [heq]; exact r_tr h2 (r_mr (r_qle 16 17 3969 4096 rfl) (ratSq_nonneg _))
    have hrLe := hSqrtUb B hB0 hBsq
    have hcoeff : (1 + 8 * u64) * (63 / 64) ≤ (127 : Rat) / 128 := by
      have h1 := r_mr (r_al (c := 1) u64_8_le_1024) (r_qnn 63 64 rfl)
      rw [r_nadd_q 1 1 1024 1025 rfl] at h1
      exact r_tr h1 (r_qmul_q_le 1025 1024 63 64 127 128 rfl)
    have h127 : f64ValRat r ≤ (127 / 128) * f64ValRat r + 8 * eta64 := by
      dsimp only [B] at hrLe; rw [← Rat.mul_assoc] at hrLe
      exact r_tr hrLe (r_ar (r_mr hcoeff hrNN))
    have hrSmall : f64ValRat r ≤ 1024 * eta64 := by
      have h1 := r_sub_le h127 (Rat.le_refl (a := (127 / 128) * f64ValRat r))
      rw [r_add_sub_left, r_one_sub_mul, r_nsub_q 1 127 128 1 rfl] at h1
      have h2 := r_ml h1 (r_n0 128)
      rw [← Rat.mul_assoc, r_nmul_q 128 1 128 1 rfl, Rat.one_mul,
        ← Rat.mul_assoc, r_nmul 128 8 1024 rfl] at h2
      exact h2
    have hsqSmall : ratSq (f64ValRat r) ≤ 256 * eta64 := by
      have h1 : ratSq (f64ValRat r) ≤ (1024 * eta64) * (1024 * eta64) :=
        rat_mul_le_mul hrNN hrNN hrSmall hrSmall
      have h2 : 1024 * 1024 * eta64 ≤ 256 := by
        rw [r_nmul 1024 1024 1048576 rfl]
        exact r_tr (r_eta_mul_le_p2 1048576 20 0 rfl rfl) (r_tr (p2_le_one rfl) (r_nle 1 256 rfl))
      rw [show (1024 * eta64) * (1024 * eta64) = (1024 * 1024 * eta64) * eta64 by ac_rfl] at h1
      exact r_tr h1 (r_mr h2 r_eta_nn)
    exact Rat.not_le.mpr hgt (r_tr hsqSmall (r_le_add_l (r_mn (r_qnn 17 16 rfl) hxNN)))

private theorem puFit_sqrt_le_450 {r : BitVec 64}
    (hrNN : 0 ≤ f64ValRat r) (hsq : ratSq (f64ValRat r) ≤ pow2Z 894) :
    f64ValRat r ≤ pow2Z 447 := by
  by_cases h : f64ValRat r ≤ pow2Z 447
  · exact h
  · exfalso
    have hgt : pow2Z 447 < f64ValRat r := r_lt_of_not_le h
    have h894 : pow2Z 894 = ratSq (pow2Z 447) := by unfold ratSq; rw [← pow2Z_add]; rfl
    have hsub : 0 < f64ValRat r - pow2Z 447 := by
      have := Rat.add_lt_add_right (c := -pow2Z 447).mpr hgt
      rwa [Rat.add_neg_cancel, ← Rat.sub_eq_add_neg] at this
    have hsum : 0 < f64ValRat r + pow2Z 447 :=
      r_lt_le (pow2Z_pos 447) (r_le_add_l hrNN)
    have hlt := rat_mul_pos hsub hsum
    rw [← r_sq_sub_eq, ← h894] at hlt
    have h1 := Rat.add_lt_add_right (c := pow2Z 894).mpr hlt
    rw [Rat.zero_add, r_sub_add_cancel] at h1
    exact Rat.not_le.mpr h1 hsq

private theorem puFit_vec_cs_err_bounds {n p : Nat} {M_r : Rat}
    {rNormHi aNormHi sqrtNHi errNormHi : BitVec 64}
    (hn1 : 1 ≤ n) (hp1 : 1 ≤ p) (hpM : p ≤ bwenMaxDim) (hMr0 : 0 ≤ M_r)
    (hRsqUb : ratSq (f64ValRat rNormHi) ≤ 2 * (n : Rat) * ratSq M_r +
      160 * (n : Rat) * ((p : Rat) + 1) * (M_r + 1) * eta64)
    (hAsqUb : ratSq (f64ValRat aNormHi) ≤ 2 * (n : Rat) * ratSq M_r +
      160 * (n : Rat) * ((p : Rat) + 1) * (M_r + 1) * eta64)
    (hSqrtNSq : ratSq (f64ValRat sqrtNHi) ≤ (3 / 2) * (n : Rat))
    (hrNormNN : 0 ≤ f64ValRat rNormHi) (herrNN : 0 ≤ f64ValRat errNormHi)
    (herrLin : f64ValRat errNormHi ≤
      (11 / 4) * ((p : Rat) + 1) * u64 * f64ValRat aNormHi +
      8 * (p : Rat) * eta64 * f64ValRat sqrtNHi + 14 * eta64) :
    2 * (f64ValRat rNormHi * f64ValRat errNormHi) ≤
      12 * (n : Rat) * ((p : Rat) + 1) * u64 * ratSq M_r +
      55 * (n : Rat) * ((p : Rat) + 1) * (M_r + 1) * eta64 ∧
    f64ValRat errNormHi * f64ValRat errNormHi ≤
      (n : Rat) * ((p : Rat) + 1) * u64 * ratSq M_r +
      (n : Rat) * ((p : Rat) + 1) * (M_r + 1) * eta64 := by
  have hn1R : (1 : Rat) ≤ (n : Rat) := Rat.natCast_le_natCast.mpr hn1
  have hp1R : (1 : Rat) ≤ (p : Rat) := Rat.natCast_le_natCast.mpr hp1
  have hp1NN : 0 ≤ (p : Rat) + 1 := r_an r_nn r_nn
  have hMr1NN : 0 ≤ M_r + 1 := r_an hMr0 r_nn
  have hMr1Pos : 0 < M_r + 1 := r_lt_le (Rat.natCast_pos.mpr Nat.one_pos) (r_le_add_l hMr0)
  have hpu32 : ((p : Rat) + 1) * u64 ≤ (1 : Rat) / 4096 :=
    r_tr (r_dim1_u64 hpM) (p2_le_frac (-32) 12 1 4096 rfl rfl)
  have hnpMrE0 : 0 ≤ (n : Rat) * ((p : Rat) + 1) * (M_r + 1) * eta64 :=
    r_mn (r_mn (r_mn r_nn hp1NN) hMr1NN) r_eta_nn
  have hnpm0 : 0 ≤ (n : Rat) * ((p : Rat) + 1) * u64 * ratSq M_r :=
    r_mn (r_mn (r_mn r_nn hp1NN) r_u64_nn) (ratSq_nonneg _)
  have hp2 : (2 : Rat) ≤ (p : Rat) + 1 := by
    have := r_ar (c := (1 : Rat)) hp1R; rwa [r_nadd 1 1 2 rfl] at this
  have h2le : (2 : Rat) ≤ (n : Rat) * ((p : Rat) + 1) * (M_r + 1) := by
    have h1 := rat_mul_le_mul (r_n0 1) (r_n0 2) hn1R hp2
    rw [Rat.one_mul] at h1
    have h2 := rat_mul_le_mul (r_n0 2) (r_n0 1) h1 (r_le_add_l hMr0)
    rwa [Rat.mul_one] at h2
  have hAM_RA : 2 * (f64ValRat rNormHi * f64ValRat aNormHi) ≤
      ratSq (f64ValRat rNormHi) + ratSq (f64ValRat aNormHi) := r_am_gm2 _ _
  have hRsqScaled : ratSq (f64ValRat rNormHi) ≤
      (M_r + 1) * (2 * (n : Rat) * (M_r + 1) + 160 * (n : Rat) * ((p : Rat) + 1) * eta64) := by
    have hMsq : ratSq M_r ≤ (M_r + 1) * (M_r + 1) :=
      rat_mul_le_mul hMr0 hMr0 (r_le_add_r r_nn) (r_le_add_r r_nn)
    refine r_tr hRsqUb ?_
    rw [Rat.mul_add (M_r + 1), show (M_r + 1) * (2 * (n : Rat) * (M_r + 1)) =
        2 * (n : Rat) * ((M_r + 1) * (M_r + 1)) by ac_rfl,
      show (M_r + 1) * (160 * (n : Rat) * ((p : Rat) + 1) * eta64) =
        160 * (n : Rat) * ((p : Rat) + 1) * (M_r + 1) * eta64 by ac_rfl]
    exact r_ar (r_ml hMsq (r_mn r_nn r_nn))
  have hAM_RS : 2 * (f64ValRat rNormHi * f64ValRat sqrtNHi) ≤
      4 * (n : Rat) * (M_r + 1) + 160 * (n : Rat) * ((p : Rat) + 1) * eta64 := by
    have hb2 : ratSq (M_r + 1) * ratSq (f64ValRat sqrtNHi) ≤
        (M_r + 1) * (2 * (n : Rat) * (M_r + 1)) := by
      have h1 := r_ml (r_tr hSqrtNSq (r_mr (r_qle_n 3 2 2 rfl) r_nn)) (ratSq_nonneg (M_r + 1))
      rwa [show ratSq (M_r + 1) * (2 * (n : Rat)) = (M_r + 1) * (2 * (n : Rat) * (M_r + 1)) by
        unfold ratSq; ac_rfl] at h1
    have h1 := r_am_gm_scaled hMr1Pos hRsqScaled hb2
    rwa [show 2 * (n : Rat) * (M_r + 1) + 160 * (n : Rat) * ((p : Rat) + 1) * eta64 +
        2 * (n : Rat) * (M_r + 1) =
      (2 + 2) * ((n : Rat) * (M_r + 1)) + 160 * (n : Rat) * ((p : Rat) + 1) * eta64 by
        rw [Rat.add_mul]; ac_rfl, r_nadd 2 2 4 rfl, ← Rat.mul_assoc 4] at h1
  have hAM_R1 : 2 * f64ValRat rNormHi ≤
      3 * (n : Rat) * (M_r + 1) + 160 * (n : Rat) * ((p : Rat) + 1) * eta64 := by
    have hb2 : ratSq (M_r + 1) * ratSq 1 ≤ (M_r + 1) * ((n : Rat) * (M_r + 1)) := by
      have h1 := r_le_scale hn1R (ratSq_nonneg (M_r + 1))
      rwa [show ratSq (M_r + 1) = ratSq (M_r + 1) * ratSq 1 by
          unfold ratSq; rw [Rat.mul_one, Rat.mul_one],
        show (n : Rat) * (ratSq (M_r + 1) * ratSq 1) = (M_r + 1) * ((n : Rat) * (M_r + 1)) by
          unfold ratSq; rw [Rat.mul_one, Rat.mul_one]; ac_rfl] at h1
    have h1 := r_am_gm_scaled hMr1Pos hRsqScaled hb2
    rwa [Rat.mul_one, show 2 * (n : Rat) * (M_r + 1) + 160 * (n : Rat) * ((p : Rat) + 1) * eta64 +
        (n : Rat) * (M_r + 1) =
      (2 + 1) * ((n : Rat) * (M_r + 1)) + 160 * (n : Rat) * ((p : Rat) + 1) * eta64 by
        rw [Rat.add_mul, Rat.one_mul]; ac_rfl, r_nadd 2 1 3 rfl, ← Rat.mul_assoc 3] at h1
  have hpeSmall : 8 * (p : Rat) * eta64 ≤ (1 : Rat) / 1024 := by
    rw [Rat.mul_assoc 8]
    exact r_tr (r_ml (r_dim_eta hpM) r_nn)
      (r_tr (p2_nat_mul_le 8 3 (-1055) (-1052) rfl rfl) (p2_le_frac (-1052) 12 1 1024 rfl rfl))
  have h2RErrUb : 2 * (f64ValRat rNormHi * f64ValRat errNormHi) ≤
      12 * (n : Rat) * ((p : Rat) + 1) * u64 * ratSq M_r +
      55 * (n : Rat) * ((p : Rat) + 1) * (M_r + 1) * eta64 := by
    have hm := r_ml herrLin (r_mn (r_n0 2) hrNormNN)
    rw [Rat.mul_add, Rat.mul_add] at hm
    have hT1 : 2 * f64ValRat rNormHi * ((11 / 4) * ((p : Rat) + 1) * u64 * f64ValRat aNormHi) ≤
        11 * (n : Rat) * ((p : Rat) + 1) * u64 * ratSq M_r +
        (1 / 4) * (n : Rat) * ((p : Rat) + 1) * (M_r + 1) * eta64 := by
      have hsumRA : ratSq (f64ValRat rNormHi) + ratSq (f64ValRat aNormHi) ≤
          4 * (n : Rat) * ratSq M_r + 320 * (n : Rat) * ((p : Rat) + 1) * (M_r + 1) * eta64 := by
        have h1 := r_add_le hRsqUb hAsqUb
        rwa [show 2 * (n : Rat) * ratSq M_r +
            160 * (n : Rat) * ((p : Rat) + 1) * (M_r + 1) * eta64 +
            (2 * (n : Rat) * ratSq M_r +
              160 * (n : Rat) * ((p : Rat) + 1) * (M_r + 1) * eta64) =
          (2 + 2) * ((n : Rat) * ratSq M_r) +
            (160 + 160) * ((n : Rat) * ((p : Rat) + 1) * (M_r + 1) * eta64) by
              rw [Rat.add_mul, Rat.add_mul]; ac_rfl,
          r_nadd 2 2 4 rfl, r_nadd 160 160 320 rfl, ← Rat.mul_assoc 4,
          show 320 * ((n : Rat) * ((p : Rat) + 1) * (M_r + 1) * eta64) =
            320 * (n : Rat) * ((p : Rat) + 1) * (M_r + 1) * eta64 by ac_rfl] at h1
      rw [show 2 * f64ValRat rNormHi * ((11 / 4) * ((p : Rat) + 1) * u64 * f64ValRat aNormHi) =
        ((11 / 4) * ((p : Rat) + 1) * u64) * (2 * (f64ValRat rNormHi * f64ValRat aNormHi)) by
          ac_rfl]
      have h1 := r_ml (r_tr hAM_RA hsumRA) (r_mn (r_mn (r_qnn 11 4 rfl) hp1NN) r_u64_nn)
      rw [Rat.mul_add ((11 / 4) * ((p : Rat) + 1) * u64)] at h1
      have hA : (11 / 4) * ((p : Rat) + 1) * u64 * (4 * (n : Rat) * ratSq M_r) =
          11 * (n : Rat) * ((p : Rat) + 1) * u64 * ratSq M_r := by
        rw [show (11 / 4) * ((p : Rat) + 1) * u64 * (4 * (n : Rat) * ratSq M_r) =
          ((11 / 4) * 4) * ((n : Rat) * ((p : Rat) + 1) * u64 * ratSq M_r) by ac_rfl,
          r_qmul_n 11 4 4 11 rfl]; ac_rfl
      have hB : (11 / 4) * ((p : Rat) + 1) * u64 *
          (320 * (n : Rat) * ((p : Rat) + 1) * (M_r + 1) * eta64) ≤
          (1 / 4) * (n : Rat) * ((p : Rat) + 1) * (M_r + 1) * eta64 := by
        have hc : (11 / 4) * 320 * (((p : Rat) + 1) * u64) ≤ 1 / 4 := by
          rw [r_qmul_n 11 4 320 880 rfl]
          exact r_tr (r_ml hpu32 r_nn) (by
            rw [Rat.mul_comm 880 (1 / 4096)]; exact r_qmul_n_le_q 1 4096 880 1 4 rfl)
        rw [show (11 / 4) * ((p : Rat) + 1) * u64 *
            (320 * (n : Rat) * ((p : Rat) + 1) * (M_r + 1) * eta64) =
          ((11 / 4) * 320 * (((p : Rat) + 1) * u64)) *
            ((n : Rat) * ((p : Rat) + 1) * (M_r + 1) * eta64) by ac_rfl,
          show (1 / 4) * (n : Rat) * ((p : Rat) + 1) * (M_r + 1) * eta64 =
            (1 / 4) * ((n : Rat) * ((p : Rat) + 1) * (M_r + 1) * eta64) by ac_rfl]
        exact r_mr hc hnpMrE0
      rw [hA] at h1; exact r_tr h1 (r_al hB)
    have hT2 : 2 * f64ValRat rNormHi * (8 * (p : Rat) * eta64 * f64ValRat sqrtNHi) ≤
        (32 + 1 / 4) * ((n : Rat) * ((p : Rat) + 1) * (M_r + 1) * eta64) := by
      rw [show 2 * f64ValRat rNormHi * (8 * (p : Rat) * eta64 * f64ValRat sqrtNHi) =
        (8 * (p : Rat) * eta64) * (2 * (f64ValRat rNormHi * f64ValRat sqrtNHi)) by ac_rfl]
      have h1 := r_ml hAM_RS (r_mn (r_mn (r_n0 8) (r_nn (n := p))) r_eta_nn)
      rw [Rat.mul_add (8 * (p : Rat) * eta64)] at h1
      have hA : 8 * (p : Rat) * eta64 * (4 * (n : Rat) * (M_r + 1)) ≤
          32 * ((n : Rat) * ((p : Rat) + 1) * (M_r + 1) * eta64) := by
        rw [show 8 * (p : Rat) * eta64 * (4 * (n : Rat) * (M_r + 1)) =
            (8 * 4) * (p : Rat) * ((n : Rat) * (M_r + 1) * eta64) by ac_rfl,
          r_nmul 8 4 32 rfl,
          show 32 * ((n : Rat) * ((p : Rat) + 1) * (M_r + 1) * eta64) =
            32 * ((p : Rat) + 1) * ((n : Rat) * (M_r + 1) * eta64) by ac_rfl]
        exact r_mr (r_ml (r_le_add_r r_nn) r_nn) (r_mn (r_mn r_nn hMr1NN) r_eta_nn)
      have hB : 8 * (p : Rat) * eta64 * (160 * (n : Rat) * ((p : Rat) + 1) * eta64) ≤
          (1 / 4) * ((n : Rat) * ((p : Rat) + 1) * (M_r + 1) * eta64) := by
        have hB1 := r_mr hpeSmall (r_mn (r_mn (r_mn (r_n0 160) (r_nn (n := n))) hp1NN) r_eta_nn)
        rw [show (1 / 1024 : Rat) * (160 * (n : Rat) * ((p : Rat) + 1) * eta64) =
          ((1 / 1024) * 160) * ((n : Rat) * ((p : Rat) + 1) * eta64) by ac_rfl] at hB1
        have hB2 := r_tr hB1 (r_mr (r_qmul_n_le_q 1 1024 160 1 4 rfl)
          (r_mn (r_mn r_nn hp1NN) r_eta_nn))
        rw [show (n : Rat) * ((p : Rat) + 1) * (M_r + 1) * eta64 =
          (M_r + 1) * ((n : Rat) * ((p : Rat) + 1) * eta64) by ac_rfl]
        exact r_tr hB2 (r_ml (r_le_scale (r_le_add_l hMr0) (r_mn (r_mn r_nn hp1NN) r_eta_nn))
          (r_qnn 1 4 rfl))
      rw [Rat.add_mul]; exact r_tr h1 (r_add_le hA hB)
    have hT3 : 2 * f64ValRat rNormHi * (14 * eta64) ≤
        (21 + 1 / 4) * ((n : Rat) * ((p : Rat) + 1) * (M_r + 1) * eta64) := by
      rw [Rat.mul_comm (2 * f64ValRat rNormHi)]
      have h1 := r_ml hAM_R1 (r_mn (r_n0 14) r_eta_nn)
      rw [Rat.mul_add (14 * eta64)] at h1
      have hA : 14 * eta64 * (3 * (n : Rat) * (M_r + 1)) ≤
          21 * ((n : Rat) * ((p : Rat) + 1) * (M_r + 1) * eta64) := by
        rw [show 14 * eta64 * (3 * (n : Rat) * (M_r + 1)) =
            (14 * 3) * ((n : Rat) * (M_r + 1) * eta64) by ac_rfl,
          r_nmul 14 3 42 rfl,
          show 21 * ((n : Rat) * ((p : Rat) + 1) * (M_r + 1) * eta64) =
            (21 * ((p : Rat) + 1)) * ((n : Rat) * (M_r + 1) * eta64) by ac_rfl]
        exact r_mr (by
          have := r_ml hp2 (r_n0 21); rwa [r_nmul 21 2 42 rfl] at this)
          (r_mn (r_mn r_nn hMr1NN) r_eta_nn)
      have hB : 14 * eta64 * (160 * (n : Rat) * ((p : Rat) + 1) * eta64) ≤
          (1 / 4) * ((n : Rat) * ((p : Rat) + 1) * (M_r + 1) * eta64) := by
        have h14e : (14 * 160) * eta64 ≤ 1 / 4 := by
          rw [r_nmul 14 160 2240 rfl]; exact r_eta_le_frac 2240 12 1 4 rfl rfl rfl
        rw [show 14 * eta64 * (160 * (n : Rat) * ((p : Rat) + 1) * eta64) =
          ((14 * 160) * eta64) * ((n : Rat) * ((p : Rat) + 1) * eta64) by ac_rfl]
        have hB1 := r_mr h14e (r_mn (r_mn (r_nn (n := n)) hp1NN) r_eta_nn)
        rw [show (n : Rat) * ((p : Rat) + 1) * (M_r + 1) * eta64 =
          (M_r + 1) * ((n : Rat) * ((p : Rat) + 1) * eta64) by ac_rfl]
        exact r_tr hB1 (r_ml (r_le_scale (r_le_add_l hMr0) (r_mn (r_mn r_nn hp1NN) r_eta_nn))
          (r_qnn 1 4 rfl))
      rw [Rat.add_mul]; exact r_tr h1 (r_add_le hA hB)
    have hComb : 2 * (f64ValRat rNormHi * f64ValRat errNormHi) ≤ _ :=
      r_tr (by rw [← Rat.mul_assoc]; exact hm) (r_add3_le hT1 hT2 hT3)
    refine r_tr hComb ?_
    rw [show 11 * (n : Rat) * ((p : Rat) + 1) * u64 * ratSq M_r +
        (1 / 4) * (n : Rat) * ((p : Rat) + 1) * (M_r + 1) * eta64 +
        (32 + 1 / 4) * ((n : Rat) * ((p : Rat) + 1) * (M_r + 1) * eta64) +
        (21 + 1 / 4) * ((n : Rat) * ((p : Rat) + 1) * (M_r + 1) * eta64) =
      11 * ((n : Rat) * ((p : Rat) + 1) * u64 * ratSq M_r) +
        ((32 + 21) + ((1 / 4 + 1 / 4) + 1 / 4)) *
          ((n : Rat) * ((p : Rat) + 1) * (M_r + 1) * eta64) by
            rw [Rat.add_mul, Rat.add_mul, Rat.add_mul, Rat.add_mul, Rat.add_mul,
              Rat.add_mul]; ac_rfl,
      r_nadd 32 21 53 rfl, r_qadd_q 1 4 1 4 1 2 rfl, r_qadd_q 1 2 1 4 3 4 rfl,
      r_nadd_q 53 3 4 215 rfl,
      show 12 * (n : Rat) * ((p : Rat) + 1) * u64 * ratSq M_r =
        12 * ((n : Rat) * ((p : Rat) + 1) * u64 * ratSq M_r) by ac_rfl,
      show 55 * (n : Rat) * ((p : Rat) + 1) * (M_r + 1) * eta64 =
        55 * ((n : Rat) * ((p : Rat) + 1) * (M_r + 1) * eta64) by ac_rfl]
    exact r_add_le (r_mr (r_nle 11 12 rfl) hnpm0) (r_mr (r_qle_n 215 4 55 rfl) hnpMrE0)
  have hErrSqUb : f64ValRat errNormHi * f64ValRat errNormHi ≤
      (n : Rat) * ((p : Rat) + 1) * u64 * ratSq M_r +
      (n : Rat) * ((p : Rat) + 1) * (M_r + 1) * eta64 := by
    let t1 := (11 / 4) * ((p : Rat) + 1) * u64 * f64ValRat aNormHi
    let t2 := 8 * (p : Rat) * eta64 * f64ValRat sqrtNHi
    let t3 := 14 * eta64
    have hmul : ratSq (f64ValRat errNormHi) ≤ 3 * (ratSq t1 + ratSq t2 + ratSq t3) :=
      r_tr (rat_mul_le_mul herrNN herrNN herrLin herrLin) (r_sq3_le t1 t2 t3)
    have h3t1 : 3 * ratSq t1 ≤ (n : Rat) * ((p : Rat) + 1) * u64 * ratSq M_r +
        (1 / 4) * ((n : Rat) * ((p : Rat) + 1) * (M_r + 1) * eta64) := by
      have heq : 3 * ratSq t1 =
          (3 * ((11 / 4) * (11 / 4)) * (((p : Rat) + 1) * u64)) *
            (((p : Rat) + 1) * u64) * ratSq (f64ValRat aNormHi) := by
        dsimp only [t1]; unfold ratSq; ac_rfl
      have hcsq : 3 * ((11 / 4) * (11 / 4)) * (((p : Rat) + 1) * u64) ≤ 1 / 2 := by
        rw [r_qmul_q 11 4 11 4 121 16 rfl, Rat.mul_comm 3 (121 / 16),
          r_qmul_n_q 121 16 3 363 16 rfl]
        exact r_tr (r_ml hpu32 (r_qnn 363 16 rfl)) (r_qmul_q_le 363 16 1 4096 1 2 rfl)
      have h1 : 3 * ratSq t1 ≤ ((1 / 2) * (((p : Rat) + 1) * u64)) *
          (2 * (n : Rat) * ratSq M_r + 160 * (n : Rat) * ((p : Rat) + 1) * (M_r + 1) * eta64) := by
        rw [heq]
        exact r_tr (r_mr (r_mr hcsq (r_mn hp1NN r_u64_nn)) (ratSq_nonneg _))
          (r_ml hAsqUb (r_mn (r_qnn 1 2 rfl) (r_mn hp1NN r_u64_nn)))
      rw [Rat.mul_add] at h1
      have hA : (1 / 2) * (((p : Rat) + 1) * u64) * (2 * (n : Rat) * ratSq M_r) =
          (n : Rat) * ((p : Rat) + 1) * u64 * ratSq M_r := by
        rw [show (1 / 2) * (((p : Rat) + 1) * u64) * (2 * (n : Rat) * ratSq M_r) =
          ((1 / 2) * 2) * ((n : Rat) * ((p : Rat) + 1) * u64 * ratSq M_r) by ac_rfl,
          r_qmul_n 1 2 2 1 rfl, Rat.one_mul]
      have hB : (1 / 2) * (((p : Rat) + 1) * u64) *
          (160 * (n : Rat) * ((p : Rat) + 1) * (M_r + 1) * eta64) ≤
          (1 / 4) * ((n : Rat) * ((p : Rat) + 1) * (M_r + 1) * eta64) := by
        rw [show (1 / 2) * (((p : Rat) + 1) * u64) *
            (160 * (n : Rat) * ((p : Rat) + 1) * (M_r + 1) * eta64) =
          ((1 / 2) * 160 * (((p : Rat) + 1) * u64)) *
            ((n : Rat) * ((p : Rat) + 1) * (M_r + 1) * eta64) by ac_rfl,
          r_qmul_n 1 2 160 80 rfl]
        exact r_mr (r_tr (r_ml hpu32 r_nn) (by
          rw [Rat.mul_comm 80 (1 / 4096)]; exact r_qmul_n_le_q 1 4096 80 1 4 rfl)) hnpMrE0
      rw [hA] at h1; exact r_tr h1 (r_al hB)
    have h3t2 : 3 * ratSq t2 ≤ (1 / 4) * ((n : Rat) * ((p : Rat) + 1) * (M_r + 1) * eta64) := by
      have heq : 3 * ratSq t2 =
          (3 * 8 * (8 * (p : Rat) * eta64)) * ((p : Rat) * eta64) *
            ratSq (f64ValRat sqrtNHi) := by dsimp only [t2]; unfold ratSq; ac_rfl
      have h1 : 3 * ratSq t2 ≤
          ((3 * 8 * (1 / 1024)) * (3 / 2)) * ((n : Rat) * ((p : Rat) * eta64)) := by
        rw [heq]
        have hA := r_tr (r_mr (r_mr (r_ml hpeSmall (r_mn (r_n0 3) (r_n0 8)))
          (r_mn (r_nn (n := p)) r_eta_nn)) (ratSq_nonneg _))
          (r_ml hSqrtNSq (r_mn (r_mn (r_mn (r_n0 3) (r_n0 8)) (r_qnn 1 1024 rfl))
            (r_mn (r_nn (n := p)) r_eta_nn)))
        rwa [show 3 * 8 * (1 / 1024) * ((p : Rat) * eta64) * ((3 / 2) * (n : Rat)) =
          (3 * 8 * (1 / 1024) * (3 / 2)) * ((n : Rat) * ((p : Rat) * eta64)) by ac_rfl] at hA
      have hc : (3 : Rat) * 8 * (1 / 1024) * (3 / 2) ≤ 1 / 4 := by
        rw [r_nmul 3 8 24 rfl, Rat.mul_comm 24 (1 / 1024), r_qmul_n_q 1 1024 24 3 128 rfl]
        exact r_qmul_q_le 3 128 3 2 1 4 rfl
      have h2 := r_tr h1 (r_mr hc (r_mn r_nn (r_mn r_nn r_eta_nn)))
      have h3 : (n : Rat) * ((p : Rat) * eta64) ≤
          (n : Rat) * ((p : Rat) + 1) * (M_r + 1) * eta64 := by
        rw [show (n : Rat) * ((p : Rat) + 1) * (M_r + 1) * eta64 =
          (M_r + 1) * ((n : Rat) * (((p : Rat) + 1) * eta64)) by ac_rfl]
        exact r_tr (r_ml (r_mr (r_le_add_r r_nn) r_eta_nn) r_nn)
          (r_le_scale (r_le_add_l hMr0) (r_mn r_nn (r_mn hp1NN r_eta_nn)))
      exact r_tr h2 (r_ml h3 (r_qnn 1 4 rfl))
    have h3t3 : 3 * ratSq t3 ≤ (1 / 4) * ((n : Rat) * ((p : Rat) + 1) * (M_r + 1) * eta64) := by
      have h1 : (3 * 14 * 14) * eta64 ≤ 1 / 4 := by
        rw [r_nmul 3 14 42 rfl, r_nmul 42 14 588 rfl]; exact r_eta_le_frac 588 10 1 4 rfl rfl rfl
      have h2 : 3 * ratSq t3 ≤ (1 / 4) * eta64 := by
        rw [show 3 * ratSq t3 = ((3 * 14 * 14) * eta64) * eta64 by
          dsimp only [t3]; unfold ratSq; ac_rfl]
        exact r_mr h1 r_eta_nn
      have h3 : eta64 ≤ (n : Rat) * ((p : Rat) + 1) * (M_r + 1) * eta64 :=
        r_le_scale (r_tr (r_nle 1 2 rfl) h2le) r_eta_nn
      exact r_tr h2 (r_ml h3 (r_qnn 1 4 rfl))
    rw [Rat.mul_add, Rat.mul_add] at hmul
    have hAll := r_tr hmul (r_add3_le h3t1 h3t2 h3t3)
    change ratSq (f64ValRat errNormHi) ≤ _
    refine r_tr hAll ?_
    rw [show (n : Rat) * ((p : Rat) + 1) * u64 * ratSq M_r +
        (1 / 4) * ((n : Rat) * ((p : Rat) + 1) * (M_r + 1) * eta64) +
        (1 / 4) * ((n : Rat) * ((p : Rat) + 1) * (M_r + 1) * eta64) +
        (1 / 4) * ((n : Rat) * ((p : Rat) + 1) * (M_r + 1) * eta64) =
      (n : Rat) * ((p : Rat) + 1) * u64 * ratSq M_r +
        ((1 / 4 + 1 / 4) + 1 / 4) * ((n : Rat) * ((p : Rat) + 1) * (M_r + 1) * eta64) by
          rw [Rat.add_mul, Rat.add_mul]; ac_rfl,
      r_qadd_q 1 4 1 4 1 2 rfl, r_qadd_q 1 2 1 4 3 4 rfl]
    exact r_al (r_scale_le (r_qle_n 3 4 1 rfl) hnpMrE0)
  exact ⟨h2RErrUb, hErrSqUb⟩

private theorem puFit_vec_cs_ub {n p : Nat} {res : RVec n} {M_r : Rat}
    {r2Base a2Hi rNormHi aNormHi sqrtNHi coeffHi etaTermHi caNorm snEta errNormHi
      rErr crossHi err2Hi ceSum r2Fin : BitVec 64}
    (hn1 : 1 ≤ n) (hp1 : 1 ≤ p) (hpM : p ≤ bwenMaxDim) (hMr0 : 0 ≤ M_r)
    (hr2BaseDiff : f64ValRat r2Base ≤ normSq res +
      (8 * (n : Rat) + 26 * ((p : Rat) + 1)) * (n : Rat) * u64 * ratSq M_r +
      22 * (n : Rat) * ((p : Rat) + 1) * (M_r + 1) * eta64)
    (hr2BaseTot : f64ValRat r2Base ≤ (17 / 10) * (n : Rat) * ratSq M_r +
      22 * (n : Rat) * ((p : Rat) + 1) * (M_r + 1) * eta64)
    (hRnormSq : ratSq (f64ValRat rNormHi) ≤ (17 / 16) * f64ValRat r2Base + 256 * eta64)
    (hAnormSq : ratSq (f64ValRat aNormHi) ≤ (17 / 16) * f64ValRat a2Hi + 256 * eta64)
    (ha2HiTot : f64ValRat a2Hi ≤ (17 / 10) * (n : Rat) * ratSq M_r +
      22 * (n : Rat) * ((p : Rat) + 1) * (M_r + 1) * eta64)
    (hSqrtNSq : ratSq (f64ValRat sqrtNHi) ≤ (3 / 2) * (n : Rat))
    (hrNormNN : 0 ≤ f64ValRat rNormHi) (haNormNN : 0 ≤ f64ValRat aNormHi)
    (hsqrtNNN : 0 ≤ f64ValRat sqrtNHi)
    (hcoeffUb : f64ValRat coeffHi ≤ (5 / 2) * ((p : Rat) + 1) * u64)
    (hetaUb : f64ValRat etaTermHi ≤ 7 * (p : Rat) * eta64)
    (hcaLe : f64ValRat caNorm ≤ f64ValRat coeffHi * f64ValRat aNormHi +
      4 * u64 * (f64ValRat coeffHi * f64ValRat aNormHi) + 4 * eta64)
    (hsnLe : f64ValRat snEta ≤ f64ValRat sqrtNHi * f64ValRat etaTermHi +
      4 * u64 * (f64ValRat sqrtNHi * f64ValRat etaTermHi) + 4 * eta64)
    (herrNN : 0 ≤ f64ValRat errNormHi)
    (herrLe : f64ValRat errNormHi ≤ f64ValRat caNorm + f64ValRat snEta +
      4 * u64 * (f64ValRat caNorm + f64ValRat snEta) + 4 * eta64)
    (hrErrLe : f64ValRat rErr ≤ f64ValRat rNormHi * f64ValRat errNormHi +
      4 * u64 * (f64ValRat rNormHi * f64ValRat errNormHi) + 4 * eta64)
    (hcrossLe : f64ValRat crossHi ≤ 2 * f64ValRat rErr + 4 * u64 * (2 * f64ValRat rErr) + 4 * eta64)
    (herr2Le : f64ValRat err2Hi ≤ f64ValRat errNormHi * f64ValRat errNormHi +
      4 * u64 * (f64ValRat errNormHi * f64ValRat errNormHi) + 4 * eta64)
    (hceLe : f64ValRat ceSum ≤ f64ValRat crossHi + f64ValRat err2Hi +
      4 * u64 * (f64ValRat crossHi + f64ValRat err2Hi) + 4 * eta64)
    (hr2FinLe : f64ValRat r2Fin ≤ f64ValRat r2Base + f64ValRat ceSum +
      4 * u64 * (f64ValRat r2Base + f64ValRat ceSum) + 4 * eta64) :
    f64ValRat r2Fin ≤ normSq res +
      (n : Rat) * (16 * (n : Rat) + 64 * ((p : Rat) + 1)) * u64 * ratSq M_r +
      (n : Rat) * 96 * ((p : Rat) + 1) * (M_r + 1) * eta64 := by
  have hn1R : (1 : Rat) ≤ (n : Rat) := Rat.natCast_le_natCast.mpr hn1
  have hp1R : (1 : Rat) ≤ (p : Rat) := Rat.natCast_le_natCast.mpr hp1
  have hp1NN : 0 ≤ (p : Rat) + 1 := r_an r_nn r_nn
  have hMr1NN : 0 ≤ M_r + 1 := r_an hMr0 r_nn
  have hMr1Pos : 0 < M_r + 1 := r_lt_le (Rat.natCast_pos.mpr Nat.one_pos) (r_le_add_l hMr0)
  have hpu32 : ((p : Rat) + 1) * u64 ≤ (1 : Rat) / 4096 :=
    r_tr (r_dim1_u64 hpM) (p2_le_frac (-32) 12 1 4096 rfl rfl)
  have hnpMrE0 : 0 ≤ (n : Rat) * ((p : Rat) + 1) * (M_r + 1) * eta64 :=
    r_mn (r_mn (r_mn r_nn hp1NN) hMr1NN) r_eta_nn
  have hnpm0 : 0 ≤ (n : Rat) * ((p : Rat) + 1) * u64 * ratSq M_r :=
    r_mn (r_mn (r_mn r_nn hp1NN) r_u64_nn) (ratSq_nonneg _)
  have hp2 : (2 : Rat) ≤ (p : Rat) + 1 := by
    have := r_ar (c := (1 : Rat)) hp1R; rwa [r_nadd 1 1 2 rfl] at this
  have h2le : (2 : Rat) ≤ (n : Rat) * ((p : Rat) + 1) * (M_r + 1) := by
    have h1 := rat_mul_le_mul (r_n0 1) (r_n0 2) hn1R hp2
    rw [Rat.one_mul] at h1
    have h2 := rat_mul_le_mul (r_n0 2) (r_n0 1) h1 (r_le_add_l hMr0)
    rwa [Rat.mul_one] at h2
  have h2eLe : ∀ c : Nat, OfNat.ofNat (α := Rat) (2 * c) * eta64 ≤
      OfNat.ofNat c * (n : Rat) * ((p : Rat) + 1) * (M_r + 1) * eta64 := fun c => by
    have h1 := r_mr h2le (r_mn (r_n0 c) r_eta_nn)
    rwa [show (2 : Rat) * (OfNat.ofNat c * eta64) = OfNat.ofNat (2 * c) * eta64 by
        change ((2 : Nat) : Rat) * ((c : Rat) * eta64) = ((2 * c : Nat) : Rat) * eta64
        rw [Rat.natCast_mul, Rat.mul_assoc],
      show (n : Rat) * ((p : Rat) + 1) * (M_r + 1) * (OfNat.ofNat c * eta64) =
        OfNat.ofNat c * (n : Rat) * ((p : Rat) + 1) * (M_r + 1) * eta64 by ac_rfl] at h1
  have h256le : 256 * eta64 ≤ 128 * (n : Rat) * ((p : Rat) + 1) * (M_r + 1) * eta64 := h2eLe 128
  have h4eLe : 4 * eta64 ≤ 2 * (n : Rat) * ((p : Rat) + 1) * (M_r + 1) * eta64 := h2eLe 2
  have hNormSqUb : ∀ (y b : BitVec 64),
      ratSq (f64ValRat y) ≤ (17 / 16) * f64ValRat b + 256 * eta64 →
      f64ValRat b ≤ (17 / 10) * (n : Rat) * ratSq M_r +
        22 * (n : Rat) * ((p : Rat) + 1) * (M_r + 1) * eta64 →
      ratSq (f64ValRat y) ≤ 2 * (n : Rat) * ratSq M_r +
        160 * (n : Rat) * ((p : Rat) + 1) * (M_r + 1) * eta64 := fun y b h1 h2 => by
    have h3 := r_tr h1 (r_add_le (r_ml h2 (r_qnn 17 16 rfl)) h256le)
    rw [Rat.mul_add, Rat.add_assoc, show (17 / 16 : Rat) * ((17 / 10) * (n : Rat) * ratSq M_r) =
        ((17 / 16) * (17 / 10)) * ((n : Rat) * ratSq M_r) by ac_rfl,
      show (17 / 16 : Rat) * (22 * (n : Rat) * ((p : Rat) + 1) * (M_r + 1) * eta64) +
        128 * (n : Rat) * ((p : Rat) + 1) * (M_r + 1) * eta64 =
        ((17 / 16) * 22 + 128) * ((n : Rat) * ((p : Rat) + 1) * (M_r + 1) * eta64) by
          rw [Rat.add_mul]; ac_rfl,
      r_qmul_n_q 17 16 22 187 8 rfl, r_qadd_n 187 8 128 1211 rfl] at h3
    rw [Rat.mul_assoc 2, show 160 * (n : Rat) * ((p : Rat) + 1) * (M_r + 1) * eta64 =
      160 * ((n : Rat) * ((p : Rat) + 1) * (M_r + 1) * eta64) by ac_rfl]
    exact r_tr h3 (r_add_le (r_mr (r_qmul_q_le_n 17 16 17 10 2 rfl) (r_mn r_nn (ratSq_nonneg _)))
      (r_mr (r_qle_n 1211 8 160 rfl) hnpMrE0))
  have hRsqUb := hNormSqUb rNormHi r2Base hRnormSq hr2BaseTot
  have hAsqUb := hNormSqUb aNormHi a2Hi hAnormSq ha2HiTot
  have herrLin : f64ValRat errNormHi ≤
      (11 / 4) * ((p : Rat) + 1) * u64 * f64ValRat aNormHi +
      8 * (p : Rat) * eta64 * f64ValRat sqrtNHi + 14 * eta64 := by
    have hca1 := r_round_hi_le (r_mr hcoeffUb haNormNN) hcaLe
    have hsn1 := r_round_hi_le
      (by rw [Rat.mul_comm (f64ValRat sqrtNHi)]; exact r_mr hetaUb hsqrtNNN) hsnLe
    have hsumCS : f64ValRat caNorm + f64ValRat snEta ≤
        (1 + 4 * u64) * ((5 / 2) * ((p : Rat) + 1) * u64 * f64ValRat aNormHi) +
        (1 + 4 * u64) * (7 * (p : Rat) * eta64 * f64ValRat sqrtNHi) + 8 * eta64 := by
      have h1 := r_add_le hca1 hsn1
      rwa [show (1 + 4 * u64) * ((5 / 2) * ((p : Rat) + 1) * u64 * f64ValRat aNormHi) + 4 * eta64 +
          ((1 + 4 * u64) * (7 * (p : Rat) * eta64 * f64ValRat sqrtNHi) + 4 * eta64) =
        (1 + 4 * u64) * ((5 / 2) * ((p : Rat) + 1) * u64 * f64ValRat aNormHi) +
          (1 + 4 * u64) * (7 * (p : Rat) * eta64 * f64ValRat sqrtNHi) + (4 + 4) * eta64 by
            rw [Rat.add_mul (4 : Rat) 4]; ac_rfl, r_nadd 4 4 8 rfl] at h1
    have h1 := r_round_hi_le hsumCS herrLe
    rw [Rat.mul_add (1 + 4 * u64), Rat.mul_add (1 + 4 * u64), Rat.add_assoc] at h1
    have hT1 : (1 + 4 * u64) * ((1 + 4 * u64) *
        ((5 / 2) * ((p : Rat) + 1) * u64 * f64ValRat aNormHi)) ≤
        (11 / 4) * ((p : Rat) + 1) * u64 * f64ValRat aNormHi := by
      rw [show (1 + 4 * u64) * ((1 + 4 * u64) *
          ((5 / 2) * ((p : Rat) + 1) * u64 * f64ValRat aNormHi)) =
        ((1 + 4 * u64) * (1 + 4 * u64) * (5 / 2)) * (((p : Rat) + 1) * u64 * f64ValRat aNormHi)
          by ac_rfl,
        show (11 / 4) * ((p : Rat) + 1) * u64 * f64ValRat aNormHi =
          (11 / 4) * (((p : Rat) + 1) * u64 * f64ValRat aNormHi) by ac_rfl]
      exact r_mr (r_tr (r_mr one_add_4u64_sq (r_qnn 5 2 rfl)) (r_qmul_q_le 129 128 5 2 11 4 rfl))
        (r_mn (r_mn hp1NN r_u64_nn) haNormNN)
    have hT2 : (1 + 4 * u64) * ((1 + 4 * u64) *
        (7 * (p : Rat) * eta64 * f64ValRat sqrtNHi)) ≤
        8 * (p : Rat) * eta64 * f64ValRat sqrtNHi := by
      rw [show (1 + 4 * u64) * ((1 + 4 * u64) * (7 * (p : Rat) * eta64 * f64ValRat sqrtNHi)) =
        ((1 + 4 * u64) * (1 + 4 * u64) * 7) * ((p : Rat) * eta64 * f64ValRat sqrtNHi) by ac_rfl,
        show 8 * (p : Rat) * eta64 * f64ValRat sqrtNHi =
          8 * ((p : Rat) * eta64 * f64ValRat sqrtNHi) by ac_rfl]
      exact r_mr (r_tr (r_mr one_add_4u64_sq r_nn) (r_qmul_n_le 129 128 7 8 rfl))
        (r_mn (r_mn r_nn r_eta_nn) hsqrtNNN)
    have hT3 : (1 + 4 * u64) * (8 * eta64) + 4 * eta64 ≤ 14 * eta64 := by
      have hA : (1 + 4 * u64) * (8 * eta64) ≤ 9 * eta64 := by
        rw [← Rat.mul_assoc]
        exact r_mr (r_tr (r_mr one_add_4u64_le_9_8 r_nn) (r_qmul_n_le 9 8 8 9 rfl)) r_eta_nn
      have hB := r_ar (c := 4 * eta64) hA
      rw [← Rat.add_mul, r_nadd 9 4 13 rfl] at hB
      exact r_tr hB (r_mr (r_nle 13 14 rfl) r_eta_nn)
    exact r_tr h1 (r_add_le (r_add_le hT1 hT2) hT3)
  obtain ⟨h2RErrUb, hErrSqUb⟩ := puFit_vec_cs_err_bounds hn1 hp1 hpM hMr0 hRsqUb hAsqUb hSqrtNSq
    hrNormNN herrNN herrLin
  have hcrossUb : f64ValRat crossHi ≤
      14 * (n : Rat) * ((p : Rat) + 1) * u64 * ratSq M_r +
      62 * (n : Rat) * ((p : Rat) + 1) * (M_r + 1) * eta64 := by
    have h1 : 2 * f64ValRat rErr ≤ (1 + 4 * u64) * (2 * (f64ValRat rNormHi * f64ValRat errNormHi)) +
        8 * eta64 := by
      have hA := r_ml (r_round_hi_le Rat.le_refl hrErrLe) (r_n0 2)
      rwa [Rat.mul_add, show 2 * ((1 + 4 * u64) * (f64ValRat rNormHi * f64ValRat errNormHi)) =
          (1 + 4 * u64) * (2 * (f64ValRat rNormHi * f64ValRat errNormHi)) by ac_rfl,
        ← Rat.mul_assoc 2 4, r_nmul 2 4 8 rfl] at hA
    have h2 := r_round_hi_le h1 hcrossLe
    rw [Rat.mul_add, ← Rat.mul_assoc (1 + 4 * u64), Rat.add_assoc] at h2
    have hA : (1 + 4 * u64) * (1 + 4 * u64) * (2 * (f64ValRat rNormHi * f64ValRat errNormHi)) ≤
        (129 / 128) * (12 * (n : Rat) * ((p : Rat) + 1) * u64 * ratSq M_r +
          55 * (n : Rat) * ((p : Rat) + 1) * (M_r + 1) * eta64) :=
      r_tr (r_mr one_add_4u64_sq (r_mn r_nn (r_mn hrNormNN herrNN)))
        (r_ml h2RErrUb (r_qnn 129 128 rfl))
    have hB : (1 + 4 * u64) * (8 * eta64) + 4 * eta64 ≤
        (13 / 2) * ((n : Rat) * ((p : Rat) + 1) * (M_r + 1) * eta64) := by
      have h8e : 8 * eta64 ≤ 4 * (n : Rat) * ((p : Rat) + 1) * (M_r + 1) * eta64 := h2eLe 4
      have hB1 : (1 + 4 * u64) * (8 * eta64) ≤
          (9 / 2) * ((n : Rat) * ((p : Rat) + 1) * (M_r + 1) * eta64) := by
        have h := r_tr (r_ml h8e one_add_4u64_nn)
          (r_mr one_add_4u64_le_9_8 (r_mn (r_mn (r_mn (r_mn r_nn r_nn) hp1NN) hMr1NN) r_eta_nn))
        rwa [show (9 / 8 : Rat) * (4 * (n : Rat) * ((p : Rat) + 1) * (M_r + 1) * eta64) =
          ((9 / 8) * 4) * ((n : Rat) * ((p : Rat) + 1) * (M_r + 1) * eta64) by ac_rfl,
          r_qmul_n_q 9 8 4 9 2 rfl] at h
      have hB2 := r_add_le hB1 (by
        rw [show 2 * (n : Rat) * ((p : Rat) + 1) * (M_r + 1) * eta64 =
          2 * ((n : Rat) * ((p : Rat) + 1) * (M_r + 1) * eta64) by ac_rfl] at h4eLe
        exact h4eLe)
      rwa [← Rat.add_mul, r_qadd_n 9 2 2 13 rfl] at hB2
    have h3 := r_tr h2 (r_add_le hA hB)
    rw [Rat.mul_add, Rat.add_assoc,
      show (129 / 128 : Rat) * (12 * (n : Rat) * ((p : Rat) + 1) * u64 * ratSq M_r) =
        ((129 / 128) * 12) * ((n : Rat) * ((p : Rat) + 1) * u64 * ratSq M_r) by ac_rfl,
      show (129 / 128 : Rat) * (55 * (n : Rat) * ((p : Rat) + 1) * (M_r + 1) * eta64) +
        (13 / 2) * ((n : Rat) * ((p : Rat) + 1) * (M_r + 1) * eta64) =
        ((129 / 128) * 55 + 13 / 2) * ((n : Rat) * ((p : Rat) + 1) * (M_r + 1) * eta64) by
          rw [Rat.add_mul]; ac_rfl,
      r_qmul_n_q 129 128 55 7095 128 rfl] at h3
    rw [show 14 * (n : Rat) * ((p : Rat) + 1) * u64 * ratSq M_r =
        14 * ((n : Rat) * ((p : Rat) + 1) * u64 * ratSq M_r) by ac_rfl,
      show 62 * (n : Rat) * ((p : Rat) + 1) * (M_r + 1) * eta64 =
        62 * ((n : Rat) * ((p : Rat) + 1) * (M_r + 1) * eta64) by ac_rfl]
    exact r_tr h3 (r_add_le (r_mr (r_qmul_n_le 129 128 12 14 rfl) hnpm0)
      (r_mr (r_qadd_q_le_n 7095 128 13 2 62 rfl) hnpMrE0))
  have herr2Ub : f64ValRat err2Hi ≤
      2 * (n : Rat) * ((p : Rat) + 1) * u64 * ratSq M_r +
      4 * (n : Rat) * ((p : Rat) + 1) * (M_r + 1) * eta64 := by
    have h1 := r_round_hi_le hErrSqUb herr2Le
    have h2 := r_tr h1 (r_add_le (r_mr one_add_4u64_le_2 (r_an hnpm0 hnpMrE0)) h4eLe)
    rwa [Rat.mul_add, Rat.add_assoc, show 2 * ((n : Rat) * ((p : Rat) + 1) * u64 * ratSq M_r) =
        2 * (n : Rat) * ((p : Rat) + 1) * u64 * ratSq M_r by ac_rfl,
      show 2 * ((n : Rat) * ((p : Rat) + 1) * (M_r + 1) * eta64) +
        2 * (n : Rat) * ((p : Rat) + 1) * (M_r + 1) * eta64 =
        (2 + 2) * ((n : Rat) * ((p : Rat) + 1) * (M_r + 1) * eta64) by rw [Rat.add_mul]; ac_rfl,
      r_nadd 2 2 4 rfl, show 4 * ((n : Rat) * ((p : Rat) + 1) * (M_r + 1) * eta64) =
        4 * (n : Rat) * ((p : Rat) + 1) * (M_r + 1) * eta64 by ac_rfl] at h2
  have hceUb : f64ValRat ceSum ≤
      18 * (n : Rat) * ((p : Rat) + 1) * u64 * ratSq M_r +
      70 * (n : Rat) * ((p : Rat) + 1) * (M_r + 1) * eta64 := by
    have hsum : f64ValRat crossHi + f64ValRat err2Hi ≤
        16 * ((n : Rat) * ((p : Rat) + 1) * u64 * ratSq M_r) +
        66 * ((n : Rat) * ((p : Rat) + 1) * (M_r + 1) * eta64) := by
      have h1 := r_add_le hcrossUb herr2Ub
      rwa [show 14 * (n : Rat) * ((p : Rat) + 1) * u64 * ratSq M_r +
          62 * (n : Rat) * ((p : Rat) + 1) * (M_r + 1) * eta64 +
          (2 * (n : Rat) * ((p : Rat) + 1) * u64 * ratSq M_r +
            4 * (n : Rat) * ((p : Rat) + 1) * (M_r + 1) * eta64) =
        (14 + 2) * ((n : Rat) * ((p : Rat) + 1) * u64 * ratSq M_r) +
          (62 + 4) * ((n : Rat) * ((p : Rat) + 1) * (M_r + 1) * eta64) by
            rw [Rat.add_mul, Rat.add_mul]; ac_rfl,
        r_nadd 14 2 16 rfl, r_nadd 62 4 66 rfl] at h1
    have h1 := r_round_hi_le hsum hceLe
    have h2 := r_tr h1 (r_add_le (r_mr one_add_4u64_le_257_256
      (r_an (r_mn r_nn hnpm0) (r_mn r_nn hnpMrE0))) h4eLe)
    rw [Rat.mul_add, Rat.add_assoc, ← Rat.mul_assoc (257 / 256),
      show (257 / 256 : Rat) * (66 * ((n : Rat) * ((p : Rat) + 1) * (M_r + 1) * eta64)) +
        2 * (n : Rat) * ((p : Rat) + 1) * (M_r + 1) * eta64 =
        ((257 / 256) * 66 + 2) * ((n : Rat) * ((p : Rat) + 1) * (M_r + 1) * eta64) by
          rw [Rat.add_mul]; ac_rfl,
      r_qmul_n_q 257 256 66 8481 128 rfl, r_qadd_n 8481 128 2 8737 rfl] at h2
    rw [show 18 * (n : Rat) * ((p : Rat) + 1) * u64 * ratSq M_r =
        18 * ((n : Rat) * ((p : Rat) + 1) * u64 * ratSq M_r) by ac_rfl,
      show 70 * (n : Rat) * ((p : Rat) + 1) * (M_r + 1) * eta64 =
        70 * ((n : Rat) * ((p : Rat) + 1) * (M_r + 1) * eta64) by ac_rfl]
    exact r_tr h2 (r_add_le (r_mr (r_qmul_n_le 257 256 16 18 rfl) hnpm0)
      (r_mr (r_qle_n 8737 128 70 rfl) hnpMrE0))
  have hFinalSum : f64ValRat r2Base + f64ValRat ceSum ≤ normSq res +
      (8 * (n : Rat) + 44 * ((p : Rat) + 1)) * (n : Rat) * u64 * ratSq M_r +
      92 * (n : Rat) * ((p : Rat) + 1) * (M_r + 1) * eta64 := by
    have h1 := r_add_le hr2BaseDiff hceUb
    rwa [show normSq res + (8 * (n : Rat) + 26 * ((p : Rat) + 1)) * (n : Rat) * u64 * ratSq M_r +
        22 * (n : Rat) * ((p : Rat) + 1) * (M_r + 1) * eta64 +
        (18 * (n : Rat) * ((p : Rat) + 1) * u64 * ratSq M_r +
          70 * (n : Rat) * ((p : Rat) + 1) * (M_r + 1) * eta64) =
      normSq res + (8 * (n : Rat) + (26 + 18) * ((p : Rat) + 1)) * (n : Rat) * u64 * ratSq M_r +
        (22 + 70) * ((n : Rat) * ((p : Rat) + 1) * (M_r + 1) * eta64) by
          rw [Rat.add_mul (8 * (n : Rat)) (26 * ((p : Rat) + 1)),
            Rat.add_mul (8 * (n : Rat) * (n : Rat)),
            Rat.add_mul (8 * (n : Rat) * (n : Rat) * u64),
            Rat.add_mul (26 : Rat) 18,
            Rat.add_mul (8 * (n : Rat)) ((26 * ((p : Rat) + 1) + 18 * ((p : Rat) + 1))),
            Rat.add_mul (8 * (n : Rat) * (n : Rat)),
            Rat.add_mul (8 * (n : Rat) * (n : Rat) * u64),
            Rat.add_mul (26 * ((p : Rat) + 1)),
            Rat.add_mul (26 * ((p : Rat) + 1) * (n : Rat)),
            Rat.add_mul (26 * ((p : Rat) + 1) * (n : Rat) * u64),
            Rat.add_mul (22 : Rat) 70]; ac_rfl,
      r_nadd 26 18 44 rfl, r_nadd 22 70 92 rfl,
      show 92 * ((n : Rat) * ((p : Rat) + 1) * (M_r + 1) * eta64) =
        92 * (n : Rat) * ((p : Rat) + 1) * (M_r + 1) * eta64 by ac_rfl] at h1
  have hFinal4u : 4 * u64 * (f64ValRat r2Base + f64ValRat ceSum) ≤
      8 * (n : Rat) * ((p : Rat) + 1) * u64 * ratSq M_r +
      2 * (n : Rat) * ((p : Rat) + 1) * (M_r + 1) * eta64 := by
    have hsumTot : f64ValRat r2Base + f64ValRat ceSum ≤
        2 * (n : Rat) * ratSq M_r + 92 * (n : Rat) * ((p : Rat) + 1) * (M_r + 1) * eta64 := by
      have h18s : 18 * (((p : Rat) + 1) * u64) ≤ 3 / 10 :=
        r_tr (r_ml hpu32 r_nn) (by
          rw [Rat.mul_comm 18 (1 / 4096)]; exact r_qmul_n_le_q 1 4096 18 3 10 rfl)
      have hce2 : f64ValRat ceSum ≤ (3 / 10) * ((n : Rat) * ratSq M_r) +
          70 * (n : Rat) * ((p : Rat) + 1) * (M_r + 1) * eta64 := by
        refine r_tr hceUb (r_ar ?_)
        rw [show 18 * (n : Rat) * ((p : Rat) + 1) * u64 * ratSq M_r =
          (18 * (((p : Rat) + 1) * u64)) * ((n : Rat) * ratSq M_r) by ac_rfl]
        exact r_mr h18s (r_mn r_nn (ratSq_nonneg _))
      have h1 := r_add_le hr2BaseTot hce2
      rwa [show (17 / 10) * (n : Rat) * ratSq M_r +
          22 * (n : Rat) * ((p : Rat) + 1) * (M_r + 1) * eta64 +
          ((3 / 10) * ((n : Rat) * ratSq M_r) +
            70 * (n : Rat) * ((p : Rat) + 1) * (M_r + 1) * eta64) =
        (17 / 10 + 3 / 10) * ((n : Rat) * ratSq M_r) +
          (22 + 70) * ((n : Rat) * ((p : Rat) + 1) * (M_r + 1) * eta64) by
            rw [Rat.add_mul (17 / 10 : Rat) (3 / 10), Rat.add_mul (22 : Rat) 70]; ac_rfl,
        r_qadd_q 17 10 3 10 20 10 rfl, r_qeq_n 20 10 2 rfl, r_nadd 22 70 92 rfl,
        ← Rat.mul_assoc 2, show 92 * ((n : Rat) * ((p : Rat) + 1) * (M_r + 1) * eta64) =
          92 * (n : Rat) * ((p : Rat) + 1) * (M_r + 1) * eta64 by ac_rfl] at h1
    have h1 := r_ml hsumTot (r_mn (r_n0 4) r_u64_nn)
    rw [Rat.mul_add (4 * u64) (2 * (n : Rat) * ratSq M_r)] at h1
    have hA : 4 * u64 * (2 * (n : Rat) * ratSq M_r) ≤
        8 * (n : Rat) * ((p : Rat) + 1) * u64 * ratSq M_r := by
      rw [show 4 * u64 * (2 * (n : Rat) * ratSq M_r) =
          (4 * 2) * ((n : Rat) * u64 * ratSq M_r) by ac_rfl, r_nmul 4 2 8 rfl,
        show 8 * (n : Rat) * ((p : Rat) + 1) * u64 * ratSq M_r =
          ((p : Rat) + 1) * (8 * ((n : Rat) * u64 * ratSq M_r)) by ac_rfl]
      exact r_le_scale (r_le_add_l r_nn) (r_mn r_nn (r_mn (r_mn r_nn r_u64_nn) (ratSq_nonneg _)))
    have hB : 4 * u64 * (92 * (n : Rat) * ((p : Rat) + 1) * (M_r + 1) * eta64) ≤
        2 * (n : Rat) * ((p : Rat) + 1) * (M_r + 1) * eta64 := by
      rw [show 4 * u64 * (92 * (n : Rat) * ((p : Rat) + 1) * (M_r + 1) * eta64) =
          (4 * u64 * 92) * ((n : Rat) * ((p : Rat) + 1) * (M_r + 1) * eta64) by ac_rfl,
        show 2 * (n : Rat) * ((p : Rat) + 1) * (M_r + 1) * eta64 =
          2 * ((n : Rat) * ((p : Rat) + 1) * (M_r + 1) * eta64) by ac_rfl]
      exact r_mr (r_tr (r_mr (r_u64_le_frac 4 2 1 256 rfl rfl rfl) r_nn)
        (r_qmul_n_le 1 256 92 2 rfl)) hnpMrE0
    exact r_tr h1 (r_add_le hA hB)
  have hAll := r_tr hr2FinLe (r_add3_le hFinalSum hFinal4u h4eLe)
  refine r_tr hAll ?_
  rw [show normSq res + (8 * (n : Rat) + 44 * ((p : Rat) + 1)) * (n : Rat) * u64 * ratSq M_r +
      92 * (n : Rat) * ((p : Rat) + 1) * (M_r + 1) * eta64 +
      (8 * (n : Rat) * ((p : Rat) + 1) * u64 * ratSq M_r +
        2 * (n : Rat) * ((p : Rat) + 1) * (M_r + 1) * eta64) +
      2 * (n : Rat) * ((p : Rat) + 1) * (M_r + 1) * eta64 =
    normSq res + (8 * ((n : Rat) * (n : Rat) * u64 * ratSq M_r) +
        (44 + 8) * ((n : Rat) * ((p : Rat) + 1) * u64 * ratSq M_r)) +
      ((92 + 2) + 2) * ((n : Rat) * ((p : Rat) + 1) * (M_r + 1) * eta64) by
        rw [Rat.add_mul (8 * (n : Rat)) (44 * ((p : Rat) + 1)),
          Rat.add_mul (8 * (n : Rat) * (n : Rat)),
          Rat.add_mul (8 * (n : Rat) * (n : Rat) * u64),
          Rat.add_mul (44 : Rat) 8, Rat.add_mul (92 + 2 : Rat) 2, Rat.add_mul (92 : Rat) 2]; ac_rfl,
    r_nadd 44 8 52 rfl, r_nadd 92 2 94 rfl, r_nadd 94 2 96 rfl,
    show (n : Rat) * (16 * (n : Rat) + 64 * ((p : Rat) + 1)) * u64 * ratSq M_r =
      16 * ((n : Rat) * (n : Rat) * u64 * ratSq M_r) +
      64 * ((n : Rat) * ((p : Rat) + 1) * u64 * ratSq M_r) by
        rw [Rat.mul_add (n : Rat), Rat.add_mul ((n : Rat) * (16 * (n : Rat))),
          Rat.add_mul ((n : Rat) * (16 * (n : Rat)) * u64)]; ac_rfl,
    show (n : Rat) * 96 * ((p : Rat) + 1) * (M_r + 1) * eta64 =
      96 * ((n : Rat) * ((p : Rat) + 1) * (M_r + 1) * eta64) by ac_rfl]
  exact r_ar (r_al (r_add_le
    (r_mr (r_nle 8 16 rfl) (r_mn (r_mn (r_mn r_nn r_nn) r_u64_nn) (ratSq_nonneg _)))
    (r_mr (r_nle 52 64 rfl) hnpm0)))

/-- Complete rounding & overflow chain for the `nnz > 0` Cauchy–Schwarz fit update in
`bwen_primal_upper`, proving `r2_hi ≤ normSq res + n * (16 * n + 64 * (p + 1)) * u64 * M_r^2 +
n * 96 * (p + 1) * (M_r + 1) * eta64` (matching `pu_reg_comp_wp` verbatim!). -/
public theorem puFit_vec_cs_chain {n p : Nat} {res : RVec n} {M_r : Rat}
    {r2Base a2Hi rNormHi aNormHi sqrtNHi coeffHi etaTermHi : BitVec 64}
    (hn1 : 1 ≤ n) (hnM : n ≤ bwenMaxDim) (hp1 : 1 ≤ p) (hpM : p ≤ bwenMaxDim)
    (hMr0 : 0 ≤ M_r) (_hMr421 : M_r ≤ pow2Z 421)
    (hr2BaseNN : 0 ≤ f64ValRat r2Base)
    (hr2BaseDiff : f64ValRat r2Base ≤ normSq res +
      (8 * (n : Rat) + 26 * ((p : Rat) + 1)) * (n : Rat) * u64 * ratSq M_r +
      22 * (n : Rat) * ((p : Rat) + 1) * (M_r + 1) * eta64)
    (hr2BaseTot : f64ValRat r2Base ≤ (17 / 10) * (n : Rat) * ratSq M_r +
      22 * (n : Rat) * ((p : Rat) + 1) * (M_r + 1) * eta64)
    (hr2Base890 : f64ValRat r2Base ≤ pow2Z 890)
    (ha2HiNN : 0 ≤ f64ValRat a2Hi)
    (ha2HiTot : f64ValRat a2Hi ≤ (17 / 10) * (n : Rat) * ratSq M_r +
      22 * (n : Rat) * ((p : Rat) + 1) * (M_r + 1) * eta64)
    (ha2Hi890 : f64ValRat a2Hi ≤ pow2Z 890)
    (hrNormNN : 0 ≤ f64ValRat rNormHi)
    (hrNormUb : ∀ B : Rat, 0 ≤ B → f64ValRat r2Base ≤ ratSq B →
      f64ValRat rNormHi ≤ (1 + 8 * u64) * B + 8 * eta64)
    (haNormNN : 0 ≤ f64ValRat aNormHi)
    (haNormUb : ∀ B : Rat, 0 ≤ B → f64ValRat a2Hi ≤ ratSq B →
      f64ValRat aNormHi ≤ (1 + 8 * u64) * B + 8 * eta64)
    (hsqrtNNN : 0 ≤ f64ValRat sqrtNHi)
    (hsqrtNUb : ∀ B : Rat, 0 ≤ B → (n : Rat) ≤ ratSq B →
      f64ValRat sqrtNHi ≤ (1 + 8 * u64) * B + 8 * eta64)
    (hcoeffNN : 0 ≤ f64ValRat coeffHi)
    (hcoeffUb : f64ValRat coeffHi ≤ (5 / 2) * ((p : Rat) + 1) * u64)
    (hetaNN : 0 ≤ f64ValRat etaTermHi)
    (hetaUb : f64ValRat etaTermHi ≤ 7 * (p : Rat) * eta64) :
    (f64ValRat coeffHi * f64ValRat aNormHi).abs ≤ pow2Z 950 ∧
    (f64ValRat sqrtNHi * f64ValRat etaTermHi).abs ≤ pow2Z 950 ∧
    ∀ caNorm : BitVec 64,
      f64ValRat coeffHi * f64ValRat aNormHi ≤ f64ValRat caNorm →
      f64ValRat caNorm ≤ f64ValRat coeffHi * f64ValRat aNormHi +
        4 * u64 * (f64ValRat coeffHi * f64ValRat aNormHi).abs + 4 * eta64 →
      ∀ snEta : BitVec 64,
        f64ValRat sqrtNHi * f64ValRat etaTermHi ≤ f64ValRat snEta →
        f64ValRat snEta ≤ f64ValRat sqrtNHi * f64ValRat etaTermHi +
          4 * u64 * (f64ValRat sqrtNHi * f64ValRat etaTermHi).abs + 4 * eta64 →
        (f64ValRat caNorm + f64ValRat snEta).abs ≤ pow2Z 950 ∧
        ∀ errNormHi : BitVec 64,
          f64ValRat caNorm + f64ValRat snEta ≤ f64ValRat errNormHi →
          f64ValRat errNormHi ≤ f64ValRat caNorm + f64ValRat snEta +
            4 * u64 * (f64ValRat caNorm + f64ValRat snEta).abs + 4 * eta64 →
          (f64ValRat rNormHi * f64ValRat errNormHi).abs ≤ pow2Z 950 ∧
          (f64ValRat errNormHi * f64ValRat errNormHi).abs ≤ pow2Z 950 ∧
          ∀ rErr : BitVec 64,
            f64ValRat rNormHi * f64ValRat errNormHi ≤ f64ValRat rErr →
            f64ValRat rErr ≤ f64ValRat rNormHi * f64ValRat errNormHi +
              4 * u64 * (f64ValRat rNormHi * f64ValRat errNormHi).abs + 4 * eta64 →
            (2 * f64ValRat rErr).abs ≤ pow2Z 950 ∧
            ∀ crossHi : BitVec 64,
              2 * f64ValRat rErr ≤ f64ValRat crossHi →
              f64ValRat crossHi ≤ 2 * f64ValRat rErr +
                4 * u64 * (2 * f64ValRat rErr).abs + 4 * eta64 →
              ∀ err2Hi : BitVec 64,
                f64ValRat errNormHi * f64ValRat errNormHi ≤ f64ValRat err2Hi →
                f64ValRat err2Hi ≤ f64ValRat errNormHi * f64ValRat errNormHi +
                  4 * u64 * (f64ValRat errNormHi * f64ValRat errNormHi).abs + 4 * eta64 →
                (f64ValRat crossHi + f64ValRat err2Hi).abs ≤ pow2Z 950 ∧
                ∀ ceSum : BitVec 64,
                  f64ValRat crossHi + f64ValRat err2Hi ≤ f64ValRat ceSum →
                  f64ValRat ceSum ≤ f64ValRat crossHi + f64ValRat err2Hi +
                    4 * u64 * (f64ValRat crossHi + f64ValRat err2Hi).abs + 4 * eta64 →
                  (f64ValRat r2Base + f64ValRat ceSum).abs ≤ pow2Z 950 ∧
                  ∀ r2Fin : BitVec 64,
                    f64ValRat r2Base + f64ValRat ceSum ≤ f64ValRat r2Fin →
                    f64ValRat r2Fin ≤ f64ValRat r2Base + f64ValRat ceSum +
                      4 * u64 * (f64ValRat r2Base + f64ValRat ceSum).abs + 4 * eta64 →
                    f64ValRat r2Fin ≤ normSq res +
                      (n : Rat) * (16 * (n : Rat) + 64 * ((p : Rat) + 1)) * u64 * ratSq M_r +
                      (n : Rat) * 96 * ((p : Rat) + 1) * (M_r + 1) * eta64 := by
  have hn1R : (1 : Rat) ≤ (n : Rat) := Rat.natCast_le_natCast.mpr hn1
  have hcoeffSmall : f64ValRat coeffHi ≤ (1 : Rat) / 256 := by
    rw [Rat.mul_assoc (5 / 2)] at hcoeffUb
    exact r_tr hcoeffUb (r_tr (r_ml (r_tr (r_dim1_u64 hpM) (p2_le_frac (-32) 12 1 1024 rfl rfl))
      (r_qnn 5 2 rfl)) (r_qmul_q_le 5 2 1 1024 1 256 rfl))
  have hetaSmall : f64ValRat etaTermHi ≤ (1 : Rat) / 256 := by
    rw [Rat.mul_assoc 7] at hetaUb
    exact r_tr hetaUb (r_tr (r_ml (r_dim_eta hpM) r_nn)
      (r_tr (p2_nat_mul_le 7 3 (-1055) (-1052) rfl rfl) (p2_le_frac (-1052) 12 1 256 rfl rfl)))
  have hRnormSq : ratSq (f64ValRat rNormHi) ≤ (17 / 16) * f64ValRat r2Base + 256 * eta64 :=
    puFit_sqrt_sq_ub hr2BaseNN hrNormNN hrNormUb
  have hAnormSq : ratSq (f64ValRat aNormHi) ≤ (17 / 16) * f64ValRat a2Hi + 256 * eta64 :=
    puFit_sqrt_sq_ub ha2HiNN haNormNN haNormUb
  have hSqrtNSq : ratSq (f64ValRat sqrtNHi) ≤ (3 / 2) * (n : Rat) := by
    have hn53 : n < 2 ^ 53 := Nat.lt_of_le_of_lt hnM (by decide : bwenMaxDim < 2 ^ 53)
    have hEq := (uitofp64_exact_lt_2_53 n hn53).2
    have h1 := puFit_sqrt_sq_ub (x := f64OfInt (n : Int)) (r := sqrtNHi)
      (by rw [hEq]; exact r_nn) hsqrtNNN (by rw [hEq]; exact hsqrtNUb)
    rw [hEq] at h1
    have h2 : 256 * eta64 ≤ (1 / 4) * (n : Rat) := by
      have := r_le_scale hn1R (r_qnn 1 4 rfl)
      rw [Rat.mul_comm] at this
      exact r_tr eta_256_le_4 this
    have h3 := r_tr h1 (r_al h2)
    rw [← Rat.add_mul] at h3
    exact r_tr h3 (r_mr (r_qadd_q_le 17 16 1 4 3 2 rfl) r_nn)
  have hSqrtTo447 : ∀ (y b : BitVec 64), 0 ≤ f64ValRat y →
      ratSq (f64ValRat y) ≤ (17 / 16) * f64ValRat b + 256 * eta64 →
      f64ValRat b ≤ pow2Z 890 → f64ValRat y ≤ pow2Z 447 := fun y b hy0 hsq hb => by
    refine puFit_sqrt_le_450 hy0 (r_tr hsq ?_)
    have hA : (17 / 16) * f64ValRat b ≤ pow2Z 891 :=
      r_tr (r_ml hb (r_qnn 17 16 rfl))
        (r_tr (r_mr (r_qle_n 17 16 2 rfl) (Rat.le_of_lt (pow2Z_pos 890)))
          (p2_nat_mul_le 2 1 890 891 rfl rfl))
    have hB : 256 * eta64 ≤ pow2Z 891 :=
      r_tr eta_256_le_4 (r_tr (r_qle_n 1 4 1 rfl) (p2_one_le rfl))
    exact p2_sum_le (k := 891) hA hB rfl rfl rfl
  have hrNorm447 := hSqrtTo447 rNormHi r2Base hrNormNN hRnormSq hr2Base890
  have haNorm447 := hSqrtTo447 aNormHi a2Hi haNormNN hAnormSq ha2Hi890
  have hsqrtN447 : f64ValRat sqrtNHi ≤ pow2Z 447 :=
    puFit_sqrt_le_450 hsqrtNNN (r_tr hSqrtNSq (r_tr (r_ml (r_dim20 hnM) (r_qnn 3 2 rfl))
      (r_tr (r_mr (r_qle_n 3 2 2 rfl) (Rat.le_of_lt (pow2Z_pos 20)))
        (p2_nat_mul_le 2 1 20 894 rfl rfl))))
  have hcaProd : f64ValRat coeffHi * f64ValRat aNormHi ≤ (1 / 256) * pow2Z 447 :=
    rat_mul_le_mul hcoeffNN haNormNN hcoeffSmall haNorm447
  have hsnProd : f64ValRat sqrtNHi * f64ValRat etaTermHi ≤ (1 / 256) * pow2Z 447 := by
    rw [Rat.mul_comm (1 / 256 : Rat)]
    exact rat_mul_le_mul hsqrtNNN hetaNN hsqrtN447 hetaSmall
  have hca950 : (f64ValRat coeffHi * f64ValRat aNormHi).abs ≤ pow2Z 950 := by
    rw [r_abs_nn (r_mn hcoeffNN haNormNN)]
    exact r_tr hcaProd (r_tr (r_scale_le (r_qle_n 1 256 1 rfl) (Rat.le_of_lt (pow2Z_pos 447)))
      (p2_le rfl))
  have hsn950 : (f64ValRat sqrtNHi * f64ValRat etaTermHi).abs ≤ pow2Z 950 := by
    rw [r_abs_nn (r_mn hsqrtNNN hetaNN)]
    exact r_tr hsnProd (r_tr (r_scale_le (r_qle_n 1 256 1 rfl) (Rat.le_of_lt (pow2Z_pos 447)))
      (p2_le rfl))
  refine ⟨hca950, hsn950, fun caNorm hcaGe hcaLe snEta hsnGe hsnLe => ?_⟩
  rw [r_abs_nn (r_mn hcoeffNN haNormNN)] at hcaLe
  rw [r_abs_nn (r_mn hsqrtNNN hetaNN)] at hsnLe
  have hcaNN : 0 ≤ f64ValRat caNorm := r_tr (r_mn hcoeffNN haNormNN) hcaGe
  have hsnNN : 0 ≤ f64ValRat snEta := r_tr (r_mn hsqrtNNN hetaNN) hsnGe
  have hca447 : f64ValRat caNorm ≤ pow2Z 447 := r_round_hi_p2_of_frac rfl hcaProd hcaLe
  have hsn447 : f64ValRat snEta ≤ pow2Z 447 := r_round_hi_p2_of_frac rfl hsnProd hsnLe
  have hcs448 : f64ValRat caNorm + f64ValRat snEta ≤ pow2Z 448 :=
    p2_sum1 447 hca447 hsn447 rfl rfl
  have herrArg950 : (f64ValRat caNorm + f64ValRat snEta).abs ≤ pow2Z 950 := by
    rw [r_abs_nn (r_an hcaNN hsnNN)]; exact r_tr hcs448 (p2_le rfl)
  refine ⟨herrArg950, fun errNormHi herrGe herrLe => ?_⟩
  rw [r_abs_nn (r_an hcaNN hsnNN)] at herrLe
  have herrNN : 0 ≤ f64ValRat errNormHi := r_tr (r_an hcaNN hsnNN) herrGe
  have herr449 : f64ValRat errNormHi ≤ pow2Z 449 := r_round_hi_p2 rfl rfl hcs448 herrLe
  have hrErrProd : f64ValRat rNormHi * f64ValRat errNormHi ≤ pow2Z 896 :=
    p2_mul_le hrNormNN herrNN hrNorm447 herr449 rfl
  have herr2Prod : f64ValRat errNormHi * f64ValRat errNormHi ≤ pow2Z 898 :=
    p2_mul_le herrNN herrNN herr449 herr449 rfl
  have hrErr950 : (f64ValRat rNormHi * f64ValRat errNormHi).abs ≤ pow2Z 950 := by
    rw [r_abs_nn (r_mn hrNormNN herrNN)]; exact r_tr hrErrProd (p2_le rfl)
  have herr2_950 : (f64ValRat errNormHi * f64ValRat errNormHi).abs ≤ pow2Z 950 := by
    rw [r_abs_nn (r_mn herrNN herrNN)]; exact r_tr herr2Prod (p2_le rfl)
  refine ⟨hrErr950, herr2_950, fun rErr hrErrGe hrErrLe => ?_⟩
  rw [r_abs_nn (r_mn hrNormNN herrNN)] at hrErrLe
  have hrErrNN : 0 ≤ f64ValRat rErr := r_tr (r_mn hrNormNN herrNN) hrErrGe
  have hrErr897 : f64ValRat rErr ≤ pow2Z 897 := r_round_hi_p2 rfl rfl hrErrProd hrErrLe
  have h2rErr898 : 2 * f64ValRat rErr ≤ pow2Z 898 :=
    r_tr (r_ml hrErr897 r_nn) (p2_nat_mul_le 2 1 897 898 rfl rfl)
  have h2rErr950 : (2 * f64ValRat rErr).abs ≤ pow2Z 950 := by
    rw [r_abs_nn (r_mn (r_n0 2) hrErrNN)]; exact r_tr h2rErr898 (p2_le rfl)
  refine ⟨h2rErr950, fun crossHi hcrossGe hcrossLe err2Hi herr2Ge herr2Le => ?_⟩
  rw [r_abs_nn (r_mn (r_n0 2) hrErrNN)] at hcrossLe
  rw [r_abs_nn (r_mn herrNN herrNN)] at herr2Le
  have hcrossNN : 0 ≤ f64ValRat crossHi := r_tr (r_mn r_nn hrErrNN) hcrossGe
  have herr2NN : 0 ≤ f64ValRat err2Hi := r_tr (r_mn herrNN herrNN) herr2Ge
  have hcross900 : f64ValRat crossHi ≤ pow2Z 900 := r_round_hi_p2 rfl rfl h2rErr898 hcrossLe
  have herr2_900 : f64ValRat err2Hi ≤ pow2Z 900 := r_round_hi_p2 rfl rfl herr2Prod herr2Le
  have hce901 : f64ValRat crossHi + f64ValRat err2Hi ≤ pow2Z 901 :=
    p2_sum1 900 hcross900 herr2_900 rfl rfl
  have hce950 : (f64ValRat crossHi + f64ValRat err2Hi).abs ≤ pow2Z 950 := by
    rw [r_abs_nn (r_an hcrossNN herr2NN)]; exact r_tr hce901 (p2_le rfl)
  refine ⟨hce950, fun ceSum hceGe hceLe => ?_⟩
  rw [r_abs_nn (r_an hcrossNN herr2NN)] at hceLe
  have hceNN : 0 ≤ f64ValRat ceSum := r_tr (r_an hcrossNN herr2NN) hceGe
  have hce902 : f64ValRat ceSum ≤ pow2Z 902 := r_round_hi_p2 rfl rfl hce901 hceLe
  have hfin950 : (f64ValRat r2Base + f64ValRat ceSum).abs ≤ pow2Z 950 := by
    rw [r_abs_nn (r_an hr2BaseNN hceNN)]
    exact p2_sum_le (k := 902) hr2Base890 hce902 rfl rfl rfl
  refine ⟨hfin950, fun r2Fin _ hr2FinLe => ?_⟩
  rw [r_abs_nn (r_an hr2BaseNN hceNN)] at hr2FinLe
  exact puFit_vec_cs_ub hn1 hp1 hpM hMr0 hr2BaseDiff hr2BaseTot hRnormSq hAnormSq ha2HiTot hSqrtNSq
    hrNormNN haNormNN hsqrtNNN hcoeffUb hetaUb hcaLe hsnLe herrNN herrLe hrErrLe hcrossLe
    herr2Le hceLe hr2FinLe

end LeanQbe.T.Examples.NumOpt.Proofs.DualGap.PrimalFitMath
