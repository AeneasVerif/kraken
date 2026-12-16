/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Flint.Ref.Real
public import LeanQbe.T.Examples.Flint.Proofs.RealAlgebra
public import LeanQbe.T.Examples.Flint.Proofs.RealGrind
public import LeanQbe.T.Examples.Flint.Proofs.RealTransBase
public import LeanQbe.T.Examples.Flint.Proofs.RealTransExp
import Init.Data.Rat.Lemmas
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Native.Std3Guard

/-!
# Elementary Analysis for `cAtanhHalf`, `cLog2`, `cLog`, & `cAtanh` (`Proofs/RealTransLog.lean`)

Zero-Mathlib (`<= std3`, `0` `sorry`) proofs of all logarithmic & inverse-hyperbolic laws:
* `rt_cAtanhHalf_ofRat_tail`: exact geometric tail bound on `[-1/2, 1/2]`
* `rt_pow_diff_quad_err`: shared quadratic power-series increment bound (reused by `cAtanHalf`)
* `rt_cExp_two_cAtanhHalf`: Euler telescoping proof of `cExp (2 * cAtanhHalf u) = (1 + u)/(1 - u)`
* `rt_cExp_cLog2`: odd/even doubling + Bernoulli proof of `cExp cLog2 = 2`
* `rt_cExp_cLog`: `0 < x → cExp (cLog x) = x`
* `rt_cLog_one`, `rt_cLog_two`, `rt_cLog_mul`, `rt_cLog_inv`, `rt_cLog_div`, `rt_cLog_cExp`,
  `rt_cLog_mono`, `rt_cLog_cSqrt`
* `rt_cAtanh_eq_half_cLog`, `rt_cAtanh_ofRat_half_eq`, `rt_cAtanh_neg`, `rt_cAtanh_lipschitz`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Flint.Proofs

open LeanQbe.T.Examples.Flint.Ref

/-! ## 0. Private Pure-Kernel `Rat` & `CReal` Micro-Kit -/

private local instance : Std.Associative (α := Rat) (· + ·) := ⟨Rat.add_assoc⟩
private local instance : Std.Commutative (α := Rat) (· + ·) := ⟨Rat.add_comm⟩
private local instance : Std.Associative (α := Rat) (· * ·) := ⟨Rat.mul_assoc⟩
private local instance : Std.Commutative (α := Rat) (· * ·) := ⟨Rat.mul_comm⟩
private local instance : Std.Associative (α := CReal) (· + ·) := ⟨CReal.add_assoc⟩
private local instance : Std.Commutative (α := CReal) (· + ·) := ⟨CReal.add_comm⟩
private local instance : Std.Associative (α := CReal) (· * ·) := ⟨CReal.mul_assoc⟩
private local instance : Std.Commutative (α := CReal) (· * ·) := ⟨CReal.mul_comm⟩

private theorem r_nat_pos {n : Nat} (h : Nat.ble 1 n = true) : (0 : Rat) < (n : Rat) :=
  Rat.natCast_pos.mpr (Nat.le_of_ble_eq_true h)
private theorem r_nat_ne {n : Nat} (h : Nat.ble 1 n = true) : (n : Rat) ≠ 0 :=
  Rat.ne_of_gt (r_nat_pos h)
private theorem r_inv_one : (1 : Rat)⁻¹ = 1 := by
  have h := Rat.mul_inv_cancel (1 : Rat) (r_nat_ne rfl); rwa [Rat.one_mul] at h
private theorem r_div_one (a : Rat) : a / 1 = a := by
  rw [Rat.div_def, r_inv_one, Rat.mul_one]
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
private theorem r_qpos (a b : Nat) (ha : Nat.ble 1 a = true) (hb : Nat.ble 1 b = true) :
    (0 : Rat) < OfNat.ofNat a / OfNat.ofNat b := by
  change (0 : Rat) < (a : Rat) / (b : Rat); rw [Rat.div_def]
  exact Rat.mul_pos (r_nat_pos ha) (Rat.inv_pos.mpr (r_nat_pos hb))
private theorem r_qnn (a b : Nat) (hb : Nat.ble 1 b = true) :
    (0 : Rat) ≤ OfNat.ofNat a / OfNat.ofNat b := by
  change (0 : Rat) ≤ (a : Rat) / (b : Rat); rw [Rat.div_def]
  exact Rat.mul_nonneg Rat.natCast_nonneg (Rat.le_of_lt (Rat.inv_pos.mpr (r_nat_pos hb)))
private theorem r_qle (a b c d : Nat) (hb : Nat.ble 1 b = true) (hd : Nat.ble 1 d = true)
    (h : Nat.ble (a * d) (c * b) = true) :
    OfNat.ofNat (α := Rat) a / OfNat.ofNat b ≤ OfNat.ofNat c / OfNat.ofNat d := by
  change (a : Rat) / (b : Rat) ≤ (c : Rat) / (d : Rat)
  have h1 : (a : Rat) * (d : Rat) ≤ (c : Rat) * (b : Rat) := by
    rw [← Rat.natCast_mul, ← Rat.natCast_mul]
    exact Rat.natCast_le_natCast.mpr (Nat.le_of_ble_eq_true h)
  have h2 := Rat.mul_le_mul_of_nonneg_right h1
    (Rat.mul_nonneg (Rat.le_of_lt (Rat.inv_pos.mpr (r_nat_pos hb)))
      (Rat.le_of_lt (Rat.inv_pos.mpr (r_nat_pos hd))))
  rw [Rat.div_def, Rat.div_def]
  rwa [show (a : Rat) * (d : Rat) * ((b : Rat)⁻¹ * (d : Rat)⁻¹) =
        (a : Rat) * (b : Rat)⁻¹ * ((d : Rat) * (d : Rat)⁻¹) by ac_rfl,
    Rat.mul_inv_cancel _ (r_nat_ne hd), Rat.mul_one,
    show (c : Rat) * (b : Rat) * ((b : Rat)⁻¹ * (d : Rat)⁻¹) =
        (c : Rat) * (d : Rat)⁻¹ * ((b : Rat) * (b : Rat)⁻¹) by ac_rfl,
    Rat.mul_inv_cancel _ (r_nat_ne hb), Rat.mul_one] at h2
private theorem r_qlt (a b c d : Nat) (hb : Nat.ble 1 b = true) (hd : Nat.ble 1 d = true)
    (h : Nat.ble (a * d + 1) (c * b) = true) :
    OfNat.ofNat (α := Rat) a / OfNat.ofNat b < OfNat.ofNat c / OfNat.ofNat d := by
  change (a : Rat) / (b : Rat) < (c : Rat) / (d : Rat)
  have h1 : (a : Rat) * (d : Rat) < (c : Rat) * (b : Rat) := by
    rw [← Rat.natCast_mul, ← Rat.natCast_mul]
    exact Rat.natCast_lt_natCast.mpr (Nat.le_of_ble_eq_true h)
  have h2 := Rat.mul_lt_mul_of_pos_right h1
    (Rat.mul_pos (Rat.inv_pos.mpr (r_nat_pos hb)) (Rat.inv_pos.mpr (r_nat_pos hd)))
  rw [Rat.div_def, Rat.div_def]
  rwa [show (a : Rat) * (d : Rat) * ((b : Rat)⁻¹ * (d : Rat)⁻¹) =
        (a : Rat) * (b : Rat)⁻¹ * ((d : Rat) * (d : Rat)⁻¹) by ac_rfl,
    Rat.mul_inv_cancel _ (r_nat_ne hd), Rat.mul_one,
    show (c : Rat) * (b : Rat) * ((b : Rat)⁻¹ * (d : Rat)⁻¹) =
        (c : Rat) * (d : Rat)⁻¹ * ((b : Rat) * (b : Rat)⁻¹) by ac_rfl,
    Rat.mul_inv_cancel _ (r_nat_ne hb), Rat.mul_one] at h2
private theorem r_qeq (a b c d : Nat) (hb : Nat.ble 1 b = true) (hd : Nat.ble 1 d = true)
    (h : (a * d == c * b) = true) :
    OfNat.ofNat (α := Rat) a / OfNat.ofNat b = OfNat.ofNat c / OfNat.ofNat d :=
  Rat.le_antisymm
    (r_qle a b c d hb hd (by rw [beq_iff_eq.mp h]; exact Nat.ble_eq.mpr (Nat.le_refl _)))
    (r_qle c d a b hd hb (by rw [beq_iff_eq.mp h]; exact Nat.ble_eq.mpr (Nat.le_refl _)))
private theorem r_qeq_n (a b c : Nat) (hb : Nat.ble 1 b = true) (h : (a == c * b) = true) :
    OfNat.ofNat (α := Rat) a / OfNat.ofNat b = OfNat.ofNat c := by
  have h1 := r_qeq a b c 1 hb rfl (by simpa [Nat.mul_one] using h)
  rwa [r_div_one] at h1
private theorem r_qmul (a b c d e f : Nat)
    (hb : Nat.ble 1 b = true) (hd : Nat.ble 1 d = true) (hf : Nat.ble 1 f = true)
    (h : (a * c * f == e * (b * d)) = true) :
    (OfNat.ofNat (α := Rat) a / OfNat.ofNat b) * (OfNat.ofNat c / OfNat.ofNat d) =
      OfNat.ofNat e / OfNat.ofNat f := by
  change (a : Rat) / (b : Rat) * ((c : Rat) / (d : Rat)) = (e : Rat) / (f : Rat)
  rw [Rat.div_def, Rat.div_def,
    show (a : Rat) * (b : Rat)⁻¹ * ((c : Rat) * (d : Rat)⁻¹) =
      ((a : Rat) * (c : Rat)) * ((d : Rat)⁻¹ * (b : Rat)⁻¹) by ac_rfl,
    ← Rat.inv_mul_rev, ← Rat.div_def, ← Rat.natCast_mul, ← Rat.natCast_mul]
  exact r_qeq (a * c) (b * d) e f (Nat.ble_eq.mpr (Nat.mul_pos (Nat.le_of_ble_eq_true hb)
    (Nat.le_of_ble_eq_true hd))) hf h
private theorem r_nmul_q (a c d e f : Nat)
    (hd : Nat.ble 1 d = true) (hf : Nat.ble 1 f = true) (h : (a * c * f == e * d) = true) :
    OfNat.ofNat (α := Rat) a * (OfNat.ofNat c / OfNat.ofNat d) = OfNat.ofNat e / OfNat.ofNat f := by
  have h1 := r_qmul a 1 c d e f rfl hd hf (by simpa [Nat.one_mul] using h)
  rwa [r_div_one] at h1
private theorem r_qmul_n (a b c d : Nat) (hb : Nat.ble 1 b = true) (h : (a * c == d * b) = true) :
    (OfNat.ofNat (α := Rat) a / OfNat.ofNat b) * OfNat.ofNat c = OfNat.ofNat d := by
  have h1 := r_qmul a b c 1 d 1 hb rfl rfl (by simpa [Nat.mul_one] using h)
  rwa [r_div_one, r_div_one] at h1
private theorem r_inv_div (a b : Nat) (ha : Nat.ble 1 a = true) (hb : Nat.ble 1 b = true) :
    (OfNat.ofNat (α := Rat) a / OfNat.ofNat b)⁻¹ = OfNat.ofNat b / OfNat.ofNat a := by
  change ((a : Rat) / (b : Rat))⁻¹ = (b : Rat) / (a : Rat)
  have h1 : (a : Rat) / (b : Rat) * ((b : Rat) / (a : Rat)) = 1 := by
    rw [Rat.div_def, Rat.div_def,
      show (a : Rat) * (b : Rat)⁻¹ * ((b : Rat) * (a : Rat)⁻¹) =
        ((a : Rat) * (a : Rat)⁻¹) * ((b : Rat)⁻¹ * (b : Rat)) by ac_rfl,
      Rat.mul_inv_cancel _ (r_nat_ne ha), Rat.inv_mul_cancel _ (r_nat_ne hb), Rat.mul_one]
  have h2 := congrArg (((a : Rat) / (b : Rat))⁻¹ * ·) h1
  have hne : (a : Rat) / (b : Rat) ≠ 0 := Rat.ne_of_gt (r_qpos a b ha hb)
  rw [← Rat.mul_assoc, Rat.inv_mul_cancel _ hne, Rat.one_mul, Rat.mul_one] at h2
  exact h2.symm
private theorem r_qadd (a b c d e f : Nat)
    (hb : Nat.ble 1 b = true) (hd : Nat.ble 1 d = true) (hf : Nat.ble 1 f = true)
    (h : ((a * d + c * b) * f == e * (b * d)) = true) :
    OfNat.ofNat (α := Rat) a / OfNat.ofNat b + OfNat.ofNat c / OfNat.ofNat d =
      OfNat.ofNat e / OfNat.ofNat f := by
  change (a : Rat) / (b : Rat) + (c : Rat) / (d : Rat) = (e : Rat) / (f : Rat)
  have hbd : Nat.ble 1 (b * d) = true :=
    Nat.ble_eq.mpr (Nat.mul_pos (Nat.le_of_ble_eq_true hb) (Nat.le_of_ble_eq_true hd))
  have ha : (a : Rat) / (b : Rat) = ((a * d : Nat) : Rat) / ((b * d : Nat) : Rat) :=
    r_qeq a b (a * d) (b * d) hb hbd
      (beq_iff_eq.mpr (by rw [Nat.mul_comm b d, ← Nat.mul_assoc]))
  have hc : (c : Rat) / (d : Rat) = ((c * b : Nat) : Rat) / ((b * d : Nat) : Rat) :=
    r_qeq c d (c * b) (b * d) hd hbd
      (beq_iff_eq.mpr (by rw [← Nat.mul_assoc]))
  rw [ha, hc, Rat.div_def, Rat.div_def, ← Rat.add_mul, ← Rat.natCast_add, ← Rat.div_def]
  exact r_qeq (a * d + c * b) (b * d) e f hbd hf h
private theorem r_nsub_q (c a b e : Nat) (hb : Nat.ble 1 b = true) (h : (e + a == c * b) = true) :
    OfNat.ofNat (α := Rat) c - OfNat.ofNat a / OfNat.ofNat b = OfNat.ofNat e / OfNat.ofNat b := by
  have h1 : OfNat.ofNat (α := Rat) c =
      OfNat.ofNat e / OfNat.ofNat b + OfNat.ofNat a / OfNat.ofNat b := by
    change (c : Rat) = (e : Rat) / (b : Rat) + (a : Rat) / (b : Rat)
    rw [Rat.div_def, Rat.div_def, ← Rat.add_mul, ← Rat.natCast_add, ← Rat.div_def]
    exact (r_qeq_n (e + a) b c hb h).symm
  rw [h1, Rat.sub_eq_add_neg, Rat.add_assoc, Rat.add_neg_cancel, Rat.add_zero]

private theorem r_sub_mul (a b c : Rat) : (a - b) * c = a * c - b * c := by
  rw [Rat.sub_eq_add_neg, Rat.add_mul, Rat.neg_mul, ← Rat.sub_eq_add_neg]
private theorem r_mul_sub (a b c : Rat) : a * (b - c) = a * b - a * c := by
  rw [Rat.sub_eq_add_neg, Rat.mul_add, Rat.mul_neg, ← Rat.sub_eq_add_neg]
private theorem r_sub_zero (a : Rat) : a - 0 = a := by
  rw [Rat.sub_eq_add_neg, Rat.neg_zero, Rat.add_zero]
private theorem r_sub_nn {a b : Rat} (h : a ≤ b) : 0 ≤ b - a := by
  have h1 := Rat.add_le_add_right (c := -a).mpr h
  rwa [Rat.add_neg_cancel, ← Rat.sub_eq_add_neg] at h1
private theorem r_sub_pos {a b : Rat} (h : a < b) : 0 < b - a := by
  have h1 := Rat.add_lt_add_right (c := -a).mpr h
  rwa [Rat.add_neg_cancel, ← Rat.sub_eq_add_neg] at h1
private theorem r_sq_nn (a : Rat) : 0 ≤ a * a := by
  rcases @Rat.le_total 0 a with h | h
  · exact Rat.mul_nonneg h h
  · have h1 : 0 ≤ -a := by have := Rat.neg_le_neg h; rwa [Rat.neg_zero] at this
    have h2 := Rat.mul_nonneg h1 h1
    rwa [Rat.neg_mul, Rat.mul_neg, Rat.neg_neg] at h2
private theorem r_sq_le_of_abs {a B : Rat} (hB : 0 ≤ B) (h : a.abs ≤ B) : a * a ≤ B * B := by
  have h1 := Rat.mul_le_mul_of_nonneg_left h (Rat.abs_nonneg (x := a))
  have h2 := Rat.mul_le_mul_of_nonneg_right h hB
  rw [← rt_rat_abs_mul, Rat.abs_of_nonneg (r_sq_nn a)] at h1
  exact Rat.le_trans h1 h2
private theorem r_lt_of_le_of_lt {a b c : Rat} (h1 : a ≤ b) (h2 : b < c) : a < c :=
  Rat.lt_of_le_of_ne (Rat.le_trans h1 (Rat.le_of_lt h2)) fun heq =>
    Rat.not_le.mpr h2 (heq ▸ h1)
private theorem r_lt_of_lt_of_le {a b c : Rat} (h1 : a < b) (h2 : b ≤ c) : a < c :=
  Rat.lt_of_le_of_ne (Rat.le_trans (Rat.le_of_lt h1) h2) fun heq =>
    Rat.not_le.mpr h1 (heq ▸ h2)
private theorem r_add_le {a b c d : Rat} (h1 : a ≤ b) (h2 : c ≤ d) : a + c ≤ b + d :=
  Rat.le_trans (Rat.add_le_add_right.mpr h1) (Rat.add_le_add_left.mpr h2)
private theorem r_sub_le_sub {a b c d : Rat} (h1 : a ≤ b) (h2 : c ≤ d) : a - d ≤ b - c := by
  rw [Rat.sub_eq_add_neg, Rat.sub_eq_add_neg]; exact r_add_le h1 (Rat.neg_le_neg h2)
private theorem r_sub_le_self {a b : Rat} (hb : 0 ≤ b) : a - b ≤ a := by
  have h := Rat.add_le_add_left (a := -b) (b := 0) (c := a) |>.mpr
    (by have := Rat.neg_le_neg hb; rwa [Rat.neg_zero] at this)
  rwa [Rat.add_zero, ← Rat.sub_eq_add_neg] at h
private theorem r_self_le_add {a b : Rat} (hb : 0 ≤ b) : a ≤ a + b := by
  have h := Rat.add_le_add_left (a := 0) (b := b) (c := a) |>.mpr hb
  rwa [Rat.add_zero] at h
private theorem r_mul_le_mul {a b c d : Rat} (h1 : a ≤ b) (h2 : c ≤ d) (ha : 0 ≤ a) (hd : 0 ≤ d) :
    a * c ≤ b * d :=
  Rat.le_trans (Rat.mul_le_mul_of_nonneg_left h2 ha) (Rat.mul_le_mul_of_nonneg_right h1 hd)
private theorem r_geom_eq (r : Rat) (h : 1 - r ≠ 0) (d : Nat) :
    ratSum (fun i => r ^ i) d = (1 - r ^ d) / (1 - r) := by
  have hg := congrArg ((1 - r)⁻¹ * ·) (rt_ratSum_geom r d)
  rw [← Rat.mul_assoc, Rat.inv_mul_cancel _ h, Rat.one_mul, Rat.mul_comm, ← Rat.div_def] at hg
  exact hg
private theorem r_ratSum_const (c : Rat) (m : Nat) : ratSum (fun _ => c) m = (m : Rat) * c := by
  induction m with
  | zero =>
    change (0 : Rat) = (0 : Rat) * c; rw [Rat.zero_mul]
  | succ t ih =>
    rw [ratSum, ih, Rat.natCast_add, show ((1 : Nat) : Rat) = 1 from rfl, Rat.add_mul, Rat.one_mul]
private theorem r_two_mul (x : Rat) : 2 * x = x + x := by
  rw [← r_nadd 1 1 2 rfl, Rat.add_mul, Rat.one_mul]
private theorem r_neg_le_of_nonneg {a b : Rat} (ha : 0 ≤ a) (hb : 0 ≤ b) : -b ≤ a := by
  have h := Rat.neg_le_neg hb; rw [Rat.neg_zero] at h; exact Rat.le_trans h ha
private theorem r_half_pos : (0 : Rat) < 1 / 2 := r_qpos 1 2 rfl rfl
private theorem r_half_nn : (0 : Rat) ≤ 1 / 2 := r_qnn 1 2 rfl
private theorem r_half_sq : (1 / 2 : Rat) * (1 / 2) = 1 / 4 := r_qmul 1 2 1 2 1 4 rfl rfl rfl rfl
private theorem r_half_lt1 : (1 / 2 : Rat) < 1 := by
  have h := r_qlt 1 2 1 1 rfl rfl rfl; rwa [r_div_one] at h
private theorem r_quarter_lt1 : (1 / 4 : Rat) < 1 := by
  have h := r_qlt 1 4 1 1 rfl rfl rfl; rwa [r_div_one] at h
private theorem r_quarter_le_half : (1 / 4 : Rat) ≤ 1 / 2 := r_qle 1 4 1 2 rfl rfl rfl
private theorem r_one_sub_half : (1 : Rat) - 1 / 2 = 1 / 2 := r_nsub_q 1 1 2 1 rfl rfl
private theorem r_one_sub_quarter : (1 : Rat) - 1 / 4 = 3 / 4 := r_nsub_q 1 1 4 3 rfl rfl
private theorem r_half_mul_two : (1 / 2 : Rat) * 2 = 1 := r_qmul_n 1 2 2 1 rfl rfl
private theorem r_two_mul_half : (2 : Rat) * (1 / 2) = 1 := by
  rw [Rat.mul_comm]; exact r_half_mul_two
private theorem r_neg_half_le_zero : -(1 / 2 : Rat) ≤ 0 := by
  have h := Rat.neg_le_neg r_half_nn; rwa [Rat.neg_zero] at h
private theorem r_one_add_half : (1 : Rat) + 1 / 2 = 3 / 2 := by
  have h := r_qadd 1 1 1 2 3 2 rfl rfl rfl rfl; rwa [r_div_one] at h
private theorem r_one_add_neg_half : (1 : Rat) + -(1 / 2 : Rat) = 1 / 2 := by
  rw [← Rat.sub_eq_add_neg, r_one_sub_half]
private theorem r_one_sub_neg_half : (1 : Rat) - -(1 / 2 : Rat) = 3 / 2 := by
  rw [Rat.sub_eq_add_neg, Rat.neg_neg, r_one_add_half]
private theorem r_half_sub_one : (1 / 2 : Rat) - 1 = -(1 / 2) := by
  rw [← Rat.neg_sub, r_one_sub_half]

private theorem cr_neg_sub (a b : CReal) : -(a - b) = b - a := by
  rw [CReal.sub_eq_add_neg, CReal.neg_add, CReal.neg_neg, CReal.add_comm, ← CReal.sub_eq_add_neg]
private theorem cr_add_le {a b c d : CReal} (h1 : a ≤ b) (h2 : c ≤ d) : a + c ≤ b + d :=
  CReal.le_trans (CReal.add_le_add_right c h1) (CReal.add_le_add_left b h2)
private theorem cr_sub_le_sub {a b c d : CReal} (h1 : a ≤ b) (h2 : c ≤ d) : a - d ≤ b - c := by
  rw [CReal.sub_eq_add_neg, CReal.sub_eq_add_neg]; exact cr_add_le h1 (CReal.neg_le_neg h2)
private theorem cr_neg_le_of_nonneg {a b : CReal} (ha : 0 ≤ a) (hb : 0 ≤ b) : -b ≤ a := by
  have h := CReal.neg_le_neg hb; rw [CReal.neg_zero] at h; exact CReal.le_trans h ha
private theorem cr_le_add_of_sub_le {a b c : CReal} (h : a - b ≤ c) : a ≤ b + c := by
  have h1 := CReal.add_le_add_left b h
  rwa [CReal.sub_eq_add_neg, CReal.add_comm a (-b), ← CReal.add_assoc, CReal.add_neg_cancel,
    CReal.zero_add] at h1
private theorem cr_le_add_of_neg_le_sub {a b c : CReal} (h : -c ≤ a - b) : b ≤ a + c := by
  have h1 := CReal.neg_le_neg h
  rw [CReal.neg_neg, cr_neg_sub] at h1
  exact cr_le_add_of_sub_le h1
private theorem cr_le_of_ofRat_sub_le {a b : CReal} {c : Rat}
    (h : CReal.ofRat (-c) ≤ a - b) : b ≤ a + CReal.ofRat c :=
  cr_le_add_of_neg_le_sub (by rwa [← CReal.ofRat_neg])
private theorem cr_lt_of_le_of_lt {a b c : CReal} (h1 : a ≤ b) (h2 : b < c) : a < c :=
  ⟨CReal.le_trans h1 h2.1, fun heq => h2.2 (CReal.le_antisymm h2.1 (heq ▸ h1))⟩
private theorem cr_lt_of_lt_of_le {a b c : CReal} (h1 : a < b) (h2 : b ≤ c) : a < c :=
  ⟨CReal.le_trans h1.1 h2, fun heq => h1.2 (CReal.le_antisymm h1.1 (heq ▸ h2))⟩
private theorem cr_sub_pos {a b : CReal} (h : a < b) : (0 : CReal) < b - a :=
  ⟨CReal.sub_nonneg_iff.mpr h.1, fun h0 => h.2 (CReal.sub_eq_zero_iff.mp h0.symm).symm⟩
private theorem cr_neg_lt_neg {a b : CReal} (h : a < b) : -b < -a :=
  ⟨CReal.neg_le_neg h.1, fun heq => h.2 (Eq.symm (by
    have h1 := congrArg Neg.neg heq; rwa [CReal.neg_neg, CReal.neg_neg] at h1))⟩
private theorem cr_add_lt_add_right {a b : CReal} (c : CReal) (h : a < b) : a + c < b + c :=
  ⟨CReal.add_le_add_right c h.1, fun heq => h.2 (by
    have h1 := congrArg (· + -c) heq
    rwa [CReal.add_assoc, CReal.add_neg_cancel, CReal.add_zero,
      CReal.add_assoc, CReal.add_neg_cancel, CReal.add_zero] at h1)⟩
private theorem cr_add_lt_add_left {a b : CReal} (c : CReal) (h : a < b) : c + a < c + b := by
  rw [CReal.add_comm c a, CReal.add_comm c b]; exact cr_add_lt_add_right c h
private theorem cr_two_mul (x : CReal) : CReal.ofRat 2 * x = x + x := by
  rw [← r_nadd 1 1 2 rfl, CReal.ofRat_add, CReal.ofRat_one, CReal.add_mul, CReal.one_mul]
private theorem cr_two_mul_half (x : CReal) : CReal.ofRat 2 * (CReal.ofRat (1 / 2) * x) = x := by
  rw [← CReal.mul_assoc, ← CReal.ofRat_mul, Rat.mul_comm, r_qmul_n 1 2 2 1 rfl rfl,
    CReal.ofRat_one, CReal.one_mul]
private theorem cr_half_mul_two (x : CReal) : CReal.ofRat (1 / 2) * (CReal.ofRat 2 * x) = x := by
  rw [← CReal.mul_assoc, ← CReal.ofRat_mul, r_qmul_n 1 2 2 1 rfl rfl,
    CReal.ofRat_one, CReal.one_mul]
private theorem cr_sub_add_cancel (a b : CReal) : a - b + b = a := by
  rw [CReal.sub_eq_add_neg, CReal.add_assoc, CReal.neg_add_cancel, CReal.add_zero]
private theorem cr_ofRat_two_pos : (0 : CReal) < CReal.ofRat 2 :=
  (CReal.ofRat_lt_iff 0 2).mpr (r_nlt 0 2 rfl)
private theorem cr_ofRat_half_pos : (0 : CReal) < CReal.ofRat (1 / 2) :=
  (CReal.ofRat_lt_iff 0 (1 / 2)).mpr (r_qpos 1 2 rfl rfl)
private theorem cr_sym_add3 {x1 x2 x3 B1 B2 B3 B : CReal}
    (h1 : -B1 ≤ x1 ∧ x1 ≤ B1) (h2 : -B2 ≤ x2 ∧ x2 ≤ B2) (h3 : -B3 ≤ x3 ∧ x3 ≤ B3)
    (hB : B1 + B2 + B3 ≤ B) : -B ≤ x1 + x2 + x3 ∧ x1 + x2 + x3 ≤ B :=
  ⟨CReal.le_trans (CReal.neg_le_neg hB) (by
      rw [CReal.neg_add, CReal.neg_add]; exact cr_add_le (cr_add_le h1.1 h2.1) h3.1),
   CReal.le_trans (cr_add_le (cr_add_le h1.2 h2.2) h3.2) hB⟩
private theorem nat_two_mul_succ (r : Nat) : 2 * (r + 1) = (2 * r + 1) + 1 := by
  rw [Nat.mul_add, Nat.mul_one, Nat.add_assoc]
private theorem nat_two_mul_add_one_pos (k : Nat) : 0 < 2 * k + 1 := Nat.succ_pos (2 * k)

/-! ## 1. `cAtanhHalf` Tail, Zero, Negation, & Shared Quadratic Power-Series Increment -/

public theorem rt_cAtanhHalf_ofRat_tail (hR : RealRefSpec) {m : Rat} (hm : m.abs ≤ 1 / 2)
    {k : Nat} (hk : 1 ≤ k) :
    let tail := m.abs * ((m * m) ^ k / (1 - m * m)) / ((2 * k + 1 : Nat) : Rat)
    CReal.ofRat (rtAtanhSum m k - tail) ≤ cAtanhHalf (CReal.ofRat m) ∧
    cAtanhHalf (CReal.ofRat m) ≤ CReal.ofRat (rtAtanhSum m k + tail) := by
  have _ := hk
  dsimp only
  have happrox := hR.cAtanhHalf_ofRat_approx hm
  apply rt_inBall_of_ratSum_tail (by decide : (0 : Rat) ≤ 2) happrox (N := k)
  intro M hMk
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hMk
  have hshift : ratSum (fun j => m ^ (2 * j + 1) / ((2 * j + 1 : Nat) : Rat)) (k + d) -
      ratSum (fun j => m ^ (2 * j + 1) / ((2 * j + 1 : Nat) : Rat)) k =
      ratSum (fun i => m ^ (2 * (k + i) + 1) / ((2 * (k + i) + 1 : Nat) : Rat)) d := by
    clear hMk; induction d with
    | zero => rw [Nat.add_zero, Rat.sub_self]; rfl
    | succ r ih =>
      rw [Nat.add_succ, ratSum, ratSum, ← ih, Rat.sub_eq_add_neg, Rat.sub_eq_add_neg]
      ac_rfl
  change (ratSum (fun j => m ^ (2 * j + 1) / ((2 * j + 1 : Nat) : Rat)) (k + d) -
    ratSum (fun j => m ^ (2 * j + 1) / ((2 * j + 1 : Nat) : Rat)) k).abs ≤ _
  rw [hshift]
  have hm2_nn : 0 ≤ m * m := r_sq_nn m
  have hm2_le : m * m ≤ 1 / 4 := by
    have h := r_sq_le_of_abs r_half_nn hm
    rwa [r_half_sq] at h
  have hm2_lt1 : m * m < 1 := r_lt_of_le_of_lt hm2_le r_quarter_lt1
  have hpow_even : ∀ n : Nat, m.abs ^ (2 * n) = (m * m) ^ n := fun n => by
    induction n with
    | zero => rw [Nat.mul_zero, Rat.pow_zero, Rat.pow_zero]
    | succ r ih =>
      rw [nat_two_mul_succ r, Rat.pow_succ, Rat.pow_succ, ih,
        Rat.pow_succ, Rat.mul_assoc, ← rt_rat_abs_mul, Rat.abs_of_nonneg hm2_nn]
  have hkpos : (0 : Rat) < ((2 * k + 1 : Nat) : Rat) :=
    Rat.natCast_pos.mpr (nat_two_mul_add_one_pos k)
  have habs := rt_ratSum_abs_le (fun i => m ^ (2 * (k + i) + 1) / ((2 * (k + i) + 1 : Nat) : Rat))
    (fun i => (m.abs * (m * m) ^ k / ((2 * k + 1 : Nat) : Rat)) * (m * m) ^ i) d fun i _ => by
      have hipos : (0 : Rat) < ((2 * (k + i) + 1 : Nat) : Rat) :=
        Rat.natCast_pos.mpr (nat_two_mul_add_one_pos (k + i))
      rw [rt_rat_abs_div_pos hipos, rt_rat_abs_pow, Rat.pow_succ, hpow_even, rt_rat_pow_add]
      have hden : ((2 * k + 1 : Nat) : Rat) ≤ ((2 * (k + i) + 1 : Nat) : Rat) :=
        Rat.natCast_le_natCast.mpr
          (Nat.add_le_add_right (Nat.mul_le_mul_left 2 (Nat.le_add_right k i)) 1)
      have h1 := rt_rat_div_le_div_left
        (a := (m * m) ^ k * (m * m) ^ i * m.abs)
        (Rat.mul_nonneg (Rat.mul_nonneg (Rat.pow_nonneg hm2_nn) (Rat.pow_nonneg hm2_nn))
          Rat.abs_nonneg) hkpos hden
      rw [Rat.div_def, Rat.div_def] at h1 ⊢
      rwa [show (m * m) ^ k * (m * m) ^ i * m.abs * ((2 * k + 1 : Nat) : Rat)⁻¹ =
          m.abs * (m * m) ^ k * ((2 * k + 1 : Nat) : Rat)⁻¹ * (m * m) ^ i by ac_rfl] at h1
  rw [rt_ratSum_scale] at habs
  have hgeom : ratSum (fun i => (m * m) ^ i) d ≤ 1 / (1 - m * m) := by
    have hpos : 0 < 1 - m * m := r_sub_pos hm2_lt1
    have h1 := r_geom_eq (m * m) (Rat.ne_of_gt hpos) d
    rw [h1]
    exact rt_rat_div_le_div_right (r_sub_le_self (Rat.pow_nonneg hm2_nn)) (Rat.le_of_lt hpos)
  have hbase_nn : 0 ≤ m.abs * (m * m) ^ k / ((2 * k + 1 : Nat) : Rat) := by
    rw [Rat.div_def]
    exact Rat.mul_nonneg (Rat.mul_nonneg Rat.abs_nonneg (Rat.pow_nonneg hm2_nn))
      (Rat.le_of_lt (Rat.inv_pos.mpr hkpos))
  have hmul := Rat.mul_le_mul_of_nonneg_left hgeom hbase_nn
  have hfin : m.abs * (m * m) ^ k / ((2 * k + 1 : Nat) : Rat) * (1 / (1 - m * m)) =
      m.abs * ((m * m) ^ k / (1 - m * m)) / ((2 * k + 1 : Nat) : Rat) := by
    rw [Rat.div_def, Rat.div_def, Rat.div_def, Rat.div_def, Rat.one_mul]; ac_rfl
  rw [hfin] at hmul; exact Rat.le_trans habs hmul

public theorem rt_cAtanhHalf_zero (hR : RealRefSpec) : cAtanhHalf 0 = 0 := by
  have ht := rt_cAtanhHalf_ofRat_tail hR (m := 0) (by rw [Rat.abs_zero]; exact r_half_nn)
    (k := 1) (Nat.le_refl 1)
  dsimp only at ht
  have hs : rtAtanhSum 0 1 = 0 := by
    change (0 : Rat) + (0 : Rat) ^ 1 / ((1 : Nat) : Rat) = 0
    rw [Rat.pow_one, show ((1 : Nat) : Rat) = 1 from rfl, r_div_one, Rat.zero_add]
  rw [hs, Rat.abs_zero] at ht
  have htail0 : (0 : Rat) * ((0 * 0) ^ 1 / (1 - 0 * 0)) / ((2 * 1 + 1 : Nat) : Rat) = 0 := by
    rw [Rat.zero_mul, Rat.div_def, Rat.zero_mul]
  rw [htail0, r_sub_zero, Rat.add_zero] at ht
  exact CReal.le_antisymm ht.2 ht.1

private theorem rt_rat_pow_sub_eq_sum (a b : Rat) (n : Nat) :
    b ^ (n + 1) - a ^ (n + 1) = (b - a) * ratSum (fun j => b ^ j * a ^ (n - j)) (n + 1) := by
  induction n with
  | zero =>
    simp only [Nat.zero_add, Rat.pow_one, Nat.sub_zero, ratSum, Rat.pow_zero, Rat.mul_one,
      Rat.zero_add]
  | succ k ih =>
    have hsplit : b ^ (k + 2) - a ^ (k + 2) =
        a * (b ^ (k + 1) - a ^ (k + 1)) + (b - a) * b ^ (k + 1) := by
      rw [Rat.pow_succ b (k + 1), Rat.pow_succ a (k + 1), r_mul_sub, r_sub_mul,
        Rat.sub_eq_add_neg, Rat.sub_eq_add_neg, Rat.sub_eq_add_neg,
        Rat.mul_comm (a ^ (k + 1)) a, Rat.mul_comm (b ^ (k + 1)) b,
        show a * b ^ (k + 1) + -(a * a ^ (k + 1)) + (b * b ^ (k + 1) + -(a * b ^ (k + 1))) =
          b * b ^ (k + 1) + -(a * a ^ (k + 1)) + (a * b ^ (k + 1) + -(a * b ^ (k + 1))) by ac_rfl,
        Rat.add_neg_cancel, Rat.add_zero]
    rw [hsplit, ih]
    have hsum : ratSum (fun j => b ^ j * a ^ (k + 1 - j)) (k + 2) =
        a * ratSum (fun j => b ^ j * a ^ (k - j)) (k + 1) + b ^ (k + 1) := by
      rw [ratSum, Nat.sub_self, Rat.pow_zero, Rat.mul_one, ← rt_ratSum_scale]
      congr 1; apply rt_ratSum_congr; intro j hj
      have hsub : k + 1 - j = (k - j) + 1 := Nat.sub_add_comm (Nat.lt_succ_iff.mp hj)
      rw [hsub, Rat.pow_succ]; ac_rfl
    rw [hsum, Rat.mul_add]; congr 1; ac_rfl

private theorem rt_rat_pow_sub_abs_half {a b : Rat} (ha : a.abs ≤ 1 / 2) (hb : b.abs ≤ 1 / 2)
    (hab : a ≤ b) (j : Nat) :
    (b ^ j - a ^ j).abs ≤ (j : Rat) * (b - a) * twoPowInv (j - 1) := by
  cases j with
  | zero => simp [Rat.pow_zero, Rat.sub_self]
  | succ r =>
    have hdx : 0 ≤ b - a := r_sub_nn hab
    rw [rt_rat_pow_sub_eq_sum, rt_rat_abs_mul, Rat.abs_of_nonneg hdx, Nat.add_sub_cancel]
    have hsum := rt_ratSum_abs_le (fun i => b ^ i * a ^ (r - i))
      (fun _ => twoPowInv r) (r + 1) fun i hi => by
        rw [rt_rat_abs_mul, rt_rat_abs_pow, rt_rat_abs_pow]
        have h1 := rt_rat_pow_le_pow Rat.abs_nonneg hb i
        have h2 := rt_rat_pow_le_pow Rat.abs_nonneg ha (r - i)
        have hm := r_mul_le_mul h1 h2 (Rat.pow_nonneg Rat.abs_nonneg) (Rat.pow_nonneg r_half_nn)
        rw [← rt_rat_pow_add, Nat.add_sub_of_le (Nat.lt_succ_iff.mp hi), rt_half_pow_eq] at hm
        exact hm
    rw [r_ratSum_const] at hsum
    have h := Rat.mul_le_mul_of_nonneg_left hsum hdx
    rwa [show (b - a) * (((r + 1 : Nat) : Rat) * twoPowInv r) =
        ((r + 1 : Nat) : Rat) * (b - a) * twoPowInv r by ac_rfl] at h

/-- Shared quadratic power-series increment bound on `[-1/2, 1/2]` (used by both `cAtanhHalf`
and `cAtanHalf`). -/
public theorem rt_pow_diff_quad_err {a b : Rat} (ha : a.abs ≤ 1 / 2) (hb : b.abs ≤ 1 / 2)
    (hab : a ≤ b) (k : Nat) :
    ((b ^ (2 * k + 1) - a ^ (2 * k + 1)) / ((2 * k + 1 : Nat) : Rat) -
      (b - a) * a ^ (2 * k)).abs ≤ 2 * (b - a) * (b - a) * twoPowInv (k + 1) := by
  have hdx : 0 ≤ b - a := r_sub_nn hab
  cases k with
  | zero =>
    have h1 : ((1 : Nat) : Rat) = 1 := rfl
    simp only [Nat.mul_zero, Nat.zero_add, Rat.pow_one, Rat.pow_zero, h1, Rat.mul_one]
    rw [r_div_one, Rat.sub_self, Rat.abs_zero]
    exact Rat.mul_nonneg (Rat.mul_nonneg (Rat.mul_nonneg (by decide) hdx) hdx)
      (rt_twoPowInv_nonneg 1)
  | succ r =>
    let k := r + 1
    have hpos : (0 : Rat) < ((2 * k + 1 : Nat) : Rat) :=
      Rat.natCast_pos.mpr (nat_two_mul_add_one_pos k)
    have hne : ((2 * k + 1 : Nat) : Rat) ≠ 0 := Rat.ne_of_gt hpos
    have hconst : ratSum (fun _ => a ^ (2 * k)) (2 * k + 1) =
        ((2 * k + 1 : Nat) : Rat) * a ^ (2 * k) := r_ratSum_const _ _
    have hident : (b ^ (2 * k + 1) - a ^ (2 * k + 1)) / ((2 * k + 1 : Nat) : Rat) -
        (b - a) * a ^ (2 * k) =
        ((b - a) / ((2 * k + 1 : Nat) : Rat)) *
          ratSum (fun j => (b ^ j - a ^ j) * a ^ (2 * k - j)) (2 * k + 1) := by
      rw [rt_rat_pow_sub_eq_sum]
      have hsub : ratSum (fun j => (b ^ j - a ^ j) * a ^ (2 * k - j)) (2 * k + 1) =
          ratSum (fun j => b ^ j * a ^ (2 * k - j)) (2 * k + 1) -
            ratSum (fun _ => a ^ (2 * k)) (2 * k + 1) := by
        rw [← rt_ratSum_sub]
        apply rt_ratSum_congr; intro j hj
        rw [r_sub_mul, ← rt_rat_pow_add, Nat.add_sub_of_le (Nat.lt_succ_iff.mp hj)]
      rw [hsub, hconst, Rat.div_def, Rat.div_def, r_mul_sub]
      congr 1
      · ac_rfl
      · rw [show (b - a) * ((2 * k + 1 : Nat) : Rat)⁻¹ * (((2 * k + 1 : Nat) : Rat) * a ^ (2 * k)) =
            (b - a) * a ^ (2 * k) * (((2 * k + 1 : Nat) : Rat) * ((2 * k + 1 : Nat) : Rat)⁻¹) by
              ac_rfl,
          Rat.mul_inv_cancel _ hne, Rat.mul_one]
    rw [hident, rt_rat_abs_mul, rt_rat_abs_div_pos hpos, Rat.abs_of_nonneg hdx]
    have hsum_le : (ratSum (fun j => (b ^ j - a ^ j) * a ^ (2 * k - j)) (2 * k + 1)).abs ≤
        ratSum (fun j => (j : Rat) * ((b - a) * twoPowInv (2 * k - 1))) (2 * k + 1) := by
      apply rt_ratSum_abs_le; intro j hj
      cases j with
      | zero => simp [Rat.pow_zero, Rat.sub_self]
      | succ j' =>
        rw [rt_rat_abs_mul, rt_rat_abs_pow]
        have h1 := rt_rat_pow_sub_abs_half ha hb hab (j' + 1)
        have h2 : a.abs ^ (2 * k - (j' + 1)) ≤ twoPowInv (2 * k - (j' + 1)) := by
          rw [← rt_half_pow_eq]; exact rt_rat_pow_le_pow Rat.abs_nonneg ha _
        have hprod := Rat.le_trans
          (Rat.mul_le_mul_of_nonneg_right h1 (Rat.pow_nonneg Rat.abs_nonneg))
          (Rat.mul_le_mul_of_nonneg_left h2
            (Rat.mul_nonneg (Rat.mul_nonneg Rat.natCast_nonneg hdx) (rt_twoPowInv_nonneg _)))
        have hle2k : j' + 1 ≤ 2 * k := Nat.lt_succ_iff.mp hj
        have hadd : twoPowInv (j' + 1 - 1) * twoPowInv (2 * k - (j' + 1)) =
            twoPowInv (2 * k - 1) := by
          rw [← rt_twoPowInv_add, Nat.add_sub_cancel]
          congr 1
          have h1' : j' + (2 * k - (j' + 1)) + 1 = 2 * k := by
            rw [Nat.add_right_comm, Nat.add_sub_of_le hle2k]
          exact Nat.eq_sub_of_add_eq h1'
        rw [Rat.mul_assoc, hadd, Rat.mul_assoc ((j' + 1 : Nat) : Rat)] at hprod
        exact hprod
    have hsum_j : ∀ m : Nat, ratSum (fun j => (j : Rat)) (m + 1) =
        ((m * (m + 1) : Nat) : Rat) / 2 := by
      intro m; induction m with
      | zero =>
        change (0 : Rat) + (0 : Rat) = (0 : Rat) / 2
        rw [Rat.zero_add, Rat.div_def, Rat.zero_mul]
      | succ t ih =>
        rw [ratSum, ih]
        have hnat : (t + 1) * (t + 2) = t * (t + 1) + 2 * (t + 1) := by
          rw [Nat.mul_add, Nat.mul_comm (t + 1) t, Nat.mul_comm (t + 1) 2]
        have hcast : (((t + 1) * (t + 2) : Nat) : Rat) =
            ((t * (t + 1) : Nat) : Rat) + 2 * ((t + 1 : Nat) : Rat) := by
          rw [hnat, Rat.natCast_add, Rat.natCast_mul, Rat.natCast_mul]; rfl
        rw [hcast, Rat.div_def, Rat.div_def, Rat.add_mul,
          show (2 : Rat) * ((t + 1 : Nat) : Rat) * 2⁻¹ =
            ((t + 1 : Nat) : Rat) * (2 * 2⁻¹) by ac_rfl,
          Rat.mul_inv_cancel 2 (by decide), Rat.mul_one]
    have hfact_sum : ratSum (fun j => (j : Rat) * ((b - a) * twoPowInv (2 * k - 1))) (2 * k + 1) =
        ((2 * k + 1 : Nat) : Rat) * ((k : Rat) * ((b - a) * twoPowInv (2 * k - 1))) := by
      have hsc : ratSum (fun j => (j : Rat) * ((b - a) * twoPowInv (2 * k - 1))) (2 * k + 1) =
          ((b - a) * twoPowInv (2 * k - 1)) * ratSum (fun j => (j : Rat)) (2 * k + 1) := by
        rw [← rt_ratSum_scale]; apply rt_ratSum_congr; intro j _; exact Rat.mul_comm _ _
      rw [hsc, hsum_j (2 * k)]
      have h2k : ((2 * k * (2 * k + 1) : Nat) : Rat) / 2 =
          ((2 * k + 1 : Nat) : Rat) * (k : Rat) := by
        have hnat : 2 * k * (2 * k + 1) = ((2 * k + 1) * k) * 2 := by
          rw [Nat.mul_comm (2 * k) (2 * k + 1), Nat.mul_comm 2 k, ← Nat.mul_assoc]
        rw [hnat, Rat.natCast_mul, Rat.natCast_mul, Rat.div_def, Rat.mul_assoc,
          show ((2 : Nat) : Rat) * 2⁻¹ = 1 from Rat.mul_inv_cancel 2 (by decide), Rat.mul_one]
      rw [h2k]; ac_rfl
    rw [hfact_sum] at hsum_le
    have hdivnn : 0 ≤ (b - a) / ((2 * k + 1 : Nat) : Rat) := by
      rw [Rat.div_def]; exact Rat.mul_nonneg hdx (Rat.le_of_lt (Rat.inv_pos.mpr hpos))
    have hmul := Rat.mul_le_mul_of_nonneg_left hsum_le hdivnn
    have hcan : (b - a) / ((2 * k + 1 : Nat) : Rat) *
        (((2 * k + 1 : Nat) : Rat) * ((k : Rat) * ((b - a) * twoPowInv (2 * k - 1)))) =
        (b - a) * (b - a) * ((k : Rat) * twoPowInv (2 * k - 1)) := by
      rw [Rat.div_def,
        show (b - a) * ((2 * k + 1 : Nat) : Rat)⁻¹ *
            (((2 * k + 1 : Nat) : Rat) * ((k : Rat) * ((b - a) * twoPowInv (2 * k - 1)))) =
          (b - a) * (b - a) * ((k : Rat) * twoPowInv (2 * k - 1)) *
            (((2 * k + 1 : Nat) : Rat)⁻¹ * ((2 * k + 1 : Nat) : Rat)) by ac_rfl,
        Rat.inv_mul_cancel _ hne, Rat.mul_one]
    rw [hcan] at hmul
    have hk_pow : k ≤ 2 ^ r := Nat.succ_le_of_lt (rt_nat_lt_two_pow r)
    have hk_le : (k : Rat) * twoPowInv (2 * k - 1) ≤ 2 * twoPowInv (k + 1) := by
      have h1 : (k : Rat) ≤ (2 : Rat) ^ r := by
        have := Rat.natCast_le_natCast.mpr hk_pow; rwa [Rat.natCast_pow] at this
      have h2 := Rat.mul_le_mul_of_nonneg_right h1 (rt_twoPowInv_nonneg (2 * k - 1))
      have hidx : 2 * k - 1 = k + r := by
        dsimp only [k]; rw [nat_two_mul_succ, Nat.add_sub_cancel, Nat.two_mul, Nat.add_right_comm]
      rw [hidx, rt_twoPowInv_mul_pow] at h2
      rw [hidx, r_two_mul, rt_twoPowInv_add_self k]; exact h2
    have hfinal := Rat.mul_le_mul_of_nonneg_left hk_le (Rat.mul_nonneg hdx hdx)
    rw [show (b - a) * (b - a) * (2 * twoPowInv (k + 1)) =
        2 * (b - a) * (b - a) * twoPowInv (k + 1) by ac_rfl] at hfinal
    exact Rat.le_trans hmul hfinal

/-! ## 2. Euler Telescoping: `cExp (2 * cAtanhHalf u) = (1 + u) / (1 - u)` on `[-1/2, 1/2]` -/

private theorem rt_cAtanhHalf_inc_quad (hR : RealRefSpec) {a b : Rat}
    (ha : a.abs ≤ 1 / 2) (hb : b.abs ≤ 1 / 2) (hab : a ≤ b) :
    CReal.ofRat (-(2 * (b - a) * (b - a))) ≤
      (cAtanhHalf (CReal.ofRat b) - cAtanhHalf (CReal.ofRat a)) -
        CReal.ofRat ((b - a) / (1 - a * a)) ∧
    (cAtanhHalf (CReal.ofRat b) - cAtanhHalf (CReal.ofRat a)) -
        CReal.ofRat ((b - a) / (1 - a * a)) ≤
      CReal.ofRat (2 * (b - a) * (b - a)) := by
  have hdx : 0 ≤ b - a := r_sub_nn hab
  have ha2_nn : 0 ≤ a * a := r_sq_nn a
  have ha2_le : a * a ≤ 1 / 4 := by
    have h := r_sq_le_of_abs r_half_nn ha
    rwa [r_half_sq] at h
  have ha_pow : ∀ k : Nat, a ^ (2 * k) = (a * a) ^ k := fun k => by
    induction k with
    | zero => rw [Nat.mul_zero, Rat.pow_zero, Rat.pow_zero]
    | succ r ih =>
      rw [nat_two_mul_succ r, Rat.pow_succ, Rat.pow_succ, ih, Rat.pow_succ, Rat.mul_assoc]
  have hgeom_err : ∀ N : Nat,
      ((b - a) * ratSum (fun k => a ^ (2 * k)) N - (b - a) / (1 - a * a)).abs ≤
        (4 / 3 : Rat) * (b - a) * twoPowInv N := fun N => by
    have hcongr : ratSum (fun k => a ^ (2 * k)) N = ratSum (fun k => (a * a) ^ k) N :=
      rt_ratSum_congr fun k _ => ha_pow k
    rw [hcongr]
    have h34 : (3 / 4 : Rat) ≤ 1 - a * a := by
      have h := r_sub_le_sub (a := (1 : Rat)) (b := 1) Rat.le_refl ha2_le
      rwa [r_one_sub_quarter] at h
    have hpos : 0 < 1 - a * a := r_lt_of_lt_of_le (r_qpos 3 4 rfl rfl) h34
    rw [r_geom_eq (a * a) (Rat.ne_of_gt hpos) N]
    have hsub : (b - a) * ((1 - (a * a) ^ N) / (1 - a * a)) - (b - a) / (1 - a * a) =
        -((b - a) * (a * a) ^ N / (1 - a * a)) := by
      rw [Rat.div_def, Rat.div_def, Rat.div_def, r_sub_mul 1 ((a * a) ^ N), Rat.one_mul, r_mul_sub,
        Rat.sub_eq_add_neg, Rat.sub_eq_add_neg,
        show (b - a) * (1 - a * a)⁻¹ + -((b - a) * ((a * a) ^ N * (1 - a * a)⁻¹)) +
            -((b - a) * (1 - a * a)⁻¹) =
          -((b - a) * (a * a) ^ N * (1 - a * a)⁻¹) +
            ((b - a) * (1 - a * a)⁻¹ + -((b - a) * (1 - a * a)⁻¹)) by
              rw [Rat.mul_assoc (b - a)]; ac_rfl,
        Rat.add_neg_cancel, Rat.add_zero]
    rw [hsub, Rat.abs_neg, rt_rat_abs_div_pos hpos, rt_rat_abs_mul,
      Rat.abs_of_nonneg hdx, Rat.abs_of_nonneg (Rat.pow_nonneg ha2_nn)]
    have h1 : (a * a) ^ N ≤ twoPowInv N := by
      rw [← rt_half_pow_eq]
      exact rt_rat_pow_le_pow ha2_nn (Rat.le_trans ha2_le r_quarter_le_half) N
    have h2 : (b - a) * (a * a) ^ N / (1 - a * a) ≤ (b - a) * twoPowInv N / (3 / 4 : Rat) :=
      Rat.le_trans
        (rt_rat_div_le_div_right (Rat.mul_le_mul_of_nonneg_left h1 hdx) (Rat.le_of_lt hpos))
        (rt_rat_div_le_div_left (Rat.mul_nonneg hdx (rt_twoPowInv_nonneg N))
          (r_qpos 3 4 rfl rfl) h34)
    have h3 : (b - a) * twoPowInv N / (3 / 4 : Rat) = (4 / 3 : Rat) * (b - a) * twoPowInv N := by
      rw [Rat.div_def, r_inv_div 3 4 rfl rfl]; ac_rfl
    rwa [h3] at h2
  have hsum_diff : ∀ N : Nat,
      ((rtAtanhSum b N - rtAtanhSum a N) - (b - a) * ratSum (fun k => a ^ (2 * k)) N).abs ≤
        2 * (b - a) * (b - a) := fun N => by
    have hrew : (rtAtanhSum b N - rtAtanhSum a N) - (b - a) * ratSum (fun k => a ^ (2 * k)) N =
        ratSum (fun k => (b ^ (2 * k + 1) - a ^ (2 * k + 1)) / ((2 * k + 1 : Nat) : Rat) -
          (b - a) * a ^ (2 * k)) N := by
      unfold rtAtanhSum; rw [← rt_ratSum_sub, ← rt_ratSum_scale, ← rt_ratSum_sub]
      apply rt_ratSum_congr; intro k _; rw [Rat.div_def, Rat.div_def, Rat.div_def, ← r_sub_mul]
    rw [hrew]
    have habs := rt_ratSum_abs_le _
      (fun k => (2 * (b - a) * (b - a)) * twoPowInv (k + 1)) N
      fun k _ => rt_pow_diff_quad_err ha hb hab k
    rw [rt_ratSum_scale, rt_ratSum_twoPowInv_succ] at habs
    have hnn := Rat.mul_nonneg (Rat.mul_nonneg (by decide : (0 : Rat) ≤ 2) hdx) hdx
    have h2 := Rat.mul_le_mul_of_nonneg_left
      (r_sub_le_self (a := (1 : Rat)) (rt_twoPowInv_nonneg N)) hnn
    rw [Rat.mul_one] at h2; exact Rat.le_trans habs h2
  have happroxA := hR.cAtanhHalf_ofRat_approx ha
  have happroxB := hR.cAtanhHalf_ofRat_approx hb
  let C : Rat := 4 + (4 / 3 : Rat) * (b - a)
  have hCnn : 0 ≤ C :=
    Rat.add_nonneg (by decide) (Rat.mul_nonneg (r_qnn 4 3 rfl) hdx)
  have hstepN : ∀ N : Nat,
      CReal.ofRat (-(2 * (b - a) * (b - a) + C * twoPowInv N)) ≤
        (cAtanhHalf (CReal.ofRat b) - cAtanhHalf (CReal.ofRat a)) -
          CReal.ofRat ((b - a) / (1 - a * a)) ∧
      (cAtanhHalf (CReal.ofRat b) - cAtanhHalf (CReal.ofRat a)) -
          CReal.ofRat ((b - a) / (1 - a * a)) ≤
        CReal.ofRat (2 * (b - a) * (b - a) + C * twoPowInv N) := fun N => by
    have hA := happroxA N; have hB := happroxB N
    dsimp only at hA hB
    have hd1 := rt_rat_abs_le_iff.mp (hsum_diff N)
    have hd2 := rt_rat_abs_le_iff.mp (hgeom_err N)
    let D1 := (rtAtanhSum b N - rtAtanhSum a N) - (b - a) * ratSum (fun k => a ^ (2 * k)) N
    let D2 := (b - a) * ratSum (fun k => a ^ (2 * k)) N - (b - a) / (1 - a * a)
    have h4 : (4 : Rat) * twoPowInv N = 2 * twoPowInv N + 2 * twoPowInv N := by
      rw [← r_nadd 2 2 4 rfl, Rat.add_mul]
    have htot1 : -(2 * (b - a) * (b - a) + C * twoPowInv N) ≤
        ((rtAtanhSum b N - 2 * twoPowInv N) - (rtAtanhSum a N + 2 * twoPowInv N)) -
          (b - a) / (1 - a * a) := by
      have h1 := r_add_le (r_add_le hd1.1 hd2.1) (Rat.le_refl (a := -(4 * twoPowInv N)))
      have hL : -(2 * (b - a) * (b - a)) + -((4 / 3 : Rat) * (b - a) * twoPowInv N) +
          -(4 * twoPowInv N) = -(2 * (b - a) * (b - a) + C * twoPowInv N) := by
        dsimp only [C]; rw [Rat.add_mul, Rat.neg_add, Rat.neg_add]; ac_rfl
      have hR' : D1 + D2 + -(4 * twoPowInv N) =
          ((rtAtanhSum b N - 2 * twoPowInv N) - (rtAtanhSum a N + 2 * twoPowInv N)) -
            (b - a) / (1 - a * a) := by
        let G := (b - a) * ratSum (fun k => a ^ (2 * k)) N
        let Q := (b - a) / (1 - a * a)
        change ((rtAtanhSum b N - rtAtanhSum a N) - G) + (G - Q) + -(4 * twoPowInv N) =
          ((rtAtanhSum b N - 2 * twoPowInv N) - (rtAtanhSum a N + 2 * twoPowInv N)) - Q
        simp only [Rat.sub_eq_add_neg, Rat.neg_add, h4]
        rw [show rtAtanhSum b N + -rtAtanhSum a N + -G + (G + -Q) +
            (-(2 * twoPowInv N) + -(2 * twoPowInv N)) =
          rtAtanhSum b N + -(2 * twoPowInv N) + (-rtAtanhSum a N + -(2 * twoPowInv N)) + -Q +
            (G + -G) by ac_rfl,
          Rat.add_neg_cancel, Rat.add_zero]
      rw [hL] at h1; exact hR' ▸ h1
    have htot2 : ((rtAtanhSum b N + 2 * twoPowInv N) - (rtAtanhSum a N - 2 * twoPowInv N)) -
          (b - a) / (1 - a * a) ≤
        2 * (b - a) * (b - a) + C * twoPowInv N := by
      have h1 := r_add_le (r_add_le hd1.2 hd2.2) (Rat.le_refl (a := 4 * twoPowInv N))
      have hL : D1 + D2 + 4 * twoPowInv N =
          ((rtAtanhSum b N + 2 * twoPowInv N) - (rtAtanhSum a N - 2 * twoPowInv N)) -
            (b - a) / (1 - a * a) := by
        let G := (b - a) * ratSum (fun k => a ^ (2 * k)) N
        let Q := (b - a) / (1 - a * a)
        change ((rtAtanhSum b N - rtAtanhSum a N) - G) + (G - Q) + 4 * twoPowInv N =
          ((rtAtanhSum b N + 2 * twoPowInv N) - (rtAtanhSum a N - 2 * twoPowInv N)) - Q
        simp only [Rat.sub_eq_add_neg, Rat.neg_add, Rat.neg_neg, h4]
        rw [show rtAtanhSum b N + -rtAtanhSum a N + -G + (G + -Q) +
            (2 * twoPowInv N + 2 * twoPowInv N) =
          rtAtanhSum b N + 2 * twoPowInv N + (-rtAtanhSum a N + 2 * twoPowInv N) + -Q +
            (G + -G) by ac_rfl,
          Rat.add_neg_cancel, Rat.add_zero]
      have hR' : 2 * (b - a) * (b - a) + (4 / 3 : Rat) * (b - a) * twoPowInv N +
          4 * twoPowInv N = 2 * (b - a) * (b - a) + C * twoPowInv N := by
        dsimp only [C]; rw [Rat.add_mul]; ac_rfl
      rw [hR'] at h1; exact hL ▸ h1
    have hc1 := (CReal.ofRat_le_iff _ _).mpr htot1
    have hc2 := (CReal.ofRat_le_iff _ _).mpr htot2
    rw [CReal.ofRat_sub, CReal.ofRat_sub] at hc1 hc2
    have hba1 := cr_sub_le_sub hB.1 hA.2
    have hba2 := cr_sub_le_sub hB.2 hA.1
    constructor
    · rw [CReal.sub_eq_add_neg]; rw [CReal.sub_eq_add_neg] at hc1
      exact CReal.le_trans hc1 (CReal.add_le_add_right _ hba1)
    · rw [CReal.sub_eq_add_neg]; rw [CReal.sub_eq_add_neg] at hc2
      exact CReal.le_trans (CReal.add_le_add_right _ hba2) hc2
  constructor
  · apply CReal.le_of_forall_add_twoPowInv hCnn; intro N
    have h := (hstepN N).1
    rw [Rat.neg_add, CReal.ofRat_add, CReal.ofRat_neg (C * twoPowInv N)] at h
    have h1 := CReal.add_le_add_right (CReal.ofRat (C * twoPowInv N)) h
    rwa [CReal.add_assoc, CReal.neg_add_cancel, CReal.add_zero] at h1
  · apply CReal.le_of_forall_add_twoPowInv hCnn; intro N
    have h := (hstepN N).2
    rwa [CReal.ofRat_add] at h

private noncomputable def rtAtanhG (t : CReal) : CReal :=
  ((1 - t) / (1 + t)) * cExp (CReal.ofRat 2 * cAtanhHalf t)

private theorem rt_cAtanhHalf_bnd (hR : RealRefSpec) {t : CReal}
    (ht1 : CReal.ofRat (-(1 / 2)) ≤ t) (ht2 : t ≤ CReal.ofRat (1 / 2)) :
    CReal.ofRat (-1) ≤ cAtanhHalf t ∧ cAtanhHalf t ≤ CReal.ofRat 1 := by
  have h := hR.cAtanhHalf_lip (x := t) (y := 0) (δ := 1 / 2) r_half_nn
    ⟨by rwa [CReal.sub_zero], by rwa [CReal.sub_zero]⟩
  rw [rt_cAtanhHalf_zero hR, CReal.sub_zero, r_two_mul_half] at h
  exact h

private theorem rt_cExp_two_cAtanhHalf_bnd (hR : RealRefSpec) {t : CReal}
    (ht1 : CReal.ofRat (-(1 / 2)) ≤ t) (ht2 : t ≤ CReal.ofRat (1 / 2)) :
    (0 : CReal) ≤ cExp (CReal.ofRat 2 * cAtanhHalf t) ∧
    cExp (CReal.ofRat 2 * cAtanhHalf t) ≤ CReal.ofRat 9 := by
  have ha := rt_cAtanhHalf_bnd hR ht1 ht2
  have hle2 : CReal.ofRat 2 * cAtanhHalf t ≤ CReal.ofRat ((2 : Nat) : Rat) := by
    have h1 := CReal.mul_le_mul_of_nonneg_left ha.2 ((CReal.ofRat_le_iff 0 2).mpr (by decide))
    rwa [CReal.ofRat_one, CReal.mul_one] at h1
  have h3 := rt_cExp_nat_le_pow3 hR 2
  rw [show (3 : Rat) ^ 2 = 9 by rw [Rat.pow_succ, Rat.pow_one]; exact r_nmul 3 3 9 rfl] at h3
  exact ⟨(rt_cExp_pos hR _).1, CReal.le_trans (rt_cExp_mono hR hle2) h3⟩

private theorem rtAtanhG_quad (hR : RealRefSpec) {a b : Rat}
    (ha1 : -(1 / 2 : Rat) ≤ a) (hab : a ≤ b) (hb2 : b ≤ 1 / 2) :
    CReal.ofRat (-(200000 * (b - a) * (b - a))) ≤
      rtAtanhG (CReal.ofRat b) - rtAtanhG (CReal.ofRat a) ∧
    rtAtanhG (CReal.ofRat b) - rtAtanhG (CReal.ofRat a) ≤
      CReal.ofRat (200000 * (b - a) * (b - a)) := by
  have ha2 : a ≤ 1 / 2 := Rat.le_trans hab hb2
  have hb1 : -(1 / 2 : Rat) ≤ b := Rat.le_trans ha1 hab
  have ha : a.abs ≤ 1 / 2 := rt_rat_abs_le_iff.mpr ⟨ha1, ha2⟩
  have hb : b.abs ≤ 1 / 2 := rt_rat_abs_le_iff.mpr ⟨hb1, hb2⟩
  let h : Rat := b - a
  have hh0 : 0 ≤ h := r_sub_nn hab
  have hh1 : h ≤ 1 := by
    have h1 := r_sub_le_sub hb2 ha1
    rw [Rat.sub_eq_add_neg (1 / 2 : Rat), Rat.neg_neg, ← r_two_mul, r_two_mul_half] at h1
    exact h1
  let Δ : CReal := CReal.ofRat 2 * (cAtanhHalf (CReal.ofRat b) - cAtanhHalf (CReal.ofRat a))
  have h2nn : (0 : CReal) ≤ CReal.ofRat 2 := (CReal.ofRat_le_iff 0 2).mpr (by decide)
  have hΔlip : CReal.ofRat (-(4 * h)) ≤ Δ ∧ Δ ≤ CReal.ofRat (4 * h) := by
    have hl := hR.cAtanhHalf_lip (x := CReal.ofRat b) (y := CReal.ofRat a) (δ := h) hh0
      ⟨by rw [← CReal.ofRat_sub]
          exact (CReal.ofRat_le_iff _ _).mpr (r_neg_le_of_nonneg hh0 hh0),
       by rw [← CReal.ofRat_sub]; exact CReal.le_refl _⟩
    have h1 := CReal.mul_le_mul_of_nonneg_left hl.1 h2nn
    have h2 := CReal.mul_le_mul_of_nonneg_left hl.2 h2nn
    rw [← CReal.ofRat_mul] at h1 h2
    rw [show 2 * -(2 * h) = -(4 * h) by
      rw [Rat.mul_neg, ← Rat.mul_assoc, r_nmul 2 2 4 rfl]] at h1
    rw [show 2 * (2 * h) = 4 * h by rw [← Rat.mul_assoc, r_nmul 2 2 4 rfl]] at h2
    exact ⟨h1, h2⟩
  have h4h_le : 4 * h ≤ 4 := by
    have h1 := Rat.mul_le_mul_of_nonneg_left hh1 (by decide : (0 : Rat) ≤ 4)
    rwa [Rat.mul_one] at h1
  have hΔ4 : CReal.ofRat (-((4 : Nat) : Rat)) ≤ Δ ∧ Δ ≤ CReal.ofRat ((4 : Nat) : Rat) := by
    change CReal.ofRat (-4) ≤ Δ ∧ Δ ≤ CReal.ofRat 4
    exact ⟨CReal.le_trans ((CReal.ofRat_le_iff (-4) (-(4 * h))).mpr (Rat.neg_le_neg h4h_le))
        hΔlip.1,
      CReal.le_trans hΔlip.2 ((CReal.ofRat_le_iff (4 * h) 4).mpr h4h_le)⟩
  have hExpQ := rt_cExp_quad_err hR (B := 4) (by decide) hΔ4
  have h81 : (3 : Rat) ^ 4 = 81 := by
    rw [Rat.pow_succ, Rat.pow_succ, Rat.pow_succ, Rat.pow_one,
      r_nmul 3 3 9 rfl, r_nmul 9 3 27 rfl, r_nmul 27 3 81 rfl]
  rw [h81] at hExpQ
  have hΔsq : Δ * Δ ≤ CReal.ofRat (16 * h * h) := by
    have hm := rt_creal_mul_abs_bound (u := Δ) (v := Δ) (Bu := CReal.ofRat (4 * h))
      (Bv := CReal.ofRat (4 * h)) ⟨by rw [← CReal.ofRat_neg]; exact hΔlip.1, hΔlip.2⟩
      ⟨by rw [← CReal.ofRat_neg]; exact hΔlip.1, hΔlip.2⟩
    rw [← CReal.ofRat_mul, show (4 * h) * (4 * h) = 16 * h * h by
      rw [show (4 * h) * (4 * h) = (4 * 4) * h * h by ac_rfl, r_nmul 4 4 16 rfl]] at hm
    exact hm.2
  have hExpΔ : CReal.ofRat (-(1296 * h * h)) ≤ cExp Δ - (1 + Δ) ∧
      cExp Δ - (1 + Δ) ≤ CReal.ofRat (1296 * h * h) := by
    have h1 := CReal.mul_le_mul_of_nonneg_left hΔsq ((CReal.ofRat_le_iff 0 81).mpr (by decide))
    rw [← CReal.ofRat_mul, show (81 : Rat) * (16 * h * h) = 1296 * h * h by
      rw [show (81 : Rat) * (16 * h * h) = (81 * 16) * h * h by ac_rfl,
        r_nmul 81 16 1296 rfl]] at h1
    exact ⟨CReal.le_trans (by rw [CReal.ofRat_neg]; exact CReal.neg_le_neg h1) hExpQ.1,
      CReal.le_trans hExpQ.2 h1⟩
  have hInc := rt_cAtanhHalf_inc_quad hR ha hb hab
  let d : Rat := 2 * h / (1 - a * a)
  have hΔd : CReal.ofRat (-(4 * h * h)) ≤ Δ - CReal.ofRat d ∧
      Δ - CReal.ofRat d ≤ CReal.ofRat (4 * h * h) := by
    have hd_eq : CReal.ofRat d = CReal.ofRat 2 * CReal.ofRat ((b - a) / (1 - a * a)) := by
      rw [← CReal.ofRat_mul]; congr 1; dsimp only [d, h]; rw [Rat.div_def, Rat.div_def]; ac_rfl
    have h1 := CReal.mul_le_mul_of_nonneg_left hInc.1 h2nn
    have h2 := CReal.mul_le_mul_of_nonneg_left hInc.2 h2nn
    rw [← CReal.ofRat_mul] at h1 h2
    have hsub : CReal.ofRat 2 * ((cAtanhHalf (CReal.ofRat b) - cAtanhHalf (CReal.ofRat a)) -
        CReal.ofRat ((b - a) / (1 - a * a))) = Δ - CReal.ofRat d := by
      dsimp only [Δ]; rw [hd_eq, CReal.mul_sub]
    have hm1 : 2 * -(2 * (b - a) * (b - a)) = -(4 * h * h) := by
      dsimp only [h]; rw [Rat.mul_neg, ← Rat.mul_assoc, ← Rat.mul_assoc, r_nmul 2 2 4 rfl]
    have hm2 : 2 * (2 * (b - a) * (b - a)) = 4 * h * h := by
      dsimp only [h]; rw [← Rat.mul_assoc, ← Rat.mul_assoc, r_nmul 2 2 4 rfl]
    rw [hm1, hsub] at h1; rw [hm2, hsub] at h2; exact ⟨h1, h2⟩
  let e2 : CReal := cExp Δ - (1 + CReal.ofRat d)
  have he2 : -CReal.ofRat (1300 * h * h) ≤ e2 ∧ e2 ≤ CReal.ofRat (1300 * h * h) := by
    have hsplit : e2 = (cExp Δ - (1 + Δ)) + (Δ - CReal.ofRat d) := by
      dsimp only [e2]
      rw [CReal.sub_eq_add_neg, CReal.sub_eq_add_neg, CReal.sub_eq_add_neg, CReal.neg_add,
        CReal.neg_add,
        show cExp Δ + (-1 + -Δ) + (Δ + -CReal.ofRat d) =
          cExp Δ + (-1 + -CReal.ofRat d) + (Δ + -Δ) by ac_rfl,
        CReal.add_neg_cancel, CReal.add_zero]
    have h1300 : 1296 * h * h + 4 * h * h = 1300 * h * h := by
      rw [Rat.mul_assoc 1296, Rat.mul_assoc 4, ← Rat.add_mul,
        r_nadd 1296 4 1300 rfl, ← Rat.mul_assoc]
    have hsum : CReal.ofRat (1296 * h * h) + CReal.ofRat (4 * h * h) =
        CReal.ofRat (1300 * h * h) := by rw [← CReal.ofRat_add, h1300]
    have hn1 : CReal.ofRat (-(1296 * h * h)) + CReal.ofRat (-(4 * h * h)) =
        -CReal.ofRat (1300 * h * h) := by
      rw [← CReal.ofRat_add, ← CReal.ofRat_neg, ← Rat.neg_add, h1300]
    rw [hsplit]
    exact ⟨by rw [← hn1]; exact cr_add_le hExpΔ.1 hΔd.1,
           by rw [← hsum]; exact cr_add_le hExpΔ.2 hΔd.2⟩
  have h1pa : (1 / 2 : Rat) ≤ 1 + a := by
    have h1 := Rat.add_le_add_left (c := (1 : Rat)).mpr ha1
    rwa [r_one_add_neg_half] at h1
  have h1ma : (1 / 2 : Rat) ≤ 1 - a := by
    have h1 := r_sub_le_sub (a := (1 : Rat)) (b := 1) Rat.le_refl ha2
    rwa [r_one_sub_half] at h1
  have h1pb : (1 / 2 : Rat) ≤ 1 + b := by
    have h1 := Rat.add_le_add_left (c := (1 : Rat)).mpr hb1
    rwa [r_one_add_neg_half] at h1
  have h1ma2 : (3 / 4 : Rat) ≤ 1 - a * a := by
    have h1 := r_sq_le_of_abs r_half_nn ha
    rw [r_half_sq] at h1
    have h2 := r_sub_le_sub (a := (1 : Rat)) (b := 1) Rat.le_refl h1
    rwa [r_one_sub_quarter] at h2
  have h2h_nn : 0 ≤ 2 * h := Rat.mul_nonneg (by decide) hh0
  have hd_bnd : 0 ≤ d ∧ d ≤ 3 * h := by
    dsimp only [d]
    have hpos : 0 < 1 - a * a := r_lt_of_lt_of_le (r_qpos 3 4 rfl rfl) h1ma2
    have hnn : 0 ≤ 2 * h / (1 - a * a) := by
      rw [Rat.div_def]; exact Rat.mul_nonneg h2h_nn (Rat.le_of_lt (Rat.inv_pos.mpr hpos))
    have hle := rt_rat_div_le_div_left h2h_nn (r_qpos 3 4 rfl rfl) h1ma2
    rw [show 2 * h / (3 / 4 : Rat) = (8 / 3 : Rat) * h by
      rw [Rat.div_def, r_inv_div 3 4 rfl rfl,
        show 2 * h * (4 / 3 : Rat) = (2 * (4 / 3 : Rat)) * h by ac_rfl,
        r_nmul_q 2 4 3 8 3 rfl rfl rfl]] at hle
    have h83 : (8 / 3 : Rat) ≤ 3 := by
      have h' := r_qle 8 3 3 1 rfl rfl rfl; rwa [r_div_one] at h'
    exact ⟨hnn, Rat.le_trans hle (Rat.mul_le_mul_of_nonneg_right h83 hh0)⟩
  let e1 : Rat := 2 * h * h / ((1 - a) * (1 + a) * (1 + b))
  have he1_bnd : 0 ≤ e1 ∧ e1 ≤ 16 * h * h := by
    dsimp only [e1]
    have h12 : (1 / 4 : Rat) ≤ (1 - a) * (1 + a) := by
      have h1 := r_mul_le_mul h1ma h1pa r_half_nn (Rat.le_trans r_half_nn h1pa)
      rwa [r_half_sq] at h1
    have hden : (1 / 8 : Rat) ≤ (1 - a) * (1 + a) * (1 + b) := by
      have h1 := r_mul_le_mul h12 h1pb (r_qnn 1 4 rfl) (Rat.le_trans r_half_nn h1pb)
      rwa [r_qmul 1 4 1 2 1 8 rfl rfl rfl rfl] at h1
    have hpos : 0 < (1 - a) * (1 + a) * (1 + b) := r_lt_of_lt_of_le (r_qpos 1 8 rfl rfl) hden
    have hnn : 0 ≤ 2 * h * h := Rat.mul_nonneg h2h_nn hh0
    have hle := rt_rat_div_le_div_left hnn (r_qpos 1 8 rfl rfl) hden
    rw [show 2 * h * h / (1 / 8 : Rat) = 16 * h * h by
      rw [Rat.div_def, r_inv_div 1 8 rfl rfl, r_div_one,
        show 2 * h * h * 8 = (2 * 8) * h * h by ac_rfl, r_nmul 2 8 16 rfl]] at hle
    exact ⟨by rw [Rat.div_def]; exact Rat.mul_nonneg hnn (Rat.le_of_lt (Rat.inv_pos.mpr hpos)), hle⟩
  have hfrac : (1 - b) / (1 + b) = ((1 - a) / (1 + a)) * (1 - d + e1) := by
    dsimp only [d, e1, h]
    have hne1 : 1 - a ≠ 0 := Rat.ne_of_gt (r_lt_of_lt_of_le r_half_pos h1ma)
    have hne2 : 1 + a ≠ 0 := Rat.ne_of_gt (r_lt_of_lt_of_le r_half_pos h1pa)
    have hne3 : 1 + b ≠ 0 := Rat.ne_of_gt (r_lt_of_lt_of_le r_half_pos h1pb)
    have hne4 : 1 - a * a ≠ 0 := Rat.ne_of_gt (r_lt_of_lt_of_le (r_qpos 3 4 rfl rfl) h1ma2)
    have hfac : (1 - a) * (1 + a) = 1 - a * a := by
      rw [r_sub_mul, Rat.one_mul, Rat.mul_add, Rat.mul_one, Rat.sub_eq_add_neg, Rat.neg_add,
        show 1 + a + (-a + -(a * a)) = 1 + -(a * a) + (a + -a) by ac_rfl,
        Rat.add_neg_cancel, Rat.add_zero, ← Rat.sub_eq_add_neg]
    have hinv : ((1 - a) * (1 + a) * (1 + b))⁻¹ = (1 - a * a)⁻¹ * (1 + b)⁻¹ := by
      rw [hfac, Rat.inv_mul_rev, Rat.mul_comm]
    have hc1 := Rat.mul_inv_cancel (1 - a) hne1
    have hc2 := Rat.mul_inv_cancel (1 + a) hne2
    have hc3 := Rat.mul_inv_cancel (1 + b) hne3
    have hc4 := Rat.mul_inv_cancel (1 - a * a) hne4
    have hnum : (1 - b) * (1 + a) - (1 - a) * (1 + b) = -(2 * (b - a)) := by
      rw [r_sub_mul, r_sub_mul, Rat.one_mul, Rat.one_mul, Rat.mul_add, Rat.mul_add,
        Rat.mul_one, Rat.mul_one, r_two_mul]
      simp only [Rat.sub_eq_add_neg, Rat.neg_add, Rat.neg_neg]
      rw [show 1 + a + (-b + -(b * a)) + (-1 + -b + (a + a * b)) =
          (-b + a) + (-b + a) + (1 + -1) + (a * b + -(a * b)) by
            rw [Rat.mul_comm b a]; ac_rfl,
        Rat.add_neg_cancel, Rat.add_neg_cancel, Rat.add_zero, Rat.add_zero]
    have hmul : ((1 - b) / (1 + b) - (1 - a) / (1 + a)) * ((1 + a) * (1 + b)) = -(2 * (b - a)) := by
      rw [r_sub_mul, Rat.div_def, Rat.div_def,
        show (1 - b) * (1 + b)⁻¹ * ((1 + a) * (1 + b)) =
          (1 - b) * (1 + a) * ((1 + b) * (1 + b)⁻¹) by ac_rfl, hc3, Rat.mul_one,
        show (1 - a) * (1 + a)⁻¹ * ((1 + a) * (1 + b)) =
          (1 - a) * (1 + b) * ((1 + a) * (1 + a)⁻¹) by ac_rfl, hc2, Rat.mul_one, hnum]
    have hstep1 : (1 - b) / (1 + b) = (1 - a) / (1 + a) - 2 * (b - a) / ((1 + a) * (1 + b)) := by
      have h1 := congrArg (· * ((1 + a) * (1 + b))⁻¹) hmul
      rw [Rat.mul_assoc, Rat.mul_inv_cancel _ (fun h0 => by
          have := congrArg (· * (1 + b)⁻¹) h0
          rw [Rat.mul_assoc, hc3, Rat.mul_one, Rat.zero_mul] at this; exact hne2 this),
        Rat.mul_one, Rat.neg_mul, ← Rat.div_def] at h1
      have h2 := congrArg (· + (1 - a) / (1 + a)) h1
      rw [Rat.sub_add_cancel, Rat.add_comm (-(2 * (b - a) / ((1 + a) * (1 + b)))),
        ← Rat.sub_eq_add_neg] at h2
      exact h2
    have hstep2 : 2 * (b - a) / ((1 + a) * (1 + b)) =
        ((1 - a) / (1 + a)) * (2 * (b - a) / (1 - a * a) -
          2 * (b - a) * (b - a) / ((1 - a) * (1 + a) * (1 + b))) := by
      rw [Rat.div_def, Rat.div_def, Rat.div_def, Rat.div_def, hinv, Rat.inv_mul_rev]
      rw [r_mul_sub ((1 - a) * (1 + a)⁻¹)]
      have hA : (1 - a) * (1 + a)⁻¹ * (2 * (b - a) * (1 - a * a)⁻¹) -
          (1 - a) * (1 + a)⁻¹ * (2 * (b - a) * (b - a) * ((1 - a * a)⁻¹ * (1 + b)⁻¹)) =
          (1 - a) * (1 + a)⁻¹ * (2 * (b - a) * (1 - a * a)⁻¹) * (1 + b) * (1 + b)⁻¹ -
          (1 - a) * (1 + a)⁻¹ * (2 * (b - a) * (b - a) * ((1 - a * a)⁻¹ * (1 + b)⁻¹)) := by
        rw [Rat.mul_assoc _ (1 + b), hc3, Rat.mul_one]
      rw [hA,
        show (1 - a) * (1 + a)⁻¹ * (2 * (b - a) * (1 - a * a)⁻¹) * (1 + b) * (1 + b)⁻¹ =
          ((1 - a) * (1 + b)) * (2 * (b - a) * (1 + a)⁻¹ * (1 - a * a)⁻¹ * (1 + b)⁻¹) by ac_rfl,
        show (1 - a) * (1 + a)⁻¹ * (2 * (b - a) * (b - a) * ((1 - a * a)⁻¹ * (1 + b)⁻¹)) =
          ((1 - a) * (b - a)) * (2 * (b - a) * (1 + a)⁻¹ * (1 - a * a)⁻¹ * (1 + b)⁻¹) by ac_rfl,
        ← r_sub_mul, ← r_mul_sub,
        show 1 + b - (b - a) = 1 + a by
          rw [Rat.sub_eq_add_neg, Rat.sub_eq_add_neg, Rat.neg_add, Rat.neg_neg,
            show 1 + b + (-b + a) = 1 + a + (b + -b) by ac_rfl, Rat.add_neg_cancel, Rat.add_zero],
        hfac,
        show (1 - a * a) * (2 * (b - a) * (1 + a)⁻¹ * (1 - a * a)⁻¹ * (1 + b)⁻¹) =
          2 * (b - a) * ((1 + b)⁻¹ * (1 + a)⁻¹) * ((1 - a * a) * (1 - a * a)⁻¹) by ac_rfl,
        hc4, Rat.mul_one]
    have hSub : ∀ x y : Rat, (1 : Rat) - (x - y) = 1 - x + y := fun x y => by
      rw [Rat.sub_eq_add_neg 1, Rat.sub_eq_add_neg x, Rat.neg_add, Rat.neg_neg,
        ← Rat.add_assoc, ← Rat.sub_eq_add_neg]
    rw [hstep1, hstep2]
    conv => lhs; arg 1; rw [← Rat.mul_one ((1 - a) / (1 + a))]
    rw [← r_mul_sub, hSub]
  have hGdiff : rtAtanhG (CReal.ofRat b) - rtAtanhG (CReal.ofRat a) =
      CReal.ofRat ((1 - a) / (1 + a)) * cExp (CReal.ofRat 2 * cAtanhHalf (CReal.ofRat a)) *
        ((CReal.ofRat (1 - d + e1)) * cExp Δ - 1) := by
    dsimp only [rtAtanhG]
    have hexp_eq : cExp (CReal.ofRat 2 * cAtanhHalf (CReal.ofRat b)) =
        cExp (CReal.ofRat 2 * cAtanhHalf (CReal.ofRat a)) * cExp Δ := by
      rw [← rt_cExp_add hR]; congr 1; dsimp only [Δ]
      rw [CReal.mul_sub, CReal.add_comm, cr_sub_add_cancel]
    rw [hexp_eq]
    have hfb : (1 - CReal.ofRat b) / (1 + CReal.ofRat b) = CReal.ofRat ((1 - b) / (1 + b)) := by
      rw [CReal.ofRat_div, CReal.ofRat_sub, CReal.ofRat_add, CReal.ofRat_one]
    have hfa : (1 - CReal.ofRat a) / (1 + CReal.ofRat a) = CReal.ofRat ((1 - a) / (1 + a)) := by
      rw [CReal.ofRat_div, CReal.ofRat_sub, CReal.ofRat_add, CReal.ofRat_one]
    rw [hfb, hfa, hfrac, CReal.ofRat_mul, CReal.mul_sub, CReal.mul_one]
    congr 1; ac_rfl
  rw [hGdiff]
  have hcore_eq : CReal.ofRat (1 - d + e1) * cExp Δ - 1 =
      CReal.ofRat (-(d * d)) + CReal.ofRat e1 * cExp Δ + CReal.ofRat (1 - d) * e2 := by
    have hce : cExp Δ = 1 + CReal.ofRat d + e2 := by
      dsimp only [e2]; rw [CReal.add_comm, cr_sub_add_cancel]
    rw [CReal.ofRat_add, CReal.ofRat_sub, CReal.ofRat_one, CReal.ofRat_neg, CReal.ofRat_mul,
      CReal.add_mul]
    conv => lhs; arg 1; arg 1; rw [hce]
    rw [CReal.mul_add, CReal.sub_mul, CReal.one_mul, CReal.mul_add, CReal.mul_one,
      CReal.sub_eq_add_neg (1 + CReal.ofRat d), CReal.sub_eq_add_neg (_ + _), CReal.neg_add,
      show 1 + CReal.ofRat d + (-CReal.ofRat d + -(CReal.ofRat d * CReal.ofRat d)) +
          (1 - CReal.ofRat d) * e2 + CReal.ofRat e1 * cExp Δ + -1 =
        -(CReal.ofRat d * CReal.ofRat d) + CReal.ofRat e1 * cExp Δ + (1 - CReal.ofRat d) * e2 +
          (1 + -1) + (CReal.ofRat d + -CReal.ofRat d) by ac_rfl,
      CReal.add_neg_cancel, CReal.add_neg_cancel, CReal.add_zero, CReal.add_zero]
  have hcExpΔ_bnd : -CReal.ofRat 81 ≤ cExp Δ ∧ cExp Δ ≤ CReal.ofRat 81 := by
    have hpos := (rt_cExp_pos hR Δ).1
    have hle := CReal.le_trans (rt_cExp_mono hR hΔ4.2) (rt_cExp_nat_le_pow3 hR 4)
    rw [h81] at hle
    exact ⟨cr_neg_le_of_nonneg hpos ((CReal.ofRat_le_iff 0 81).mpr (by decide)), hle⟩
  have h16hh_nn : 0 ≤ 16 * h * h := Rat.mul_nonneg (Rat.mul_nonneg (by decide) hh0) hh0
  have hm1 := rt_creal_mul_abs_bound (u := CReal.ofRat e1) (v := cExp Δ)
    (Bu := CReal.ofRat (16 * h * h)) (Bv := CReal.ofRat 81)
    ⟨by rw [← CReal.ofRat_neg]
        exact (CReal.ofRat_le_iff _ _).mpr (r_neg_le_of_nonneg he1_bnd.1 h16hh_nn),
     (CReal.ofRat_le_iff _ _).mpr he1_bnd.2⟩ hcExpΔ_bnd
  have hd_le3 : d ≤ 3 :=
    Rat.le_trans hd_bnd.2 (by
      have h1 := Rat.mul_le_mul_of_nonneg_left hh1 (by decide : (0 : Rat) ≤ 3)
      rwa [Rat.mul_one] at h1)
  have hm2 := rt_creal_mul_abs_bound (u := CReal.ofRat (1 - d)) (v := e2)
    (Bu := CReal.ofRat 4) (Bv := CReal.ofRat (1300 * h * h))
    ⟨by rw [← CReal.ofRat_neg]
        exact (CReal.ofRat_le_iff _ _).mpr (by
          have h1 := r_sub_le_sub (a := (1 : Rat)) (b := 1) Rat.le_refl hd_le3
          have h2 : (-4 : Rat) ≤ 1 - 3 := by
            have h3 : (1 : Rat) - 3 = -2 := by
              rw [← r_nadd 1 2 3 rfl, Rat.sub_eq_add_neg, Rat.neg_add,
                show (1 : Rat) + (-1 + -2) = (1 + -1) + -2 by ac_rfl,
                Rat.add_neg_cancel, Rat.zero_add]
            rw [h3]; exact Rat.neg_le_neg (r_nle 2 4 rfl)
          exact Rat.le_trans h2 h1),
     (CReal.ofRat_le_iff _ _).mpr (Rat.le_trans (r_sub_le_self hd_bnd.1) (r_nle 1 4 rfl))⟩ he2
  have hdsq : 0 ≤ d * d ∧ d * d ≤ 9 * h * h := by
    have h1 := r_mul_le_mul hd_bnd.2 hd_bnd.2 hd_bnd.1 (Rat.mul_nonneg (by decide) hh0)
    rw [show (3 * h) * (3 * h) = 9 * h * h by
      rw [show (3 * h) * (3 * h) = (3 * 3) * h * h by ac_rfl, r_nmul 3 3 9 rfl]] at h1
    exact ⟨Rat.mul_nonneg hd_bnd.1 hd_bnd.1, h1⟩
  have hcore : -CReal.ofRat (7000 * h * h) ≤ CReal.ofRat (1 - d + e1) * cExp Δ - 1 ∧
      CReal.ofRat (1 - d + e1) * cExp Δ - 1 ≤ CReal.ofRat (7000 * h * h) := by
    rw [hcore_eq]
    have hnn := Rat.mul_nonneg hh0 hh0
    have hdd : -CReal.ofRat (9 * h * h) ≤ CReal.ofRat (-(d * d)) ∧
        CReal.ofRat (-(d * d)) ≤ CReal.ofRat (9 * h * h) :=
      ⟨by rw [← CReal.ofRat_neg]; exact (CReal.ofRat_le_iff _ _).mpr (Rat.neg_le_neg hdsq.2),
       (CReal.ofRat_le_iff _ _).mpr (r_neg_le_of_nonneg
         (Rat.mul_nonneg (Rat.mul_nonneg (by decide) hh0) hh0) hdsq.1)⟩
    have hsum_le : CReal.ofRat (9 * h * h) + CReal.ofRat (16 * h * h) * CReal.ofRat 81 +
        CReal.ofRat 4 * CReal.ofRat (1300 * h * h) ≤ CReal.ofRat (7000 * h * h) := by
      rw [← CReal.ofRat_mul, ← CReal.ofRat_mul, ← CReal.ofRat_add, ← CReal.ofRat_add]
      apply (CReal.ofRat_le_iff _ _).mpr
      have heq : 9 * h * h + 16 * h * h * 81 + 4 * (1300 * h * h) = 6505 * (h * h) := by
        rw [show 9 * h * h = 9 * (h * h) by ac_rfl,
            show 16 * h * h * 81 = (16 * 81) * (h * h) by ac_rfl,
            show 4 * (1300 * h * h) = (4 * 1300) * (h * h) by ac_rfl,
            r_nmul 16 81 1296 rfl, r_nmul 4 1300 5200 rfl,
            ← Rat.add_mul, ← Rat.add_mul, r_nadd 9 1296 1305 rfl, r_nadd 1305 5200 6505 rfl]
      rw [heq, Rat.mul_assoc 7000]; exact Rat.mul_le_mul_of_nonneg_right (r_nle 6505 7000 rfl) hnn
    exact cr_sym_add3 hdd hm1 hm2 hsum_le
  have hfac_bnd : (0 : CReal) ≤ CReal.ofRat ((1 - a) / (1 + a)) *
      cExp (CReal.ofRat 2 * cAtanhHalf (CReal.ofRat a)) ∧
      CReal.ofRat ((1 - a) / (1 + a)) * cExp (CReal.ofRat 2 * cAtanhHalf (CReal.ofRat a)) ≤
        CReal.ofRat 27 := by
    have hq : 0 ≤ (1 - a) / (1 + a) ∧ (1 - a) / (1 + a) ≤ 3 := by
      have hpos : 0 < 1 + a := r_lt_of_lt_of_le r_half_pos h1pa
      have h1ma_le : 1 - a ≤ 3 / 2 := by
        have h1 := r_sub_le_sub (a := (1 : Rat)) (b := 1) Rat.le_refl ha1
        rwa [r_one_sub_neg_half] at h1
      have hle := Rat.le_trans
        (rt_rat_div_le_div_right h1ma_le (Rat.le_of_lt hpos))
        (rt_rat_div_le_div_left (r_qnn 3 2 rfl) r_half_pos h1pa)
      rw [show (3 / 2 : Rat) / (1 / 2 : Rat) = 3 by
        rw [Rat.div_def, r_inv_div 1 2 rfl rfl, r_div_one]; exact r_qmul_n 3 2 2 3 rfl rfl] at hle
      exact ⟨by rw [Rat.div_def]
                exact Rat.mul_nonneg (Rat.le_trans r_half_nn h1ma)
                  (Rat.le_of_lt (Rat.inv_pos.mpr hpos)), hle⟩
    have hexp := rt_cExp_two_cAtanhHalf_bnd hR ((CReal.ofRat_le_iff _ _).mpr ha1)
      ((CReal.ofRat_le_iff _ _).mpr ha2)
    have hq0 : (0 : CReal) ≤ CReal.ofRat ((1 - a) / (1 + a)) := (CReal.ofRat_le_iff 0 _).mpr hq.1
    have hle27 : CReal.ofRat ((1 - a) / (1 + a)) *
        cExp (CReal.ofRat 2 * cAtanhHalf (CReal.ofRat a)) ≤ CReal.ofRat 3 * CReal.ofRat 9 :=
      CReal.le_trans (CReal.mul_le_mul_of_nonneg_left hexp.2 hq0)
        (CReal.mul_le_mul_of_nonneg_right ((CReal.ofRat_le_iff _ _).mpr hq.2)
          ((CReal.ofRat_le_iff 0 9).mpr (by decide)))
    rw [← CReal.ofRat_mul, r_nmul 3 9 27 rfl] at hle27
    exact ⟨CReal.mul_nonneg hq0 hexp.1, hle27⟩
  have hfinal := rt_creal_mul_abs_bound
    (u := CReal.ofRat ((1 - a) / (1 + a)) * cExp (CReal.ofRat 2 * cAtanhHalf (CReal.ofRat a)))
    (v := CReal.ofRat (1 - d + e1) * cExp Δ - 1)
    (Bu := CReal.ofRat 27) (Bv := CReal.ofRat (7000 * h * h))
    ⟨cr_neg_le_of_nonneg hfac_bnd.1 ((CReal.ofRat_le_iff 0 27).mpr (by decide)), hfac_bnd.2⟩ hcore
  have hle200 : CReal.ofRat 27 * CReal.ofRat (7000 * h * h) ≤
      CReal.ofRat (200000 * h * h) := by
    rw [← CReal.ofRat_mul]
    apply (CReal.ofRat_le_iff _ _).mpr
    rw [show (27 : Rat) * (7000 * h * h) = (27 * 7000) * (h * h) by ac_rfl,
      r_nmul 27 7000 189000 rfl, Rat.mul_assoc 200000]
    exact Rat.mul_le_mul_of_nonneg_right (r_nle 189000 200000 rfl) (Rat.mul_nonneg hh0 hh0)
  exact ⟨by rw [CReal.ofRat_neg]; exact CReal.le_trans (CReal.neg_le_neg hle200) hfinal.1,
    CReal.le_trans hfinal.2 hle200⟩

private theorem rtAtanhG_lip (hR : RealRefSpec) {M2 : Rat}
    (hM2def : M2 = ((4 * (2 * 2) ^ (2 * 2) : Nat) : Rat))
    {a b : CReal} {δ : Rat} (hδ : 0 ≤ δ)
    (ha1 : CReal.ofRat (-(1 / 2)) ≤ a) (ha2 : a ≤ CReal.ofRat (1 / 2))
    (hb1 : CReal.ofRat (-(1 / 2)) ≤ b) (hb2 : b ≤ CReal.ofRat (1 / 2))
    (hxy : CReal.ofRat (-δ) ≤ a - b ∧ a - b ≤ CReal.ofRat δ) :
    CReal.ofRat (-((3 * (4 * M2) + 9 * 8) * δ)) ≤ rtAtanhG a - rtAtanhG b ∧
    rtAtanhG a - rtAtanhG b ≤ CReal.ofRat ((3 * (4 * M2) + 9 * 8) * δ) := by
  have hhalf_pos : (0 : CReal) < CReal.ofRat (1 / 2) := cr_ofRat_half_pos
  have h1p_ge : ∀ t : CReal, CReal.ofRat (-(1 / 2)) ≤ t → CReal.ofRat (1 / 2) ≤ 1 + t :=
    fun t ht => by
      have h1 : (1 : CReal) + CReal.ofRat (-(1 / 2)) = CReal.ofRat (1 / 2) := by
        rw [← CReal.ofRat_one, ← CReal.ofRat_add, r_one_add_neg_half]
      have h2 := CReal.add_le_add_left (1 : CReal) ht; rwa [h1] at h2
  have h1pa_ge := h1p_ge a ha1
  have h1pb_ge := h1p_ge b hb1
  have h1ma_ge : CReal.ofRat (1 / 2) ≤ 1 - a := by
    have h1 : (1 : CReal) - CReal.ofRat (1 / 2) = CReal.ofRat (1 / 2) := by
      rw [← CReal.ofRat_one, ← CReal.ofRat_sub, r_one_sub_half]
    have h2 := CReal.add_le_add_left (1 : CReal) (CReal.neg_le_neg ha2)
    rwa [← CReal.sub_eq_add_neg, ← CReal.sub_eq_add_neg, h1] at h2
  have h1ma_le : 1 - a ≤ CReal.ofRat (3 / 2) := by
    have h1 : (1 : CReal) - CReal.ofRat (-(1 / 2)) = CReal.ofRat (3 / 2) := by
      rw [← CReal.ofRat_one, ← CReal.ofRat_sub, r_one_sub_neg_half]
    have h2 := CReal.add_le_add_left (1 : CReal) (CReal.neg_le_neg ha1)
    rwa [← CReal.sub_eq_add_neg, ← CReal.sub_eq_add_neg, h1] at h2
  have hpa : (0 : CReal) < 1 + a := cr_lt_of_lt_of_le hhalf_pos h1pa_ge
  have hpb : (0 : CReal) < 1 + b := cr_lt_of_lt_of_le hhalf_pos h1pb_ge
  have hfa_bnd : -CReal.ofRat 3 ≤ (1 - a) / (1 + a) ∧ (1 - a) / (1 + a) ≤ CReal.ofRat 3 := by
    have hinv := rt_creal_inv_pos hpa
    have hlo : (0 : CReal) ≤ (1 - a) / (1 + a) := by
      rw [CReal.div_eq_mul_inv]; exact CReal.mul_nonneg (CReal.le_trans hhalf_pos.1 h1ma_ge) hinv.1
    have hhi : (1 - a) / (1 + a) ≤ CReal.ofRat 3 := by
      have h32 : CReal.ofRat (3 / 2) ≤ CReal.ofRat 3 * (1 + a) := by
        have h := CReal.mul_le_mul_of_nonneg_left h1pa_ge ((CReal.ofRat_le_iff 0 3).mpr (by decide))
        rwa [← CReal.ofRat_mul, r_nmul_q 3 1 2 3 2 rfl rfl rfl] at h
      have h2 := CReal.mul_le_mul_of_nonneg_right (CReal.le_trans h1ma_le h32) hinv.1
      rwa [CReal.mul_assoc, CReal.mul_inv_cancel hpa.2.symm, CReal.mul_one,
        ← CReal.div_eq_mul_inv] at h2
    exact ⟨cr_neg_le_of_nonneg hlo ((CReal.ofRat_le_iff 0 3).mpr (by decide)), hhi⟩
  have h2nn : (0 : CReal) ≤ CReal.ofRat 2 := (CReal.ofRat_le_iff 0 2).mpr (by decide)
  have hfb_diff : -CReal.ofRat (8 * δ) ≤ (1 - a) / (1 + a) - (1 - b) / (1 + b) ∧
      (1 - a) / (1 + a) - (1 - b) / (1 + b) ≤ CReal.ofRat (8 * δ) := by
    have hden_ge : CReal.ofRat (1 / 4) ≤ (1 + a) * (1 + b) := by
      have h1 := CReal.mul_le_mul_of_nonneg_left h1pb_ge hhalf_pos.1
      rw [← CReal.ofRat_mul, r_half_sq] at h1
      exact CReal.le_trans h1 (CReal.mul_le_mul_of_nonneg_right h1pa_ge hpb.1)
    have hden_pos : (0 : CReal) < (1 + a) * (1 + b) := by
      have := CReal.mul_lt_mul_of_pos_left hpb hpa; rwa [CReal.mul_zero] at this
    have hinv := rt_creal_inv_pos hden_pos
    have hinv_le : ((1 + a) * (1 + b))⁻¹ ≤ CReal.ofRat 4 := by
      have h1 := CReal.mul_le_mul_of_nonneg_right hden_ge hinv.1
      rw [CReal.mul_inv_cancel hden_pos.2.symm] at h1
      have h2 := CReal.mul_le_mul_of_nonneg_left h1 ((CReal.ofRat_le_iff 0 4).mpr (by decide))
      have h41 : CReal.ofRat 4 * CReal.ofRat (1 / 4) = 1 := by
        rw [← CReal.ofRat_mul, Rat.mul_comm, r_qmul_n 1 4 4 1 rfl rfl]; rfl
      rwa [← CReal.mul_assoc, h41, CReal.one_mul, CReal.mul_one] at h2
    have hident : (1 - a) / (1 + a) - (1 - b) / (1 + b) =
        -(CReal.ofRat 2 * (a - b)) * ((1 + a) * (1 + b))⁻¹ := by
      have hmul : ((1 - a) / (1 + a) - (1 - b) / (1 + b)) * ((1 + a) * (1 + b)) =
          -(CReal.ofRat 2 * (a - b)) := by
        rw [CReal.sub_mul, CReal.div_eq_mul_inv, CReal.div_eq_mul_inv]
        have h1 : (1 - a) * (1 + a)⁻¹ * ((1 + a) * (1 + b)) = (1 - a) * (1 + b) := by
          rw [← CReal.mul_assoc, CReal.mul_assoc (1 - a),
            CReal.inv_mul_cancel hpa.2.symm, CReal.mul_one]
        have h2 : (1 - b) * (1 + b)⁻¹ * ((1 + a) * (1 + b)) = (1 - b) * (1 + a) := by
          rw [CReal.mul_comm (1 + a), ← CReal.mul_assoc, CReal.mul_assoc (1 - b),
            CReal.inv_mul_cancel hpb.2.symm, CReal.mul_one]
        rw [h1, h2, CReal.sub_mul, CReal.sub_mul, CReal.one_mul, CReal.one_mul,
          CReal.mul_add, CReal.mul_add, CReal.mul_one, CReal.mul_one, cr_two_mul]
        simp only [CReal.sub_eq_add_neg, CReal.neg_add, CReal.neg_neg]
        rw [show 1 + b + (-a + -(a * b)) + (-1 + -a + (b + b * a)) =
            (-a + b) + (-a + b) + (1 + -1) + (a * b + -(a * b)) by
              rw [CReal.mul_comm b a]; ac_rfl,
          CReal.add_neg_cancel, CReal.add_neg_cancel, CReal.add_zero, CReal.add_zero]
      have h1 := congrArg (· * ((1 + a) * (1 + b))⁻¹) hmul
      rwa [CReal.mul_assoc, CReal.mul_inv_cancel hden_pos.2.symm, CReal.mul_one] at h1
    rw [hident]
    have h2ab1 : -CReal.ofRat (2 * δ) ≤ -(CReal.ofRat 2 * (a - b)) := by
      have h := CReal.mul_le_mul_of_nonneg_left hxy.2 h2nn
      rw [← CReal.ofRat_mul] at h; exact CReal.neg_le_neg h
    have h2ab2 : -(CReal.ofRat 2 * (a - b)) ≤ CReal.ofRat (2 * δ) := by
      have h := CReal.mul_le_mul_of_nonneg_left hxy.1 h2nn
      rw [← CReal.ofRat_mul, Rat.mul_neg, CReal.ofRat_neg] at h
      have := CReal.neg_le_neg h; rwa [CReal.neg_neg] at this
    have h4nn : (0 : CReal) ≤ CReal.ofRat 4 := (CReal.ofRat_le_iff 0 4).mpr (by decide)
    have hm := rt_creal_mul_abs_bound (u := -(CReal.ofRat 2 * (a - b)))
      (v := ((1 + a) * (1 + b))⁻¹) (Bu := CReal.ofRat (2 * δ)) (Bv := CReal.ofRat 4)
      ⟨h2ab1, h2ab2⟩ ⟨cr_neg_le_of_nonneg hinv.1 h4nn, hinv_le⟩
    rwa [← CReal.ofRat_mul, show (2 * δ) * 4 = 8 * δ by
      rw [show (2 * δ) * 4 = (2 * 4) * δ by ac_rfl, r_nmul 2 4 8 rfl]] at hm
  have hexp_diff : -CReal.ofRat (4 * M2 * δ) ≤
      cExp (CReal.ofRat 2 * cAtanhHalf a) - cExp (CReal.ofRat 2 * cAtanhHalf b) ∧
      cExp (CReal.ofRat 2 * cAtanhHalf a) - cExp (CReal.ofRat 2 * cAtanhHalf b) ≤
        CReal.ofRat (4 * M2 * δ) := by
    have h2bnd : ∀ t : CReal, CReal.ofRat (-(1 / 2)) ≤ t → t ≤ CReal.ofRat (1 / 2) →
        CReal.ofRat (-((2 : Nat) : Rat)) ≤ CReal.ofRat 2 * cAtanhHalf t ∧
        CReal.ofRat 2 * cAtanhHalf t ≤ CReal.ofRat ((2 : Nat) : Rat) := fun t ht1 ht2 => by
      have htB := rt_cAtanhHalf_bnd hR ht1 ht2
      have h1 := CReal.mul_le_mul_of_nonneg_left htB.1 h2nn
      have h2 := CReal.mul_le_mul_of_nonneg_left htB.2 h2nn
      rw [← CReal.ofRat_mul, Rat.mul_neg, Rat.mul_one] at h1
      rw [CReal.ofRat_one, CReal.mul_one] at h2
      exact ⟨h1, h2⟩
    have hl1 := hR.cAtanhHalf_lip hδ hxy
    have h2d1 : CReal.ofRat (-(4 * δ)) ≤
        CReal.ofRat 2 * cAtanhHalf a - CReal.ofRat 2 * cAtanhHalf b := by
      have h := CReal.mul_le_mul_of_nonneg_left hl1.1 h2nn
      rwa [← CReal.ofRat_mul, Rat.mul_neg, ← Rat.mul_assoc, r_nmul 2 2 4 rfl, CReal.mul_sub] at h
    have h2d2 : CReal.ofRat 2 * cAtanhHalf a - CReal.ofRat 2 * cAtanhHalf b ≤
        CReal.ofRat (4 * δ) := by
      have h := CReal.mul_le_mul_of_nonneg_left hl1.2 h2nn
      rwa [← CReal.ofRat_mul, ← Rat.mul_assoc, r_nmul 2 2 4 rfl, CReal.mul_sub] at h
    have hlip := hR.cExp_lip 2 (by decide) (δ := 4 * δ) (Rat.mul_nonneg (by decide) hδ)
      (h2bnd a ha1 ha2) (h2bnd b hb1 hb2) ⟨h2d1, h2d2⟩
    dsimp only at hlip; rw [← hM2def, show M2 * (4 * δ) = 4 * M2 * δ by ac_rfl] at hlip
    exact ⟨by rw [← CReal.ofRat_neg]; exact hlip.1, hlip.2⟩
  have hexpB := rt_cExp_two_cAtanhHalf_bnd hR hb1 hb2
  have hmul := rt_creal_mul_sub_lip hfa_bnd
    ⟨cr_neg_le_of_nonneg hexpB.1 ((CReal.ofRat_le_iff 0 9).mpr (by decide)), hexpB.2⟩
    hfb_diff hexp_diff
  have heq : CReal.ofRat 3 * CReal.ofRat (4 * M2 * δ) + CReal.ofRat 9 * CReal.ofRat (8 * δ) =
      CReal.ofRat ((3 * (4 * M2) + 9 * 8) * δ) := by
    rw [← CReal.ofRat_mul, ← CReal.ofRat_mul, ← CReal.ofRat_add]
    congr 1; rw [Rat.add_mul, Rat.mul_assoc 3, Rat.mul_assoc 9]
  dsimp only [rtAtanhG]; rw [heq] at hmul
  exact ⟨by rw [CReal.ofRat_neg]; exact hmul.1, hmul.2⟩

public theorem rt_cExp_two_cAtanhHalf (hR : RealRefSpec) {u : CReal}
    (h1 : CReal.ofRat (-(1 / 2)) ≤ u) (h2 : u ≤ CReal.ofRat (1 / 2)) :
    cExp (CReal.ofRat 2 * cAtanhHalf u) = (1 + u) / (1 - u) := by
  have hG0 : rtAtanhG 0 = 1 := by
    dsimp only [rtAtanhG]; rw [rt_cAtanhHalf_zero hR, CReal.mul_zero, rt_cExp_zero hR,
      CReal.sub_zero, CReal.add_zero, CReal.div_eq_mul_inv, CReal.inv_one, CReal.mul_one,
      CReal.mul_one]
  have hGrat : ∀ q : Rat, -(1 / 2 : Rat) ≤ q → q ≤ 1 / 2 → rtAtanhG (CReal.ofRat q) = 1 := by
    intro q hq1 hq2
    have hq := rt_const_of_quad_inc (F := rtAtanhG) (lo := -(1 / 2)) (hi := 1 / 2) (C := 200000)
      (by decide) (fun a b ha hab hb => rtAtanhG_quad hR ha hab hb) hq1 hq2
    have h0 := rt_const_of_quad_inc (F := rtAtanhG) (lo := -(1 / 2)) (hi := 1 / 2) (C := 200000)
      (by decide) (fun a b ha hab hb => rtAtanhG_quad hR ha hab hb) (x := 0)
      r_neg_half_le_zero r_half_nn
    rw [hq, ← h0]; exact hG0
  obtain ⟨M2, hM2def⟩ : ∃ M : Rat, M = ((4 * (2 * 2) ^ (2 * 2) : Nat) : Rat) := ⟨_, rfl⟩
  have hM2nn : 0 ≤ M2 := by rw [hM2def]; exact Rat.natCast_nonneg
  have hGu : rtAtanhG u = 1 :=
    rt_creal_eq_of_rat_eq_box (f := rtAtanhG) (g := fun _ => 1) (lo := -(1 / 2)) (hi := 1 / 2)
      (Lf := 3 * (4 * M2) + 9 * 8) (Lg := 0)
      (Rat.add_nonneg (Rat.mul_nonneg (by decide) (Rat.mul_nonneg (by decide) hM2nn))
        (Rat.mul_nonneg (by decide) (by decide)))
      Rat.le_refl
      (fun a b δ hδ ha1 ha2 hb1 hb2 hxy => rtAtanhG_lip hR hM2def hδ ha1 ha2 hb1 hb2 hxy)
      (fun _ _ _ _ _ _ _ _ _ => by simp [CReal.sub_self]; exact ⟨CReal.le_refl 0, CReal.le_refl 0⟩)
      hGrat h1 h2
  dsimp only [rtAtanhG] at hGu
  have hne1 : 1 - u ≠ 0 := by
    have hlt : u < 1 := cr_lt_of_le_of_lt h2 ((CReal.ofRat_lt_iff (1 / 2) 1).mpr r_half_lt1)
    exact (cr_sub_pos hlt).2.symm
  have hne2 : 1 + u ≠ 0 := by
    have hlt : (0 : CReal) < 1 + u := by
      have h0 : (0 : CReal) < (1 : CReal) + CReal.ofRat (-(1 / 2)) := by
        rw [← CReal.ofRat_one, ← CReal.ofRat_add, r_one_add_neg_half]; exact cr_ofRat_half_pos
      exact cr_lt_of_lt_of_le h0 (CReal.add_le_add_left 1 h1)
    exact hlt.2.symm
  have hmul := congrArg (((1 + u) / (1 - u)) * ·) hGu
  rw [← CReal.mul_assoc, CReal.div_eq_mul_inv, CReal.div_eq_mul_inv,
    show (1 + u) * (1 - u)⁻¹ * ((1 - u) * (1 + u)⁻¹) =
      ((1 + u) * (1 + u)⁻¹) * ((1 - u)⁻¹ * (1 - u)) by ac_rfl,
    CReal.mul_inv_cancel hne2, CReal.inv_mul_cancel hne1, CReal.mul_one, CReal.one_mul,
    CReal.mul_one, ← CReal.div_eq_mul_inv] at hmul
  exact hmul

/-! ## 3. Odd/Even Doubling Proof of `cExp cLog2 = 2` -/

private noncomputable def rtLog1mSeq (r : Rat) (hr0 : 0 ≤ r) (hr : r ≤ 1 / 2) : RegSeq where
  approx n := ratSum (fun k => r ^ (k + 1) / ((k + 1 : Nat) : Rat)) n
  regular m n := by
    have hterm : ∀ k : Nat, (r ^ (k + 1) / ((k + 1 : Nat) : Rat)).abs ≤ twoPowInv (k + 1) := by
      intro k
      have hkpos : (0 : Rat) < ((k + 1 : Nat) : Rat) := Rat.natCast_pos.mpr (Nat.succ_pos k)
      rw [rt_rat_abs_div_pos hkpos, rt_rat_abs_pow, Rat.abs_of_nonneg hr0]
      have h1 : r ^ (k + 1) / ((k + 1 : Nat) : Rat) ≤ r ^ (k + 1) / 1 :=
        rt_rat_div_le_div_left (Rat.pow_nonneg hr0) (by decide)
          (Rat.natCast_le_natCast.mpr (Nat.succ_pos k))
      rw [r_div_one] at h1
      have h2 : r ^ (k + 1) ≤ twoPowInv (k + 1) := by
        rw [← rt_half_pow_eq]; exact rt_rat_pow_le_pow hr0 hr (k + 1)
      exact Rat.le_trans h1 h2
    rcases Nat.le_total m n with hmn | hnm
    · rw [Rat.abs_sub_comm]
      have h1 := rt_ratSum_sub_abs_le _ (fun k => twoPowInv (k + 1)) hterm hmn
      have h2 := rt_ratSum_twoPowInv_tail hmn
      exact Rat.le_trans (Rat.le_trans h1 h2) (r_self_le_add (rt_twoPowInv_nonneg n))
    · have h1 := rt_ratSum_sub_abs_le _ (fun k => twoPowInv (k + 1)) hterm hnm
      have h2 := rt_ratSum_twoPowInv_tail hnm
      have h3 := Rat.le_trans (Rat.le_trans h1 h2) (r_self_le_add (rt_twoPowInv_nonneg m))
      rwa [Rat.add_comm] at h3

private noncomputable def rtLog1m (r : Rat) (hr0 : 0 ≤ r) (hr : r ≤ 1 / 2) : CReal :=
  Quotient.mk RegSeq.setoid (rtLog1mSeq r hr0 hr)

private theorem rtLog1m_approx (r : Rat) (hr0 : 0 ≤ r) (hr : r ≤ 1 / 2) (n : Nat) :
    CReal.ofRat (ratSum (fun k => r ^ (k + 1) / ((k + 1 : Nat) : Rat)) n - twoPowInv n) ≤
      rtLog1m r hr0 hr ∧
    rtLog1m r hr0 hr ≤
      CReal.ofRat (ratSum (fun k => r ^ (k + 1) / ((k + 1 : Nat) : Rat)) n + twoPowInv n) := by
  have hb : CReal.inBall (rtLog1m r hr0 hr)
      ⟨(rtLog1mSeq r hr0 hr).approx n, twoPowInv n, rt_twoPowInv_nonneg n⟩ := by
    unfold rtLog1m
    apply CReal.inBall_of_approx
    intro m; rw [Rat.add_comm]; exact (rtLog1mSeq r hr0 hr).regular m n
  exact hb

private theorem rtLog1m_half_eq_cLog2 (hR : RealRefSpec) :
    rtLog1m (1 / 2) r_half_nn Rat.le_refl = cLog2 := by
  have hterm : ∀ k : Nat, (1 / 2 : Rat) ^ (k + 1) / ((k + 1 : Nat) : Rat) =
      (1 : Rat) / (((k + 1 : Nat) : Rat) * (2 : Rat) ^ (k + 1)) := fun k => by
    rw [rt_half_pow_eq]; unfold twoPowInv
    rw [Rat.div_def, Rat.div_def, Rat.div_def, Rat.inv_mul_rev, Rat.one_mul, Rat.one_mul,
      Rat.mul_comm]
  have hdiff : ∀ n : Nat,
      CReal.ofRat (-(2 * twoPowInv n)) ≤ rtLog1m (1 / 2) r_half_nn Rat.le_refl - cLog2 ∧
      rtLog1m (1 / 2) r_half_nn Rat.le_refl - cLog2 ≤ CReal.ofRat (2 * twoPowInv n) := fun n => by
    have h1 := rtLog1m_approx (1 / 2) r_half_nn Rat.le_refl n
    have h2 := hR.cLog2_approx n
    let S := ratSum (fun k => (1 : Rat) / (((k + 1 : Nat) : Rat) * (2 : Rat) ^ (k + 1))) n
    have hsum : ratSum (fun k => (1 / 2 : Rat) ^ (k + 1) / ((k + 1 : Nat) : Rat)) n = S :=
      rt_ratSum_congr fun k _ => hterm k
    rw [hsum] at h1
    have hlo : CReal.ofRat (-(2 * twoPowInv n)) ≤
        CReal.ofRat (S - twoPowInv n) - CReal.ofRat (S + twoPowInv n) := by
      rw [← CReal.ofRat_sub]; apply (CReal.ofRat_le_iff _ _).mpr
      rw [r_two_mul, Rat.neg_add, Rat.sub_eq_add_neg, Rat.sub_eq_add_neg, Rat.neg_add,
        show S + -twoPowInv n + (-S + -twoPowInv n) =
          -twoPowInv n + -twoPowInv n + (S + -S) by ac_rfl,
        Rat.add_neg_cancel, Rat.add_zero]
      exact Rat.le_refl
    have hhi : CReal.ofRat (S + twoPowInv n) - CReal.ofRat (S - twoPowInv n) ≤
        CReal.ofRat (2 * twoPowInv n) := by
      rw [← CReal.ofRat_sub]; apply (CReal.ofRat_le_iff _ _).mpr
      rw [r_two_mul, Rat.sub_eq_add_neg, Rat.sub_eq_add_neg, Rat.neg_add, Rat.neg_neg,
        show S + twoPowInv n + (-S + twoPowInv n) =
          twoPowInv n + twoPowInv n + (S + -S) by ac_rfl,
        Rat.add_neg_cancel, Rat.add_zero]
      exact Rat.le_refl
    exact ⟨CReal.le_trans hlo (cr_sub_le_sub h1.1 h2.2),
           CReal.le_trans (cr_sub_le_sub h1.2 h2.1) hhi⟩
  exact CReal.le_antisymm
    (CReal.le_of_forall_add_twoPowInv (C := 2) (by decide) fun n =>
      cr_le_add_of_sub_le (hdiff n).2)
    (CReal.le_of_forall_add_twoPowInv (C := 2) (by decide) fun n =>
      cr_le_of_ofRat_sub_le (hdiff n).1)

private theorem rtLog1m_double (hR : RealRefSpec) {r : Rat} (hr0 : 0 ≤ r) (hr : r ≤ 1 / 2) :
    have hr2_0 : 0 ≤ r * r := Rat.mul_nonneg hr0 hr0
    have hr2_le : r * r ≤ 1 / 2 := by
      have h1 := r_mul_le_mul hr hr hr0 r_half_nn
      rw [r_half_sq] at h1; exact Rat.le_trans h1 r_quarter_le_half
    CReal.ofRat 2 * rtLog1m r hr0 hr =
      CReal.ofRat 2 * cAtanhHalf (CReal.ofRat r) + rtLog1m (r * r) hr2_0 hr2_le := by
  have hr2_0 : 0 ≤ r * r := Rat.mul_nonneg hr0 hr0
  have hr2_le : r * r ≤ 1 / 2 := by
    have h1 := r_mul_le_mul hr hr hr0 r_half_nn
    rw [r_half_sq] at h1; exact Rat.le_trans h1 r_quarter_le_half
  have hsum_eq : ∀ N : Nat,
      2 * ratSum (fun k => r ^ (k + 1) / ((k + 1 : Nat) : Rat)) (2 * N) =
      2 * ratSum (fun j => r ^ (2 * j + 1) / ((2 * j + 1 : Nat) : Rat)) N +
      ratSum (fun j => (r * r) ^ (j + 1) / ((j + 1 : Nat) : Rat)) N := by
    intro N; induction N with
    | zero =>
      change (2 : Rat) * 0 = 2 * 0 + 0; rw [Rat.mul_zero, Rat.add_zero]
    | succ k ih =>
      rw [nat_two_mul_succ k, ratSum, ratSum, ratSum, ratSum]
      have hpow : (r * r) ^ (k + 1) = r ^ (2 * k + 1 + 1) := by
        clear ih; induction k with
        | zero => rw [Rat.pow_one, Rat.pow_succ, Rat.pow_one]
        | succ j ihj =>
          rw [Rat.pow_succ (r * r), ihj,
            show 2 * (j + 1) + 1 + 1 = (2 * j + 1 + 1) + 2 by
              rw [nat_two_mul_succ j, Nat.add_assoc (2 * j + 1) 1 1, Nat.add_assoc (2 * j + 1) 1 2,
                Nat.add_comm 1 2, ← Nat.add_assoc (2 * j + 1)],
            rt_rat_pow_add r (2 * j + 1 + 1) 2]
          congr 1; rw [Rat.pow_succ r 1, Rat.pow_one]
      have hden : ((2 * k + 1 + 1 : Nat) : Rat) = 2 * ((k + 1 : Nat) : Rat) := by
        rw [← nat_two_mul_succ k, Rat.natCast_mul]; rfl
      have hterm2 : 2 * (r ^ (2 * k + 1 + 1) / ((2 * k + 1 + 1 : Nat) : Rat)) =
          (r * r) ^ (k + 1) / ((k + 1 : Nat) : Rat) := by
        rw [← hpow, hden, Rat.div_def, Rat.div_def, Rat.inv_mul_rev,
          show 2 * ((r * r) ^ (k + 1) * (((k + 1 : Nat) : Rat)⁻¹ * 2⁻¹)) =
            (r * r) ^ (k + 1) * ((k + 1 : Nat) : Rat)⁻¹ * (2 * 2⁻¹) by ac_rfl,
          Rat.mul_inv_cancel 2 (by decide), Rat.mul_one]
      rw [Rat.mul_add, Rat.mul_add, ih, hterm2, Rat.mul_add]; ac_rfl
  have hdiffN : ∀ N : Nat,
      CReal.ofRat (-(7 * twoPowInv N)) ≤
        CReal.ofRat 2 * rtLog1m r hr0 hr -
          (CReal.ofRat 2 * cAtanhHalf (CReal.ofRat r) + rtLog1m (r * r) hr2_0 hr2_le) ∧
      CReal.ofRat 2 * rtLog1m r hr0 hr -
          (CReal.ofRat 2 * cAtanhHalf (CReal.ofRat r) + rtLog1m (r * r) hr2_0 hr2_le) ≤
        CReal.ofRat (7 * twoPowInv N) := fun N => by
    have h1 := rtLog1m_approx r hr0 hr (2 * N)
    have h2 := hR.cAtanhHalf_ofRat_approx (q := r) (by rwa [Rat.abs_of_nonneg hr0]) N
    dsimp only at h2
    have h3 := rtLog1m_approx (r * r) hr2_0 hr2_le N
    have hanti := rt_twoPowInv_anti (show N ≤ 2 * N by
      rw [Nat.two_mul]; exact Nat.le_add_left N N)
    have hs := hsum_eq N
    have h2nn : (0 : CReal) ≤ CReal.ofRat 2 := (CReal.ofRat_le_iff 0 2).mpr (by decide)
    have h1L := CReal.mul_le_mul_of_nonneg_left h1.1 h2nn
    have h1R := CReal.mul_le_mul_of_nonneg_left h1.2 h2nn
    have h2L := CReal.mul_le_mul_of_nonneg_left h2.1 h2nn
    have h2R := CReal.mul_le_mul_of_nonneg_left h2.2 h2nn
    rw [← CReal.ofRat_mul] at h1L h1R h2L h2R
    have hsumL := cr_add_le h2L h3.1
    have hsumR := cr_add_le h2R h3.2
    rw [← CReal.ofRat_add] at hsumL hsumR
    let S1 := ratSum (fun k => r ^ (k + 1) / ((k + 1 : Nat) : Rat)) (2 * N)
    let S2 := ratSum (fun j => r ^ (2 * j + 1) / ((2 * j + 1 : Nat) : Rat)) N
    let S3 := ratSum (fun j => (r * r) ^ (j + 1) / ((j + 1 : Nat) : Rat)) N
    have h2anti : 2 * twoPowInv (2 * N) ≤ 2 * twoPowInv N :=
      Rat.mul_le_mul_of_nonneg_left hanti (by decide)
    have h7eq :
        (7 : Rat) * twoPowInv N = 2 * twoPowInv N + 2 * (2 * twoPowInv N) + twoPowInv N := by
      rw [← Rat.mul_assoc 2 2, r_nmul 2 2 4 rfl, ← Rat.add_mul, r_nadd 2 4 6 rfl,
        show (6 : Rat) * twoPowInv N + twoPowInv N = 6 * twoPowInv N + 1 * twoPowInv N by
          rw [Rat.one_mul], ← Rat.add_mul, r_nadd 6 1 7 rfl]
    have hlo : CReal.ofRat (-(7 * twoPowInv N)) ≤
        CReal.ofRat (2 * (S1 - twoPowInv (2 * N))) -
        CReal.ofRat (2 * (S2 + 2 * twoPowInv N) + (S3 + twoPowInv N)) := by
      rw [← CReal.ofRat_sub]; apply (CReal.ofRat_le_iff _ _).mpr
      rw [r_mul_sub, Rat.mul_add 2 S2, show 2 * S1 = 2 * S2 + S3 from hs,
        Rat.sub_eq_add_neg, Rat.sub_eq_add_neg, Rat.neg_add, Rat.neg_add, Rat.neg_add,
        show 2 * S2 + S3 + -(2 * twoPowInv (2 * N)) +
            (-(2 * S2) + -(2 * (2 * twoPowInv N)) + (-S3 + -twoPowInv N)) =
          -(2 * twoPowInv (2 * N)) + -(2 * (2 * twoPowInv N)) + -twoPowInv N +
            (2 * S2 + -(2 * S2)) + (S3 + -S3) by ac_rfl,
        Rat.add_neg_cancel, Rat.add_neg_cancel, Rat.add_zero, Rat.add_zero,
        h7eq, Rat.neg_add, Rat.neg_add]
      exact r_add_le (r_add_le (Rat.neg_le_neg h2anti) Rat.le_refl) Rat.le_refl
    have hhi : CReal.ofRat (2 * (S1 + twoPowInv (2 * N))) -
        CReal.ofRat (2 * (S2 - 2 * twoPowInv N) + (S3 - twoPowInv N)) ≤
        CReal.ofRat (7 * twoPowInv N) := by
      rw [← CReal.ofRat_sub]; apply (CReal.ofRat_le_iff _ _).mpr
      rw [Rat.mul_add 2 S1, r_mul_sub, show 2 * S1 = 2 * S2 + S3 from hs,
        Rat.sub_eq_add_neg, Rat.sub_eq_add_neg, Rat.sub_eq_add_neg,
        Rat.neg_add, Rat.neg_add, Rat.neg_add, Rat.neg_neg, Rat.neg_neg,
        show 2 * S2 + S3 + 2 * twoPowInv (2 * N) +
            (-(2 * S2) + 2 * (2 * twoPowInv N) + (-S3 + twoPowInv N)) =
          2 * twoPowInv (2 * N) + 2 * (2 * twoPowInv N) + twoPowInv N +
            (2 * S2 + -(2 * S2)) + (S3 + -S3) by ac_rfl,
        Rat.add_neg_cancel, Rat.add_neg_cancel, Rat.add_zero, Rat.add_zero, h7eq]
      exact r_add_le (r_add_le h2anti Rat.le_refl) Rat.le_refl
    exact ⟨CReal.le_trans hlo (cr_sub_le_sub h1L hsumR),
           CReal.le_trans (cr_sub_le_sub h1R hsumL) hhi⟩
  exact CReal.le_antisymm
    (CReal.le_of_forall_add_twoPowInv (C := 7) (by decide) fun N =>
      cr_le_add_of_sub_le (hdiffN N).2)
    (CReal.le_of_forall_add_twoPowInv (C := 7) (by decide) fun N =>
      cr_le_of_ofRat_sub_le (hdiffN N).1)

private theorem rtLog1m_bounds (r : Rat) (hr0 : 0 ≤ r) (hr : r ≤ 1 / 2) :
    (0 : CReal) ≤ rtLog1m r hr0 hr ∧ rtLog1m r hr0 hr ≤ 1 := by
  have happrox := rtLog1m_approx r hr0 hr
  constructor
  · exact rt_ge_of_ratSum_ge (C := 1) (by decide)
      (fun M => by simpa [Rat.one_mul] using happrox M) (N := 0) (L := 0) fun M _ =>
        rt_ratSum_nonneg fun k _ => by
          rw [Rat.div_def]
          have hkpos : (0 : Rat) < (k : Rat) + 1 := by
            rw [← show ((1 : Nat) : Rat) = 1 from rfl, ← Rat.natCast_add]
            exact Rat.natCast_pos.mpr (Nat.succ_pos k)
          exact Rat.mul_nonneg (Rat.pow_nonneg hr0) (Rat.le_of_lt (Rat.inv_pos.mpr hkpos))
  · exact rt_le_of_ratSum_le (C := 1) (by decide)
      (fun M => by simpa [Rat.one_mul] using happrox M) (N := 0) (U := 1) fun M _ => by
        have h1 : ratSum (fun k => r ^ (k + 1) / ((k : Rat) + 1)) M ≤
            ratSum (fun k => twoPowInv (k + 1)) M := by
          apply rt_ratSum_le_ratSum; intro k _
          rw [← show ((1 : Nat) : Rat) = 1 from rfl, ← Rat.natCast_add]
          have h1' : r ^ (k + 1) / ((k + 1 : Nat) : Rat) ≤ r ^ (k + 1) / 1 :=
            rt_rat_div_le_div_left (Rat.pow_nonneg hr0) (by decide)
              (Rat.natCast_le_natCast.mpr (Nat.succ_pos k))
          rw [r_div_one] at h1'
          have h2' : r ^ (k + 1) ≤ twoPowInv (k + 1) := by
            rw [← rt_half_pow_eq]; exact rt_rat_pow_le_pow hr0 hr (k + 1)
          exact Rat.le_trans h1' h2'
        rw [rt_ratSum_twoPowInv_succ] at h1
        exact Rat.le_trans h1 (r_sub_le_self (rt_twoPowInv_nonneg M))

private noncomputable def rtSeqX : Nat → Rat
  | 0 => 1 / 2
  | m + 1 => rtSeqX m * rtSeqX m

private theorem rtSeqX_bounds (m : Nat) : 0 ≤ rtSeqX m ∧ rtSeqX m ≤ 1 / 2 := by
  induction m with
  | zero => exact ⟨r_half_nn, Rat.le_refl⟩
  | succ k ih =>
    dsimp only [rtSeqX] at ih ⊢
    have h1 := r_mul_le_mul ih.2 ih.2 ih.1 r_half_nn
    rw [r_half_sq] at h1
    exact ⟨Rat.mul_nonneg ih.1 ih.1, Rat.le_trans h1 r_quarter_le_half⟩

private theorem rt_creal_pow_two_pow_unbdd {u : CReal} (hu : 1 < u) (K : Nat) :
    ∃ m : Nat, CReal.ofRat (K : Rat) < u ^ (2 ^ m) := by
  have hd : (0 : CReal) < u - 1 := cr_sub_pos hu
  obtain ⟨B, _, _, hBhi⟩ := rt_creal_exists_nat_bound (u - 1)⁻¹
  let m : Nat := (K + 1) * B + 1
  refine ⟨m, ?_⟩
  have hbern := rt_bernoulli_creal hd.1 (2 ^ m)
  rw [show (1 : CReal) + (u - 1) = u by rw [CReal.add_comm, cr_sub_add_cancel]] at hbern
  have h1le : 1 ≤ (u - 1) * CReal.ofRat (B : Rat) := by
    have := CReal.mul_le_mul_of_nonneg_left hBhi hd.1
    rwa [CReal.mul_inv_cancel hd.2.symm] at this
  have h2m_gt : (K + 1) * B < 2 ^ m :=
    Nat.lt_trans (Nat.lt_succ_self ((K + 1) * B)) (rt_nat_lt_two_pow m)
  have hmul : CReal.ofRat ((K + 1 : Nat) : Rat) ≤ ((2 ^ m : Nat) : CReal) * (u - 1) := by
    have h1 : CReal.ofRat (((K + 1) * B : Nat) : Rat) ≤ ((2 ^ m : Nat) : CReal) :=
      (CReal.ofRat_le_iff _ _).mpr (Rat.natCast_le_natCast.mpr (Nat.le_of_lt h2m_gt))
    have h2 := CReal.mul_le_mul_of_nonneg_right h1 hd.1
    have h3 : CReal.ofRat ((K + 1 : Nat) : Rat) ≤
        CReal.ofRat (((K + 1) * B : Nat) : Rat) * (u - 1) := by
      rw [Rat.natCast_mul, CReal.ofRat_mul, CReal.mul_assoc,
        CReal.mul_comm (CReal.ofRat (B : Rat))]
      have := CReal.mul_le_mul_of_nonneg_left (c := CReal.ofRat ((K + 1 : Nat) : Rat)) h1le
        ((CReal.ofRat_le_iff 0 ((K + 1 : Nat) : Rat)).mpr Rat.natCast_nonneg)
      rwa [CReal.mul_one] at this
    exact CReal.le_trans h3 h2
  have hKlt : CReal.ofRat (K : Rat) < 1 + CReal.ofRat ((K + 1 : Nat) : Rat) := by
    rw [Rat.natCast_add, show ((1 : Nat) : Rat) = 1 from rfl, CReal.ofRat_add, CReal.ofRat_one]
    have h1 := cr_add_lt_add_left (CReal.ofRat (K : Rat)) CReal.zero_lt_one
    rw [CReal.add_zero] at h1
    have h2 := CReal.add_le_add_left (1 : CReal) h1.1
    have h0 := cr_add_lt_add_right (CReal.ofRat (K : Rat)) CReal.zero_lt_one
    rw [CReal.zero_add] at h0
    exact cr_lt_of_lt_of_le h0 h2
  exact cr_lt_of_lt_of_le hKlt (CReal.le_trans (CReal.add_le_add_left 1 hmul) hbern)

private theorem rt_creal_inv_pow_mul_pow {x : CReal} (hx : x ≠ 0) (n : Nat) :
    x⁻¹ ^ n * x ^ n = 1 := by
  induction n with
  | zero => change (1 : CReal) * 1 = 1; rw [CReal.mul_one]
  | succ j ih =>
    change (x⁻¹ * x⁻¹ ^ j) * (x * x ^ j) = 1
    rw [show (x⁻¹ * x⁻¹ ^ j) * (x * x ^ j) = (x⁻¹ * x) * (x⁻¹ ^ j * x ^ j) by ac_rfl,
      CReal.inv_mul_cancel hx, ih, CReal.mul_one]

private theorem rt_creal_pow_nonneg {x : CReal} (hx : 0 ≤ x) (n : Nat) : 0 ≤ x ^ n := by
  induction n with
  | zero => exact CReal.zero_lt_one.1
  | succ j ih => exact CReal.mul_nonneg hx ih

private theorem rt_creal_not_lt_of_le {x y : CReal} (h1 : x ≤ y) (h2 : y < x) : False :=
  h2.2 (CReal.le_antisymm h2.1 h1)

public theorem rt_cExp_cLog2 (hR : RealRefSpec) : cExp cLog2 = CReal.ofRat 2 := by
  let a : Nat → CReal := fun m =>
    CReal.ofRat (1 - rtSeqX m) * cExp (rtLog1m (rtSeqX m) (rtSeqX_bounds m).1 (rtSeqX_bounds m).2)
  have ha_sq : ∀ m : Nat, a m * a m = a (m + 1) := fun m => by
    dsimp only [a]
    have hx := rtSeqX_bounds m
    have hdbl := rtLog1m_double hR hx.1 hx.2
    have hm1 : CReal.ofRat (-(1 / 2)) ≤ CReal.ofRat (rtSeqX m) :=
      (CReal.ofRat_le_iff _ _).mpr (Rat.le_trans r_neg_half_le_zero hx.1)
    have hm2 : CReal.ofRat (rtSeqX m) ≤ CReal.ofRat (1 / 2) := (CReal.ofRat_le_iff _ _).mpr hx.2
    have hexp2 : cExp (rtLog1m (rtSeqX m) hx.1 hx.2) * cExp (rtLog1m (rtSeqX m) hx.1 hx.2) =
        ((1 + CReal.ofRat (rtSeqX m)) / (1 - CReal.ofRat (rtSeqX m))) *
          cExp (rtLog1m (rtSeqX (m + 1)) (rtSeqX_bounds (m + 1)).1 (rtSeqX_bounds (m + 1)).2) := by
      rw [← rt_cExp_add hR, ← cr_two_mul, hdbl, rt_cExp_add hR, rt_cExp_two_cAtanhHalf hR hm1 hm2]
      rfl
    have hne : 1 - CReal.ofRat (rtSeqX m) ≠ 0 := by
      have hlt : CReal.ofRat (rtSeqX m) < 1 :=
        (CReal.ofRat_lt_iff _ 1).mpr (r_lt_of_le_of_lt hx.2 r_half_lt1)
      exact (cr_sub_pos hlt).2.symm
    have h1mx : CReal.ofRat (1 - rtSeqX m) = 1 - CReal.ofRat (rtSeqX m) := by
      rw [CReal.ofRat_sub, CReal.ofRat_one]
    have h1mx2 : CReal.ofRat (1 - rtSeqX (m + 1)) =
        (1 - CReal.ofRat (rtSeqX m)) * (1 + CReal.ofRat (rtSeqX m)) := by
      change CReal.ofRat (1 - rtSeqX m * rtSeqX m) = _
      rw [CReal.ofRat_sub, CReal.ofRat_one, CReal.ofRat_mul, CReal.sub_mul, CReal.one_mul,
        CReal.mul_add, CReal.mul_one, CReal.sub_eq_add_neg, CReal.sub_eq_add_neg, CReal.neg_add,
        show 1 + CReal.ofRat (rtSeqX m) +
            (-CReal.ofRat (rtSeqX m) + -(CReal.ofRat (rtSeqX m) * CReal.ofRat (rtSeqX m))) =
          1 + -(CReal.ofRat (rtSeqX m) * CReal.ofRat (rtSeqX m)) +
            (CReal.ofRat (rtSeqX m) + -CReal.ofRat (rtSeqX m)) by ac_rfl,
        CReal.add_neg_cancel, CReal.add_zero]
    rw [h1mx2]
    calc
      CReal.ofRat (1 - rtSeqX m) * cExp (rtLog1m (rtSeqX m) hx.1 hx.2) *
          (CReal.ofRat (1 - rtSeqX m) * cExp (rtLog1m (rtSeqX m) hx.1 hx.2))
        = (1 - CReal.ofRat (rtSeqX m)) * (1 - CReal.ofRat (rtSeqX m)) *
          (cExp (rtLog1m (rtSeqX m) hx.1 hx.2) * cExp (rtLog1m (rtSeqX m) hx.1 hx.2)) := by
            rw [h1mx]; ac_rfl
      _ = (1 - CReal.ofRat (rtSeqX m)) * (1 - CReal.ofRat (rtSeqX m)) *
          (((1 + CReal.ofRat (rtSeqX m)) / (1 - CReal.ofRat (rtSeqX m))) *
            cExp (rtLog1m (rtSeqX (m + 1)) (rtSeqX_bounds (m + 1)).1
              (rtSeqX_bounds (m + 1)).2)) := by rw [hexp2]
      _ = (1 - CReal.ofRat (rtSeqX m)) * (1 + CReal.ofRat (rtSeqX m)) *
          cExp (rtLog1m (rtSeqX (m + 1)) (rtSeqX_bounds (m + 1)).1 (rtSeqX_bounds (m + 1)).2) := by
            rw [CReal.div_eq_mul_inv,
              show (1 - CReal.ofRat (rtSeqX m)) * (1 - CReal.ofRat (rtSeqX m)) *
                  ((1 + CReal.ofRat (rtSeqX m)) * (1 - CReal.ofRat (rtSeqX m))⁻¹ *
                    cExp (rtLog1m (rtSeqX (m + 1)) (rtSeqX_bounds (m + 1)).1
                      (rtSeqX_bounds (m + 1)).2)) =
                (1 - CReal.ofRat (rtSeqX m)) * (1 + CReal.ofRat (rtSeqX m)) *
                  cExp (rtLog1m (rtSeqX (m + 1)) (rtSeqX_bounds (m + 1)).1
                    (rtSeqX_bounds (m + 1)).2) *
                  ((1 - CReal.ofRat (rtSeqX m)) * (1 - CReal.ofRat (rtSeqX m))⁻¹) by ac_rfl,
              CReal.mul_inv_cancel hne, CReal.mul_one]
  have ha_pow : ∀ m : Nat, (a 0) ^ (2 ^ m) = a m := fun m => by
    induction m with
    | zero => change a 0 * 1 = a 0; rw [CReal.mul_one]
    | succ k ih =>
      rw [Nat.pow_succ, Nat.mul_two]
      change CReal.pow (a 0) (2 ^ k + 2 ^ k) = a (k + 1)
      rw [CReal.pow_add]
      change (a 0) ^ (2 ^ k) * (a 0) ^ (2 ^ k) = a (k + 1)
      rw [ih, ha_sq]
  have ha_bnd : ∀ m : Nat, CReal.ofRat (1 / 2) ≤ a m ∧ a m ≤ CReal.ofRat 3 := fun m => by
    dsimp only [a]; have hx := rtSeqX_bounds m
    have hL := rtLog1m_bounds (rtSeqX m) hx.1 hx.2
    have hE1 : 1 ≤ cExp (rtLog1m (rtSeqX m) hx.1 hx.2) := by
      have := rt_cExp_mono hR hL.1; rwa [rt_cExp_zero hR] at this
    have hE3 : cExp (rtLog1m (rtSeqX m) hx.1 hx.2) ≤ CReal.ofRat 3 :=
      CReal.le_trans (rt_cExp_mono hR hL.2) (rt_cExp_one_le_three hR)
    have h1x_loQ : (1 / 2 : Rat) ≤ 1 - rtSeqX m := by
      have h1 := r_sub_le_sub (a := (1 : Rat)) (b := 1) Rat.le_refl hx.2
      rwa [r_one_sub_half] at h1
    have h1x_lo : CReal.ofRat (1 / 2) ≤ CReal.ofRat (1 - rtSeqX m) :=
      (CReal.ofRat_le_iff _ _).mpr h1x_loQ
    have h1x_hi : CReal.ofRat (1 - rtSeqX m) ≤ 1 :=
      (CReal.ofRat_le_iff _ _).mpr (r_sub_le_self hx.1)
    have h1x_nn : (0 : CReal) ≤ CReal.ofRat (1 - rtSeqX m) :=
      (CReal.ofRat_le_iff 0 _).mpr (Rat.le_trans r_half_nn h1x_loQ)
    constructor
    · have := CReal.mul_le_mul_of_nonneg_left hE1 h1x_nn
      rw [CReal.mul_one] at this; exact CReal.le_trans h1x_lo this
    · have h1 := CReal.mul_le_mul_of_nonneg_left hE3 h1x_nn
      have h2 := CReal.mul_le_mul_of_nonneg_right h1x_hi ((CReal.ofRat_le_iff 0 3).mpr (by decide))
      rw [CReal.one_mul] at h2; exact CReal.le_trans h1 h2
  have hhalf2 : CReal.ofRat (1 / 2) * CReal.ofRat 2 = 1 := by
    rw [← CReal.ofRat_mul, r_half_mul_two]; rfl
  have ha0_eq1 : a 0 = 1 := by
    rcases CReal.le_total (a 0) 1 with hle | hge
    · by_cases heq : a 0 = 1
      · exact heq
      · exfalso
        have ha0_pos : (0 : CReal) < a 0 := cr_lt_of_lt_of_le cr_ofRat_half_pos (ha_bnd 0).1
        have hinv_gt1 : 1 < (a 0)⁻¹ := by
          have h := CReal.mul_lt_mul_of_pos_right ⟨hle, heq⟩ (rt_creal_inv_pos ha0_pos)
          rwa [CReal.mul_inv_cancel ha0_pos.2.symm, CReal.one_mul] at h
        obtain ⟨m, hm⟩ := rt_creal_pow_two_pow_unbdd hinv_gt1 2
        have hprod1 := rt_creal_inv_pow_mul_pow ha0_pos.2.symm (2 ^ m)
        rw [ha_pow m] at hprod1
        have hnn := rt_creal_pow_nonneg (rt_creal_inv_pos ha0_pos).1 (2 ^ m)
        have h1 := CReal.mul_le_mul_of_nonneg_left (ha_bnd m).1 hnn
        rw [hprod1] at h1
        have h2m := CReal.mul_le_mul_of_nonneg_right h1 ((CReal.ofRat_le_iff 0 2).mpr (by decide))
        rw [CReal.mul_assoc, hhalf2, CReal.mul_one, CReal.one_mul] at h2m
        exact rt_creal_not_lt_of_le h2m hm
    · by_cases heq : 1 = a 0
      · exact heq.symm
      · exfalso
        obtain ⟨m, hm⟩ := rt_creal_pow_two_pow_unbdd ⟨hge, heq⟩ 3
        rw [ha_pow m] at hm
        exact rt_creal_not_lt_of_le (ha_bnd m).2 hm
  have hhalf : a 0 = CReal.ofRat (1 / 2) * cExp cLog2 := by
    change CReal.ofRat (1 - 1 / 2) * cExp (rtLog1m (1 / 2) _ _) = _
    rw [r_one_sub_half, rtLog1m_half_eq_cLog2 hR]
  rw [hhalf] at ha0_eq1
  have h2 := congrArg (CReal.ofRat 2 * ·) ha0_eq1
  rw [← CReal.mul_assoc, CReal.mul_comm (CReal.ofRat 2), hhalf2, CReal.one_mul, CReal.mul_one] at h2
  exact h2

/-! ## 4. `cExp (cLog x) = x`, Derived `cLog` Laws, & `cAtanh` Laws -/

public theorem rt_cExp_int_mul_cLog2 (hR : RealRefSpec) (k : Int) :
    cExp (CReal.ofRat (k : Rat) * cLog2) = CReal.ofRat ((2 : Rat) ^ k) := by
  cases k with
  | ofNat n =>
    simp only [Int.ofNat_eq_natCast, Rat.intCast_natCast, Rat.zpow_natCast]
    rw [rt_cExp_nat_mul hR, rt_cExp_cLog2 hR, CReal.ofRat_pow_grind]
  | negSucc n =>
    have heq : (Int.negSucc n : Rat) = -((n + 1 : Nat) : Rat) := by
      rw [Int.negSucc_eq, Rat.intCast_neg, Rat.intCast_add, Rat.intCast_natCast, Rat.natCast_add]
      rfl
    rw [heq, CReal.ofRat_neg, CReal.neg_mul, rt_cExp_neg hR, rt_cExp_nat_mul hR,
      rt_cExp_cLog2 hR, ← CReal.ofRat_pow_grind, ← CReal.ofRat_inv]
    rfl

public theorem rt_cExp_cLog (hR : RealRefSpec) {x : CReal} (hx : (0 : CReal) < x) :
    cExp (cLog x) = x := by
  obtain ⟨k, hm1, hm2, hlog⟩ := hR.cLog_spec hx
  let m : CReal := x * CReal.ofRat ((2 : Rat) ^ (-k))
  have hm_lo : CReal.ofRat (1 / 2) ≤ m := hm1
  have hm_hi : m ≤ CReal.ofRat 2 := hm2
  have hhalf_pos : (0 : CReal) < CReal.ofRat (1 / 2) := cr_ofRat_half_pos
  let u : CReal := (m - 1) / (m + 1)
  have hmp1_pos : (0 : CReal) < m + 1 :=
    cr_lt_of_lt_of_le cr_ofRat_half_pos
      (CReal.le_trans hm_lo (by have h := CReal.add_le_add_left m CReal.zero_lt_one.1
                                rwa [CReal.add_zero] at h))
  have hu_bnd : CReal.ofRat (-(1 / 2)) ≤ u ∧ u ≤ CReal.ofRat (1 / 2) := by
    have hinv := rt_creal_inv_pos hmp1_pos
    have hlo_m : -(CReal.ofRat (1 / 2) * (m + 1)) ≤ m - 1 := by
      have h1 : CReal.ofRat (1 / 2) * (m + 1) + (m - 1) =
          CReal.ofRat (3 / 2) * m - CReal.ofRat (1 / 2) := by
        have h32 : CReal.ofRat (1 / 2) + 1 = CReal.ofRat (3 / 2) := by
          rw [← CReal.ofRat_one, ← CReal.ofRat_add, Rat.add_comm, r_one_add_half]
        have h12 : CReal.ofRat (1 / 2) - 1 = -CReal.ofRat (1 / 2) := by
          rw [← CReal.ofRat_one, ← CReal.ofRat_sub, ← CReal.ofRat_neg, r_half_sub_one]
        rw [CReal.mul_add, CReal.mul_one, ← h32, CReal.add_mul, CReal.one_mul,
          CReal.sub_eq_add_neg, CReal.sub_eq_add_neg,
          show CReal.ofRat (1 / 2) * m + CReal.ofRat (1 / 2) + (m + -1) =
            CReal.ofRat (1 / 2) * m + m + (CReal.ofRat (1 / 2) - 1) by
              rw [CReal.sub_eq_add_neg]; ac_rfl,
          h12]
      have h2 : (0 : CReal) ≤ CReal.ofRat (3 / 2) * m - CReal.ofRat (1 / 2) := by
        have h32p : (0 : CReal) ≤ CReal.ofRat (3 / 2) :=
          (CReal.ofRat_le_iff 0 (3 / 2)).mpr (r_qnn 3 2 rfl)
        have hmul := CReal.mul_le_mul_of_nonneg_left hm_lo h32p
        rw [← CReal.ofRat_mul, r_qmul 3 2 1 2 3 4 rfl rfl rfl rfl] at hmul
        have h34 : CReal.ofRat (1 / 2) ≤ CReal.ofRat (3 / 4) :=
          (CReal.ofRat_le_iff _ _).mpr (r_qle 1 2 3 4 rfl rfl rfl)
        exact CReal.sub_nonneg_iff.mpr (CReal.le_trans h34 hmul)
      rw [← h1] at h2
      have h3 := CReal.add_le_add_left (-(CReal.ofRat (1 / 2) * (m + 1))) h2
      rwa [CReal.add_zero, ← CReal.add_assoc, CReal.neg_add_cancel, CReal.zero_add] at h3
    have hhi_m : m - 1 ≤ CReal.ofRat (1 / 2) * (m + 1) := by
      have h1 : CReal.ofRat (1 / 2) * (m + 1) - (m - 1) =
          CReal.ofRat (3 / 2) - CReal.ofRat (1 / 2) * m := by
        have h32 : CReal.ofRat (1 / 2) + 1 = CReal.ofRat (3 / 2) := by
          rw [← CReal.ofRat_one, ← CReal.ofRat_add, Rat.add_comm, r_one_add_half]
        have h12 : CReal.ofRat (1 / 2) - 1 = -CReal.ofRat (1 / 2) := by
          rw [← CReal.ofRat_one, ← CReal.ofRat_sub, ← CReal.ofRat_neg, r_half_sub_one]
        rw [CReal.mul_add, CReal.mul_one, CReal.sub_eq_add_neg, cr_neg_sub, CReal.sub_eq_add_neg,
          show CReal.ofRat (1 / 2) * m + CReal.ofRat (1 / 2) + (1 + -m) =
            (CReal.ofRat (1 / 2) + 1) + (CReal.ofRat (1 / 2) - 1) * m by
              rw [CReal.sub_mul, CReal.one_mul, CReal.sub_eq_add_neg]; ac_rfl,
          h32, h12, CReal.neg_mul, ← CReal.sub_eq_add_neg]
      have h2 : CReal.ofRat (1 / 2) * m ≤ 1 := by
        have hmul := CReal.mul_le_mul_of_nonneg_left hm_hi hhalf_pos.1
        rw [← CReal.ofRat_mul, r_half_mul_two, CReal.ofRat_one] at hmul
        exact hmul
      have h13 : (1 : CReal) ≤ CReal.ofRat (3 / 2) := by
        have hq : (1 : Rat) ≤ 3 / 2 := by
          have h := r_qle 1 1 3 2 rfl rfl rfl; rwa [r_div_one] at h
        exact (CReal.ofRat_le_iff 1 (3 / 2)).mpr hq
      exact CReal.sub_nonneg_iff.mp (h1 ▸ CReal.sub_nonneg_iff.mpr (CReal.le_trans h2 h13))
    have h1 := CReal.mul_le_mul_of_nonneg_right hlo_m hinv.1
    have h2 := CReal.mul_le_mul_of_nonneg_right hhi_m hinv.1
    rw [CReal.neg_mul, CReal.mul_assoc, CReal.mul_inv_cancel hmp1_pos.2.symm, CReal.mul_one] at h1
    rw [CReal.mul_assoc, CReal.mul_inv_cancel hmp1_pos.2.symm, CReal.mul_one] at h2
    dsimp only [u]; rw [CReal.div_eq_mul_inv]; exact ⟨by rw [CReal.ofRat_neg]; exact h1, h2⟩
  have hquot : (1 + u) / (1 - u) = m := by
    dsimp only [u]; have hne : m + 1 ≠ 0 := hmp1_pos.2.symm
    have h1pu : (1 + (m - 1) / (m + 1)) * (m + 1) = CReal.ofRat 2 * m := by
      rw [CReal.add_mul, CReal.one_mul, CReal.div_eq_mul_inv, CReal.mul_assoc,
        CReal.inv_mul_cancel hne, CReal.mul_one, CReal.sub_eq_add_neg,
        show m + 1 + (m + -1) = (m + m) + (1 + -1) by ac_rfl,
        CReal.add_neg_cancel, CReal.add_zero, cr_two_mul]
    have h1mu : (1 - (m - 1) / (m + 1)) * (m + 1) = CReal.ofRat 2 := by
      rw [CReal.sub_mul, CReal.one_mul, CReal.div_eq_mul_inv, CReal.mul_assoc,
        CReal.inv_mul_cancel hne, CReal.mul_one, CReal.sub_eq_add_neg, cr_neg_sub,
        CReal.sub_eq_add_neg, show m + 1 + (1 + -m) = (1 + 1) + (m + -m) by ac_rfl,
        CReal.add_neg_cancel, CReal.add_zero,
        show (1 : CReal) + 1 = CReal.ofRat 2 by rw [← CReal.ofRat_one, ← CReal.ofRat_add,
          r_nadd 1 1 2 rfl]]
    have h1mu_ne : 1 - (m - 1) / (m + 1) ≠ 0 := fun h0 => by
      rw [h0, CReal.zero_mul] at h1mu; exact cr_ofRat_two_pos.2 h1mu
    have hEq : (1 + (m - 1) / (m + 1)) * (m + 1) = m * ((1 - (m - 1) / (m + 1)) * (m + 1)) := by
      rw [h1pu, h1mu, CReal.mul_comm]
    have hEq2 := congrArg (· * (m + 1)⁻¹) hEq
    rw [CReal.mul_assoc, CReal.mul_assoc m, CReal.mul_assoc (1 - (m - 1) / (m + 1)),
      CReal.mul_inv_cancel hne, CReal.mul_one, CReal.mul_one] at hEq2
    have hEq3 := congrArg (· * (1 - (m - 1) / (m + 1))⁻¹) hEq2
    rw [← CReal.div_eq_mul_inv, CReal.mul_assoc, CReal.mul_inv_cancel h1mu_ne,
      CReal.mul_one] at hEq3
    exact hEq3
  rw [hlog, rt_cExp_add hR]
  change cExp (CReal.ofRat 2 * cAtanhHalf u) * cExp (CReal.ofRat (k : Rat) * cLog2) = x
  rw [rt_cExp_two_cAtanhHalf hR hu_bnd.1 hu_bnd.2, hquot, rt_cExp_int_mul_cLog2 hR]
  dsimp only [m]
  rw [CReal.mul_assoc, ← CReal.ofRat_mul, ← Rat.zpow_add (by decide : (2 : Rat) ≠ 0),
    Int.add_left_neg, Rat.zpow_zero, CReal.ofRat_one, CReal.mul_one]

public theorem rt_cLog_one (hR : RealRefSpec) : cLog 1 = 0 := by
  apply rt_cExp_inj hR
  rw [rt_cExp_cLog hR CReal.zero_lt_one, rt_cExp_zero hR]

public theorem rt_cLog_two (hR : RealRefSpec) : cLog (CReal.ofRat 2) = cLog2 := by
  apply rt_cExp_inj hR
  rw [rt_cExp_cLog hR cr_ofRat_two_pos, rt_cExp_cLog2 hR]

public theorem rt_cLog_mul (hR : RealRefSpec) {a b : CReal}
    (ha : (0 : CReal) < a) (hb : (0 : CReal) < b) :
    cLog (a * b) = cLog a + cLog b := by
  apply rt_cExp_inj hR
  have hab : (0 : CReal) < a * b := by
    have := CReal.mul_lt_mul_of_pos_left hb ha; rwa [CReal.mul_zero] at this
  rw [rt_cExp_cLog hR hab, rt_cExp_add hR, rt_cExp_cLog hR ha, rt_cExp_cLog hR hb]

public theorem rt_cLog_inv (hR : RealRefSpec) {a : CReal} (ha : (0 : CReal) < a) :
    cLog a⁻¹ = -cLog a := by
  have h := rt_cLog_mul hR ha (rt_creal_inv_pos ha)
  rw [CReal.mul_inv_cancel ha.2.symm, rt_cLog_one hR] at h
  have h1 := congrArg (-cLog a + ·) h.symm
  rwa [← CReal.add_assoc, CReal.neg_add_cancel, CReal.zero_add, CReal.add_zero] at h1

public theorem rt_cLog_div (hR : RealRefSpec) {a b : CReal}
    (ha : (0 : CReal) < a) (hb : (0 : CReal) < b) :
    cLog (a / b) = cLog a - cLog b := by
  rw [CReal.div_eq_mul_inv, rt_cLog_mul hR ha (rt_creal_inv_pos hb), rt_cLog_inv hR hb,
    ← CReal.sub_eq_add_neg]

public theorem rt_cLog_cExp (hR : RealRefSpec) (x : CReal) : cLog (cExp x) = x := by
  apply rt_cExp_inj hR; exact rt_cExp_cLog hR (rt_cExp_pos hR x)

public theorem rt_cLog_mono (hR : RealRefSpec) {a b : CReal}
    (ha : (0 : CReal) < a) (hab : a ≤ b) : cLog a ≤ cLog b := by
  have hb : (0 : CReal) < b := cr_lt_of_lt_of_le ha hab
  rcases CReal.le_total (cLog a) (cLog b) with h | h
  · exact h
  · by_cases heq : cLog b = cLog a
    · rw [heq]; exact CReal.le_refl _
    · exfalso
      have hlt := rt_cExp_strictMono hR ⟨h, heq⟩
      rw [rt_cExp_cLog hR hb, rt_cExp_cLog hR ha] at hlt
      exact rt_creal_not_lt_of_le hab hlt

public theorem rt_cLog_cSqrt (hR : RealRefSpec) {x : CReal} (hx : (0 : CReal) < x) :
    cLog (cSqrt x) = CReal.ofRat (1 / 2) * cLog x := by
  have hrt := rt_cSqrt_pos hx
  have h := rt_cLog_mul hR hrt hrt
  rw [cSqrt_mul_self hx.1, ← cr_two_mul] at h
  have h1 := congrArg (CReal.ofRat (1 / 2) * ·) h.symm
  rwa [cr_half_mul_two] at h1

public theorem rt_cAtanh_eq_half_cLog (hR : RealRefSpec) {x : CReal}
    (h1 : -(1 : CReal) < x) (h2 : x < 1) :
    cAtanh x = CReal.ofRat (1 / 2) * cLog ((1 + x) / (1 - x)) :=
  hR.cAtanh_of_mem h1 h2

public theorem rt_cAtanh_ofRat_half_eq (hR : RealRefSpec) {m : Rat} (hm : m.abs ≤ 1 / 2) :
    cAtanh (CReal.ofRat m) = cAtanhHalf (CReal.ofRat m) := by
  have hm1 : CReal.ofRat (-(1 / 2)) ≤ CReal.ofRat m :=
    (CReal.ofRat_le_iff _ _).mpr (rt_rat_abs_le_iff.mp hm).1
  have hm2 : CReal.ofRat m ≤ CReal.ofRat (1 / 2) :=
    (CReal.ofRat_le_iff _ _).mpr (rt_rat_abs_le_iff.mp hm).2
  have hlo : -(1 : CReal) < CReal.ofRat m := by
    have h := (CReal.ofRat_lt_iff (-1) m).mpr
      (r_lt_of_lt_of_le (Rat.neg_lt_neg r_half_lt1) (rt_rat_abs_le_iff.mp hm).1)
    rwa [CReal.ofRat_neg, CReal.ofRat_one] at h
  have hhi : CReal.ofRat m < 1 :=
    (CReal.ofRat_lt_iff m 1).mpr (r_lt_of_le_of_lt (rt_rat_abs_le_iff.mp hm).2 r_half_lt1)
  rw [hR.cAtanh_of_mem hlo hhi]
  have h1pm : (0 : CReal) < 1 + CReal.ofRat m := by
    have h := cr_add_lt_add_left (1 : CReal) hlo; rwa [CReal.add_neg_cancel] at h
  have hqPos : (0 : CReal) < (1 + CReal.ofRat m) / (1 - CReal.ofRat m) :=
    rt_creal_div_pos h1pm (cr_sub_pos hhi)
  have h2eq : CReal.ofRat 2 * (CReal.ofRat (1 / 2) * cLog ((1 + CReal.ofRat m) /
      (1 - CReal.ofRat m))) = CReal.ofRat 2 * cAtanhHalf (CReal.ofRat m) := by
    apply rt_cExp_inj hR
    rw [cr_two_mul_half, rt_cExp_cLog hR hqPos, rt_cExp_two_cAtanhHalf hR hm1 hm2]
  have hfin := congrArg (CReal.ofRat (1 / 2) * ·) h2eq
  rwa [cr_half_mul_two, cr_half_mul_two] at hfin

public theorem rt_cAtanh_neg (hR : RealRefSpec) (x : CReal) : cAtanh (-x) = -cAtanh x := by
  by_cases h : -(1 : CReal) < x ∧ x < 1
  · have hneg : -(1 : CReal) < -x ∧ -x < 1 :=
      ⟨cr_neg_lt_neg h.2, by have h1 := cr_neg_lt_neg h.1; rwa [CReal.neg_neg] at h1⟩
    rw [hR.cAtanh_of_mem hneg.1 hneg.2, hR.cAtanh_of_mem h.1 h.2]
    have h1px : (0 : CReal) < 1 + x := by
      have h' := cr_add_lt_add_left (1 : CReal) h.1; rwa [CReal.add_neg_cancel] at h'
    have h1mx : (0 : CReal) < 1 - x := cr_sub_pos h.2
    have hqPos : (0 : CReal) < (1 + x) / (1 - x) := rt_creal_div_pos h1px h1mx
    have hinv : (1 + -x) / (1 - -x) = ((1 + x) / (1 - x))⁻¹ := by
      have h1 : 1 + x ≠ 0 := h1px.2.symm
      have h2 : 1 - x ≠ 0 := h1mx.2.symm
      have h3 : (1 + x) / (1 - x) ≠ 0 := hqPos.2.symm
      have hm : (1 + -x) / (1 - -x) * ((1 + x) / (1 - x)) = 1 := by
        rw [← CReal.sub_eq_add_neg, CReal.sub_eq_add_neg 1 (-x), CReal.neg_neg,
          CReal.div_eq_mul_inv, CReal.div_eq_mul_inv,
          show (1 - x) * (1 + x)⁻¹ * ((1 + x) * (1 - x)⁻¹) =
            ((1 - x) * (1 - x)⁻¹) * ((1 + x)⁻¹ * (1 + x)) by ac_rfl,
          CReal.mul_inv_cancel h2, CReal.inv_mul_cancel h1, CReal.mul_one]
      have h4 := congrArg (· * ((1 + x) / (1 - x))⁻¹) hm
      rw [CReal.mul_assoc, CReal.mul_inv_cancel h3, CReal.mul_one, CReal.one_mul] at h4
      exact h4
    rw [hinv, rt_cLog_inv hR hqPos, CReal.mul_neg]
  · have hneg : ¬ (-(1 : CReal) < -x ∧ -x < 1) := fun ⟨a, b⟩ =>
      h ⟨by have h1 := cr_neg_lt_neg b; rwa [CReal.neg_neg] at h1,
         by have h1 := cr_neg_lt_neg a; rwa [CReal.neg_neg, CReal.neg_neg] at h1⟩
    rw [hR.cAtanh_of_not_mem hneg, hR.cAtanh_of_not_mem h, CReal.neg_zero]

private theorem rt_cLog_one_add_le (hR : RealRefSpec) {t : CReal} (ht : 0 ≤ t) :
    cLog (1 + t) ≤ t := by
  have hpos : (0 : CReal) < 1 + t :=
    cr_lt_of_lt_of_le CReal.zero_lt_one (by have := CReal.add_le_add_left (1 : CReal) ht
                                            rwa [CReal.add_zero] at this)
  have h1 := rt_cLog_mono hR hpos (rt_one_add_le_cExp_of_nonneg hR ht)
  rwa [rt_cLog_cExp hR] at h1

private theorem rt_one_sub_sq_pos {B : Rat} (hB0 : 0 ≤ B) (hB1 : B < 1) : 0 < 1 - B * B := by
  have h1 := Rat.mul_le_mul_of_nonneg_left (Rat.le_of_lt hB1) hB0
  rw [Rat.mul_one] at h1
  exact r_sub_pos (r_lt_of_le_of_lt h1 hB1)

private theorem rt_rat_one_div_nonneg {a : Rat} (ha : 0 < a) : (0 : Rat) ≤ 1 / a := by
  rw [Rat.div_def]; exact Rat.mul_nonneg (by decide) (Rat.le_of_lt (Rat.inv_pos.mpr ha))

private theorem rt_cAtanh_mem_of_bounds {B : Rat} (hB1 : B < 1) {u : CReal}
    (hu1 : CReal.ofRat (-B) ≤ u) (hu2 : u ≤ CReal.ofRat B) :
    -(1 : CReal) < u ∧ u < 1 := by
  have hBm1 : CReal.ofRat B < 1 := (CReal.ofRat_lt_iff B 1).mpr hB1
  have hn1B : -(1 : CReal) < CReal.ofRat (-B) := by
    have h := (CReal.ofRat_lt_iff (-1) (-B)).mpr (Rat.neg_lt_neg hB1)
    rwa [CReal.ofRat_neg, CReal.ofRat_one] at h
  exact ⟨cr_lt_of_lt_of_le hn1B hu1, cr_lt_of_le_of_lt hu2 hBm1⟩

private theorem rt_cAtanh_diff_eq (hR : RealRefSpec) {u v : CReal}
    (hu : -(1 : CReal) < u ∧ u < 1) (hv : -(1 : CReal) < v ∧ v < 1) :
    cAtanh v - cAtanh u =
      CReal.ofRat (1 / 2) * cLog (1 + CReal.ofRat 2 * (v - u) / ((1 + u) * (1 - v))) := by
  rw [hR.cAtanh_of_mem hv.1 hv.2, hR.cAtanh_of_mem hu.1 hu.2]
  have hpu : (0 : CReal) < 1 + u := by
    have h := cr_add_lt_add_left (1 : CReal) hu.1; rwa [CReal.add_neg_cancel] at h
  have hmu : (0 : CReal) < 1 - u := cr_sub_pos hu.2
  have hpv : (0 : CReal) < 1 + v := by
    have h := cr_add_lt_add_left (1 : CReal) hv.1; rwa [CReal.add_neg_cancel] at h
  have hmv : (0 : CReal) < 1 - v := cr_sub_pos hv.2
  have hsub : CReal.ofRat (1 / 2) * cLog ((1 + v) / (1 - v)) -
      CReal.ofRat (1 / 2) * cLog ((1 + u) / (1 - u)) =
      CReal.ofRat (1 / 2) * cLog (((1 + v) / (1 - v)) / ((1 + u) / (1 - u))) := by
    rw [rt_cLog_div hR (rt_creal_div_pos hpv hmv) (rt_creal_div_pos hpu hmu), CReal.mul_sub]
  rw [hsub]; congr 2
  have h1 : 1 - v ≠ 0 := hmv.2.symm; have h2 : 1 + u ≠ 0 := hpu.2.symm
  have h3 : 1 - u ≠ 0 := hmu.2.symm
  have hden_ne : (1 + u) * (1 - v) ≠ 0 := fun h0 =>
    (CReal.mul_eq_zero_iff.mp h0).elim h2 h1
  have hinv_q : ((1 + u) / (1 - u))⁻¹ = (1 - u) * (1 + u)⁻¹ := by
    have hq_ne : (1 + u) / (1 - u) ≠ 0 := (rt_creal_div_pos hpu hmu).2.symm
    have hm : ((1 + u) / (1 - u)) * ((1 - u) * (1 + u)⁻¹) = 1 := by
      rw [CReal.div_eq_mul_inv,
        show (1 + u) * (1 - u)⁻¹ * ((1 - u) * (1 + u)⁻¹) =
          ((1 + u) * (1 + u)⁻¹) * ((1 - u)⁻¹ * (1 - u)) by ac_rfl,
        CReal.mul_inv_cancel h2, CReal.inv_mul_cancel h3, CReal.mul_one]
    have h4 := congrArg (((1 + u) / (1 - u))⁻¹ * ·) hm
    rw [← CReal.mul_assoc, CReal.inv_mul_cancel hq_ne, CReal.one_mul, CReal.mul_one] at h4
    exact h4.symm
  have hnum : (1 + v) * (1 - u) = (1 + u) * (1 - v) + CReal.ofRat 2 * (v - u) := by
    rw [CReal.add_mul, CReal.add_mul, CReal.one_mul, CReal.one_mul,
      CReal.mul_sub, CReal.mul_sub, CReal.mul_one, CReal.mul_one, cr_two_mul,
      CReal.sub_eq_add_neg, CReal.sub_eq_add_neg, CReal.sub_eq_add_neg,
      CReal.sub_eq_add_neg, CReal.sub_eq_add_neg,
      show 1 + -v + (u + -(u * v)) + (v + -u + (v + -u)) =
        1 + -u + (v + -(v * u)) + (v + -v) + (u + -u) by rw [CReal.mul_comm v u]; ac_rfl,
      CReal.add_neg_cancel, CReal.add_neg_cancel, CReal.add_zero, CReal.add_zero]
  have hm : ((1 + v) / (1 - v) / ((1 + u) / (1 - u))) * ((1 + u) * (1 - v)) =
      (1 + CReal.ofRat 2 * (v - u) / ((1 + u) * (1 - v))) * ((1 + u) * (1 - v)) := by
    rw [CReal.div_eq_mul_inv ((1 + v) / (1 - v)), hinv_q, CReal.div_eq_mul_inv (1 + v),
      show (1 + v) * (1 - v)⁻¹ * ((1 - u) * (1 + u)⁻¹) * ((1 + u) * (1 - v)) =
        (1 + v) * (1 - u) * ((1 + u)⁻¹ * (1 + u)) * ((1 - v)⁻¹ * (1 - v)) by ac_rfl,
      CReal.inv_mul_cancel h2, CReal.inv_mul_cancel h1, CReal.mul_one, CReal.mul_one, hnum,
      CReal.add_mul 1 (CReal.ofRat 2 * (v - u) / ((1 + u) * (1 - v))), CReal.one_mul,
      CReal.div_eq_mul_inv, CReal.mul_assoc, CReal.inv_mul_cancel hden_ne, CReal.mul_one]
  have hfin := congrArg (· * ((1 + u) * (1 - v))⁻¹) hm
  rw [CReal.mul_assoc _ ((1 + u) * (1 - v)), CReal.mul_assoc _ ((1 + u) * (1 - v)),
    CReal.mul_inv_cancel hden_ne, CReal.mul_one, CReal.mul_one] at hfin
  exact hfin

private theorem rt_cAtanh_mono_bound (hR : RealRefSpec) {B : Rat} (hB1 : B < 1) {u v : CReal}
    (hu : CReal.ofRat (-B) ≤ u) (huv : u ≤ v) (hv : v ≤ CReal.ofRat B) :
    0 ≤ cAtanh v - cAtanh u ∧
    cAtanh v - cAtanh u ≤ (v - u) * CReal.ofRat (1 / ((1 - B) * (1 - B))) := by
  have h1mB : 0 < 1 - B := r_sub_pos hB1
  have hu_in := rt_cAtanh_mem_of_bounds hB1 hu (CReal.le_trans huv hv)
  have hv_in := rt_cAtanh_mem_of_bounds hB1 (CReal.le_trans hu huv) hv
  rw [rt_cAtanh_diff_eq hR hu_in hv_in]
  have hpu : (0 : CReal) < 1 + u := by
    have h := cr_add_lt_add_left (1 : CReal) hu_in.1; rwa [CReal.add_neg_cancel] at h
  have hmv : (0 : CReal) < 1 - v := cr_sub_pos hv_in.2
  have hden_pos : (0 : CReal) < (1 + u) * (1 - v) := by
    have := CReal.mul_lt_mul_of_pos_left hmv hpu; rwa [CReal.mul_zero] at this
  have hvu_nn : 0 ≤ v - u := CReal.sub_nonneg_iff.mpr huv
  let t : CReal := CReal.ofRat 2 * (v - u) / ((1 + u) * (1 - v))
  have ht_nn : 0 ≤ t := by
    dsimp only [t]; rw [CReal.div_eq_mul_inv]
    have h2vu : 0 ≤ CReal.ofRat 2 * (v - u) :=
      CReal.mul_nonneg ((CReal.ofRat_le_iff 0 2).mpr (by decide)) hvu_nn
    exact CReal.mul_nonneg h2vu (rt_creal_inv_pos hden_pos).1
  have hhalf_nn : (0 : CReal) ≤ CReal.ofRat (1 / 2) :=
    (CReal.ofRat_le_iff 0 (1 / 2)).mpr (rt_rat_one_div_nonneg (by decide))
  constructor
  · have h1le : 1 ≤ 1 + t := by
      have h := CReal.add_le_add_left (1 : CReal) ht_nn; rwa [CReal.add_zero] at h
    have h0 := rt_cLog_mono hR CReal.zero_lt_one h1le
    rw [rt_cLog_one hR] at h0; exact CReal.mul_nonneg hhalf_nn h0
  · have hle := rt_cLog_one_add_le hR ht_nn
    have h1mB_cr : (0 : CReal) ≤ CReal.ofRat (1 - B) :=
      (CReal.ofRat_le_iff 0 (1 - B)).mpr (Rat.le_of_lt h1mB)
    have h1mv_ge : CReal.ofRat (1 - B) ≤ 1 - v := by
      rw [CReal.ofRat_sub, CReal.ofRat_one]; exact cr_sub_le_sub (CReal.le_refl 1) hv
    have h1pu_ge : CReal.ofRat (1 - B) ≤ 1 + u := by
      rw [CReal.ofRat_sub, CReal.ofRat_one, CReal.sub_eq_add_neg, ← CReal.ofRat_neg]
      exact CReal.add_le_add_left 1 hu
    have hden_ge : CReal.ofRat ((1 - B) * (1 - B)) ≤ (1 + u) * (1 - v) := by
      rw [CReal.ofRat_mul]
      exact CReal.le_trans
        (CReal.mul_le_mul_of_nonneg_left h1mv_ge h1mB_cr)
        (CReal.mul_le_mul_of_nonneg_right h1pu_ge hmv.1)
    have hinv_le : ((1 + u) * (1 - v))⁻¹ ≤ CReal.ofRat (1 / ((1 - B) * (1 - B))) := by
      have h1 := CReal.mul_le_mul_of_nonneg_right hden_ge (rt_creal_inv_pos hden_pos).1
      rw [CReal.mul_inv_cancel hden_pos.2.symm] at h1
      have hp : 0 < (1 - B) * (1 - B) := Rat.mul_pos h1mB h1mB
      have h2 := CReal.mul_le_mul_of_nonneg_left h1
        ((CReal.ofRat_le_iff 0 _).mpr (rt_rat_one_div_nonneg hp))
      have hc : CReal.ofRat (1 / ((1 - B) * (1 - B))) * CReal.ofRat ((1 - B) * (1 - B)) = 1 := by
        rw [← CReal.ofRat_mul, Rat.div_mul_cancel (Rat.ne_of_gt hp)]; rfl
      rwa [← CReal.mul_assoc, hc, CReal.one_mul, CReal.mul_one] at h2
    have hht : CReal.ofRat (1 / 2) * t = (v - u) * ((1 + u) * (1 - v))⁻¹ := by
      dsimp only [t]; rw [CReal.div_eq_mul_inv, ← CReal.mul_assoc, cr_half_mul_two]
    have hm := CReal.mul_le_mul_of_nonneg_left hinv_le hvu_nn
    have hhalf := CReal.mul_le_mul_of_nonneg_left hle hhalf_nn
    rw [hht] at hhalf; exact CReal.le_trans hhalf hm

private theorem rt_cAtanh_rat_local_step (hR : RealRefSpec) {B : Rat} (hB0 : 0 ≤ B) (hB1 : B < 1)
    {a b : Rat} (ha : -B ≤ a) (hab : a ≤ b) (hb : b ≤ B) :
    CReal.ofRat (-(1 / (1 - B * B) * (b - a) +
      (1 / ((1 - B * B) * (1 - B))) * (b - a) * (b - a))) ≤
      cAtanh (CReal.ofRat b) - cAtanh (CReal.ofRat a) ∧
    cAtanh (CReal.ofRat b) - cAtanh (CReal.ofRat a) ≤
      CReal.ofRat (1 / (1 - B * B) * (b - a) +
        (1 / ((1 - B * B) * (1 - B))) * (b - a) * (b - a)) := by
  have h1mB : 0 < 1 - B := r_sub_pos hB1
  have h1mB2 := rt_one_sub_sq_pos hB0 hB1
  have hdx : 0 ≤ b - a := r_sub_nn hab
  have ha_in := rt_cAtanh_mem_of_bounds hB1 ((CReal.ofRat_le_iff _ _).mpr ha)
    ((CReal.ofRat_le_iff _ _).mpr (Rat.le_trans hab hb))
  have hb_in := rt_cAtanh_mem_of_bounds hB1 ((CReal.ofRat_le_iff _ _).mpr (Rat.le_trans ha hab))
    ((CReal.ofRat_le_iff _ _).mpr hb)
  constructor
  · have hord_ab := rt_cAtanh_mono_bound hR hB1 ((CReal.ofRat_le_iff _ _).mpr ha)
      ((CReal.ofRat_le_iff _ _).mpr hab) ((CReal.ofRat_le_iff _ _).mpr hb)
    have hnn : 0 ≤ 1 / (1 - B * B) * (b - a) +
        (1 / ((1 - B * B) * (1 - B))) * (b - a) * (b - a) :=
      Rat.add_nonneg (Rat.mul_nonneg (rt_rat_one_div_nonneg h1mB2) hdx)
        (Rat.mul_nonneg (Rat.mul_nonneg (rt_rat_one_div_nonneg (Rat.mul_pos h1mB2 h1mB)) hdx) hdx)
    exact CReal.le_trans ((CReal.ofRat_le_iff _ 0).mpr
      (by have := Rat.neg_le_neg hnn; rwa [Rat.neg_zero] at this)) hord_ab.1
  · rw [rt_cAtanh_diff_eq hR ha_in hb_in]
    let t : Rat := 2 * (b - a) / ((1 + a) * (1 - b))
    have h1pa_pos : 0 < 1 + a :=
      r_lt_of_lt_of_le h1mB (by rw [Rat.sub_eq_add_neg]; exact Rat.add_le_add_left.mpr ha)
    have h1mb_ge : 1 - B ≤ 1 - b := r_sub_le_sub (a := (1 : Rat)) (b := 1) Rat.le_refl hb
    have h1mb_pos : 0 < 1 - b := r_lt_of_lt_of_le h1mB h1mb_ge
    have hden_pos : 0 < (1 + a) * (1 - b) := Rat.mul_pos h1pa_pos h1mb_pos
    have ht_nn : 0 ≤ t := by
      dsimp only [t]; rw [Rat.div_def]
      exact Rat.mul_nonneg (Rat.mul_nonneg (by decide) hdx)
        (Rat.le_of_lt (Rat.inv_pos.mpr hden_pos))
    have ht_cr : CReal.ofRat 2 * (CReal.ofRat b - CReal.ofRat a) /
        ((1 + CReal.ofRat a) * (1 - CReal.ofRat b)) = CReal.ofRat t := by
      dsimp only [t]
      rw [← CReal.ofRat_sub, ← CReal.ofRat_mul, ← CReal.ofRat_one, ← CReal.ofRat_add,
        ← CReal.ofRat_sub, ← CReal.ofRat_mul, CReal.ofRat_div]
    rw [ht_cr]
    have hle := CReal.mul_le_mul_of_nonneg_left
      (rt_cLog_one_add_le hR ((CReal.ofRat_le_iff 0 t).mpr ht_nn))
      ((CReal.ofRat_le_iff 0 (1 / 2)).mpr (rt_rat_one_div_nonneg (by decide)))
    have h1ma2 : 1 - B * B ≤ 1 - a * a := by
      have habs : a.abs ≤ B := rt_rat_abs_le_iff.mpr ⟨ha, Rat.le_trans hab hb⟩
      exact r_sub_le_sub (a := (1 : Rat)) (b := 1) Rat.le_refl (r_sq_le_of_abs hB0 habs)
    have h1ma2_pos : 0 < 1 - a * a := r_lt_of_lt_of_le h1mB2 h1ma2
    have hident : (1 / 2 : Rat) * t =
        (b - a) / (1 - a * a) + (b - a) * (b - a) / ((1 - a * a) * (1 - b)) := by
      dsimp only [t]
      have h1 : 1 + a ≠ 0 := Rat.ne_of_gt h1pa_pos
      have h2 : 1 - b ≠ 0 := Rat.ne_of_gt h1mb_pos
      have h3 : 1 - a * a ≠ 0 := Rat.ne_of_gt h1ma2_pos
      have h5 : (1 + a) * (1 - b) + (1 + a) * (b - a) = 1 - a * a := by
        rw [← Rat.mul_add, Rat.sub_eq_add_neg 1 b, Rat.sub_eq_add_neg b a,
          show 1 + -b + (b + -a) = 1 + -a + (b + -b) by ac_rfl,
          Rat.add_neg_cancel, Rat.add_zero, Rat.add_mul, Rat.one_mul, Rat.mul_add,
          Rat.mul_one, Rat.mul_neg,
          show 1 + -a + (a + -(a * a)) = 1 + -(a * a) + (a + -a) by ac_rfl,
          Rat.add_neg_cancel, Rat.add_zero, ← Rat.sub_eq_add_neg]
      have hden3 : (1 + a) * (1 - b) * (1 - a * a) ≠ 0 := fun h0 => by
        have h' := congrArg (· * (1 - a * a)⁻¹) h0
        rw [Rat.mul_assoc, Rat.mul_inv_cancel _ h3, Rat.mul_one, Rat.zero_mul] at h'
        exact Rat.ne_of_gt hden_pos h'
      have hmul : ((1 / 2 : Rat) * (2 * (b - a) / ((1 + a) * (1 - b)))) *
          ((1 + a) * (1 - b) * (1 - a * a)) =
          ((b - a) / (1 - a * a) + (b - a) * (b - a) / ((1 - a * a) * (1 - b))) *
          ((1 + a) * (1 - b) * (1 - a * a)) := by
        rw [Rat.div_def (2 * (b - a)), ← Rat.mul_assoc (1 / 2 : Rat),
          show (1 / 2 : Rat) * (2 * (b - a)) = b - a by
            rw [← Rat.mul_assoc, r_half_mul_two, Rat.one_mul],
          show (b - a) * ((1 + a) * (1 - b))⁻¹ * ((1 + a) * (1 - b) * (1 - a * a)) =
            (b - a) * (1 - a * a) * (((1 + a) * (1 - b))⁻¹ * ((1 + a) * (1 - b))) by ac_rfl,
          Rat.inv_mul_cancel _ (Rat.ne_of_gt hden_pos), Rat.mul_one,
          Rat.add_mul, Rat.div_def (b - a), Rat.div_def ((b - a) * (b - a)),
          show (b - a) * (1 - a * a)⁻¹ * ((1 + a) * (1 - b) * (1 - a * a)) =
            (b - a) * ((1 + a) * (1 - b)) * ((1 - a * a)⁻¹ * (1 - a * a)) by ac_rfl,
          Rat.inv_mul_cancel _ h3, Rat.mul_one,
          show (b - a) * (b - a) * ((1 - a * a) * (1 - b))⁻¹ *
              ((1 + a) * (1 - b) * (1 - a * a)) =
            (b - a) * ((1 + a) * (b - a)) *
              (((1 - a * a) * (1 - b))⁻¹ * ((1 - a * a) * (1 - b))) by ac_rfl,
          Rat.inv_mul_cancel _ (Rat.ne_of_gt (Rat.mul_pos h1ma2_pos h1mb_pos)), Rat.mul_one,
          ← Rat.mul_add, h5]
      have hfin := congrArg (· * ((1 + a) * (1 - b) * (1 - a * a))⁻¹) hmul
      rw [Rat.mul_assoc _ ((1 + a) * (1 - b) * (1 - a * a)),
        Rat.mul_assoc _ ((1 + a) * (1 - b) * (1 - a * a)),
        Rat.mul_inv_cancel _ hden3, Rat.mul_one, Rat.mul_one] at hfin
      exact hfin
    have hrat_le : (1 / 2 : Rat) * t ≤ 1 / (1 - B * B) * (b - a) +
        (1 / ((1 - B * B) * (1 - B))) * (b - a) * (b - a) := by
      rw [hident]
      have hterm1 : (b - a) / (1 - a * a) ≤ 1 / (1 - B * B) * (b - a) := by
        have h := rt_rat_div_le_div_left (a := b - a) hdx h1mB2 h1ma2
        rw [Rat.div_def, Rat.div_def] at h
        rw [Rat.div_def, Rat.div_def, Rat.one_mul, Rat.mul_comm (1 - B * B)⁻¹]; exact h
      have hden : (1 - B * B) * (1 - B) ≤ (1 - a * a) * (1 - b) :=
        r_mul_le_mul h1ma2 h1mb_ge (Rat.le_of_lt h1mB2) (Rat.le_of_lt h1mb_pos)
      have hterm2 : (b - a) * (b - a) / ((1 - a * a) * (1 - b)) ≤
          1 / ((1 - B * B) * (1 - B)) * (b - a) * (b - a) := by
        have h := rt_rat_div_le_div_left (a := (b - a) * (b - a))
          (Rat.mul_nonneg hdx hdx) (Rat.mul_pos h1mB2 h1mB) hden
        rw [Rat.div_def, Rat.div_def] at h
        rw [Rat.div_def, Rat.div_def, Rat.one_mul]
        rwa [show (b - a) * (b - a) * ((1 - B * B) * (1 - B))⁻¹ =
          ((1 - B * B) * (1 - B))⁻¹ * (b - a) * (b - a) by ac_rfl] at h
      exact r_add_le hterm1 hterm2
    exact CReal.le_trans hle
      (by rw [← CReal.ofRat_mul]; exact (CReal.ofRat_le_iff _ _).mpr hrat_le)

private theorem rt_cAtanh_approx_err (hR : RealRefSpec) {B : Rat} (hB1 : B < 1)
    {u : CReal} {q eps : Rat}
    (hu1 : CReal.ofRat (-B) ≤ u) (hu2 : u ≤ CReal.ofRat B)
    (hq1 : -B ≤ q) (hq2 : q ≤ B)
    (hlo : CReal.ofRat (-eps) ≤ u - CReal.ofRat q)
    (hhi : u - CReal.ofRat q ≤ CReal.ofRat eps) :
    let L0 : Rat := 1 / ((1 - B) * (1 - B))
    CReal.ofRat (-(L0 * eps)) ≤ cAtanh u - cAtanh (CReal.ofRat q) ∧
    cAtanh u - cAtanh (CReal.ofRat q) ≤ CReal.ofRat (L0 * eps) := by
  dsimp only
  have h1mB : 0 < 1 - B := r_sub_pos hB1
  have hL0nn : (0 : Rat) ≤ 1 / ((1 - B) * (1 - B)) := rt_rat_one_div_nonneg (Rat.mul_pos h1mB h1mB)
  have hL0cr : (0 : CReal) ≤ CReal.ofRat (1 / ((1 - B) * (1 - B))) :=
    (CReal.ofRat_le_iff 0 _).mpr hL0nn
  have hmulEq : CReal.ofRat eps * CReal.ofRat (1 / ((1 - B) * (1 - B))) =
      CReal.ofRat (1 / ((1 - B) * (1 - B)) * eps) := by
    rw [← CReal.ofRat_mul, Rat.mul_comm]
  rcases CReal.le_total u (CReal.ofRat q) with hle | hge
  · have h := rt_cAtanh_mono_bound hR hB1 hu1 hle ((CReal.ofRat_le_iff _ _).mpr hq2)
    have hqu : CReal.ofRat q - u ≤ CReal.ofRat eps := by
      have h1 := CReal.neg_le_neg hlo
      rwa [CReal.ofRat_neg, CReal.neg_neg, cr_neg_sub] at h1
    have hm := CReal.mul_le_mul_of_nonneg_right hqu hL0cr
    rw [hmulEq] at hm
    have h0le := CReal.le_trans h.2 hm
    have hlo' := CReal.neg_le_neg h0le
    rw [← CReal.ofRat_neg, cr_neg_sub] at hlo'
    have hhi' := CReal.neg_le_neg h.1
    rw [CReal.neg_zero, cr_neg_sub] at hhi'
    exact ⟨hlo', CReal.le_trans hhi' (CReal.le_trans h.1 h0le)⟩
  · have h := rt_cAtanh_mono_bound hR hB1 ((CReal.ofRat_le_iff _ _).mpr hq1) hge hu2
    have hm := CReal.mul_le_mul_of_nonneg_right hhi hL0cr
    rw [hmulEq] at hm
    have h0le := CReal.le_trans h.2 hm
    exact ⟨by rw [CReal.ofRat_neg]; exact cr_neg_le_of_nonneg h.1 (CReal.le_trans h.1 h0le), h0le⟩

private theorem rt_cAtanh_creal_lip (hR : RealRefSpec) {B : Rat} (hB0 : 0 ≤ B) (hB1 : B < 1)
    {u v : CReal} (hu : CReal.ofRat (-B) ≤ u) (huv : u ≤ v) (hv : v ≤ CReal.ofRat B) :
    cAtanh v - cAtanh u ≤ CReal.ofRat (1 / (1 - B * B)) * (v - u) := by
  have h1mB : 0 < 1 - B := r_sub_pos hB1
  have h1mB2 := rt_one_sub_sq_pos hB0 hB1
  let L0 : Rat := 1 / ((1 - B) * (1 - B))
  let L1 : Rat := 1 / (1 - B * B)
  have hL0nn : 0 ≤ L0 := rt_rat_one_div_nonneg (Rat.mul_pos h1mB h1mB)
  have hL1nn : 0 ≤ L1 := rt_rat_one_div_nonneg h1mB2
  have hCnn : 0 ≤ 1 / ((1 - B * B) * (1 - B)) := rt_rat_one_div_nonneg (Rat.mul_pos h1mB2 h1mB)
  apply CReal.le_of_forall_add_twoPowInv (C := 2 * L0 + 2 * L1)
    (Rat.add_nonneg (Rat.mul_nonneg (by decide) hL0nn) (Rat.mul_nonneg (by decide) hL1nn))
  intro n
  obtain ⟨qu, hqu1, hqu2, hquLo, hquHi⟩ := rt_creal_approx_rat_in hu (CReal.le_trans huv hv) n
  obtain ⟨qv, hqv1, hqv2, hqvLo, hqvHi⟩ := rt_creal_approx_rat_in (CReal.le_trans hu huv) hv n
  have hdu := rt_cAtanh_approx_err hR hB1 hu (CReal.le_trans huv hv) hqu1 hqu2 hquLo hquHi
  have hdv := rt_cAtanh_approx_err hR hB1 (CReal.le_trans hu huv) hv hqv1 hqv2 hqvLo hqvHi
  have hq_diff : cAtanh (CReal.ofRat qv) - cAtanh (CReal.ofRat qu) ≤
      CReal.ofRat L1 * (v - u) + CReal.ofRat (2 * L1 * twoPowInv n) := by
    rcases @Rat.le_total qu qv with hle | hge
    · have h := (rt_lip_of_local_deriv hCnn
        (fun a b ha hab hb => rt_cAtanh_rat_local_step hR hB0 hB1 ha hab hb) hqu1 hle hqv2).2
      have hdif : CReal.ofRat (qv - qu) ≤ (v - u) + CReal.ofRat (2 * twoPowInv n) := by
        have h1 : CReal.ofRat qv ≤ v + CReal.ofRat (twoPowInv n) := cr_le_of_ofRat_sub_le hqvLo
        have h2 : -CReal.ofRat qu ≤ -u + CReal.ofRat (twoPowInv n) := by
          have h0 := CReal.add_le_add_right (-u) hquHi
          rwa [CReal.sub_eq_add_neg, CReal.add_comm u (-CReal.ofRat qu), CReal.add_assoc,
            CReal.add_neg_cancel, CReal.add_zero, CReal.add_comm] at h0
        have h2t : CReal.ofRat (twoPowInv n) + CReal.ofRat (twoPowInv n) =
            CReal.ofRat (2 * twoPowInv n) := by
          rw [← CReal.ofRat_add, r_two_mul]
        have h3 := cr_add_le h1 h2
        rw [CReal.ofRat_sub, CReal.sub_eq_add_neg, CReal.sub_eq_add_neg, ← h2t]
        rwa [show v + CReal.ofRat (twoPowInv n) + (-u + CReal.ofRat (twoPowInv n)) =
            v + -u + (CReal.ofRat (twoPowInv n) + CReal.ofRat (twoPowInv n)) by ac_rfl] at h3
      have hm := CReal.mul_le_mul_of_nonneg_left hdif ((CReal.ofRat_le_iff 0 _).mpr hL1nn)
      rw [CReal.mul_add, ← CReal.ofRat_mul, ← CReal.ofRat_mul,
        show L1 * (2 * twoPowInv n) = 2 * L1 * twoPowInv n by ac_rfl] at hm
      exact CReal.le_trans h hm
    · have h := (rt_cAtanh_mono_bound hR hB1 ((CReal.ofRat_le_iff _ _).mpr hqv1)
        ((CReal.ofRat_le_iff _ _).mpr hge) ((CReal.ofRat_le_iff _ _).mpr hqu2)).1
      have hneg := CReal.neg_le_neg h
      rw [CReal.neg_zero, cr_neg_sub] at hneg
      have hnn1 : 0 ≤ CReal.ofRat L1 * (v - u) :=
        CReal.mul_nonneg ((CReal.ofRat_le_iff 0 _).mpr hL1nn) (CReal.sub_nonneg_iff.mpr huv)
      have hnn2 : (0 : CReal) ≤ CReal.ofRat (2 * L1 * twoPowInv n) :=
        (CReal.ofRat_le_iff 0 _).mpr
          (Rat.mul_nonneg (Rat.mul_nonneg (by decide) hL1nn) (rt_twoPowInv_nonneg n))
      exact CReal.le_trans hneg (CReal.add_nonneg hnn1 hnn2)
  have h1 := CReal.add_le_add_right (cAtanh (CReal.ofRat qv) - cAtanh (CReal.ofRat qu)) hdv.2
  have h2 := CReal.add_le_add_left (CReal.ofRat (L0 * twoPowInv n)) hq_diff
  have hdu' : -cAtanh u + cAtanh (CReal.ofRat qu) ≤ CReal.ofRat (L0 * twoPowInv n) := by
    have h' := CReal.neg_le_neg hdu.1
    rwa [← CReal.ofRat_neg, Rat.neg_neg, cr_neg_sub, CReal.sub_eq_add_neg, CReal.add_comm] at h'
  have h4 := CReal.le_trans (CReal.add_le_add_right (-cAtanh u + cAtanh (CReal.ofRat qu))
    (CReal.le_trans h1 h2)) (CReal.add_le_add_left _ hdu')
  have htel : (cAtanh v - cAtanh (CReal.ofRat qv)) +
      (cAtanh (CReal.ofRat qv) - cAtanh (CReal.ofRat qu)) +
      (-cAtanh u + cAtanh (CReal.ofRat qu)) = cAtanh v - cAtanh u := by
    simp only [CReal.sub_eq_add_neg]
    rw [show cAtanh v + -cAtanh (CReal.ofRat qv) +
          (cAtanh (CReal.ofRat qv) + -cAtanh (CReal.ofRat qu)) +
          (-cAtanh u + cAtanh (CReal.ofRat qu)) =
        cAtanh v + -cAtanh u + (cAtanh (CReal.ofRat qv) + -cAtanh (CReal.ofRat qv)) +
          (cAtanh (CReal.ofRat qu) + -cAtanh (CReal.ofRat qu)) by ac_rfl,
      CReal.add_neg_cancel, CReal.add_neg_cancel, CReal.add_zero, CReal.add_zero]
  have hsum : CReal.ofRat (L0 * twoPowInv n) +
      (CReal.ofRat L1 * (v - u) + CReal.ofRat (2 * L1 * twoPowInv n)) +
      CReal.ofRat (L0 * twoPowInv n) =
      CReal.ofRat L1 * (v - u) + CReal.ofRat ((2 * L0 + 2 * L1) * twoPowInv n) := by
    have hs : CReal.ofRat (L0 * twoPowInv n) + CReal.ofRat (2 * L1 * twoPowInv n) +
        CReal.ofRat (L0 * twoPowInv n) = CReal.ofRat ((2 * L0 + 2 * L1) * twoPowInv n) := by
      rw [← CReal.ofRat_add, ← CReal.ofRat_add]; congr 1
      rw [Rat.add_mul, Rat.mul_assoc 2 L0, r_two_mul (L0 * twoPowInv n)]; ac_rfl
    rw [← hs]; ac_rfl
  rwa [htel, hsum] at h4

public theorem rt_cAtanh_lipschitz (hR : RealRefSpec) {x y : CReal} {B r : Rat}
    (hB0 : 0 ≤ B) (hB1 : B < 1) (hr : 0 ≤ r)
    (hx : CReal.ofRat (-B) ≤ x ∧ x ≤ CReal.ofRat B)
    (hy : CReal.ofRat (-B) ≤ y ∧ y ≤ CReal.ofRat B)
    (hxy : CReal.ofRat (-r) ≤ x - y ∧ x - y ≤ CReal.ofRat r) :
    CReal.ofRat (-(r / (1 - B * B))) ≤ cAtanh x - cAtanh y ∧
    cAtanh x - cAtanh y ≤ CReal.ofRat (r / (1 - B * B)) := by
  have h1mB2 := rt_one_sub_sq_pos hB0 hB1
  have h1mB2_cr : (0 : CReal) ≤ CReal.ofRat (1 / (1 - B * B)) :=
    (CReal.ofRat_le_iff 0 _).mpr (rt_rat_one_div_nonneg h1mB2)
  have hmul_r : CReal.ofRat (1 / (1 - B * B)) * CReal.ofRat r = CReal.ofRat (r / (1 - B * B)) := by
    rw [← CReal.ofRat_mul]; congr 1; rw [Rat.div_def, Rat.div_def, Rat.one_mul, Rat.mul_comm]
  have h4 : (0 : CReal) ≤ CReal.ofRat (r / (1 - B * B)) :=
    (CReal.ofRat_le_iff 0 _).mpr (by
      rw [Rat.div_def]; exact Rat.mul_nonneg hr (Rat.le_of_lt (Rat.inv_pos.mpr h1mB2)))
  rcases CReal.le_total y x with hle | hge
  · have h1 := (rt_cAtanh_mono_bound hR hB1 hy.1 hle hx.2).1
    have h2 := rt_cAtanh_creal_lip hR hB0 hB1 hy.1 hle hx.2
    have h3 := CReal.mul_le_mul_of_nonneg_left hxy.2 h1mB2_cr
    rw [hmul_r] at h3
    exact ⟨by rw [CReal.ofRat_neg]; exact cr_neg_le_of_nonneg h1 h4, CReal.le_trans h2 h3⟩
  · have h1 := (rt_cAtanh_mono_bound hR hB1 hx.1 hge hy.2).1
    have h2 := rt_cAtanh_creal_lip hR hB0 hB1 hx.1 hge hy.2
    have hyx : y - x ≤ CReal.ofRat r := by
      have h' := CReal.neg_le_neg hxy.1
      rwa [← CReal.ofRat_neg, Rat.neg_neg, cr_neg_sub] at h'
    have h3 := CReal.mul_le_mul_of_nonneg_left hyx h1mB2_cr
    rw [hmul_r] at h3
    have hneg : -(cAtanh y - cAtanh x) = cAtanh x - cAtanh y := cr_neg_sub _ _
    exact ⟨by
        have := CReal.neg_le_neg (CReal.le_trans h2 h3)
        rwa [← CReal.ofRat_neg, hneg] at this,
      CReal.le_trans (by have := CReal.neg_le_neg h1; rwa [hneg, CReal.neg_zero] at this) h4⟩

#assert_std3 rt_cAtanhHalf_ofRat_tail
#assert_std3 rt_pow_diff_quad_err
#assert_std3 rt_cExp_two_cAtanhHalf
#assert_std3 rt_cExp_cLog2
#assert_std3 rt_cExp_cLog
#assert_std3 rt_cLog_cSqrt
#assert_std3 rt_cAtanh_ofRat_half_eq
#assert_std3 rt_cAtanh_lipschitz

end LeanQbe.T.Examples.Flint.Proofs
