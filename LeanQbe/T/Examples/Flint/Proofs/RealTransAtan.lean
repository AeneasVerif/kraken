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
public import LeanQbe.T.Examples.Flint.Proofs.RealTransLog
public import LeanQbe.T.Examples.Flint.Proofs.RealTransTrig
import Init.Data.Rat.Lemmas
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Native.Std3Guard

/-!
# Elementary Analysis for `cAtanHalf`, `cAtan`, & `cPi` (`Flint/Proofs/RealTransAtan.lean`)

Zero-Mathlib (`<= std3`, `0` `sorry`) proofs of all arctangent, `π`, and global trig identities:
* `rt_cAtanHalf_ofRat_tail`: Leibniz alternating-series tail on `[-1/2, 1/2]`
* `rt_cSin_cCos_cAtanHalf`: Euler telescoping proof of `sin(atan u) = u/√(1+u²)`,
  `cos(atan u) = 1/√(1+u²)` on `[-1/2, 1/2]`
* `rt_cSin_cCos_cAtan`: global `sin(atan x) = x/√(1+x²)`, `cos(atan x) = 1/√(1+x²)` on `ℝ`
* `rt_cAtanHalf_halve`: `2 * cAtanHalf (rtAtanHalve u) = cAtanHalf u` on `[-1/2, 1/2]`
* `rt_cSin_cCos_half_pi`: Machin complex-multiplication proof of `sin(π/2) = 1`, `cos(π/2) = 0`
* `rt_cPi_bounds`: `3 < cPi < 16/5` (`0 < cPi`)
* `rt_cSin_cCos_pos_quad1`, `rt_cSin_strictMono_half_pi`, `rt_cCos_ne_one_of_pos_lt_two_pi`
* `rt_cAtan_zero`, `rt_cAtan_neg`, `rt_cAtan_nonneg`, `rt_cAtan_bounds`, `rt_cAtan_one`,
  `rt_cAtan_add_inv`, `rt_cAtan_lipschitz`, `rt_cAtan_double_lt1`, `rt_cAtan_double_gt1`.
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
private theorem r_div_one (a : Rat) : a / 1 = a := by
  have h1 : (1 : Rat)⁻¹ = 1 := by
    have h := Rat.mul_inv_cancel (1 : Rat) (r_nat_ne rfl); rwa [Rat.one_mul] at h
  rw [Rat.div_def, h1, Rat.mul_one]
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
private theorem r_qcancel {a b c d : Nat} (hb : Nat.ble 1 b = true) (hd : Nat.ble 1 d = true) :
    (a : Rat) * (d : Rat) * ((b : Rat)⁻¹ * (d : Rat)⁻¹) = (a : Rat) / (b : Rat) ∧
    (c : Rat) * (b : Rat) * ((b : Rat)⁻¹ * (d : Rat)⁻¹) = (c : Rat) / (d : Rat) := by
  rw [Rat.div_def, Rat.div_def]
  exact ⟨by rw [show (a : Rat) * (d : Rat) * ((b : Rat)⁻¹ * (d : Rat)⁻¹) =
                (a : Rat) * (b : Rat)⁻¹ * ((d : Rat) * (d : Rat)⁻¹) by ac_rfl,
              Rat.mul_inv_cancel _ (r_nat_ne hd), Rat.mul_one],
         by rw [show (c : Rat) * (b : Rat) * ((b : Rat)⁻¹ * (d : Rat)⁻¹) =
                (c : Rat) * (d : Rat)⁻¹ * ((b : Rat) * (b : Rat)⁻¹) by ac_rfl,
              Rat.mul_inv_cancel _ (r_nat_ne hb), Rat.mul_one]⟩
private theorem r_qle (a b c d : Nat) (hb : Nat.ble 1 b = true) (hd : Nat.ble 1 d = true)
    (h : Nat.ble (a * d) (c * b) = true) :
    OfNat.ofNat (α := Rat) a / OfNat.ofNat b ≤ OfNat.ofNat c / OfNat.ofNat d := by
  change (a : Rat) / (b : Rat) ≤ (c : Rat) / (d : Rat)
  have h1 : (a : Rat) * (d : Rat) ≤ (c : Rat) * (b : Rat) := by
    rw [← Rat.natCast_mul, ← Rat.natCast_mul]
    exact Rat.natCast_le_natCast.mpr (Nat.le_of_ble_eq_true h)
  have h2 := Rat.mul_le_mul_of_nonneg_right h1 (Rat.mul_nonneg
    (Rat.le_of_lt (Rat.inv_pos.mpr (r_nat_pos hb))) (Rat.le_of_lt (Rat.inv_pos.mpr (r_nat_pos hd))))
  have hc := r_qcancel (a := a) (c := c) hb hd; rwa [hc.1, hc.2] at h2
private theorem r_qlt (a b c d : Nat) (hb : Nat.ble 1 b = true) (hd : Nat.ble 1 d = true)
    (h : Nat.ble (a * d + 1) (c * b) = true) :
    OfNat.ofNat (α := Rat) a / OfNat.ofNat b < OfNat.ofNat c / OfNat.ofNat d := by
  change (a : Rat) / (b : Rat) < (c : Rat) / (d : Rat)
  have h1 : (a : Rat) * (d : Rat) < (c : Rat) * (b : Rat) := by
    rw [← Rat.natCast_mul, ← Rat.natCast_mul]
    exact Rat.natCast_lt_natCast.mpr (Nat.le_of_ble_eq_true h)
  have h2 := Rat.mul_lt_mul_of_pos_right h1
    (Rat.mul_pos (Rat.inv_pos.mpr (r_nat_pos hb)) (Rat.inv_pos.mpr (r_nat_pos hd)))
  have hc := r_qcancel (a := a) (c := c) hb hd; rwa [hc.1, hc.2] at h2
private theorem r_qeq (a b c d : Nat) (hb : Nat.ble 1 b = true) (hd : Nat.ble 1 d = true)
    (h : (a * d == c * b) = true) :
    OfNat.ofNat (α := Rat) a / OfNat.ofNat b = OfNat.ofNat c / OfNat.ofNat d :=
  Rat.le_antisymm
    (r_qle a b c d hb hd (by rw [beq_iff_eq.mp h]; exact Nat.ble_eq.mpr (Nat.le_refl _)))
    (r_qle c d a b hd hb (by rw [beq_iff_eq.mp h]; exact Nat.ble_eq.mpr (Nat.le_refl _)))
private theorem r_qmul (a b c d e f : Nat)
    (hb : Nat.ble 1 b = true) (hd : Nat.ble 1 d = true) (hf : Nat.ble 1 f = true)
    (h : (a * c * f == e * (b * d)) = true) :
    (OfNat.ofNat (α := Rat) a / OfNat.ofNat b) * (OfNat.ofNat c / OfNat.ofNat d) =
      OfNat.ofNat e / OfNat.ofNat f := by
  change (a : Rat) / (b : Rat) * ((c : Rat) / (d : Rat)) = (e : Rat) / (f : Rat)
  rw [Rat.div_def, Rat.div_def, show (a : Rat) * (b : Rat)⁻¹ * ((c : Rat) * (d : Rat)⁻¹) =
      ((a : Rat) * (c : Rat)) * ((d : Rat)⁻¹ * (b : Rat)⁻¹) by ac_rfl,
    ← Rat.inv_mul_rev, ← Rat.div_def, ← Rat.natCast_mul, ← Rat.natCast_mul]
  exact r_qeq (a * c) (b * d) e f (Nat.ble_eq.mpr (Nat.mul_pos (Nat.le_of_ble_eq_true hb)
    (Nat.le_of_ble_eq_true hd))) hf h
private theorem r_nmul_q (a c d e f : Nat)
    (hd : Nat.ble 1 d = true) (hf : Nat.ble 1 f = true) (h : (a * c * f == e * d) = true) :
    OfNat.ofNat (α := Rat) a * (OfNat.ofNat c / OfNat.ofNat d) = OfNat.ofNat e / OfNat.ofNat f := by
  have h1 := r_qmul a 1 c d e f rfl hd hf (by simpa [Nat.one_mul] using h); rwa [r_div_one] at h1
private theorem r_qmul_n (a b c d : Nat) (hb : Nat.ble 1 b = true) (h : (a * c == d * b) = true) :
    (OfNat.ofNat (α := Rat) a / OfNat.ofNat b) * OfNat.ofNat c = OfNat.ofNat d := by
  have h1 := r_qmul a b c 1 d 1 hb rfl rfl (by simpa [Nat.mul_one] using h)
  rwa [r_div_one, r_div_one] at h1
private theorem r_qdiv (a b c d e f : Nat)
    (hb : Nat.ble 1 b = true) (hc : Nat.ble 1 c = true) (hd : Nat.ble 1 d = true)
    (hf : Nat.ble 1 f = true) (h : (a * d * f == e * (b * c)) = true) :
    (OfNat.ofNat (α := Rat) a / OfNat.ofNat b) / (OfNat.ofNat c / OfNat.ofNat d) =
      OfNat.ofNat e / OfNat.ofNat f := by
  have hinv : (OfNat.ofNat (α := Rat) c / OfNat.ofNat d)⁻¹ = OfNat.ofNat d / OfNat.ofNat c := by
    have h1 : (OfNat.ofNat (α := Rat) c / OfNat.ofNat d) * (OfNat.ofNat d / OfNat.ofNat c) = 1 := by
      have h' := r_qmul c d d c 1 1 hd hc rfl (by simp [Nat.mul_comm]); rwa [r_div_one] at h'
    have h2 := congrArg ((OfNat.ofNat (α := Rat) c / OfNat.ofNat d)⁻¹ * ·) h1
    rw [← Rat.mul_assoc, Rat.inv_mul_cancel _ (Rat.ne_of_gt (r_qpos c d hc hd)),
      Rat.one_mul, Rat.mul_one] at h2; exact h2.symm
  rw [Rat.div_def (OfNat.ofNat a / OfNat.ofNat b), hinv]; exact r_qmul a b d c e f hb hc hf h
private theorem r_qadd (a b c d e f : Nat)
    (hb : Nat.ble 1 b = true) (hd : Nat.ble 1 d = true) (hf : Nat.ble 1 f = true)
    (h : ((a * d + c * b) * f == e * (b * d)) = true) :
    OfNat.ofNat (α := Rat) a / OfNat.ofNat b + OfNat.ofNat c / OfNat.ofNat d =
      OfNat.ofNat e / OfNat.ofNat f := by
  change (a : Rat) / (b : Rat) + (c : Rat) / (d : Rat) = (e : Rat) / (f : Rat)
  have hbd : Nat.ble 1 (b * d) = true :=
    Nat.ble_eq.mpr (Nat.mul_pos (Nat.le_of_ble_eq_true hb) (Nat.le_of_ble_eq_true hd))
  have ha : (a : Rat) / (b : Rat) = ((a * d : Nat) : Rat) / ((b * d : Nat) : Rat) :=
    r_qeq a b (a * d) (b * d) hb hbd (beq_iff_eq.mpr (by rw [Nat.mul_comm b d, ← Nat.mul_assoc]))
  have hc : (c : Rat) / (d : Rat) = ((c * b : Nat) : Rat) / ((b * d : Nat) : Rat) :=
    r_qeq c d (c * b) (b * d) hd hbd (beq_iff_eq.mpr (by rw [← Nat.mul_assoc]))
  rw [ha, hc, Rat.div_def, Rat.div_def, ← Rat.add_mul, ← Rat.natCast_add, ← Rat.div_def]
  exact r_qeq (a * d + c * b) (b * d) e f hbd hf h
private theorem r_qsub (a b c d e f : Nat)
    (hb : Nat.ble 1 b = true) (hd : Nat.ble 1 d = true) (hf : Nat.ble 1 f = true)
    (h : ((e * d + c * f) * b == a * (f * d)) = true) :
    OfNat.ofNat (α := Rat) a / OfNat.ofNat b - OfNat.ofNat c / OfNat.ofNat d =
      OfNat.ofNat e / OfNat.ofNat f := by
  rw [← r_qadd e f c d a b hf hd hb h, Rat.sub_eq_add_neg, Rat.add_assoc, Rat.add_neg_cancel,
    Rat.add_zero]

private theorem r_sub_mul (a b c : Rat) : (a - b) * c = a * c - b * c := by
  rw [Rat.sub_eq_add_neg, Rat.add_mul, Rat.neg_mul, ← Rat.sub_eq_add_neg]
private theorem r_mul_sub (a b c : Rat) : a * (b - c) = a * b - a * c := by
  rw [Rat.sub_eq_add_neg, Rat.mul_add, Rat.mul_neg, ← Rat.sub_eq_add_neg]
private theorem r_sub_nn {a b : Rat} (h : a ≤ b) : 0 ≤ b - a := by
  have h1 := Rat.add_le_add_right (c := -a).mpr h
  rwa [Rat.add_neg_cancel, ← Rat.sub_eq_add_neg] at h1
private theorem r_sq_nn (a : Rat) : 0 ≤ a * a := by
  rcases @Rat.le_total 0 a with h | h
  · exact Rat.mul_nonneg h h
  · have h1 : 0 ≤ -a := by have := Rat.neg_le_neg h; rwa [Rat.neg_zero] at this
    have h2 := Rat.mul_nonneg h1 h1; rwa [Rat.neg_mul, Rat.mul_neg, Rat.neg_neg] at h2
private theorem r_sq_le_of_abs {a B : Rat} (hB : 0 ≤ B) (h : a.abs ≤ B) : a * a ≤ B * B := by
  have h1 := Rat.mul_le_mul_of_nonneg_left h (Rat.abs_nonneg (x := a))
  rw [← rt_rat_abs_mul, Rat.abs_of_nonneg (r_sq_nn a)] at h1
  exact Rat.le_trans h1 (Rat.mul_le_mul_of_nonneg_right h hB)
private theorem r_lt_of_lt_of_le {a b c : Rat} (h1 : a < b) (h2 : b ≤ c) : a < c :=
  Rat.lt_of_le_of_ne (Rat.le_trans (Rat.le_of_lt h1) h2) fun heq => Rat.not_le.mpr h1 (heq ▸ h2)
private theorem r_add_le {a b c d : Rat} (h1 : a ≤ b) (h2 : c ≤ d) : a + c ≤ b + d :=
  Rat.le_trans (Rat.add_le_add_right.mpr h1) (Rat.add_le_add_left.mpr h2)
private theorem r_sub_le_sub {a b c d : Rat} (h1 : a ≤ b) (h2 : c ≤ d) : a - d ≤ b - c := by
  rw [Rat.sub_eq_add_neg, Rat.sub_eq_add_neg]; exact r_add_le h1 (Rat.neg_le_neg h2)
private theorem r_sub_le_self {a b : Rat} (hb : 0 ≤ b) : a - b ≤ a := by
  have h := r_sub_le_sub (Rat.le_refl (a := a)) hb
  rwa [Rat.sub_eq_add_neg a 0, Rat.neg_zero, Rat.add_zero] at h
private theorem r_self_le_add {a b : Rat} (hb : 0 ≤ b) : a ≤ a + b := by
  have h := Rat.add_le_add_left (a := 0) (b := b) (c := a) |>.mpr hb; rwa [Rat.add_zero] at h
private theorem r_mul_le_mul {a b c d : Rat} (h1 : a ≤ b) (h2 : c ≤ d) (ha : 0 ≤ a) (hd : 0 ≤ d) :
    a * c ≤ b * d :=
  Rat.le_trans (Rat.mul_le_mul_of_nonneg_left h2 ha) (Rat.mul_le_mul_of_nonneg_right h1 hd)
private theorem r_neg_le_of_nonneg {a b : Rat} (ha : 0 ≤ a) (hb : 0 ≤ b) : -b ≤ a := by
  have h := Rat.neg_le_neg hb; rw [Rat.neg_zero] at h; exact Rat.le_trans h ha
private theorem r_two_mul (x : Rat) : 2 * x = x + x := by
  rw [← r_nadd 1 1 2 rfl, Rat.add_mul, Rat.one_mul]
private theorem r_half_nn : (0 : Rat) ≤ 1 / 2 := r_qnn 1 2 rfl
private theorem r_half_sq : (1 / 2 : Rat) * (1 / 2) = 1 / 4 := r_qmul 1 2 1 2 1 4 rfl rfl rfl rfl
private theorem r_half_le1 : (1 / 2 : Rat) ≤ 1 := by
  have h := r_qle 1 2 1 1 rfl rfl rfl; rwa [r_div_one] at h
private theorem r_quarter_le_half : (1 / 4 : Rat) ≤ 1 / 2 := r_qle 1 4 1 2 rfl rfl rfl
private theorem r_half_mul_two : (1 / 2 : Rat) * 2 = 1 := r_qmul_n 1 2 2 1 rfl rfl
private theorem r_two_mul_half : (2 : Rat) * (1 / 2) = 1 :=
  Rat.mul_comm 2 (1 / 2) ▸ r_half_mul_two
private theorem r_one_sub_half : (1 : Rat) - 1 / 2 = 1 / 2 := by
  have h := r_qsub 1 1 1 2 1 2 rfl rfl rfl rfl; rwa [r_div_one] at h
private theorem r_neg_half_le_zero : -(1 / 2 : Rat) ≤ 0 := r_neg_le_of_nonneg Rat.le_refl r_half_nn
private theorem r_neg1_le_neg_half : (-1 : Rat) ≤ -(1 / 2) := Rat.neg_le_neg r_half_le1

private theorem cr_neg_sub (a b : CReal) : -(a - b) = b - a := by
  rw [CReal.sub_eq_add_neg, CReal.neg_add, CReal.neg_neg, CReal.add_comm, ← CReal.sub_eq_add_neg]
private theorem cr_neg_nonneg {a : CReal} (h : a ≤ 0) : 0 ≤ -a := by
  have h1 := CReal.neg_le_neg h; rwa [CReal.neg_zero] at h1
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
private theorem cr_lt_of_le_of_lt {a b c : CReal} (h1 : a ≤ b) (h2 : b < c) : a < c :=
  ⟨CReal.le_trans h1 h2.1, fun heq => h2.2 (CReal.le_antisymm h2.1 (heq ▸ h1))⟩
private theorem cr_lt_of_lt_of_le {a b c : CReal} (h1 : a < b) (h2 : b ≤ c) : a < c :=
  ⟨CReal.le_trans h1.1 h2, fun heq => h1.2 (CReal.le_antisymm h1.1 (heq ▸ h2))⟩
private theorem cr_lt_trans {a b c : CReal} (h1 : a < b) (h2 : b < c) : a < c :=
  cr_lt_of_lt_of_le h1 h2.1
private theorem cr_mul_pos {a b : CReal} (ha : (0 : CReal) < a) (hb : (0 : CReal) < b) :
    (0 : CReal) < a * b := by
  have h := CReal.mul_lt_mul_of_pos_left hb ha; rwa [CReal.mul_zero] at h
private theorem cr_sub_pos {a b : CReal} (h : a < b) : (0 : CReal) < b - a :=
  ⟨CReal.sub_nonneg_iff.mpr h.1, fun h0 => h.2 (CReal.sub_eq_zero_iff.mp h0.symm).symm⟩
private theorem cr_lt_of_sub_pos {a b : CReal} (h : (0 : CReal) < b - a) : a < b :=
  ⟨CReal.sub_nonneg_iff.mp h.1, fun heq => h.2 (by rw [heq, CReal.sub_self])⟩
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
private theorem cr_add_lt_add {a b c d : CReal} (h1 : a < b) (h2 : c ≤ d) : a + c < b + d :=
  cr_lt_of_lt_of_le (cr_add_lt_add_right c h1) (CReal.add_le_add_left b h2)
private theorem cr_self_le_add {a b : CReal} (hb : 0 ≤ b) : a ≤ a + b := by
  have h := CReal.add_le_add_left a hb; rwa [CReal.add_zero] at h
private theorem cr_one_add_sq_ge1 (x : CReal) : (1 : CReal) ≤ 1 + x * x :=
  cr_self_le_add (CReal.sq_nonneg x)
private theorem cr_one_add_sq_pos (x : CReal) : (0 : CReal) < 1 + x * x :=
  cr_lt_of_lt_of_le CReal.zero_lt_one (cr_one_add_sq_ge1 x)
private theorem cr_two_mul (x : CReal) : CReal.ofRat 2 * x = x + x := by
  rw [← r_nadd 1 1 2 rfl, CReal.ofRat_add, CReal.ofRat_one, CReal.add_mul, CReal.one_mul]
private theorem cr_half_add_half (x : CReal) :
    CReal.ofRat (1 / 2) * x + CReal.ofRat (1 / 2) * x = x := by
  rw [← CReal.add_mul, ← CReal.ofRat_add, ← r_two_mul, r_two_mul_half, CReal.ofRat_one,
    CReal.one_mul]
private theorem cr_sub_add_cancel (a b : CReal) : a - b + b = a := by
  rw [CReal.sub_eq_add_neg, CReal.add_assoc, CReal.neg_add_cancel, CReal.add_zero]
private theorem cr_add_sub_cancel (a b : CReal) : a + b - b = a := by
  rw [CReal.sub_eq_add_neg, CReal.add_assoc, CReal.add_neg_cancel, CReal.add_zero]
private theorem cr_sq_diff (x y : CReal) : (x - y) * (x + y) = x * x - y * y := by
  rw [CReal.sub_mul, CReal.mul_add, CReal.mul_add, CReal.sub_eq_add_neg, CReal.neg_add,
    show x * x + x * y + (-(y * x) + -(y * y)) = x * x + -(y * y) + (x * y + -(x * y)) by
      rw [CReal.mul_comm y x]; ac_rfl,
    CReal.add_neg_cancel, CReal.add_zero, ← CReal.sub_eq_add_neg]
private theorem cr_ofRat_half_pos : (0 : CReal) < CReal.ofRat (1 / 2) :=
  (CReal.ofRat_lt_iff 0 (1 / 2)).mpr (r_qpos 1 2 rfl rfl)
private theorem cr_ofRat_two_pos : (0 : CReal) < CReal.ofRat 2 :=
  (CReal.ofRat_lt_iff 0 2).mpr (r_nlt 0 2 rfl)
private theorem cr_mul_cancel_right {a b c : CReal} (hc : c ≠ 0) (h : a * c = b * c) : a = b := by
  have h1 := congrArg (· * c⁻¹) h
  rwa [CReal.mul_assoc, CReal.mul_assoc, CReal.mul_inv_cancel hc, CReal.mul_one,
    CReal.mul_one] at h1
private theorem cr_inv_mul_inv {x y : CReal} (hx : x ≠ 0) (hy : y ≠ 0) :
    x⁻¹ * y⁻¹ = (x * y)⁻¹ := by
  have hxy : x * y ≠ 0 := fun h0 => (CReal.mul_eq_zero_iff.mp h0).elim hx hy
  apply cr_mul_cancel_right hxy
  rw [CReal.inv_mul_cancel hxy, show x⁻¹ * y⁻¹ * (x * y) = (x⁻¹ * x) * (y⁻¹ * y) by ac_rfl,
    CReal.inv_mul_cancel hx, CReal.inv_mul_cancel hy, CReal.mul_one]
private theorem cr_sym_add2 {x1 x2 B1 B2 B : CReal}
    (h1 : -B1 ≤ x1 ∧ x1 ≤ B1) (h2 : -B2 ≤ x2 ∧ x2 ≤ B2) (hB : B1 + B2 ≤ B) :
    -B ≤ x1 + x2 ∧ x1 + x2 ≤ B :=
  ⟨CReal.le_trans (CReal.neg_le_neg hB) (by rw [CReal.neg_add]; exact cr_add_le h1.1 h2.1),
   CReal.le_trans (cr_add_le h1.2 h2.2) hB⟩
private theorem cr_sym_sub2 {x1 x2 B1 B2 B : CReal}
    (h1 : -B1 ≤ x1 ∧ x1 ≤ B1) (h2 : -B2 ≤ x2 ∧ x2 ≤ B2) (hB : B1 + B2 ≤ B) :
    -B ≤ x1 - x2 ∧ x1 - x2 ≤ B := by
  rw [CReal.sub_eq_add_neg]
  exact cr_sym_add2 h1
    ⟨CReal.neg_le_neg h2.2, by have h := CReal.neg_le_neg h2.1; rwa [CReal.neg_neg] at h⟩ hB
private theorem cr_sym_add3 {x1 x2 x3 B1 B2 B3 B : CReal}
    (h1 : -B1 ≤ x1 ∧ x1 ≤ B1) (h2 : -B2 ≤ x2 ∧ x2 ≤ B2) (h3 : -B3 ≤ x3 ∧ x3 ≤ B3)
    (hB : B1 + B2 + B3 ≤ B) : -B ≤ x1 + x2 + x3 ∧ x1 + x2 + x3 ≤ B :=
  cr_sym_add2 (cr_sym_add2 h1 h2 (CReal.le_refl _)) h3 hB
private theorem cr_inv_le_one {x : CReal} (hx : 1 ≤ x) : (0 : CReal) ≤ x⁻¹ ∧ x⁻¹ ≤ 1 := by
  have hp : (0 : CReal) < x := cr_lt_of_lt_of_le CReal.zero_lt_one hx
  have hi := rt_creal_inv_pos hp
  have h1 := CReal.mul_le_mul_of_nonneg_right hx hi.1
  rw [CReal.one_mul, CReal.mul_inv_cancel hp.2.symm] at h1; exact ⟨hi.1, h1⟩
private theorem cr_not_lt_of_le {x y : CReal} (h1 : x ≤ y) (h2 : y < x) : False :=
  h2.2 (CReal.le_antisymm h2.1 h1)
private theorem nat_two_mul_succ (r : Nat) : 2 * (r + 1) = (2 * r + 1) + 1 := by
  rw [Nat.mul_add, Nat.mul_one, Nat.add_assoc]
private theorem nat_two_mul_add_one_pos (k : Nat) : 0 < 2 * k + 1 := Nat.succ_pos (2 * k)

/-! ## 1. `cAtanHalf` Tail, Zero, Negation, & Unit Bounds on `[-1/2, 1/2]` -/

private theorem rt_atan_term_anti {u : Rat} (hu0 : 0 ≤ u) (hu1 : u ≤ 1 / 2) :
    ∀ k : Nat, u ^ (2 * (k + 1) + 1) / ((2 * (k + 1) + 1 : Nat) : Rat) ≤
      u ^ (2 * k + 1) / ((2 * k + 1 : Nat) : Rat) := fun k => by
  have hu2 : u ^ 2 ≤ 1 := by
    rw [Rat.pow_succ, Rat.pow_one]
    have h1 := r_mul_le_mul hu1 hu1 hu0 r_half_nn
    rw [r_half_sq] at h1; exact Rat.le_trans h1 (Rat.le_trans r_quarter_le_half r_half_le1)
  have hnum : u ^ (2 * (k + 1) + 1) ≤ u ^ (2 * k + 1) := by
    rw [show 2 * (k + 1) + 1 = (2 * k + 1) + 2 by rw [Nat.mul_add, Nat.mul_one, Nat.add_right_comm],
      rt_rat_pow_add]
    have := Rat.mul_le_mul_of_nonneg_left (c := u ^ (2 * k + 1)) hu2 (Rat.pow_nonneg hu0)
    rwa [Rat.mul_one] at this
  have hden : ((2 * k + 1 : Nat) : Rat) ≤ ((2 * (k + 1) + 1 : Nat) : Rat) :=
    Rat.natCast_le_natCast.mpr
      (Nat.add_le_add_right (Nat.mul_le_mul_left 2 (Nat.le_succ k)) 1)
  exact Rat.le_trans
    (rt_rat_div_le_div_right hnum Rat.natCast_nonneg)
    (rt_rat_div_le_div_left (a := u ^ (2 * k + 1)) (Rat.pow_nonneg hu0)
      (Rat.natCast_pos.mpr (nat_two_mul_add_one_pos k)) hden)

private theorem rt_rat_neg_pow_odd' (q : Rat) (k : Nat) :
    (-q) ^ (2 * k + 1) = -(q ^ (2 * k + 1)) := by
  induction k with
  | zero => rw [Nat.mul_zero, Nat.zero_add, Rat.pow_one, Rat.pow_one]
  | succ j ih =>
    rw [show 2 * (j + 1) + 1 = (2 * j + 1) + 2 by rw [Nat.mul_add, Nat.mul_one, Nat.add_right_comm],
      rt_rat_pow_add (-q) (2 * j + 1) 2, rt_rat_pow_add q (2 * j + 1) 2, ih,
      Rat.pow_succ (-q) 1, Rat.pow_one, Rat.pow_succ q 1, Rat.pow_one,
      Rat.neg_mul q (-q), Rat.mul_neg q q, Rat.neg_neg, Rat.neg_mul]

private theorem rt_atanSum_neg (q : Rat) (N : Nat) : rtAtanSum (-q) N = -rtAtanSum q N := by
  unfold rtAtanSum; rw [← rt_ratSum_neg]
  exact rt_ratSum_congr fun i _ => by
    rw [rt_rat_neg_pow_odd', Rat.div_def, Rat.div_def, Rat.mul_neg, Rat.neg_mul]

public theorem rt_cAtanHalf_neg (hR : RealRefSpec) {x : CReal}
    (hx1 : CReal.ofRat (-(1 / 2)) ≤ x) (hx2 : x ≤ CReal.ofRat (1 / 2)) :
    cAtanHalf (-x) = -cAtanHalf x := by
  have hrat : ∀ q : Rat, -(1 / 2 : Rat) ≤ q → q ≤ 1 / 2 →
      cAtanHalf (-CReal.ofRat q) = -cAtanHalf (CReal.ofRat q) := by
    intro q hq1 hq2
    have hq : q.abs ≤ 1 / 2 := rt_rat_abs_le_iff.mpr ⟨hq1, hq2⟩
    rw [← CReal.ofRat_neg]
    have h1 := hR.cAtanHalf_ofRat_approx hq
    have h2 := hR.cAtanHalf_ofRat_approx (by rwa [Rat.abs_neg] : (-q).abs ≤ 1 / 2)
    have hdiffN : ∀ N : Nat,
        CReal.ofRat (-(4 * twoPowInv N)) ≤
          cAtanHalf (CReal.ofRat (-q)) + cAtanHalf (CReal.ofRat q) ∧
        cAtanHalf (CReal.ofRat (-q)) + cAtanHalf (CReal.ofRat q) ≤ CReal.ofRat (4 * twoPowInv N) :=
      fun N => by
        have ha := h1 N; have hb := h2 N; dsimp only at ha hb
        have hs := rt_atanSum_neg q N; unfold rtAtanSum at hs; rw [hs] at hb
        have h4 : (4 : Rat) * twoPowInv N = 2 * twoPowInv N + 2 * twoPowInv N := by
          rw [← r_nadd 2 2 4 rfl, Rat.add_mul]
        have hsum := cr_add_le hb.1 ha.1; have hsum2 := cr_add_le hb.2 ha.2
        rw [← CReal.ofRat_add] at hsum hsum2
        have hlo : -(4 * twoPowInv N) =
            (-rtAtanSum q N - 2 * twoPowInv N) + (rtAtanSum q N - 2 * twoPowInv N) := by
          rw [h4, Rat.neg_add, Rat.sub_eq_add_neg, Rat.sub_eq_add_neg,
            show -rtAtanSum q N + -(2 * twoPowInv N) + (rtAtanSum q N + -(2 * twoPowInv N)) =
              -(2 * twoPowInv N) + -(2 * twoPowInv N) + (rtAtanSum q N + -rtAtanSum q N) by ac_rfl,
            Rat.add_neg_cancel, Rat.add_zero]
        have hhi : (-rtAtanSum q N + 2 * twoPowInv N) + (rtAtanSum q N + 2 * twoPowInv N) =
            4 * twoPowInv N := by
          rw [h4, show -rtAtanSum q N + 2 * twoPowInv N + (rtAtanSum q N + 2 * twoPowInv N) =
              2 * twoPowInv N + 2 * twoPowInv N + (rtAtanSum q N + -rtAtanSum q N) by ac_rfl,
            Rat.add_neg_cancel, Rat.add_zero]
        exact ⟨hlo ▸ hsum, hhi ▸ hsum2⟩
    exact CReal.le_antisymm
      (CReal.le_of_forall_add_twoPowInv (C := 4) (by decide) fun N => by
        have h := (hdiffN N).2
        rw [← CReal.neg_neg (cAtanHalf (CReal.ofRat q)), ← CReal.sub_eq_add_neg] at h
        exact cr_le_add_of_sub_le h)
      (CReal.le_of_forall_add_twoPowInv (C := 4) (by decide) fun N => by
        have h := CReal.neg_le_neg (hdiffN N).1
        rw [CReal.ofRat_neg (4 * twoPowInv N), CReal.neg_neg, CReal.neg_add, CReal.add_comm,
          ← CReal.sub_eq_add_neg] at h
        exact cr_le_add_of_sub_le h)
  exact rt_creal_eq_of_rat_eq_box (f := fun t => cAtanHalf (-t)) (g := fun t => -cAtanHalf t)
    (lo := -(1 / 2)) (hi := 1 / 2) (Lf := 2) (Lg := 2) (by decide) (by decide)
    (fun a b δ hδ _ _ _ _ hxy => hR.cAtanHalf_lip (x := -a) (y := -b) hδ
      ⟨by have h1 := CReal.neg_le_neg hxy.2
          rwa [← CReal.ofRat_neg, cr_neg_sub, CReal.sub_eq_add_neg, CReal.add_comm,
            ← CReal.neg_neg b, ← CReal.sub_eq_add_neg] at h1,
       by have h1 := CReal.neg_le_neg hxy.1
          rwa [CReal.ofRat_neg, CReal.neg_neg, cr_neg_sub, CReal.sub_eq_add_neg, CReal.add_comm,
            ← CReal.neg_neg b, ← CReal.sub_eq_add_neg] at h1⟩)
    (fun a b δ hδ _ _ _ _ hxy => by
      have h := hR.cAtanHalf_lip hδ hxy
      rw [show -cAtanHalf a - -cAtanHalf b = -(cAtanHalf a - cAtanHalf b) by
        rw [CReal.sub_eq_add_neg, CReal.sub_eq_add_neg, CReal.neg_add]]
      exact ⟨by rw [CReal.ofRat_neg]; exact CReal.neg_le_neg h.2,
             by have h1 := CReal.neg_le_neg h.1; rwa [CReal.ofRat_neg, CReal.neg_neg] at h1⟩)
    hrat hx1 hx2

public theorem rt_cAtanHalf_ofRat_tail (hR : RealRefSpec) {m : Rat} (hm : m.abs ≤ 1 / 2)
    {k : Nat} (_hk : 1 ≤ k) :
    CReal.ofRat (rtAtanSum m k - m.abs ^ (2 * k + 1) / ((2 * k + 1 : Nat) : Rat)) ≤
      cAtanHalf (CReal.ofRat m) ∧
    cAtanHalf (CReal.ofRat m) ≤
      CReal.ofRat (rtAtanSum m k + m.abs ^ (2 * k + 1) / ((2 * k + 1 : Nat) : Rat)) := by
  have hnonneg : ∀ v : Rat, 0 ≤ v → v ≤ 1 / 2 →
      CReal.ofRat (rtAtanSum v k - v ^ (2 * k + 1) / ((2 * k + 1 : Nat) : Rat)) ≤
        cAtanHalf (CReal.ofRat v) ∧
      cAtanHalf (CReal.ofRat v) ≤
        CReal.ofRat (rtAtanSum v k + v ^ (2 * k + 1) / ((2 * k + 1 : Nat) : Rat)) := by
    intro v hv0 hv1
    apply rt_inBall_of_ratSum_tail (by decide : (0 : Rat) ≤ 2)
      (hR.cAtanHalf_ofRat_approx (q := v) (by rwa [Rat.abs_of_nonneg hv0])) (N := k)
    intro M hMk
    have hleib := rt_leibniz_ratSum_rem (fun i => v ^ (2 * i + 1) / ((2 * i + 1 : Nat) : Rat))
      (rt_atan_term_anti hv0 hv1)
      (fun i => by
        rw [Rat.div_def]; exact Rat.mul_nonneg (Rat.pow_nonneg hv0)
          (Rat.le_of_lt (Rat.inv_pos.mpr (Rat.natCast_pos.mpr (nat_two_mul_add_one_pos i))))) hMk
    have heq : ∀ n, ratSum (fun i => (if i % 2 = 1 then (-1 : Rat) else 1) * v ^ (2 * i + 1) /
        ((2 * i + 1 : Nat) : Rat)) n =
        ratSum (fun i => (if i % 2 = 1 then (-1 : Rat) else 1) *
          (v ^ (2 * i + 1) / ((2 * i + 1 : Nat) : Rat))) n := fun n =>
      rt_ratSum_congr fun i _ => by rw [Rat.div_def, Rat.div_def, Rat.mul_assoc]
    change (ratSum _ M - ratSum _ k).abs ≤ _; rw [heq M, heq k]; exact hleib
  rcases @Rat.le_total 0 m with hm0 | hm0
  · rw [Rat.abs_of_nonneg hm0]
    exact hnonneg m hm0 (by rw [Rat.abs_of_nonneg hm0] at hm; exact hm)
  · have hnm0 : 0 ≤ -m := by have h := Rat.neg_le_neg hm0; rwa [Rat.neg_zero] at h
    have hnm1 : -m ≤ 1 / 2 := by
      have h := Rat.neg_le_neg (rt_rat_abs_le_iff.mp hm).1; rwa [Rat.neg_neg] at h
    have h := hnonneg (-m) hnm0 hnm1
    have hneg_eq : cAtanHalf (CReal.ofRat (-m)) = -cAtanHalf (CReal.ofRat m) := by
      rw [CReal.ofRat_neg]
      exact rt_cAtanHalf_neg hR ((CReal.ofRat_le_iff _ _).mpr (rt_rat_abs_le_iff.mp hm).1)
        ((CReal.ofRat_le_iff _ _).mpr (rt_rat_abs_le_iff.mp hm).2)
    rw [hneg_eq, rt_atanSum_neg] at h; rw [Rat.abs_of_nonpos hm0]
    exact ⟨by have h2 := CReal.neg_le_neg h.2
              rwa [CReal.neg_neg, ← CReal.ofRat_neg, Rat.neg_add, Rat.neg_neg,
                ← Rat.sub_eq_add_neg] at h2,
           by have h1 := CReal.neg_le_neg h.1
              rwa [CReal.neg_neg, ← CReal.ofRat_neg, Rat.sub_eq_add_neg, Rat.neg_add,
                Rat.neg_neg, Rat.neg_neg] at h1⟩

public theorem rt_cAtanHalf_zero (hR : RealRefSpec) : cAtanHalf 0 = 0 := by
  have ht := rt_cAtanHalf_ofRat_tail hR (m := 0) (by rw [Rat.abs_zero]; exact r_half_nn)
    (k := 1) (Nat.le_refl 1)
  have hs : rtAtanSum 0 1 = 0 := by
    change (0 : Rat) + (if 0 % 2 = 1 then (-1 : Rat) else 1) * (0 : Rat) ^ 1 / ((1 : Nat) : Rat) = 0
    rw [Rat.pow_one, show ((1 : Nat) : Rat) = 1 from rfl]
    simp only [Nat.zero_mod, Nat.zero_ne_one, ↓reduceIte, Rat.one_mul, r_div_one, Rat.zero_add]
  have hp0 : (0 : Rat) ^ 3 / ((2 * 1 + 1 : Nat) : Rat) = 0 := by
    rw [Rat.pow_succ, Rat.mul_zero, Rat.div_def, Rat.zero_mul]
  rw [hs, Rat.abs_zero, hp0, Rat.sub_eq_add_neg, Rat.neg_zero, Rat.add_zero] at ht
  exact CReal.le_antisymm ht.2 ht.1

public theorem rt_cAtanHalf_nonneg_le_self (hR : RealRefSpec) {x : CReal}
    (hx0 : 0 ≤ x) (hx1 : x ≤ CReal.ofRat (1 / 2)) : 0 ≤ cAtanHalf x ∧ cAtanHalf x ≤ x := by
  have hrat : ∀ q : Rat, 0 ≤ q → q ≤ 1 / 2 →
      (0 : CReal) ≤ cAtanHalf (CReal.ofRat q) ∧ cAtanHalf (CReal.ofRat q) ≤ CReal.ofRat q := by
    intro q hq0 hq1
    have happrox := hR.cAtanHalf_ofRat_approx (q := q) (by rwa [Rat.abs_of_nonneg hq0])
    have hleib : ∀ N, 0 ≤ rtAtanSum q N ∧ rtAtanSum q N ≤ q := fun N => by
      have hnn_term : ∀ i : Nat, 0 ≤ q ^ (2 * i + 1) / ((2 * i + 1 : Nat) : Rat) := fun i => by
        rw [Rat.div_def]
        exact Rat.mul_nonneg (Rat.pow_nonneg hq0)
          (Rat.le_of_lt (Rat.inv_pos.mpr (Rat.natCast_pos.mpr (nat_two_mul_add_one_pos i))))
      have h := rt_leibniz_ratSum_zero_bounds (fun i => q ^ (2 * i + 1) / ((2 * i + 1 : Nat) : Rat))
        (rt_atan_term_anti hq0 hq1) hnn_term N
      have heq : rtAtanSum q N = ratSum (fun i => (if i % 2 = 1 then (-1 : Rat) else 1) *
          (q ^ (2 * i + 1) / ((2 * i + 1 : Nat) : Rat))) N :=
        rt_ratSum_congr fun i _ => by rw [Rat.div_def, Rat.div_def, Rat.mul_assoc]
      have ha0 : q ^ (2 * 0 + 1) / ((2 * 0 + 1 : Nat) : Rat) = q := by
        simp only [Nat.mul_zero, Nat.zero_add, Rat.pow_one, show ((1 : Nat) : Rat) = 1 from rfl,
          r_div_one]
      rw [heq]; rw [ha0] at h; exact h
    exact ⟨rt_ge_of_ratSum_ge (by decide) happrox (N := 0) (L := 0) (fun N _ => (hleib N).1),
           rt_le_of_ratSum_le (by decide) happrox (N := 0) (U := q) (fun N _ => (hleib N).2)⟩
  constructor
  · exact rt_creal_le_of_rat_le_box (f := fun _ => 0) (g := cAtanHalf) (lo := 0) (hi := 1 / 2)
      (Lf := 0) (Lg := 2) Rat.le_refl (by decide)
      (fun _ _ _ _ _ _ _ _ _ => by simp [CReal.sub_self]; exact ⟨CReal.le_refl 0, CReal.le_refl 0⟩)
      (fun _ _ _ hδ _ _ _ _ hxy => hR.cAtanHalf_lip hδ hxy)
      (fun q h1 h2 => (hrat q h1 h2).1) hx0 hx1
  · exact rt_creal_le_of_rat_le_box (f := cAtanHalf) (g := id) (lo := 0) (hi := 1 / 2)
      (Lf := 2) (Lg := 1) (by decide) (by decide)
      (fun _ _ _ hδ _ _ _ _ hxy => hR.cAtanHalf_lip hδ hxy)
      (fun _ _ _ _ _ _ _ _ hxy => by simpa [Rat.one_mul] using hxy)
      (fun q h1 h2 => (hrat q h1 h2).2) hx0 hx1

public theorem rt_cAtanHalf_bounds (hR : RealRefSpec) {x : CReal}
    (hx1 : CReal.ofRat (-(1 / 2)) ≤ x) (hx2 : x ≤ CReal.ofRat (1 / 2)) :
    CReal.ofRat (-(1 / 2)) ≤ cAtanHalf x ∧ cAtanHalf x ≤ CReal.ofRat (1 / 2) := by
  rcases CReal.le_total 0 x with hge | hle
  · have h := rt_cAtanHalf_nonneg_le_self hR hge hx2
    exact ⟨CReal.le_trans ((CReal.ofRat_le_iff _ 0).mpr r_neg_half_le_zero) h.1,
      CReal.le_trans h.2 hx2⟩
  · have hnx2 : -x ≤ CReal.ofRat (1 / 2) := by
      have h := CReal.neg_le_neg hx1; rwa [CReal.ofRat_neg, CReal.neg_neg] at h
    have h := rt_cAtanHalf_nonneg_le_self hR (cr_neg_nonneg hle) hnx2
    rw [rt_cAtanHalf_neg hR hx1 hx2] at h
    exact ⟨by have h2 := CReal.neg_le_neg h.2; rw [CReal.neg_neg, CReal.neg_neg] at h2
              exact CReal.le_trans hx1 h2,
           by have h1 := CReal.neg_le_neg h.1; rw [CReal.neg_zero, CReal.neg_neg] at h1
              exact CReal.le_trans h1 cr_ofRat_half_pos.1⟩

/-! ## 2. Euler Telescoping for `sin(cAtanHalf u)` & `cos(cAtanHalf u)` -/

private theorem rt_cAtanHalf_inc_quad (hR : RealRefSpec) {a b : Rat}
    (ha : a.abs ≤ 1 / 2) (hb : b.abs ≤ 1 / 2) (hab : a ≤ b) :
    CReal.ofRat (-(2 * (b - a) * (b - a))) ≤
      (cAtanHalf (CReal.ofRat b) - cAtanHalf (CReal.ofRat a)) -
        CReal.ofRat ((b - a) / (1 + a * a)) ∧
    (cAtanHalf (CReal.ofRat b) - cAtanHalf (CReal.ofRat a)) -
        CReal.ofRat ((b - a) / (1 + a * a)) ≤
      CReal.ofRat (2 * (b - a) * (b - a)) := by
  have hdx : 0 ≤ b - a := r_sub_nn hab
  have ha2_nn : 0 ≤ a * a := r_sq_nn a
  have ha2_le : a * a ≤ 1 / 4 := by
    have h := r_sq_le_of_abs r_half_nn ha; rwa [r_half_sq] at h
  have halt_pow : ∀ k : Nat, (-(a * a)) ^ k =
      (if k % 2 = 1 then (-1 : Rat) else 1) * a ^ (2 * k) := fun k => by
    induction k with
    | zero =>
      rw [Rat.pow_zero, Nat.mul_zero, Rat.pow_zero]
      simp only [Nat.zero_mod, Nat.zero_ne_one, ↓reduceIte, Rat.mul_one]
    | succ r ih =>
      have hpar : (r + 1) % 2 = 1 ↔ ¬ r % 2 = 1 := by
        rw [Nat.add_mod]; rcases Nat.mod_two_eq_zero_or_one r with h | h <;> rw [h] <;> decide
      rw [Rat.pow_succ, ih, nat_two_mul_succ r, Rat.pow_succ, Rat.pow_succ]
      by_cases hr : r % 2 = 1 <;>
        simp only [hr, hpar, not_true_eq_false, not_false_eq_true, ↓reduceIte, Rat.neg_mul,
          Rat.mul_neg, Rat.one_mul, Rat.neg_neg] <;> ac_rfl
  have hgeom_err : ∀ N : Nat,
      ((b - a) * ratSum (fun k => (if k % 2 = 1 then (-1 : Rat) else 1) * a ^ (2 * k)) N -
        (b - a) / (1 + a * a)).abs ≤ (b - a) * twoPowInv N := fun N => by
    rw [rt_ratSum_congr fun k _ => (halt_pow k).symm]
    have hg := rt_ratSum_geom (-(a * a)) N
    rw [show 1 - -(a * a) = 1 + a * a by rw [Rat.sub_eq_add_neg, Rat.neg_neg]] at hg
    have h1le : (1 : Rat) ≤ 1 + a * a := r_self_le_add ha2_nn
    have hpos : 0 < 1 + a * a := r_lt_of_lt_of_le (r_nlt 0 1 rfl) h1le
    have hsum : ratSum (fun k => (-(a * a)) ^ k) N = (1 - (-(a * a)) ^ N) / (1 + a * a) := by
      have h1 := congrArg ((1 + a * a)⁻¹ * ·) hg
      rwa [← Rat.mul_assoc, Rat.inv_mul_cancel _ (Rat.ne_of_gt hpos), Rat.one_mul,
        Rat.mul_comm (1 + a * a)⁻¹, ← Rat.div_def] at h1
    rw [hsum, show (b - a) * ((1 - (-(a * a)) ^ N) / (1 + a * a)) - (b - a) / (1 + a * a) =
        -((b - a) * (-(a * a)) ^ N / (1 + a * a)) by
      rw [Rat.div_def, Rat.div_def, Rat.div_def, r_sub_mul 1, Rat.one_mul, r_mul_sub,
        Rat.sub_eq_add_neg, Rat.sub_eq_add_neg,
        show (b - a) * (1 + a * a)⁻¹ + -((b - a) * ((-(a * a)) ^ N * (1 + a * a)⁻¹)) +
            -((b - a) * (1 + a * a)⁻¹) =
          -((b - a) * (-(a * a)) ^ N * (1 + a * a)⁻¹) +
            ((b - a) * (1 + a * a)⁻¹ + -((b - a) * (1 + a * a)⁻¹)) by
              rw [Rat.mul_assoc (b - a)]; ac_rfl,
        Rat.add_neg_cancel, Rat.add_zero],
      Rat.abs_neg, rt_rat_abs_div_pos hpos, rt_rat_abs_mul, Rat.abs_of_nonneg hdx,
      rt_rat_abs_pow, Rat.abs_neg, Rat.abs_of_nonneg ha2_nn]
    have h1 : (a * a) ^ N ≤ twoPowInv N :=
      rt_half_pow_eq N ▸ rt_rat_pow_le_pow ha2_nn (Rat.le_trans ha2_le r_quarter_le_half) N
    have h2 : (b - a) * (a * a) ^ N / (1 + a * a) ≤ (b - a) * twoPowInv N / 1 :=
      Rat.le_trans
        (rt_rat_div_le_div_right (Rat.mul_le_mul_of_nonneg_left h1 hdx) (Rat.le_of_lt hpos))
        (rt_rat_div_le_div_left (a := (b - a) * twoPowInv N)
          (Rat.mul_nonneg hdx (rt_twoPowInv_nonneg N)) (by decide) h1le)
    rwa [r_div_one] at h2
  have hsum_diff : ∀ N : Nat,
      ((rtAtanSum b N - rtAtanSum a N) -
        (b - a) * ratSum (fun k => (if k % 2 = 1 then (-1 : Rat) else 1) * a ^ (2 * k)) N).abs ≤
        2 * (b - a) * (b - a) := fun N => by
    have hrew : (rtAtanSum b N - rtAtanSum a N) -
        (b - a) * ratSum (fun k => (if k % 2 = 1 then (-1 : Rat) else 1) * a ^ (2 * k)) N =
        ratSum (fun k => (if k % 2 = 1 then (-1 : Rat) else 1) *
          ((b ^ (2 * k + 1) - a ^ (2 * k + 1)) / ((2 * k + 1 : Nat) : Rat) -
            (b - a) * a ^ (2 * k))) N := by
      unfold rtAtanSum; rw [← rt_ratSum_sub, ← rt_ratSum_scale, ← rt_ratSum_sub]
      apply rt_ratSum_congr; intro k _
      let s : Rat := if k % 2 = 1 then (-1 : Rat) else 1
      change s * b ^ (2 * k + 1) / ((2 * k + 1 : Nat) : Rat) -
          s * a ^ (2 * k + 1) / ((2 * k + 1 : Nat) : Rat) - (b - a) * (s * a ^ (2 * k)) =
        s * ((b ^ (2 * k + 1) - a ^ (2 * k + 1)) / ((2 * k + 1 : Nat) : Rat) -
          (b - a) * a ^ (2 * k))
      rw [Rat.div_def, Rat.div_def, Rat.div_def, r_mul_sub s, r_sub_mul (b ^ (2 * k + 1)),
        r_mul_sub s, show (b - a) * (s * a ^ (2 * k)) = s * ((b - a) * a ^ (2 * k)) by ac_rfl,
        Rat.mul_assoc s, Rat.mul_assoc s]
    rw [hrew]
    have habs := rt_ratSum_abs_le
      (fun k => (if k % 2 = 1 then (-1 : Rat) else 1) *
        ((b ^ (2 * k + 1) - a ^ (2 * k + 1)) / ((2 * k + 1 : Nat) : Rat) - (b - a) * a ^ (2 * k)))
      (fun k => (2 * (b - a) * (b - a)) * twoPowInv (k + 1)) N fun k _ => by
        rw [rt_rat_abs_mul]
        have hs : (if k % 2 = 1 then (-1 : Rat) else 1).abs = 1 := by split <;> decide
        rw [hs, Rat.one_mul]; exact rt_pow_diff_quad_err ha hb hab k
    rw [rt_ratSum_scale, rt_ratSum_twoPowInv_succ] at habs
    have hnn := Rat.mul_nonneg (Rat.mul_nonneg (by decide : (0 : Rat) ≤ 2) hdx) hdx
    have h2 := Rat.mul_le_mul_of_nonneg_left
      (r_sub_le_self (a := (1 : Rat)) (rt_twoPowInv_nonneg N)) hnn
    rw [Rat.mul_one] at h2; exact Rat.le_trans habs h2
  have happroxA := hR.cAtanHalf_ofRat_approx ha
  have happroxB := hR.cAtanHalf_ofRat_approx hb
  let C : Rat := 4 + (b - a)
  have hCnn : 0 ≤ C := Rat.add_nonneg (by decide) hdx
  have hstepN : ∀ N : Nat,
      CReal.ofRat (-(2 * (b - a) * (b - a) + C * twoPowInv N)) ≤
        (cAtanHalf (CReal.ofRat b) - cAtanHalf (CReal.ofRat a)) -
          CReal.ofRat ((b - a) / (1 + a * a)) ∧
      (cAtanHalf (CReal.ofRat b) - cAtanHalf (CReal.ofRat a)) -
          CReal.ofRat ((b - a) / (1 + a * a)) ≤
        CReal.ofRat (2 * (b - a) * (b - a) + C * twoPowInv N) := fun N => by
    have hA := happroxA N; have hB := happroxB N; dsimp only at hA hB
    have hd1 := rt_rat_abs_le_iff.mp (hsum_diff N); have hd2 := rt_rat_abs_le_iff.mp (hgeom_err N)
    let G := (b - a) * ratSum (fun k => (if k % 2 = 1 then (-1 : Rat) else 1) * a ^ (2 * k)) N
    let Q := (b - a) / (1 + a * a)
    have h4 : (4 : Rat) * twoPowInv N = 2 * twoPowInv N + 2 * twoPowInv N := by
      rw [← r_nadd 2 2 4 rfl, Rat.add_mul]
    have htot1 : -(2 * (b - a) * (b - a) + C * twoPowInv N) ≤
        ((rtAtanSum b N - 2 * twoPowInv N) - (rtAtanSum a N + 2 * twoPowInv N)) - Q := by
      have h1 := r_add_le (r_add_le hd1.1 hd2.1) (Rat.le_refl (a := -(4 * twoPowInv N)))
      rw [show -(2 * (b - a) * (b - a)) + -((b - a) * twoPowInv N) + -(4 * twoPowInv N) =
            -(2 * (b - a) * (b - a) + C * twoPowInv N) by
              dsimp only [C]; rw [Rat.add_mul, Rat.neg_add, Rat.neg_add]; ac_rfl,
          show ((rtAtanSum b N - rtAtanSum a N) - G) + (G - Q) + -(4 * twoPowInv N) =
            ((rtAtanSum b N - 2 * twoPowInv N) - (rtAtanSum a N + 2 * twoPowInv N)) - Q by
              simp only [Rat.sub_eq_add_neg, Rat.neg_add, h4]
              rw [show rtAtanSum b N + -rtAtanSum a N + -G + (G + -Q) +
                    (-(2 * twoPowInv N) + -(2 * twoPowInv N)) =
                  rtAtanSum b N + -(2 * twoPowInv N) + (-rtAtanSum a N + -(2 * twoPowInv N)) +
                    -Q + (G + -G) by ac_rfl, Rat.add_neg_cancel, Rat.add_zero]] at h1; exact h1
    have htot2 : ((rtAtanSum b N + 2 * twoPowInv N) - (rtAtanSum a N - 2 * twoPowInv N)) - Q ≤
        2 * (b - a) * (b - a) + C * twoPowInv N := by
      have h1 := r_add_le (r_add_le hd1.2 hd2.2) (Rat.le_refl (a := 4 * twoPowInv N))
      rw [show ((rtAtanSum b N - rtAtanSum a N) - G) + (G - Q) + 4 * twoPowInv N =
            ((rtAtanSum b N + 2 * twoPowInv N) - (rtAtanSum a N - 2 * twoPowInv N)) - Q by
              simp only [Rat.sub_eq_add_neg, Rat.neg_add, Rat.neg_neg, h4]
              rw [show rtAtanSum b N + -rtAtanSum a N + -G + (G + -Q) +
                    (2 * twoPowInv N + 2 * twoPowInv N) =
                  rtAtanSum b N + 2 * twoPowInv N + (-rtAtanSum a N + 2 * twoPowInv N) + -Q +
                    (G + -G) by ac_rfl, Rat.add_neg_cancel, Rat.add_zero],
          show 2 * (b - a) * (b - a) + (b - a) * twoPowInv N + 4 * twoPowInv N =
            2 * (b - a) * (b - a) + C * twoPowInv N by
              dsimp only [C]; rw [Rat.add_mul]; ac_rfl] at h1
      exact h1
    have hc1 := (CReal.ofRat_le_iff _ _).mpr htot1; have hc2 := (CReal.ofRat_le_iff _ _).mpr htot2
    rw [CReal.ofRat_sub, CReal.ofRat_sub] at hc1 hc2
    exact ⟨by rw [CReal.sub_eq_add_neg]; rw [CReal.sub_eq_add_neg] at hc1
              exact CReal.le_trans hc1 (CReal.add_le_add_right _ (cr_sub_le_sub hB.1 hA.2)),
           by rw [CReal.sub_eq_add_neg]; rw [CReal.sub_eq_add_neg] at hc2
              exact CReal.le_trans (CReal.add_le_add_right _ (cr_sub_le_sub hB.2 hA.1)) hc2⟩
  constructor
  · apply CReal.le_of_forall_add_twoPowInv hCnn; intro N
    have h := (hstepN N).1
    rw [Rat.neg_add, CReal.ofRat_add, CReal.ofRat_neg (C * twoPowInv N)] at h
    have h1 := CReal.add_le_add_right (CReal.ofRat (C * twoPowInv N)) h
    rwa [CReal.add_assoc, CReal.neg_add_cancel, CReal.add_zero] at h1
  · apply CReal.le_of_forall_add_twoPowInv hCnn; intro N
    have h := (hstepN N).2; rwa [CReal.ofRat_add] at h

private theorem rt_cSqrt_one_add_sq_bounds (u : CReal)
    (h1 : CReal.ofRat (-(1 / 2)) ≤ u) (h2 : u ≤ CReal.ofRat (1 / 2)) :
    1 ≤ cSqrt (1 + u * u) ∧ cSqrt (1 + u * u) ≤ CReal.ofRat 2 := by
  have hge1 := rt_cSqrt_ge_one (cr_one_add_sq_ge1 u)
  have hu2 : u * u ≤ 1 := by
    have hlo : -(1 : CReal) ≤ u := by
      have h := (CReal.ofRat_le_iff (-1) (-(1 / 2))).mpr r_neg1_le_neg_half
      rw [CReal.ofRat_neg, CReal.ofRat_one] at h; exact CReal.le_trans h h1
    have hhi : u ≤ 1 := CReal.le_trans h2 ((CReal.ofRat_le_iff (1 / 2) 1).mpr r_half_le1)
    have hm := rt_creal_mul_abs_bound (u := u) (v := u) (Bu := 1) (Bv := 1) ⟨hlo, hhi⟩ ⟨hlo, hhi⟩
    rw [CReal.mul_one] at hm; exact hm.2
  have hle4 : 1 + u * u ≤ CReal.ofRat 2 * CReal.ofRat 2 := by
    have h2' : 1 + u * u ≤ CReal.ofRat 2 := by
      rw [← r_nadd 1 1 2 rfl, CReal.ofRat_add, CReal.ofRat_one]
      exact CReal.add_le_add_left 1 hu2
    have h4 : CReal.ofRat 2 ≤ CReal.ofRat 2 * CReal.ofRat 2 := by
      rw [← CReal.ofRat_mul, r_nmul 2 2 4 rfl]; exact (CReal.ofRat_le_iff 2 4).mpr (r_nle 2 4 rfl)
    exact CReal.le_trans h2' h4
  have hle2 : cSqrt (1 + u * u) ≤ CReal.ofRat 2 := by
    have h := rt_cSqrt_mono (cr_one_add_sq_pos u).1 hle4
    have h2nn : (0 : CReal) ≤ CReal.ofRat 2 := (CReal.ofRat_le_iff 0 2).mpr (by decide)
    have h4 : cSqrt (CReal.ofRat 2 * CReal.ofRat 2) = CReal.ofRat 2 :=
      CReal.eq_of_sq_eq (cSqrt_nonneg _) h2nn (cSqrt_mul_self (CReal.mul_nonneg h2nn h2nn))
    rwa [h4] at h
  exact ⟨hge1, hle2⟩

private theorem rt_cSqrt_one_add_sq_inv_lip {a b : CReal} {δ : Rat} (_hδ : 0 ≤ δ)
    (ha1 : CReal.ofRat (-(1 / 2)) ≤ a) (ha2 : a ≤ CReal.ofRat (1 / 2))
    (hb1 : CReal.ofRat (-(1 / 2)) ≤ b) (hb2 : b ≤ CReal.ofRat (1 / 2))
    (hxy : CReal.ofRat (-δ) ≤ a - b ∧ a - b ≤ CReal.ofRat δ) :
    -CReal.ofRat δ ≤ (cSqrt (1 + a * a))⁻¹ - (cSqrt (1 + b * b))⁻¹ ∧
    (cSqrt (1 + a * a))⁻¹ - (cSqrt (1 + b * b))⁻¹ ≤ CReal.ofRat δ := by
  let sa := cSqrt (1 + a * a); let sb := cSqrt (1 + b * b)
  have hsa := rt_cSqrt_one_add_sq_bounds a ha1 ha2
  have hsb := rt_cSqrt_one_add_sq_bounds b hb1 hb2
  have hsa_pos : (0 : CReal) < sa := cr_lt_of_lt_of_le CReal.zero_lt_one hsa.1
  have hsb_pos : (0 : CReal) < sb := cr_lt_of_lt_of_le CReal.zero_lt_one hsb.1
  have hsum_ge1 : (1 : CReal) ≤ sa + sb := CReal.le_trans hsa.1 (cr_self_le_add hsb_pos.1)
  have hdiff_s : sb - sa = (b - a) * (a + b) / (sa + sb) := by
    have hden : sa + sb ≠ 0 := (cr_lt_of_lt_of_le CReal.zero_lt_one hsum_ge1).2.symm
    have h1 : (sb - sa) * (sa + sb) = (b - a) * (a + b) := by
      rw [CReal.add_comm sa sb, cr_sq_diff sb sa, cSqrt_mul_self (cr_one_add_sq_pos b).1,
        cSqrt_mul_self (cr_one_add_sq_pos a).1, CReal.add_comm a b, cr_sq_diff b a,
        CReal.sub_eq_add_neg, CReal.neg_add,
        show 1 + b * b + (-1 + -(a * a)) = b * b + -(a * a) + (1 + -1) by ac_rfl,
        CReal.add_neg_cancel, CReal.add_zero, ← CReal.sub_eq_add_neg]
    have h2 := congrArg (· * (sa + sb)⁻¹) h1
    rwa [CReal.mul_assoc, CReal.mul_inv_cancel hden, CReal.mul_one, ← CReal.div_eq_mul_inv] at h2
  have hinv_diff : sa⁻¹ - sb⁻¹ = (sb - sa) * (sa * sb)⁻¹ := by
    have h1 := hsa_pos.2.symm; have h2 := hsb_pos.2.symm
    have h3 : sa * sb ≠ 0 := fun h0 => (CReal.mul_eq_zero_iff.mp h0).elim h1 h2
    have hm : (sa⁻¹ - sb⁻¹) * (sa * sb) = sb - sa := by
      rw [CReal.sub_mul, show sa⁻¹ * (sa * sb) = (sa⁻¹ * sa) * sb by ac_rfl,
        CReal.inv_mul_cancel h1, CReal.one_mul, show sb⁻¹ * (sa * sb) = (sb⁻¹ * sb) * sa by ac_rfl,
        CReal.inv_mul_cancel h2, CReal.one_mul]
    have h4 := congrArg (· * (sa * sb)⁻¹) hm
    rwa [CReal.mul_assoc, CReal.mul_inv_cancel h3, CReal.mul_one] at h4
  have hden_ge1 : 1 ≤ sa * sb := by
    have h1 := CReal.mul_le_mul_of_nonneg_left hsb.1 hsa_pos.1
    rw [CReal.mul_one] at h1; exact CReal.le_trans hsa.1 h1
  have hinv_le1 := cr_inv_le_one hden_ge1; have hsum_inv := cr_inv_le_one hsum_ge1
  have hba_ab := rt_creal_mul_abs_bound (u := b - a) (v := a + b) (Bu := CReal.ofRat δ) (Bv := 1)
    ⟨by have h := CReal.neg_le_neg hxy.2; rwa [cr_neg_sub] at h,
     by have h := CReal.neg_le_neg hxy.1; rwa [CReal.ofRat_neg, CReal.neg_neg, cr_neg_sub] at h⟩
    ⟨by have hs : CReal.ofRat (-(1 / 2)) + CReal.ofRat (-(1 / 2)) = -1 := by
          rw [← CReal.ofRat_add, ← Rat.neg_add, ← r_two_mul, r_two_mul_half, CReal.ofRat_neg]; rfl
        rw [← hs]; exact cr_add_le ha1 hb1,
     by have hs : CReal.ofRat (1 / 2) + CReal.ofRat (1 / 2) = 1 := by
          rw [← CReal.ofRat_add, ← r_two_mul, r_two_mul_half]; rfl
        rw [← hs]; exact cr_add_le ha2 hb2⟩
  rw [CReal.mul_one] at hba_ab
  have hsd := rt_creal_mul_abs_bound hba_ab (Bv := 1)
    ⟨cr_neg_le_of_nonneg hsum_inv.1 CReal.zero_lt_one.1, hsum_inv.2⟩
  rw [CReal.mul_one, ← CReal.div_eq_mul_inv, ← hdiff_s] at hsd
  have hfin := rt_creal_mul_abs_bound hsd (Bv := 1)
    ⟨cr_neg_le_of_nonneg hinv_le1.1 CReal.zero_lt_one.1, hinv_le1.2⟩
  rwa [CReal.mul_one, ← hinv_diff] at hfin

private theorem rt_atanHalf_er_poly (a h : Rat) :
    let A := 1 + a * a
    A * (A * A) - (A + (2 * a * h + h * h)) * ((A - a * h) * (A - a * h)) =
      h * h * (2 * a * a * a * a + a * a - 1 + 2 * a * h - a * a * h * h) := by
  suffices ∀ A : Rat, A = 1 + a * a →
      A * (A * A) - (A + (2 * a * h + h * h)) * ((A - a * h) * (A - a * h)) =
        h * h * (2 * a * a * a * a + a * a - 1 + 2 * a * h - a * a * h * h) from this _ rfl
  intro A hA_eq
  have h1 : (A - a * h) * (A - a * h) = A * A - 2 * a * h * A + a * a * (h * h) := by
    rw [r_sub_mul, r_mul_sub, r_mul_sub, r_two_mul, Rat.add_mul, Rat.add_mul]
    simp only [Rat.sub_eq_add_neg, Rat.neg_add, Rat.neg_neg]
    rw [show A * (a * h) = a * h * A by ac_rfl, show a * h * (a * h) = a * a * (h * h) by ac_rfl]
    ac_rfl
  have h2 : (A + 2 * a * h) * ((A - a * h) * (A - a * h)) =
      A * (A * A) + h * h * (-(3 * (a * a * A)) + 2 * a * a * a * h) := by
    rw [h1, Rat.add_mul A, Rat.mul_add A, r_mul_sub A, Rat.mul_add (2 * a * h),
      r_mul_sub (2 * a * h),
      show A * (2 * a * h * A) = 2 * a * h * (A * A) by ac_rfl,
      show 2 * a * h * (2 * a * h * A) = h * h * (4 * (a * a * A)) by
        rw [show 2 * a * h * (2 * a * h * A) = (2 * 2) * (h * h * (a * a * A)) by ac_rfl,
          r_nmul 2 2 4 rfl]; ac_rfl,
      show A * (a * a * (h * h)) = h * h * (a * a * A) by ac_rfl,
      show 2 * a * h * (a * a * (h * h)) = h * h * (2 * a * a * a * h) by ac_rfl,
      show (4 : Rat) * (a * a * A) = a * a * A + 3 * (a * a * A) by
        rw [← r_nadd 1 3 4 rfl, Rat.add_mul, Rat.one_mul], Rat.mul_add (h * h)]
    simp only [Rat.sub_eq_add_neg, Rat.neg_add, Rat.mul_add, Rat.mul_neg]
    rw [show A * (A * A) + -(2 * a * h * (A * A)) + h * h * (a * a * A) +
        (2 * a * h * (A * A) + (-(h * h * (a * a * A)) + -(h * h * (3 * (a * a * A)))) +
          h * h * (2 * a * a * a * h)) =
        A * (A * A) + (-(h * h * (3 * (a * a * A))) + h * h * (2 * a * a * a * h)) +
          (2 * a * h * (A * A) + -(2 * a * h * (A * A))) +
          (h * h * (a * a * A) + -(h * h * (a * a * A))) by ac_rfl,
      Rat.add_neg_cancel, Rat.add_neg_cancel, Rat.add_zero, Rat.add_zero]
  have h3 : 3 * (a * a * A) - A * A = 2 * a * a * a * a + a * a - 1 := by
    have h3a : (3 : Rat) * (a * a * A) - A * A = (2 * (a * a) - 1) * A := by
      rw [hA_eq, r_sub_mul, Rat.one_mul, ← r_nadd 2 1 3 rfl, Rat.add_mul 2 1, Rat.one_mul,
        Rat.mul_add (1 + a * a), Rat.mul_one, Rat.sub_eq_add_neg, Rat.sub_eq_add_neg, Rat.neg_add,
        show 2 * (a * a * (1 + a * a)) + a * a * (1 + a * a) +
            (-(1 + a * a) + -((1 + a * a) * (a * a))) =
          2 * (a * a) * (1 + a * a) + -(1 + a * a) +
            (a * a * (1 + a * a) + -(a * a * (1 + a * a))) by
              rw [Rat.mul_comm (1 + a * a) (a * a)]; ac_rfl,
        Rat.add_neg_cancel, Rat.add_zero]
    rw [h3a, hA_eq, Rat.mul_add, Rat.mul_one, r_sub_mul, Rat.one_mul,
      show 2 * (a * a) * (a * a) = 2 * a * a * a * a by ac_rfl, r_two_mul (a * a)]
    simp only [Rat.sub_eq_add_neg]
    rw [show a * a + a * a + -1 + (2 * a * a * a * a + -(a * a)) =
        2 * a * a * a * a + a * a + -1 + (a * a + -(a * a)) by ac_rfl,
      Rat.add_neg_cancel, Rat.add_zero]
  have h4 : 2 * a * h * A - 2 * a * a * a * h = 2 * a * h := by
    rw [hA_eq, Rat.mul_add, Rat.mul_one, Rat.sub_eq_add_neg,
      show 2 * a * h * (a * a) = 2 * a * a * a * h by ac_rfl,
      Rat.add_assoc, Rat.add_neg_cancel, Rat.add_zero]
  rw [show A + (2 * a * h + h * h) = (A + 2 * a * h) + h * h by ac_rfl,
    Rat.add_mul (A + 2 * a * h), h2, h1,
    show A * (A * A) - (A * (A * A) + h * h * (-(3 * (a * a * A)) + 2 * a * a * a * h) +
        h * h * (A * A - 2 * a * h * A + a * a * (h * h))) =
      h * h * ((3 * (a * a * A) - A * A) + (2 * a * h * A - 2 * a * a * a * h) -
        a * a * h * h) by
      simp only [Rat.sub_eq_add_neg, Rat.neg_add, Rat.neg_neg, Rat.mul_add, Rat.mul_neg]
      rw [show A * (A * A) + (-(A * (A * A)) + (h * h * (3 * (a * a * A)) +
            -(h * h * (2 * a * a * a * h))) +
          (-(h * h * (A * A)) + h * h * (2 * a * h * A) + -(h * h * (a * a * (h * h))))) =
          h * h * (3 * (a * a * A)) + -(h * h * (A * A)) +
            (h * h * (2 * a * h * A) + -(h * h * (2 * a * a * a * h))) +
            -(h * h * (a * a * h * h)) + (A * (A * A) + -(A * (A * A))) by
              rw [show a * a * (h * h) = a * a * h * h by ac_rfl]; ac_rfl,
        Rat.add_neg_cancel, Rat.add_zero], h3, h4]

private theorem rt_atanHalf_er_bound {a b : Rat}
    (ha1 : -(1 / 2 : Rat) ≤ a) (hab : a ≤ b) (hb2 : b ≤ 1 / 2)
    (hh0 : 0 ≤ b - a) (hh1 : b - a ≤ 1)
    (h1pa2_ge1 : (1 : Rat) ≤ 1 + a * a) (h1pa2_pos : 0 < 1 + a * a)
    (hd_bnd : 0 ≤ (b - a) / (1 + a * a) ∧ (b - a) / (1 + a * a) ≤ b - a)
    (hsa : 1 ≤ cSqrt (1 + CReal.ofRat a * CReal.ofRat a) ∧
      cSqrt (1 + CReal.ofRat a * CReal.ofRat a) ≤ CReal.ofRat 2) :
    let h := b - a; let d := h / (1 + a * a)
    let r := cSqrt (1 + CReal.ofRat a * CReal.ofRat a) / cSqrt (1 + CReal.ofRat b * CReal.ofRat b)
    (-CReal.ofRat (4 * h * h) ≤ r - CReal.ofRat (1 - a * d)) ∧
    r - CReal.ofRat (1 - a * d) ≤ CReal.ofRat (4 * h * h) := by
  dsimp only
  have ha2 := Rat.le_trans hab hb2; have hb1 := Rat.le_trans ha1 hab
  have ha : a.abs ≤ 1 / 2 := rt_rat_abs_le_iff.mpr ⟨ha1, ha2⟩
  let h := b - a; let d := h / (1 + a * a)
  have hh2_nn : 0 ≤ h * h := Rat.mul_nonneg hh0 hh0; have ha2_nn : 0 ≤ a * a := r_sq_nn a
  let sa := cSqrt (1 + CReal.ofRat a * CReal.ofRat a)
  let sb := cSqrt (1 + CReal.ofRat b * CReal.ofRat b); let r := sa / sb
  have hsb := rt_cSqrt_one_add_sq_bounds (CReal.ofRat b) ((CReal.ofRat_le_iff _ _).mpr hb1)
    ((CReal.ofRat_le_iff _ _).mpr hb2)
  have hsb_pos : (0 : CReal) < sb := cr_lt_of_lt_of_le CReal.zero_lt_one hsb.1
  have hr_lo : CReal.ofRat (1 / 2) ≤ r := by
    have h1 := CReal.mul_le_mul_of_nonneg_left hsb.2 cr_ofRat_half_pos.1
    rw [← CReal.ofRat_mul (1 / 2) 2, r_half_mul_two, CReal.ofRat_one] at h1
    have h2 := CReal.mul_le_mul_of_nonneg_right (CReal.le_trans h1 hsa.1)
      (rt_creal_inv_pos hsb_pos).1
    rwa [CReal.mul_assoc, CReal.mul_inv_cancel hsb_pos.2.symm, CReal.mul_one,
      ← CReal.div_eq_mul_inv] at h2
  have hsq : ∀ q : Rat, cSqrt (1 + CReal.ofRat q * CReal.ofRat q) *
      cSqrt (1 + CReal.ofRat q * CReal.ofRat q) = CReal.ofRat (1 + q * q) := fun q => by
    rw [cSqrt_mul_self (cr_one_add_sq_pos _).1, CReal.ofRat_add, CReal.ofRat_one, CReal.ofRat_mul]
  have hr2 : r * r = CReal.ofRat ((1 + a * a) / (1 + b * b)) := by
    dsimp only [r]; rw [CReal.ofRat_div, ← hsq a, ← hsq b, CReal.div_eq_mul_inv,
      CReal.div_eq_mul_inv, ← cr_inv_mul_inv hsb_pos.2.symm hsb_pos.2.symm]; ac_rfl
  have h1pb2_ge1 : (1 : Rat) ≤ 1 + b * b := r_self_le_add (r_sq_nn b)
  have h1pb2_pos : 0 < 1 + b * b := r_lt_of_lt_of_le (r_nlt 0 1 rfl) h1pb2_ge1
  have hden_ge1 : (1 : Rat) ≤ (1 + b * b) * (1 + a * a) * (1 + a * a) := by
    have h1 := r_mul_le_mul h1pb2_ge1 h1pa2_ge1 (by decide) (Rat.le_of_lt h1pa2_pos)
    rw [Rat.mul_one] at h1
    have h2 := r_mul_le_mul h1 h1pa2_ge1 (by decide) (Rat.le_of_lt h1pa2_pos)
    rwa [Rat.mul_one] at h2
  have hden_pos : 0 < (1 + b * b) * (1 + a * a) * (1 + a * a) :=
    r_lt_of_lt_of_le (r_nlt 0 1 rfl) hden_ge1
  have hdiff_sq : (1 + a * a) / (1 + b * b) - (1 - a * d) * (1 - a * d) =
      h * h * (2 * a * a * a * a + a * a - 1 + 2 * a * h - a * a * h * h) /
        ((1 + b * b) * (1 + a * a) * (1 + a * a)) := by
    have hB_eq : 1 + b * b = (1 + a * a) + (2 * a * h + h * h) := by
      rw [show b = a + h by dsimp only [h]; rw [Rat.add_comm, Rat.sub_add_cancel],
        Rat.add_mul, Rat.mul_add, Rat.mul_add, r_two_mul, Rat.add_mul, Rat.mul_comm h a]; ac_rfl
    have h1mad : (1 - a * d) * (1 + a * a) = (1 + a * a) - a * h := by
      rw [r_sub_mul, Rat.one_mul, Rat.mul_assoc a d, Rat.div_mul_cancel (Rat.ne_of_gt h1pa2_pos)]
    have hmul : ((1 + a * a) / (1 + b * b) - (1 - a * d) * (1 - a * d)) *
        ((1 + b * b) * (1 + a * a) * (1 + a * a)) =
        h * h * (2 * a * a * a * a + a * a - 1 + 2 * a * h - a * a * h * h) := by
      rw [r_sub_mul, Rat.div_def (1 + a * a),
        show (1 + a * a) * (1 + b * b)⁻¹ * ((1 + b * b) * (1 + a * a) * (1 + a * a)) =
          (1 + a * a) * ((1 + a * a) * (1 + a * a)) * ((1 + b * b)⁻¹ * (1 + b * b)) by ac_rfl,
        Rat.inv_mul_cancel _ (Rat.ne_of_gt h1pb2_pos), Rat.mul_one,
        show (1 - a * d) * (1 - a * d) * ((1 + b * b) * (1 + a * a) * (1 + a * a)) =
          (1 + b * b) * (((1 - a * d) * (1 + a * a)) * ((1 - a * d) * (1 + a * a))) by ac_rfl,
        h1mad, hB_eq]; exact rt_atanHalf_er_poly a h
    have h1 := congrArg (· * ((1 + b * b) * (1 + a * a) * (1 + a * a))⁻¹) hmul
    rwa [Rat.mul_assoc, Rat.mul_inv_cancel _ (Rat.ne_of_gt hden_pos), Rat.mul_one,
      ← Rat.div_def] at h1
  have hpoly_abs : (2 * a * a * a * a + a * a - 1 + 2 * a * h - a * a * h * h).abs ≤ 4 := by
    have ha2_le : a * a ≤ 1 / 4 := by have h' := r_sq_le_of_abs r_half_nn ha; rwa [r_half_sq] at h'
    have ha4_le : a * a * (a * a) ≤ 1 / 16 := by
      have h' := r_mul_le_mul ha2_le ha2_le ha2_nn (r_qnn 1 4 rfl)
      rwa [r_qmul 1 4 1 4 1 16 rfl rfl rfl rfl] at h'
    have hah : -h ≤ 2 * a * h ∧ 2 * a * h ≤ h := by
      have hlo := Rat.mul_le_mul_of_nonneg_left ha1 (by decide : (0 : Rat) ≤ 2)
      have hhi := Rat.mul_le_mul_of_nonneg_left ha2 (by decide : (0 : Rat) ≤ 2)
      rw [Rat.mul_neg, r_two_mul_half] at hlo; rw [r_two_mul_half] at hhi
      have h1 := Rat.mul_le_mul_of_nonneg_right hlo hh0; rw [Rat.neg_mul, Rat.one_mul] at h1
      have h2 := Rat.mul_le_mul_of_nonneg_right hhi hh0; rw [Rat.one_mul] at h2; exact ⟨h1, h2⟩
    have ha2h2 : 0 ≤ a * a * h * h ∧ a * a * h * h ≤ 1 / 4 := by
      have hh2 : h * h ≤ 1 := by
        have h' := r_mul_le_mul hh1 hh1 hh0 (by decide); rwa [Rat.mul_one] at h'
      have h1 := Rat.mul_le_mul_of_nonneg_left hh2 ha2_nn; rw [Rat.mul_one, ← Rat.mul_assoc] at h1
      exact ⟨Rat.mul_nonneg (Rat.mul_nonneg ha2_nn hh0) hh0, Rat.le_trans h1 ha2_le⟩
    rw [show 2 * a * a * a * a + a * a - 1 + 2 * a * h - a * a * h * h =
        2 * (a * a * (a * a)) + a * a - 1 + 2 * a * h - a * a * h * h by ac_rfl, rt_rat_abs_le_iff]
    have hlo1 : (-1 : Rat) ≤ 2 * (a * a * (a * a)) + a * a - 1 := by
      have h' := Rat.add_le_add_right (c := (-1 : Rat)).mpr (Rat.add_nonneg
        (Rat.mul_nonneg (by decide : (0 : Rat) ≤ 2) (Rat.mul_nonneg ha2_nn ha2_nn)) ha2_nn)
      rwa [Rat.zero_add, ← Rat.sub_eq_add_neg] at h'
    have hlo2 : (-2 : Rat) ≤ 2 * (a * a * (a * a)) + a * a - 1 + 2 * a * h := by
      have h' := r_add_le hlo1 (Rat.le_trans (Rat.neg_le_neg hh1) hah.1)
      rwa [← Rat.neg_add, r_nadd 1 1 2 rfl] at h'
    have hhi1 : 2 * (a * a * (a * a)) + a * a ≤ 1 := by
      have h1 := Rat.mul_le_mul_of_nonneg_left ha4_le (by decide : (0 : Rat) ≤ 2)
      rw [r_nmul_q 2 1 16 1 8 rfl rfl rfl] at h1
      have h2 := r_add_le h1 ha2_le; rw [r_qadd 1 8 1 4 3 8 rfl rfl rfl rfl] at h2
      exact Rat.le_trans h2 (by have h' := r_qle 3 8 1 1 rfl rfl rfl; rwa [r_div_one] at h')
    have hhi2 : 2 * (a * a * (a * a)) + a * a - 1 + 2 * a * h ≤ 1 := by
      have h1 := r_add_le (r_sub_le_sub hhi1 (Rat.le_refl (a := (1 : Rat))))
        (Rat.le_trans hah.2 hh1)
      rwa [Rat.sub_self, Rat.zero_add] at h1
    exact ⟨Rat.le_trans (by rw [Rat.sub_eq_add_neg, ← Rat.neg_add, r_nadd 2 1 3 rfl]
                            exact Rat.neg_le_neg (r_nle 3 4 rfl))
            (r_sub_le_sub hlo2 (Rat.le_trans ha2h2.2 (Rat.le_trans r_quarter_le_half r_half_le1))),
           Rat.le_trans (r_sub_le_self ha2h2.1) (Rat.le_trans hhi2 (r_nle 1 4 rfl))⟩
  have hsq_abs : ((1 + a * a) / (1 + b * b) - (1 - a * d) * (1 - a * d)).abs ≤ 4 * h * h := by
    rw [hdiff_sq, rt_rat_abs_div_pos hden_pos, rt_rat_abs_mul, Rat.abs_of_nonneg hh2_nn]
    have hdiv := Rat.le_trans
      (rt_rat_div_le_div_right (Rat.mul_le_mul_of_nonneg_left hpoly_abs hh2_nn)
        (Rat.le_of_lt hden_pos))
      (rt_rat_div_le_div_left (a := h * h * 4) (Rat.mul_nonneg hh2_nn (by decide)) (by decide)
        hden_ge1)
    rw [r_div_one, show h * h * 4 = 4 * h * h by ac_rfl] at hdiv; exact hdiv
  have had_hi : a * d ≤ 1 / 2 := by
    have h1 := Rat.mul_le_mul_of_nonneg_right ha2 hd_bnd.1
    have h2 := Rat.mul_le_mul_of_nonneg_left (Rat.le_trans hd_bnd.2 hh1) r_half_nn
    rw [Rat.mul_one] at h2; exact Rat.le_trans h1 h2
  have hsum_ge1 : 1 ≤ r + CReal.ofRat (1 - a * d) := by
    have h1m : CReal.ofRat (1 / 2) ≤ CReal.ofRat (1 - a * d) :=
      (CReal.ofRat_le_iff _ _).mpr (by
        have h' := r_sub_le_sub (a := (1 : Rat)) (b := 1) Rat.le_refl had_hi
        rwa [r_one_sub_half] at h')
    have h12 : CReal.ofRat (1 / 2) + CReal.ofRat (1 / 2) = 1 := by
      rw [← CReal.ofRat_add, ← r_two_mul, r_two_mul_half]; rfl
    rw [← h12]; exact cr_add_le hr_lo h1m
  have hinv_le1 := cr_inv_le_one hsum_ge1
  have her_eq : r - CReal.ofRat (1 - a * d) =
      (r * r - CReal.ofRat (1 - a * d) * CReal.ofRat (1 - a * d)) *
        (r + CReal.ofRat (1 - a * d))⁻¹ := by
    have hne : r + CReal.ofRat (1 - a * d) ≠ 0 :=
      (cr_lt_of_lt_of_le CReal.zero_lt_one hsum_ge1).2.symm
    have hm : (r - CReal.ofRat (1 - a * d)) * (r + CReal.ofRat (1 - a * d)) =
        r * r - CReal.ofRat (1 - a * d) * CReal.ofRat (1 - a * d) := cr_sq_diff _ _
    have h1 := congrArg (· * (r + CReal.ofRat (1 - a * d))⁻¹) hm
    rwa [CReal.mul_assoc, CReal.mul_inv_cancel hne, CReal.mul_one] at h1
  rw [her_eq, hr2, ← CReal.ofRat_mul, ← CReal.ofRat_sub]
  have h1 := rt_rat_abs_le_iff.mp hsq_abs
  have hm := rt_creal_mul_abs_bound (Bu := CReal.ofRat (4 * h * h)) (Bv := 1)
    ⟨by rw [← CReal.ofRat_neg]; exact (CReal.ofRat_le_iff _ _).mpr h1.1,
     (CReal.ofRat_le_iff _ _).mpr h1.2⟩
    ⟨cr_neg_le_of_nonneg hinv_le1.1 CReal.zero_lt_one.1, hinv_le1.2⟩
  rwa [CReal.mul_one] at hm

private theorem rt_atanHalf_rot_quad (hR : RealRefSpec) :
    let R : CReal → CReal :=
    fun t => (cCos (cAtanHalf t) + t * cSin (cAtanHalf t)) / cSqrt (1 + t * t)
    let I : CReal → CReal :=
    fun t => (t * cCos (cAtanHalf t) - cSin (cAtanHalf t)) / cSqrt (1 + t * t)
    ∀ a b : Rat, -(1 / 2 : Rat) ≤ a → a ≤ b → b ≤ 1 / 2 →
      (CReal.ofRat (-(200 * (b - a) * (b - a))) ≤ R (CReal.ofRat b) - R (CReal.ofRat a) ∧
       R (CReal.ofRat b) - R (CReal.ofRat a) ≤ CReal.ofRat (200 * (b - a) * (b - a))) ∧
      (CReal.ofRat (-(200 * (b - a) * (b - a))) ≤ I (CReal.ofRat b) - I (CReal.ofRat a) ∧
       I (CReal.ofRat b) - I (CReal.ofRat a) ≤ CReal.ofRat (200 * (b - a) * (b - a))) := by
  dsimp only
  let R : CReal → CReal :=
    fun t => (cCos (cAtanHalf t) + t * cSin (cAtanHalf t)) / cSqrt (1 + t * t)
  let I : CReal → CReal :=
    fun t => (t * cCos (cAtanHalf t) - cSin (cAtanHalf t)) / cSqrt (1 + t * t)
  intro a b ha1 hab hb2
  have ha2 := Rat.le_trans hab hb2; have hb1 := Rat.le_trans ha1 hab
  have ha : a.abs ≤ 1 / 2 := rt_rat_abs_le_iff.mpr ⟨ha1, ha2⟩
  have hb : b.abs ≤ 1 / 2 := rt_rat_abs_le_iff.mpr ⟨hb1, hb2⟩
  let h : Rat := b - a; have hh0 : 0 ≤ h := r_sub_nn hab
  have hh1 : h ≤ 1 := by
    have h1 := r_sub_le_sub hb2 ha1
    rwa [Rat.sub_eq_add_neg (1 / 2 : Rat), Rat.neg_neg, ← r_two_mul, r_two_mul_half] at h1
  have hh2_nn : 0 ≤ h * h := Rat.mul_nonneg hh0 hh0
  let Δ : CReal := cAtanHalf (CReal.ofRat b) - cAtanHalf (CReal.ofRat a)
  let d : Rat := h / (1 + a * a); have ha2_nn : 0 ≤ a * a := r_sq_nn a
  have h1pa2_ge1 : (1 : Rat) ≤ 1 + a * a := r_self_le_add ha2_nn
  have h1pa2_pos : 0 < 1 + a * a := r_lt_of_lt_of_le (r_nlt 0 1 rfl) h1pa2_ge1
  have hd_bnd : 0 ≤ d ∧ d ≤ h := by
    dsimp only [d]; have h1 := rt_rat_div_le_div_left (a := h) hh0 (by decide) h1pa2_ge1
    rw [r_div_one] at h1
    exact ⟨by rw [Rat.div_def]; exact Rat.mul_nonneg hh0 (Rat.le_of_lt (Rat.inv_pos.mpr h1pa2_pos)),
      h1⟩
  have hΔlip : -CReal.ofRat (2 * h) ≤ Δ ∧ Δ ≤ CReal.ofRat (2 * h) := by
    have hl := hR.cAtanHalf_lip (x := CReal.ofRat b) (y := CReal.ofRat a) (δ := h) hh0
      ⟨by rw [← CReal.ofRat_sub]; exact (CReal.ofRat_le_iff _ _).mpr (r_neg_le_of_nonneg hh0 hh0),
       by rw [← CReal.ofRat_sub]; exact CReal.le_refl _⟩
    dsimp only [Δ]; exact ⟨by rw [← CReal.ofRat_neg]; exact hl.1, hl.2⟩
  have hΔsq : Δ * Δ ≤ CReal.ofRat (4 * h * h) := by
    have hm := rt_creal_mul_abs_bound hΔlip hΔlip
    rw [← CReal.ofRat_mul, show (2 * h) * (2 * h) = 4 * h * h by
      rw [show (2 * h) * (2 * h) = (2 * 2) * h * h by ac_rfl, r_nmul 2 2 4 rfl]] at hm; exact hm.2
  let ec : CReal := cCos Δ - 1; let es : CReal := cSin Δ - CReal.ofRat d
  have hec : -CReal.ofRat (4 * h * h) ≤ ec ∧ ec ≤ CReal.ofRat (4 * h * h) := by
    have hq := rt_cCos_sub_one_quad hR Δ
    exact ⟨CReal.le_trans (CReal.neg_le_neg hΔsq) hq.1, CReal.le_trans hq.2 hΔsq⟩
  have hes : -CReal.ofRat (10 * h * h) ≤ es ∧ es ≤ CReal.ofRat (10 * h * h) := by
    have hq := rt_cSin_sub_self_quad hR Δ; have hinc := rt_cAtanHalf_inc_quad hR ha hb hab
    have h2Δ : CReal.ofRat 2 * (Δ * Δ) ≤ CReal.ofRat (8 * h * h) := by
      have h1 := CReal.mul_le_mul_of_nonneg_left hΔsq cr_ofRat_two_pos.1
      rwa [← CReal.ofRat_mul, show (2 : Rat) * (4 * h * h) = 8 * h * h by
        rw [← Rat.mul_assoc, ← Rat.mul_assoc, r_nmul 2 4 8 rfl]] at h1
    rw [show es = (cSin Δ - Δ) + (Δ - CReal.ofRat d) by
      dsimp only [es]; rw [CReal.sub_eq_add_neg, CReal.sub_eq_add_neg, CReal.sub_eq_add_neg,
        show cSin Δ + -Δ + (Δ + -CReal.ofRat d) = cSin Δ + -CReal.ofRat d + (Δ + -Δ) by ac_rfl,
        CReal.add_neg_cancel, CReal.add_zero]]
    exact cr_sym_add2 ⟨CReal.le_trans (CReal.neg_le_neg h2Δ) hq.1, CReal.le_trans hq.2 h2Δ⟩
      ⟨by rw [← CReal.ofRat_neg]; exact hinc.1, hinc.2⟩
      (by rw [← CReal.ofRat_add, Rat.mul_assoc 8, Rat.mul_assoc 2, ← Rat.add_mul,
              r_nadd 8 2 10 rfl, ← Rat.mul_assoc]; exact CReal.le_refl _)
  let sa : CReal := cSqrt (1 + CReal.ofRat a * CReal.ofRat a)
  let sb : CReal := cSqrt (1 + CReal.ofRat b * CReal.ofRat b)
  have hsa := rt_cSqrt_one_add_sq_bounds (CReal.ofRat a) ((CReal.ofRat_le_iff _ _).mpr ha1)
    ((CReal.ofRat_le_iff _ _).mpr ha2)
  have hsa_pos : (0 : CReal) < sa := cr_lt_of_lt_of_le CReal.zero_lt_one hsa.1
  let r : CReal := sa / sb; let er : CReal := r - CReal.ofRat (1 - a * d)
  have her : -CReal.ofRat (4 * h * h) ≤ er ∧ er ≤ CReal.ofRat (4 * h * h) :=
    rt_atanHalf_er_bound ha1 hab hb2 hh0 hh1 h1pa2_ge1 h1pa2_pos hd_bnd hsa
  have had_bnd : -(1 / 2 : Rat) ≤ a * d ∧ a * d ≤ 1 / 2 := by
    have hhi : (1 / 2 : Rat) * d ≤ 1 / 2 := by
      have h' := Rat.mul_le_mul_of_nonneg_left (Rat.le_trans hd_bnd.2 hh1) r_half_nn
      rwa [Rat.mul_one] at h'
    exact ⟨Rat.le_trans (by rw [Rat.neg_mul]; exact Rat.neg_le_neg hhi)
             (Rat.mul_le_mul_of_nonneg_right ha1 hd_bnd.1),
           Rat.le_trans (Rat.mul_le_mul_of_nonneg_right ha2 hd_bnd.1) hhi⟩
  have hb_eq : b = a + h := by dsimp only [h]; rw [Rat.add_comm, Rat.sub_add_cancel]
  have hd_mul : d * (1 + a * a) = h := Rat.div_mul_cancel (Rat.ne_of_gt h1pa2_pos)
  let dx : CReal := (cCos Δ + CReal.ofRat b * cSin Δ) / sb - 1 / sa
  let dy : CReal := (CReal.ofRat b * cCos Δ - cSin Δ) / sb - CReal.ofRat a / sa
  have hb_unit : -(1 : CReal) ≤ CReal.ofRat b ∧ CReal.ofRat b ≤ 1 := by
    have h1 := (CReal.ofRat_le_iff (-1) b).mpr (Rat.le_trans r_neg1_le_neg_half hb1)
    rw [CReal.ofRat_neg, CReal.ofRat_one] at h1
    exact ⟨h1, (CReal.ofRat_le_iff b 1).mpr (Rat.le_trans hb2 r_half_le1)⟩
  have h11_2 : (1 : CReal) + 1 ≤ CReal.ofRat 2 := by
    rw [← CReal.ofRat_one, ← CReal.ofRat_add, r_nadd 1 1 2 rfl]; exact CReal.le_refl _
  have hcΔ := rt_cCos_bounds hR Δ; have hsΔ := rt_cSin_bounds hR Δ
  rw [CReal.ofRat_neg, CReal.ofRat_one] at hcΔ hsΔ
  have hcs_bnd : -CReal.ofRat 2 ≤ cCos Δ + CReal.ofRat b * cSin Δ ∧
      cCos Δ + CReal.ofRat b * cSin Δ ≤ CReal.ofRat 2 := by
    have hm := rt_creal_mul_abs_bound hb_unit hsΔ; rw [CReal.mul_one] at hm
    exact cr_sym_add2 hcΔ hm h11_2
  have hsc_bnd : -CReal.ofRat 2 ≤ CReal.ofRat b * cCos Δ - cSin Δ ∧
      CReal.ofRat b * cCos Δ - cSin Δ ≤ CReal.ofRat 2 := by
    have hm := rt_creal_mul_abs_bound hb_unit hcΔ; rw [CReal.mul_one] at hm
    exact cr_sym_sub2 hm hsΔ h11_2
  have h1mad_bnd : -CReal.ofRat 2 ≤ CReal.ofRat (1 - a * d) ∧
      CReal.ofRat (1 - a * d) ≤ CReal.ofRat 2 := by
    have hlo : (-2 : Rat) ≤ 1 - a * d := by
      have h1 := r_sub_le_sub (Rat.le_refl (a := (1 : Rat))) had_bnd.2; rw [r_one_sub_half] at h1
      exact r_neg_le_of_nonneg (Rat.le_trans r_half_nn h1) (by decide)
    have hhi : 1 - a * d ≤ 2 := by
      have h1 := r_sub_le_sub (Rat.le_refl (a := (1 : Rat))) had_bnd.1
      rw [Rat.sub_eq_add_neg (1 : Rat) (-(1 / 2 : Rat)), Rat.neg_neg] at h1
      have h2 : (1 : Rat) + 1 / 2 ≤ 1 + 1 := Rat.add_le_add_left.mpr r_half_le1
      rw [r_nadd 1 1 2 rfl] at h2; exact Rat.le_trans h1 h2
    exact ⟨by rw [← CReal.ofRat_neg]; exact (CReal.ofRat_le_iff _ _).mpr hlo,
           (CReal.ofRat_le_iff _ _).mpr hhi⟩
  have hsa_inv := cr_inv_le_one hsa.1
  have h14 : CReal.ofRat (4 * h * h) + CReal.ofRat (10 * h * h) ≤ CReal.ofRat (14 * h * h) := by
    rw [← CReal.ofRat_add, Rat.mul_assoc 4, Rat.mul_assoc 10, ← Rat.add_mul, r_nadd 4 10 14 rfl,
      ← Rat.mul_assoc]; exact CReal.le_refl _
  have hhd : 0 ≤ h * d ∧ h * d ≤ h * h :=
    ⟨Rat.mul_nonneg hh0 hd_bnd.1, Rat.mul_le_mul_of_nonneg_left hd_bnd.2 hh0⟩
  have hdd : 0 ≤ d * d ∧ d * d ≤ h * h :=
    ⟨Rat.mul_nonneg hd_bnd.1 hd_bnd.1, r_mul_le_mul hd_bnd.2 hd_bnd.2 hd_bnd.1 hh0⟩
  have ha_unit : (-1 : Rat) ≤ a ∧ a ≤ 1 :=
    ⟨Rat.le_trans r_neg1_le_neg_half ha1, Rat.le_trans ha2 r_half_le1⟩
  have hcc : cCos Δ = 1 + ec := by dsimp only [ec]; rw [CReal.add_comm, cr_sub_add_cancel]
  have hss : cSin Δ = CReal.ofRat d + es := by
    dsimp only [es]; rw [CReal.add_comm, cr_sub_add_cancel]
  have hrr : r = CReal.ofRat (1 - a * d) + er := by
    dsimp only [er]; rw [CReal.add_comm, cr_sub_add_cancel]
  have hdiv_sa : ∀ u v : CReal, u / sb - v / sa = (u * r - v) * sa⁻¹ := fun u v => by
    dsimp only [r]
    rw [CReal.sub_mul, CReal.div_eq_mul_inv, CReal.div_eq_mul_inv, CReal.div_eq_mul_inv]
    congr 1; rw [show u * (sa * sb⁻¹) * sa⁻¹ = u * sb⁻¹ * (sa * sa⁻¹) by ac_rfl,
      CReal.mul_inv_cancel hsa_pos.2.symm, CReal.mul_one]
  have hlin_sum : ∀ c : Nat, Nat.ble (c + 36) 50 = true →
      CReal.ofRat (OfNat.ofNat c * h * h) + CReal.ofRat 2 * CReal.ofRat (4 * h * h) +
        CReal.ofRat (14 * h * h) * CReal.ofRat 2 ≤ CReal.ofRat (50 * h * h) := fun c hc => by
    rw [← CReal.ofRat_mul, ← CReal.ofRat_mul, ← CReal.ofRat_add, ← CReal.ofRat_add]
    apply (CReal.ofRat_le_iff _ _).mpr
    have heq : OfNat.ofNat c * h * h + 2 * (4 * h * h) + 14 * h * h * 2 =
        (OfNat.ofNat c + 36) * (h * h) := by
      rw [show OfNat.ofNat c * h * h = OfNat.ofNat c * (h * h) by ac_rfl,
          show 2 * (4 * h * h) = (2 * 4) * (h * h) by ac_rfl, r_nmul 2 4 8 rfl,
          show 14 * h * h * 2 = (14 * 2) * (h * h) by ac_rfl, r_nmul 14 2 28 rfl,
          Rat.add_assoc, ← Rat.add_mul 8 28, r_nadd 8 28 36 rfl, ← Rat.add_mul]
    rw [heq, Rat.mul_assoc 50]
    have hle : (OfNat.ofNat c : Rat) + 36 ≤ 50 := by
      change (c : Rat) + ((36 : Nat) : Rat) ≤ ((50 : Nat) : Rat)
      rw [← Rat.natCast_add]; exact Rat.natCast_le_natCast.mpr (Nat.le_of_ble_eq_true hc)
    exact Rat.mul_le_mul_of_nonneg_right hle hh2_nn
  have hfin_sa : ∀ {z : CReal}, -CReal.ofRat (50 * h * h) ≤ z ∧ z ≤ CReal.ofRat (50 * h * h) →
      -CReal.ofRat (50 * h * h) ≤ z * sa⁻¹ ∧ z * sa⁻¹ ≤ CReal.ofRat (50 * h * h) := fun hz => by
    have hfin := rt_creal_mul_abs_bound hz (Bv := 1)
      ⟨cr_neg_le_of_nonneg hsa_inv.1 CReal.zero_lt_one.1, hsa_inv.2⟩
    rwa [CReal.mul_one] at hfin
  have hdx_bnd : -CReal.ofRat (50 * h * h) ≤ dx ∧ dx ≤ CReal.ofRat (50 * h * h) := by
    have hrem_eq : (cCos Δ + CReal.ofRat b * cSin Δ) * r - 1 =
        CReal.ofRat (h * d - a * a * d * d - a * h * d * d) +
        (cCos Δ + CReal.ofRat b * cSin Δ) * er +
        (ec + CReal.ofRat b * es) * CReal.ofRat (1 - a * d) := by
      have h1 : (1 + b * d) * (1 - a * d) - 1 = h * d - a * a * d * d - a * h * d * d := by
        rw [hb_eq, Rat.add_mul a h d, Rat.add_mul 1, Rat.one_mul, r_mul_sub (a * d + h * d),
          Rat.mul_one, Rat.add_mul (a * d) (h * d)]
        simp only [Rat.sub_eq_add_neg, Rat.neg_add]
        rw [show 1 + -(a * d) + (a * d + h * d + (-(a * d * (a * d)) + -(h * d * (a * d)))) + -1 =
            h * d + -(a * a * d * d) + -(a * h * d * d) + (1 + -1) + (a * d + -(a * d)) by
              rw [show a * d * (a * d) = a * a * d * d by ac_rfl,
                  show h * d * (a * d) = a * h * d * d by ac_rfl]; ac_rfl,
          Rat.add_neg_cancel, Rat.add_neg_cancel, Rat.add_zero, Rat.add_zero]
      have hfac : (cCos Δ + CReal.ofRat b * cSin Δ) =
          (1 + CReal.ofRat b * CReal.ofRat d) + (ec + CReal.ofRat b * es) := by
        rw [hcc, hss, CReal.mul_add]; ac_rfl
      rw [show CReal.ofRat (h * d - a * a * d * d - a * h * d * d) =
          (1 + CReal.ofRat b * CReal.ofRat d) * CReal.ofRat (1 - a * d) - 1 by
        rw [← h1, CReal.ofRat_sub, CReal.ofRat_mul, CReal.ofRat_add, CReal.ofRat_mul,
          CReal.ofRat_one]]
      conv => lhs; arg 1; arg 2; rw [hrr]
      rw [CReal.mul_add]; conv => lhs; arg 1; arg 1; rw [hfac, CReal.add_mul]
      rw [CReal.sub_eq_add_neg, CReal.sub_eq_add_neg]; ac_rfl
    have hrat_poly : -(3 * h * h) ≤ h * d - a * a * d * d - a * h * d * d ∧
        h * d - a * a * d * d - a * h * d * d ≤ 3 * h * h := by
      have ha2_le : a * a ≤ 1 := by
        have h' := r_sq_le_of_abs r_half_nn ha; rw [r_half_sq] at h'
        exact Rat.le_trans h' (Rat.le_trans r_quarter_le_half r_half_le1)
      have ha2d2 : 0 ≤ a * a * d * d ∧ a * a * d * d ≤ h * h := by
        have h1 := r_mul_le_mul ha2_le hdd.2 ha2_nn hh2_nn; rw [Rat.one_mul, ← Rat.mul_assoc] at h1
        exact ⟨Rat.mul_nonneg (Rat.mul_nonneg ha2_nn hd_bnd.1) hd_bnd.1, h1⟩
      have hahd2 : -(h * h) ≤ a * h * d * d ∧ a * h * d * d ≤ h * h := by
        have h1 := Rat.mul_le_mul_of_nonneg_right ha_unit.1 (Rat.mul_nonneg hh0 hdd.1)
        have h2 := Rat.mul_le_mul_of_nonneg_right ha_unit.2 (Rat.mul_nonneg hh0 hdd.1)
        have h3 := Rat.le_trans (Rat.mul_le_mul_of_nonneg_right hh1 hdd.1)
          (by rw [Rat.one_mul]; exact hdd.2)
        rw [Rat.neg_mul, Rat.one_mul, show a * (h * (d * d)) = a * h * d * d by ac_rfl] at h1
        rw [Rat.one_mul, show a * (h * (d * d)) = a * h * d * d by ac_rfl] at h2
        exact ⟨Rat.le_trans (Rat.neg_le_neg h3) h1, Rat.le_trans h2 h3⟩
      rw [show 3 * h * h = h * h + h * h + h * h by
        rw [← r_nadd 2 1 3 rfl, Rat.add_mul, Rat.add_mul, Rat.one_mul, r_two_mul, Rat.add_mul]]
      exact ⟨by rw [Rat.neg_add, Rat.neg_add, Rat.sub_eq_add_neg, Rat.sub_eq_add_neg]
                exact r_add_le (r_add_le (r_neg_le_of_nonneg hhd.1 hh2_nn) (Rat.neg_le_neg ha2d2.2))
                  (Rat.neg_le_neg hahd2.2),
             by rw [Rat.sub_eq_add_neg, Rat.sub_eq_add_neg]
                exact r_add_le (r_add_le hhd.2 (r_neg_le_of_nonneg hh2_nn ha2d2.1))
                  (by have h' := Rat.neg_le_neg hahd2.1; rwa [Rat.neg_neg] at h')⟩
    have hm_bes := rt_creal_mul_abs_bound (Bu := 1) hb_unit hes; rw [CReal.one_mul] at hm_bes
    dsimp only [dx]; rw [hdiv_sa, hrem_eq]
    exact hfin_sa (cr_sym_add3
      ⟨by rw [← CReal.ofRat_neg]; exact (CReal.ofRat_le_iff _ _).mpr hrat_poly.1,
       (CReal.ofRat_le_iff _ _).mpr hrat_poly.2⟩
      (rt_creal_mul_abs_bound hcs_bnd her)
      (rt_creal_mul_abs_bound (cr_sym_add2 hec hm_bes h14) h1mad_bnd) (hlin_sum 3 rfl))
  have hdy_bnd : -CReal.ofRat (50 * h * h) ≤ dy ∧ dy ≤ CReal.ofRat (50 * h * h) := by
    have hrem_eq : (CReal.ofRat b * cCos Δ - cSin Δ) * r - CReal.ofRat a =
        CReal.ofRat (a * d * d - a * h * d) +
        (CReal.ofRat b * cCos Δ - cSin Δ) * er +
        (CReal.ofRat b * ec - es) * CReal.ofRat (1 - a * d) := by
      have h1 : (b - d) * (1 - a * d) - a = a * d * d - a * h * d := by
        rw [hb_eq, r_sub_mul (a + h), Rat.add_mul a h, r_mul_sub, r_mul_sub, r_mul_sub,
          Rat.mul_one, Rat.mul_one, Rat.mul_one]
        have hhd_eq : h - d = a * a * d := by
          have h' : d + a * a * d = h := by
            rw [show d + a * a * d = d * (1 + a * a) by rw [Rat.mul_add, Rat.mul_one]; ac_rfl,
              hd_mul]
          rw [← h', Rat.add_comm d, Rat.sub_eq_add_neg, Rat.add_assoc, Rat.add_neg_cancel,
            Rat.add_zero]
        simp only [Rat.sub_eq_add_neg, Rat.neg_add, Rat.neg_neg]
        rw [show a + -(a * (a * d)) + (h + -(h * (a * d))) + (-d + d * (a * d)) + -a =
            a * d * d + -(a * h * d) + (a + -a) + ((h - d) + -(a * a * d)) by
              rw [Rat.sub_eq_add_neg h d, show a * (a * d) = a * a * d by ac_rfl,
                  show h * (a * d) = a * h * d by ac_rfl,
                  show d * (a * d) = a * d * d by ac_rfl]; ac_rfl,
          hhd_eq, Rat.add_neg_cancel, Rat.add_neg_cancel, Rat.add_zero, Rat.add_zero]
      have hfac : (CReal.ofRat b * cCos Δ - cSin Δ) =
          (CReal.ofRat b - CReal.ofRat d) + (CReal.ofRat b * ec - es) := by
        rw [hcc, hss, CReal.mul_add, CReal.mul_one, CReal.sub_eq_add_neg, CReal.sub_eq_add_neg,
          CReal.sub_eq_add_neg, CReal.neg_add]; ac_rfl
      rw [show CReal.ofRat (a * d * d - a * h * d) =
          (CReal.ofRat b - CReal.ofRat d) * CReal.ofRat (1 - a * d) - CReal.ofRat a by
        rw [← h1, CReal.ofRat_sub, CReal.ofRat_mul, CReal.ofRat_sub]]
      conv => lhs; arg 1; arg 2; rw [hrr]
      rw [CReal.mul_add]; conv => lhs; arg 1; arg 1; rw [hfac, CReal.add_mul]
      rw [CReal.sub_eq_add_neg _ (CReal.ofRat a), CReal.sub_eq_add_neg _ (CReal.ofRat a)]; ac_rfl
    have hrat_poly : -(2 * h * h) ≤ a * d * d - a * h * d ∧
        a * d * d - a * h * d ≤ 2 * h * h := by
      have ha_bnd : ∀ {x : Rat}, 0 ≤ x → x ≤ h * h → -(h * h) ≤ a * x ∧ a * x ≤ h * h := by
        intro x hx0 hxh
        have h1 := Rat.mul_le_mul_of_nonneg_right ha_unit.1 hx0; rw [Rat.neg_mul, Rat.one_mul] at h1
        have h2 := Rat.mul_le_mul_of_nonneg_right ha_unit.2 hx0; rw [Rat.one_mul] at h2
        exact ⟨Rat.le_trans (Rat.neg_le_neg hxh) h1, Rat.le_trans h2 hxh⟩
      have hadd := ha_bnd hdd.1 hdd.2; rw [← Rat.mul_assoc] at hadd
      have hahd := ha_bnd hhd.1 hhd.2; rw [← Rat.mul_assoc] at hahd
      rw [Rat.mul_assoc 2, r_two_mul]
      exact ⟨by rw [Rat.neg_add, Rat.sub_eq_add_neg]; exact r_add_le hadd.1 (Rat.neg_le_neg hahd.2),
             by rw [Rat.sub_eq_add_neg]
                exact r_add_le hadd.2
                  (by have h' := Rat.neg_le_neg hahd.1; rwa [Rat.neg_neg] at h')⟩
    have hm_bec := rt_creal_mul_abs_bound (Bu := 1) hb_unit hec; rw [CReal.one_mul] at hm_bec
    dsimp only [dy]; rw [hdiv_sa, hrem_eq]
    exact hfin_sa (cr_sym_add3
      ⟨by rw [← CReal.ofRat_neg]; exact (CReal.ofRat_le_iff _ _).mpr hrat_poly.1,
       (CReal.ofRat_le_iff _ _).mpr hrat_poly.2⟩
      (rt_creal_mul_abs_bound hsc_bnd her)
      (rt_creal_mul_abs_bound (cr_sym_sub2 hm_bec hes h14) h1mad_bnd) (hlin_sum 2 rfl))
  have hadd := rt_cSin_cCos_add hR (cAtanHalf (CReal.ofRat a)) Δ
  rw [show cAtanHalf (CReal.ofRat a) + Δ = cAtanHalf (CReal.ofRat b) by
    dsimp only [Δ]; rw [CReal.add_comm, cr_sub_add_cancel]] at hadd
  have hRdiff : R (CReal.ofRat b) - R (CReal.ofRat a) =
      cCos (cAtanHalf (CReal.ofRat a)) * dx + cSin (cAtanHalf (CReal.ofRat a)) * dy := by
    dsimp only [R, dx, dy]; rw [hadd.1, hadd.2]
    suffices ∀ c s1 c2 s2 qa qb is1 is2 : CReal,
        ((c * c2 - s1 * s2) + qb * (s1 * c2 + c * s2)) * is2 - (c + qa * s1) * is1 =
          c * ((c2 + qb * s2) * is2 - 1 * is1) + s1 * ((qb * c2 - s2) * is2 - qa * is1) by
      simpa only [CReal.div_eq_mul_inv] using this _ _ _ _ _ _ _ _
    intro c s1 c2 s2 qa qb is1 is2
    simp only [CReal.mul_add, CReal.add_mul, CReal.one_mul, CReal.sub_eq_add_neg, CReal.neg_add,
      CReal.mul_neg, CReal.neg_mul]; ac_rfl
  have hIdiff : I (CReal.ofRat b) - I (CReal.ofRat a) =
      cCos (cAtanHalf (CReal.ofRat a)) * dy - cSin (cAtanHalf (CReal.ofRat a)) * dx := by
    dsimp only [I, dx, dy]; rw [hadd.1, hadd.2]
    suffices ∀ c s1 c2 s2 qa qb is1 is2 : CReal,
        (qb * (c * c2 - s1 * s2) - (s1 * c2 + c * s2)) * is2 - (qa * c - s1) * is1 =
          c * ((qb * c2 - s2) * is2 - qa * is1) - s1 * ((c2 + qb * s2) * is2 - 1 * is1) by
      simpa only [CReal.div_eq_mul_inv] using this _ _ _ _ _ _ _ _
    intro c s1 c2 s2 qa qb is1 is2
    simp only [CReal.mul_add, CReal.add_mul, CReal.one_mul, CReal.sub_eq_add_neg, CReal.neg_add,
      CReal.mul_neg, CReal.neg_mul, CReal.neg_neg]; ac_rfl
  have hca := rt_cCos_bounds hR (cAtanHalf (CReal.ofRat a))
  have hsa' := rt_cSin_bounds hR (cAtanHalf (CReal.ofRat a))
  rw [CReal.ofRat_neg, CReal.ofRat_one] at hca hsa'
  have mRx := rt_creal_mul_abs_bound (Bu := 1) hca hdx_bnd
  have mRy := rt_creal_mul_abs_bound (Bu := 1) hsa' hdy_bnd
  have mIy := rt_creal_mul_abs_bound (Bu := 1) hca hdy_bnd
  have mIx := rt_creal_mul_abs_bound (Bu := 1) hsa' hdx_bnd
  rw [CReal.one_mul] at mRx mRy mIy mIx
  have h100_200 : CReal.ofRat (50 * h * h) + CReal.ofRat (50 * h * h) ≤
      CReal.ofRat (200 * h * h) := by
    rw [← CReal.ofRat_add]; apply (CReal.ofRat_le_iff _ _).mpr
    rw [Rat.mul_assoc 50, ← Rat.add_mul, r_nadd 50 50 100 rfl, Rat.mul_assoc 200]
    exact Rat.mul_le_mul_of_nonneg_right (r_nle 100 200 rfl) hh2_nn
  rw [hRdiff, hIdiff]
  have hR' := cr_sym_add2 mRx mRy h100_200; have hI' := cr_sym_sub2 mIy mIx h100_200
  exact ⟨⟨by rw [CReal.ofRat_neg]; exact hR'.1, hR'.2⟩,
    ⟨by rw [CReal.ofRat_neg]; exact hI'.1, hI'.2⟩⟩

private theorem rt_atanHalf_trig_lip (hR : RealRefSpec) {a b : CReal} {δ : Rat} (hδ : 0 ≤ δ)
    (ha1 : CReal.ofRat (-(1 / 2)) ≤ a) (ha2 : a ≤ CReal.ofRat (1 / 2))
    (hb1 : CReal.ofRat (-(1 / 2)) ≤ b) (hb2 : b ≤ CReal.ofRat (1 / 2))
    (hxy : CReal.ofRat (-δ) ≤ a - b ∧ a - b ≤ CReal.ofRat δ) :
    let M1 : Rat := ((4 * (2 * 1) ^ (2 * 1) : Nat) : Rat)
    (-CReal.ofRat (2 * M1 * δ) ≤ cSin (cAtanHalf a) - cSin (cAtanHalf b) ∧
     cSin (cAtanHalf a) - cSin (cAtanHalf b) ≤ CReal.ofRat (2 * M1 * δ)) ∧
    (-CReal.ofRat (2 * M1 * δ) ≤ cCos (cAtanHalf a) - cCos (cAtanHalf b) ∧
     cCos (cAtanHalf a) - cCos (cAtanHalf b) ≤ CReal.ofRat (2 * M1 * δ)) := by
  dsimp only
  obtain ⟨M1, hM1def⟩ : ∃ M : Rat, M = ((4 * (2 * 1) ^ (2 * 1) : Nat) : Rat) := ⟨_, rfl⟩
  rw [← hM1def]
  have haB := rt_cAtanHalf_bounds hR ha1 ha2
  have hbB := rt_cAtanHalf_bounds hR hb1 hb2
  have hdl := hR.cAtanHalf_lip hδ hxy
  have hlo1 : CReal.ofRat (-((1 : Nat) : Rat)) ≤ CReal.ofRat (-(1 / 2)) :=
    (CReal.ofRat_le_iff _ _).mpr r_neg1_le_neg_half
  have hhi1 : CReal.ofRat (1 / 2) ≤ CReal.ofRat ((1 : Nat) : Rat) :=
    (CReal.ofRat_le_iff _ _).mpr r_half_le1
  have haB1 : CReal.ofRat (-((1 : Nat) : Rat)) ≤ cAtanHalf a ∧
      cAtanHalf a ≤ CReal.ofRat ((1 : Nat) : Rat) :=
    ⟨CReal.le_trans hlo1 haB.1, CReal.le_trans haB.2 hhi1⟩
  have hbB1 : CReal.ofRat (-((1 : Nat) : Rat)) ≤ cAtanHalf b ∧
      cAtanHalf b ≤ CReal.ofRat ((1 : Nat) : Rat) :=
    ⟨CReal.le_trans hlo1 hbB.1, CReal.le_trans hbB.2 hhi1⟩
  have hS := hR.cSin_lip 1 (Nat.le_refl 1) (δ := 2 * δ) (Rat.mul_nonneg (by decide) hδ)
    haB1 hbB1 hdl
  have hC := hR.cCos_lip 1 (Nat.le_refl 1) (δ := 2 * δ) (Rat.mul_nonneg (by decide) hδ)
    haB1 hbB1 hdl
  dsimp only at hS hC; rw [← hM1def] at hS hC
  have heq : M1 * (2 * δ) = 2 * M1 * δ := by ac_rfl
  rw [heq] at hS hC
  exact ⟨⟨by rw [← CReal.ofRat_neg]; exact hS.1, hS.2⟩,
         ⟨by rw [← CReal.ofRat_neg]; exact hC.1, hC.2⟩⟩

private theorem rt_atanHalf_rot_lip (hR : RealRefSpec) {M1 : Rat}
    (hM1def : M1 = ((4 * (2 * 1) ^ (2 * 1) : Nat) : Rat))
    {a b : CReal} {δ : Rat} (hδ : 0 ≤ δ)
    (ha1 : CReal.ofRat (-(1 / 2)) ≤ a) (ha2 : a ≤ CReal.ofRat (1 / 2))
    (hb1 : CReal.ofRat (-(1 / 2)) ≤ b) (hb2 : b ≤ CReal.ofRat (1 / 2))
    (hxy : CReal.ofRat (-δ) ≤ a - b ∧ a - b ≤ CReal.ofRat δ) :
    let R : CReal → CReal :=
      fun t => (cCos (cAtanHalf t) + t * cSin (cAtanHalf t)) / cSqrt (1 + t * t)
    let I : CReal → CReal :=
      fun t => (t * cCos (cAtanHalf t) - cSin (cAtanHalf t)) / cSqrt (1 + t * t)
    (CReal.ofRat (-((4 * M1 + 3) * δ)) ≤ R a - R b ∧ R a - R b ≤ CReal.ofRat ((4 * M1 + 3) * δ)) ∧
    (CReal.ofRat (-((4 * M1 + 3) * δ)) ≤ I a - I b ∧
      I a - I b ≤ CReal.ofRat ((4 * M1 + 3) * δ)) := by
  dsimp only
  have htl := rt_atanHalf_trig_lip hR hδ ha1 ha2 hb1 hb2 hxy
  dsimp only at htl; rw [← hM1def] at htl
  obtain ⟨hSl, hCl⟩ := htl
  have hinv := rt_cSqrt_one_add_sq_inv_lip hδ ha1 ha2 hb1 hb2 hxy
  have hlo1 : -(1 : CReal) ≤ CReal.ofRat (-(1 / 2)) := by
    rw [← CReal.ofRat_one, ← CReal.ofRat_neg]
    exact (CReal.ofRat_le_iff (-1) (-(1 / 2))).mpr r_neg1_le_neg_half
  have ha_unit : -(1 : CReal) ≤ a ∧ a ≤ 1 :=
    ⟨CReal.le_trans hlo1 ha1, CReal.le_trans ha2 ((CReal.ofRat_le_iff (1 / 2) 1).mpr r_half_le1)⟩
  have hsb := rt_cSqrt_one_add_sq_bounds b hb1 hb2
  have hsb_inv0 := cr_inv_le_one hsb.1
  have hsb_inv : -1 ≤ (cSqrt (1 + b * b))⁻¹ ∧ (cSqrt (1 + b * b))⁻¹ ≤ 1 :=
    ⟨cr_neg_le_of_nonneg hsb_inv0.1 CReal.zero_lt_one.1, hsb_inv0.2⟩
  have h11_2 : (1 : CReal) + 1 ≤ CReal.ofRat 2 := by
    rw [← CReal.ofRat_one, ← CReal.ofRat_add, r_nadd 1 1 2 rfl]; exact CReal.le_refl _
  have hsum1 : CReal.ofRat (2 * M1 * δ) + (CReal.ofRat (2 * M1 * δ) + CReal.ofRat δ) =
      CReal.ofRat ((4 * M1 + 1) * δ) := by
    rw [← CReal.ofRat_add, ← CReal.ofRat_add]; congr 1
    rw [Rat.add_mul (4 * M1), Rat.one_mul, ← r_nadd 2 2 4 rfl, Rat.add_mul 2 2, Rat.add_mul]
    ac_rfl
  have hsum2 : CReal.ofRat 2 * CReal.ofRat δ + 1 * CReal.ofRat ((4 * M1 + 1) * δ) =
      CReal.ofRat ((4 * M1 + 3) * δ) := by
    rw [CReal.one_mul, ← CReal.ofRat_mul, ← CReal.ofRat_add]; congr 1
    rw [Rat.add_mul (4 * M1) 1, Rat.one_mul, Rat.add_mul (4 * M1) 3, ← r_nadd 2 1 3 rfl,
      Rat.add_mul 2 1, Rat.one_mul]; ac_rfl
  have hca := rt_cCos_bounds hR (cAtanHalf a); have hsa := rt_cSin_bounds hR (cAtanHalf a)
  have hcb := rt_cCos_bounds hR (cAtanHalf b); have hsb' := rt_cSin_bounds hR (cAtanHalf b)
  rw [CReal.ofRat_neg, CReal.ofRat_one] at hca hsa hcb hsb'
  have hxy' : -CReal.ofRat δ ≤ a - b ∧ a - b ≤ CReal.ofRat δ :=
    ⟨by rw [← CReal.ofRat_neg]; exact hxy.1, hxy.2⟩
  have hstep : ∀ {xa xb : CReal},
      (-CReal.ofRat 2 ≤ xa ∧ xa ≤ CReal.ofRat 2) →
      (-CReal.ofRat ((4 * M1 + 1) * δ) ≤ xa - xb ∧ xa - xb ≤ CReal.ofRat ((4 * M1 + 1) * δ)) →
      CReal.ofRat (-((4 * M1 + 3) * δ)) ≤ xa / cSqrt (1 + a * a) - xb / cSqrt (1 + b * b) ∧
      xa / cSqrt (1 + a * a) - xb / cSqrt (1 + b * b) ≤ CReal.ofRat ((4 * M1 + 3) * δ) := by
    intro xa xb hnb hnd
    have hfin := rt_creal_mul_sub_lip hnb hsb_inv hnd hinv
    rw [CReal.div_eq_mul_inv, CReal.div_eq_mul_inv]; rw [hsum2] at hfin
    exact ⟨by rw [CReal.ofRat_neg]; exact hfin.1, hfin.2⟩
  constructor
  · have hm_ts := rt_creal_mul_sub_lip ha_unit hsb' hxy' hSl
    rw [CReal.one_mul, CReal.one_mul] at hm_ts
    have hm := rt_creal_mul_abs_bound ha_unit hsa; rw [CReal.mul_one] at hm
    refine hstep (cr_sym_add2 hca hm h11_2) ?_
    rw [show (cCos (cAtanHalf a) + a * cSin (cAtanHalf a)) -
          (cCos (cAtanHalf b) + b * cSin (cAtanHalf b)) =
        (cCos (cAtanHalf a) - cCos (cAtanHalf b)) +
          (a * cSin (cAtanHalf a) - b * cSin (cAtanHalf b)) by
        simp only [CReal.sub_eq_add_neg, CReal.neg_add]; ac_rfl]
    exact cr_sym_add2 hCl hm_ts (hsum1 ▸ CReal.le_refl _)
  · have hm_tc := rt_creal_mul_sub_lip ha_unit hcb hxy' hCl
    rw [CReal.one_mul, CReal.one_mul] at hm_tc
    have hm := rt_creal_mul_abs_bound ha_unit hca; rw [CReal.mul_one] at hm
    refine hstep (cr_sym_sub2 hm hsa h11_2) ?_
    rw [show (a * cCos (cAtanHalf a) - cSin (cAtanHalf a)) -
          (b * cCos (cAtanHalf b) - cSin (cAtanHalf b)) =
        (a * cCos (cAtanHalf a) - b * cCos (cAtanHalf b)) -
          (cSin (cAtanHalf a) - cSin (cAtanHalf b)) by
        simp only [CReal.sub_eq_add_neg, CReal.neg_add, CReal.neg_neg]; ac_rfl]
    exact cr_sym_sub2 hm_tc hSl (by rw [CReal.add_comm, hsum1]; exact CReal.le_refl _)

private theorem rt_atanHalf_rot_const (F : CReal → CReal) (c : CReal) (hF0 : F 0 = c)
    (hquad : ∀ a b : Rat, -(1 / 2 : Rat) ≤ a → a ≤ b → b ≤ 1 / 2 →
      CReal.ofRat (-(200 * (b - a) * (b - a))) ≤ F (CReal.ofRat b) - F (CReal.ofRat a) ∧
      F (CReal.ofRat b) - F (CReal.ofRat a) ≤ CReal.ofRat (200 * (b - a) * (b - a)))
    {M1 : Rat} (hM1nn : 0 ≤ M1)
    (hlip : ∀ a b : CReal, ∀ δ : Rat, 0 ≤ δ →
      CReal.ofRat (-(1 / 2)) ≤ a → a ≤ CReal.ofRat (1 / 2) →
      CReal.ofRat (-(1 / 2)) ≤ b → b ≤ CReal.ofRat (1 / 2) →
      CReal.ofRat (-δ) ≤ a - b ∧ a - b ≤ CReal.ofRat δ →
      CReal.ofRat (-((4 * M1 + 3) * δ)) ≤ F a - F b ∧ F a - F b ≤ CReal.ofRat ((4 * M1 + 3) * δ))
    {u : CReal} (h1 : CReal.ofRat (-(1 / 2)) ≤ u) (h2 : u ≤ CReal.ofRat (1 / 2)) : F u = c := by
  have hrat : ∀ q : Rat, -(1 / 2 : Rat) ≤ q → q ≤ 1 / 2 → F (CReal.ofRat q) = c := by
    intro q hq1 hq2
    rw [rt_const_of_quad_inc (F := F) (lo := -(1 / 2)) (hi := 1 / 2) (C := 200) (by decide) hquad
          hq1 hq2,
        ← rt_const_of_quad_inc (F := F) (lo := -(1 / 2)) (hi := 1 / 2) (C := 200) (by decide) hquad
          (x := 0) r_neg_half_le_zero r_half_nn]
    exact hF0
  exact rt_creal_eq_of_rat_eq_box (f := F) (g := fun _ => c) (lo := -(1 / 2)) (hi := 1 / 2)
    (Lf := 4 * M1 + 3) (Lg := 0)
    (Rat.add_nonneg (Rat.mul_nonneg (by decide) hM1nn) (by decide)) Rat.le_refl hlip
    (fun _ _ _ _ _ _ _ _ _ => by simp [CReal.sub_self]; exact ⟨CReal.le_refl 0, CReal.le_refl 0⟩)
    hrat h1 h2

private theorem rt_atanHalf_R_eq_one (hR : RealRefSpec) {u : CReal}
    (h1 : CReal.ofRat (-(1 / 2)) ≤ u) (h2 : u ≤ CReal.ofRat (1 / 2)) :
    (cCos (cAtanHalf u) + u * cSin (cAtanHalf u)) / cSqrt (1 + u * u) = 1 :=
  rt_atanHalf_rot_const
    (F := fun t => (cCos (cAtanHalf t) + t * cSin (cAtanHalf t)) / cSqrt (1 + t * t)) 1
    (by rw [rt_cAtanHalf_zero hR, rt_cCos_zero hR, rt_cSin_zero hR, CReal.zero_mul, CReal.add_zero,
            rt_cSqrt_one, CReal.div_eq_mul_inv, CReal.inv_one, CReal.mul_one])
    (fun a b h1 h2 h3 => (rt_atanHalf_rot_quad hR a b h1 h2 h3).1)
    (M1 := ((4 * (2 * 1) ^ (2 * 1) : Nat) : Rat)) Rat.natCast_nonneg
    (fun _ _ _ hδ ha1 ha2 hb1 hb2 hxy => (rt_atanHalf_rot_lip hR rfl hδ ha1 ha2 hb1 hb2 hxy).1)
    h1 h2

private theorem rt_atanHalf_I_eq_zero (hR : RealRefSpec) {u : CReal}
    (h1 : CReal.ofRat (-(1 / 2)) ≤ u) (h2 : u ≤ CReal.ofRat (1 / 2)) :
    (u * cCos (cAtanHalf u) - cSin (cAtanHalf u)) / cSqrt (1 + u * u) = 0 :=
  rt_atanHalf_rot_const
    (F := fun t => (t * cCos (cAtanHalf t) - cSin (cAtanHalf t)) / cSqrt (1 + t * t)) 0
    (by rw [rt_cAtanHalf_zero hR, rt_cCos_zero hR, rt_cSin_zero hR, CReal.zero_mul, CReal.sub_zero,
            CReal.div_eq_mul_inv, CReal.zero_mul])
    (fun a b h1 h2 h3 => (rt_atanHalf_rot_quad hR a b h1 h2 h3).2)
    (M1 := ((4 * (2 * 1) ^ (2 * 1) : Nat) : Rat)) Rat.natCast_nonneg
    (fun _ _ _ hδ ha1 ha2 hb1 hb2 hxy => (rt_atanHalf_rot_lip hR rfl hδ ha1 ha2 hb1 hb2 hxy).2)
    h1 h2

public theorem rt_cSin_cCos_cAtanHalf (hR : RealRefSpec) {u : CReal}
    (h1 : CReal.ofRat (-(1 / 2)) ≤ u) (h2 : u ≤ CReal.ofRat (1 / 2)) :
    cSin (cAtanHalf u) = u / cSqrt (1 + u * u) ∧
    cCos (cAtanHalf u) = 1 / cSqrt (1 + u * u) := by
  have hRu := rt_atanHalf_R_eq_one hR h1 h2
  have hIu := rt_atanHalf_I_eq_zero hR h1 h2
  have hsu := rt_cSqrt_one_add_sq_bounds u h1 h2
  let s := cSqrt (1 + u * u)
  have hsu_ne : s ≠ 0 := (cr_lt_of_lt_of_le CReal.zero_lt_one hsu.1).2.symm
  have hsq : s * s = 1 + u * u := cSqrt_mul_self (cr_one_add_sq_pos u).1
  have heq1 : cCos (cAtanHalf u) + u * cSin (cAtanHalf u) = s := by
    have h := congrArg (· * s) hRu
    rwa [CReal.div_eq_mul_inv, CReal.mul_assoc, CReal.inv_mul_cancel hsu_ne, CReal.mul_one,
      CReal.one_mul] at h
  have heq2 : cSin (cAtanHalf u) = u * cCos (cAtanHalf u) := by
    have h := congrArg (· * s) hIu
    rw [CReal.div_eq_mul_inv, CReal.mul_assoc, CReal.inv_mul_cancel hsu_ne, CReal.mul_one,
      CReal.zero_mul] at h
    exact (CReal.sub_eq_zero_iff.mp h).symm
  have hcos : cCos (cAtanHalf u) = 1 / s := by
    have h1' : (s * s) * cCos (cAtanHalf u) = s := by
      rw [hsq, CReal.add_mul, CReal.one_mul, CReal.mul_assoc, ← heq2]; exact heq1
    apply cr_mul_cancel_right hsu_ne
    rw [CReal.div_eq_mul_inv, CReal.one_mul, CReal.inv_mul_cancel hsu_ne]
    apply cr_mul_cancel_right hsu_ne
    rw [CReal.one_mul, show cCos (cAtanHalf u) * s * s = s * s * cCos (cAtanHalf u) by ac_rfl]
    exact h1'
  exact ⟨by rw [heq2, hcos, CReal.div_eq_mul_inv, CReal.div_eq_mul_inv, CReal.one_mul], hcos⟩

/-! ## 3. Global `cAtan` Trig Identities, Halving, Machin `π`, & Monotonicity -/

public theorem rt_atanHalve_abs_le_one (x : CReal) :
    CReal.ofRat (-1) ≤ rtAtanHalve x ∧ rtAtanHalve x ≤ CReal.ofRat 1 := by
  unfold rtAtanHalve
  have hnn := cSqrt_nonneg (1 + x * x)
  have hgeAbs : -x ≤ cSqrt (1 + x * x) ∧ x ≤ cSqrt (1 + x * x) := by
    have hlt_sq : x * x < cSqrt (1 + x * x) * cSqrt (1 + x * x) := by
      rw [cSqrt_mul_self (cr_one_add_sq_pos x).1]
      have h := cr_add_lt_add_right (x * x) CReal.zero_lt_one; rwa [CReal.zero_add] at h
    have haux : ∀ y : CReal, y * y < cSqrt (1 + x * x) * cSqrt (1 + x * x) →
        y ≤ cSqrt (1 + x * x) := fun y hy => by
      rcases CReal.le_total y (cSqrt (1 + x * x)) with h | h
      · exact h
      · exfalso
        have h1 := CReal.mul_le_mul_of_nonneg_right h hnn
        have h2 := CReal.mul_le_mul_of_nonneg_left h (CReal.le_trans hnn h)
        exact cr_not_lt_of_le (CReal.le_trans h1 h2) hy
    exact ⟨haux (-x) (by rwa [CReal.neg_mul, CReal.mul_neg, CReal.neg_neg]), haux x hlt_sq⟩
  have hdenPos : (0 : CReal) < 1 + cSqrt (1 + x * x) :=
    cr_lt_of_lt_of_le CReal.zero_lt_one (cr_self_le_add hnn)
  have hinvPos := rt_creal_inv_pos hdenPos
  have hL := CReal.mul_le_mul_of_nonneg_right
    (show -(1 + cSqrt (1 + x * x)) ≤ x by
      rw [CReal.neg_add]
      have h1 := CReal.neg_le_neg hgeAbs.1; rw [CReal.neg_neg] at h1
      have h2 := CReal.add_le_add_right (-cSqrt (1 + x * x))
        (cr_neg_le_of_nonneg (CReal.le_refl 0) CReal.zero_lt_one.1)
      rw [CReal.zero_add] at h2; exact CReal.le_trans h2 h1) hinvPos.1
  have hR := CReal.mul_le_mul_of_nonneg_right
    (show x ≤ 1 + cSqrt (1 + x * x) by
      rw [CReal.add_comm 1 (cSqrt _)]
      exact CReal.le_trans hgeAbs.2 (cr_self_le_add CReal.zero_lt_one.1))
    hinvPos.1
  rw [CReal.neg_mul, CReal.mul_inv_cancel hdenPos.2.symm, ← CReal.div_eq_mul_inv] at hL
  rw [CReal.mul_inv_cancel hdenPos.2.symm, ← CReal.div_eq_mul_inv] at hR
  exact ⟨by rw [CReal.ofRat_neg, CReal.ofRat_one]; exact hL, by rw [CReal.ofRat_one]; exact hR⟩

private theorem rt_one_add_sqrt_ge2 (x : CReal) :
    (0 : CReal) < 1 + cSqrt (1 + x * x) ∧ CReal.ofRat 2 ≤ 1 + cSqrt (1 + x * x) :=
  ⟨cr_lt_of_lt_of_le CReal.zero_lt_one (cr_self_le_add (cSqrt_nonneg _)),
   by rw [← r_nadd 1 1 2 rfl, CReal.ofRat_add, CReal.ofRat_one]
      exact CReal.add_le_add_left 1 (rt_cSqrt_ge_one (cr_one_add_sq_ge1 x))⟩

public theorem rt_atanHalve_unit_le_half {u : CReal}
    (h1 : CReal.ofRat (-1) ≤ u) (h2 : u ≤ CReal.ofRat 1) :
    CReal.ofRat (-(1 / 2)) ≤ rtAtanHalve u ∧ rtAtanHalve u ≤ CReal.ofRat (1 / 2) := by
  unfold rtAtanHalve
  have ⟨hdenPos, h2ge⟩ := rt_one_add_sqrt_ge2 u; have hinvPos := rt_creal_inv_pos hdenPos
  have hge1 : 1 ≤ CReal.ofRat (1 / 2) * (1 + cSqrt (1 + u * u)) := by
    have hm := CReal.mul_le_mul_of_nonneg_left h2ge cr_ofRat_half_pos.1
    rwa [← CReal.ofRat_mul, r_half_mul_two, CReal.ofRat_one] at hm
  rw [CReal.ofRat_neg, CReal.ofRat_one] at h1; rw [CReal.ofRat_one] at h2
  have hL := CReal.mul_le_mul_of_nonneg_right (CReal.le_trans (CReal.neg_le_neg hge1) h1) hinvPos.1
  have hR := CReal.mul_le_mul_of_nonneg_right (CReal.le_trans h2 hge1) hinvPos.1
  rw [CReal.neg_mul, CReal.mul_assoc, CReal.mul_inv_cancel hdenPos.2.symm, CReal.mul_one,
    ← CReal.div_eq_mul_inv] at hL
  rw [CReal.mul_assoc, CReal.mul_inv_cancel hdenPos.2.symm, CReal.mul_one,
    ← CReal.div_eq_mul_inv] at hR
  exact ⟨by rw [CReal.ofRat_neg]; exact hL, hR⟩

public theorem rt_atanHalve_neg (x : CReal) : rtAtanHalve (-x) = -rtAtanHalve x := by
  unfold rtAtanHalve
  rw [CReal.neg_mul, CReal.mul_neg, CReal.neg_neg, CReal.div_eq_mul_inv, CReal.div_eq_mul_inv,
    CReal.neg_mul]

public theorem rt_atanHalve_nonneg_le_half (x : CReal) (hx : 0 ≤ x) :
    0 ≤ rtAtanHalve x ∧ rtAtanHalve x ≤ CReal.ofRat (1 / 2) * x := by
  unfold rtAtanHalve
  have ⟨hdenPos, h2ge⟩ := rt_one_add_sqrt_ge2 x; have hinv := rt_creal_inv_pos hdenPos
  have hle : (1 + cSqrt (1 + x * x))⁻¹ ≤ CReal.ofRat (1 / 2) := by
    have h1 := CReal.mul_le_mul_of_nonneg_right h2ge hinv.1
    rw [CReal.mul_inv_cancel hdenPos.2.symm] at h1
    have h2 := CReal.mul_le_mul_of_nonneg_left h1 cr_ofRat_half_pos.1
    rwa [← CReal.mul_assoc, ← CReal.ofRat_mul, r_half_mul_two, CReal.ofRat_one, CReal.one_mul,
      CReal.mul_one] at h2
  rw [CReal.div_eq_mul_inv]
  exact ⟨CReal.mul_nonneg hx hinv.1,
    by rw [CReal.mul_comm x]; exact CReal.mul_le_mul_of_nonneg_right hle hx⟩

private theorem rt_cSin_cCos_double_of_atanHalve (hR : RealRefSpec) {x θ : CReal}
    (hs : cSin θ = rtAtanHalve x / cSqrt (1 + rtAtanHalve x * rtAtanHalve x))
    (hc : cCos θ = 1 / cSqrt (1 + rtAtanHalve x * rtAtanHalve x)) :
    cSin (CReal.ofRat 2 * θ) = x / cSqrt (1 + x * x) ∧
    cCos (CReal.ofRat 2 * θ) = 1 / cSqrt (1 + x * x) := by
  have hadd := rt_cSin_cCos_add hR θ θ
  rw [← cr_two_mul, hs, hc] at hadd
  let s := cSqrt (1 + x * x)
  let h := rtAtanHalve x
  let t := cSqrt (1 + h * h)
  have hs_ge : 1 ≤ s := rt_cSqrt_ge_one (cr_one_add_sq_ge1 x)
  have ht_ge : 1 ≤ t := rt_cSqrt_ge_one (cr_one_add_sq_ge1 h)
  have hs_sq : s * s = 1 + x * x := cSqrt_mul_self (cr_one_add_sq_pos x).1
  have ht_sq : t * t = 1 + h * h := cSqrt_mul_self (cr_one_add_sq_pos h).1
  have hs_ne : s ≠ 0 := (cr_lt_of_lt_of_le CReal.zero_lt_one hs_ge).2.symm
  have ht_ne : t ≠ 0 := (cr_lt_of_lt_of_le CReal.zero_lt_one ht_ge).2.symm
  have h1ph2_ne : 1 + h * h ≠ 0 := (cr_one_add_sq_pos h).2.symm
  have h1ps_ne : 1 + s ≠ 0 :=
    (cr_lt_of_lt_of_le CReal.zero_lt_one (cr_self_le_add (cSqrt_nonneg _))).2.symm
  have h_def : h * (1 + s) = x := by
    dsimp only [h, rtAtanHalve, s]
    rw [CReal.div_eq_mul_inv, CReal.mul_assoc, CReal.inv_mul_cancel h1ps_ne, CReal.mul_one]
  have h1ps_sq : (1 + s) * (1 + s) = 1 + CReal.ofRat 2 * s + s * s := by
    rw [CReal.add_mul, CReal.mul_add, CReal.mul_add, CReal.one_mul, CReal.mul_one, cr_two_mul]
    rw [CReal.one_mul]; ac_rfl
  have h1ph2 : (1 + h * h) * (1 + s) = CReal.ofRat 2 * s := by
    apply cr_mul_cancel_right h1ps_ne
    rw [CReal.mul_assoc (1 + h * h), CReal.add_mul, CReal.one_mul,
      show h * h * ((1 + s) * (1 + s)) = (h * (1 + s)) * (h * (1 + s)) by ac_rfl,
      h_def, h1ps_sq, hs_sq, CReal.mul_add, CReal.mul_one,
      show 1 + CReal.ofRat 2 * s + (1 + x * x) + x * x =
        CReal.ofRat 2 * s + ((1 + 1) + (x * x + x * x)) by ac_rfl,
      ← cr_two_mul (x * x),
      show (1 : CReal) + 1 = CReal.ofRat 2 by rw [← CReal.ofRat_one, ← CReal.ofRat_add,
        r_nadd 1 1 2 rfl],
      show CReal.ofRat 2 + CReal.ofRat 2 * (x * x) = CReal.ofRat 2 * (1 + x * x) by
        rw [CReal.mul_add, CReal.mul_one], ← hs_sq, CReal.mul_assoc]
  have h1mh2 : (1 - h * h) * (1 + s) = CReal.ofRat 2 := by
    apply cr_mul_cancel_right h1ps_ne
    rw [CReal.mul_assoc (1 - h * h), CReal.sub_mul, CReal.one_mul,
      show h * h * ((1 + s) * (1 + s)) = (h * (1 + s)) * (h * (1 + s)) by ac_rfl,
      h_def, h1ps_sq, hs_sq, CReal.mul_add, CReal.mul_one, CReal.sub_eq_add_neg,
      show 1 + CReal.ofRat 2 * s + (1 + x * x) + -(x * x) =
        (1 + 1) + CReal.ofRat 2 * s + (x * x + -(x * x)) by ac_rfl,
      CReal.add_neg_cancel, CReal.add_zero,
      show (1 : CReal) + 1 = CReal.ofRat 2 by rw [← CReal.ofRat_one, ← CReal.ofRat_add,
        r_nadd 1 1 2 rfl]]
  have hdiv_eq : ∀ {u v : CReal}, u * s = v * (1 + h * h) → u / (1 + h * h) = v / s :=
    fun {u v} hcross => by
      apply cr_mul_cancel_right hs_ne; apply cr_mul_cancel_right h1ph2_ne
      rw [CReal.div_eq_mul_inv, CReal.div_eq_mul_inv,
        show u * (1 + h * h)⁻¹ * s * (1 + h * h) =
          (u * s) * ((1 + h * h)⁻¹ * (1 + h * h)) by ac_rfl,
        show v * s⁻¹ * s * (1 + h * h) = v * (1 + h * h) * (s⁻¹ * s) by ac_rfl,
        CReal.inv_mul_cancel h1ph2_ne, CReal.inv_mul_cancel hs_ne, CReal.mul_one, CReal.mul_one,
        hcross]
  have hinv_t2 : t⁻¹ * t⁻¹ = (1 + h * h)⁻¹ := by rw [← ht_sq, cr_inv_mul_inv ht_ne ht_ne]
  rw [hadd.1, hadd.2]
  change (h / t) * (1 / t) + (1 / t) * (h / t) = x / s ∧
    (1 / t) * (1 / t) - (h / t) * (h / t) = 1 / s
  constructor
  · rw [show (h / t) * (1 / t) + (1 / t) * (h / t) = CReal.ofRat 2 * h / (1 + h * h) by
      rw [CReal.div_eq_mul_inv, CReal.div_eq_mul_inv, CReal.div_eq_mul_inv, CReal.one_mul,
        show h * t⁻¹ * t⁻¹ = h * (t⁻¹ * t⁻¹) by ac_rfl,
        show t⁻¹ * (h * t⁻¹) = h * (t⁻¹ * t⁻¹) by ac_rfl, ← cr_two_mul, hinv_t2, CReal.mul_assoc]]
    exact hdiv_eq (cr_mul_cancel_right h1ps_ne (by
      rw [show CReal.ofRat 2 * h * s * (1 + s) = (h * (1 + s)) * (CReal.ofRat 2 * s) by ac_rfl,
        h_def, ← h1ph2]; ac_rfl))
  · rw [show (1 / t) * (1 / t) - (h / t) * (h / t) = (1 - h * h) / (1 + h * h) by
      rw [CReal.div_eq_mul_inv, CReal.div_eq_mul_inv, CReal.div_eq_mul_inv, CReal.one_mul,
        show h * t⁻¹ * (h * t⁻¹) = (h * h) * (t⁻¹ * t⁻¹) by ac_rfl, hinv_t2,
        CReal.sub_mul, CReal.one_mul]]
    exact hdiv_eq (cr_mul_cancel_right h1ps_ne (by
      rw [CReal.one_mul, h1ph2, show (1 - h * h) * s * (1 + s) = ((1 - h * h) * (1 + s)) * s
        by ac_rfl, h1mh2]))

public theorem rt_cSin_cCos_cAtan (hR : RealRefSpec) (x : CReal) :
    cSin (cAtan x) = x / cSqrt (1 + x * x) ∧
    cCos (cAtan x) = 1 / cSqrt (1 + x * x) := by
  rw [hR.cAtan_def_eq x]
  have h1 := rt_atanHalve_abs_le_one x
  have h2 := rt_atanHalve_unit_le_half h1.1 h1.2
  have hbase := rt_cSin_cCos_cAtanHalf hR h2.1 h2.2
  have hstep1 := rt_cSin_cCos_double_of_atanHalve hR hbase.1 hbase.2
  have hstep2 := rt_cSin_cCos_double_of_atanHalve hR hstep1.1 hstep1.2
  have h4 : CReal.ofRat 2 * (CReal.ofRat 2 * cAtanHalf (rtAtanHalve (rtAtanHalve x))) =
      CReal.ofRat 4 * cAtanHalf (rtAtanHalve (rtAtanHalve x)) := by
    rw [← CReal.mul_assoc, ← CReal.ofRat_mul, r_nmul 2 2 4 rfl]
  rwa [h4] at hstep2

private theorem rt_cSin_sub_eq_two_cos_sin (hR : RealRefSpec) (a b : CReal) :
    cSin b - cSin a =
      CReal.ofRat 2 * cCos (CReal.ofRat (1 / 2) * (a + b)) *
        cSin (CReal.ofRat (1 / 2) * (b - a)) := by
  let m := CReal.ofRat (1 / 2) * (a + b); let d := CReal.ofRat (1 / 2) * (b - a)
  have h1 := (rt_cSin_cCos_add hR m d).1; have h2 := (rt_cSin_cCos_add hR m (-d)).1
  have hsum : m + d = b := by
    dsimp only [m, d]; rw [← CReal.mul_add, CReal.sub_eq_add_neg,
      show a + b + (b + -a) = (b + b) + (a + -a) by ac_rfl, CReal.add_neg_cancel, CReal.add_zero,
      ← cr_two_mul, ← CReal.mul_assoc, ← CReal.ofRat_mul, r_half_mul_two, CReal.ofRat_one,
      CReal.one_mul]
  have hdif : m + -d = a := by
    dsimp only [m, d]; rw [← CReal.mul_neg, ← CReal.mul_add, cr_neg_sub, CReal.sub_eq_add_neg,
      show a + b + (a + -b) = (a + a) + (b + -b) by ac_rfl, CReal.add_neg_cancel, CReal.add_zero,
      ← cr_two_mul, ← CReal.mul_assoc, ← CReal.ofRat_mul, r_half_mul_two, CReal.ofRat_one,
      CReal.one_mul]
  rw [hsum] at h1; rw [hdif, rt_cSin_neg hR, rt_cCos_neg hR] at h2
  rw [h1, h2, CReal.mul_neg, CReal.sub_eq_add_neg, CReal.neg_add, CReal.neg_neg,
    show cSin m * cCos d + cCos m * cSin d + (-(cSin m * cCos d) + cCos m * cSin d) =
      (cCos m * cSin d + cCos m * cSin d) + (cSin m * cCos d + -(cSin m * cCos d)) by ac_rfl,
    CReal.add_neg_cancel, CReal.add_zero, ← cr_two_mul, CReal.mul_assoc]

public theorem rt_cSin_strictMono_unit (hR : RealRefSpec) {a b : CReal}
    (ha : CReal.ofRat (-1) ≤ a) (hab : a < b) (hb : b ≤ 1) : cSin a < cSin b := by
  let m := CReal.ofRat (1 / 2) * (a + b); let d := CReal.ofRat (1 / 2) * (b - a)
  have h2eq : CReal.ofRat 2 = (1 : CReal) + 1 := by
    rw [← CReal.ofRat_one, ← CReal.ofRat_add, r_nadd 1 1 2 rfl]
  have hm_lo : CReal.ofRat (-1) ≤ m := by
    have h1 := CReal.mul_le_mul_of_nonneg_left (cr_add_le ha (CReal.le_trans ha hab.1))
      cr_ofRat_half_pos.1
    rwa [← CReal.ofRat_add, ← Rat.neg_add, r_nadd 1 1 2 rfl, ← CReal.ofRat_mul, Rat.mul_neg,
      r_half_mul_two] at h1
  have hm_hi : m ≤ 1 := by
    have h1 := CReal.mul_le_mul_of_nonneg_left (cr_add_le (CReal.le_trans hab.1 hb) hb)
      cr_ofRat_half_pos.1
    rwa [← h2eq, ← CReal.ofRat_mul, r_half_mul_two, CReal.ofRat_one] at h1
  have hd_le1 : d ≤ 1 := by
    rw [CReal.ofRat_neg, CReal.ofRat_one] at ha
    have h1 := CReal.mul_le_mul_of_nonneg_left (cr_sub_le_sub hb ha) cr_ofRat_half_pos.1
    rwa [CReal.sub_eq_add_neg 1 (-1), CReal.neg_neg, ← h2eq, ← CReal.ofRat_mul, r_half_mul_two,
      CReal.ofRat_one] at h1
  exact cr_lt_of_sub_pos (rt_cSin_sub_eq_two_cos_sin hR a b ▸ cr_mul_pos
    (cr_mul_pos cr_ofRat_two_pos
      (cr_lt_of_lt_of_le cr_ofRat_half_pos (rt_cCos_ge_half_unit hR hm_lo hm_hi)))
    (rt_cSin_pos_unit hR (cr_mul_pos cr_ofRat_half_pos (cr_sub_pos hab)) hd_le1))

public theorem rt_cAtanHalf_halve (hR : RealRefSpec) {u : CReal}
    (h1 : CReal.ofRat (-(1 / 2)) ≤ u) (h2 : u ≤ CReal.ofRat (1 / 2)) :
    CReal.ofRat 2 * cAtanHalf (rtAtanHalve u) = cAtanHalf u := by
  have hu1 : CReal.ofRat (-1) ≤ u :=
    CReal.le_trans ((CReal.ofRat_le_iff (-1) (-(1 / 2))).mpr r_neg1_le_neg_half) h1
  have hu2 : u ≤ CReal.ofRat 1 :=
    CReal.le_trans h2 ((CReal.ofRat_le_iff (1 / 2) 1).mpr r_half_le1)
  have hh := rt_atanHalve_unit_le_half hu1 hu2
  have hsin1 := rt_cSin_cCos_cAtanHalf hR h1 h2
  have hsin2 := rt_cSin_cCos_double_of_atanHalve hR
    (rt_cSin_cCos_cAtanHalf hR hh.1 hh.2).1 (rt_cSin_cCos_cAtanHalf hR hh.1 hh.2).2
  have hsin_eq : cSin (CReal.ofRat 2 * cAtanHalf (rtAtanHalve u)) = cSin (cAtanHalf u) := by
    rw [hsin2.1, hsin1.1]
  have hb1 := rt_cAtanHalf_bounds hR h1 h2; have hb2 := rt_cAtanHalf_bounds hR hh.1 hh.2
  have h2lo : CReal.ofRat (-1) ≤ CReal.ofRat 2 * cAtanHalf (rtAtanHalve u) := by
    have h := CReal.mul_le_mul_of_nonneg_left hb2.1 cr_ofRat_two_pos.1
    rwa [← CReal.ofRat_mul, Rat.mul_neg, r_two_mul_half] at h
  have h2hi : CReal.ofRat 2 * cAtanHalf (rtAtanHalve u) ≤ 1 := by
    have h := CReal.mul_le_mul_of_nonneg_left hb2.2 cr_ofRat_two_pos.1
    rwa [← CReal.ofRat_mul, r_two_mul_half, CReal.ofRat_one] at h
  have h1lo : CReal.ofRat (-1) ≤ cAtanHalf u :=
    CReal.le_trans ((CReal.ofRat_le_iff (-1) (-(1 / 2))).mpr r_neg1_le_neg_half) hb1.1
  have h1hi : cAtanHalf u ≤ 1 :=
    CReal.le_trans hb1.2 ((CReal.ofRat_le_iff (1 / 2) 1).mpr r_half_le1)
  rcases CReal.le_total (CReal.ofRat 2 * cAtanHalf (rtAtanHalve u)) (cAtanHalf u) with hle | hge
  · by_cases heq : CReal.ofRat 2 * cAtanHalf (rtAtanHalve u) = cAtanHalf u
    · exact heq
    · exfalso; have hlt := rt_cSin_strictMono_unit hR h2lo ⟨hle, heq⟩ h1hi
      rw [hsin_eq] at hlt; exact hlt.2 rfl
  · by_cases heq : cAtanHalf u = CReal.ofRat 2 * cAtanHalf (rtAtanHalve u)
    · exact heq.symm
    · exfalso; have hlt := rt_cSin_strictMono_unit hR h1lo ⟨hge, heq⟩ h2hi
      rw [hsin_eq] at hlt; exact hlt.2 rfl

/-! ## 4. Machin's Miracle: `sin(π/2) = 1`, `cos(π/2) = 0`, & `3 < π < 16/5` -/

public theorem rt_cSin_cCos_half_pi (hR : RealRefSpec) :
    cSin (CReal.ofRat (1 / 2) * cPi) = 1 ∧ cCos (CReal.ofRat (1 / 2) * cPi) = 0 := by
  let α : CReal := cAtanHalf (CReal.ofRat (1 / 5))
  let β : CReal := cAtanHalf (CReal.ofRat (1 / 239))
  have hα := rt_cSin_cCos_cAtanHalf hR (u := CReal.ofRat (1 / 5))
    ((CReal.ofRat_le_iff _ _).mpr (r_neg_le_of_nonneg (r_qnn 1 5 rfl) r_half_nn))
    ((CReal.ofRat_le_iff _ _).mpr (r_qle 1 5 1 2 rfl rfl rfl))
  have hβ := rt_cSin_cCos_cAtanHalf hR (u := CReal.ofRat (1 / 239))
    ((CReal.ofRat_le_iff _ _).mpr (r_neg_le_of_nonneg (r_qnn 1 239 rfl) r_half_nn))
    ((CReal.ofRat_le_iff _ _).mpr (r_qle 1 239 1 2 rfl rfl rfl))
  let s5 := cSqrt (1 + CReal.ofRat (1 / 5) * CReal.ofRat (1 / 5))
  let s239 := cSqrt (1 + CReal.ofRat (1 / 239) * CReal.ofRat (1 / 239))
  have hs5_sq : s5 * s5 = CReal.ofRat (26 / 25) := by
    dsimp only [s5]
    rw [cSqrt_mul_self (cr_one_add_sq_pos _).1, ← CReal.ofRat_one, ← CReal.ofRat_mul,
      ← CReal.ofRat_add, r_qmul 1 5 1 5 1 25 rfl rfl rfl rfl,
      show (1 : Rat) + 1 / 25 = 26 / 25 by
        have h := r_qadd 1 1 1 25 26 25 rfl rfl rfl rfl; rwa [r_div_one] at h]
  have hs5_ne : s5 ≠ 0 := (rt_cSqrt_pos (cr_one_add_sq_pos _)).2.symm
  have hs5_inv2 : s5⁻¹ * s5⁻¹ = (s5 * s5)⁻¹ := cr_inv_mul_inv hs5_ne hs5_ne
  have h2α := rt_cSin_cCos_add hR α α
  have h2α_val : cSin (CReal.ofRat 2 * α) = CReal.ofRat (5 / 13) ∧
      cCos (CReal.ofRat 2 * α) = CReal.ofRat (12 / 13) := by
    rw [← cr_two_mul, hα.1, hα.2] at h2α
    change cSin (CReal.ofRat 2 * α) = (CReal.ofRat (1 / 5) / s5) * (1 / s5) +
      (1 / s5) * (CReal.ofRat (1 / 5) / s5) ∧ _ at h2α
    have hs : cSin (CReal.ofRat 2 * α) = CReal.ofRat (2 / 5) / (s5 * s5) := by
      rw [h2α.1, CReal.div_eq_mul_inv, CReal.div_eq_mul_inv, CReal.div_eq_mul_inv, CReal.one_mul,
        show CReal.ofRat (1 / 5) * s5⁻¹ * s5⁻¹ = CReal.ofRat (1 / 5) * (s5⁻¹ * s5⁻¹) by ac_rfl,
        show s5⁻¹ * (CReal.ofRat (1 / 5) * s5⁻¹) = CReal.ofRat (1 / 5) * (s5⁻¹ * s5⁻¹) by ac_rfl,
        ← cr_two_mul, ← CReal.mul_assoc, ← CReal.ofRat_mul,
        r_nmul_q 2 1 5 2 5 rfl rfl rfl, hs5_inv2]
    have hc : cCos (CReal.ofRat 2 * α) = CReal.ofRat (24 / 25) / (s5 * s5) := by
      rw [h2α.2, CReal.div_eq_mul_inv, CReal.div_eq_mul_inv, CReal.div_eq_mul_inv, CReal.one_mul,
        show CReal.ofRat (1 / 5) * s5⁻¹ * (CReal.ofRat (1 / 5) * s5⁻¹) =
          (CReal.ofRat (1 / 5) * CReal.ofRat (1 / 5)) * (s5⁻¹ * s5⁻¹) by ac_rfl,
        hs5_inv2, ← CReal.ofRat_mul, r_qmul 1 5 1 5 1 25 rfl rfl rfl rfl,
        show (s5 * s5)⁻¹ - CReal.ofRat (1 / 25) * (s5 * s5)⁻¹ =
          (1 - CReal.ofRat (1 / 25)) * (s5 * s5)⁻¹ by rw [CReal.sub_mul, CReal.one_mul],
        ← CReal.ofRat_one, ← CReal.ofRat_sub,
        show (1 : Rat) - 1 / 25 = 24 / 25 by
          have h := r_qsub 1 1 1 25 24 25 rfl rfl rfl rfl; rwa [r_div_one] at h]
    rw [hs, hc, hs5_sq, ← CReal.ofRat_div, ← CReal.ofRat_div]
    exact ⟨congrArg CReal.ofRat (r_qdiv 2 5 26 25 5 13 rfl rfl rfl rfl rfl),
           congrArg CReal.ofRat (r_qdiv 24 25 26 25 12 13 rfl rfl rfl rfl rfl)⟩
  have h4α := rt_cSin_cCos_add hR (CReal.ofRat 2 * α) (CReal.ofRat 2 * α)
  have h4α_val : cSin (CReal.ofRat 4 * α) = CReal.ofRat (120 / 169) ∧
      cCos (CReal.ofRat 4 * α) = CReal.ofRat (119 / 169) := by
    rw [← cr_two_mul, ← CReal.mul_assoc, ← CReal.ofRat_mul, r_nmul 2 2 4 rfl,
      h2α_val.1, h2α_val.2] at h4α
    exact ⟨by rw [h4α.1, ← CReal.ofRat_mul, ← CReal.ofRat_mul, ← CReal.ofRat_add,
                r_qmul 5 13 12 13 60 169 rfl rfl rfl rfl,
                r_qmul 12 13 5 13 60 169 rfl rfl rfl rfl,
                r_qadd 60 169 60 169 120 169 rfl rfl rfl rfl],
           by rw [h4α.2, ← CReal.ofRat_mul, ← CReal.ofRat_mul, ← CReal.ofRat_sub,
                r_qmul 12 13 12 13 144 169 rfl rfl rfl rfl,
                r_qmul 5 13 5 13 25 169 rfl rfl rfl rfl,
                r_qsub 144 169 25 169 119 169 rfl rfl rfl rfl]⟩
  have hqpi := rt_cSin_cCos_add hR (CReal.ofRat 4 * α) (-β)
  rw [rt_cSin_neg hR, rt_cCos_neg hR, h4α_val.1, h4α_val.2, hβ.1, hβ.2] at hqpi
  have hqpi_eq : cSin (CReal.ofRat 4 * α + -β) = cCos (CReal.ofRat 4 * α + -β) := by
    rw [hqpi.1, hqpi.2]
    change CReal.ofRat (120 / 169) * (1 / s239) +
        CReal.ofRat (119 / 169) * -(CReal.ofRat (1 / 239) / s239) =
      CReal.ofRat (119 / 169) * (1 / s239) -
        CReal.ofRat (120 / 169) * -(CReal.ofRat (1 / 239) / s239)
    have hnum : CReal.ofRat (120 / 169) - CReal.ofRat (119 / 169) * CReal.ofRat (1 / 239) =
        CReal.ofRat (119 / 169) + CReal.ofRat (120 / 169) * CReal.ofRat (1 / 239) := by
      rw [← CReal.ofRat_mul, ← CReal.ofRat_mul, ← CReal.ofRat_sub, ← CReal.ofRat_add]
      congr 1
      rw [r_qmul 119 169 1 239 119 40391 rfl rfl rfl rfl,
        r_qmul 120 169 1 239 120 40391 rfl rfl rfl rfl,
        r_qsub 120 169 119 40391 28561 40391 rfl rfl rfl rfl,
        r_qadd 119 169 120 40391 28561 40391 rfl rfl rfl rfl]
    simp only [CReal.div_eq_mul_inv, CReal.one_mul, CReal.mul_neg, CReal.sub_eq_add_neg,
      CReal.neg_neg, ← CReal.mul_assoc]
    rw [← CReal.neg_mul, ← CReal.add_mul, ← CReal.add_mul, ← CReal.sub_eq_add_neg, hnum]
  have hqpi_sq : cSin (CReal.ofRat 4 * α + -β) * cSin (CReal.ofRat 4 * α + -β) =
      CReal.ofRat (1 / 2) := by
    have hpyth := rt_cSin_sq_add_cCos_sq hR (CReal.ofRat 4 * α + -β)
    rw [← hqpi_eq, ← cr_two_mul] at hpyth
    have hm := congrArg (CReal.ofRat (1 / 2) * ·) hpyth
    rwa [← CReal.mul_assoc, ← CReal.ofRat_mul, r_half_mul_two, CReal.ofRat_one,
      CReal.one_mul, CReal.mul_one] at hm
  have hhalf := rt_cSin_cCos_add hR (CReal.ofRat 4 * α + -β) (CReal.ofRat 4 * α + -β)
  have harg : (CReal.ofRat 4 * α + -β) + (CReal.ofRat 4 * α + -β) = CReal.ofRat (1 / 2) * cPi := by
    rw [hR.cPi_def_eq]; dsimp only [α, β]
    rw [CReal.mul_sub, ← CReal.mul_assoc, ← CReal.mul_assoc, ← CReal.ofRat_mul, ← CReal.ofRat_mul,
      r_qmul_n 1 2 16 8 rfl rfl, r_qmul_n 1 2 4 2 rfl rfl,
      ← cr_two_mul, CReal.mul_add, ← CReal.mul_assoc, ← CReal.ofRat_mul, r_nmul 2 4 8 rfl,
      CReal.mul_neg, ← CReal.sub_eq_add_neg]
  rw [harg, ← hqpi_eq] at hhalf
  exact ⟨by rw [hhalf.1, hqpi_sq, ← CReal.ofRat_add, ← r_two_mul, r_two_mul_half]; rfl,
         by rw [hhalf.2, CReal.sub_self]⟩

public theorem rt_cPi_bounds (hR : RealRefSpec) :
    CReal.ofRat 3 < cPi ∧ cPi < CReal.ofRat (16 / 5) := by
  have h5_abs : (1 / 5 : Rat).abs = 1 / 5 := Rat.abs_of_nonneg (r_qnn 1 5 rfl)
  have h239_abs : (1 / 239 : Rat).abs = 1 / 239 := Rat.abs_of_nonneg (r_qnn 1 239 rfl)
  have h5 := rt_cAtanHalf_ofRat_tail hR (m := 1 / 5)
    (by rw [h5_abs]; exact r_qle 1 5 1 2 rfl rfl rfl) (k := 1) (Nat.le_refl 1)
  have h239 := rt_cAtanHalf_ofRat_tail hR (m := 1 / 239)
    (by rw [h239_abs]; exact r_qle 1 239 1 2 rfl rfl rfl) (k := 1) (Nat.le_refl 1)
  have hs1 : ∀ q : Rat, rtAtanSum q 1 = q := fun q => by
    change (0 : Rat) + (if 0 % 2 = 1 then (-1 : Rat) else 1) * q ^ 1 / ((1 : Nat) : Rat) = q
    rw [Rat.pow_one, show ((1 : Nat) : Rat) = 1 from rfl]
    simp only [Nat.zero_mod, Nat.zero_ne_one, ↓reduceIte, Rat.one_mul, r_div_one, Rat.zero_add]
  rw [hs1, h5_abs] at h5; rw [hs1, h239_abs] at h239
  have h5_lo : CReal.ofRat (74 / 375) ≤ cAtanHalf (CReal.ofRat (1 / 5)) := by
    have hrat : (74 / 375 : Rat) = 1 / 5 - (1 / 5 : Rat) ^ 3 / ((2 * 1 + 1 : Nat) : Rat) := by
      rw [show ((2 * 1 + 1 : Nat) : Rat) = 3 from rfl, Rat.pow_succ, Rat.pow_succ, Rat.pow_one,
        r_qmul 1 5 1 5 1 25 rfl rfl rfl rfl, r_qmul 1 25 1 5 1 125 rfl rfl rfl rfl,
        ← r_div_one (3 : Rat), r_qdiv 1 125 3 1 1 375 rfl rfl rfl rfl rfl,
        r_qsub 1 5 1 375 74 375 rfl rfl rfl rfl]
    rw [hrat]; exact h5.1
  have h5_hi : cAtanHalf (CReal.ofRat (1 / 5)) ≤ CReal.ofRat (1 / 5) :=
    (rt_cAtanHalf_nonneg_le_self hR ((CReal.ofRat_le_iff 0 _).mpr (r_qnn 1 5 rfl))
      ((CReal.ofRat_le_iff _ _).mpr (r_qle 1 5 1 2 rfl rfl rfl))).2
  have h239_lo : CReal.ofRat (1 / 400) ≤ cAtanHalf (CReal.ofRat (1 / 239)) := by
    have hrat : (1 / 400 : Rat) ≤ 1 / 239 - (1 / 239 : Rat) ^ 3 / ((2 * 1 + 1 : Nat) : Rat) := by
      rw [show ((2 * 1 + 1 : Nat) : Rat) = 3 from rfl, Rat.pow_succ, Rat.pow_succ, Rat.pow_one,
        r_qmul 1 239 1 239 1 57121 rfl rfl rfl rfl,
        r_qmul 1 57121 1 239 1 13651919 rfl rfl rfl rfl,
        ← r_div_one (3 : Rat), r_qdiv 1 13651919 3 1 1 40955757 rfl rfl rfl rfl rfl,
        r_qsub 1 239 1 40955757 171362 40955757 rfl rfl rfl rfl]
      exact r_qle 1 400 171362 40955757 rfl rfl rfl
    exact CReal.le_trans ((CReal.ofRat_le_iff _ _).mpr hrat) h239.1
  have h239_hi : cAtanHalf (CReal.ofRat (1 / 239)) ≤ CReal.ofRat (1 / 239) :=
    (rt_cAtanHalf_nonneg_le_self hR ((CReal.ofRat_le_iff 0 _).mpr (r_qnn 1 239 rfl))
      ((CReal.ofRat_le_iff _ _).mpr (r_qle 1 239 1 2 rfl rfl rfl))).2
  rw [hR.cPi_def_eq]
  have h16nn : (0 : CReal) ≤ CReal.ofRat 16 := (CReal.ofRat_le_iff 0 16).mpr (by decide)
  have h4nn : (0 : CReal) ≤ CReal.ofRat 4 := (CReal.ofRat_le_iff 0 4).mpr (by decide)
  have h3_lt : CReal.ofRat 3 < CReal.ofRat (16 * (74 / 375 : Rat) - 4 * (1 / 239 : Rat)) := by
    apply (CReal.ofRat_lt_iff _ _).mpr
    rw [r_nmul_q 16 74 375 1184 375 rfl rfl rfl, r_nmul_q 4 1 239 4 239 rfl rfl rfl,
      r_qsub 1184 375 4 239 281476 89625 rfl rfl rfl rfl]
    have h := r_qlt 3 1 281476 89625 rfl rfl rfl; rwa [r_div_one] at h
  have h16_gt : CReal.ofRat (16 * (1 / 5 : Rat) - 4 * (1 / 400 : Rat)) < CReal.ofRat (16 / 5) := by
    apply (CReal.ofRat_lt_iff _ _).mpr
    rw [r_nmul_q 16 1 5 16 5 rfl rfl rfl, r_nmul_q 4 1 400 1 100 rfl rfl rfl,
      r_qsub 16 5 1 100 319 100 rfl rfl rfl rfl]
    exact r_qlt 319 100 16 5 rfl rfl rfl
  rw [CReal.ofRat_sub, CReal.ofRat_mul, CReal.ofRat_mul] at h3_lt h16_gt
  exact ⟨cr_lt_of_lt_of_le h3_lt (cr_sub_le_sub
          (CReal.mul_le_mul_of_nonneg_left h5_lo h16nn)
          (CReal.mul_le_mul_of_nonneg_left h239_hi h4nn)),
         cr_lt_of_le_of_lt (cr_sub_le_sub
          (CReal.mul_le_mul_of_nonneg_left h5_hi h16nn)
          (CReal.mul_le_mul_of_nonneg_left h239_lo h4nn)) h16_gt⟩

public theorem rt_cPi_pos (hR : RealRefSpec) : (0 : CReal) < cPi :=
  cr_lt_trans ((CReal.ofRat_lt_iff 0 3).mpr (r_nlt 0 3 rfl)) (rt_cPi_bounds hR).1

public theorem rt_cSin_cCos_sub_from_half_pi (hR : RealRefSpec) (t : CReal) :
    cSin (CReal.ofRat (1 / 2) * cPi - t) = cCos t ∧
    cCos (CReal.ofRat (1 / 2) * cPi - t) = cSin t := by
  have h := rt_cSin_cCos_add hR (CReal.ofRat (1 / 2) * cPi) (-t)
  rw [← CReal.sub_eq_add_neg, (rt_cSin_cCos_half_pi hR).1, (rt_cSin_cCos_half_pi hR).2,
    rt_cSin_neg hR, rt_cCos_neg hR] at h
  exact ⟨by rw [h.1, CReal.one_mul, CReal.zero_mul, CReal.add_zero],
         by rw [h.2, CReal.zero_mul, CReal.one_mul, CReal.zero_sub, CReal.neg_neg]⟩

public theorem rt_cSin_cCos_pos_quad1 (hR : RealRefSpec) {t : CReal}
    (ht0 : (0 : CReal) < t) (ht1 : t < CReal.ofRat (1 / 2) * cPi) :
    (0 : CReal) < cSin t ∧ (0 : CReal) < cCos t := by
  have hpi := rt_cPi_bounds hR
  have hhalf_pi_lt2 : CReal.ofRat (1 / 2) * cPi < CReal.ofRat 2 := by
    have h1 := CReal.mul_lt_mul_of_pos_left hpi.2 cr_ofRat_half_pos
    rw [← CReal.ofRat_mul, r_qmul 1 2 16 5 8 5 rfl rfl rfl rfl] at h1
    exact cr_lt_trans h1 ((CReal.ofRat_lt_iff _ _).mpr (by
      have h := r_qlt 8 5 2 1 rfl rfl rfl; rwa [r_div_one] at h))
  have hn1_le0 : CReal.ofRat (-1) ≤ (0 : CReal) := by
    rw [CReal.ofRat_neg, CReal.ofRat_one]
    exact cr_neg_le_of_nonneg (CReal.le_refl 0) CReal.zero_lt_one.1
  rcases CReal.le_total t 1 with hle | hge
  · exact ⟨rt_cSin_pos_unit hR ht0 hle,
           cr_lt_of_lt_of_le cr_ofRat_half_pos
             (rt_cCos_ge_half_unit hR (CReal.le_trans hn1_le0 ht0.1) hle)⟩
  · let s : CReal := CReal.ofRat (1 / 2) * cPi - t
    have hs1 : s ≤ 1 := by
      have h1 := cr_sub_le_sub hhalf_pi_lt2.1 hge
      rwa [show CReal.ofRat 2 - 1 = 1 by
        rw [← r_nadd 1 1 2 rfl, CReal.ofRat_add, CReal.ofRat_one, cr_add_sub_cancel]] at h1
    have hshift := rt_cSin_cCos_sub_from_half_pi hR s
    rw [show CReal.ofRat (1 / 2) * cPi - s = t by
      dsimp only [s]; rw [CReal.sub_eq_add_neg, cr_neg_sub, CReal.sub_eq_add_neg,
        show CReal.ofRat (1 / 2) * cPi + (t + -(CReal.ofRat (1 / 2) * cPi)) =
          t + (CReal.ofRat (1 / 2) * cPi + -(CReal.ofRat (1 / 2) * cPi)) by ac_rfl,
        CReal.add_neg_cancel, CReal.add_zero]] at hshift
    rw [hshift.1, hshift.2]
    exact ⟨cr_lt_of_lt_of_le cr_ofRat_half_pos (rt_cCos_ge_half_unit hR
             (CReal.le_trans hn1_le0 (cr_sub_pos ht1).1) hs1),
           rt_cSin_pos_unit hR (cr_sub_pos ht1) hs1⟩

public theorem rt_cSin_strictMono_half_pi (hR : RealRefSpec) {a b : CReal}
    (ha : -(CReal.ofRat (1 / 2) * cPi) ≤ a) (hab : a < b) (hb : b ≤ CReal.ofRat (1 / 2) * cPi) :
    cSin a < cSin b := by
  let m := CReal.ofRat (1 / 2) * (a + b); let d := CReal.ofRat (1 / 2) * (b - a)
  have h2pi := cr_half_add_half cPi
  have hm_lt : m < CReal.ofRat (1 / 2) * cPi :=
    CReal.mul_lt_mul_of_pos_left (by rw [← h2pi]; exact cr_add_lt_add (cr_lt_of_lt_of_le hab hb) hb)
      cr_ofRat_half_pos
  have hnm_lt : -m < CReal.ofRat (1 / 2) * cPi := by
    have hna : -a ≤ CReal.ofRat (1 / 2) * cPi := by
      have h := CReal.neg_le_neg ha; rwa [CReal.neg_neg] at h
    have h := CReal.mul_lt_mul_of_pos_left (show -(a + b) < cPi by
      rw [CReal.neg_add, ← h2pi, CReal.add_comm (-a)]
      exact cr_add_lt_add (cr_lt_of_lt_of_le (cr_neg_lt_neg hab) hna) hna) cr_ofRat_half_pos
    rwa [CReal.mul_neg] at h
  have hcm : (0 : CReal) < cCos m := by
    by_cases hm0 : m = 0
    · rw [hm0, rt_cCos_zero hR]; exact CReal.zero_lt_one
    · rcases CReal.le_total 0 m with hm | hm
      · exact (rt_cSin_cCos_pos_quad1 hR ⟨hm, Ne.symm hm0⟩ hm_lt).2
      · rw [← rt_cCos_neg hR]
        exact (rt_cSin_cCos_pos_quad1 hR ⟨cr_neg_nonneg hm, fun h0 => hm0 (by
          have h := congrArg Neg.neg h0.symm; rwa [CReal.neg_neg, CReal.neg_zero] at h)⟩ hnm_lt).2
  have hd_le : d ≤ CReal.ofRat (1 / 2) * cPi :=
    CReal.mul_le_mul_of_nonneg_left (by
      have h := cr_sub_le_sub hb ha
      rwa [CReal.sub_eq_add_neg (CReal.ofRat (1 / 2) * cPi), CReal.neg_neg, h2pi] at h)
      cr_ofRat_half_pos.1
  have hsd : (0 : CReal) < cSin d := by
    by_cases hdeq : d = CReal.ofRat (1 / 2) * cPi
    · rw [hdeq, (rt_cSin_cCos_half_pi hR).1]; exact CReal.zero_lt_one
    · exact (rt_cSin_cCos_pos_quad1 hR
        (cr_mul_pos cr_ofRat_half_pos (cr_sub_pos hab)) ⟨hd_le, hdeq⟩).1
  exact cr_lt_of_sub_pos (rt_cSin_sub_eq_two_cos_sin hR a b ▸
    cr_mul_pos (cr_mul_pos cr_ofRat_two_pos hcm) hsd)

public theorem rt_cSin_inj_half_pi (hR : RealRefSpec) {a b : CReal}
    (ha1 : -(CReal.ofRat (1 / 2) * cPi) ≤ a) (ha2 : a ≤ CReal.ofRat (1 / 2) * cPi)
    (hb1 : -(CReal.ofRat (1 / 2) * cPi) ≤ b) (hb2 : b ≤ CReal.ofRat (1 / 2) * cPi)
    (heq : cSin a = cSin b) : a = b := by
  rcases CReal.le_total a b with hle | hge
  · by_cases h : a = b; · exact h
    · exfalso; have hlt := rt_cSin_strictMono_half_pi hR ha1 ⟨hle, h⟩ hb2
      rw [heq] at hlt; exact hlt.2 rfl
  · by_cases h : b = a; · exact h.symm
    · exfalso; have hlt := rt_cSin_strictMono_half_pi hR hb1 ⟨hge, h⟩ ha2
      rw [heq] at hlt; exact hlt.2 rfl

public theorem rt_cSin_cCos_pi (hR : RealRefSpec) : cSin cPi = 0 ∧ cCos cPi = -1 := by
  have h := rt_cSin_cCos_add hR (CReal.ofRat (1 / 2) * cPi) (CReal.ofRat (1 / 2) * cPi)
  rw [cr_half_add_half, (rt_cSin_cCos_half_pi hR).1, (rt_cSin_cCos_half_pi hR).2] at h
  exact ⟨by rw [h.1, CReal.mul_zero, CReal.zero_mul, CReal.add_zero],
         by rw [h.2, CReal.mul_zero, CReal.mul_one, CReal.zero_sub]⟩

public theorem rt_cCos_ne_one_of_pos_lt_two_pi (hR : RealRefSpec) {θ : CReal}
    (h0 : (0 : CReal) < θ) (h1 : θ < CReal.ofRat 2 * cPi) : cCos θ ≠ 1 := by
  intro heq
  let t := CReal.ofRat (1 / 2) * θ
  have h2t : cCos θ = 1 - CReal.ofRat 2 * (cSin t * cSin t) := by
    have h := (rt_cSin_cCos_add hR t t).2
    have hsq := rt_cSin_sq_add_cCos_sq hR t
    rw [cr_half_add_half] at h
    rw [h, show cCos t * cCos t = 1 - cSin t * cSin t by
      rw [← hsq, CReal.add_comm, cr_add_sub_cancel],
      CReal.sub_eq_add_neg, CReal.sub_eq_add_neg, CReal.add_assoc, ← CReal.neg_add, ← cr_two_mul,
      ← CReal.sub_eq_add_neg]
  rw [h2t] at heq
  have hsin0 : cSin t = 0 := by
    have h2sq0 : CReal.ofRat 2 * (cSin t * cSin t) = 0 := by
      have h := congrArg (1 - ·) heq
      rwa [CReal.sub_self, CReal.sub_eq_add_neg 1, cr_neg_sub, CReal.sub_eq_add_neg,
        show (1 : CReal) + (CReal.ofRat 2 * (cSin t * cSin t) + -1) =
          CReal.ofRat 2 * (cSin t * cSin t) + (1 + -1) by ac_rfl,
        CReal.add_neg_cancel, CReal.add_zero] at h
    exact (CReal.mul_eq_zero_iff.mp
      ((CReal.mul_eq_zero_iff.mp h2sq0).resolve_left cr_ofRat_two_pos.2.symm)).elim id id
  have ht0 : (0 : CReal) < t := cr_mul_pos cr_ofRat_half_pos h0
  have htpi : t < cPi := by
    have h := CReal.mul_lt_mul_of_pos_left h1 cr_ofRat_half_pos
    rwa [← CReal.mul_assoc, ← CReal.ofRat_mul, r_half_mul_two, CReal.ofRat_one, CReal.one_mul] at h
  rcases CReal.le_total t (CReal.ofRat (1 / 2) * cPi) with hle | hge
  · by_cases heq2 : t = CReal.ofRat (1 / 2) * cPi
    · rw [heq2, (rt_cSin_cCos_half_pi hR).1] at hsin0; exact CReal.one_ne_zero hsin0
    · have hp := (rt_cSin_cCos_pos_quad1 hR ht0 ⟨hle, heq2⟩).1; rw [hsin0] at hp; exact hp.2 rfl
  · by_cases heq2 : CReal.ofRat (1 / 2) * cPi = t
    · rw [← heq2, (rt_cSin_cCos_half_pi hR).1] at hsin0; exact CReal.one_ne_zero hsin0
    · let s := cPi - t
      have hs1 : s < CReal.ofRat (1 / 2) * cPi := by
        have h := cr_add_lt_add_left cPi
          (cr_neg_lt_neg (⟨hge, heq2⟩ : CReal.ofRat (1 / 2) * cPi < t))
        rwa [← CReal.sub_eq_add_neg, ← CReal.sub_eq_add_neg,
          show cPi - CReal.ofRat (1 / 2) * cPi = CReal.ofRat (1 / 2) * cPi by
            conv => lhs; arg 1; rw [← cr_half_add_half cPi]
            exact cr_add_sub_cancel _ _] at h
      have hsin_s : cSin s = cSin t := by
        have h := (rt_cSin_cCos_add hR cPi (-t)).1
        rwa [← CReal.sub_eq_add_neg, (rt_cSin_cCos_pi hR).1, (rt_cSin_cCos_pi hR).2,
          rt_cSin_neg hR, CReal.zero_mul, CReal.zero_add, CReal.neg_mul, CReal.one_mul,
          CReal.neg_neg] at h
      have hp := (rt_cSin_cCos_pos_quad1 hR (cr_sub_pos htpi) hs1).1
      rw [hsin_s, hsin0] at hp; exact hp.2 rfl

/-! ## 5. Remaining `cAtan` Identities (`zero`, `neg`, `bounds`, `add_inv`, `lip`, `double`) -/

public theorem rt_cAtan_zero (hR : RealRefSpec) : cAtan 0 = 0 := by
  rw [hR.cAtan_def_eq 0]
  change CReal.ofRat 4 * cAtanHalf (rtAtanHalve (rtAtanHalve 0)) = 0
  have hh0 : rtAtanHalve 0 = 0 := by
    unfold rtAtanHalve; rw [CReal.zero_mul, CReal.add_zero, rt_cSqrt_one, CReal.div_eq_mul_inv,
      CReal.zero_mul]
  rw [hh0, hh0, rt_cAtanHalf_zero hR, CReal.mul_zero]

public theorem rt_cAtan_neg (hR : RealRefSpec) (x : CReal) : cAtan (-x) = -cAtan x := by
  rw [hR.cAtan_def_eq (-x), hR.cAtan_def_eq x]
  change CReal.ofRat 4 * cAtanHalf (rtAtanHalve (rtAtanHalve (-x))) =
    -(CReal.ofRat 4 * cAtanHalf (rtAtanHalve (rtAtanHalve x)))
  rw [rt_atanHalve_neg, rt_atanHalve_neg]
  have h1 := rt_atanHalve_abs_le_one x
  have h2 := rt_atanHalve_unit_le_half h1.1 h1.2
  rw [rt_cAtanHalf_neg hR h2.1 h2.2, CReal.mul_neg]

public theorem rt_cAtan_nonneg (hR : RealRefSpec) {x : CReal} (hx : 0 ≤ x) : 0 ≤ cAtan x := by
  rw [hR.cAtan_def_eq x]
  have h1 := rt_atanHalve_abs_le_one x
  have h2 := rt_atanHalve_unit_le_half h1.1 h1.2
  have hn1 := (rt_atanHalve_nonneg_le_half x hx).1
  have hn2 := (rt_atanHalve_nonneg_le_half (rtAtanHalve x) hn1).1
  have h := (rt_cAtanHalf_nonneg_le_self hR hn2 h2.2).1
  exact CReal.mul_nonneg ((CReal.ofRat_le_iff 0 4).mpr (by decide)) h

public theorem rt_cAtan_le_self_nonneg (hR : RealRefSpec) {x : CReal} (hx : 0 ≤ x) :
    cAtan x ≤ x := by
  rw [hR.cAtan_def_eq x]
  have h1 := rt_atanHalve_abs_le_one x
  have h2 := rt_atanHalve_unit_le_half h1.1 h1.2
  have hn1 := rt_atanHalve_nonneg_le_half x hx
  have hn2 := rt_atanHalve_nonneg_le_half (rtAtanHalve x) hn1.1
  have h := (rt_cAtanHalf_nonneg_le_self hR hn2.1 h2.2).2
  have hq : rtAtanHalve (rtAtanHalve x) ≤ CReal.ofRat (1 / 4) * x := by
    have h1' := CReal.mul_le_mul_of_nonneg_left hn1.2 cr_ofRat_half_pos.1
    rw [← CReal.mul_assoc, ← CReal.ofRat_mul, r_half_sq] at h1'
    exact CReal.le_trans hn2.2 h1'
  have hm := CReal.mul_le_mul_of_nonneg_left (CReal.le_trans h hq)
    ((CReal.ofRat_le_iff 0 4).mpr (by decide))
  rw [← CReal.mul_assoc, ← CReal.ofRat_mul, Rat.mul_comm, r_qmul_n 1 4 4 1 rfl rfl,
    CReal.ofRat_one, CReal.one_mul] at hm; exact hm

public theorem rt_cAtan_bounds (hR : RealRefSpec) (x : CReal) :
    -(CReal.ofRat (1 / 2) * cPi) < cAtan x ∧ cAtan x < CReal.ofRat (1 / 2) * cPi := by
  have h1 := rt_atanHalve_abs_le_one x
  have h2 := rt_atanHalve_unit_le_half h1.1 h1.2
  have hhb := rt_cAtanHalf_bounds hR h2.1 h2.2
  have hpi := rt_cPi_bounds hR
  have h4nn : (0 : CReal) ≤ CReal.ofRat 4 := (CReal.ofRat_le_iff 0 4).mpr (by decide)
  have h2bnd : CReal.ofRat (-2) ≤ cAtan x ∧ cAtan x ≤ CReal.ofRat 2 := by
    rw [hR.cAtan_def_eq x]
    have hl := CReal.mul_le_mul_of_nonneg_left hhb.1 h4nn
    have hr := CReal.mul_le_mul_of_nonneg_left hhb.2 h4nn
    rw [← CReal.ofRat_mul, Rat.mul_neg, Rat.mul_comm, r_qmul_n 1 2 4 2 rfl rfl] at hl
    rw [← CReal.ofRat_mul, Rat.mul_comm, r_qmul_n 1 2 4 2 rfl rfl] at hr
    exact ⟨hl, hr⟩
  have h2_le_pi : CReal.ofRat 2 ≤ cPi :=
    CReal.le_trans ((CReal.ofRat_le_iff 2 3).mpr (r_nle 2 3 rfl)) hpi.1.1
  have hcos_pos : (0 : CReal) < cCos (cAtan x) := by
    rw [(rt_cSin_cCos_cAtan hR x).2]
    exact rt_creal_div_pos CReal.zero_lt_one (rt_cSqrt_pos (cr_one_add_sq_pos x))
  have hcos_nonpos_hi : ∀ t : CReal, CReal.ofRat (1 / 2) * cPi ≤ t → t ≤ cPi → cCos t ≤ 0 := by
    intro t ht1 ht2
    let s := t - CReal.ofRat (1 / 2) * cPi
    have hshift : cCos t = -cSin s := by
      have h := (rt_cSin_cCos_add hR s (CReal.ofRat (1 / 2) * cPi)).2
      have harg : s + CReal.ofRat (1 / 2) * cPi = t := cr_sub_add_cancel _ _
      rw [harg, (rt_cSin_cCos_half_pi hR).1, (rt_cSin_cCos_half_pi hR).2,
        CReal.mul_zero, CReal.mul_one, CReal.zero_sub] at h
      exact h
    rw [hshift]
    have hs_nn : 0 ≤ cSin s := by
      by_cases hs0 : s = 0
      · rw [hs0, rt_cSin_zero hR]; exact CReal.le_refl 0
      · by_cases hs1 : s = CReal.ofRat (1 / 2) * cPi
        · rw [hs1, (rt_cSin_cCos_half_pi hR).1]; exact CReal.zero_lt_one.1
        · have hs_le : s ≤ CReal.ofRat (1 / 2) * cPi := by
            have h := CReal.add_le_add_right (-(CReal.ofRat (1 / 2) * cPi)) ht2
            rwa [← CReal.sub_eq_add_neg, show cPi + -(CReal.ofRat (1 / 2) * cPi) =
              CReal.ofRat (1 / 2) * cPi by
                conv => lhs; arg 1; rw [← cr_half_add_half cPi]
                rw [← CReal.sub_eq_add_neg]; exact cr_add_sub_cancel _ _] at h
          exact (rt_cSin_cCos_pos_quad1 hR ⟨CReal.sub_nonneg_iff.mpr ht1, Ne.symm hs0⟩
            ⟨hs_le, hs1⟩).1.1
    have h := CReal.neg_le_neg hs_nn; rwa [CReal.neg_zero] at h
  have hlo : ∀ t : CReal, t ≤ cPi → (0 : CReal) < cCos t → t < CReal.ofRat (1 / 2) * cPi :=
    fun t htpi hcp => by
      rcases CReal.le_total t (CReal.ofRat (1 / 2) * cPi) with h | h
      · exact ⟨h, fun heq => cr_not_lt_of_le (hcos_nonpos_hi t (heq ▸ CReal.le_refl _) htpi) hcp⟩
      · exact False.elim (cr_not_lt_of_le (hcos_nonpos_hi t h htpi) hcp)
  have hneg2 : -cAtan x ≤ cPi := by
    have h := CReal.neg_le_neg h2bnd.1; rw [CReal.ofRat_neg, CReal.neg_neg] at h
    exact CReal.le_trans h h2_le_pi
  exact ⟨by have h := cr_neg_lt_neg (hlo (-cAtan x) hneg2 (by rwa [rt_cCos_neg hR]))
            rwa [CReal.neg_neg] at h,
         hlo (cAtan x) (CReal.le_trans h2bnd.2 h2_le_pi) hcos_pos⟩

public theorem rt_cAtan_le_half_pi (hR : RealRefSpec) (x : CReal) :
    cAtan x ≤ CReal.ofRat (1 / 2) * cPi := (rt_cAtan_bounds hR x).2.1

public theorem rt_cAtan_one (hR : RealRefSpec) : cAtan 1 = CReal.ofRat (1 / 4) * cPi := by
  have hb := rt_cAtan_bounds hR 1; have hpi := rt_cPi_pos hR
  have hq_pos := cr_mul_pos ((CReal.ofRat_lt_iff 0 (1 / 4)).mpr (r_qpos 1 4 rfl rfl)) hpi
  have hq_lt : CReal.ofRat (1 / 4) * cPi < CReal.ofRat (1 / 2) * cPi :=
    CReal.mul_lt_mul_of_pos_right
      ((CReal.ofRat_lt_iff (1 / 4) (1 / 2)).mpr (r_qlt 1 4 1 2 rfl rfl rfl)) hpi
  have hs1 := (rt_cSin_cCos_cAtan hR 1).1
  rw [show (1 : CReal) + 1 * 1 = CReal.ofRat 2 by
    rw [CReal.mul_one, ← CReal.ofRat_one, ← CReal.ofRat_add, r_nadd 1 1 2 rfl]] at hs1
  have hq_sin : cSin (CReal.ofRat (1 / 4) * cPi) = 1 / cSqrt (CReal.ofRat 2) := by
    have h := rt_cSin_cCos_add hR (CReal.ofRat (1 / 4) * cPi) (CReal.ofRat (1 / 4) * cPi)
    rw [show CReal.ofRat (1 / 4) * cPi + CReal.ofRat (1 / 4) * cPi = CReal.ofRat (1 / 2) * cPi by
      rw [← CReal.add_mul, ← CReal.ofRat_add, r_qadd 1 4 1 4 1 2 rfl rfl rfl rfl],
      (rt_cSin_cCos_half_pi hR).1, (rt_cSin_cCos_half_pi hR).2] at h
    have hpos := rt_cSin_cCos_pos_quad1 hR hq_pos hq_lt
    have hsc_eq := CReal.eq_of_sq_eq hpos.1.1 hpos.2.1 (CReal.sub_eq_zero_iff.mp h.2.symm).symm
    have hsq : cSin (CReal.ofRat (1 / 4) * cPi) * cSin (CReal.ofRat (1 / 4) * cPi) =
        CReal.ofRat (1 / 2) := by
      have h1 := h.1; rw [← hsc_eq, ← cr_two_mul] at h1
      have hm := congrArg (CReal.ofRat (1 / 2) * ·) h1.symm
      rwa [← CReal.mul_assoc, ← CReal.ofRat_mul, r_half_mul_two, CReal.ofRat_one, CReal.one_mul,
        CReal.mul_one] at hm
    apply CReal.eq_of_sq_eq hpos.1.1
      (rt_creal_div_pos CReal.zero_lt_one (rt_cSqrt_pos cr_ofRat_two_pos)).1
    have hne := (rt_cSqrt_pos cr_ofRat_two_pos).2.symm
    have h12 : (1 : CReal) / CReal.ofRat 2 = CReal.ofRat (1 / 2) := by
      rw [CReal.ofRat_div, CReal.ofRat_one]
    rw [hsq, ← h12, CReal.div_eq_mul_inv, CReal.div_eq_mul_inv, CReal.one_mul, CReal.one_mul,
      cr_inv_mul_inv hne hne, cSqrt_mul_self cr_ofRat_two_pos.1]
  exact rt_cSin_inj_half_pi hR hb.1.1 hb.2.1
    (cr_neg_le_of_nonneg hq_pos.1 (CReal.mul_nonneg cr_ofRat_half_pos.1 hpi.1)) hq_lt.1
    (by rw [hs1, hq_sin])

public theorem rt_cAtan_add_inv (hR : RealRefSpec) {u : CReal} (hu : (0 : CReal) < u) :
    cAtan u + cAtan (1 / u) = CReal.ofRat (1 / 2) * cPi := by
  have hb1 := rt_cAtan_bounds hR u; have hb2 := rt_cAtan_bounds hR (1 / u)
  have h1 := rt_cSin_cCos_cAtan hR u; have h2 := rt_cSin_cCos_cAtan hR (1 / u)
  have hsin_eq : cSin (cAtan (1 / u)) = cSin (CReal.ofRat (1 / 2) * cPi - cAtan u) := by
    rw [h2.1, (rt_cSin_cCos_sub_from_half_pi hR (cAtan u)).1, h1.2]
    have hsq : u * cSqrt (1 + (1 / u) * (1 / u)) = cSqrt (1 + u * u) := by
      apply CReal.eq_of_sq_eq (CReal.mul_nonneg hu.1 (cSqrt_nonneg _)) (cSqrt_nonneg _)
      rw [show u * cSqrt (1 + (1 / u) * (1 / u)) * (u * cSqrt (1 + (1 / u) * (1 / u))) =
            (u * u) * (cSqrt (1 + (1 / u) * (1 / u)) * cSqrt (1 + (1 / u) * (1 / u))) by ac_rfl,
        cSqrt_mul_self (cr_one_add_sq_pos (1 / u)).1, cSqrt_mul_self (cr_one_add_sq_pos u).1,
        CReal.mul_add, CReal.mul_one, CReal.div_eq_mul_inv, CReal.one_mul,
        show u * u * (u⁻¹ * u⁻¹) = (u * u⁻¹) * (u * u⁻¹) by ac_rfl,
        CReal.mul_inv_cancel hu.2.symm, CReal.mul_one, CReal.add_comm]
    conv => lhs; rw [CReal.div_eq_mul_inv]; arg 1; rw [CReal.div_eq_mul_inv, CReal.one_mul]
    conv => rhs; rw [CReal.div_eq_mul_inv, CReal.one_mul]
    rw [← hsq, cr_inv_mul_inv hu.2.symm (rt_cSqrt_pos (cr_one_add_sq_pos _)).2.symm]
  have hhi : CReal.ofRat (1 / 2) * cPi - cAtan u ≤ CReal.ofRat (1 / 2) * cPi := by
    have h := CReal.add_le_add_left (CReal.ofRat (1 / 2) * cPi)
      (by have h' := CReal.neg_le_neg (rt_cAtan_nonneg hR hu.1); rwa [CReal.neg_zero] at h')
    rwa [CReal.add_zero, ← CReal.sub_eq_add_neg] at h
  have heq := rt_cSin_inj_half_pi hR hb2.1.1 hb2.2.1
    (CReal.le_trans (cr_neg_le_of_nonneg (CReal.le_refl 0)
      (CReal.mul_nonneg cr_ofRat_half_pos.1 (rt_cPi_pos hR).1)) (CReal.sub_nonneg_iff.mpr hb1.2.1))
    hhi hsin_eq
  rw [heq, CReal.add_comm, cr_sub_add_cancel]

public theorem rt_cAtan_sub_nonneg (hR : RealRefSpec) {x y : CReal}
    (hy : 0 ≤ y) (hyx : y ≤ x) :
    cAtan x - cAtan y = cAtan ((x - y) / (1 + x * y)) := by
  have hx := CReal.le_trans hy hyx
  have hb_x := rt_cAtan_bounds hR x; have hb_y := rt_cAtan_bounds hR y
  have hden_pos : (0 : CReal) < 1 + x * y :=
    cr_lt_of_lt_of_le CReal.zero_lt_one (cr_self_le_add (CReal.mul_nonneg hx hy))
  let q : CReal := (x - y) / (1 + x * y); have hb_q := rt_cAtan_bounds hR q
  have hsin_diff : cSin (cAtan x - cAtan y) = cSin (cAtan q) := by
    have hadd := (rt_cSin_cCos_add hR (cAtan x) (-cAtan y)).1
    rw [← CReal.sub_eq_add_neg, rt_cSin_neg hR, rt_cCos_neg hR] at hadd
    rw [hadd, (rt_cSin_cCos_cAtan hR x).1, (rt_cSin_cCos_cAtan hR x).2,
      (rt_cSin_cCos_cAtan hR y).1, (rt_cSin_cCos_cAtan hR y).2, (rt_cSin_cCos_cAtan hR q).1]
    have hne4 := hden_pos.2.symm
    have hrt_eq : (1 + x * y) * cSqrt (1 + q * q) = cSqrt (1 + x * x) * cSqrt (1 + y * y) := by
      apply CReal.eq_of_sq_eq (CReal.mul_nonneg hden_pos.1 (cSqrt_nonneg _))
        (CReal.mul_nonneg (cSqrt_nonneg _) (cSqrt_nonneg _))
      have hL : ((1 + x * y) * cSqrt (1 + q * q)) * ((1 + x * y) * cSqrt (1 + q * q)) =
          (1 + x * y) * (1 + x * y) + (x - y) * (x - y) := by
        rw [show (1 + x * y) * cSqrt (1 + q * q) * ((1 + x * y) * cSqrt (1 + q * q)) =
              (1 + x * y) * (1 + x * y) * (cSqrt (1 + q * q) * cSqrt (1 + q * q)) by ac_rfl,
          cSqrt_mul_self (cr_one_add_sq_pos q).1, CReal.mul_add, CReal.mul_one]
        congr 1; dsimp only [q]; rw [CReal.div_eq_mul_inv,
          show (1 + x * y) * (1 + x * y) * ((x - y) * (1 + x * y)⁻¹ * ((x - y) * (1 + x * y)⁻¹)) =
            (x - y) * (x - y) * ((1 + x * y) * (1 + x * y)⁻¹) * ((1 + x * y) * (1 + x * y)⁻¹)
            by ac_rfl, CReal.mul_inv_cancel hne4, CReal.mul_one, CReal.mul_one]
      rw [hL, show cSqrt (1 + x * x) * cSqrt (1 + y * y) * (cSqrt (1 + x * x) * cSqrt (1 + y * y)) =
            (cSqrt (1 + x * x) * cSqrt (1 + x * x)) * (cSqrt (1 + y * y) * cSqrt (1 + y * y)) by
              ac_rfl,
        cSqrt_mul_self (cr_one_add_sq_pos x).1, cSqrt_mul_self (cr_one_add_sq_pos y).1,
        CReal.add_mul, CReal.mul_add, CReal.mul_add, CReal.one_mul, CReal.mul_one, CReal.sub_mul,
        CReal.mul_sub, CReal.mul_sub, CReal.add_mul 1 (x * x), CReal.one_mul,
        CReal.mul_add (x * x), CReal.mul_one]
      simp only [CReal.sub_eq_add_neg, CReal.neg_add, CReal.neg_neg]
      rw [show 1 + x * y + (x * y + x * y * (x * y)) + (x * x + -(x * y) + (-(y * x) + y * y)) =
            1 + y * y + (x * x + x * x * (y * y)) + (x * y + -(x * y)) + (x * y + -(x * y)) by
              rw [CReal.mul_comm y x, show x * y * (x * y) = x * x * (y * y) by ac_rfl]; ac_rfl,
        CReal.add_neg_cancel, CReal.add_zero, CReal.add_zero, CReal.one_mul]
    have hne1 := (rt_cSqrt_pos (cr_one_add_sq_pos x)).2.symm
    have hne2 := (rt_cSqrt_pos (cr_one_add_sq_pos y)).2.symm
    have hne3 := (rt_cSqrt_pos (cr_one_add_sq_pos q)).2.symm
    apply cr_mul_cancel_right (fun h0 => (CReal.mul_eq_zero_iff.mp h0).elim hne1 hne2)
    rw [← hrt_eq, CReal.div_eq_mul_inv q,
      show q * (cSqrt (1 + q * q))⁻¹ * ((1 + x * y) * cSqrt (1 + q * q)) =
        q * (1 + x * y) * ((cSqrt (1 + q * q))⁻¹ * cSqrt (1 + q * q)) by ac_rfl,
      CReal.inv_mul_cancel hne3, CReal.mul_one,
      show q * (1 + x * y) = x - y by
        dsimp only [q]; rw [CReal.div_eq_mul_inv, CReal.mul_assoc, CReal.inv_mul_cancel hne4,
          CReal.mul_one],
      hrt_eq, CReal.add_mul, CReal.div_eq_mul_inv x, CReal.div_eq_mul_inv 1, CReal.div_eq_mul_inv 1,
      CReal.div_eq_mul_inv y, CReal.one_mul, CReal.one_mul, CReal.mul_neg, CReal.neg_mul,
      show x * (cSqrt (1 + x * x))⁻¹ * (cSqrt (1 + y * y))⁻¹ *
          (cSqrt (1 + x * x) * cSqrt (1 + y * y)) =
        x * ((cSqrt (1 + x * x))⁻¹ * cSqrt (1 + x * x)) *
          ((cSqrt (1 + y * y))⁻¹ * cSqrt (1 + y * y)) by ac_rfl,
      show (cSqrt (1 + x * x))⁻¹ * (y * (cSqrt (1 + y * y))⁻¹) *
          (cSqrt (1 + x * x) * cSqrt (1 + y * y)) =
        y * ((cSqrt (1 + x * x))⁻¹ * cSqrt (1 + x * x)) *
          ((cSqrt (1 + y * y))⁻¹ * cSqrt (1 + y * y)) by ac_rfl,
      CReal.inv_mul_cancel hne1, CReal.inv_mul_cancel hne2, CReal.mul_one, CReal.mul_one,
      CReal.mul_one, CReal.mul_one, ← CReal.sub_eq_add_neg]
  exact rt_cSin_inj_half_pi hR
    (by have h := cr_sub_le_sub (rt_cAtan_nonneg hR hx) hb_y.2.1; rwa [CReal.zero_sub] at h)
    (by have h := cr_sub_le_sub hb_x.2.1 (rt_cAtan_nonneg hR hy); rwa [CReal.sub_zero] at h)
    hb_q.1.1 hb_q.2.1 hsin_diff

public theorem rt_cAtan_lipschitz (hR : RealRefSpec) {x y : CReal} {r : Rat} (hr : 0 ≤ r)
    (hxy : CReal.ofRat (-r) ≤ x - y ∧ x - y ≤ CReal.ofRat r) :
    CReal.ofRat (-r) ≤ cAtan x - cAtan y ∧ cAtan x - cAtan y ≤ CReal.ofRat r := by
  have hord_nn : ∀ a b : CReal, 0 ≤ a → a ≤ b →
      0 ≤ cAtan b - cAtan a ∧ cAtan b - cAtan a ≤ b - a := by
    intro a b ha hab
    rw [rt_cAtan_sub_nonneg hR ha hab]
    have hden : 1 ≤ 1 + b * a := cr_self_le_add (CReal.mul_nonneg (CReal.le_trans ha hab) ha)
    have hinv := cr_inv_le_one hden
    have hq_nn : 0 ≤ (b - a) / (1 + b * a) := by
      rw [CReal.div_eq_mul_inv]; exact CReal.mul_nonneg (CReal.sub_nonneg_iff.mpr hab) hinv.1
    have hq_le : (b - a) / (1 + b * a) ≤ b - a := by
      rw [CReal.div_eq_mul_inv]
      have h := CReal.mul_le_mul_of_nonneg_left hinv.2 (CReal.sub_nonneg_iff.mpr hab)
      rwa [CReal.mul_one] at h
    exact ⟨rt_cAtan_nonneg hR hq_nn, CReal.le_trans (rt_cAtan_le_self_nonneg hR hq_nn) hq_le⟩
  have hord : ∀ a b : CReal, a ≤ b → 0 ≤ cAtan b - cAtan a ∧ cAtan b - cAtan a ≤ b - a := by
    intro a b hab
    rcases CReal.le_total 0 a with ha | ha
    · exact hord_nn a b ha hab
    · rcases CReal.le_total 0 b with hb | hb
      · have h2 := rt_cAtan_nonneg hR (cr_neg_nonneg ha)
        have h4 := rt_cAtan_le_self_nonneg hR (cr_neg_nonneg ha)
        rw [rt_cAtan_neg hR] at h2 h4; rw [CReal.sub_eq_add_neg, CReal.sub_eq_add_neg]
        exact ⟨CReal.add_nonneg (rt_cAtan_nonneg hR hb) h2,
               cr_add_le (rt_cAtan_le_self_nonneg hR hb) h4⟩
      · have h := hord_nn (-b) (-a) (cr_neg_nonneg hb) (CReal.neg_le_neg hab)
        rwa [rt_cAtan_neg hR, rt_cAtan_neg hR,
          show -cAtan a - -cAtan b = cAtan b - cAtan a by
            rw [CReal.sub_eq_add_neg, CReal.neg_neg, CReal.add_comm, ← CReal.sub_eq_add_neg],
          show -a - -b = b - a by
            rw [CReal.sub_eq_add_neg, CReal.neg_neg, CReal.add_comm, ← CReal.sub_eq_add_neg]] at h
  have hr0 : (0 : CReal) ≤ CReal.ofRat r := (CReal.ofRat_le_iff 0 r).mpr hr
  rcases CReal.le_total y x with hle | hge
  · have h := hord y x hle
    exact ⟨by rw [CReal.ofRat_neg]; exact cr_neg_le_of_nonneg h.1 hr0, CReal.le_trans h.2 hxy.2⟩
  · have h := hord x y hge
    have hyx : y - x ≤ CReal.ofRat r := by
      have h' := CReal.neg_le_neg hxy.1; rwa [CReal.ofRat_neg, CReal.neg_neg, cr_neg_sub] at h'
    have h1 := CReal.neg_le_neg (CReal.le_trans h.2 hyx)
    rw [← CReal.ofRat_neg, cr_neg_sub] at h1
    have h2 := CReal.neg_le_neg h.1; rw [CReal.neg_zero, cr_neg_sub] at h2
    exact ⟨h1, CReal.le_trans h2 hr0⟩

public theorem rt_cAtan_strictMono (hR : RealRefSpec) {a b : CReal} (hab : a < b) :
    cAtan a < cAtan b := by
  have hb_a := rt_cAtan_bounds hR a; have hb_b := rt_cAtan_bounds hR b
  have hs_lt : cSin (cAtan a) < cSin (cAtan b) := by
    rw [(rt_cSin_cCos_cAtan hR a).1, (rt_cSin_cCos_cAtan hR b).1]
    have hsa := rt_cSqrt_pos (cr_one_add_sq_pos a)
    have hsb := rt_cSqrt_pos (cr_one_add_sq_pos b)
    have hsqa : cSqrt (1 + a * a) * cSqrt (1 + a * a) = 1 + a * a :=
      cSqrt_mul_self (cr_one_add_sq_pos a).1
    have hsqb : cSqrt (1 + b * b) * cSqrt (1 + b * b) = 1 + b * b :=
      cSqrt_mul_self (cr_one_add_sq_pos b).1
    have hdiff : b / cSqrt (1 + b * b) - a / cSqrt (1 + a * a) =
        (b * cSqrt (1 + a * a) - a * cSqrt (1 + b * b)) /
          (cSqrt (1 + a * a) * cSqrt (1 + b * b)) := by
      have hne1 : cSqrt (1 + a * a) ≠ 0 := hsa.2.symm
      have hne2 : cSqrt (1 + b * b) ≠ 0 := hsb.2.symm
      have hne12 : cSqrt (1 + a * a) * cSqrt (1 + b * b) ≠ 0 := fun h0 =>
        (CReal.mul_eq_zero_iff.mp h0).elim hne1 hne2
      have hm : (b / cSqrt (1 + b * b) - a / cSqrt (1 + a * a)) *
          (cSqrt (1 + a * a) * cSqrt (1 + b * b)) =
          b * cSqrt (1 + a * a) - a * cSqrt (1 + b * b) := by
        rw [CReal.sub_mul, CReal.div_eq_mul_inv, CReal.div_eq_mul_inv,
          show b * (cSqrt (1 + b * b))⁻¹ * (cSqrt (1 + a * a) * cSqrt (1 + b * b)) =
            b * cSqrt (1 + a * a) * ((cSqrt (1 + b * b))⁻¹ * cSqrt (1 + b * b)) by ac_rfl,
          show a * (cSqrt (1 + a * a))⁻¹ * (cSqrt (1 + a * a) * cSqrt (1 + b * b)) =
            a * cSqrt (1 + b * b) * ((cSqrt (1 + a * a))⁻¹ * cSqrt (1 + a * a)) by ac_rfl,
          CReal.inv_mul_cancel hne2, CReal.inv_mul_cancel hne1, CReal.mul_one, CReal.mul_one]
      have h := congrArg (· * (cSqrt (1 + a * a) * cSqrt (1 + b * b))⁻¹) hm
      rwa [CReal.mul_assoc, CReal.mul_inv_cancel hne12, CReal.mul_one, ← CReal.div_eq_mul_inv] at h
    have hsq_diff : (b * cSqrt (1 + a * a)) * (b * cSqrt (1 + a * a)) -
        (a * cSqrt (1 + b * b)) * (a * cSqrt (1 + b * b)) = (b - a) * (b + a) := by
      rw [show b * cSqrt (1 + a * a) * (b * cSqrt (1 + a * a)) =
            b * b * (cSqrt (1 + a * a) * cSqrt (1 + a * a)) by ac_rfl,
          show a * cSqrt (1 + b * b) * (a * cSqrt (1 + b * b)) =
            a * a * (cSqrt (1 + b * b) * cSqrt (1 + b * b)) by ac_rfl,
          hsqa, hsqb, CReal.mul_add, CReal.mul_add, CReal.mul_one, CReal.mul_one, cr_sq_diff,
          CReal.sub_eq_add_neg, CReal.sub_eq_add_neg, CReal.neg_add,
          show b * b + b * b * (a * a) + (-(a * a) + -(a * a * (b * b))) =
            b * b + -(a * a) + (b * b * (a * a) + -(b * b * (a * a))) by
              rw [CReal.mul_comm (a * a) (b * b)]; ac_rfl,
          CReal.add_neg_cancel, CReal.add_zero]
    have hnum_pos : (0 : CReal) < b * cSqrt (1 + a * a) - a * cSqrt (1 + b * b) := by
      have hpos_of_sq : ∀ {u v : CReal}, 0 ≤ u → 0 ≤ v → v * v < u * u → (0 : CReal) < u - v :=
        fun {u v} hu hv hlt => by
          rcases CReal.le_total u v with hle | hge
          · exact False.elim (cr_not_lt_of_le (CReal.le_trans
              (CReal.mul_le_mul_of_nonneg_left hle hu)
              (CReal.mul_le_mul_of_nonneg_right hle hv)) hlt)
          · exact cr_sub_pos ⟨hge, fun heq => by rw [heq] at hlt; exact hlt.2 rfl⟩
      rcases CReal.le_total 0 a with ha | ha
      · have hb_pos := cr_lt_of_le_of_lt ha hab
        exact hpos_of_sq (CReal.mul_nonneg hb_pos.1 hsa.1) (CReal.mul_nonneg ha hsb.1)
          (cr_lt_of_sub_pos (hsq_diff.symm ▸ cr_mul_pos (cr_sub_pos hab)
            (cr_lt_of_lt_of_le hb_pos (cr_self_le_add ha))))
      · rcases CReal.le_total 0 b with hb | hb
        · by_cases ha0 : a = 0
          · subst ha0; rw [CReal.zero_mul (cSqrt _), CReal.sub_zero]; exact cr_mul_pos hab hsa
          · have hna_pos : (0 : CReal) < -a := ⟨cr_neg_nonneg ha, fun h0 => ha0 (by
              have h := congrArg Neg.neg h0.symm; rwa [CReal.neg_neg, CReal.neg_zero] at h)⟩
            rw [CReal.sub_eq_add_neg, ← CReal.neg_mul, CReal.add_comm]
            exact cr_lt_of_lt_of_le (cr_mul_pos hna_pos hsb)
              (cr_self_le_add (CReal.mul_nonneg hb hsa.1))
        · have hna_pos : (0 : CReal) < -a := by
            have h := cr_neg_lt_neg (cr_lt_of_lt_of_le hab hb); rwa [CReal.neg_zero] at h
          have hba : (0 : CReal) < (b - a) * (-(b + a)) :=
            cr_mul_pos (cr_sub_pos hab) (by
              rw [CReal.neg_add, CReal.add_comm]
              exact cr_lt_of_lt_of_le hna_pos (cr_self_le_add (cr_neg_nonneg hb)))
          rw [CReal.mul_neg, ← hsq_diff, cr_neg_sub] at hba
          have h := hpos_of_sq (u := -(a * cSqrt (1 + b * b))) (v := -(b * cSqrt (1 + a * a)))
            (by rw [← CReal.neg_mul]; exact CReal.mul_nonneg hna_pos.1 hsb.1)
            (by rw [← CReal.neg_mul]; exact CReal.mul_nonneg (cr_neg_nonneg hb) hsa.1)
            (by rw [CReal.neg_mul, CReal.mul_neg, CReal.neg_neg, CReal.neg_mul, CReal.mul_neg,
                  CReal.neg_neg]; exact cr_lt_of_sub_pos hba)
          rwa [CReal.sub_eq_add_neg, CReal.neg_neg, CReal.add_comm, ← CReal.sub_eq_add_neg] at h
    exact cr_lt_of_sub_pos (hdiff.symm ▸ rt_creal_div_pos hnum_pos (cr_mul_pos hsa hsb))
  rcases CReal.le_total (cAtan a) (cAtan b) with hle | hge
  · refine ⟨hle, fun heq => by rw [heq] at hs_lt; exact hs_lt.2 rfl⟩
  · exfalso
    by_cases heq : cAtan b = cAtan a
    · rw [heq] at hs_lt; exact hs_lt.2 rfl
    · exact cr_not_lt_of_le hs_lt.1 (rt_cSin_strictMono_half_pi hR hb_b.1.1 ⟨hge, heq⟩ hb_a.2.1)

private theorem rt_atan_double_sq_ident {a : CReal} (hne : 1 - a * a ≠ 0) :
    let q := CReal.ofRat 2 * a / (1 - a * a)
    ((1 - a * a) * cSqrt (1 + q * q)) * ((1 - a * a) * cSqrt (1 + q * q)) =
      (1 + a * a) * (1 + a * a) := by
  intro q
  have hsq : cSqrt (1 + q * q) * cSqrt (1 + q * q) = 1 + q * q :=
    cSqrt_mul_self (cr_one_add_sq_pos q).1
  rw [show (1 - a * a) * cSqrt (1 + q * q) * ((1 - a * a) * cSqrt (1 + q * q)) =
        (1 - a * a) * (1 - a * a) * (cSqrt (1 + q * q) * cSqrt (1 + q * q)) by ac_rfl,
      hsq, CReal.mul_add, CReal.mul_one]
  have hq2 : (1 - a * a) * (1 - a * a) * (q * q) = CReal.ofRat 4 * (a * a) := by
    dsimp only [q]; rw [CReal.div_eq_mul_inv,
      show (1 - a * a) * (1 - a * a) *
          (CReal.ofRat 2 * a * (1 - a * a)⁻¹ * (CReal.ofRat 2 * a * (1 - a * a)⁻¹)) =
        (CReal.ofRat 2 * CReal.ofRat 2) * (a * a) *
          ((1 - a * a) * (1 - a * a)⁻¹) * ((1 - a * a) * (1 - a * a)⁻¹) by ac_rfl,
      CReal.mul_inv_cancel hne, CReal.mul_one, CReal.mul_one, ← CReal.ofRat_mul, r_nmul 2 2 4 rfl]
  rw [hq2, CReal.sub_mul, CReal.mul_sub, CReal.mul_sub, CReal.one_mul, CReal.mul_one,
    CReal.add_mul, CReal.mul_add, CReal.mul_add, CReal.one_mul, CReal.mul_one, CReal.mul_one,
    show CReal.ofRat 4 * (a * a) = a * a + a * a + a * a + a * a by
      rw [← r_nadd 2 2 4 rfl, CReal.ofRat_add, CReal.add_mul, cr_two_mul]; ac_rfl,
    CReal.sub_eq_add_neg, CReal.sub_eq_add_neg, CReal.sub_eq_add_neg, CReal.neg_add, CReal.neg_neg,
    show 1 + -(a * a) + (-(a * a) + a * a * (a * a)) + (a * a + a * a + a * a + a * a) =
      1 + a * a + (a * a + a * a * (a * a)) + (a * a + -(a * a)) + (a * a + -(a * a)) by ac_rfl,
    CReal.add_neg_cancel, CReal.add_zero, CReal.add_zero]

private theorem rt_atan_double_sin_eq {a : CReal} (hne : 1 - a * a ≠ 0) (s : CReal)
    (hs : s * s = 1) (hrt : s * (1 - a * a) * cSqrt (1 + (CReal.ofRat 2 * a / (1 - a * a)) *
      (CReal.ofRat 2 * a / (1 - a * a))) = 1 + a * a) :
    (CReal.ofRat 2 * a / (1 - a * a)) /
      cSqrt (1 + (CReal.ofRat 2 * a / (1 - a * a)) * (CReal.ofRat 2 * a / (1 - a * a))) =
    s * (a / cSqrt (1 + a * a) * (1 / cSqrt (1 + a * a)) +
      1 / cSqrt (1 + a * a) * (a / cSqrt (1 + a * a))) := by
  let q := CReal.ofRat 2 * a / (1 - a * a)
  have hsqa : cSqrt (1 + a * a) * cSqrt (1 + a * a) = 1 + a * a :=
    cSqrt_mul_self (cr_one_add_sq_pos a).1
  have hne1 : cSqrt (1 + a * a) ≠ 0 := (rt_cSqrt_pos (cr_one_add_sq_pos a)).2.symm
  have hne2 : cSqrt (1 + q * q) ≠ 0 := (rt_cSqrt_pos (cr_one_add_sq_pos q)).2.symm
  have hne4 : 1 + a * a ≠ 0 := (cr_one_add_sq_pos a).2.symm
  have hR : s * (a / cSqrt (1 + a * a) * (1 / cSqrt (1 + a * a)) +
      1 / cSqrt (1 + a * a) * (a / cSqrt (1 + a * a))) = s * (CReal.ofRat 2 * a) / (1 + a * a) := by
    have hinv2 : (cSqrt (1 + a * a))⁻¹ * (cSqrt (1 + a * a))⁻¹ = (1 + a * a)⁻¹ := by
      rw [cr_inv_mul_inv hne1 hne1, hsqa]
    rw [CReal.div_eq_mul_inv, CReal.div_eq_mul_inv, CReal.div_eq_mul_inv, CReal.one_mul,
      show a * (cSqrt (1 + a * a))⁻¹ * (cSqrt (1 + a * a))⁻¹ =
        a * ((cSqrt (1 + a * a))⁻¹ * (cSqrt (1 + a * a))⁻¹) by ac_rfl,
      show (cSqrt (1 + a * a))⁻¹ * (a * (cSqrt (1 + a * a))⁻¹) =
        a * ((cSqrt (1 + a * a))⁻¹ * (cSqrt (1 + a * a))⁻¹) by ac_rfl,
      ← cr_two_mul, hinv2]; ac_rfl
  rw [hR]
  have _ := hs
  apply cr_mul_cancel_right hne4
  rw [CReal.div_eq_mul_inv (s * _), CReal.mul_assoc _ (1 + a * a)⁻¹, CReal.inv_mul_cancel hne4,
    CReal.mul_one, ← hrt, CReal.div_eq_mul_inv q,
    show q * (cSqrt (1 + q * q))⁻¹ * (s * (1 - a * a) * cSqrt (1 + q * q)) =
      s * (q * (1 - a * a)) * ((cSqrt (1 + q * q))⁻¹ * cSqrt (1 + q * q)) by ac_rfl,
    CReal.inv_mul_cancel hne2, CReal.mul_one,
    show q * (1 - a * a) = CReal.ofRat 2 * a by
      dsimp only [q]; rw [CReal.div_eq_mul_inv, CReal.mul_assoc, CReal.inv_mul_cancel hne,
        CReal.mul_one]]

public theorem rt_cAtan_double_lt1 (hR : RealRefSpec) {a : CReal}
    (ha1 : -(1 : CReal) < a) (ha2 : a < 1) :
    cAtan (CReal.ofRat 2 * a / (1 - a * a)) = CReal.ofRat 2 * cAtan a := by
  have h1pa : (0 : CReal) < 1 + a := by
    have h := cr_add_lt_add_left (1 : CReal) ha1; rwa [CReal.add_neg_cancel] at h
  have h1ma2 : (0 : CReal) < 1 - a * a := by
    have h := cr_mul_pos h1pa (cr_sub_pos ha2)
    rwa [CReal.mul_comm, cr_sq_diff, CReal.one_mul] at h
  have hb_l := rt_cAtan_bounds hR (CReal.ofRat 2 * a / (1 - a * a))
  have ha_hi : cAtan a < CReal.ofRat (1 / 4) * cPi := by
    rw [← rt_cAtan_one hR]; exact rt_cAtan_strictMono hR ha2
  have ha_lo : -(CReal.ofRat (1 / 4) * cPi) < cAtan a := by
    have h := rt_cAtan_strictMono hR ha1; rwa [rt_cAtan_neg hR, rt_cAtan_one hR] at h
  have hsin_eq : cSin (cAtan (CReal.ofRat 2 * a / (1 - a * a))) =
      cSin (CReal.ofRat 2 * cAtan a) := by
    have h2 := (rt_cSin_cCos_add hR (cAtan a) (cAtan a)).1
    rw [← cr_two_mul, (rt_cSin_cCos_cAtan hR a).1, (rt_cSin_cCos_cAtan hR a).2] at h2
    rw [(rt_cSin_cCos_cAtan hR _).1, h2]
    have hrt : (1 - a * a) * cSqrt (1 + (CReal.ofRat 2 * a / (1 - a * a)) *
        (CReal.ofRat 2 * a / (1 - a * a))) = 1 + a * a :=
      CReal.eq_of_sq_eq (CReal.mul_nonneg h1ma2.1 (cSqrt_nonneg _)) (cr_one_add_sq_pos a).1
        (rt_atan_double_sq_ident h1ma2.2.symm)
    have h := rt_atan_double_sin_eq h1ma2.2.symm 1 (CReal.one_mul 1) (by rwa [CReal.one_mul])
    rwa [CReal.one_mul] at h
  have hlo : -(CReal.ofRat (1 / 2) * cPi) ≤ CReal.ofRat 2 * cAtan a := by
    have h := CReal.mul_le_mul_of_nonneg_left ha_lo.1 cr_ofRat_two_pos.1
    rwa [CReal.mul_neg, ← CReal.mul_assoc, ← CReal.ofRat_mul, r_nmul_q 2 1 4 1 2 rfl rfl rfl] at h
  have hhi : CReal.ofRat 2 * cAtan a ≤ CReal.ofRat (1 / 2) * cPi := by
    have h := CReal.mul_le_mul_of_nonneg_left ha_hi.1 cr_ofRat_two_pos.1
    rwa [← CReal.mul_assoc, ← CReal.ofRat_mul, r_nmul_q 2 1 4 1 2 rfl rfl rfl] at h
  exact rt_cSin_inj_half_pi hR hb_l.1.1 hb_l.2.1 hlo hhi hsin_eq

public theorem rt_cAtan_double_gt1 (hR : RealRefSpec) {a : CReal} (ha : 1 < a) :
    cAtan (CReal.ofRat 2 * a / (1 - a * a)) + cPi = CReal.ofRat 2 * cAtan a := by
  have ha2m1 : (0 : CReal) < a * a - 1 := by
    have h := cr_mul_pos (cr_sub_pos ha) (cr_lt_of_lt_of_le (cr_lt_trans CReal.zero_lt_one ha)
      (cr_self_le_add CReal.zero_lt_one.1))
    rwa [cr_sq_diff, CReal.one_mul] at h
  have h1ma2_ne : 1 - a * a ≠ 0 := fun h0 =>
    ha2m1.2 (by rw [← cr_neg_sub (1 : CReal), h0, CReal.neg_zero])
  have hb_l := rt_cAtan_bounds hR (CReal.ofRat 2 * a / (1 - a * a))
  have hb_a := rt_cAtan_bounds hR a
  have ha_lo : CReal.ofRat (1 / 4) * cPi < cAtan a := by
    rw [← rt_cAtan_one hR]; exact rt_cAtan_strictMono hR ha
  have hsin_eq : cSin (cAtan (CReal.ofRat 2 * a / (1 - a * a))) =
      cSin (CReal.ofRat 2 * cAtan a - cPi) := by
    have hsub := (rt_cSin_cCos_add hR (CReal.ofRat 2 * cAtan a) (-cPi)).1
    rw [← CReal.sub_eq_add_neg, rt_cSin_neg hR, rt_cCos_neg hR, (rt_cSin_cCos_pi hR).1,
      (rt_cSin_cCos_pi hR).2, CReal.neg_zero, CReal.mul_zero, CReal.add_zero,
      CReal.mul_comm _ (-1)] at hsub
    have h2 := (rt_cSin_cCos_add hR (cAtan a) (cAtan a)).1
    rw [← cr_two_mul, (rt_cSin_cCos_cAtan hR a).1, (rt_cSin_cCos_cAtan hR a).2] at h2
    rw [(rt_cSin_cCos_cAtan hR _).1, hsub, h2]
    have hrt : (a * a - 1) * cSqrt (1 + (CReal.ofRat 2 * a / (1 - a * a)) *
        (CReal.ofRat 2 * a / (1 - a * a))) = 1 + a * a :=
      CReal.eq_of_sq_eq (CReal.mul_nonneg ha2m1.1 (cSqrt_nonneg _)) (cr_one_add_sq_pos a).1 (by
        rw [← cr_neg_sub (1 : CReal), CReal.neg_mul, CReal.neg_mul, CReal.mul_neg, CReal.neg_neg]
        exact rt_atan_double_sq_ident h1ma2_ne)
    exact rt_atan_double_sin_eq h1ma2_ne (-1)
      (by rw [CReal.neg_mul, CReal.mul_neg, CReal.neg_neg, CReal.one_mul])
      (by rwa [CReal.neg_mul, CReal.one_mul, cr_neg_sub])
  have hlo : -(CReal.ofRat (1 / 2) * cPi) ≤ CReal.ofRat 2 * cAtan a - cPi := by
    have h := CReal.mul_le_mul_of_nonneg_left ha_lo.1 cr_ofRat_two_pos.1
    rw [← CReal.mul_assoc, ← CReal.ofRat_mul, r_nmul_q 2 1 4 1 2 rfl rfl rfl] at h
    have h1 := CReal.add_le_add_right (-cPi) h
    rw [← CReal.sub_eq_add_neg, ← CReal.sub_eq_add_neg] at h1
    exact (show CReal.ofRat (1 / 2) * cPi - cPi = -(CReal.ofRat (1 / 2) * cPi) by
      conv => lhs; arg 2; rw [← cr_half_add_half cPi]
      rw [CReal.sub_eq_add_neg, CReal.neg_add, ← CReal.add_assoc, CReal.add_neg_cancel,
        CReal.zero_add]) ▸ h1
  have hhi : CReal.ofRat 2 * cAtan a - cPi ≤ CReal.ofRat (1 / 2) * cPi := by
    have h := CReal.mul_le_mul_of_nonneg_left hb_a.2.1 cr_ofRat_two_pos.1
    rw [← CReal.mul_assoc, ← CReal.ofRat_mul, r_two_mul_half, CReal.ofRat_one, CReal.one_mul] at h
    have h1 := CReal.add_le_add_right (-cPi) h
    rw [← CReal.sub_eq_add_neg, CReal.add_neg_cancel] at h1
    exact CReal.le_trans h1 (CReal.mul_nonneg cr_ofRat_half_pos.1 (rt_cPi_pos hR).1)
  have heq := rt_cSin_inj_half_pi hR hb_l.1.1 hb_l.2.1 hlo hhi hsin_eq
  rw [heq, cr_sub_add_cancel]

#assert_std3 rt_cAtanHalf_ofRat_tail
#assert_std3 rt_cSin_cCos_cAtanHalf
#assert_std3 rt_cSin_cCos_cAtan
#assert_std3 rt_cAtanHalf_halve
#assert_std3 rt_cSin_cCos_half_pi
#assert_std3 rt_cPi_bounds
#assert_std3 rt_cCos_ne_one_of_pos_lt_two_pi
#assert_std3 rt_cAtan_add_inv
#assert_std3 rt_cAtan_lipschitz
#assert_std3 rt_cAtan_double_lt1
#assert_std3 rt_cAtan_double_gt1

end LeanQbe.T.Examples.Flint.Proofs
