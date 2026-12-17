/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Init.Data.Rat.Basic
public import Init.Data.Rat.Lemmas

/-!
# `NumOpt.Spec.RatKit`: Zero-Mathlib `Rat` Vector, Sum, Clamping, and Soft-Thresholding Toolkit

Pure `Init`-only (`<= std3`, zero Mathlib, `0/17` firewall) algebraic helpers over `Rat` for
verified numeric optimization (`BWEN`, `ELITIST_L12`, `GROUP_SGL_L2`, IEEE-754 `binary64` rounding,
Fenchel duality, Gap-Safe screening, and finite-precision convergence bounds).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.NumOpt.Spec

/-! ## 1. Scalar `Rat` Order, Square, Division, and Absolute Value Lemmas -/

@[expose] public def ratSq (x : Rat) : Rat := x * x

@[expose] public def ratPosPart (x : Rat) : Rat := if 0 ≤ x then x else 0

@[expose] public def ratNegPart (x : Rat) : Rat := if x ≤ 0 then -x else 0

@[expose] public def ratClamp (lo hi x : Rat) : Rat :=
  if x < lo then lo else if hi < x then hi else x

@[expose] public def ratSoftAsym (lamPos lamNeg v : Rat) : Rat :=
  if lamPos < v then v - lamPos
  else if v < -lamNeg then v + lamNeg
  else 0

@[expose] public def ratSoft (lam v : Rat) : Rat :=
  ratSoftAsym lam lam v

private local instance : Std.Associative (α := Rat) (· + ·) := ⟨Rat.add_assoc⟩
private local instance : Std.Commutative (α := Rat) (· + ·) := ⟨Rat.add_comm⟩
private local instance : Std.Associative (α := Rat) (· * ·) := ⟨Rat.mul_assoc⟩
private local instance : Std.Commutative (α := Rat) (· * ·) := ⟨Rat.mul_comm⟩

private theorem r_lt_of_le_ne {a b : Rat} (h : a ≤ b) (hne : a ≠ b) : a < b :=
  Rat.not_le.mp fun hba => hne (Rat.le_antisymm h hba)

private theorem r_ne_of_gt {a b : Rat} (h : b < a) : a ≠ b :=
  fun heq => Rat.not_le.mpr h (heq ▸ Rat.le_refl)

private theorem r_lt_of_lt_of_le {a b c : Rat} (h1 : a < b) (h2 : b ≤ c) : a < c :=
  Rat.not_le.mp fun h => Rat.not_le.mpr h1 (Rat.le_trans h2 h)

private theorem r_lt_of_le_of_lt {a b c : Rat} (h1 : a ≤ b) (h2 : b < c) : a < c :=
  Rat.not_le.mp fun h => Rat.not_le.mpr h2 (Rat.le_trans h h1)

private theorem r_neg_nonneg {a : Rat} (h : a ≤ 0) : 0 ≤ -a := by
  have h1 := Rat.neg_le_neg h; rwa [Rat.neg_zero] at h1

private theorem r_neg_le_zero {a : Rat} (h : 0 ≤ a) : -a ≤ 0 := by
  have h1 := Rat.neg_le_neg h; rwa [Rat.neg_zero] at h1

private theorem r_le_neg_of_le_neg {a b : Rat} (h : a ≤ -b) : b ≤ -a := by
  have h1 := Rat.neg_le_neg h; rwa [Rat.neg_neg] at h1

private theorem r_neg_le_of_neg_le {a b : Rat} (h : -a ≤ b) : -b ≤ a := by
  have h1 := Rat.neg_le_neg h; rwa [Rat.neg_neg] at h1

private theorem r_add_le {a b c d : Rat} (h1 : a ≤ b) (h2 : c ≤ d) : a + c ≤ b + d :=
  Rat.le_trans (Rat.add_le_add_right.mpr h1) (Rat.add_le_add_left.mpr h2)

private theorem r_sub_le {a b c d : Rat} (h1 : a ≤ b) (h2 : d ≤ c) : a - c ≤ b - d := by
  rw [Rat.sub_eq_add_neg, Rat.sub_eq_add_neg]; exact r_add_le h1 (Rat.neg_le_neg h2)

private theorem r_sub_add_cancel (a b : Rat) : a - b + b = a := by
  rw [Rat.sub_eq_add_neg, Rat.add_assoc, Rat.neg_add_cancel, Rat.add_zero]

private theorem r_neg_sub (a b : Rat) : -(a - b) = b - a := by
  rw [Rat.sub_eq_add_neg, Rat.neg_add, Rat.neg_neg, Rat.add_comm, ← Rat.sub_eq_add_neg]

private theorem r_sub_nonneg {a b : Rat} (h : b ≤ a) : 0 ≤ a - b := by
  have h1 := r_sub_le h (Rat.le_refl (a := b)); rwa [Rat.sub_self] at h1

private theorem r_le_of_sub_nonneg {a b : Rat} (h : 0 ≤ a - b) : b ≤ a := by
  have h1 := Rat.add_le_add_right (c := b).mpr h
  rwa [Rat.zero_add, r_sub_add_cancel] at h1

private theorem r_sub_pos {a b : Rat} (h : b < a) : 0 < a - b :=
  r_lt_of_le_ne (r_sub_nonneg (Rat.le_of_lt h)) fun heq =>
    Rat.not_le.mpr h (by
      have h1 := congrArg (· + b) heq
      rw [Rat.zero_add, r_sub_add_cancel] at h1; exact h1 ▸ Rat.le_refl)

private theorem r_div_mul_cancel {a b : Rat} (hb : b ≠ 0) : a / b * b = a := by
  rw [Rat.div_def, Rat.mul_assoc, Rat.inv_mul_cancel b hb, Rat.mul_one]

private theorem r_mul_div_cancel_right {a b : Rat} (hb : b ≠ 0) : a * b / b = a := by
  rw [Rat.div_def, Rat.mul_assoc, Rat.mul_inv_cancel b hb, Rat.mul_one]

private theorem r_sub_mul (a b c : Rat) : (a - b) * c = a * c - b * c := by
  rw [Rat.sub_eq_add_neg, Rat.add_mul, Rat.neg_mul, ← Rat.sub_eq_add_neg]

private theorem r_mul_sub (a b c : Rat) : a * (b - c) = a * b - a * c := by
  rw [Rat.sub_eq_add_neg, Rat.mul_add, Rat.mul_neg, ← Rat.sub_eq_add_neg]

private theorem r_two_mul (a : Rat) : 2 * a = a + a := by
  have h2 : (2 : Rat) = 1 + 1 := by
    change ((2 : Nat) : Rat) = ((1 : Nat) : Rat) + ((1 : Nat) : Rat); rw [← Rat.natCast_add]
  rw [h2, Rat.add_mul, Rat.one_mul]

private theorem r_neg_one_mul (a : Rat) : (-1 : Rat) * a = -a := by
  rw [Rat.neg_mul, Rat.one_mul]

public section

theorem ratSq_nonneg (x : Rat) : 0 ≤ ratSq x := by
  unfold ratSq
  rcases Rat.le_total (a := 0) (b := x) with h | h
  · exact Rat.mul_nonneg h h
  · have hneg := r_neg_nonneg h
    have hm := Rat.mul_nonneg hneg hneg
    rwa [Rat.neg_mul, Rat.mul_neg, Rat.neg_neg] at hm

theorem ratSq_eq_zero_iff (x : Rat) : ratSq x = 0 ↔ x = 0 := by
  unfold ratSq
  constructor
  · intro h
    by_cases hx : x = 0
    · exact hx
    · have h0 : (x * x) / x = 0 / x := congrArg (· / x) h
      rw [r_mul_div_cancel_right hx, Rat.div_def, Rat.zero_mul] at h0
      exact h0
  · intro h; subst h; exact Rat.zero_mul 0

theorem rat_mul_pos {a b : Rat} (ha : 0 < a) (hb : 0 < b) : 0 < a * b := by
  have hnn : 0 ≤ a * b := Rat.mul_nonneg (Rat.le_of_lt ha) (Rat.le_of_lt hb)
  have hne : 0 ≠ a * b := by
    intro h
    have h1 : (a * b) / a = 0 / a := congrArg (· / a) h.symm
    rw [Rat.mul_comm a b, r_mul_div_cancel_right (r_ne_of_gt ha), Rat.div_def, Rat.zero_mul] at h1
    exact r_ne_of_gt hb h1
  exact r_lt_of_le_ne hnn hne

theorem rat_div_nonneg {a b : Rat} (ha : 0 ≤ a) (hb : 0 < b) : 0 ≤ a / b := by
  have hinv : 0 ≤ b⁻¹ := by
    rcases Rat.le_total (a := 0) (b := b⁻¹) with h | h
    · exact h
    · have hm := Rat.mul_le_mul_of_nonneg_left h (Rat.le_of_lt hb)
      rw [Rat.mul_inv_cancel b (r_ne_of_gt hb), Rat.mul_zero] at hm
      exact absurd hm (by decide)
  rw [Rat.div_def]
  exact Rat.mul_nonneg ha hinv

theorem rat_div_pos {a b : Rat} (ha : 0 < a) (hb : 0 < b) : 0 < a / b := by
  have hnn := rat_div_nonneg (Rat.le_of_lt ha) hb
  have hne : 0 ≠ a / b := by
    intro h
    have h1 : (a / b) * b = 0 * b := congrArg (· * b) h.symm
    rw [r_div_mul_cancel (r_ne_of_gt hb), Rat.zero_mul] at h1
    exact r_ne_of_gt ha h1
  exact r_lt_of_le_ne hnn hne

theorem rat_div_le_iff {a b c : Rat} (hb : 0 < b) : a / b ≤ c ↔ a ≤ c * b := by
  have hbne := r_ne_of_gt hb
  constructor
  · intro h
    have hm := Rat.mul_le_mul_of_nonneg_right h (Rat.le_of_lt hb)
    rwa [r_div_mul_cancel hbne] at hm
  · intro h
    have hinv : 0 < 1 / b := rat_div_pos (by decide) hb
    have hm := Rat.mul_le_mul_of_nonneg_right h (Rat.le_of_lt hinv)
    have h1 : a * (1 / b) = a / b := by rw [Rat.div_def, Rat.one_mul, ← Rat.div_def]
    have h2 : c * b * (1 / b) = c := by
      rw [Rat.div_def, Rat.one_mul, Rat.mul_assoc, Rat.mul_inv_cancel b hbne, Rat.mul_one]
    rwa [h1, h2] at hm

theorem rat_le_div_iff {a b c : Rat} (hb : 0 < b) : c ≤ a / b ↔ c * b ≤ a := by
  have hbne := r_ne_of_gt hb
  constructor
  · intro h
    have hm := Rat.mul_le_mul_of_nonneg_right h (Rat.le_of_lt hb)
    rwa [r_div_mul_cancel hbne] at hm
  · intro h
    have hinv : 0 < 1 / b := rat_div_pos (by decide) hb
    have hm := Rat.mul_le_mul_of_nonneg_right h (Rat.le_of_lt hinv)
    have h1 : c * b * (1 / b) = c := by
      rw [Rat.div_def, Rat.one_mul, Rat.mul_assoc, Rat.mul_inv_cancel b hbne, Rat.mul_one]
    have h2 : a * (1 / b) = a / b := by rw [Rat.div_def, Rat.one_mul, ← Rat.div_def]
    rwa [h1, h2] at hm

theorem rat_div_le_div_of_nonneg_right {a b c : Rat} (hab : a ≤ b) (hc : 0 < c) :
    a / c ≤ b / c := by
  rw [rat_div_le_iff hc, r_div_mul_cancel (r_ne_of_gt hc)]; exact hab

theorem rat_one_div_le_one_div {a b : Rat} (ha : 0 < a) (hab : a ≤ b) :
    1 / b ≤ 1 / a := by
  have hb : 0 < b := r_lt_of_lt_of_le ha hab
  rw [rat_div_le_iff hb]
  have h : 1 ≤ b / a := (rat_le_div_iff ha).2 (by rwa [Rat.one_mul])
  have heq : 1 / a * b = b / a := by rw [Rat.div_def, Rat.one_mul, Rat.mul_comm, ← Rat.div_def]
  rwa [heq]

theorem rat_one_div_lt_one_div {a b : Rat} (ha : 0 < a) (hab : a < b) :
    1 / b < 1 / a := by
  have hle := rat_one_div_le_one_div ha (Rat.le_of_lt hab)
  have hb : 0 < b := r_lt_of_lt_of_le ha (Rat.le_of_lt hab)
  have hne : 1 / b ≠ 1 / a := by
    intro heq
    have h1 : (1 / b) * (a * b) = (1 / a) * (a * b) := congrArg (· * (a * b)) heq
    have ha1 : (1 / b) * (a * b) = a := by
      rw [show (1 / b) * (a * b) = a * (1 / b * b) by ac_rfl,
        r_div_mul_cancel (r_ne_of_gt hb), Rat.mul_one]
    have hb1 : (1 / a) * (a * b) = b := by
      rw [show (1 / a) * (a * b) = b * (1 / a * a) by ac_rfl,
        r_div_mul_cancel (r_ne_of_gt ha), Rat.mul_one]
    rw [ha1, hb1] at h1
    exact r_ne_of_gt hab h1.symm
  exact r_lt_of_le_ne hle hne

theorem rat_abs_eq (x : Rat) : x.abs = if 0 ≤ x then x else -x := by
  unfold Rat.abs
  by_cases h : x < 0
  · have h1 : ¬(0 ≤ x) := Rat.not_le.mpr h
    simp [h1]
  · have h1 : 0 ≤ x := Rat.not_lt.mp h
    simp [h1]

theorem rat_abs_nonneg (x : Rat) : 0 ≤ x.abs := by
  rw [rat_abs_eq]; split
  · assumption
  · rename_i h; exact r_neg_nonneg (Rat.le_of_lt (Rat.not_le.mp h))

theorem rat_le_abs (x : Rat) : x ≤ x.abs := by
  rw [rat_abs_eq]; split
  · exact Rat.le_refl
  · rename_i h
    have hx := Rat.le_of_lt (Rat.not_le.mp h)
    exact Rat.le_trans hx (r_neg_nonneg hx)

theorem rat_neg_le_abs (x : Rat) : -x ≤ x.abs := by
  rw [rat_abs_eq]; split
  · rename_i h; exact Rat.le_trans (r_neg_le_zero h) h
  · exact Rat.le_refl

theorem rat_abs_le_iff {x b : Rat} : x.abs ≤ b ↔ -b ≤ x ∧ x ≤ b := by
  rw [rat_abs_eq]; split
  · rename_i hx
    exact ⟨fun h => ⟨Rat.le_trans (r_neg_le_zero (Rat.le_trans hx h)) hx, h⟩, fun h => h.2⟩
  · rename_i hx
    have hx0 := Rat.le_of_lt (Rat.not_le.mp hx)
    exact ⟨fun h => ⟨r_neg_le_of_neg_le h, Rat.le_trans hx0 (Rat.le_trans (r_neg_nonneg hx0) h)⟩,
      fun h => r_neg_le_of_neg_le h.1⟩

theorem rat_abs_neg (x : Rat) : (-x).abs = x.abs := by
  rw [rat_abs_eq, rat_abs_eq]; split <;> split
  · rename_i h1 h2
    have h0 : x = 0 := Rat.le_antisymm
      (by have h := Rat.neg_le_neg h1; rwa [Rat.neg_neg, Rat.neg_zero] at h) h2
    rw [h0, Rat.neg_zero]
  · rfl
  · rw [Rat.neg_neg]
  · rename_i h1 h2
    exact absurd (r_neg_nonneg (Rat.le_of_lt (Rat.not_le.mp h2))) h1

theorem rat_abs_add_le (x y : Rat) : (x + y).abs ≤ x.abs + y.abs := by
  rw [rat_abs_le_iff]
  refine ⟨?_, r_add_le (rat_le_abs x) (rat_le_abs y)⟩
  rw [Rat.neg_add]
  exact r_add_le (r_neg_le_of_neg_le (rat_neg_le_abs x)) (r_neg_le_of_neg_le (rat_neg_le_abs y))

theorem rat_abs_sub_abs_le (x y : Rat) : (x.abs - y.abs).abs ≤ (x - y).abs := by
  rw [rat_abs_le_iff]
  have h1 := rat_abs_add_le (x - y) y
  have h2 := rat_abs_add_le (y - x) x
  have hneg : (y - x).abs = (x - y).abs := by rw [← r_neg_sub x y, rat_abs_neg]
  rw [r_sub_add_cancel] at h1
  rw [r_sub_add_cancel, hneg] at h2
  refine ⟨?_, ?_⟩
  · have hm := r_sub_le (Rat.add_le_add_right (c := -y.abs).mpr h2) (Rat.le_refl (a := (x - y).abs))
    have ha : y.abs + -y.abs - (x - y).abs = -(x - y).abs := by
      rw [Rat.add_neg_cancel, Rat.sub_eq_add_neg, Rat.zero_add]
    have hb : (x - y).abs + x.abs + -y.abs - (x - y).abs = x.abs - y.abs := by
      rw [Rat.sub_eq_add_neg,
        show (x - y).abs + x.abs + -y.abs + -(x - y).abs =
          (x - y).abs + -(x - y).abs + (x.abs + -y.abs) by ac_rfl,
        Rat.add_neg_cancel, Rat.zero_add, ← Rat.sub_eq_add_neg]
    rwa [ha, hb] at hm
  · have hm := Rat.add_le_add_right (c := -y.abs).mpr h1
    rw [Rat.add_assoc, Rat.add_neg_cancel, Rat.add_zero, ← Rat.sub_eq_add_neg] at hm
    exact hm

theorem rat_abs_mul (x y : Rat) : (x * y).abs = x.abs * y.abs := by
  rw [rat_abs_eq, rat_abs_eq, rat_abs_eq]
  by_cases hx : 0 ≤ x <;> by_cases hy : 0 ≤ y
  · have hxy : 0 ≤ x * y := Rat.mul_nonneg hx hy
    simp [hx, hy, hxy]
  · have hny := r_neg_nonneg (Rat.le_of_lt (Rat.not_le.mp hy))
    have hxy : x * y ≤ 0 := by
      have hm := Rat.mul_nonneg hx hny
      rw [Rat.mul_neg] at hm
      have h1 := Rat.neg_le_neg hm; rwa [Rat.neg_neg, Rat.neg_zero] at h1
    by_cases h0 : 0 ≤ x * y
    · have hz : x * y = 0 := Rat.le_antisymm hxy h0
      simp only [hx, hy, h0, ↓reduceIte]; rw [Rat.mul_neg, hz, Rat.neg_zero]
    · simp only [hx, hy, h0, ↓reduceIte, Rat.mul_neg]
  · have hnx := r_neg_nonneg (Rat.le_of_lt (Rat.not_le.mp hx))
    have hxy : x * y ≤ 0 := by
      have hm := Rat.mul_nonneg hnx hy
      rw [Rat.neg_mul] at hm
      have h1 := Rat.neg_le_neg hm; rwa [Rat.neg_neg, Rat.neg_zero] at h1
    by_cases h0 : 0 ≤ x * y
    · have hz : x * y = 0 := Rat.le_antisymm hxy h0
      simp only [hx, hy, h0, ↓reduceIte]; rw [Rat.neg_mul, hz, Rat.neg_zero]
    · simp only [hx, hy, h0, ↓reduceIte, Rat.neg_mul]
  · have hnx := r_neg_nonneg (Rat.le_of_lt (Rat.not_le.mp hx))
    have hny := r_neg_nonneg (Rat.le_of_lt (Rat.not_le.mp hy))
    have hxy : 0 ≤ x * y := by
      have hm := Rat.mul_nonneg hnx hny
      rwa [Rat.neg_mul, Rat.mul_neg, Rat.neg_neg] at hm
    simp only [hx, hy, hxy, ↓reduceIte, Rat.neg_mul, Rat.mul_neg, Rat.neg_neg]

theorem rat_abs_sq (x : Rat) : ratSq x.abs = ratSq x := by
  unfold ratSq; rw [← rat_abs_mul, rat_abs_eq]
  have h := ratSq_nonneg x
  unfold ratSq at h; simp [h]

theorem rat_two_mul_le_sq_add_sq (a b : Rat) : 2 * a * b ≤ ratSq a + ratSq b := by
  have h := ratSq_nonneg (a - b)
  unfold ratSq at h ⊢
  rw [r_sub_mul, r_mul_sub, r_mul_sub, Rat.mul_comm b a] at h
  have heq : a * a - a * b - (a * b - b * b) = a * a + b * b - 2 * a * b := by
    simp only [Rat.sub_eq_add_neg, Rat.neg_add, Rat.neg_neg]
    rw [show a * a + -(a * b) + (-(a * b) + b * b) =
        a * a + b * b + (-(a * b) + -(a * b)) by ac_rfl,
      ← Rat.neg_add, ← r_two_mul (a * b), ← Rat.mul_assoc]
  rw [heq] at h
  exact r_le_of_sub_nonneg h

theorem rat_sq_add_le_two_mul (a b : Rat) : ratSq (a + b) ≤ 2 * ratSq a + 2 * ratSq b := by
  have h := rat_two_mul_le_sq_add_sq a b
  unfold ratSq at h ⊢
  rw [Rat.add_mul, Rat.mul_add, Rat.mul_add, Rat.mul_comm b a,
    show a * a + a * b + (a * b + b * b) = a * a + b * b + (a * b + a * b) by ac_rfl,
    ← r_two_mul (a * b), ← Rat.mul_assoc]
  have h1 := Rat.add_le_add_left (c := a * a + b * b).mpr h
  have h2 : a * a + b * b + (a * a + b * b) = 2 * (a * a) + 2 * (b * b) := by
    rw [r_two_mul (a * a), r_two_mul (b * b)]; ac_rfl
  rwa [h2] at h1

theorem rat_sq_le_sq_of_abs_le {a b : Rat} (h : a.abs ≤ b.abs) : ratSq a ≤ ratSq b := by
  rw [← rat_abs_sq a, ← rat_abs_sq b]; unfold ratSq
  have ha := rat_abs_nonneg a; have hb := rat_abs_nonneg b
  exact Rat.le_trans (Rat.mul_le_mul_of_nonneg_left h ha) (Rat.mul_le_mul_of_nonneg_right h hb)

theorem rat_posPart_sub_negPart (x : Rat) : ratPosPart x - ratNegPart x = x := by
  unfold ratPosPart ratNegPart; split <;> split
  · rename_i h1 h2
    have h0 := Rat.le_antisymm h2 h1
    rw [h0, Rat.neg_zero, Rat.sub_self]
  · rw [Rat.sub_eq_add_neg, Rat.neg_zero, Rat.add_zero]
  · rw [Rat.sub_eq_add_neg, Rat.zero_add, Rat.neg_neg]
  · rename_i h1 h2; exact absurd (Rat.le_of_lt (Rat.not_le.mp h1)) h2

theorem rat_posPart_add_negPart (x : Rat) : ratPosPart x + ratNegPart x = x.abs := by
  unfold ratPosPart ratNegPart; rw [rat_abs_eq]; split <;> split
  · rename_i h1 h2
    have h0 := Rat.le_antisymm h2 h1
    rw [h0, Rat.neg_zero, Rat.add_zero]
  · exact Rat.add_zero x
  · exact Rat.zero_add (-x)
  · rename_i h1 h2; exact absurd (Rat.le_of_lt (Rat.not_le.mp h1)) h2

theorem rat_posPart_nonneg (x : Rat) : 0 ≤ ratPosPart x := by
  unfold ratPosPart; split
  · assumption
  · exact Rat.le_refl

theorem rat_negPart_nonneg (x : Rat) : 0 ≤ ratNegPart x := by
  unfold ratNegPart; split
  · rename_i h; exact r_neg_nonneg h
  · exact Rat.le_refl

theorem ratClamp_mem {lo hi x : Rat} (h : lo ≤ hi) :
    lo ≤ ratClamp lo hi x ∧ ratClamp lo hi x ≤ hi := by
  unfold ratClamp
  by_cases h1 : x < lo
  · simp only [h1, ↓reduceIte]; exact ⟨Rat.le_refl, h⟩
  · by_cases h2 : hi < x
    · simp only [h1, h2, ↓reduceIte]; exact ⟨h, Rat.le_refl⟩
    · simp only [h1, h2, ↓reduceIte]; exact ⟨Rat.not_lt.mp h1, Rat.not_lt.mp h2⟩

theorem ratClamp_eq_self {lo hi x : Rat} (hlo : lo ≤ x) (hhi : x ≤ hi) :
    ratClamp lo hi x = x := by
  unfold ratClamp
  have h1 : ¬(x < lo) := Rat.not_lt.mpr hlo
  have h2 : ¬(hi < x) := Rat.not_lt.mpr hhi
  simp [h1, h2]

private theorem r_clamp_mono {lo hi x y : Rat} (h : lo ≤ hi) (hxy : x ≤ y) :
    ratClamp lo hi x ≤ ratClamp lo hi y := by
  have hy := ratClamp_mem (x := y) h
  unfold ratClamp
  by_cases hx1 : x < lo
  · simp only [hx1, ↓reduceIte]; exact hy.1
  · by_cases hx2 : hi < x
    · have hy2 : hi < y := r_lt_of_lt_of_le hx2 hxy
      have hy1 : ¬(y < lo) := Rat.not_lt.mpr (Rat.le_trans h (Rat.le_of_lt hy2))
      simp only [hx1, hx2, hy1, hy2, ↓reduceIte]; exact Rat.le_refl
    · simp only [hx1, hx2, ↓reduceIte]
      by_cases hy1 : y < lo
      · exact absurd (r_lt_of_le_of_lt hxy hy1) hx1
      · by_cases hy2 : hi < y
        · simp only [hy1, hy2, ↓reduceIte]; exact Rat.not_lt.mp hx2
        · simp only [hy1, hy2, ↓reduceIte]; exact hxy

private theorem r_clamp_sub_le {lo hi x y : Rat} (h : lo ≤ hi) (hyx : y ≤ x) :
    ratClamp lo hi x - ratClamp lo hi y ≤ x - y := by
  have hx_le : ratClamp lo hi x ≤ x ∨ ratClamp lo hi x = lo := by
    unfold ratClamp
    by_cases hx1 : x < lo
    · right; simp only [hx1, ↓reduceIte]
    · by_cases hx2 : hi < x
      · left; simp only [hx1, hx2, ↓reduceIte]; exact Rat.le_of_lt hx2
      · left; simp only [hx1, hx2, ↓reduceIte]; exact Rat.le_refl
  have hy_ge : y ≤ ratClamp lo hi y ∨ ratClamp lo hi y = hi := by
    unfold ratClamp
    by_cases hy1 : y < lo
    · left; simp only [hy1, ↓reduceIte]; exact Rat.le_of_lt hy1
    · by_cases hy2 : hi < y
      · right; simp only [hy1, hy2, ↓reduceIte]
      · left; simp only [hy1, hy2, ↓reduceIte]; exact Rat.le_refl
  rcases hx_le with hxl | hxe
  · rcases hy_ge with hyr | hye
    · exact r_sub_le hxl hyr
    · have hle : ratClamp lo hi x - ratClamp lo hi y ≤ 0 := by
        rw [hye]; have h1 := r_sub_le (ratClamp_mem (x := x) h).2 (Rat.le_refl (a := hi))
        rwa [Rat.sub_self] at h1
      exact Rat.le_trans hle (r_sub_nonneg hyx)
  · have hle : ratClamp lo hi x - ratClamp lo hi y ≤ 0 := by
      rw [hxe]; have h1 := r_sub_le (Rat.le_refl (a := lo)) (ratClamp_mem (x := y) h).1
      rwa [Rat.sub_self] at h1
    exact Rat.le_trans hle (r_sub_nonneg hyx)

theorem ratClamp_nonexpansive {lo hi x y : Rat} (h : lo ≤ hi) :
    (ratClamp lo hi x - ratClamp lo hi y).abs ≤ (x - y).abs := by
  rcases Rat.le_total (a := y) (b := x) with hyx | hxy
  · have hnn := r_sub_nonneg (r_clamp_mono h hyx)
    have hxy0 := r_sub_nonneg hyx
    simp only [rat_abs_eq, hnn, hxy0, ↓reduceIte]
    exact r_clamp_sub_le h hyx
  · rw [← rat_abs_neg (ratClamp lo hi x - ratClamp lo hi y), r_neg_sub,
      ← rat_abs_neg (x - y), r_neg_sub]
    have hnn := r_sub_nonneg (r_clamp_mono h hxy)
    have hxy0 := r_sub_nonneg hxy
    simp only [rat_abs_eq, hnn, hxy0, ↓reduceIte]
    exact r_clamp_sub_le h hxy

/-! ## 2. Finite-Index `Rat` Sums, Vectors, Inner Products, and Cauchy–Schwarz -/

public abbrev RVec (n : Nat) := Fin n → Rat

@[expose] public def finSum {n : Nat} (f : Fin n → Rat) : Rat :=
  (List.finRange n).foldl (fun acc i => acc + f i) 0

@[expose] public def setCoord {n : Nat} (v : RVec n) (j : Fin n) (val : Rat) : RVec n :=
  fun i => if i = j then val else v i

@[expose] public def vecAdd {n : Nat} (u v : RVec n) : RVec n := fun i => u i + v i

@[expose] public def vecSub {n : Nat} (u v : RVec n) : RVec n := fun i => u i - v i

@[expose] public def vecScale {n : Nat} (a : Rat) (u : RVec n) : RVec n := fun i => a * u i

@[expose] public def dot {n : Nat} (u v : RVec n) : Rat := finSum fun i => u i * v i

@[expose] public def normSq {n : Nat} (u : RVec n) : Rat := finSum fun i => ratSq (u i)

@[expose] public def l1Norm {n : Nat} (u : RVec n) : Rat := finSum fun i => (u i).abs

private theorem foldl_add_shift {α : Type} (l : List α) (f : α → Rat) (init : Rat) :
    l.foldl (fun acc x => acc + f x) init = init + l.foldl (fun acc x => acc + f x) 0 := by
  induction l generalizing init with
  | nil => simp only [List.foldl_nil, Rat.add_zero]
  | cons a t ih =>
    simp only [List.foldl_cons]
    rw [ih (init + f a), ih (0 + f a), Rat.zero_add, Rat.add_assoc]

private theorem foldl_add_congr {α : Type} (l : List α) (f g : α → Rat)
    (h : ∀ x ∈ l, f x = g x) :
    l.foldl (fun acc x => acc + f x) 0 = l.foldl (fun acc x => acc + g x) 0 := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    simp only [List.foldl_cons]
    rw [foldl_add_shift t f, foldl_add_shift t g, h a List.mem_cons_self,
      ih (fun x hx => h x (List.mem_cons_of_mem a hx))]

private theorem foldl_add_le {α : Type} (l : List α) (f g : α → Rat)
    (h : ∀ x ∈ l, f x ≤ g x) :
    l.foldl (fun acc x => acc + f x) 0 ≤ l.foldl (fun acc x => acc + g x) 0 := by
  induction l with
  | nil => exact Rat.le_refl
  | cons a t ih =>
    simp only [List.foldl_cons]
    rw [foldl_add_shift t f, foldl_add_shift t g, Rat.zero_add, Rat.zero_add]
    exact r_add_le (h a List.mem_cons_self) (ih (fun x hx => h x (List.mem_cons_of_mem a hx)))

private theorem foldl_add_add {α : Type} (l : List α) (f g : α → Rat) :
    l.foldl (fun acc x => acc + (f x + g x)) 0 =
      l.foldl (fun acc x => acc + f x) 0 + l.foldl (fun acc x => acc + g x) 0 := by
  induction l with
  | nil => simp only [List.foldl_nil, Rat.add_zero]
  | cons a t ih =>
    simp only [List.foldl_cons]
    rw [foldl_add_shift t (fun x => f x + g x), foldl_add_shift t f, foldl_add_shift t g, ih,
      Rat.zero_add, Rat.zero_add, Rat.zero_add]
    ac_rfl

private theorem foldl_add_mul_left {α : Type} (l : List α) (c : Rat) (f : α → Rat) :
    l.foldl (fun acc x => acc + c * f x) 0 = c * l.foldl (fun acc x => acc + f x) 0 := by
  induction l with
  | nil => simp only [List.foldl_nil, Rat.mul_zero]
  | cons a t ih =>
    simp only [List.foldl_cons]
    rw [foldl_add_shift t (fun x => c * f x), foldl_add_shift t f, ih,
      Rat.zero_add, Rat.zero_add, Rat.mul_add]

private theorem foldl_add_zero {α : Type} (l : List α) :
    l.foldl (fun acc (_ : α) => acc + (0 : Rat)) 0 = 0 := by
  induction l with
  | nil => rfl
  | cons a t ih => simp only [List.foldl_cons]; rw [foldl_add_shift, ih, Rat.add_zero, Rat.add_zero]

private theorem foldl_add_const {α : Type} (l : List α) (c : Rat) :
    l.foldl (fun acc (_ : α) => acc + c) 0 = (l.length : Rat) * c := by
  induction l with
  | nil =>
    simp only [List.foldl_nil, List.length_nil]
    change (0 : Rat) = (0 : Rat) * c; rw [Rat.zero_mul]
  | cons a t ih =>
    simp only [List.foldl_cons, List.length_cons]
    rw [foldl_add_shift, ih, Rat.zero_add]
    have hc : ((t.length + 1 : Nat) : Rat) = (t.length : Rat) + 1 := by simp [Rat.natCast_add]
    rw [hc, Rat.add_mul, Rat.one_mul, Rat.add_comm]

private theorem foldl_add_ite_eq {α : Type} [DecidableEq α] (l : List α) (j : α)
    (hnodup : l.Nodup) (v : Rat) :
    l.foldl (fun acc x => acc + if x = j then v else 0) 0 = if j ∈ l then v else 0 := by
  induction l with
  | nil => simp only [List.foldl_nil, List.not_mem_nil, ↓reduceIte]
  | cons a t ih =>
    simp only [List.foldl_cons, List.mem_cons]
    rw [foldl_add_shift, Rat.zero_add]
    have hcons := List.nodup_cons.mp hnodup
    rw [ih hcons.2]
    by_cases haj : a = j
    · subst haj
      have hnt : a ∉ t := hcons.1
      simp only [↓reduceIte, hnt, Rat.add_zero, true_or]
    · have hne : j ≠ a := fun h => haj h.symm
      simp only [haj, hne, ↓reduceIte, false_or, Rat.zero_add]

public theorem finSum_congr {n : Nat} {f g : Fin n → Rat} (h : ∀ i, f i = g i) :
    finSum f = finSum g :=
  foldl_add_congr (List.finRange n) f g (fun x _ => h x)

public theorem finSum_le {n : Nat} {f g : Fin n → Rat} (h : ∀ i, f i ≤ g i) :
    finSum f ≤ finSum g :=
  foldl_add_le (List.finRange n) f g (fun x _ => h x)

public theorem finSum_nonneg {n : Nat} {f : Fin n → Rat} (h : ∀ i, 0 ≤ f i) :
    0 ≤ finSum f := by
  have hz : finSum (fun (_ : Fin n) => (0 : Rat)) = 0 := foldl_add_zero (List.finRange n)
  rw [← hz]; exact finSum_le h

public theorem finSum_add {n : Nat} (f g : Fin n → Rat) :
    finSum (fun i => f i + g i) = finSum f + finSum g :=
  foldl_add_add (List.finRange n) f g

public theorem finSum_mul_left {n : Nat} (c : Rat) (f : Fin n → Rat) :
    finSum (fun i => c * f i) = c * finSum f :=
  foldl_add_mul_left (List.finRange n) c f

public theorem finSum_sub {n : Nat} (f g : Fin n → Rat) :
    finSum (fun i => f i - g i) = finSum f - finSum g := by
  have h1 : finSum (fun i => f i - g i) = finSum (fun i => f i + (-1) * g i) :=
    finSum_congr fun i => by rw [r_neg_one_mul, ← Rat.sub_eq_add_neg]
  rw [h1, finSum_add, finSum_mul_left, r_neg_one_mul, ← Rat.sub_eq_add_neg]

public theorem finSum_zero {n : Nat} : finSum (fun (_ : Fin n) => (0 : Rat)) = 0 :=
  foldl_add_zero (List.finRange n)

public theorem finSum_const {n : Nat} (c : Rat) :
    finSum (fun (_ : Fin n) => c) = (n : Rat) * c := by
  unfold finSum; rw [foldl_add_const, List.length_finRange]

public theorem finSum_ite_eq {n : Nat} (j : Fin n) (v : Rat) :
    finSum (fun i => if i = j then v else 0) = v := by
  unfold finSum
  rw [foldl_add_ite_eq (List.finRange n) j (List.nodup_finRange n) v]
  simp [List.mem_finRange]

public theorem finSum_setCoord_diff {n : Nat} (f : Rat → Rat) (v : RVec n) (j : Fin n) (val : Rat) :
    finSum (fun i => f (setCoord v j val i)) - finSum (fun i => f (v i)) =
      f val - f (v j) := by
  rw [← finSum_sub]
  have hc : finSum (fun i => f (setCoord v j val i) - f (v i)) =
      finSum (fun i => if i = j then f val - f (v j) else 0) :=
    finSum_congr fun i => by
      unfold setCoord
      by_cases hij : i = j
      · subst hij; simp
      · simp [hij, Rat.sub_self]
  rw [hc, finSum_ite_eq]

public theorem finSum_le_of_nonneg_single {n : Nat} {f : Fin n → Rat} (h : ∀ i, 0 ≤ f i)
    (j : Fin n) : f j ≤ finSum f := by
  have hs := finSum_ite_eq j (f j)
  rw [← hs]
  exact finSum_le fun i => by
    by_cases hij : i = j
    · subst hij; simp
    · simp [hij, h i]

public theorem normSq_nonneg {n : Nat} (u : RVec n) : 0 ≤ normSq u :=
  finSum_nonneg fun i => ratSq_nonneg (u i)

public theorem dot_comm {n : Nat} (u v : RVec n) : dot u v = dot v u :=
  finSum_congr fun i => Rat.mul_comm (u i) (v i)

public theorem dot_self {n : Nat} (u : RVec n) : dot u u = normSq u :=
  finSum_congr fun _ => rfl

/-- Exact Cauchy–Schwarz inequality over `Rat` (`(uᵀv)² ≤ ‖u‖₂² · ‖v‖₂²`), zero Mathlib. -/
public theorem cauchy_schwarz_sq {n : Nat} (u v : RVec n) :
    ratSq (dot u v) ≤ normSq u * normSq v := by
  by_cases hu : normSq u = 0
  · have hzero : ∀ i : Fin n, u i = 0 := by
      intro i
      have hle : ratSq (u i) ≤ normSq u :=
        finSum_le_of_nonneg_single (fun k => ratSq_nonneg (u k)) i
      have h0 : ratSq (u i) = 0 := Rat.le_antisymm (hu ▸ hle) (ratSq_nonneg (u i))
      exact (ratSq_eq_zero_iff (u i)).mp h0
    have hdot : dot u v = 0 := by
      unfold dot
      rw [finSum_congr (g := fun _ => (0 : Rat)) (fun i => by rw [hzero i, Rat.zero_mul]),
        finSum_zero]
    rw [hdot, hu]; unfold ratSq; rw [Rat.zero_mul, Rat.zero_mul]; exact Rat.le_refl
  · have hupos : 0 < normSq u := r_lt_of_le_ne (normSq_nonneg u) (fun h => hu h.symm)
    let t : Rat := dot u v / normSq u
    have hnn : 0 ≤ normSq (vecSub v (vecScale t u)) := normSq_nonneg _
    have hexp : normSq (vecSub v (vecScale t u)) =
        normSq v - 2 * t * dot u v + ratSq t * normSq u := by
      unfold normSq dot vecSub vecScale ratSq
      have h1 : finSum (fun i => (v i - t * u i) * (v i - t * u i)) =
          finSum (fun i => v i * v i + ((-2 * t) * (u i * v i) + (t * t) * (u i * u i))) :=
        finSum_congr fun i => by
          rw [r_sub_mul, r_mul_sub, r_mul_sub]
          simp only [Rat.sub_eq_add_neg, Rat.neg_add, Rat.neg_neg]
          rw [show v i * v i + -(v i * (t * u i)) + (-(t * u i * v i) + t * u i * (t * u i)) =
            v i * v i + ((-(t * (u i * v i)) + -(t * (u i * v i))) +
              (t * t) * (u i * u i)) by ac_rfl,
            ← Rat.neg_add, ← r_two_mul (t * (u i * v i)), ← Rat.neg_mul, ← Rat.mul_assoc,
            Rat.neg_mul, Rat.neg_mul]
      rw [h1, finSum_add, finSum_add, finSum_mul_left, finSum_mul_left,
        Rat.sub_eq_add_neg, ← Rat.add_assoc, Rat.neg_mul, Rat.neg_mul]
    rw [hexp] at hnn
    have hmul := Rat.mul_le_mul_of_nonneg_right hnn (Rat.le_of_lt hupos)
    have ht : t * normSq u = dot u v := r_div_mul_cancel hu
    have hsq : ratSq t * normSq u * normSq u = ratSq (dot u v) := by
      unfold ratSq
      calc t * t * normSq u * normSq u = (t * normSq u) * (t * normSq u) := by ac_rfl
        _ = dot u v * dot u v := by rw [ht]
    have hlin : 2 * t * dot u v * normSq u = 2 * ratSq (dot u v) := by
      unfold ratSq
      calc 2 * t * dot u v * normSq u = 2 * ((t * normSq u) * dot u v) := by ac_rfl
        _ = 2 * (dot u v * dot u v) := by rw [ht]
    rw [Rat.zero_mul] at hmul
    have hdist : (normSq v - 2 * t * dot u v + ratSq t * normSq u) * normSq u =
        normSq v * normSq u - 2 * t * dot u v * normSq u +
          ratSq t * normSq u * normSq u := by
      rw [Rat.add_mul, r_sub_mul]
    rw [hdist, hlin, hsq] at hmul
    have hsimp : normSq v * normSq u - 2 * ratSq (dot u v) + ratSq (dot u v) =
        normSq u * normSq v - ratSq (dot u v) := by
      rw [r_two_mul (ratSq (dot u v)), Rat.sub_eq_add_neg, Rat.neg_add, Rat.mul_comm (normSq v),
        Rat.add_assoc, Rat.add_assoc, Rat.neg_add_cancel, Rat.add_zero, ← Rat.sub_eq_add_neg]
    rw [hsimp] at hmul
    exact r_le_of_sub_nonneg hmul

public theorem finSum_sq_le_n_mul_sum_sq {n : Nat} (u : RVec n) :
    ratSq (finSum u) ≤ (n : Rat) * normSq u := by
  have hcs := cauchy_schwarz_sq (fun (_ : Fin n) => (1 : Rat)) u
  have hd : dot (fun (_ : Fin n) => (1 : Rat)) u = finSum u :=
    finSum_congr fun i => Rat.one_mul (u i)
  have hn : normSq (fun (_ : Fin n) => (1 : Rat)) = (n : Rat) := by
    unfold normSq ratSq
    have h1 : finSum (fun (_ : Fin n) => (1 : Rat) * 1) = finSum (fun _ => (1 : Rat)) :=
      finSum_congr fun _ => Rat.one_mul 1
    rw [h1, finSum_const, Rat.mul_one]
  rw [hd, hn] at hcs; exact hcs

public theorem finSum_abs_le_l1 {n : Nat} (u : RVec n) : (finSum u).abs ≤ l1Norm u := by
  rw [rat_abs_le_iff]
  constructor
  · have h : -l1Norm u = finSum (fun i => -(u i).abs) := by
      unfold l1Norm
      have h1 : finSum (fun i => -(u i).abs) = finSum (fun i => (-1) * (u i).abs) :=
        finSum_congr fun i => (r_neg_one_mul (u i).abs).symm
      rw [h1, finSum_mul_left, r_neg_one_mul]
    rw [h]
    exact finSum_le fun i => r_neg_le_of_neg_le (rat_neg_le_abs (u i))
  · exact finSum_le fun i => rat_le_abs (u i)

public theorem normSq_le_l1Norm_sq {n : Nat} (u : RVec n) : normSq u ≤ ratSq (l1Norm u) := by
  have hstep : ∀ i : Fin n, ratSq (u i) ≤ (u i).abs * l1Norm u := by
    intro i
    rw [← rat_abs_sq (u i)]; unfold ratSq
    have hle : (u i).abs ≤ l1Norm u :=
      finSum_le_of_nonneg_single (fun k => rat_abs_nonneg (u k)) i
    exact Rat.mul_le_mul_of_nonneg_left hle (rat_abs_nonneg (u i))
  have hs := finSum_le hstep
  have hr : finSum (fun i => (u i).abs * l1Norm u) = ratSq (l1Norm u) := by
    have h1 : finSum (fun i => (u i).abs * l1Norm u) = finSum (fun i => l1Norm u * (u i).abs) :=
      finSum_congr fun i => Rat.mul_comm (u i).abs (l1Norm u)
    rw [h1, finSum_mul_left]; rfl
  rw [hr] at hs; exact hs

public theorem finSum_swap {m n : Nat} (f : Fin m → Fin n → Rat) :
    finSum (fun i => finSum (fun j => f i j)) = finSum (fun j => finSum (fun i => f i j)) := by
  have aux : ∀ (l : List (Fin m)),
      l.foldl (fun acc i => acc + finSum (fun j => f i j)) 0 =
        finSum (fun j => l.foldl (fun acc i => acc + f i j) 0) := by
    intro l
    induction l with
    | nil => simp only [List.foldl_nil]; exact finSum_zero.symm
    | cons a t ih =>
      simp only [List.foldl_cons]
      rw [foldl_add_shift, ih, Rat.zero_add]
      have h2 : finSum (fun j => t.foldl (fun acc i => acc + f i j) (0 + f a j)) =
          finSum (fun j => f a j + t.foldl (fun acc i => acc + f i j) 0) :=
        finSum_congr fun j => by rw [foldl_add_shift, Rat.zero_add]
      rw [h2, finSum_add]
  exact aux (List.finRange m)

/-! ## 6. Rational Powers, Square Order Reflection, Monotone `Fin` Chains, & `rat_positivity` -/

@[expose] public def ratPow (q : Rat) : Nat → Rat
  | 0 => 1
  | k + 1 => q * ratPow q k

public theorem ratPow_zero (q : Rat) : ratPow q 0 = 1 := rfl
public theorem ratPow_succ (q : Rat) (k : Nat) : ratPow q (k + 1) = q * ratPow q k := rfl

public theorem ratPow_nonneg {q : Rat} (hq : 0 ≤ q) : ∀ k, 0 ≤ ratPow q k
  | 0 => by unfold ratPow; decide
  | k + 1 => Rat.mul_nonneg hq (ratPow_nonneg hq k)

public theorem ratPow_pos {q : Rat} (hq : 0 < q) : ∀ k, 0 < ratPow q k
  | 0 => by unfold ratPow; decide
  | k + 1 => rat_mul_pos hq (ratPow_pos hq k)

public theorem ratPow_le_one {q : Rat} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) : ∀ k, ratPow q k ≤ 1
  | 0 => by unfold ratPow; decide
  | k + 1 => by
    unfold ratPow
    have hm := Rat.mul_le_mul_of_nonneg_left (ratPow_le_one hq0 hq1 k) hq0
    rw [Rat.mul_one] at hm
    exact Rat.le_trans hm hq1

public theorem ratPow_antitone {q : Rat} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (k : Nat) :
    ratPow q (k + 1) ≤ ratPow q k := by
  rw [ratPow_succ]
  have hm := Rat.mul_le_mul_of_nonneg_right hq1 (ratPow_nonneg hq0 k)
  rwa [Rat.one_mul] at hm

/-- Order reflection for squares of nonnegative rationals: `0 ≤ a`, `0 ≤ b`, `a² ≤ b² → a ≤ b`. -/
public theorem rat_le_of_sq_le {a b : Rat} (_ha : 0 ≤ a) (hb : 0 ≤ b)
    (hsq : ratSq a ≤ ratSq b) : a ≤ b := by
  by_cases hle : a ≤ b
  · exact hle
  · exfalso
    have hba : b < a := Rat.not_le.mp hle
    have hpos := rat_mul_pos (r_sub_pos hba)
      (r_lt_of_le_of_lt hb (r_lt_of_lt_of_le hba (by
        have h := Rat.add_le_add_left (c := a).mpr hb; rwa [Rat.add_zero] at h)))
    unfold ratSq at hsq
    have hdiff : (a - b) * (a + b) = a * a - b * b := by
      rw [r_sub_mul, Rat.mul_add, Rat.mul_add, Rat.mul_comm b a, Rat.sub_eq_add_neg, Rat.neg_add,
        show a * a + a * b + (-(a * b) + -(b * b)) =
          a * a + -(b * b) + (a * b + -(a * b)) by ac_rfl,
        Rat.add_neg_cancel, Rat.add_zero, ← Rat.sub_eq_add_neg]
    rw [hdiff] at hpos
    exact Rat.not_le.mpr hpos (by
      have h1 := r_sub_le hsq (Rat.le_refl (a := b * b)); rwa [Rat.sub_self] at h1)

/-- Absolute-value square bound: `0 ≤ b` and `a² ≤ b²` imply `|a| ≤ b`. -/
public theorem rat_abs_le_of_sq_le {a b : Rat} (hb : 0 ≤ b)
    (hsq : ratSq a ≤ ratSq b) : a.abs ≤ b := by
  apply rat_le_of_sq_le (rat_abs_nonneg a) hb
  rwa [rat_abs_sq]

public theorem dot_vecSub_left {n : Nat} (u v w : RVec n) :
    dot (vecSub u v) w = dot u w - dot v w := by
  unfold dot vecSub
  rw [← finSum_sub]
  exact finSum_congr fun i => r_sub_mul (u i) (v i) (w i)

/-- Monotone chain along `Fin (m + 1) → Nat` from adjacent-step monotonicity. -/
public theorem fin_mono_of_adj {m : Nat} (f : Fin (m + 1) → Nat)
    (hstep : ∀ i : Fin m, f i.castSucc ≤ f i.succ)
    {a b : Fin (m + 1)} (hab : a.val ≤ b.val) : f a ≤ f b := by
  have aux : ∀ d : Nat, ∀ i : Nat, (hi : i + d < m + 1) →
      f ⟨i, Nat.lt_of_le_of_lt (Nat.le_add_right i d) hi⟩ ≤ f ⟨i + d, hi⟩ := by
    intro d; induction d with
    | zero => intro i _; exact Nat.le_refl _
    | succ d ih =>
      intro i hi
      have hi' : i + d < m := Nat.lt_of_succ_lt_succ hi
      exact Nat.le_trans (ih i (Nat.lt_trans hi' (Nat.lt_succ_self m))) (hstep ⟨i + d, hi'⟩)
  have hba : a.val + (b.val - a.val) = b.val := Nat.add_sub_of_le hab
  have h := aux (b.val - a.val) a.val (hba.symm ▸ b.isLt)
  simpa [hba] using h

/-- Zero-Mathlib `Rat` nonnegativity / positivity closer for `Spec/*`. -/
macro "rat_positivity" : tactic =>
  `(tactic| repeat first
    | assumption | exact Rat.le_refl | exact ratSq_nonneg _ | exact rat_abs_nonneg _
    | exact Rat.natCast_nonneg | exact normSq_nonneg _
    | apply Rat.mul_nonneg | apply rat_mul_pos | apply rat_div_nonneg | apply rat_div_pos
    | apply Rat.add_nonneg | apply ratPow_nonneg | apply ratPow_pos | decide)

end

end LeanQbe.T.Examples.NumOpt.Spec
