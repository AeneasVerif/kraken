/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.NumOpt.Spec.L0.L0PwqDuality
import Init.Data.Rat.Lemmas
meta import LeanQbe.T.Native.Std3Guard

/-!
# `NumOpt.Spec.L0PwqPointwise`: Exact `C¹` Pointwise Calculus for Generalized PWQ Losses

Pure Tier-0 (`Init`-only, `0` Mathlib, `<= std3`) pointwise `C¹` calculus, global smoothness,
co-coercivity, sharp unclipped curvature lower bounds, and flat-top / linear-tail degeneracy
witnesses for generalized piecewise-quadratic (asymmetric expectile, rail-clipped Tobit, and
Huber-capped) losses over `ℚ` and every `[ArchimedeanField R]`:

1. **Exact `C¹` Derivative & Dual Feasibility:** `pwqPointDeriv`/`R`, `pwqPointDerivR_ofRat`,
   `pwqPointDeriv_zero`/`R`, `pwqPointDeriv_dualFeas`/`R`.
2. **Exact Fenchel–Young Equality & Global Convexity:** `pwq_fenchel_young_eq_deriv`/`_R`,
   `pwqPointLoss_subgrad_le`/`_R`.
3. **Global `wMax`-Smoothness, Lipschitz Derivative, & Co-Coercivity:**
   `pwqPointLoss_smooth_le`/`_R`, `pwqPointDeriv_mono_lip_R`, `pwqPointDeriv_lip`/`_R`,
   `pwqPointLoss_cocoercive`/`_R`.
4. **Sharp Curvature & Degeneracy Boundary:**
   - Unclipped quadratic growth (`pwqPointLoss_quad_growth_nonneg`/`_R`,
     `pwqPointLoss_quad_growth_nonpos`/`_R`, `pwqPointLoss_unclipped_quad_growth`/`_R`,
     `pwqPointLoss_expectile_quad_growth`/`_R`, `pwqPairCurv`, `pwqPointLoss_pairCurv_le`).
   - Zero-curvature degeneracy witnesses (`pwqPointLoss_tobit_zero_curv`/`_R`,
     `pwqPointLoss_huber_tail_zero_curv`/`_R`, `pwqPointLoss_huber_neg_tail_zero_curv`/`_R`).
-/

set_option autoImplicit false

universe u

namespace LeanQbe.T.Examples.NumOpt.Spec

open ArchimedeanField

/-! ## 0. Private Pure-Kernel `Rat` & `[ArchimedeanField R]` Micro-Kits -/

private local instance : Std.Associative (α := Rat) (· + ·) := ⟨Rat.add_assoc⟩
private local instance : Std.Commutative (α := Rat) (· + ·) := ⟨Rat.add_comm⟩
private local instance : Std.Associative (α := Rat) (· * ·) := ⟨Rat.mul_assoc⟩
private local instance : Std.Commutative (α := Rat) (· * ·) := ⟨Rat.mul_comm⟩
private local instance {R : Type u} [ArchimedeanField R] :
    Std.Associative (α := R) (· + ·) := ⟨add_assoc⟩
private local instance {R : Type u} [ArchimedeanField R] :
    Std.Commutative (α := R) (· + ·) := ⟨add_comm⟩
private local instance {R : Type u} [ArchimedeanField R] :
    Std.Associative (α := R) (· * ·) := ⟨mul_assoc⟩
private local instance {R : Type u} [ArchimedeanField R] :
    Std.Commutative (α := R) (· * ·) := ⟨mul_comm⟩

section RatMicroKit
private theorem r_tr {a b c : Rat} (h1 : a ≤ b) (h2 : b ≤ c) : a ≤ c := Rat.le_trans h1 h2
private theorem r_not_le {a b : Rat} (h : a < b) : ¬(b ≤ a) := Rat.not_le.mpr h
private theorem r_lt_of_not_le {a b : Rat} (h : ¬(b ≤ a)) : a < b := Rat.not_le.mp h
private theorem r_ne_gt {a b : Rat} (h : b < a) : a ≠ b :=
  fun heq => r_not_le h (heq ▸ Rat.le_refl)
private theorem r_neg_nn {a : Rat} (h : a ≤ 0) : 0 ≤ -a := by
  have h1 := Rat.neg_le_neg h; rwa [Rat.neg_zero] at h1
private theorem r_two_w_pos {w : Rat} (hw0 : 0 ≤ w) (hwne : w ≠ 0) : (0 : Rat) < 2 * w :=
  rat_mul_pos (by decide) (r_lt_of_not_le fun hle => hwne (Rat.le_antisymm hle hw0))
private theorem r_ml {a b c : Rat} (h : a ≤ b) (hc : 0 ≤ c) : c * a ≤ c * b :=
  Rat.mul_le_mul_of_nonneg_left h hc
private theorem r_mn {a b : Rat} (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ a * b := Rat.mul_nonneg ha hb
private theorem r_max_ge_l (a b : Rat) : a ≤ max a b := L0BwenProb.rat_max_ge_left a b
private theorem r_max_ge_r (a b : Rat) : b ≤ max a b := L0BwenProb.rat_max_ge_right a b
private theorem r_min_le_l (a b : Rat) : min a b ≤ a := by
  change (if a ≤ b then a else b) ≤ a; split
  · exact Rat.le_refl
  · exact Rat.le_of_lt (r_lt_of_not_le ‹_›)
private theorem r_min_le_r (a b : Rat) : min a b ≤ b := by
  change (if a ≤ b then a else b) ≤ b; split
  · assumption
  · exact Rat.le_refl
end RatMicroKit

section ArchMicroKit
variable {R : Type u} [ArchimedeanField R]
private theorem af_neg_zero : -(0 : R) = 0 :=
  add_left_cancel (c := 0) (by rw [add_neg_cancel, add_zero])
private theorem af_neg_neg (a : R) : -(-a) = a :=
  add_left_cancel (c := -a) (by rw [add_neg_cancel, neg_add_cancel])
private theorem af_neg_add (a b : R) : -(a + b) = -a + -b := add_left_cancel (c := a + b) (by
  rw [add_neg_cancel, show (a + b) + (-a + -b) = (a + -a) + (b + -b) by ac_rfl,
    add_neg_cancel, add_neg_cancel, add_zero])
private theorem af_sub_self (a : R) : a - a = 0 := by rw [sub_eq_add_neg, add_neg_cancel]
private theorem af_sub_zero (a : R) : a - 0 = a := by rw [sub_eq_add_neg, af_neg_zero, add_zero]
private theorem af_zero_sub (a : R) : 0 - a = -a := by rw [sub_eq_add_neg, zero_add]
private theorem af_neg_sub (a b : R) : -(a - b) = b - a := by
  rw [sub_eq_add_neg, af_neg_add, af_neg_neg, add_comm, ← sub_eq_add_neg]
private theorem af_sub_add_cancel (a b : R) : a - b + b = a := by
  rw [sub_eq_add_neg, add_assoc, neg_add_cancel, add_zero]
private theorem af_mul_sub (a b c : R) : a * (b - c) = a * b - a * c := by
  rw [sub_eq_add_neg, left_distrib, mul_neg, ← sub_eq_add_neg]
private theorem af_sub_mul (a b c : R) : (a - b) * c = a * c - b * c := by
  rw [sub_eq_add_neg, right_distrib, neg_mul, ← sub_eq_add_neg]
private theorem af_sq_neg (a : R) : sqR (-a) = sqR a := by
  unfold sqR; rw [neg_mul, mul_neg, af_neg_neg]
private theorem af_sq_sub (a b : R) : sqR (a - b) = sqR a - ofRat 2 * a * b + sqR b := by
  unfold sqR; rw [af_sub_mul, af_mul_sub, af_mul_sub, mul_comm b a]
  simp only [sub_eq_add_neg, af_neg_add, af_neg_neg]
  rw [show a * a + -(a * b) + (-(a * b) + b * b) = a * a + (-(a * b) + -(a * b)) + b * b by ac_rfl,
    ← af_neg_add, ← ArchimedeanGrind.ofRat_two_mul_gr (a * b), ← mul_assoc]
private theorem af_sq_add (a b : R) : sqR (a + b) = sqR a + ofRat 2 * a * b + sqR b := by
  have h := af_sq_sub a (-b)
  rwa [sub_eq_add_neg, af_neg_neg, mul_neg, sub_eq_add_neg, af_neg_neg, af_sq_neg] at h
private theorem af_not_le {a b : R} (h : a < b) : ¬(b ≤ a) := (lt_iff_le_not_le.mp h).2
private theorem af_lt_irrefl (a : R) : ¬(a < a) := fun h => af_not_le h (le_refl a)
private theorem af_lt_of_not_le {a b : R} (h : ¬(b ≤ a)) : a < b :=
  lt_iff_le_not_le.mpr ⟨(le_total a b).resolve_right h, h⟩
private theorem af_le_of_not_lt {a b : R} (h : ¬(b < a)) : a ≤ b := by
  by_cases hab : a ≤ b
  · exact hab
  · exact False.elim (h (af_lt_of_not_le hab))
private theorem af_ne_of_gt {a b : R} (h : b < a) : a ≠ b :=
  fun heq => af_not_le h (heq ▸ le_refl b)
private theorem af_lt_of_le_lt {a b c : R} (h1 : a ≤ b) (h2 : b < c) : a < c :=
  af_lt_of_not_le fun h => af_not_le h2 (le_trans h h1)
private theorem af_lt_of_lt_le {a b c : R} (h1 : a < b) (h2 : b ≤ c) : a < c :=
  af_lt_of_not_le fun h => af_not_le h1 (le_trans h2 h)
private theorem af_zero_div {b : R} (hb : b ≠ 0) : (0 : R) / b = 0 :=
  mul_right_cancel hb (by rw [div_mul_cancel hb, zero_mul])
private theorem af_add_le {a b c d : R} (h1 : a ≤ b) (h2 : c ≤ d) : a + c ≤ b + d :=
  le_trans (add_le_add_right h1 c) (add_le_add_left h2 b)
private theorem af_neg_le_neg {a b : R} (h : a ≤ b) : -b ≤ -a := by
  have h1 := add_le_add_right (add_le_add_left h (-a)) (-b)
  rwa [neg_add_cancel, zero_add, show -a + b + -b = -a + (b + -b) by ac_rfl,
    add_neg_cancel, add_zero] at h1
private theorem af_neg_nn {a : R} (h : a ≤ 0) : 0 ≤ -a := by
  have h1 := af_neg_le_neg h; rwa [af_neg_zero] at h1
private theorem af_neg_np {a : R} (h : 0 ≤ a) : -a ≤ 0 := by
  have h1 := af_neg_le_neg h; rwa [af_neg_zero] at h1
private theorem af_sub_le {a b c d : R} (h1 : a ≤ b) (h2 : d ≤ c) : a - c ≤ b - d := by
  rw [sub_eq_add_neg, sub_eq_add_neg]; exact af_add_le h1 (af_neg_le_neg h2)
private theorem af_sub_nn {a b : R} (h : b ≤ a) : 0 ≤ a - b := by
  have h1 := af_sub_le h (le_refl b); rwa [af_sub_self] at h1
private theorem af_le_of_sub_nn {a b : R} (h : 0 ≤ a - b) : b ≤ a := by
  have h1 := add_le_add_right h b; rwa [zero_add, af_sub_add_cancel] at h1
private theorem af_sub_le_iff {a b c : R} : a - b ≤ c ↔ a ≤ c + b :=
  ⟨fun h => by have h1 := add_le_add_right h b; rwa [af_sub_add_cancel] at h1,
   fun h => by have h1 := add_le_add_right h (-b); rwa [← sub_eq_add_neg, add_assoc,
     add_neg_cancel, add_zero] at h1⟩
private theorem af_half_two : ofRat (R := R) (1 / 2) * ofRat 2 = ofRat 1 := by
  rw [← ofRat_mul]
  exact congrArg ofRat (by rw [Rat.div_def, Rat.one_mul, Rat.inv_mul_cancel 2 (by decide)])
private theorem af_ofRat_min (a b : Rat) :
    ofRat (R := R) (min a b) = minR (ofRat a) (ofRat b) := by
  classical
  change ofRat (if a ≤ b then a else b) = if ofRat a ≤ ofRat b then ofRat a else ofRat b
  by_cases h : a ≤ b
  · simp [h, ofRat_le (R := R) h]
  · have hR : ¬(ofRat (R := R) a ≤ ofRat b) := fun hr => h ((ofRat_le_iff (R := R)).mp hr)
    simp [h, hR]
private theorem af_ofRat_max (a b : Rat) :
    ofRat (R := R) (max a b) = maxR (ofRat a) (ofRat b) := by
  classical
  change ofRat (if a ≤ b then b else a) = if ofRat a ≤ ofRat b then ofRat b else ofRat a
  by_cases h : a ≤ b
  · simp [h, ofRat_le (R := R) h]
  · have hR : ¬(ofRat (R := R) a ≤ ofRat b) := fun hr => h ((ofRat_le_iff (R := R)).mp hr)
    simp [h, hR]
private theorem af_neg_minR (a b : R) : -minR (-a) (-b) = maxR a b := by
  classical unfold minR maxR
  by_cases h : -a ≤ -b
  · have hba : b ≤ a := by have h1 := af_neg_le_neg h; rwa [af_neg_neg, af_neg_neg] at h1
    by_cases hab : a ≤ b
    · have heq := le_antisymm hab hba; subst heq; simp [h, le_refl, af_neg_neg]
    · simp [h, hab, af_neg_neg]
  · have hab : a ≤ b := le_of_lt (af_lt_of_not_le fun hba => h (af_neg_le_neg hba))
    simp [h, hab, af_neg_neg]
private theorem af_le_minR {a b c : R} (ha : c ≤ a) (hb : c ≤ b) : c ≤ minR a b := by
  classical unfold minR; split <;> assumption
private theorem af_minR_eq_left {a b : R} (h : a ≤ b) : minR a b = a := by
  classical unfold minR; simp [h]
private theorem af_minR_eq_right {a b : R} (h : b ≤ a) : minR a b = b := by
  classical unfold minR
  by_cases hab : a ≤ b
  · simp [le_antisymm hab h]
  · simp [hab]
private theorem af_quad_sub_lin_eq {w : Rat} (hwne : w ≠ 0) (d : Rat) (u : R) :
    ofRat (1 / 2) * ofRat w * sqR u - (ofRat d * u - ofRat (ratSq d / (2 * w))) =
      sqR (ofRat w * u - ofRat d) / ofRat (2 * w) := by
  have h2w_ne : (2 * w : Rat) ≠ 0 := fun h => hwne (by
    have h1 := congrArg (· / 2) h
    rw [Rat.mul_comm, Rat.div_def, Rat.mul_assoc, Rat.mul_inv_cancel 2 (by decide),
      Rat.mul_one, Rat.div_def, Rat.zero_mul] at h1; exact h1)
  have h2wR_ne : ofRat (R := R) (2 * w) ≠ 0 := fun h => h2w_ne (ofRat_eq_zero_iff.mp h)
  apply mul_right_cancel h2wR_ne
  rw [div_mul_cancel h2wR_ne, af_sub_mul, af_sub_mul, ofRat_div _ _ h2w_ne, div_mul_cancel h2wR_ne,
    ofRat_sq, ofRat_mul]
  have h1 : ofRat (R := R) (1 / 2) * ofRat w * sqR u * (ofRat 2 * ofRat w) =
      sqR (ofRat w * u) := by
    unfold sqR
    rw [show ofRat (R := R) (1 / 2) * ofRat w * (u * u) * (ofRat 2 * ofRat w) =
        (ofRat (1 / 2) * ofRat 2) * (ofRat w * u * (ofRat w * u)) by ac_rfl, af_half_two, one_mul]
  have h2 : sqR (ofRat (R := R) w * u - ofRat d) =
      sqR (ofRat w * u) - ofRat d * u * (ofRat 2 * ofRat w) + sqR (ofRat d) := by
    rw [af_sq_sub, show ofRat (R := R) 2 * (ofRat w * u) * ofRat d =
      ofRat d * u * (ofRat 2 * ofRat w) by ac_rfl]
  rw [h1, h2]; simp only [sub_eq_add_neg, af_neg_add, af_neg_neg]; ac_rfl
private theorem af_quad_taylor (w u u' : R) :
    ofRat (1 / 2) * w * sqR u' =
      ofRat (1 / 2) * w * sqR u + (w * u) * (u' - u) + ofRat (1 / 2) * w * sqR (u' - u) := by
  rw [af_sq_sub, left_distrib, af_mul_sub (ofRat (1 / 2) * w), af_mul_sub (w * u)]
  have h2 : ofRat (R := R) (1 / 2) * w * (ofRat 2 * u' * u) = w * u * u' := by
    rw [show ofRat (R := R) (1 / 2) * w * (ofRat 2 * u' * u) =
        (ofRat (1 / 2) * ofRat 2) * (w * u * u') by ac_rfl, af_half_two, one_mul]
  have hsum : ofRat (R := R) (1 / 2) * w * sqR u + ofRat (1 / 2) * w * sqR u = w * u * u := by
    rw [← ArchimedeanGrind.ofRat_two_mul_gr,
      show ofRat (R := R) 2 * (ofRat (1 / 2) * w * sqR u) =
        (ofRat (1 / 2) * ofRat 2) * (w * sqR u) by ac_rfl, af_half_two, one_mul]; unfold sqR; ac_rfl
  rw [h2]; simp only [sub_eq_add_neg]
  rw [show ofRat (R := R) (1 / 2) * w * sqR u + (w * u * u' + -(w * u * u)) +
        (ofRat (1 / 2) * w * sqR u' + -(w * u * u') + ofRat (1 / 2) * w * sqR u) =
      ofRat (1 / 2) * w * sqR u' +
        ((ofRat (1 / 2) * w * sqR u + ofRat (1 / 2) * w * sqR u) + -(w * u * u)) +
        (w * u * u' + -(w * u * u')) by ac_rfl, hsum, add_neg_cancel, add_neg_cancel,
    add_zero, add_zero]
end ArchMicroKit

/-! ## 1. Exact `C¹` Pointwise Derivative, Dual Feasibility, & Fenchel–Young Equality -/

/-- One-sided derivative of `pwqHalfLoss` over `ℚ` (`u ≥ 0`). -/
@[expose] public def pwqHalfDeriv (w : Rat) (cap : Option Rat) (u : Rat) : Rat :=
  if w = 0 then 0 else match cap with
    | none => w * u
    | some d => min (w * u) d

/-- One-sided derivative of `pwqHalfLossR` over `[ArchimedeanField R]` (`u ≥ 0`). -/
@[expose] public noncomputable def pwqHalfDerivR {R : Type u} [ArchimedeanField R]
    (w : Rat) (cap : Option Rat) (u : R) : R :=
  open Classical in if w = 0 then 0 else match cap with
    | none => ofRat w * u
    | some d => minR (ofRat w * u) (ofRat d)

/-- Exact `C¹` derivative `f_i'(r)` of `pwqPointLoss` over `ℚ`. -/
@[expose] public def pwqPointDeriv (wp wn : Rat) (dLo dHi : Option Rat) (r : Rat) : Rat :=
  if 0 ≤ r then
    if wp = 0 then 0 else match dHi with | none => wp * r | some d => min (wp * r) d
  else
    if wn = 0 then 0 else match dLo with | none => wn * r | some d => max (wn * r) d

/-- Exact `C¹` derivative `f_i'(r)` of `pwqPointLossR` over `[ArchimedeanField R]`. -/
@[expose] public noncomputable def pwqPointDerivR {R : Type u} [ArchimedeanField R]
    (wp wn : Rat) (dLo dHi : Option Rat) (r : R) : R :=
  open Classical in
  if 0 ≤ r then
    if wp = 0 then 0
    else match dHi with | none => ofRat wp * r | some d => minR (ofRat wp * r) (ofRat d)
  else
    if wn = 0 then 0
    else match dLo with | none => ofRat wn * r | some d => maxR (ofRat wn * r) (ofRat d)

/-- Pointwise predicate that `r : ℚ` lies in the unclipped quadratic region of the channel. -/
@[expose] public def PwqUnclipped (wp wn : Rat) (dLo dHi : Option Rat) (r : Rat) : Prop :=
  if 0 ≤ r then hiSat dHi (wp * r) else loSat dLo (wn * r)

/-- Pointwise predicate that `r : R` lies in the unclipped quadratic region of the channel. -/
@[expose] public def PwqUnclippedR {R : Type u} [ArchimedeanField R]
    (wp wn : Rat) (dLo dHi : Option Rat) (r : R) : Prop :=
  open Classical in if 0 ≤ r then hiSatR dHi (ofRat wp * r) else loSatR dLo (ofRat wn * r)

/-- Boolean upper-bound test for computable per-pair curvature classification. -/
@[expose] public def optHiSatB (cap : Option Rat) (x : Rat) : Bool :=
  match cap with | none => true | some d => decide (x ≤ d)

/-- Boolean lower-bound test for computable per-pair curvature classification. -/
@[expose] public def optLoSatB (cap : Option Rat) (x : Rat) : Bool :=
  match cap with | none => true | some d => decide (d ≤ x)

/-- Computable per-pair pointwise curvature weight capturing positive quad (`wp`), negative quad
(`wn`), cross-origin unclipped expectile/Huber (`min wp wn`), and flat-top / linear-tail (`0`). -/
@[expose] public def pwqPairCurv (wp wn : Rat) (dLo dHi : Option Rat) (r r' : Rat) : Rat :=
  let u1 := if 0 ≤ r then optHiSatB dHi (wp * r) else optLoSatB dLo (wn * r)
  let u2 := if 0 ≤ r' then optHiSatB dHi (wp * r') else optLoSatB dLo (wn * r')
  if decide (0 ≤ r) && decide (0 ≤ r') && optHiSatB dHi (wp * r) && optHiSatB dHi (wp * r') then
    wp
  else if decide (r ≤ 0) && decide (r' ≤ 0) && optLoSatB dLo (wn * r) && optLoSatB dLo (wn * r')
      then wn
  else if u1 && u2 then min wp wn
  else 0

section PointwiseC1Theory
variable {R : Type u} [ArchimedeanField R]

private theorem pwqPointLossR_rat_eq (wp wn : Rat) (dLo dHi : Option Rat) (r : Rat) :
    pwqPointLossR (R := Rat) wp wn dLo dHi r = pwqPointLoss wp wn dLo dHi r :=
  pwqPointLossR_ofRat (R := Rat) wp wn dLo dHi r

private theorem pwqPointConjR_rat_eq (wp wn : Rat) (θ : Rat) :
    pwqPointConjR (R := Rat) wp wn θ = pwqPointConj wp wn θ :=
  pwqPointConjR_ofRat (R := Rat) wp wn θ

private theorem absR_rat_eq (x : Rat) : absR (R := Rat) x = x.abs :=
  (ofRat_abs (R := Rat) x).symm

private theorem pwqPointDerivR_pos_branch (wp wn : Rat) (dLo dHi : Option Rat) {r : R}
    (hr : 0 ≤ r) : pwqPointDerivR wp wn dLo dHi r = pwqHalfDerivR wp dHi r := by
  classical unfold pwqPointDerivR pwqHalfDerivR; simp [hr]

private theorem pwqPointDerivR_neg_branch (wp wn : Rat) (dLo dHi : Option Rat) {r : R}
    (hr : ¬(0 ≤ r)) :
    pwqPointDerivR wp wn dLo dHi r = -pwqHalfDerivR wn (dLo.map (- ·)) (-r) := by
  classical unfold pwqPointDerivR pwqHalfDerivR
  simp only [hr, ↓reduceIte]
  by_cases hw : wn = 0
  · simp [hw, af_neg_zero]
  · simp only [hw, ↓reduceIte]
    cases dLo with
    | none => simp [mul_neg, af_neg_neg]
    | some dl =>
      change maxR (ofRat wn * r) (ofRat dl) = -minR (ofRat wn * (-r)) (ofRat (-dl))
      rw [mul_neg, ofRat_neg, af_neg_minR]

public theorem pwqPointDerivR_ofRat (wp wn : Rat) (dLo dHi : Option Rat) (r : Rat) :
    pwqPointDerivR (R := R) wp wn dLo dHi (ofRat r) = ofRat (pwqPointDeriv wp wn dLo dHi r) := by
  classical unfold pwqPointDerivR pwqPointDeriv
  by_cases hr : 0 ≤ r
  · simp only [hr, ofRat_nonneg (R := R) hr, ↓reduceIte]
    by_cases hw : wp = 0
    · simp [hw, ofRat_zero]
    · simp only [hw, ↓reduceIte]
      cases dHi with
      | none => rw [ofRat_mul]
      | some d => rw [af_ofRat_min, ofRat_mul]
  · have hrR : ¬((0 : R) ≤ ofRat r) := fun h =>
      hr ((ofRat_le_iff (R := R)).mp (by rwa [ofRat_zero]))
    simp only [hr, hrR, ↓reduceIte]
    by_cases hw : wn = 0
    · simp [hw, ofRat_zero]
    · simp only [hw, ↓reduceIte]
      cases dLo with
      | none => rw [ofRat_mul]
      | some d => rw [af_ofRat_max, ofRat_mul]

private theorem pwqPointDerivR_rat_eq (wp wn : Rat) (dLo dHi : Option Rat) (r : Rat) :
    pwqPointDerivR (R := Rat) wp wn dLo dHi r = pwqPointDeriv wp wn dLo dHi r :=
  pwqPointDerivR_ofRat (R := Rat) wp wn dLo dHi r

private theorem pwqHalfDerivR_nonneg {w : Rat} {cap : Option Rat} {u : R}
    (hw : 0 ≤ w) (hcap : match cap with | none => True | some d => 0 ≤ d) (hu : 0 ≤ u) :
    0 ≤ pwqHalfDerivR w cap u := by
  classical unfold pwqHalfDerivR
  by_cases hw0 : w = 0
  · simp [hw0, le_refl]
  · simp only [hw0, ↓reduceIte]
    cases cap with
    | none => exact mul_nonneg (ofRat_nonneg hw) hu
    | some d => exact af_le_minR (mul_nonneg (ofRat_nonneg hw) hu) (ofRat_nonneg hcap)

private theorem pwqHalfDerivR_le_mul {w : Rat} {cap : Option Rat} {u : R} :
    pwqHalfDerivR w cap u ≤ ofRat w * u := by
  classical unfold pwqHalfDerivR
  by_cases hw0 : w = 0
  · simp [hw0, ofRat_zero, zero_mul, le_refl]
  · simp only [hw0, ↓reduceIte]
    cases cap with
    | none => exact le_refl _
    | some d => exact minR_le_left _ _

private theorem pwqHalfDerivR_hiSat {w : Rat} {cap : Option Rat} {u : R}
    (hz : w = 0 → cap = some 0) : hiSatR cap (pwqHalfDerivR w cap u) := by
  classical unfold pwqHalfDerivR
  by_cases hw0 : w = 0
  · rw [hz hw0]; simp [hw0, hiSatR, ofRat_zero, le_refl]
  · simp only [hw0, ↓reduceIte]
    cases cap with
    | none => trivial
    | some d => exact minR_le_right _ _

public theorem pwqPointDerivR_zero {wp wn : Rat} {dLo dHi : Option Rat}
    (hv : PwqChannelValid wp wn dLo dHi) :
    pwqPointDerivR (R := R) wp wn dLo dHi 0 = 0 := by
  rw [pwqPointDerivR_pos_branch wp wn dLo dHi (le_refl 0)]
  classical unfold pwqHalfDerivR
  by_cases hw : wp = 0
  · simp [hw]
  · simp only [hw, ↓reduceIte]
    cases hd : dHi with
    | none => exact mul_zero _
    | some d =>
      have hd0 := hv.2.2.2.1; rw [hd] at hd0
      rw [mul_zero]; exact af_minR_eq_left (ofRat_nonneg hd0)

public theorem pwqPointDeriv_zero {wp wn : Rat} {dLo dHi : Option Rat}
    (hv : PwqChannelValid wp wn dLo dHi) : pwqPointDeriv wp wn dLo dHi 0 = 0 := by
  rw [← pwqPointDerivR_rat_eq]; exact pwqPointDerivR_zero (R := Rat) hv

private theorem pwqPointDerivR_nonneg_of_nonneg {wp wn : Rat} {dLo dHi : Option Rat}
    (hv : PwqChannelValid wp wn dLo dHi) {r : R} (hr : 0 ≤ r) :
    0 ≤ pwqPointDerivR wp wn dLo dHi r := by
  rw [pwqPointDerivR_pos_branch wp wn dLo dHi hr]
  exact pwqHalfDerivR_nonneg hv.1 hv.2.2.2.1 hr

private theorem pwqPointDerivR_nonpos_of_nonpos {wp wn : Rat} {dLo dHi : Option Rat}
    (hv : PwqChannelValid wp wn dLo dHi) {r : R} (hr : r ≤ 0) :
    pwqPointDerivR wp wn dLo dHi r ≤ 0 := by
  by_cases h0 : 0 ≤ r
  · rw [le_antisymm hr h0, pwqPointDerivR_zero hv]; exact le_refl 0
  · rw [pwqPointDerivR_neg_branch wp wn dLo dHi h0]
    refine af_neg_np (pwqHalfDerivR_nonneg hv.2.1 ?_ (af_neg_nn hr))
    cases hd : dLo with
    | none => trivial
    | some dl => have hdl := hv.2.2.1; rw [hd] at hdl; exact r_neg_nn hdl

/-- **Dual Feasibility of the Exact Derivative (`[ArchimedeanField R]`):** -/
public theorem pwqPointDerivR_dualFeas {wp wn : Rat} {dLo dHi : Option Rat}
    (hv : PwqChannelValid wp wn dLo dHi) (r : R) :
    pwqDualFeasR dLo dHi (pwqPointDerivR wp wn dLo dHi r) := by
  by_cases hr : 0 ≤ r
  · have hnn := pwqPointDerivR_nonneg_of_nonneg hv hr
    refine ⟨?_, ?_⟩
    · cases hd : dLo with
      | none => trivial
      | some dl =>
        have hdl := hv.2.2.1; rw [hd] at hdl
        have hdlR : ofRat (R := R) dl ≤ 0 := by rw [← ofRat_zero (R := R)]; exact ofRat_le hdl
        exact le_trans hdlR (by rwa [hd] at hnn)
    · rw [pwqPointDerivR_pos_branch wp wn dLo dHi hr]
      exact pwqHalfDerivR_hiSat hv.2.2.2.2.1
  · have hrn : r ≤ 0 := le_of_lt (af_lt_of_not_le hr)
    have hnp := pwqPointDerivR_nonpos_of_nonpos hv hrn
    refine ⟨?_, ?_⟩
    · rw [pwqPointDerivR_neg_branch wp wn dLo dHi hr]
      have hz : wn = 0 → dLo.map (- ·) = some 0 := fun h0 => by rw [hv.2.2.2.2.2 h0]; rfl
      have hhi := pwqHalfDerivR_hiSat (R := R) (u := -r) hz
      cases hd : dLo with
      | none => trivial
      | some dl =>
        rw [hd] at hhi
        have hle : pwqHalfDerivR (R := R) wn (some (-dl)) (-r) ≤ -ofRat dl := by
          simpa [hiSatR, ofRat_neg] using hhi
        have hn := af_neg_le_neg hle; rwa [af_neg_neg] at hn
    · cases hd : dHi with
      | none => trivial
      | some dh =>
        have hdh := hv.2.2.2.1; rw [hd] at hdh
        exact le_trans (by rwa [hd] at hnp) (ofRat_nonneg hdh)

/-- **Dual Feasibility of the Exact Derivative (`ℚ`):** -/
public theorem pwqPointDeriv_dualFeas {wp wn : Rat} {dLo dHi : Option Rat}
    (hv : PwqChannelValid wp wn dLo dHi) (r : Rat) :
    pwqDualFeas dLo dHi (pwqPointDeriv wp wn dLo dHi r) := by
  rw [← pwqDualFeasR_ofRat_iff (R := Rat), ← pwqPointDerivR_rat_eq]
  exact pwqPointDerivR_dualFeas (R := Rat) hv r

private theorem pwqHalfLossR_fenchel_eq {w : Rat} {cap : Option Rat} {u : R}
    (hw : 0 ≤ w) :
    let t := pwqHalfDerivR w cap u
    pwqHalfLossR w cap u + (if w = 0 then 0 else sqR t / ofRat (2 * w)) = u * t := by
  classical intro t
  by_cases hw0 : w = 0
  · dsimp only [t]; unfold pwqHalfLossR pwqHalfDerivR; simp [hw0, add_zero, mul_zero]
  · have h2wPos : (0 : R) < ofRat (2 * w) := ofRat_pos (r_two_w_pos hw hw0)
    have h2wNe := af_ne_of_gt h2wPos
    have hquad_eq : ofRat (1 / 2) * ofRat w * sqR u + sqR (ofRat w * u) / ofRat (2 * w) =
        u * (ofRat w * u) := by
      apply mul_right_cancel h2wNe
      rw [right_distrib, div_mul_cancel h2wNe, ofRat_mul]
      unfold sqR
      rw [show ofRat (R := R) (1 / 2) * ofRat w * (u * u) * (ofRat 2 * ofRat w) =
          (ofRat (1 / 2) * ofRat 2) * (ofRat w * u * (ofRat w * u)) by ac_rfl,
        af_half_two, one_mul,
        show u * (ofRat w * u) * (ofRat 2 * ofRat w) =
          ofRat 2 * (ofRat w * u * (ofRat w * u)) by ac_rfl,
        ArchimedeanGrind.ofRat_two_mul_gr]
    dsimp only [t]; unfold pwqHalfLossR pwqHalfDerivR; simp only [hw0, ↓reduceIte]
    cases cap with
    | none => exact hquad_eq
    | some d =>
      by_cases hle : ofRat (R := R) w * u ≤ ofRat d
      · simp only [hle, ↓reduceIte, af_minR_eq_left hle]; exact hquad_eq
      · have hgt := le_of_lt (af_lt_of_not_le hle)
        simp only [hle, ↓reduceIte, af_minR_eq_right hgt]
        rw [ofRat_div _ _ (r_ne_gt (r_two_w_pos hw hw0)), ofRat_sq, af_sub_add_cancel, mul_comm]

/-- **Exact Fenchel–Young Equality at `f_i'(r)` (`[ArchimedeanField R]`):** -/
public theorem pwq_fenchel_young_eq_deriv_R {wp wn : Rat} {dLo dHi : Option Rat}
    (hv : PwqChannelValid wp wn dLo dHi) (r : R) :
    pwqPointLossR wp wn dLo dHi r +
      pwqPointConjR wp wn (pwqPointDerivR wp wn dLo dHi r) =
      r * pwqPointDerivR wp wn dLo dHi r := by
  classical
  by_cases hr : 0 ≤ r
  · have hloss : pwqPointLossR wp wn dLo dHi r = pwqHalfLossR wp dHi r := by
      unfold pwqPointLossR; simp [hr]
    have hderiv := pwqPointDerivR_pos_branch wp wn dLo dHi hr
    have hnn := pwqHalfDerivR_nonneg hv.1 hv.2.2.2.1 hr
    have hconj : pwqPointConjR wp wn (pwqHalfDerivR wp dHi r) =
        if wp = 0 then 0 else sqR (pwqHalfDerivR wp dHi r) / ofRat (2 * wp) := by
      unfold pwqPointConjR
      by_cases hp : 0 < pwqHalfDerivR wp dHi r
      · simp [hp]
      · have hz : pwqHalfDerivR wp dHi r = 0 := le_antisymm (af_le_of_not_lt hp) hnn
        rw [hz]; simp only [af_lt_irrefl, ↓reduceIte]
        by_cases hw : wp = 0
        · simp [hw]
        · simp only [hw, ↓reduceIte]
          have h2wNe := af_ne_of_gt (ofRat_pos (R := R) (r_two_w_pos hv.1 hw))
          unfold sqR; rw [mul_zero, af_zero_div h2wNe]
    rw [hloss, hderiv, hconj]; exact pwqHalfLossR_fenchel_eq hv.1
  · have hloss : pwqPointLossR wp wn dLo dHi r = pwqHalfLossR wn (dLo.map (- ·)) (-r) := by
      unfold pwqPointLossR; simp [hr]
    have hderiv := pwqPointDerivR_neg_branch wp wn dLo dHi hr
    have hrn : r ≤ 0 := le_of_lt (af_lt_of_not_le hr)
    have hcap : match dLo.map (- ·) with | none => True | some d => 0 ≤ d := by
      cases hd : dLo with
      | none => trivial
      | some dl => have hdl := hv.2.2.1; rw [hd] at hdl; exact r_neg_nn hdl
    let s := pwqHalfDerivR (R := R) wn (dLo.map (- ·)) (-r)
    have hsnn : 0 ≤ s := pwqHalfDerivR_nonneg hv.2.1 hcap (af_neg_nn hrn)
    have hconj : pwqPointConjR wp wn (-s) =
        if wn = 0 then 0 else sqR s / ofRat (2 * wn) := by
      unfold pwqPointConjR
      by_cases hp : 0 < s
      · have hneg : -s < 0 := af_lt_of_not_le fun h0 =>
          af_not_le hp (by have h1 := af_neg_le_neg h0; rwa [af_neg_neg, af_neg_zero] at h1)
        have hnotpos : ¬((0 : R) < -s) := fun h =>
          af_not_le (af_lt_of_lt_le h (le_of_lt hneg)) (le_refl 0)
        simp only [hnotpos, hneg, ↓reduceIte, af_sq_neg]
      · have hz : s = 0 := le_antisymm (af_le_of_not_lt hp) hsnn
        rw [hz, af_neg_zero]; simp only [af_lt_irrefl, ↓reduceIte]
        by_cases hw : wn = 0
        · simp [hw]
        · simp only [hw, ↓reduceIte]
          have h2wNe := af_ne_of_gt (ofRat_pos (R := R) (r_two_w_pos hv.2.1 hw))
          unfold sqR; rw [mul_zero, af_zero_div h2wNe]
    have hprod : r * (-s) = (-r) * s := by rw [mul_neg, neg_mul]
    rw [hloss, hderiv]
    change pwqHalfLossR wn (dLo.map (- ·)) (-r) + pwqPointConjR wp wn (-s) = r * (-s)
    rw [hconj, hprod]; exact pwqHalfLossR_fenchel_eq hv.2.1

/-- **Exact Fenchel–Young Equality at `f_i'(r)` (`ℚ`):** -/
public theorem pwq_fenchel_young_eq_deriv {wp wn : Rat} {dLo dHi : Option Rat}
    (hv : PwqChannelValid wp wn dLo dHi) (r : Rat) :
    pwqPointLoss wp wn dLo dHi r +
      pwqPointConj wp wn (pwqPointDeriv wp wn dLo dHi r) =
      r * pwqPointDeriv wp wn dLo dHi r := by
  have h := pwq_fenchel_young_eq_deriv_R (R := Rat) hv r
  rwa [pwqPointLossR_rat_eq, pwqPointConjR_rat_eq, pwqPointDerivR_rat_eq] at h

/-- **Global First-Order Convexity (`[ArchimedeanField R]`):** -/
public theorem pwqPointLoss_subgrad_le_R {wp wn : Rat} {dLo dHi : Option Rat}
    (hv : PwqChannelValid wp wn dLo dHi) (r r' : R) :
    pwqPointLossR wp wn dLo dHi r +
      pwqPointDerivR wp wn dLo dHi r * (r' - r) ≤
      pwqPointLossR wp wn dLo dHi r' := by
  let θ := pwqPointDerivR (R := R) wp wn dLo dHi r
  have hfy := pwq_fenchel_young_R hv r' θ (pwqPointDerivR_dualFeas hv r)
  have heq := pwq_fenchel_young_eq_deriv_R hv r
  have hconj : pwqPointConjR wp wn θ = r * θ - pwqPointLossR wp wn dLo dHi r := by
    apply add_left_cancel (c := pwqPointLossR wp wn dLo dHi r)
    rw [heq, sub_eq_add_neg,
      show pwqPointLossR wp wn dLo dHi r + (r * θ + -pwqPointLossR wp wn dLo dHi r) =
        (pwqPointLossR wp wn dLo dHi r + -pwqPointLossR wp wn dLo dHi r) + r * θ by ac_rfl,
      add_neg_cancel, zero_add]
  have hlhs : θ * r' - pwqPointConjR wp wn θ =
      pwqPointLossR wp wn dLo dHi r + θ * (r' - r) := by
    rw [hconj, af_mul_sub, mul_comm θ r]
    simp only [sub_eq_add_neg, af_neg_add, af_neg_neg]; ac_rfl
  rwa [hlhs] at hfy

/-- **Global First-Order Convexity (`ℚ`):** -/
public theorem pwqPointLoss_subgrad_le {wp wn : Rat} {dLo dHi : Option Rat}
    (hv : PwqChannelValid wp wn dLo dHi) (r r' : Rat) :
    pwqPointLoss wp wn dLo dHi r +
      pwqPointDeriv wp wn dLo dHi r * (r' - r) ≤
      pwqPointLoss wp wn dLo dHi r' := by
  have h := pwqPointLoss_subgrad_le_R (R := Rat) hv r r'
  rwa [pwqPointLossR_rat_eq, pwqPointLossR_rat_eq, pwqPointDerivR_rat_eq] at h

/-! ## 2. Global `wMax`-Smoothness, Lipschitz Derivative, & Co-Coercivity -/

private theorem pwqHalfLossR_smooth_le {w : Rat} {cap : Option Rat} {u u' : R}
    (hw : 0 ≤ w) :
    pwqHalfLossR w cap u' ≤
      pwqHalfLossR w cap u + pwqHalfDerivR w cap u * (u' - u) +
        ofRat (1 / 2) * ofRat w * sqR (u' - u) := by
  classical
  by_cases hw0 : w = 0
  · unfold pwqHalfLossR pwqHalfDerivR
    simp [hw0, ofRat_zero, zero_mul, mul_zero, add_zero, le_refl]
  · have hq_le : pwqHalfLossR (R := R) w cap u' ≤ ofRat (1 / 2) * ofRat w * sqR u' := by
      unfold pwqHalfLossR; simp only [hw0, ↓reduceIte]
      cases cap with
      | none => exact le_refl _
      | some d =>
        by_cases hle : ofRat (R := R) w * u' ≤ ofRat d
        · simp [hle, le_refl]
        · simp only [hle, ↓reduceIte]; apply af_le_of_sub_nn; rw [af_quad_sub_lin_eq hw0 d u']
          exact div_nonneg (sq_nonneg _) (ofRat_pos (r_two_w_pos hw hw0))
    have hquad_branch : ∀ (_hEqL : pwqHalfLossR (R := R) w cap u = ofRat (1 / 2) * ofRat w * sqR u)
        (_hEqD : pwqHalfDerivR (R := R) w cap u = ofRat w * u),
        pwqHalfLossR w cap u' ≤
          pwqHalfLossR w cap u + pwqHalfDerivR w cap u * (u' - u) +
            ofRat (1 / 2) * ofRat w * sqR (u' - u) := by
      intro hEqL hEqD; rw [hEqL, hEqD, ← af_quad_taylor]; exact hq_le
    cases cap with
    | none =>
      exact hquad_branch (by unfold pwqHalfLossR; simp [hw0]) (by unfold pwqHalfDerivR; simp [hw0])
    | some d =>
      by_cases hu : ofRat (R := R) w * u ≤ ofRat d
      · exact hquad_branch (by unfold pwqHalfLossR; simp [hw0, hu])
          (by unfold pwqHalfDerivR; simp [hw0, af_minR_eq_left hu])
      · have hugt := af_lt_of_not_le hu
        have hLu : pwqHalfLossR (R := R) w (some d) u =
            ofRat d * u - ofRat (ratSq d / (2 * w)) := by
          unfold pwqHalfLossR; simp [hw0, hu]
        have hDu : pwqHalfDerivR (R := R) w (some d) u = ofRat d := by
          unfold pwqHalfDerivR; simp [hw0, af_minR_eq_right (le_of_lt hugt)]
        have hlin_id : ofRat (R := R) d * u - ofRat (ratSq d / (2 * w)) + ofRat d * (u' - u) =
            ofRat d * u' - ofRat (ratSq d / (2 * w)) := by
          rw [af_mul_sub]; simp only [sub_eq_add_neg]
          rw [show ofRat (R := R) d * u + -ofRat (ratSq d / (2 * w)) +
                (ofRat d * u' + -(ofRat d * u)) =
              (ofRat d * u + -(ofRat d * u)) +
                (ofRat d * u' + -ofRat (ratSq d / (2 * w))) by ac_rfl,
            add_neg_cancel, zero_add]
        rw [hLu, hDu, hlin_id]
        by_cases hu' : ofRat (R := R) w * u' ≤ ofRat d
        · have hLu' : pwqHalfLossR (R := R) w (some d) u' =
              ofRat (1 / 2) * ofRat w * sqR u' := by
            unfold pwqHalfLossR; simp [hw0, hu']
          rw [hLu']
          rw [add_comm (ofRat (R := R) d * u' - ofRat (ratSq d / (2 * w)))]
          apply af_sub_le_iff.mp
          rw [af_quad_sub_lin_eq hw0 d u']
          have h2wPos : (0 : R) < ofRat (2 * w) := ofRat_pos (r_two_w_pos hw hw0)
          rw [div_le_iff h2wPos]
          have hrhs : ofRat (R := R) (1 / 2) * ofRat w * sqR (u' - u) * ofRat (2 * w) =
              sqR (ofRat w * (u - u')) := by
            rw [ofRat_mul, show sqR (u' - u) = sqR (u - u') by rw [← af_neg_sub u' u, af_sq_neg]]
            unfold sqR
            rw [show ofRat (R := R) (1 / 2) * ofRat w * ((u - u') * (u - u')) *
                  (ofRat 2 * ofRat w) =
                (ofRat (1 / 2) * ofRat 2) *
                  (ofRat w * (u - u') * (ofRat w * (u - u'))) by ac_rfl,
              af_half_two, one_mul]
          rw [hrhs, ← af_sq_neg (ofRat w * u' - ofRat d), af_neg_sub]
          refine sqR_le_sqR_of_absR_le ?_
          have hnn1 : 0 ≤ ofRat (R := R) d - ofRat w * u' := af_sub_nn hu'
          have hle1 : ofRat (R := R) d - ofRat w * u' ≤ ofRat w * (u - u') := by
            rw [af_mul_sub]; exact af_sub_le (le_of_lt hugt) (le_refl _)
          rw [absR_of_nonneg hnn1, absR_of_nonneg (le_trans hnn1 hle1)]; exact hle1
        · have hLu' : pwqHalfLossR (R := R) w (some d) u' =
              ofRat d * u' - ofRat (ratSq d / (2 * w)) := by
            unfold pwqHalfLossR; simp [hw0, hu']
          rw [hLu']
          have hnn := mul_nonneg (mul_nonneg (le_of_lt (ofRat_half_pos (R := R)))
            (ofRat_nonneg hw)) (sq_nonneg (u' - u))
          have h := add_le_add_left hnn (ofRat d * u' - ofRat (ratSq d / (2 * w)))
          rwa [add_zero] at h

/-- **Global `wMax`-Smoothness (`[ArchimedeanField R]`):**
Uniform across symmetric, asymmetric expectile, Tobit (`wn = 0`), and Huber-capped channels! -/
public theorem pwqPointLoss_smooth_le_R {wp wn : Rat} {dLo dHi : Option Rat}
    (hv : PwqChannelValid wp wn dLo dHi) (r r' : R) :
    pwqPointLossR wp wn dLo dHi r' ≤
      pwqPointLossR wp wn dLo dHi r +
        pwqPointDerivR wp wn dLo dHi r * (r' - r) +
        ofRat (1 / 2) * ofRat (max wp wn) * sqR (r' - r) := by
  classical
  have hwpM : ofRat (R := R) wp ≤ ofRat (max wp wn) := ofRat_le (r_max_ge_l wp wn)
  have hwnM : ofRat (R := R) wn ≤ ofRat (max wp wn) := ofRat_le (r_max_ge_r wp wn)
  have hhalf : (0 : R) ≤ ofRat (1 / 2) := le_of_lt ofRat_half_pos
  by_cases hr : 0 ≤ r
  · by_cases hr' : 0 ≤ r'
    · have h1 := pwqHalfLossR_smooth_le (R := R) (cap := dHi) (u := r) (u' := r') hv.1
      have hL : pwqPointLossR wp wn dLo dHi r = pwqHalfLossR wp dHi r := by
        unfold pwqPointLossR; simp [hr]
      have hL' : pwqPointLossR wp wn dLo dHi r' = pwqHalfLossR wp dHi r' := by
        unfold pwqPointLossR; simp [hr']
      rw [hL, hL', pwqPointDerivR_pos_branch wp wn dLo dHi hr]
      exact le_trans h1 (add_le_add_left
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hwpM hhalf) (sq_nonneg _)) _)
    · have hr'n : r' ≤ 0 := le_of_lt (af_lt_of_not_le hr')
      have hu' : 0 ≤ -r' := af_neg_nn hr'n
      have h0_eq : pwqHalfLossR (R := R) wp dHi 0 = 0 := by
        have := pwqPointLossR_zero (R := R) hv; unfold pwqPointLossR at this
        simpa [le_refl] using this
      have h0 := pwqHalfLossR_smooth_le (R := R) (cap := dHi) (u := r) (u' := 0) hv.1
      rw [h0_eq, af_zero_sub, af_sq_neg, mul_neg] at h0
      have hbase : -(ofRat (1 / 2) * ofRat wp * sqR r) ≤
          pwqHalfLossR wp dHi r - pwqHalfDerivR wp dHi r * r := by
        have h1 := add_le_add_right h0 (-(ofRat (1 / 2) * ofRat wp * sqR r))
        rwa [zero_add, add_assoc, add_neg_cancel, add_zero, ← sub_eq_add_neg] at h1
      have hterm2 : -(ofRat wp * r * (-r')) ≤ pwqHalfDerivR wp dHi r * r' := by
        have hm := mul_le_mul_of_nonneg_right
          (pwqHalfDerivR_le_mul (R := R) (w := wp) (cap := dHi) (u := r)) hu'
        have hn := af_neg_le_neg hm
        rwa [← mul_neg (pwqHalfDerivR wp dHi r), af_neg_neg] at hn
      have hf' : pwqPointLossR wp wn dLo dHi r' ≤ ofRat (1 / 2) * ofRat wn * sqR (-r') := by
        have h := pwqPointLossR_le_half_quad (R := R) hv r'
        simpa [hr', af_sq_neg] using h
      have hcomb : pwqPointLossR wp wn dLo dHi r' ≤
          pwqHalfLossR wp dHi r + pwqHalfDerivR wp dHi r * (r' - r) +
            (ofRat (1 / 2) * ofRat wn * sqR (-r') + ofRat (1 / 2) * ofRat wp * sqR r +
              ofRat wp * r * (-r')) := by
        have h2 := add_le_add_right (af_add_le hf' (af_add_le hbase hterm2))
          (ofRat (1 / 2) * ofRat wp * sqR r + ofRat wp * r * (-r'))
        have hL1 : pwqPointLossR wp wn dLo dHi r' +
              (-(ofRat (1 / 2) * ofRat wp * sqR r) + -(ofRat wp * r * (-r'))) +
              (ofRat (1 / 2) * ofRat wp * sqR r + ofRat wp * r * (-r')) =
            pwqPointLossR wp wn dLo dHi r' := by
          rw [show pwqPointLossR wp wn dLo dHi r' +
                (-(ofRat (1 / 2) * ofRat wp * sqR r) + -(ofRat wp * r * (-r'))) +
                (ofRat (1 / 2) * ofRat wp * sqR r + ofRat wp * r * (-r')) =
              pwqPointLossR wp wn dLo dHi r' +
                (-(ofRat (1 / 2) * ofRat wp * sqR r) + ofRat (1 / 2) * ofRat wp * sqR r) +
                (-(ofRat wp * r * (-r')) + ofRat wp * r * (-r')) by ac_rfl,
            neg_add_cancel, neg_add_cancel, add_zero, add_zero]
        have hR1 : ofRat (1 / 2) * ofRat wn * sqR (-r') +
              (pwqHalfLossR wp dHi r - pwqHalfDerivR wp dHi r * r +
                pwqHalfDerivR wp dHi r * r') +
              (ofRat (1 / 2) * ofRat wp * sqR r + ofRat wp * r * (-r')) =
            pwqHalfLossR wp dHi r + pwqHalfDerivR wp dHi r * (r' - r) +
              (ofRat (1 / 2) * ofRat wn * sqR (-r') + ofRat (1 / 2) * ofRat wp * sqR r +
                ofRat wp * r * (-r')) := by
          rw [af_mul_sub]; simp only [sub_eq_add_neg]; ac_rfl
        rwa [hL1, hR1] at h2
      have hquad_bd : ofRat (1 / 2) * ofRat wn * sqR (-r') + ofRat (1 / 2) * ofRat wp * sqR r +
          ofRat wp * r * (-r') ≤ ofRat (1 / 2) * ofRat (max wp wn) * sqR (r' - r) := by
        have hid : ofRat (1 / 2) * ofRat (max wp wn) * sqR (r' - r) =
            ofRat (1 / 2) * ofRat (max wp wn) * sqR (-r') +
              ofRat (1 / 2) * ofRat (max wp wn) * sqR r +
              ofRat (max wp wn) * r * (-r') := by
          rw [← af_sq_neg (r' - r), show -(r' - r) = -r' + r by
              rw [af_neg_sub, sub_eq_add_neg, add_comm],
            af_sq_add, left_distrib, left_distrib]
          have hmid : ofRat (R := R) (1 / 2) * ofRat (max wp wn) * (ofRat 2 * (-r') * r) =
              ofRat (max wp wn) * r * (-r') := by
            rw [show ofRat (R := R) (1 / 2) * ofRat (max wp wn) * (ofRat 2 * (-r') * r) =
                (ofRat (1 / 2) * ofRat 2) * (ofRat (max wp wn) * r * (-r')) by ac_rfl,
              af_half_two, one_mul]
          rw [hmid]; ac_rfl
        rw [hid]
        exact af_add_le
          (af_add_le
            (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hwnM hhalf) (sq_nonneg _))
            (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hwpM hhalf) (sq_nonneg _)))
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hwpM hr) hu')
      have hL : pwqPointLossR wp wn dLo dHi r = pwqHalfLossR wp dHi r := by
        unfold pwqPointLossR; simp [hr]
      rw [hL, pwqPointDerivR_pos_branch wp wn dLo dHi hr]
      exact le_trans hcomb (add_le_add_left hquad_bd _)
  · have hrn : r ≤ 0 := le_of_lt (af_lt_of_not_le hr)
    have hu : 0 ≤ -r := af_neg_nn hrn
    by_cases hr' : 0 ≤ r'
    · have h0_eq : pwqHalfLossR (R := R) wn (dLo.map (- ·)) 0 = 0 := by
        unfold pwqHalfLossR
        by_cases hw : wn = 0
        · simp [hw]
        · simp only [hw, ↓reduceIte]
          cases hd : dLo with
          | none => unfold sqR; simp [mul_zero]
          | some dl =>
            have hdl := hv.2.2.1; rw [hd] at hdl
            have h0le : ofRat (R := R) wn * 0 ≤ ofRat (-dl) := by
              rw [mul_zero]; exact ofRat_nonneg (r_neg_nn hdl)
            simp only [Option.map_some, h0le, ↓reduceIte]; unfold sqR; simp [mul_zero]
      have h0 := pwqHalfLossR_smooth_le (R := R) (cap := dLo.map (- ·)) (u := -r) (u' := 0) hv.2.1
      rw [h0_eq, af_zero_sub, af_sq_neg, mul_neg] at h0
      have hbase : -(ofRat (1 / 2) * ofRat wn * sqR (-r)) ≤
          pwqHalfLossR wn (dLo.map (- ·)) (-r) - pwqHalfDerivR wn (dLo.map (- ·)) (-r) * (-r) := by
        have h1 := add_le_add_right h0 (-(ofRat (1 / 2) * ofRat wn * sqR (-r)))
        rwa [zero_add, add_assoc, add_neg_cancel, add_zero, ← sub_eq_add_neg] at h1
      have hterm2 : -(ofRat wn * (-r) * r') ≤ -(pwqHalfDerivR wn (dLo.map (- ·)) (-r) * r') :=
        af_neg_le_neg (mul_le_mul_of_nonneg_right
          (pwqHalfDerivR_le_mul (R := R) (cap := dLo.map (- ·))) hr')
      have hf' : pwqPointLossR wp wn dLo dHi r' ≤ ofRat (1 / 2) * ofRat wp * sqR r' := by
        have h := pwqPointLossR_le_half_quad (R := R) hv r'
        simpa [hr'] using h
      have hL : pwqPointLossR wp wn dLo dHi r = pwqHalfLossR wn (dLo.map (- ·)) (-r) := by
        unfold pwqPointLossR; simp [hr]
      rw [hL, pwqPointDerivR_neg_branch wp wn dLo dHi hr]
      have hcomb : pwqPointLossR wp wn dLo dHi r' ≤
          pwqHalfLossR wn (dLo.map (- ·)) (-r) +
            -pwqHalfDerivR wn (dLo.map (- ·)) (-r) * (r' - r) +
            (ofRat (1 / 2) * ofRat wp * sqR r' + ofRat (1 / 2) * ofRat wn * sqR (-r) +
              ofRat wn * (-r) * r') := by
        have h2 := add_le_add_right (af_add_le hf' (af_add_le hbase hterm2))
          (ofRat (1 / 2) * ofRat wn * sqR (-r) + ofRat wn * (-r) * r')
        have hL1 : pwqPointLossR wp wn dLo dHi r' +
              (-(ofRat (1 / 2) * ofRat wn * sqR (-r)) + -(ofRat wn * (-r) * r')) +
              (ofRat (1 / 2) * ofRat wn * sqR (-r) + ofRat wn * (-r) * r') =
            pwqPointLossR wp wn dLo dHi r' := by
          rw [show pwqPointLossR wp wn dLo dHi r' +
                (-(ofRat (1 / 2) * ofRat wn * sqR (-r)) + -(ofRat wn * (-r) * r')) +
                (ofRat (1 / 2) * ofRat wn * sqR (-r) + ofRat wn * (-r) * r') =
              pwqPointLossR wp wn dLo dHi r' +
                (-(ofRat (1 / 2) * ofRat wn * sqR (-r)) + ofRat (1 / 2) * ofRat wn * sqR (-r)) +
                (-(ofRat wn * (-r) * r') + ofRat wn * (-r) * r') by ac_rfl,
            neg_add_cancel, neg_add_cancel, add_zero, add_zero]
        have hR1 : ofRat (1 / 2) * ofRat wp * sqR r' +
              (pwqHalfLossR wn (dLo.map (- ·)) (-r) -
                  pwqHalfDerivR wn (dLo.map (- ·)) (-r) * (-r) +
                -(pwqHalfDerivR wn (dLo.map (- ·)) (-r) * r')) +
              (ofRat (1 / 2) * ofRat wn * sqR (-r) + ofRat wn * (-r) * r') =
            pwqHalfLossR wn (dLo.map (- ·)) (-r) +
              -pwqHalfDerivR wn (dLo.map (- ·)) (-r) * (r' - r) +
              (ofRat (1 / 2) * ofRat wp * sqR r' + ofRat (1 / 2) * ofRat wn * sqR (-r) +
                ofRat wn * (-r) * r') := by
          rw [neg_mul, af_mul_sub, af_neg_sub, mul_neg]
          simp only [sub_eq_add_neg, af_neg_neg]; ac_rfl
        rwa [hL1, hR1] at h2
      have hquad_bd : ofRat (1 / 2) * ofRat wp * sqR r' + ofRat (1 / 2) * ofRat wn * sqR (-r) +
          ofRat wn * (-r) * r' ≤ ofRat (1 / 2) * ofRat (max wp wn) * sqR (r' - r) := by
        have hid : ofRat (1 / 2) * ofRat (max wp wn) * sqR (r' - r) =
            ofRat (1 / 2) * ofRat (max wp wn) * sqR r' +
              ofRat (1 / 2) * ofRat (max wp wn) * sqR (-r) +
              ofRat (max wp wn) * (-r) * r' := by
          rw [show r' - r = r' + (-r) from sub_eq_add_neg r' r, af_sq_add, left_distrib,
            left_distrib]
          have hmid : ofRat (R := R) (1 / 2) * ofRat (max wp wn) * (ofRat 2 * r' * (-r)) =
              ofRat (max wp wn) * (-r) * r' := by
            rw [show ofRat (R := R) (1 / 2) * ofRat (max wp wn) * (ofRat 2 * r' * (-r)) =
                (ofRat (1 / 2) * ofRat 2) * (ofRat (max wp wn) * (-r) * r') by ac_rfl,
              af_half_two, one_mul]
          rw [hmid]; ac_rfl
        rw [hid]
        exact af_add_le
          (af_add_le
            (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hwpM hhalf) (sq_nonneg _))
            (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hwnM hhalf) (sq_nonneg _)))
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hwnM hu) hr')
      exact le_trans hcomb (add_le_add_left hquad_bd _)
    · have h1 := pwqHalfLossR_smooth_le (R := R) (cap := dLo.map (- ·)) (u := -r) (u' := -r') hv.2.1
      have hL : pwqPointLossR wp wn dLo dHi r = pwqHalfLossR wn (dLo.map (- ·)) (-r) := by
        unfold pwqPointLossR; simp [hr]
      have hL' : pwqPointLossR wp wn dLo dHi r' = pwqHalfLossR wn (dLo.map (- ·)) (-r') := by
        unfold pwqPointLossR; simp [hr']
      have hprod : pwqHalfDerivR (R := R) wn (dLo.map (- ·)) (-r) * (-r' - -r) =
          -pwqHalfDerivR wn (dLo.map (- ·)) (-r) * (r' - r) := by
        rw [show -r' - -r = -(r' - r) by
          rw [sub_eq_add_neg, af_neg_neg, af_neg_sub, sub_eq_add_neg, add_comm],
          mul_neg, neg_mul]
      have hsq : sqR (-r' - -r) = sqR (r' - r) := by
        rw [show -r' - -r = -(r' - r) by
          rw [sub_eq_add_neg, af_neg_neg, af_neg_sub, sub_eq_add_neg, add_comm], af_sq_neg]
      rw [hprod, hsq] at h1
      rw [hL, hL', pwqPointDerivR_neg_branch wp wn dLo dHi hr]
      exact le_trans h1 (add_le_add_left
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hwnM hhalf) (sq_nonneg _)) _)

/-- **Global `wMax`-Smoothness (`ℚ`):** -/
public theorem pwqPointLoss_smooth_le {wp wn : Rat} {dLo dHi : Option Rat}
    (hv : PwqChannelValid wp wn dLo dHi) (r r' : Rat) :
    pwqPointLoss wp wn dLo dHi r' ≤
      pwqPointLoss wp wn dLo dHi r +
        pwqPointDeriv wp wn dLo dHi r * (r' - r) +
        (1 / 2) * max wp wn * ratSq (r' - r) := by
  have h := pwqPointLoss_smooth_le_R (R := Rat) hv r r'
  rwa [pwqPointLossR_rat_eq, pwqPointLossR_rat_eq, pwqPointDerivR_rat_eq] at h

private theorem pwqHalfDerivR_mono_lip {w : Rat} {cap : Option Rat} {u₁ u₂ : R}
    (hw : 0 ≤ w) (hle : u₁ ≤ u₂) :
    pwqHalfDerivR w cap u₁ ≤ pwqHalfDerivR w cap u₂ ∧
      pwqHalfDerivR w cap u₂ - pwqHalfDerivR w cap u₁ ≤ ofRat w * (u₂ - u₁) := by
  classical unfold pwqHalfDerivR
  by_cases hw0 : w = 0
  · simp [hw0, ofRat_zero, zero_mul, af_sub_self, le_refl]
  · simp only [hw0, ↓reduceIte]
    have hmul : ofRat (R := R) w * u₁ ≤ ofRat w * u₂ :=
      mul_le_mul_of_nonneg_left hle (ofRat_nonneg hw)
    cases cap with
    | none => exact ⟨hmul, by rw [af_mul_sub]; exact le_refl _⟩
    | some d =>
      dsimp only
      refine ⟨af_le_minR (le_trans (minR_le_left _ _) hmul) (minR_le_right _ _), ?_⟩
      by_cases h1 : ofRat (R := R) w * u₁ ≤ ofRat d
      · rw [af_minR_eq_left h1, af_mul_sub]
        exact af_sub_le (minR_le_left _ _) (le_refl _)
      · have hgt1 := le_of_lt (af_lt_of_not_le h1)
        rw [af_minR_eq_right hgt1, af_minR_eq_right (le_trans hgt1 hmul), af_sub_self]
        exact mul_nonneg (ofRat_nonneg hw) (af_sub_nn hle)

/-- **Global Monotonicity & `wMax`-Lipschitz Derivative (`[ArchimedeanField R]`):** -/
public theorem pwqPointDeriv_mono_lip_R {wp wn : Rat} {dLo dHi : Option Rat}
    (hv : PwqChannelValid wp wn dLo dHi) {r₁ r₂ : R} (hle : r₁ ≤ r₂) :
    pwqPointDerivR wp wn dLo dHi r₁ ≤ pwqPointDerivR wp wn dLo dHi r₂ ∧
      pwqPointDerivR wp wn dLo dHi r₂ - pwqPointDerivR wp wn dLo dHi r₁ ≤
        ofRat (max wp wn) * (r₂ - r₁) := by
  have hwpM : ofRat (R := R) wp ≤ ofRat (max wp wn) := ofRat_le (r_max_ge_l wp wn)
  have hwnM : ofRat (R := R) wn ≤ ofRat (max wp wn) := ofRat_le (r_max_ge_r wp wn)
  by_cases h1 : 0 ≤ r₁
  · have h2 := le_trans h1 hle
    rw [pwqPointDerivR_pos_branch wp wn dLo dHi h1, pwqPointDerivR_pos_branch wp wn dLo dHi h2]
    have ⟨hm, hl⟩ := pwqHalfDerivR_mono_lip (R := R) (cap := dHi) hv.1 hle
    exact ⟨hm, le_trans hl (mul_le_mul_of_nonneg_right hwpM (af_sub_nn hle))⟩
  · by_cases h2 : 0 ≤ r₂
    · have hd1 := pwqPointDerivR_nonpos_of_nonpos hv (le_of_lt (af_lt_of_not_le h1))
      have hd2 := pwqPointDerivR_nonneg_of_nonneg hv h2
      refine ⟨le_trans hd1 hd2, ?_⟩
      rw [pwqPointDerivR_pos_branch wp wn dLo dHi h2, pwqPointDerivR_neg_branch wp wn dLo dHi h1,
        sub_eq_add_neg, af_neg_neg]
      have ha := le_trans (pwqHalfDerivR_le_mul (R := R) (cap := dHi))
        (mul_le_mul_of_nonneg_right hwpM h2)
      have hu1 : 0 ≤ -r₁ := af_neg_nn (le_of_lt (af_lt_of_not_le h1))
      have hb := le_trans (pwqHalfDerivR_le_mul (R := R) (cap := dLo.map (- ·)))
        (mul_le_mul_of_nonneg_right hwnM hu1)
      have hsum := af_add_le ha hb
      rwa [← left_distrib, ← sub_eq_add_neg] at hsum
    · rw [pwqPointDerivR_neg_branch wp wn dLo dHi h1, pwqPointDerivR_neg_branch wp wn dLo dHi h2]
      have ⟨hm, hl⟩ := pwqHalfDerivR_mono_lip (R := R) (cap := dLo.map (- ·)) hv.2.1
        (af_neg_le_neg hle)
      refine ⟨af_neg_le_neg hm, ?_⟩
      rw [show -pwqHalfDerivR wn (dLo.map (- ·)) (-r₂) -
            -pwqHalfDerivR wn (dLo.map (- ·)) (-r₁) =
          pwqHalfDerivR wn (dLo.map (- ·)) (-r₁) - pwqHalfDerivR wn (dLo.map (- ·)) (-r₂) by
        rw [sub_eq_add_neg, af_neg_neg, add_comm, ← sub_eq_add_neg]]
      rw [show -r₁ - -r₂ = r₂ - r₁ by
        rw [sub_eq_add_neg, af_neg_neg, add_comm, ← sub_eq_add_neg]] at hl
      exact le_trans hl (mul_le_mul_of_nonneg_right hwnM (af_sub_nn hle))

/-- **Global `wMax`-Lipschitz Derivative (`[ArchimedeanField R]`):** -/
public theorem pwqPointDeriv_lip_R {wp wn : Rat} {dLo dHi : Option Rat}
    (hv : PwqChannelValid wp wn dLo dHi) (r r' : R) :
    absR (pwqPointDerivR wp wn dLo dHi r' - pwqPointDerivR wp wn dLo dHi r) ≤
      ofRat (max wp wn) * absR (r' - r) := by
  rcases le_total r r' with hle | hle
  · have ⟨hm, hl⟩ := pwqPointDeriv_mono_lip_R hv hle
    rwa [absR_of_nonneg (af_sub_nn hm), absR_of_nonneg (af_sub_nn hle)]
  · have ⟨hm, hl⟩ := pwqPointDeriv_mono_lip_R hv hle
    rw [absR_sub, absR_sub r' r, absR_of_nonneg (af_sub_nn hm), absR_of_nonneg (af_sub_nn hle)]
    exact hl

/-- **Global `wMax`-Lipschitz Derivative (`ℚ`):** -/
public theorem pwqPointDeriv_lip {wp wn : Rat} {dLo dHi : Option Rat}
    (hv : PwqChannelValid wp wn dLo dHi) (r r' : Rat) :
    (pwqPointDeriv wp wn dLo dHi r' - pwqPointDeriv wp wn dLo dHi r).abs ≤
      max wp wn * (r' - r).abs := by
  have h := pwqPointDeriv_lip_R (R := Rat) hv r r'
  rwa [pwqPointDerivR_rat_eq, pwqPointDerivR_rat_eq, absR_rat_eq, absR_rat_eq] at h

private theorem af_cocoercive_breg_id (a b : R) :
    sqR a - sqR b + ofRat 2 * b * (b - a) = sqR (b - a) := by
  rw [af_sq_sub, af_mul_sub]; unfold sqR
  have h2 : ofRat (R := R) 2 * b * b = b * b + b * b := by
    rw [mul_assoc, ArchimedeanGrind.ofRat_two_mul_gr]
  rw [h2]; simp only [sub_eq_add_neg]
  rw [show a * a + -(b * b) + (b * b + b * b + -(ofRat 2 * b * a)) =
      (-(b * b) + b * b) + (b * b + -(ofRat 2 * b * a) + a * a) by ac_rfl,
    neg_add_cancel, zero_add]

/-- **Global Co-Coercivity (`[ArchimedeanField R]`):**
`(f'(r') - f'(r))² ≤ 2 * max wp wn * (f(r') - f(r) - f'(r) * (r' - r))` uniformly across ALL
valid PWQ channels (symmetric, expectile, Tobit, Huber)! -/
public theorem pwqPointLoss_cocoercive_R {wp wn : Rat} {dLo dHi : Option Rat}
    (hv : PwqChannelValid wp wn dLo dHi) (r r' : R) :
    sqR (pwqPointDerivR wp wn dLo dHi r' - pwqPointDerivR wp wn dLo dHi r) ≤
      ofRat (2 * max wp wn) *
        (pwqPointLossR wp wn dLo dHi r' - pwqPointLossR wp wn dLo dHi r -
          pwqPointDerivR wp wn dLo dHi r * (r' - r)) := by
  classical
  let θ := pwqPointDerivR (R := R) wp wn dLo dHi r
  let θ' := pwqPointDerivR (R := R) wp wn dLo dHi r'
  let B := pwqPointLossR (R := R) wp wn dLo dHi r' - pwqPointLossR wp wn dLo dHi r - θ * (r' - r)
  have hB_eq : B = pwqPointConjR wp wn θ - pwqPointConjR wp wn θ' + r' * (θ' - θ) := by
    have heq1 := pwq_fenchel_young_eq_deriv_R hv r
    have heq2 := pwq_fenchel_young_eq_deriv_R hv r'
    have hf1 : pwqPointLossR wp wn dLo dHi r = r * θ - pwqPointConjR wp wn θ := by
      apply add_left_cancel (c := pwqPointConjR wp wn θ)
      rw [add_comm, heq1, sub_eq_add_neg,
        show pwqPointConjR wp wn θ + (r * θ + -pwqPointConjR wp wn θ) =
          (pwqPointConjR wp wn θ + -pwqPointConjR wp wn θ) + r * θ by ac_rfl,
        add_neg_cancel, zero_add]
    have hf2 : pwqPointLossR wp wn dLo dHi r' = r' * θ' - pwqPointConjR wp wn θ' := by
      apply add_left_cancel (c := pwqPointConjR wp wn θ')
      rw [add_comm, heq2, sub_eq_add_neg,
        show pwqPointConjR wp wn θ' + (r' * θ' + -pwqPointConjR wp wn θ') =
          (pwqPointConjR wp wn θ' + -pwqPointConjR wp wn θ') + r' * θ' by ac_rfl,
        add_neg_cancel, zero_add]
    dsimp only [B]; rw [hf1, hf2, af_mul_sub θ, af_mul_sub r', mul_comm θ r, mul_comm θ r']
    simp only [sub_eq_add_neg, af_neg_add, af_neg_neg]
    rw [show r' * θ' + -pwqPointConjR wp wn θ' + (-(r * θ) + pwqPointConjR wp wn θ) +
          (-(r' * θ) + r * θ) =
        (-(r * θ) + r * θ) + (pwqPointConjR wp wn θ + -pwqPointConjR wp wn θ' +
          (r' * θ' + -(r' * θ))) by ac_rfl, neg_add_cancel, zero_add]
  have hB_nn : 0 ≤ B := by
    dsimp only [B]; have h1 := af_sub_nn (pwqPointLoss_subgrad_le_R hv r r')
    rwa [sub_eq_add_neg, af_neg_add, ← add_assoc, ← sub_eq_add_neg, ← sub_eq_add_neg] at h1
  have hfeas : pwqDualFeasR dLo dHi θ := pwqPointDerivR_dualFeas hv r
  have hfeas' : pwqDualFeasR dLo dHi θ' := pwqPointDerivR_dualFeas hv r'
  have h2wpM : ofRat (R := R) (2 * wp) ≤ ofRat (2 * max wp wn) :=
    ofRat_le (r_ml (r_max_ge_l wp wn) (by decide))
  have h2wnM : ofRat (R := R) (2 * wn) ≤ ofRat (2 * max wp wn) :=
    ofRat_le (r_ml (r_max_ge_r wp wn) (by decide))
  have hpos_side : 0 ≤ θ → 0 ≤ θ' → sqR (θ' - θ) ≤ ofRat (2 * max wp wn) * B := by
    intro hθ hθ'
    by_cases hwp0 : wp = 0
    · have hz1 : θ = 0 := le_antisymm
        (by have hh : hiSatR dHi θ := hfeas.2; rw [hv.2.2.2.2.1 hwp0] at hh
            simpa [hiSatR, ofRat_zero] using hh) hθ
      have hz2 : θ' = 0 := le_antisymm
        (by have hh : hiSatR dHi θ' := hfeas'.2; rw [hv.2.2.2.2.1 hwp0] at hh
            simpa [hiSatR, ofRat_zero] using hh) hθ'
      rw [hz1, hz2, af_sub_self]; unfold sqR; rw [mul_zero]
      exact mul_nonneg (ofRat_nonneg (r_mn (by decide) (r_tr hv.1 (r_max_ge_l wp wn)))) hB_nn
    · have h2wpPos : (0 : R) < ofRat (2 * wp) := ofRat_pos (r_two_w_pos hv.1 hwp0)
      have h2wpNe := af_ne_of_gt h2wpPos
      have hcEq : ∀ t : R, 0 ≤ t → pwqPointConjR wp wn t = sqR t / ofRat (2 * wp) := fun t ht => by
        unfold pwqPointConjR; by_cases hp : 0 < t
        · simp [hp, hwp0]
        · have hz := le_antisymm (af_le_of_not_lt hp) ht
          rw [hz]; simp only [af_lt_irrefl, ↓reduceIte]; unfold sqR
          rw [mul_zero, af_zero_div h2wpNe]
      have hstep : sqR (θ' - θ) ≤ ofRat (2 * wp) * B := by
        rw [hB_eq, hcEq θ hθ, hcEq θ' hθ', left_distrib, af_mul_sub,
          mul_comm (ofRat (2 * wp)), div_mul_cancel h2wpNe,
          mul_comm (ofRat (2 * wp)), div_mul_cancel h2wpNe]
        have hrem : 0 ≤ ofRat (2 * wp) * (r' * (θ' - θ)) - ofRat 2 * θ' * (θ' - θ) := by
          have heq : ofRat (R := R) (2 * wp) * (r' * (θ' - θ)) - ofRat 2 * θ' * (θ' - θ) =
              ofRat 2 * ((ofRat wp * r' - θ') * (θ' - θ)) := by
            rw [ofRat_mul, af_sub_mul, af_mul_sub (ofRat 2)]; ac_rfl
          rw [heq]; refine mul_nonneg (le_of_lt ofRat_two_pos) ?_
          by_cases hr' : 0 ≤ r'
          · have hder' : θ' = pwqHalfDerivR wp dHi r' := pwqPointDerivR_pos_branch wp wn dLo dHi hr'
            cases hd : dHi with
            | none =>
              have hval : θ' = ofRat wp * r' := by
                rw [hder', hd]; unfold pwqHalfDerivR; simp [hwp0]
              rw [hval, af_sub_self, zero_mul]; exact le_refl 0
            | some d =>
              by_cases hle : ofRat (R := R) wp * r' ≤ ofRat d
              · have hval : θ' = ofRat wp * r' := by
                  rw [hder', hd]; unfold pwqHalfDerivR; simp [hwp0, af_minR_eq_left hle]
                rw [hval, af_sub_self, zero_mul]; exact le_refl 0
              · have hgt := le_of_lt (af_lt_of_not_le hle)
                have hval : θ' = ofRat d := by
                  rw [hder', hd]; unfold pwqHalfDerivR; simp [hwp0, af_minR_eq_right hgt]
                have hθd : θ ≤ ofRat d := by have hh : hiSatR dHi θ := hfeas.2; rwa [hd] at hh
                rw [hval]; exact mul_nonneg (af_sub_nn hgt) (af_sub_nn hθd)
          · have hr'n : r' ≤ 0 := le_of_lt (af_lt_of_not_le hr')
            have hθ'0 : θ' = 0 := le_antisymm (pwqPointDerivR_nonpos_of_nonpos hv hr'n) hθ'
            rw [hθ'0, af_sub_zero, af_zero_sub, mul_neg]
            have hnp : ofRat (R := R) wp * r' ≤ 0 := by
              have h := mul_nonneg (ofRat_nonneg hv.1) (af_neg_nn hr'n)
              rw [mul_neg] at h; have h1 := af_neg_le_neg h; rwa [af_neg_neg, af_neg_zero] at h1
            have hn := mul_nonneg (af_neg_nn hnp) hθ; rwa [neg_mul] at hn
        rw [← af_cocoercive_breg_id θ θ']; exact add_le_add_left (af_le_of_sub_nn hrem) _
      exact le_trans hstep (mul_le_mul_of_nonneg_right h2wpM hB_nn)
  have hneg_side : θ ≤ 0 → θ' ≤ 0 → sqR (θ' - θ) ≤ ofRat (2 * max wp wn) * B := by
    intro hθ hθ'
    by_cases hwn0 : wn = 0
    · have hz1 : θ = 0 := le_antisymm hθ
        (by have hl : loSatR dLo θ := hfeas.1; rw [hv.2.2.2.2.2 hwn0] at hl
            simpa [loSatR, ofRat_zero] using hl)
      have hz2 : θ' = 0 := le_antisymm hθ'
        (by have hl : loSatR dLo θ' := hfeas'.1; rw [hv.2.2.2.2.2 hwn0] at hl
            simpa [loSatR, ofRat_zero] using hl)
      rw [hz1, hz2, af_sub_self]; unfold sqR; rw [mul_zero]
      exact mul_nonneg (ofRat_nonneg (r_mn (by decide) (r_tr hv.1 (r_max_ge_l wp wn)))) hB_nn
    · have h2wnPos : (0 : R) < ofRat (2 * wn) := ofRat_pos (r_two_w_pos hv.2.1 hwn0)
      have h2wnNe := af_ne_of_gt h2wnPos
      have hcEq : ∀ t : R, t ≤ 0 → pwqPointConjR wp wn t = sqR t / ofRat (2 * wn) := fun t ht => by
        unfold pwqPointConjR
        have hnp : ¬((0 : R) < t) := fun hp => af_not_le (af_lt_of_lt_le hp ht) (le_refl 0)
        simp only [hnp, ↓reduceIte]
        by_cases hn : t < 0
        · simp [hn, hwn0]
        · have hz := le_antisymm ht (af_le_of_not_lt hn)
          rw [hz]; simp only [af_lt_irrefl, ↓reduceIte]; unfold sqR
          rw [mul_zero, af_zero_div h2wnNe]
      have hstep : sqR (θ' - θ) ≤ ofRat (2 * wn) * B := by
        rw [hB_eq, hcEq θ hθ, hcEq θ' hθ', left_distrib, af_mul_sub,
          mul_comm (ofRat (2 * wn)), div_mul_cancel h2wnNe,
          mul_comm (ofRat (2 * wn)), div_mul_cancel h2wnNe]
        have hrem : 0 ≤ ofRat (2 * wn) * (r' * (θ' - θ)) - ofRat 2 * θ' * (θ' - θ) := by
          have heq : ofRat (R := R) (2 * wn) * (r' * (θ' - θ)) - ofRat 2 * θ' * (θ' - θ) =
              ofRat 2 * ((θ' - ofRat wn * r') * (θ - θ')) := by
            rw [ofRat_mul, show θ - θ' = -(θ' - θ) by rw [af_neg_sub], mul_neg, af_sub_mul,
              af_neg_sub, af_mul_sub (ofRat 2)]; ac_rfl
          rw [heq]; refine mul_nonneg (le_of_lt ofRat_two_pos) ?_
          by_cases hr' : 0 ≤ r'
          · have hθ'0 : θ' = 0 := le_antisymm hθ' (pwqPointDerivR_nonneg_of_nonneg hv hr')
            rw [hθ'0, af_zero_sub, af_sub_zero, neg_mul]
            have hn := mul_nonneg (mul_nonneg (ofRat_nonneg hv.2.1) hr') (af_neg_nn hθ)
            rwa [mul_neg] at hn
          · have hder' : θ' = -pwqHalfDerivR wn (dLo.map (- ·)) (-r') :=
              pwqPointDerivR_neg_branch wp wn dLo dHi hr'
            cases hd : dLo with
            | none =>
              have hval : θ' = ofRat wn * r' := by
                rw [hder', hd]; unfold pwqHalfDerivR; simp [hwn0, mul_neg, af_neg_neg]
              rw [hval, af_sub_self, zero_mul]; exact le_refl 0
            | some dl =>
              by_cases hle : ofRat (R := R) wn * (-r') ≤ ofRat (-dl)
              · have hval : θ' = ofRat wn * r' := by
                  rw [hder', hd]; unfold pwqHalfDerivR
                  simp only [hwn0, Option.map_some, ↓reduceIte]
                  rw [af_minR_eq_left hle, mul_neg, af_neg_neg]
                rw [hval, af_sub_self, zero_mul]; exact le_refl 0
              · have hgt := le_of_lt (af_lt_of_not_le hle)
                have hval : θ' = ofRat dl := by
                  rw [hder', hd]; unfold pwqHalfDerivR
                  simp only [hwn0, Option.map_some, ↓reduceIte]
                  rw [af_minR_eq_right hgt, ofRat_neg, af_neg_neg]
                have hdl_ge : ofRat (R := R) wn * r' ≤ ofRat dl := by
                  have h1 := af_neg_le_neg hgt
                  rwa [ofRat_neg, mul_neg, af_neg_neg, af_neg_neg] at h1
                have hθd : ofRat (R := R) dl ≤ θ := by
                  have hl : loSatR dLo θ := hfeas.1; rwa [hd] at hl
                rw [hval]; exact mul_nonneg (af_sub_nn hdl_ge) (af_sub_nn hθd)
        rw [← af_cocoercive_breg_id θ θ']; exact add_le_add_left (af_le_of_sub_nn hrem) _
      exact le_trans hstep (mul_le_mul_of_nonneg_right h2wnM hB_nn)
  by_cases hθ : 0 ≤ θ
  · by_cases hθ' : 0 ≤ θ'
    · exact hpos_side hθ hθ'
    · have hθ'n : θ' < 0 := af_lt_of_not_le hθ'
      by_cases hθ0 : θ = 0
      · exact hneg_side (hθ0 ▸ le_refl (0 : R)) (le_of_lt hθ'n)
      · have hθp : 0 < θ := lt_iff_le_not_le.mpr ⟨hθ, fun hle => hθ0 (le_antisymm hle hθ)⟩
        have hwp0 : wp ≠ 0 := fun h0 => by
          have hh : hiSatR dHi θ := hfeas.2; rw [hv.2.2.2.2.1 h0] at hh
          exact af_not_le hθp (by simpa [hiSatR, ofRat_zero] using hh)
        have hwn0 : wn ≠ 0 := fun h0 => by
          have hl : loSatR dLo θ' := hfeas'.1; rw [hv.2.2.2.2.2 h0] at hl
          exact af_not_le hθ'n (by simpa [loSatR, ofRat_zero] using hl)
        have hr'neg : ¬(0 ≤ r') := fun hr'p =>
          af_not_le hθ'n (pwqPointDerivR_nonneg_of_nonneg hv hr'p)
        have hle_wn : -θ' ≤ ofRat wn * (-r') := by
          have h1 : -θ' = pwqHalfDerivR wn (dLo.map (- ·)) (-r') := by
            dsimp only [θ']; rw [pwqPointDerivR_neg_branch wp wn dLo dHi hr'neg, af_neg_neg]
          rw [h1]; exact pwqHalfDerivR_le_mul
        have h2wpPos : (0 : R) < ofRat (2 * wp) := ofRat_pos (r_two_w_pos hv.1 hwp0)
        have h2wnPos : (0 : R) < ofRat (2 * wn) := ofRat_pos (r_two_w_pos hv.2.1 hwn0)
        have hwnPos : (0 : R) < ofRat wn :=
          ofRat_pos (r_lt_of_not_le fun hle => hwn0 (Rat.le_antisymm hle hv.2.1))
        have h2maxPos : (0 : R) < ofRat (2 * max wp wn) := af_lt_of_lt_le h2wpPos h2wpM
        have hc1 : pwqPointConjR wp wn θ = sqR θ / ofRat (2 * wp) := by
          unfold pwqPointConjR; simp [hθp, hwp0]
        have hc2 : pwqPointConjR wp wn θ' = sqR θ' / ofRat (2 * wn) := by
          have hnp : ¬((0 : R) < θ') := fun hp =>
            af_not_le (af_lt_of_lt_le hp (le_of_lt hθ'n)) (le_refl 0)
          unfold pwqPointConjR; simp [hnp, hθ'n, hwn0]
        have hterm : (-θ') * (θ - θ') / ofRat wn ≤ r' * (θ' - θ) := by
          rw [div_le_iff hwnPos, show r' * (θ' - θ) * ofRat wn = (ofRat wn * (-r')) * (θ - θ') by
            rw [mul_neg, show θ - θ' = -(θ' - θ) by rw [af_neg_sub], neg_mul, mul_neg, af_neg_neg]
            ac_rfl]
          exact mul_le_mul_of_nonneg_right hle_wn (af_sub_nn (le_trans (le_of_lt hθ'n) hθ))
        have hB_ge : sqR θ / ofRat (2 * wp) + sqR θ' / ofRat (2 * wn) +
            (ofRat 2 * (-θ') * θ) / ofRat (2 * wn) ≤ B := by
          rw [hB_eq, hc1, hc2]
          have hrew : sqR θ' / ofRat (2 * wn) + (ofRat 2 * (-θ') * θ) / ofRat (2 * wn) =
              (-θ') * (θ - θ') / ofRat wn - sqR θ' / ofRat (2 * wn) := by
            apply mul_right_cancel (af_ne_of_gt h2wnPos)
            rw [right_distrib, af_sub_mul, div_mul_cancel (af_ne_of_gt h2wnPos),
              div_mul_cancel (af_ne_of_gt h2wnPos),
              ofRat_mul, show (-θ') * (θ - θ') / ofRat wn * (ofRat 2 * ofRat wn) =
                ofRat 2 * ((-θ') * (θ - θ') / ofRat wn * ofRat wn) by ac_rfl,
              div_mul_cancel (af_ne_of_gt hwnPos), af_mul_sub,
              show (-θ') * θ - (-θ') * θ' = -(θ' * θ) + θ' * θ' by
                rw [neg_mul, neg_mul, sub_eq_add_neg, af_neg_neg]]
            unfold sqR; rw [left_distrib, ArchimedeanGrind.ofRat_two_mul_gr (θ' * θ')]
            simp only [sub_eq_add_neg]
            rw [show ofRat (R := R) 2 * -(θ' * θ) + (θ' * θ' + θ' * θ') + -(θ' * θ') =
                θ' * θ' + ofRat 2 * (-θ') * θ + (θ' * θ' + -(θ' * θ')) by
                  rw [mul_neg, mul_neg, neg_mul]; ac_rfl, add_neg_cancel, add_zero]
          have hsub := add_le_add_left hterm (sqR θ / ofRat (2 * wp) - sqR θ' / ofRat (2 * wn))
          rwa [show sqR θ / ofRat (2 * wp) - sqR θ' / ofRat (2 * wn) +
                (-θ') * (θ - θ') / ofRat wn =
              sqR θ / ofRat (2 * wp) +
                ((-θ') * (θ - θ') / ofRat wn - sqR θ' / ofRat (2 * wn)) by
              simp only [sub_eq_add_neg]; ac_rfl, ← hrew, ← add_assoc] at hsub
        have hlower : sqR (θ' - θ) ≤ ofRat (2 * max wp wn) *
            (sqR θ / ofRat (2 * wp) + sqR θ' / ofRat (2 * wn) +
              (ofRat 2 * (-θ') * θ) / ofRat (2 * wn)) := by
          rw [left_distrib, left_distrib]
          have h1 : sqR θ ≤ ofRat (2 * max wp wn) * (sqR θ / ofRat (2 * wp)) := by
            have := mul_le_mul_of_nonneg_right h2wpM (div_nonneg (sq_nonneg θ) h2wpPos)
            rwa [mul_comm (ofRat (2 * wp)), div_mul_cancel (af_ne_of_gt h2wpPos)] at this
          have h2 : sqR θ' ≤ ofRat (2 * max wp wn) * (sqR θ' / ofRat (2 * wn)) := by
            have := mul_le_mul_of_nonneg_right h2wnM (div_nonneg (sq_nonneg θ') h2wnPos)
            rwa [mul_comm (ofRat (2 * wn)), div_mul_cancel (af_ne_of_gt h2wnPos)] at this
          have h3 : ofRat 2 * (-θ') * θ ≤
              ofRat (2 * max wp wn) * ((ofRat 2 * (-θ') * θ) / ofRat (2 * wn)) := by
            have hnn3 : 0 ≤ ofRat (R := R) 2 * (-θ') * θ :=
              mul_nonneg (mul_nonneg (le_of_lt ofRat_two_pos) (af_neg_nn (le_of_lt hθ'n))) hθ
            have := mul_le_mul_of_nonneg_right h2wnM (div_nonneg hnn3 h2wnPos)
            rwa [mul_comm (ofRat (2 * wn)), div_mul_cancel (af_ne_of_gt h2wnPos)] at this
          have hsum := af_add_le (af_add_le h1 h2) h3
          rwa [show sqR θ + sqR θ' + ofRat 2 * (-θ') * θ = sqR (θ' - θ) by
            rw [af_sq_sub, mul_neg, neg_mul]; simp only [sub_eq_add_neg]; ac_rfl] at hsum
        exact le_trans hlower (mul_le_mul_of_nonneg_left hB_ge (le_of_lt h2maxPos))
  · have hθn : θ < 0 := af_lt_of_not_le hθ
    by_cases hθ' : 0 ≤ θ'
    · by_cases hθ'0 : θ' = 0
      · exact hneg_side (le_of_lt hθn) (hθ'0 ▸ le_refl (0 : R))
      · have hθ'p : 0 < θ' := lt_iff_le_not_le.mpr ⟨hθ', fun hle => hθ'0 (le_antisymm hle hθ')⟩
        have hwp0 : wp ≠ 0 := fun h0 => by
          have hh : hiSatR dHi θ' := hfeas'.2; rw [hv.2.2.2.2.1 h0] at hh
          exact af_not_le hθ'p (by simpa [hiSatR, ofRat_zero] using hh)
        have hwn0 : wn ≠ 0 := fun h0 => by
          have hl : loSatR dLo θ := hfeas.1; rw [hv.2.2.2.2.2 h0] at hl
          exact af_not_le hθn (by simpa [loSatR, ofRat_zero] using hl)
        have hr'pos : 0 ≤ r' := by
          by_cases hp : 0 ≤ r'
          · exact hp
          · exact False.elim (af_not_le hθ'p
              (pwqPointDerivR_nonpos_of_nonpos hv (le_of_lt (af_lt_of_not_le hp))))
        have hle_wp : θ' ≤ ofRat wp * r' := by
          rw [show θ' = pwqHalfDerivR wp dHi r' from pwqPointDerivR_pos_branch wp wn dLo dHi hr'pos]
          exact pwqHalfDerivR_le_mul
        have h2wpPos : (0 : R) < ofRat (2 * wp) := ofRat_pos (r_two_w_pos hv.1 hwp0)
        have h2wnPos : (0 : R) < ofRat (2 * wn) := ofRat_pos (r_two_w_pos hv.2.1 hwn0)
        have hwpPos : (0 : R) < ofRat wp :=
          ofRat_pos (r_lt_of_not_le fun hle => hwp0 (Rat.le_antisymm hle hv.1))
        have h2maxPos : (0 : R) < ofRat (2 * max wp wn) := af_lt_of_lt_le h2wpPos h2wpM
        have hc1 : pwqPointConjR wp wn θ = sqR θ / ofRat (2 * wn) := by
          have hnp : ¬((0 : R) < θ) := fun hp =>
            af_not_le (af_lt_of_lt_le hp (le_of_lt hθn)) (le_refl 0)
          unfold pwqPointConjR; simp [hnp, hθn, hwn0]
        have hc2 : pwqPointConjR wp wn θ' = sqR θ' / ofRat (2 * wp) := by
          unfold pwqPointConjR; simp [hθ'p, hwp0]
        have hterm : θ' * (θ' - θ) / ofRat wp ≤ r' * (θ' - θ) := by
          rw [div_le_iff hwpPos,
            show r' * (θ' - θ) * ofRat wp = (ofRat wp * r') * (θ' - θ) by ac_rfl]
          exact mul_le_mul_of_nonneg_right hle_wp (af_sub_nn (le_trans (le_of_lt hθn) hθ'))
        have hB_ge : sqR θ / ofRat (2 * wn) + sqR θ' / ofRat (2 * wp) +
            (ofRat 2 * θ' * (-θ)) / ofRat (2 * wp) ≤ B := by
          rw [hB_eq, hc1, hc2]
          have hrew : sqR θ' / ofRat (2 * wp) + (ofRat 2 * θ' * (-θ)) / ofRat (2 * wp) =
              θ' * (θ' - θ) / ofRat wp - sqR θ' / ofRat (2 * wp) := by
            apply mul_right_cancel (af_ne_of_gt h2wpPos)
            rw [right_distrib, af_sub_mul, div_mul_cancel (af_ne_of_gt h2wpPos),
              div_mul_cancel (af_ne_of_gt h2wpPos),
              ofRat_mul, show θ' * (θ' - θ) / ofRat wp * (ofRat 2 * ofRat wp) =
                ofRat 2 * (θ' * (θ' - θ) / ofRat wp * ofRat wp) by ac_rfl,
              div_mul_cancel (af_ne_of_gt hwpPos), af_mul_sub, af_mul_sub]
            unfold sqR; rw [ArchimedeanGrind.ofRat_two_mul_gr (θ' * θ')]
            simp only [sub_eq_add_neg]
            rw [show θ' * θ' + θ' * θ' + -(ofRat 2 * (θ' * θ)) + -(θ' * θ') =
                θ' * θ' + ofRat 2 * θ' * (-θ) + (θ' * θ' + -(θ' * θ')) by
                  rw [mul_neg]; ac_rfl, add_neg_cancel, add_zero]
          have hsub := add_le_add_left hterm (sqR θ / ofRat (2 * wn) - sqR θ' / ofRat (2 * wp))
          rwa [show sqR θ / ofRat (2 * wn) - sqR θ' / ofRat (2 * wp) +
                θ' * (θ' - θ) / ofRat wp =
              sqR θ / ofRat (2 * wn) +
                (θ' * (θ' - θ) / ofRat wp - sqR θ' / ofRat (2 * wp)) by
              simp only [sub_eq_add_neg]; ac_rfl, ← hrew, ← add_assoc] at hsub
        have hlower : sqR (θ' - θ) ≤ ofRat (2 * max wp wn) *
            (sqR θ / ofRat (2 * wn) + sqR θ' / ofRat (2 * wp) +
              (ofRat 2 * θ' * (-θ)) / ofRat (2 * wp)) := by
          rw [left_distrib, left_distrib]
          have h1 : sqR θ ≤ ofRat (2 * max wp wn) * (sqR θ / ofRat (2 * wn)) := by
            have := mul_le_mul_of_nonneg_right h2wnM (div_nonneg (sq_nonneg θ) h2wnPos)
            rwa [mul_comm (ofRat (2 * wn)), div_mul_cancel (af_ne_of_gt h2wnPos)] at this
          have h2 : sqR θ' ≤ ofRat (2 * max wp wn) * (sqR θ' / ofRat (2 * wp)) := by
            have := mul_le_mul_of_nonneg_right h2wpM (div_nonneg (sq_nonneg θ') h2wpPos)
            rwa [mul_comm (ofRat (2 * wp)), div_mul_cancel (af_ne_of_gt h2wpPos)] at this
          have h3 : ofRat 2 * θ' * (-θ) ≤
              ofRat (2 * max wp wn) * ((ofRat 2 * θ' * (-θ)) / ofRat (2 * wp)) := by
            have hnn3 : 0 ≤ ofRat (R := R) 2 * θ' * (-θ) :=
              mul_nonneg (mul_nonneg (le_of_lt ofRat_two_pos) hθ') (af_neg_nn (le_of_lt hθn))
            have := mul_le_mul_of_nonneg_right h2wpM (div_nonneg hnn3 h2wpPos)
            rwa [mul_comm (ofRat (2 * wp)), div_mul_cancel (af_ne_of_gt h2wpPos)] at this
          have hsum := af_add_le (af_add_le h1 h2) h3
          rwa [show sqR θ + sqR θ' + ofRat 2 * θ' * (-θ) = sqR (θ' - θ) by
            rw [af_sq_sub, mul_neg]; simp only [sub_eq_add_neg]; ac_rfl] at hsum
        exact le_trans hlower (mul_le_mul_of_nonneg_left hB_ge (le_of_lt h2maxPos))
    · exact hneg_side (le_of_lt hθn) (le_of_lt (af_lt_of_not_le hθ'))

/-- **Global Co-Coercivity (`ℚ`):** -/
public theorem pwqPointLoss_cocoercive {wp wn : Rat} {dLo dHi : Option Rat}
    (hv : PwqChannelValid wp wn dLo dHi) (r r' : Rat) :
    ratSq (pwqPointDeriv wp wn dLo dHi r' - pwqPointDeriv wp wn dLo dHi r) ≤
      2 * max wp wn *
        (pwqPointLoss wp wn dLo dHi r' - pwqPointLoss wp wn dLo dHi r -
          pwqPointDeriv wp wn dLo dHi r * (r' - r)) := by
  have h := pwqPointLoss_cocoercive_R (R := Rat) hv r r'
  rwa [pwqPointLossR_rat_eq, pwqPointLossR_rat_eq,
    pwqPointDerivR_rat_eq, pwqPointDerivR_rat_eq] at h

/-! ## 3. Sharp Unclipped Quadratic Growth & Zero-Curvature Degeneracy Witnesses -/

private theorem pwqHalfLossR_quad_eq {w : Rat} {cap : Option Rat} {u : R}
    (hcap : hiSatR cap (ofRat w * u)) :
    pwqHalfLossR w cap u = ofRat (1 / 2) * ofRat w * sqR u ∧
      pwqHalfDerivR w cap u = ofRat w * u := by
  classical unfold pwqHalfLossR pwqHalfDerivR
  by_cases hw : w = 0
  · simp [hw, ofRat_zero, mul_zero, zero_mul]
  · simp only [hw, ↓reduceIte]
    cases cap with
    | none => exact ⟨rfl, rfl⟩
    | some d =>
      have hle : ofRat (R := R) w * u ≤ ofRat d := hcap
      simp [hle, af_minR_eq_left hle]

/-- **Exact Quadratic Growth on the Unclipped Positive Half-Line (`[ArchimedeanField R]`):** -/
public theorem pwqPointLoss_quad_growth_nonneg_R {wp wn : Rat} {dLo dHi : Option Rat}
    {r r' : R} (hr : 0 ≤ r) (hr' : 0 ≤ r')
    (hc : hiSatR dHi (ofRat wp * r)) (hc' : hiSatR dHi (ofRat wp * r')) :
    pwqPointLossR wp wn dLo dHi r' =
      pwqPointLossR wp wn dLo dHi r + pwqPointDerivR wp wn dLo dHi r * (r' - r) +
        ofRat (1 / 2) * ofRat wp * sqR (r' - r) := by
  classical
  have ⟨hL, hD⟩ := pwqHalfLossR_quad_eq (R := R) (cap := dHi) hc
  have ⟨hL', _⟩ := pwqHalfLossR_quad_eq (R := R) (cap := dHi) hc'
  have h1 : pwqPointLossR wp wn dLo dHi r = pwqHalfLossR wp dHi r := by
    unfold pwqPointLossR; simp [hr]
  have h2 : pwqPointLossR wp wn dLo dHi r' = pwqHalfLossR wp dHi r' := by
    unfold pwqPointLossR; simp [hr']
  rw [h1, h2, pwqPointDerivR_pos_branch wp wn dLo dHi hr, hL, hL', hD]
  exact af_quad_taylor (ofRat wp) r r'

/-- **Exact Quadratic Growth on the Unclipped Positive Half-Line (`ℚ`):** -/
public theorem pwqPointLoss_quad_growth_nonneg {wp wn : Rat} {dLo dHi : Option Rat}
    {r r' : Rat} (hr : 0 ≤ r) (hr' : 0 ≤ r')
    (hc : hiSat dHi (wp * r)) (hc' : hiSat dHi (wp * r')) :
    pwqPointLoss wp wn dLo dHi r' =
      pwqPointLoss wp wn dLo dHi r + pwqPointDeriv wp wn dLo dHi r * (r' - r) +
        (1 / 2) * wp * ratSq (r' - r) := by
  have hcR : hiSatR (R := Rat) dHi (ofRat wp * r) := by cases dHi <;> exact hc
  have hc'R : hiSatR (R := Rat) dHi (ofRat wp * r') := by cases dHi <;> exact hc'
  have h := pwqPointLoss_quad_growth_nonneg_R (R := Rat) (wn := wn) (dLo := dLo) hr hr' hcR hc'R
  rwa [pwqPointLossR_rat_eq, pwqPointLossR_rat_eq, pwqPointDerivR_rat_eq] at h

/-- **Exact Quadratic Growth on the Unclipped Negative Half-Line (`[ArchimedeanField R]`):** -/
public theorem pwqPointLoss_quad_growth_nonpos_R {wp wn : Rat} {dLo dHi : Option Rat}
    (hv : PwqChannelValid wp wn dLo dHi) {r r' : R} (hr : r ≤ 0) (hr' : r' ≤ 0)
    (hc : loSatR dLo (ofRat wn * r)) (hc' : loSatR dLo (ofRat wn * r')) :
    pwqPointLossR wp wn dLo dHi r' =
      pwqPointLossR wp wn dLo dHi r + pwqPointDerivR wp wn dLo dHi r * (r' - r) +
        ofRat (1 / 2) * ofRat wn * sqR (r' - r) := by
  classical
  have hL_eval : ∀ x : R, x ≤ 0 → loSatR dLo (ofRat wn * x) →
      pwqPointLossR wp wn dLo dHi x = ofRat (1 / 2) * ofRat wn * sqR x ∧
        pwqPointDerivR wp wn dLo dHi x = ofRat wn * x := fun x hx hcx => by
    by_cases h0 : 0 ≤ x
    · have hx0 := le_antisymm hx h0
      subst hx0; rw [pwqPointLossR_zero hv, pwqPointDerivR_zero hv]
      unfold sqR; simp [mul_zero]
    · have hcap : hiSatR (dLo.map (- ·)) (ofRat wn * (-x)) := by
        cases hd : dLo with
        | none => trivial
        | some dl =>
          rw [hd] at hcx; change ofRat wn * (-x) ≤ ofRat (-dl)
          rw [mul_neg, ofRat_neg]; exact af_neg_le_neg hcx
      have ⟨hL, hD⟩ := pwqHalfLossR_quad_eq (R := R) (cap := dLo.map (- ·)) hcap
      have h1 : pwqPointLossR wp wn dLo dHi x = pwqHalfLossR wn (dLo.map (- ·)) (-x) := by
        unfold pwqPointLossR; simp [h0]
      rw [h1, pwqPointDerivR_neg_branch wp wn dLo dHi h0, hL, hD, af_sq_neg, mul_neg, af_neg_neg]
      exact ⟨rfl, rfl⟩
  have ⟨hL, hD⟩ := hL_eval r hr hc
  have ⟨hL', _⟩ := hL_eval r' hr' hc'
  rw [hL, hL', hD]; exact af_quad_taylor (ofRat wn) r r'

/-- **Exact Quadratic Growth on the Unclipped Negative Half-Line (`ℚ`):** -/
public theorem pwqPointLoss_quad_growth_nonpos {wp wn : Rat} {dLo dHi : Option Rat}
    (hv : PwqChannelValid wp wn dLo dHi) {r r' : Rat} (hr : r ≤ 0) (hr' : r' ≤ 0)
    (hc : loSat dLo (wn * r)) (hc' : loSat dLo (wn * r')) :
    pwqPointLoss wp wn dLo dHi r' =
      pwqPointLoss wp wn dLo dHi r + pwqPointDeriv wp wn dLo dHi r * (r' - r) +
        (1 / 2) * wn * ratSq (r' - r) := by
  have hcR : loSatR (R := Rat) dLo (ofRat wn * r) := by cases dLo <;> exact hc
  have hc'R : loSatR (R := Rat) dLo (ofRat wn * r') := by cases dLo <;> exact hc'
  have h := pwqPointLoss_quad_growth_nonpos_R (R := Rat) hv hr hr' hcR hc'R
  rwa [pwqPointLossR_rat_eq, pwqPointLossR_rat_eq, pwqPointDerivR_rat_eq] at h

/-- **Unclipped-Region Quadratic Growth Across Both Signs (`[ArchimedeanField R]`):** -/
public theorem pwqPointLoss_unclipped_quad_growth_R {wp wn : Rat} {dLo dHi : Option Rat}
    (hv : PwqChannelValid wp wn dLo dHi) {r r' : R}
    (hc : PwqUnclippedR wp wn dLo dHi r) (hc' : PwqUnclippedR wp wn dLo dHi r') :
    pwqPointLossR wp wn dLo dHi r + pwqPointDerivR wp wn dLo dHi r * (r' - r) +
        ofRat (1 / 2) * ofRat (min wp wn) * sqR (r' - r) ≤
      pwqPointLossR wp wn dLo dHi r' := by
  classical
  have hminP : ofRat (R := R) (min wp wn) ≤ ofRat wp := ofRat_le (r_min_le_l wp wn)
  have hminN : ofRat (R := R) (min wp wn) ≤ ofRat wn := ofRat_le (r_min_le_r wp wn)
  have hhalf : (0 : R) ≤ ofRat (1 / 2) := le_of_lt ofRat_half_pos
  unfold PwqUnclippedR at hc hc'
  by_cases hr : 0 ≤ r
  · have hcp : hiSatR dHi (ofRat wp * r) := by simpa [hr] using hc
    by_cases hr' : 0 ≤ r'
    · have hcp' : hiSatR dHi (ofRat wp * r') := by simpa [hr'] using hc'
      rw [pwqPointLoss_quad_growth_nonneg_R hr hr' hcp hcp']
      exact add_le_add_left (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hminP hhalf) (sq_nonneg _)) _
    · have hcn' : loSatR dLo (ofRat wn * r') := by simpa [hr'] using hc'
      have hr'n : r' ≤ 0 := le_of_lt (af_lt_of_not_le hr')
      have ⟨hL, hD⟩ := pwqHalfLossR_quad_eq (R := R) (cap := dHi) hcp
      have hcap' : hiSatR (dLo.map (- ·)) (ofRat wn * (-r')) := by
        cases hd : dLo with
        | none => trivial
        | some dl =>
          rw [hd] at hcn'; change ofRat wn * (-r') ≤ ofRat (-dl)
          rw [mul_neg, ofRat_neg]; exact af_neg_le_neg hcn'
      have ⟨hL', _⟩ := pwqHalfLossR_quad_eq (R := R) (cap := dLo.map (- ·)) hcap'
      have h1 : pwqPointLossR wp wn dLo dHi r = ofRat (1 / 2) * ofRat wp * sqR r := by
        unfold pwqPointLossR; simp [hr, hL]
      have h2 : pwqPointLossR wp wn dLo dHi r' = ofRat (1 / 2) * ofRat wn * sqR (-r') := by
        unfold pwqPointLossR; simp [hr', hL']
      have h3 : pwqPointDerivR wp wn dLo dHi r = ofRat wp * r := by
        rw [pwqPointDerivR_pos_branch wp wn dLo dHi hr, hD]
      rw [h1, h2, h3]
      have hdiff_id : ofRat (R := R) (1 / 2) * ofRat wn * sqR (-r') -
          (ofRat (1 / 2) * ofRat wp * sqR r + ofRat wp * r * (r' - r)) =
          ofRat (1 / 2) * ofRat wn * sqR (-r') + ofRat (1 / 2) * ofRat wp * sqR r +
            ofRat wp * r * (-r') := by
        rw [af_mul_sub, mul_neg]
        have h2r : ofRat (R := R) wp * r * r =
            ofRat (1 / 2) * ofRat wp * sqR r + ofRat (1 / 2) * ofRat wp * sqR r := by
          rw [← ArchimedeanGrind.ofRat_two_mul_gr,
            show ofRat (R := R) 2 * (ofRat (1 / 2) * ofRat wp * sqR r) =
              (ofRat (1 / 2) * ofRat 2) * (ofRat wp * sqR r) by ac_rfl,
            af_half_two, one_mul]; unfold sqR; ac_rfl
        simp only [sub_eq_add_neg, af_neg_add, af_neg_neg]
        rw [show ofRat (R := R) (1 / 2) * ofRat wn * sqR (-r') +
              (-(ofRat (1 / 2) * ofRat wp * sqR r) +
                (-(ofRat wp * r * r') + ofRat wp * r * r)) =
            ofRat (1 / 2) * ofRat wn * sqR (-r') +
              (-(ofRat (1 / 2) * ofRat wp * sqR r) + ofRat wp * r * r) +
              -(ofRat wp * r * r') by ac_rfl, h2r,
          show -(ofRat (R := R) (1 / 2) * ofRat wp * sqR r) +
                (ofRat (1 / 2) * ofRat wp * sqR r + ofRat (1 / 2) * ofRat wp * sqR r) =
              (-(ofRat (1 / 2) * ofRat wp * sqR r) + ofRat (1 / 2) * ofRat wp * sqR r) +
                ofRat (1 / 2) * ofRat wp * sqR r by ac_rfl, neg_add_cancel, zero_add]
      have hsq_id : ofRat (R := R) (1 / 2) * ofRat (min wp wn) * sqR (r' - r) =
          ofRat (1 / 2) * ofRat (min wp wn) * sqR (-r') +
            ofRat (1 / 2) * ofRat (min wp wn) * sqR r +
            ofRat (min wp wn) * r * (-r') := by
        rw [← af_sq_neg (r' - r), show -(r' - r) = -r' + r by
          rw [af_neg_sub, sub_eq_add_neg, add_comm], af_sq_add, left_distrib, left_distrib]
        have hm : ofRat (R := R) (1 / 2) * ofRat (min wp wn) * (ofRat 2 * (-r') * r) =
            ofRat (min wp wn) * r * (-r') := by
          rw [show ofRat (R := R) (1 / 2) * ofRat (min wp wn) * (ofRat 2 * (-r') * r) =
              (ofRat (1 / 2) * ofRat 2) * (ofRat (min wp wn) * r * (-r')) by ac_rfl,
            af_half_two, one_mul]
        rw [hm]; ac_rfl
      have hle_diff : ofRat (1 / 2) * ofRat (min wp wn) * sqR (r' - r) ≤
          ofRat (1 / 2) * ofRat wn * sqR (-r') -
            (ofRat (1 / 2) * ofRat wp * sqR r + ofRat wp * r * (r' - r)) := by
        rw [hdiff_id, hsq_id]
        exact af_add_le
          (af_add_le
            (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hminN hhalf) (sq_nonneg _))
            (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hminP hhalf) (sq_nonneg _)))
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hminP hr) (af_neg_nn hr'n))
      have hfin := add_le_add_left hle_diff
        (ofRat (1 / 2) * ofRat wp * sqR r + ofRat wp * r * (r' - r))
      rwa [add_comm _ (ofRat (1 / 2) * ofRat wn * sqR (-r') - _), af_sub_add_cancel] at hfin
  · have hcn : loSatR dLo (ofRat wn * r) := by simpa [hr] using hc
    have hrn : r ≤ 0 := le_of_lt (af_lt_of_not_le hr)
    by_cases hr' : 0 ≤ r'
    · have hcp' : hiSatR dHi (ofRat wp * r') := by simpa [hr'] using hc'
      have ⟨hL', _⟩ := pwqHalfLossR_quad_eq (R := R) (cap := dHi) hcp'
      have hcap : hiSatR (dLo.map (- ·)) (ofRat wn * (-r)) := by
        cases hd : dLo with
        | none => trivial
        | some dl =>
          rw [hd] at hcn; change ofRat wn * (-r) ≤ ofRat (-dl)
          rw [mul_neg, ofRat_neg]; exact af_neg_le_neg hcn
      have ⟨hL, hD⟩ := pwqHalfLossR_quad_eq (R := R) (cap := dLo.map (- ·)) hcap
      have h1 : pwqPointLossR wp wn dLo dHi r = ofRat (1 / 2) * ofRat wn * sqR (-r) := by
        unfold pwqPointLossR; simp [hr, hL]
      have h2 : pwqPointLossR wp wn dLo dHi r' = ofRat (1 / 2) * ofRat wp * sqR r' := by
        unfold pwqPointLossR; simp [hr', hL']
      have h3 : pwqPointDerivR wp wn dLo dHi r = ofRat wn * r := by
        rw [pwqPointDerivR_neg_branch wp wn dLo dHi hr, hD, mul_neg, af_neg_neg]
      rw [h1, h2, h3]
      have hdiff_id : ofRat (R := R) (1 / 2) * ofRat wp * sqR r' -
          (ofRat (1 / 2) * ofRat wn * sqR (-r) + ofRat wn * r * (r' - r)) =
          ofRat (1 / 2) * ofRat wp * sqR r' + ofRat (1 / 2) * ofRat wn * sqR (-r) +
            ofRat wn * (-r) * r' := by
        rw [af_mul_sub, mul_neg, neg_mul]
        have h2r : ofRat (R := R) wn * r * r =
            ofRat (1 / 2) * ofRat wn * sqR (-r) + ofRat (1 / 2) * ofRat wn * sqR (-r) := by
          rw [af_sq_neg, ← ArchimedeanGrind.ofRat_two_mul_gr,
            show ofRat (R := R) 2 * (ofRat (1 / 2) * ofRat wn * sqR r) =
              (ofRat (1 / 2) * ofRat 2) * (ofRat wn * sqR r) by ac_rfl,
            af_half_two, one_mul]; unfold sqR; ac_rfl
        simp only [sub_eq_add_neg, af_neg_add, af_neg_neg]
        rw [show ofRat (R := R) (1 / 2) * ofRat wp * sqR r' +
              (-(ofRat (1 / 2) * ofRat wn * sqR (-r)) +
                (-(ofRat wn * r * r') + ofRat wn * r * r)) =
            ofRat (1 / 2) * ofRat wp * sqR r' +
              (-(ofRat (1 / 2) * ofRat wn * sqR (-r)) + ofRat wn * r * r) +
              -(ofRat wn * r * r') by ac_rfl, h2r,
          show -(ofRat (R := R) (1 / 2) * ofRat wn * sqR (-r)) +
                (ofRat (1 / 2) * ofRat wn * sqR (-r) + ofRat (1 / 2) * ofRat wn * sqR (-r)) =
              (-(ofRat (1 / 2) * ofRat wn * sqR (-r)) + ofRat (1 / 2) * ofRat wn * sqR (-r)) +
                ofRat (1 / 2) * ofRat wn * sqR (-r) by ac_rfl, neg_add_cancel, zero_add]
      have hsq_id : ofRat (R := R) (1 / 2) * ofRat (min wp wn) * sqR (r' - r) =
          ofRat (1 / 2) * ofRat (min wp wn) * sqR r' +
            ofRat (1 / 2) * ofRat (min wp wn) * sqR (-r) +
            ofRat (min wp wn) * (-r) * r' := by
        rw [show r' - r = r' + (-r) from sub_eq_add_neg r' r, af_sq_add, left_distrib, left_distrib]
        have hm : ofRat (R := R) (1 / 2) * ofRat (min wp wn) * (ofRat 2 * r' * (-r)) =
            ofRat (min wp wn) * (-r) * r' := by
          rw [show ofRat (R := R) (1 / 2) * ofRat (min wp wn) * (ofRat 2 * r' * (-r)) =
              (ofRat (1 / 2) * ofRat 2) * (ofRat (min wp wn) * (-r) * r') by ac_rfl,
            af_half_two, one_mul]
        rw [hm]; ac_rfl
      have hle_diff : ofRat (1 / 2) * ofRat (min wp wn) * sqR (r' - r) ≤
          ofRat (1 / 2) * ofRat wp * sqR r' -
            (ofRat (1 / 2) * ofRat wn * sqR (-r) + ofRat wn * r * (r' - r)) := by
        rw [hdiff_id, hsq_id]
        exact af_add_le
          (af_add_le
            (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hminP hhalf) (sq_nonneg _))
            (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hminN hhalf) (sq_nonneg _)))
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hminN (af_neg_nn hrn)) hr')
      have hfin := add_le_add_left hle_diff
        (ofRat (1 / 2) * ofRat wn * sqR (-r) + ofRat wn * r * (r' - r))
      rwa [add_comm _ (ofRat (1 / 2) * ofRat wp * sqR r' - _), af_sub_add_cancel] at hfin
    · have hcn' : loSatR dLo (ofRat wn * r') := by simpa [hr'] using hc'
      rw [pwqPointLoss_quad_growth_nonpos_R hv hrn (le_of_lt (af_lt_of_not_le hr')) hcn hcn']
      exact add_le_add_left (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hminN hhalf) (sq_nonneg _)) _

/-- **Unclipped-Region Quadratic Growth Across Both Signs (`ℚ`):** -/
public theorem pwqPointLoss_unclipped_quad_growth {wp wn : Rat} {dLo dHi : Option Rat}
    (hv : PwqChannelValid wp wn dLo dHi) {r r' : Rat}
    (hc : PwqUnclipped wp wn dLo dHi r) (hc' : PwqUnclipped wp wn dLo dHi r') :
    pwqPointLoss wp wn dLo dHi r + pwqPointDeriv wp wn dLo dHi r * (r' - r) +
        (1 / 2) * min wp wn * ratSq (r' - r) ≤
      pwqPointLoss wp wn dLo dHi r' := by
  have toR : ∀ x : Rat, PwqUnclipped wp wn dLo dHi x →
      PwqUnclippedR (R := Rat) wp wn dLo dHi x := by
    intro x hx; unfold PwqUnclippedR PwqUnclipped at *
    by_cases h0 : (0 : Rat) ≤ x
    · simp only [h0, ↓reduceIte] at hx ⊢; cases dHi <;> exact hx
    · simp only [h0, ↓reduceIte] at hx ⊢; cases dLo <;> exact hx
  have h := pwqPointLoss_unclipped_quad_growth_R (R := Rat) hv (toR r hc) (toR r' hc')
  rwa [pwqPointLossR_rat_eq, pwqPointLossR_rat_eq, pwqPointDerivR_rat_eq] at h

/-- **Global Quadratic Growth for Unrestricted Asymmetric Expectiles (`[ArchimedeanField R]`):** -/
public theorem pwqPointLoss_expectile_quad_growth_R {wp wn : Rat}
    (hwp : 0 ≤ wp) (hwn : 0 ≤ wn) (hwp0 : wp ≠ 0) (hwn0 : wn ≠ 0) (r r' : R) :
    pwqPointLossR wp wn none none r + pwqPointDerivR wp wn none none r * (r' - r) +
        ofRat (1 / 2) * ofRat (min wp wn) * sqR (r' - r) ≤
      pwqPointLossR wp wn none none r' :=
  pwqPointLoss_unclipped_quad_growth_R
    ⟨hwp, hwn, trivial, trivial, fun h => absurd h hwp0, fun h => absurd h hwn0⟩
    (by classical unfold PwqUnclippedR; by_cases h : (0 : R) ≤ r <;> simp [h, hiSatR, loSatR])
    (by classical unfold PwqUnclippedR; by_cases h : (0 : R) ≤ r' <;> simp [h, hiSatR, loSatR])

/-- **Global Quadratic Growth for Unrestricted Asymmetric Expectiles (`ℚ`):** -/
public theorem pwqPointLoss_expectile_quad_growth {wp wn : Rat}
    (hwp : 0 ≤ wp) (hwn : 0 ≤ wn) (hwp0 : wp ≠ 0) (hwn0 : wn ≠ 0) (r r' : Rat) :
    pwqPointLoss wp wn none none r + pwqPointDeriv wp wn none none r * (r' - r) +
        (1 / 2) * min wp wn * ratSq (r' - r) ≤
      pwqPointLoss wp wn none none r' :=
  pwqPointLoss_unclipped_quad_growth
    ⟨hwp, hwn, trivial, trivial, fun h => absurd h hwp0, fun h => absurd h hwn0⟩
    (by unfold PwqUnclipped; by_cases h : (0 : Rat) ≤ r <;> simp [h, hiSat, loSat])
    (by unfold PwqUnclipped; by_cases h : (0 : Rat) ≤ r' <;> simp [h, hiSat, loSat])

private theorem optHiSatB_sound {cap : Option Rat} {x : Rat} (h : optHiSatB cap x = true) :
    hiSat cap x := by
  cases cap with
  | none => trivial
  | some d => unfold hiSat; unfold optHiSatB at h; exact of_decide_eq_true h

private theorem optLoSatB_sound {cap : Option Rat} {x : Rat} (h : optLoSatB cap x = true) :
    loSat cap x := by
  cases cap with
  | none => trivial
  | some d => unfold loSat; unfold optLoSatB at h; exact of_decide_eq_true h

public theorem pwqPairCurv_nonneg {wp wn : Rat} {dLo dHi : Option Rat}
    (hv : PwqChannelValid wp wn dLo dHi) (r r' : Rat) :
    0 ≤ pwqPairCurv wp wn dLo dHi r r' := by
  unfold pwqPairCurv; dsimp only
  by_cases h1 : (decide (0 ≤ r) && decide (0 ≤ r') &&
      optHiSatB dHi (wp * r) && optHiSatB dHi (wp * r')) = true
  · rw [ite_eq_left h1]; exact hv.1
  · rw [ite_eq_right h1]
    by_cases h2 : (decide (r ≤ 0) && decide (r' ≤ 0) &&
        optLoSatB dLo (wn * r) && optLoSatB dLo (wn * r')) = true
    · rw [ite_eq_left h2]; exact hv.2.1
    · rw [ite_eq_right h2]
      by_cases h3 : ((if 0 ≤ r then optHiSatB dHi (wp * r) else optLoSatB dLo (wn * r)) &&
          (if 0 ≤ r' then optHiSatB dHi (wp * r') else optLoSatB dLo (wn * r'))) = true
      · rw [ite_eq_left h3]
        change 0 ≤ if wp ≤ wn then wp else wn
        split
        · exact hv.1
        · exact hv.2.1
      · rw [ite_eq_right h3]; exact Rat.le_refl

public theorem pwqPointLoss_pairCurv_le {wp wn : Rat} {dLo dHi : Option Rat}
    (hv : PwqChannelValid wp wn dLo dHi) (r r' : Rat) :
    pwqPointLoss wp wn dLo dHi r + pwqPointDeriv wp wn dLo dHi r * (r' - r) +
        (1 / 2) * pwqPairCurv wp wn dLo dHi r r' * ratSq (r' - r) ≤
      pwqPointLoss wp wn dLo dHi r' := by
  unfold pwqPairCurv; dsimp only
  by_cases h1 : (decide (0 ≤ r) && decide (0 ≤ r') &&
      optHiSatB dHi (wp * r) && optHiSatB dHi (wp * r')) = true
  · rw [ite_eq_left h1]
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h1
    rw [pwqPointLoss_quad_growth_nonneg h1.1.1.1 h1.1.1.2
      (optHiSatB_sound h1.1.2) (optHiSatB_sound h1.2)]
    exact Rat.le_refl
  · rw [ite_eq_right h1]
    by_cases h2 : (decide (r ≤ 0) && decide (r' ≤ 0) &&
        optLoSatB dLo (wn * r) && optLoSatB dLo (wn * r')) = true
    · rw [ite_eq_left h2]
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h2
      rw [pwqPointLoss_quad_growth_nonpos hv h2.1.1.1 h2.1.1.2
        (optLoSatB_sound h2.1.2) (optLoSatB_sound h2.2)]
      exact Rat.le_refl
    · rw [ite_eq_right h2]
      by_cases h3 : ((if 0 ≤ r then optHiSatB dHi (wp * r) else optLoSatB dLo (wn * r)) &&
          (if 0 ≤ r' then optHiSatB dHi (wp * r') else optLoSatB dLo (wn * r'))) = true
      · rw [ite_eq_left h3]
        simp only [Bool.and_eq_true] at h3
        refine pwqPointLoss_unclipped_quad_growth hv ?_ ?_
        · unfold PwqUnclipped; by_cases hr : (0 : Rat) ≤ r
          · simp only [hr, ↓reduceIte] at h3 ⊢; exact optHiSatB_sound h3.1
          · simp only [hr, ↓reduceIte] at h3 ⊢; exact optLoSatB_sound h3.1
        · unfold PwqUnclipped; by_cases hr' : (0 : Rat) ≤ r'
          · simp only [hr', ↓reduceIte] at h3 ⊢; exact optHiSatB_sound h3.2
          · simp only [hr', ↓reduceIte] at h3 ⊢; exact optLoSatB_sound h3.2
      · rw [ite_eq_right h3, Rat.mul_zero, Rat.zero_mul, Rat.add_zero]
        exact pwqPointLoss_subgrad_le hv r r'

/-- **Zero-Curvature Degeneracy Witness 1 — Tobit Flat Top (`[ArchimedeanField R]`):** -/
public theorem pwqPointLoss_tobit_zero_curv_R {wp : Rat} {dLo dHi : Option Rat}
    (hv : PwqChannelValid wp 0 dLo dHi) {r r' : R} (hr : r ≤ 0) (hr' : r' ≤ 0) :
    pwqPointLossR wp 0 dLo dHi r' - pwqPointLossR wp 0 dLo dHi r -
      pwqPointDerivR wp 0 dLo dHi r * (r' - r) = 0 := by
  classical
  have hzero : ∀ x : R, x ≤ 0 →
      pwqPointLossR wp 0 dLo dHi x = 0 ∧ pwqPointDerivR wp 0 dLo dHi x = 0 := fun x hx => by
    by_cases h0 : 0 ≤ x
    · rw [le_antisymm hx h0]; exact ⟨pwqPointLossR_zero hv, pwqPointDerivR_zero hv⟩
    · refine ⟨by unfold pwqPointLossR pwqHalfLossR; simp [h0], ?_⟩
      rw [pwqPointDerivR_neg_branch wp 0 dLo dHi h0]; unfold pwqHalfDerivR; simp [af_neg_zero]
  rw [(hzero r' hr').1, (hzero r hr).1, (hzero r hr).2, zero_mul, af_sub_self, af_sub_self]

/-- **Zero-Curvature Degeneracy Witness 1 — Tobit Flat Top (`ℚ`):** -/
public theorem pwqPointLoss_tobit_zero_curv {wp : Rat} {dLo dHi : Option Rat}
    (hv : PwqChannelValid wp 0 dLo dHi) {r r' : Rat} (hr : r ≤ 0) (hr' : r' ≤ 0) :
    pwqPointLoss wp 0 dLo dHi r' - pwqPointLoss wp 0 dLo dHi r -
      pwqPointDeriv wp 0 dLo dHi r * (r' - r) = 0 := by
  have h := pwqPointLoss_tobit_zero_curv_R (R := Rat) hv hr hr'
  rwa [pwqPointLossR_rat_eq, pwqPointLossR_rat_eq, pwqPointDerivR_rat_eq] at h

/-- **Zero-Curvature Degeneracy Witness 2 — Huber Positive Linear Tail (`ArchimedeanField`):** -/
public theorem pwqPointLoss_huber_tail_zero_curv_R {wp wn d : Rat} {dLo : Option Rat}
    (hv : PwqChannelValid wp wn dLo (some d)) (hwp : wp ≠ 0) {r r' : R}
    (hr : ofRat d ≤ ofRat wp * r) (hr' : ofRat d ≤ ofRat wp * r') :
    pwqPointLossR wp wn dLo (some d) r' - pwqPointLossR wp wn dLo (some d) r -
      pwqPointDerivR wp wn dLo (some d) r * (r' - r) = 0 := by
  classical
  have hwpPos : (0 : R) < ofRat wp :=
    ofRat_pos (r_lt_of_not_le fun hle => hwp (Rat.le_antisymm hle hv.1))
  have hlin : ∀ x : R, ofRat d ≤ ofRat wp * x →
      pwqPointLossR wp wn dLo (some d) x = ofRat d * x - ofRat (ratSq d / (2 * wp)) ∧
        pwqPointDerivR wp wn dLo (some d) x = ofRat d := fun x hx => by
    have hxn : 0 ≤ x := by
      by_cases hp : 0 ≤ x
      · exact hp
      · exfalso
        have hneg : ofRat (R := R) wp * x < 0 := by
          have := mul_lt_mul_of_pos_left (af_lt_of_not_le hp) hwpPos; rwa [mul_zero] at this
        exact af_not_le (af_lt_of_lt_le hneg (ofRat_nonneg hv.2.2.2.1)) hx
    have hD : pwqPointDerivR wp wn dLo (some d) x = ofRat d := by
      rw [pwqPointDerivR_pos_branch wp wn dLo (some d) hxn]
      unfold pwqHalfDerivR; simp [hwp, af_minR_eq_right hx]
    have hL : pwqPointLossR wp wn dLo (some d) x = ofRat d * x - ofRat (ratSq d / (2 * wp)) := by
      unfold pwqPointLossR pwqHalfLossR; simp only [hxn, hwp, ↓reduceIte]
      by_cases hle : ofRat (R := R) wp * x ≤ ofRat d
      · simp only [hle, ↓reduceIte]
        have heq := le_antisymm hle hx
        have hsub := af_quad_sub_lin_eq (R := R) hwp d x
        rw [heq, af_sub_self] at hsub
        unfold sqR at hsub; rw [mul_zero, af_zero_div
          (af_ne_of_gt (ofRat_pos (R := R) (r_two_w_pos hv.1 hwp)))] at hsub
        have h1 := congrArg (· + (ofRat d * x - ofRat (ratSq d / (2 * wp)))) hsub
        rwa [af_sub_add_cancel, zero_add] at h1
      · simp [hle]
    exact ⟨hL, hD⟩
  rw [(hlin r' hr').1, (hlin r hr).1, (hlin r hr).2, af_mul_sub]
  simp only [sub_eq_add_neg, af_neg_add, af_neg_neg]
  rw [show ofRat (R := R) d * r' + -ofRat (ratSq d / (2 * wp)) +
        (-(ofRat d * r) + ofRat (ratSq d / (2 * wp))) +
        (-(ofRat d * r') + ofRat d * r) =
      (ofRat d * r' + -(ofRat d * r')) + (-(ofRat d * r) + ofRat d * r) +
        (-ofRat (ratSq d / (2 * wp)) + ofRat (ratSq d / (2 * wp))) by ac_rfl,
    add_neg_cancel, neg_add_cancel, neg_add_cancel, add_zero, add_zero]

/-- **Zero-Curvature Degeneracy Witness 2 — Huber Positive Linear Tail (`ℚ`):** -/
public theorem pwqPointLoss_huber_tail_zero_curv {wp wn d : Rat} {dLo : Option Rat}
    (hv : PwqChannelValid wp wn dLo (some d)) (hwp : wp ≠ 0) {r r' : Rat}
    (hr : d ≤ wp * r) (hr' : d ≤ wp * r') :
    pwqPointLoss wp wn dLo (some d) r' - pwqPointLoss wp wn dLo (some d) r -
      pwqPointDeriv wp wn dLo (some d) r * (r' - r) = 0 := by
  have h := pwqPointLoss_huber_tail_zero_curv_R (R := Rat) hv hwp hr hr'
  rwa [pwqPointLossR_rat_eq, pwqPointLossR_rat_eq, pwqPointDerivR_rat_eq] at h

/-- **Zero-Curvature Degeneracy Witness 3 — Huber Negative Linear Tail (`ArchimedeanField`):** -/
public theorem pwqPointLoss_huber_neg_tail_zero_curv_R {wp wn dl : Rat} {dHi : Option Rat}
    (hv : PwqChannelValid wp wn (some dl) dHi) (hwn : wn ≠ 0) {r r' : R}
    (hr : ofRat wn * r ≤ ofRat dl) (hr' : ofRat wn * r' ≤ ofRat dl) :
    pwqPointLossR wp wn (some dl) dHi r' - pwqPointLossR wp wn (some dl) dHi r -
      pwqPointDerivR wp wn (some dl) dHi r * (r' - r) = 0 := by
  classical
  have hwnPos : (0 : R) < ofRat wn :=
    ofRat_pos (r_lt_of_not_le fun hle => hwn (Rat.le_antisymm hle hv.2.1))
  have hlin : ∀ x : R, ofRat wn * x ≤ ofRat dl →
      pwqPointLossR wp wn (some dl) dHi x =
        ofRat (-dl) * (-x) - ofRat (ratSq (-dl) / (2 * wn)) ∧
        pwqPointDerivR wp wn (some dl) dHi x = ofRat dl := fun x hx => by
    have hxn : x ≤ 0 := by
      by_cases hp : x ≤ 0
      · exact hp
      · exfalso
        have hpos : (0 : R) < ofRat wn * x := mul_pos hwnPos (af_lt_of_not_le hp)
        have hdl : ofRat (R := R) dl ≤ 0 := by rw [← ofRat_zero (R := R)]; exact ofRat_le hv.2.2.1
        exact af_not_le (af_lt_of_le_lt hdl hpos) hx
    have hx_neg : ofRat (R := R) (-dl) ≤ ofRat wn * (-x) := by
      rw [ofRat_neg, mul_neg]; exact af_neg_le_neg hx
    by_cases h0 : 0 ≤ x
    · have hx0 := le_antisymm hxn h0
      subst hx0
      have hdl0 : dl = 0 := Rat.le_antisymm hv.2.2.1
        ((ofRat_le_iff (R := R)).mp (by simpa [mul_zero, ofRat_zero] using hx))
      subst hdl0; rw [pwqPointLossR_zero hv, pwqPointDerivR_zero hv]
      have h0q : ratSq (-(0 : Rat)) / (2 * wn) = 0 := by
        unfold ratSq; rw [Rat.neg_zero, Rat.mul_zero, Rat.div_def, Rat.zero_mul]
      rw [h0q, Rat.neg_zero, ofRat_zero, af_neg_zero, zero_mul, af_sub_self]
      exact ⟨rfl, rfl⟩
    · have hD : pwqPointDerivR wp wn (some dl) dHi x = ofRat dl := by
        rw [pwqPointDerivR_neg_branch wp wn (some dl) dHi h0]
        unfold pwqHalfDerivR; simp only [hwn, Option.map_some, ↓reduceIte]
        rw [af_minR_eq_right hx_neg, ofRat_neg, af_neg_neg]
      have hL : pwqPointLossR wp wn (some dl) dHi x =
          ofRat (-dl) * (-x) - ofRat (ratSq (-dl) / (2 * wn)) := by
        unfold pwqPointLossR pwqHalfLossR; simp only [h0, hwn, Option.map_some, ↓reduceIte]
        by_cases hle : ofRat (R := R) wn * (-x) ≤ ofRat (-dl)
        · simp only [hle, ↓reduceIte]
          have heq := le_antisymm hle hx_neg
          have hsub := af_quad_sub_lin_eq (R := R) hwn (-dl) (-x)
          rw [heq, af_sub_self] at hsub
          unfold sqR at hsub; rw [mul_zero, af_zero_div
            (af_ne_of_gt (ofRat_pos (R := R) (r_two_w_pos hv.2.1 hwn)))] at hsub
          have h1 := congrArg (· + (ofRat (-dl) * (-x) - ofRat (ratSq (-dl) / (2 * wn)))) hsub
          rwa [af_sub_add_cancel, zero_add] at h1
        · simp [hle]
      exact ⟨hL, hD⟩
  rw [(hlin r' hr').1, (hlin r hr).1, (hlin r hr).2, ofRat_neg, neg_mul, mul_neg, af_neg_neg,
    neg_mul, mul_neg, af_neg_neg, af_mul_sub]
  simp only [sub_eq_add_neg, af_neg_add, af_neg_neg]
  rw [show ofRat (R := R) dl * r' + -ofRat (ratSq (-dl) / (2 * wn)) +
        (-(ofRat dl * r) + ofRat (ratSq (-dl) / (2 * wn))) +
        (-(ofRat dl * r') + ofRat dl * r) =
      (ofRat dl * r' + -(ofRat dl * r')) + (-(ofRat dl * r) + ofRat dl * r) +
        (-ofRat (ratSq (-dl) / (2 * wn)) + ofRat (ratSq (-dl) / (2 * wn))) by ac_rfl,
    add_neg_cancel, neg_add_cancel, neg_add_cancel, add_zero, add_zero]

/-- **Zero-Curvature Degeneracy Witness 3 — Huber Negative Linear Tail (`ℚ`):** -/
public theorem pwqPointLoss_huber_neg_tail_zero_curv {wp wn dl : Rat} {dHi : Option Rat}
    (hv : PwqChannelValid wp wn (some dl) dHi) (hwn : wn ≠ 0) {r r' : Rat}
    (hr : wn * r ≤ dl) (hr' : wn * r' ≤ dl) :
    pwqPointLoss wp wn (some dl) dHi r' - pwqPointLoss wp wn (some dl) dHi r -
      pwqPointDeriv wp wn (some dl) dHi r * (r' - r) = 0 := by
  have h := pwqPointLoss_huber_neg_tail_zero_curv_R (R := Rat) hv hwn hr hr'
  rwa [pwqPointLossR_rat_eq, pwqPointLossR_rat_eq, pwqPointDerivR_rat_eq] at h

end PointwiseC1Theory

/-! ## 4. `<= std3` Compile-Time Axiom Guards -/

#assert_std3 pwqPointDerivR_ofRat
#assert_std3 pwqPointDerivR_zero
#assert_std3 pwqPointDeriv_zero
#assert_std3 pwqPointDerivR_dualFeas
#assert_std3 pwqPointDeriv_dualFeas
#assert_std3 pwq_fenchel_young_eq_deriv_R
#assert_std3 pwq_fenchel_young_eq_deriv
#assert_std3 pwqPointLoss_subgrad_le_R
#assert_std3 pwqPointLoss_subgrad_le
#assert_std3 pwqPointLoss_smooth_le_R
#assert_std3 pwqPointLoss_smooth_le
#assert_std3 pwqPointDeriv_mono_lip_R
#assert_std3 pwqPointDeriv_lip_R
#assert_std3 pwqPointDeriv_lip
#assert_std3 pwqPointLoss_cocoercive_R
#assert_std3 pwqPointLoss_cocoercive
#assert_std3 pwqPointLoss_quad_growth_nonneg_R
#assert_std3 pwqPointLoss_quad_growth_nonneg
#assert_std3 pwqPointLoss_quad_growth_nonpos_R
#assert_std3 pwqPointLoss_quad_growth_nonpos
#assert_std3 pwqPointLoss_unclipped_quad_growth_R
#assert_std3 pwqPointLoss_unclipped_quad_growth
#assert_std3 pwqPointLoss_expectile_quad_growth_R
#assert_std3 pwqPointLoss_expectile_quad_growth
#assert_std3 pwqPairCurv_nonneg
#assert_std3 pwqPointLoss_pairCurv_le
#assert_std3 pwqPointLoss_tobit_zero_curv_R
#assert_std3 pwqPointLoss_tobit_zero_curv
#assert_std3 pwqPointLoss_huber_tail_zero_curv_R
#assert_std3 pwqPointLoss_huber_tail_zero_curv
#assert_std3 pwqPointLoss_huber_neg_tail_zero_curv_R
#assert_std3 pwqPointLoss_huber_neg_tail_zero_curv

end LeanQbe.T.Examples.NumOpt.Spec
