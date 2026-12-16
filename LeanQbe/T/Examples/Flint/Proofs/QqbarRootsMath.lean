/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Flint.Proofs.QqbarRootsPolyMath
import Init.Data.Rat.Lemmas
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Native.Std3Guard

/-!
# IVT, Bisection-Derivative Uniqueness, Sturm's Theorem, & Root-Merge Math (`QqbarRootsMath.lean`)

Zero-Mathlib (`<= std3`, `0` `sorry`) analytic & combinatorial theorems for
`Flint/Src/QqbarRoots.lean`:
1. Real polynomial Lipschitz continuity (`evalZPolyC_real_lipschitz`) and constructive IVT on
   `CReal` and `Rat` (`zPoly_ivt_creal`, `zPoly_ivt_real`) via `creal_cauchy_complete`.
2. Bisection + derivative-nonzero uniqueness (`zPoly_bisect_cert_sound`), handling both IVT
   sign-change brackets and exact midpoint rational roots uniformly.
3. Sturm's theorem (`sturm_var_diff_eq_card_roots`, `sturm_roots_complete`) via finite critical
   point decomposition and local sign-variation invariance.
4. Pigeonhole real+complex root-merge distinctness (`qqbar_roots_merge_cert`), linear-root
   certification (`linear_realRootCert`), and permutation invariance (`complexRootsCert_of_perm`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Flint.Proofs

open LeanQbe.T.Examples.Flint.Ref
open LeanQbe.T.Examples.Flint.Spec

public section

/-! ## 0. Private Pure-Kernel `Rat`, `CReal`, & `Nat` Micro-Kit -/

private local instance : Std.Associative (α := Rat) (· + ·) := ⟨Rat.add_assoc⟩
private local instance : Std.Commutative (α := Rat) (· + ·) := ⟨Rat.add_comm⟩
private local instance : Std.Associative (α := Rat) (· * ·) := ⟨Rat.mul_assoc⟩
private local instance : Std.Commutative (α := Rat) (· * ·) := ⟨Rat.mul_comm⟩
private local instance : Std.Associative (α := CReal) (· + ·) := ⟨CReal.add_assoc⟩
private local instance : Std.Commutative (α := CReal) (· + ·) := ⟨CReal.add_comm⟩
private local instance : Std.Associative (α := CReal) (· * ·) := ⟨CReal.mul_assoc⟩
private local instance : Std.Commutative (α := CReal) (· * ·) := ⟨CReal.mul_comm⟩

private theorem r_nadd (a b c : Nat) (h : (a + b == c) = true) :
    OfNat.ofNat (α := Rat) a + OfNat.ofNat b = OfNat.ofNat c := by
  change (a : Rat) + (b : Rat) = (c : Rat); rw [← Rat.natCast_add, beq_iff_eq.mp h]
private theorem r_two_ne : (2 : Rat) ≠ 0 := by decide
private theorem r_two_mul (x : Rat) : 2 * x = x + x := by
  rw [← r_nadd 1 1 2 rfl, Rat.add_mul, Rat.one_mul]
private theorem r_half_mul_two : (1 / 2 : Rat) * 2 = 1 := by
  rw [Rat.div_def, Rat.one_mul, Rat.inv_mul_cancel 2 r_two_ne]
private theorem r_two_mul_half : (2 : Rat) * (1 / 2) = 1 :=
  Rat.mul_comm 2 (1 / 2) ▸ r_half_mul_two
private theorem r_half_pos : (0 : Rat) < 1 / 2 := by
  rw [Rat.div_def, Rat.one_mul]; exact Rat.inv_pos.mpr (by decide)
private theorem r_half_nn : (0 : Rat) ≤ 1 / 2 := Rat.le_of_lt r_half_pos
private theorem r_div_two (x : Rat) : x / 2 = x * (1 / 2) := by
  rw [Rat.div_def, Rat.div_def, Rat.one_mul]
private theorem r_sub_mul (a b c : Rat) : (a - b) * c = a * c - b * c := by
  rw [Rat.sub_eq_add_neg, Rat.add_mul, Rat.neg_mul, ← Rat.sub_eq_add_neg]
private theorem r_sub_zero (a : Rat) : a - 0 = a := by
  rw [Rat.sub_eq_add_neg, Rat.neg_zero, Rat.add_zero]
private theorem r_sub_nn {a b : Rat} (h : a ≤ b) : 0 ≤ b - a := by
  have h1 := Rat.add_le_add_right (c := -a).mpr h
  rwa [Rat.add_neg_cancel, ← Rat.sub_eq_add_neg] at h1
private theorem r_sub_pos {a b : Rat} (h : a < b) : 0 < b - a := by
  have h1 := Rat.add_lt_add_right (c := -a).mpr h
  rwa [Rat.add_neg_cancel, ← Rat.sub_eq_add_neg] at h1
private theorem r_neg_pos {a : Rat} (h : a < 0) : 0 < -a := by
  have h1 := Rat.neg_lt_neg h; rwa [Rat.neg_zero] at h1
private theorem r_neg_le_of_nonneg {a b : Rat} (ha : 0 ≤ a) (hb : 0 ≤ b) : -b ≤ a :=
  Rat.le_trans (Rat.neg_zero ▸ Rat.neg_le_neg hb) ha
private theorem r_add_le {a b c d : Rat} (h1 : a ≤ b) (h2 : c ≤ d) : a + c ≤ b + d :=
  Rat.le_trans (Rat.add_le_add_right.mpr h1) (Rat.add_le_add_left.mpr h2)
private theorem r_sub_le_sub {a b c d : Rat} (h1 : a ≤ b) (h2 : c ≤ d) : a - d ≤ b - c := by
  rw [Rat.sub_eq_add_neg, Rat.sub_eq_add_neg]; exact r_add_le h1 (Rat.neg_le_neg h2)
private theorem r_self_le_add {a b : Rat} (hb : 0 ≤ b) : a ≤ a + b := by
  have h := Rat.add_le_add_left (a := 0) (b := b) (c := a) |>.mpr hb; rwa [Rat.add_zero] at h
private theorem r_sub_le_self {a b : Rat} (hb : 0 ≤ b) : a - b ≤ a := by
  have h := r_sub_le_sub (Rat.le_refl (a := a)) hb; rwa [r_sub_zero] at h
private theorem r_abs_sym (x : Rat) : -x.abs ≤ x ∧ x ≤ x.abs := by
  unfold Rat.abs; split
  · rename_i h; exact ⟨r_neg_le_of_nonneg h h, Rat.le_refl⟩
  · rename_i h; have hx := Rat.le_of_lt (Rat.not_le.mp h)
    exact ⟨by rw [Rat.neg_neg]; exact Rat.le_refl,
      Rat.le_trans hx (Rat.neg_zero ▸ Rat.neg_le_neg hx)⟩
private theorem r_le_max_left (a b : Rat) : a ≤ max a b := by
  change a ≤ if a ≤ b then b else a; split; assumption; exact Rat.le_refl
private theorem r_le_max_right (a b : Rat) : b ≤ max a b := by
  change b ≤ if a ≤ b then b else a; split; exact Rat.le_refl
  rename_i h; exact Rat.le_of_lt (Rat.not_le.mp h)
private theorem r_mid_eqs (a b : Rat) :
    (a + b) / 2 - (b - a) / 2 = a ∧ (a + b) / 2 + (b - a) / 2 = b := by
  rw [r_div_two (a + b), r_div_two (b - a)]
  constructor
  · rw [← r_sub_mul, Rat.sub_eq_add_neg (a + b), Rat.neg_sub, Rat.sub_eq_add_neg a,
      show a + b + (a + -b) = (a + a) + (b + -b) by ac_rfl, Rat.add_neg_cancel, Rat.add_zero,
      ← r_two_mul, Rat.mul_comm 2, Rat.mul_assoc, r_two_mul_half, Rat.mul_one]
  · rw [← Rat.add_mul, Rat.sub_eq_add_neg b, show a + b + (b + -a) = (b + b) + (a + -a) by ac_rfl,
      Rat.add_neg_cancel, Rat.add_zero, ← r_two_mul, Rat.mul_comm 2, Rat.mul_assoc, r_two_mul_half,
      Rat.mul_one]
private theorem r_mid_bounds {a b : Rat} (h : a ≤ b) :
    a ≤ (a + b) / 2 ∧ (a + b) / 2 ≤ b ∧
    (a + b) / 2 - a = (b - a) / 2 ∧ b - (a + b) / 2 = (b - a) / 2 := by
  have hm := r_mid_eqs a b; have hnn : 0 ≤ (b - a) / 2 := by
    rw [r_div_two]; exact Rat.mul_nonneg (r_sub_nn h) r_half_nn
  refine ⟨by have h1 := r_sub_le_self (a := (a + b) / 2) hnn; rwa [hm.1] at h1,
    by have h1 := r_self_le_add (a := (a + b) / 2) hnn; rwa [hm.2] at h1, ?_, ?_⟩
  · conv => lhs; arg 2; rw [← hm.1]
    rw [Rat.sub_eq_add_neg ((a + b) / 2), Rat.neg_sub, Rat.sub_eq_add_neg,
      show (a + b) / 2 + ((b - a) / 2 + -((a + b) / 2)) =
        (b - a) / 2 + ((a + b) / 2 + -((a + b) / 2)) by ac_rfl, Rat.add_neg_cancel, Rat.add_zero]
  · conv => lhs; arg 1; rw [← hm.2]
    rw [Rat.sub_eq_add_neg, Rat.add_comm ((a + b) / 2), Rat.add_assoc, Rat.add_neg_cancel,
      Rat.add_zero]
private theorem r_int_abs_bounds (c : Int) :
    -(c.natAbs : Rat) ≤ (c : Rat) ∧ (c : Rat) ≤ (c.natAbs : Rat) := by
  cases c with
  | ofNat n =>
    rw [Int.ofNat_eq_natCast, Rat.intCast_natCast]
    exact ⟨r_neg_le_of_nonneg Rat.natCast_nonneg Rat.natCast_nonneg, Rat.le_refl⟩
  | negSucc n =>
    have h1 : (Int.negSucc n).natAbs = n + 1 := rfl
    have h2 : (Int.negSucc n : Rat) = -((n + 1 : Nat) : Rat) := by
      rw [Int.negSucc_eq, Rat.intCast_neg, Rat.intCast_add, Rat.intCast_natCast, Rat.intCast_one,
        Rat.natCast_add]; rfl
    rw [h1, h2]; exact ⟨Rat.le_refl, r_neg_le_of_nonneg Rat.natCast_nonneg Rat.natCast_nonneg⟩
private theorem r_lt_of_lt_of_le {a b c : Rat} (h1 : a < b) (h2 : b ≤ c) : a < c :=
  Rat.lt_of_le_of_ne (Rat.le_trans (Rat.le_of_lt h1) h2) fun heq => Rat.not_le.mpr h1 (heq ▸ h2)
private theorem r_lt_of_le_of_lt {a b c : Rat} (h1 : a ≤ b) (h2 : b < c) : a < c :=
  Rat.lt_of_le_of_ne (Rat.le_trans h1 (Rat.le_of_lt h2)) fun heq => Rat.not_le.mpr h2 (heq ▸ h1)
private theorem r_lt_trans {a b c : Rat} (h1 : a < b) (h2 : b < c) : a < c :=
  r_lt_of_lt_of_le h1 (Rat.le_of_lt h2)
private theorem r_add_lt_add_right {a b c : Rat} (h : a < b) : a + c < b + c :=
  Rat.add_lt_add_right.mpr h

private theorem cr_neg_sub (a b : CReal) : -(a - b) = b - a := by
  rw [CReal.sub_eq_add_neg, CReal.neg_add, CReal.neg_neg, CReal.add_comm, ← CReal.sub_eq_add_neg]
private theorem cr_neg_nonneg {a : CReal} (h : a ≤ 0) : 0 ≤ -a :=
  CReal.neg_zero ▸ CReal.neg_le_neg h
private theorem cr_neg_le_of_nonneg {a b : CReal} (ha : 0 ≤ a) (hb : 0 ≤ b) : -b ≤ a :=
  CReal.le_trans (CReal.neg_zero ▸ CReal.neg_le_neg hb) ha
private theorem cr_neg_lt_neg {a b : CReal} (h : a < b) : -b < -a :=
  ⟨CReal.neg_le_neg h.1, fun heq => h.2 (Eq.symm (by
    have h1 := congrArg Neg.neg heq; rwa [CReal.neg_neg, CReal.neg_neg] at h1))⟩
private theorem cr_neg_pos {a : CReal} (h : a < 0) : (0 : CReal) < -a := by
  have h1 := cr_neg_lt_neg h; rwa [CReal.neg_zero] at h1
private theorem cr_lt_of_neg_pos {a : CReal} (h : (0 : CReal) < -a) : a < 0 := by
  have h1 := cr_neg_lt_neg h; rwa [CReal.neg_neg, CReal.neg_zero] at h1
private theorem cr_add_le {a b c d : CReal} (h1 : a ≤ b) (h2 : c ≤ d) : a + c ≤ b + d :=
  CReal.le_trans (CReal.add_le_add_right c h1) (CReal.add_le_add_left b h2)
private theorem cr_sub_le_sub {a b c d : CReal} (h1 : a ≤ b) (h2 : c ≤ d) : a - d ≤ b - c := by
  rw [CReal.sub_eq_add_neg, CReal.sub_eq_add_neg]; exact cr_add_le h1 (CReal.neg_le_neg h2)
private theorem cr_le_add_of_sub_le {a b c : CReal} (h : a - b ≤ c) : a ≤ b + c := by
  have h1 := CReal.add_le_add_left b h
  rwa [CReal.sub_eq_add_neg, CReal.add_comm a (-b), ← CReal.add_assoc, CReal.add_neg_cancel,
    CReal.zero_add] at h1
private theorem cr_sub_le_of_le_add {a b c : CReal} (h : a ≤ b + c) : a - b ≤ c := by
  have h1 := CReal.add_le_add_right (-b) h
  rwa [← CReal.sub_eq_add_neg, CReal.add_comm b c, CReal.add_assoc, CReal.add_neg_cancel,
    CReal.add_zero] at h1
private theorem cr_lt_of_le_of_lt {a b c : CReal} (h1 : a ≤ b) (h2 : b < c) : a < c :=
  ⟨CReal.le_trans h1 h2.1, fun heq => h2.2 (CReal.le_antisymm h2.1 (heq ▸ h1))⟩
private theorem cr_lt_of_lt_of_le {a b c : CReal} (h1 : a < b) (h2 : b ≤ c) : a < c :=
  ⟨CReal.le_trans h1.1 h2, fun heq => h1.2 (CReal.le_antisymm h1.1 (heq ▸ h2))⟩
private theorem cr_lt_trans {a b c : CReal} (h1 : a < b) (h2 : b < c) : a < c :=
  cr_lt_of_lt_of_le h1 h2.1
private theorem cr_not_lt_of_le {a b : CReal} (h1 : a ≤ b) (h2 : b < a) : False :=
  h2.2 (CReal.le_antisymm h2.1 h1)
private theorem cr_le_of_not_lt {a b : CReal} (h : ¬ b < a) : a ≤ b :=
  (CReal.le_total a b).elim id fun hba =>
    Classical.byCases (fun heq : b = a => heq ▸ CReal.le_refl _) (fun hne => absurd ⟨hba, hne⟩ h)
private theorem cr_sub_pos {a b : CReal} (h : a < b) : (0 : CReal) < b - a :=
  ⟨CReal.sub_nonneg_iff.mpr h.1, fun h0 => h.2 (CReal.sub_eq_zero_iff.mp h0.symm).symm⟩
private theorem cr_lt_of_sub_pos {a b : CReal} (h : (0 : CReal) < b - a) : a < b :=
  ⟨CReal.sub_nonneg_iff.mp h.1, fun heq => h.2 (by rw [heq, CReal.sub_self])⟩
private theorem cr_add_lt_add_right {a b : CReal} (c : CReal) (h : a < b) : a + c < b + c :=
  ⟨CReal.add_le_add_right c h.1, fun heq => h.2 (by
    have h1 := congrArg (· + -c) heq
    rwa [CReal.add_assoc, CReal.add_neg_cancel, CReal.add_zero, CReal.add_assoc,
      CReal.add_neg_cancel, CReal.add_zero] at h1)⟩
private theorem cr_add_lt_add_left {a b : CReal} (c : CReal) (h : a < b) : c + a < c + b := by
  rw [CReal.add_comm c a, CReal.add_comm c b]; exact cr_add_lt_add_right c h
private theorem cr_lt_add_of_sub_lt {a b c : CReal} (h : a - b < c) : a < b + c := by
  have h1 := cr_add_lt_add_left b h
  rwa [CReal.sub_eq_add_neg, CReal.add_comm a (-b), ← CReal.add_assoc, CReal.add_neg_cancel,
    CReal.zero_add] at h1
private theorem cr_sub_lt_of_lt_add {a b c : CReal} (h : a < b + c) : a - b < c := by
  have h1 := cr_add_lt_add_right (-b) h
  rwa [← CReal.sub_eq_add_neg, CReal.add_comm b c, CReal.add_assoc, CReal.add_neg_cancel,
    CReal.add_zero] at h1
private theorem cr_lt_sub_of_add_lt {a b c : CReal} (h : a + b < c) : a < c - b := by
  have h1 := cr_add_lt_add_right (-b) h
  rwa [CReal.add_assoc, CReal.add_neg_cancel, CReal.add_zero, ← CReal.sub_eq_add_neg] at h1
private theorem cr_add_lt_of_lt_sub {a b c : CReal} (h : a < c - b) : a + b < c := by
  have h1 := cr_add_lt_add_right b h
  rwa [CReal.sub_eq_add_neg, CReal.add_assoc, CReal.neg_add_cancel, CReal.add_zero] at h1
private theorem cr_self_le_add {a b : CReal} (hb : 0 ≤ b) : a ≤ a + b := by
  have h := CReal.add_le_add_left a hb; rwa [CReal.add_zero] at h
private theorem cr_sub_le_self {a b : CReal} (hb : 0 ≤ b) : a - b ≤ a := by
  have h := cr_sub_le_sub (CReal.le_refl a) hb; rwa [CReal.sub_zero] at h
private theorem cr_self_lt_add {a b : CReal} (hb : (0 : CReal) < b) : a < a + b := by
  have h := cr_add_lt_add_left a hb; rwa [CReal.add_zero] at h
private theorem cr_sub_lt_self {a b : CReal} (hb : (0 : CReal) < b) : a - b < a := by
  have h := cr_add_lt_add_left a (cr_neg_lt_neg hb)
  rwa [CReal.neg_zero, CReal.add_zero, ← CReal.sub_eq_add_neg] at h
private theorem cr_two_mul (x : CReal) : CReal.ofRat 2 * x = x + x := by
  rw [← r_nadd 1 1 2 rfl, CReal.ofRat_add, CReal.ofRat_one, CReal.add_mul, CReal.one_mul]
private theorem cr_inv_pos {x : CReal} (hx : (0 : CReal) < x) : (0 : CReal) < x⁻¹ := by
  rcases CReal.le_total 0 x⁻¹ with hle | hle
  · refine ⟨hle, fun h0 => ?_⟩
    have h1 := CReal.mul_inv_cancel hx.2.symm; rw [← h0, CReal.mul_zero] at h1
    exact CReal.one_ne_zero h1.symm
  · exfalso; have h1 := CReal.mul_le_mul_of_nonneg_left hle hx.1
    rw [CReal.mul_zero, CReal.mul_inv_cancel hx.2.symm] at h1
    exact cr_not_lt_of_le h1 CReal.zero_lt_one
private theorem cr_sym_add2 {x1 x2 B1 B2 : CReal}
    (h1 : -B1 ≤ x1 ∧ x1 ≤ B1) (h2 : -B2 ≤ x2 ∧ x2 ≤ B2) :
    -(B1 + B2) ≤ x1 + x2 ∧ x1 + x2 ≤ B1 + B2 :=
  ⟨by rw [CReal.neg_add]; exact cr_add_le h1.1 h2.1, cr_add_le h1.2 h2.2⟩
private theorem cr_mul_abs_bound {u v : CReal} {Bu Bv : Rat} (hBv : 0 ≤ Bv)
    (hu : CReal.ofRat (-Bu) ≤ u ∧ u ≤ CReal.ofRat Bu)
    (hv : CReal.ofRat (-Bv) ≤ v ∧ v ≤ CReal.ofRat Bv) :
    CReal.ofRat (-(Bu * Bv)) ≤ u * v ∧ u * v ≤ CReal.ofRat (Bu * Bv) := by
  have hBvC : (0 : CReal) ≤ CReal.ofRat Bv := (CReal.ofRat_le_iff 0 Bv).mpr hBv
  have hpos : ∀ {x y : CReal}, 0 ≤ x → x ≤ CReal.ofRat Bu →
      -CReal.ofRat Bv ≤ y → y ≤ CReal.ofRat Bv →
      -(CReal.ofRat Bu * CReal.ofRat Bv) ≤ x * y ∧ x * y ≤ CReal.ofRat Bu * CReal.ofRat Bv := by
    intro x y hx0 hxB hy1 hy2
    have h1 := CReal.mul_le_mul_of_nonneg_left hy1 hx0; rw [CReal.mul_neg] at h1
    have h3 := CReal.mul_le_mul_of_nonneg_right hxB hBvC
    exact ⟨CReal.le_trans (CReal.neg_le_neg h3) h1,
      CReal.le_trans (CReal.mul_le_mul_of_nonneg_left hy2 hx0) h3⟩
  rw [CReal.ofRat_neg, CReal.ofRat_mul]; rw [CReal.ofRat_neg] at hu hv
  rcases CReal.le_total 0 u with hu0 | hu0
  · exact hpos hu0 hu.2 hv.1 hv.2
  · have h := hpos (cr_neg_nonneg hu0)
      (by have h' := CReal.neg_le_neg hu.1; rwa [CReal.neg_neg] at h')
      (CReal.neg_le_neg hv.2) (by have h' := CReal.neg_le_neg hv.1; rwa [CReal.neg_neg] at h')
    rwa [CReal.neg_mul, CReal.mul_neg, CReal.neg_neg] at h
private theorem cr_abs_bounds (x : CReal) : -cRealAbs x ≤ x ∧ x ≤ cRealAbs x := by
  unfold cRealAbs; split
  · rename_i h; exact ⟨cr_neg_le_of_nonneg h h, CReal.le_refl _⟩
  · rename_i h; have hx := cr_le_of_not_lt (fun hlt => h hlt.1)
    exact ⟨by rw [CReal.neg_neg]; exact CReal.le_refl _, CReal.le_trans hx (cr_neg_nonneg hx)⟩
private theorem cr_abs_lt_of_bounds {x B : CReal} (h1 : -B < x) (h2 : x < B) : cRealAbs x < B := by
  unfold cRealAbs; split
  · exact h2
  · have h := cr_neg_lt_neg h1; rwa [CReal.neg_neg] at h
private theorem cr_abs_pos_of_ne {x : CReal} (h : x ≠ 0) : (0 : CReal) < cRealAbs x := by
  unfold cRealAbs; split
  · rename_i h0; exact ⟨h0, h.symm⟩
  · rename_i h0; exact cr_neg_pos ⟨cr_le_of_not_lt (fun hlt => h0 hlt.1), h⟩

/-! ## 1. Polynomial Lipschitz Continuity & Constructive IVT on `CReal` -/

private theorem cReal_mul_pos {x y : CReal} (hx : (0 : CReal) < x) (hy : (0 : CReal) < y) :
    (0 : CReal) < x * y := by
  have h := CReal.mul_lt_mul_of_pos_right hx hy; rwa [CReal.zero_mul] at h

private theorem cRealAbs_le_of_bounds {x B : CReal} (h1 : -B ≤ x) (h2 : x ≤ B) :
    cRealAbs x ≤ B := by
  unfold cRealAbs; split
  · exact h2
  · have h := CReal.neg_le_neg h1; rwa [CReal.neg_neg] at h

private noncomputable def cRealMin (a b : CReal) : CReal :=
  haveI := Classical.propDecidable; if a < b then a else b

private noncomputable def cRealMax (a b : CReal) : CReal :=
  haveI := Classical.propDecidable; if a < b then b else a

private theorem cRealMin_spec (a b : CReal) :
    cRealMin a b ≤ a ∧ cRealMin a b ≤ b ∧ (cRealMin a b = a ∨ cRealMin a b = b) := by
  unfold cRealMin; split
  · rename_i h; exact ⟨CReal.le_refl a, h.1, Or.inl rfl⟩
  · rename_i h; exact ⟨cr_le_of_not_lt h, CReal.le_refl b, Or.inr rfl⟩

private theorem cRealMax_spec (a b : CReal) :
    a ≤ cRealMax a b ∧ b ≤ cRealMax a b ∧ (cRealMax a b = a ∨ cRealMax a b = b) := by
  unfold cRealMax; split
  · rename_i h; exact ⟨h.1, CReal.le_refl b, Or.inr rfl⟩
  · rename_i h; exact ⟨CReal.le_refl a, cr_le_of_not_lt h, Or.inl rfl⟩

private theorem cReal_half_between {a b : CReal} (hab : a < b) :
    a < CReal.ofRat (1 / 2) * (a + b) ∧ CReal.ofRat (1 / 2) * (a + b) < b := by
  have h2 : CReal.ofRat (1 / 2) * CReal.ofRat 2 = 1 := by
    rw [← CReal.ofRat_mul, r_half_mul_two]; rfl
  have hp : (0 : CReal) < CReal.ofRat (1 / 2) := (CReal.ofRat_lt_iff 0 _).mpr r_half_pos
  have he : ∀ x : CReal, CReal.ofRat (1 / 2) * (x + x) = x := fun x => by
    rw [← cr_two_mul, ← CReal.mul_assoc, h2, CReal.one_mul]
  exact ⟨by have h := CReal.mul_lt_mul_of_pos_left (cr_add_lt_add_left a hab) hp; rwa [he] at h,
         by have h := CReal.mul_lt_mul_of_pos_left (cr_add_lt_add_right b hab) hp; rwa [he] at h⟩

private theorem rat_pow_add (q : Rat) (m n : Nat) : q ^ (m + n) = q ^ m * q ^ n := by
  induction n with
  | zero => rw [Nat.add_zero, Rat.pow_zero, Rat.mul_one]
  | succ k ih => rw [← Nat.add_assoc, Rat.pow_succ, Rat.pow_succ, ih, Rat.mul_assoc]

private theorem twoPowInv_zero_m : twoPowInv 0 = 1 := by
  unfold twoPowInv; rw [Rat.pow_zero, Rat.div_def, Rat.one_mul]
  have h := Rat.mul_inv_cancel (1 : Rat) (by decide); rwa [Rat.one_mul] at h

private theorem twoPowInv_pos_m (n : Nat) : (0 : Rat) < twoPowInv n := by
  unfold twoPowInv; rw [Rat.div_def, Rat.one_mul]
  exact Rat.inv_pos.mpr (Rat.pow_pos (by decide))

private theorem twoPowInv_succ_m (n : Nat) : twoPowInv (n + 1) = twoPowInv n / 2 := by
  unfold twoPowInv; rw [Rat.pow_succ, Rat.div_def, Rat.div_def, Rat.div_def, Rat.inv_mul_rev]
  ac_rfl

private theorem twoPowInv_add_self_m (n : Nat) :
    twoPowInv (n + 1) + twoPowInv (n + 1) = twoPowInv n := by
  rw [twoPowInv_succ_m, r_div_two, ← r_two_mul, Rat.mul_comm 2, Rat.mul_assoc, r_half_mul_two,
    Rat.mul_one]

private theorem twoPowInv_anti_m {m n : Nat} (h : m ≤ n) : twoPowInv n ≤ twoPowInv m := by
  induction h with
  | refl => exact Rat.le_refl
  | @step k _ ih =>
    have h1 := r_self_le_add (a := twoPowInv (k + 1)) (Rat.le_of_lt (twoPowInv_pos_m (k + 1)))
    rw [twoPowInv_add_self_m] at h1; exact Rat.le_trans h1 ih

private theorem twoPowInv_add_m (m n : Nat) : twoPowInv (m + n) = twoPowInv m * twoPowInv n := by
  induction n with
  | zero => rw [Nat.add_zero, twoPowInv_zero_m, Rat.mul_one]
  | succ k ih =>
    rw [← Nat.add_assoc, twoPowInv_succ_m, twoPowInv_succ_m, ih, Rat.div_def, Rat.div_def,
      Rat.mul_assoc]

private theorem exists_two_pow_ge_rat (q : Rat) : ∃ k : Nat, q ≤ ((2 ^ k : Nat) : Rat) := by
  let n : Nat := q.num.natAbs + 1
  refine ⟨n, ?_⟩
  have h1 : q ≤ (q.num.natAbs : Rat) := by
    have hden : (1 : Rat) ≤ (q.den : Rat) := Rat.natCast_le_natCast.mpr q.den_pos
    have hself : (q.num : Rat) / (q.den : Rat) = q := by rw [← Rat.mkRat_eq_div, Rat.mkRat_self]
    have hnum : (q.num : Rat) ≤ (q.num.natAbs : Rat) := (r_int_abs_bounds q.num).2
    have hmul : q * (q.den : Rat) = (q.num : Rat) := by
      conv => lhs; arg 1; rw [← hself]
      exact Rat.div_mul_cancel (rat_natCast_ne_zero (Nat.ne_of_gt q.den_pos))
    by_cases hq0 : 0 ≤ q
    · have hle := Rat.mul_le_mul_of_nonneg_left hden hq0
      rw [Rat.mul_one, hmul] at hle; exact Rat.le_trans hle hnum
    · exact Rat.le_trans (Rat.le_of_lt (Rat.not_le.mp hq0)) Rat.natCast_nonneg
  have h2 : ∀ t : Nat, t ≤ 2 ^ t := fun t => by
    induction t with
    | zero => decide
    | succ j ih =>
      rw [Nat.pow_succ, Nat.mul_two]
      exact Nat.add_le_add ih Nat.one_le_two_pow
  exact Rat.le_trans h1
    (Rat.natCast_le_natCast.mpr (Nat.le_trans (Nat.le_succ _) (h2 n)))

private theorem cReal_exists_rat_between {a b : CReal} (h : a < b) :
    ∃ q : Rat, a < CReal.ofRat q ∧ CReal.ofRat q < b := by
  have hpos_ba : (0 : CReal) < b - a := cr_sub_pos h
  obtain ⟨u, hu⟩ := Quotient.exists_rep (b - a)
  have hex : ∃ n : Nat, twoPowInv n + twoPowInv n < (u.approx n).abs := by
    apply Classical.byContradiction; intro hall; apply hpos_ba.2.symm; rw [← hu]
    apply Quotient.sound; intro n
    change (u.approx n - 0).abs ≤ _; rw [r_sub_zero]
    exact Rat.not_lt.mp fun hlt => hall ⟨n, hlt⟩
  obtain ⟨n, hn⟩ := hex
  have hb : CReal.inBall (b - a) ⟨u.approx n, twoPowInv n, Rat.le_of_lt (twoPowInv_pos_m n)⟩ := by
    rw [← hu]; exact CReal.inBall_of_approx u _ fun k => by rw [Rat.add_comm]; exact u.regular k n
  have hge0 : 0 ≤ u.approx n := by
    by_cases h0 : 0 ≤ u.approx n
    · exact h0
    · rw [Rat.abs_of_nonpos (Rat.le_of_lt (Rat.not_le.mp h0))] at hn
      have hneg : u.approx n + twoPowInv n < 0 := by
        have h1 := r_add_lt_add_right (c := u.approx n) hn
        rw [Rat.neg_add_cancel] at h1
        have h2 := Rat.add_lt_add_left (c := u.approx n + twoPowInv n).mpr (twoPowInv_pos_m n)
        rw [Rat.add_zero] at h2
        exact r_lt_trans (by rwa [show u.approx n + twoPowInv n + twoPowInv n =
          twoPowInv n + twoPowInv n + u.approx n by ac_rfl] at h2) h1
      exact False.elim (cr_not_lt_of_le (cr_lt_of_le_of_lt hb.2
        ((CReal.ofRat_lt_iff _ 0).mpr hneg)).1 hpos_ba)
  rw [Rat.abs_of_nonneg hge0] at hn
  have hba_gt : CReal.ofRat (twoPowInv n) < b - a := by
    have h2 : twoPowInv n < u.approx n - twoPowInv n := by
      have h1 := r_add_lt_add_right (c := -twoPowInv n) hn
      rwa [Rat.add_assoc, Rat.add_neg_cancel, Rat.add_zero, ← Rat.sub_eq_add_neg] at h1
    exact cr_lt_of_lt_of_le ((CReal.ofRat_lt_iff _ _).mpr h2) hb.1
  obtain ⟨qa, hqa1, hqa2⟩ := creal_approx_rat a (n + 2)
  let q : Rat := qa + twoPowInv (n + 1)
  have h1 : twoPowInv (n + 2) < twoPowInv (n + 1) := by
    have h' := Rat.add_lt_add_left (c := twoPowInv (n + 2)).mpr (twoPowInv_pos_m (n + 2))
    rwa [Rat.add_zero, twoPowInv_add_self_m] at h'
  have h2 : twoPowInv (n + 2) + twoPowInv (n + 1) < twoPowInv n := by
    have h' := r_add_lt_add_right (c := twoPowInv (n + 1)) h1
    rwa [twoPowInv_add_self_m] at h'
  refine ⟨q, ?_, ?_⟩
  · dsimp [q]; rw [CReal.ofRat_add]
    exact cr_lt_add_of_sub_lt (cr_lt_of_le_of_lt hqa2 ((CReal.ofRat_lt_iff _ _).mpr h1))
  · dsimp [q]; rw [CReal.ofRat_add]; rw [CReal.ofRat_neg] at hqa1
    have hqa_le : CReal.ofRat qa ≤ a + CReal.ofRat (twoPowInv (n + 2)) := by
      have h' := CReal.neg_le_neg hqa1; rw [CReal.neg_neg, cr_neg_sub] at h'
      exact cr_le_add_of_sub_le h'
    have hsum := CReal.add_le_add_right (CReal.ofRat (twoPowInv (n + 1))) hqa_le
    rw [CReal.add_assoc, ← CReal.ofRat_add (twoPowInv (n + 2))] at hsum
    exact cr_lt_of_le_of_lt hsum
      (cr_lt_trans (cr_add_lt_add_left a ((CReal.ofRat_lt_iff _ _).mpr h2))
        (by have h' := cr_add_lt_add_left a hba_gt
            rwa [CReal.sub_eq_add_neg, CReal.add_comm b (-a), ← CReal.add_assoc,
              CReal.add_neg_cancel, CReal.zero_add] at h'))

private theorem evalZPolyC_real_bound_box (P : FmpzPoly) (B : Rat) (hB : 0 ≤ B) :
    ∃ M : Rat, 0 ≤ M ∧ ∀ r : CReal,
      CReal.ofRat (-B) ≤ r → r ≤ CReal.ofRat B →
      CReal.ofRat (-M) ≤ (evalZPolyC P (r, 0)).1 ∧ (evalZPolyC P (r, 0)).1 ≤ CReal.ofRat M := by
  induction P with
  | nil =>
    refine ⟨0, Rat.le_refl, fun _ _ _ => ?_⟩
    change CReal.ofRat (-0) ≤ (0 : CReal) ∧ (0 : CReal) ≤ CReal.ofRat 0
    rw [Rat.neg_zero, CReal.ofRat_zero]; exact ⟨CReal.le_refl _, CReal.le_refl _⟩
  | cons c cs ih =>
    obtain ⟨Ms, hMs, hs⟩ := ih
    let M : Rat := (c.natAbs : Rat) + B * Ms
    refine ⟨M, Rat.add_nonneg Rat.natCast_nonneg (Rat.mul_nonneg hB hMs), fun r hlo hhi => ?_⟩
    have hmul := cr_mul_abs_bound hMs ⟨hlo, hhi⟩ (hs r hlo hhi)
    have hcs := r_int_abs_bounds c
    have hc : -CReal.ofRat (c.natAbs : Rat) ≤ CReal.ofRat (c : Rat) ∧
        CReal.ofRat (c : Rat) ≤ CReal.ofRat (c.natAbs : Rat) :=
      ⟨by rw [← CReal.ofRat_neg]; exact (CReal.ofRat_le_iff _ _).mpr hcs.1,
       (CReal.ofRat_le_iff _ _).mpr hcs.2⟩
    unfold evalZPolyC
    change CReal.ofRat (-M) ≤ CReal.ofRat (c : Rat) +
        (r * (evalZPolyC cs (r, 0)).1 - 0 * (evalZPolyC cs (r, 0)).2) ∧
      CReal.ofRat (c : Rat) +
        (r * (evalZPolyC cs (r, 0)).1 - 0 * (evalZPolyC cs (r, 0)).2) ≤ CReal.ofRat M
    dsimp only [M]; rw [CReal.zero_mul, CReal.sub_zero, CReal.ofRat_neg, CReal.ofRat_add]
    rw [CReal.ofRat_neg] at hmul; exact cr_sym_add2 hc hmul

private theorem evalZPolyC_real_divDiff_bound (P : FmpzPoly) (B : Rat) (hB : 0 ≤ B) :
    ∃ M : Rat, 0 ≤ M ∧ ∀ x y : CReal,
      CReal.ofRat (-B) ≤ x → x ≤ CReal.ofRat B →
      CReal.ofRat (-B) ≤ y → y ≤ CReal.ofRat B →
      CReal.ofRat (-M) ≤ (polyDivDiff P (x, 0) (y, 0)).1 ∧
      (polyDivDiff P (x, 0) (y, 0)).1 ≤ CReal.ofRat M := by
  have hpow : ∀ (r : CReal) (n : Nat),
      CReal.ofRat (-B) ≤ r → r ≤ CReal.ofRat B →
      CReal.ofRat (-(B ^ n)) ≤ ((r, (0 : CReal)) ^ n).1 ∧
      ((r, (0 : CReal)) ^ n).1 ≤ CReal.ofRat (B ^ n) ∧
      ((r, (0 : CReal)) ^ n).2 = 0 := by
    intro r n hlo hhi; induction n with
    | zero =>
      rw [Rat.pow_zero]; change CReal.ofRat (-1) ≤ (1 : CReal) ∧ (1 : CReal) ≤ CReal.ofRat 1 ∧
        (0 : CReal) = 0
      exact ⟨by rw [CReal.ofRat_neg, CReal.ofRat_one]
                exact cr_neg_le_of_nonneg CReal.zero_lt_one.1 CReal.zero_lt_one.1,
        CReal.le_refl _, rfl⟩
    | succ k ih =>
      obtain ⟨hl, hu, him⟩ := ih
      have hmul := cr_mul_abs_bound (@Rat.pow_nonneg B k hB) ⟨hlo, hhi⟩ ⟨hl, hu⟩
      change CReal.ofRat (-(B ^ (k + 1))) ≤ r * ((r, (0 : CReal)) ^ k).1 - 0 * ((r,
        (0 : CReal)) ^ k).2 ∧
        r * ((r, (0 : CReal)) ^ k).1 - 0 * ((r, (0 : CReal)) ^ k).2 ≤ CReal.ofRat (B ^ (k + 1)) ∧
        r * ((r, (0 : CReal)) ^ k).2 + 0 * ((r, (0 : CReal)) ^ k).1 = 0
      rw [Rat.pow_succ, Rat.mul_comm (B ^ k) B]
      simp only [him, CReal.mul_zero, CReal.zero_mul, CReal.sub_zero, CReal.add_zero]
      exact ⟨hmul.1, hmul.2, trivial⟩
  have hmono : ∀ (k : Nat) (x y : CReal),
      CReal.ofRat (-B) ≤ x → x ≤ CReal.ofRat B →
      CReal.ofRat (-B) ≤ y → y ≤ CReal.ofRat B →
      CReal.ofRat (-((k : Rat) * B ^ (k - 1))) ≤ (monoDivDiff k (x, 0) (y, 0)).1 ∧
      (monoDivDiff k (x, 0) (y, 0)).1 ≤ CReal.ofRat ((k : Rat) * B ^ (k - 1)) := by
    intro k x y hx1 hx2 hy1 hy2; unfold monoDivDiff
    have hsum : ∀ n : Nat, n ≤ k →
        CReal.ofRat (-((n : Rat) * B ^ (k - 1))) ≤
          (cSum (fun j => (x, (0 : CReal)) ^ j * (y, (0 : CReal)) ^ (k - 1 - j)) n).1 ∧
        (cSum (fun j => (x, (0 : CReal)) ^ j * (y, (0 : CReal)) ^ (k - 1 - j)) n).1 ≤
          CReal.ofRat ((n : Rat) * B ^ (k - 1)) := by
      intro n; induction n with
      | zero =>
        intro _; simp [cSum]; change CReal.ofRat (-0) ≤ (0 : CReal) ∧ (0 : CReal) ≤ CReal.ofRat 0
        rw [Rat.neg_zero, CReal.ofRat_zero]; exact ⟨CReal.le_refl _, CReal.le_refl _⟩
      | succ m ihm =>
        intro hm
        obtain ⟨hl, hu⟩ := ihm (Nat.le_of_succ_le hm)
        obtain ⟨px1, px2, pxI⟩ := hpow x m hx1 hx2
        obtain ⟨py1, py2, pyI⟩ := hpow y (k - 1 - m) hy1 hy2
        have hBm : B ^ m * B ^ (k - 1 - m) = B ^ (k - 1) := by
          rw [← rat_pow_add, Nat.add_sub_cancel' (Nat.le_sub_one_of_lt hm)]
        have hterm := cr_mul_abs_bound (@Rat.pow_nonneg B (k - 1 - m) hB) ⟨px1, px2⟩ ⟨py1, py2⟩
        rw [hBm] at hterm
        change CReal.ofRat (-(((m + 1 : Nat) : Rat) * B ^ (k - 1))) ≤
            (cSum _ m).1 + (((x, (0 : CReal)) ^ m).1 * ((y, (0 : CReal)) ^ (k - 1 - m)).1 -
              ((x, (0 : CReal)) ^ m).2 * ((y, (0 : CReal)) ^ (k - 1 - m)).2) ∧
          (cSum _ m).1 + (((x, (0 : CReal)) ^ m).1 * ((y, (0 : CReal)) ^ (k - 1 - m)).1 -
              ((x, (0 : CReal)) ^ m).2 * ((y, (0 : CReal)) ^ (k - 1 - m)).2) ≤
            CReal.ofRat (((m + 1 : Nat) : Rat) * B ^ (k - 1))
        rw [pxI, pyI, CReal.mul_zero, CReal.sub_zero, Rat.natCast_add, Rat.add_mul,
          show ((1 : Nat) : Rat) = 1 from rfl, Rat.one_mul, CReal.ofRat_neg, CReal.ofRat_add]
        rw [CReal.ofRat_neg] at hl hterm; exact cr_sym_add2 ⟨hl, hu⟩ hterm
    exact hsum k (Nat.le_refl k)
  have haux : ∀ (Q : FmpzPoly) (k : Nat), ∃ M : Rat, 0 ≤ M ∧ ∀ x y : CReal,
      CReal.ofRat (-B) ≤ x → x ≤ CReal.ofRat B →
      CReal.ofRat (-B) ≤ y → y ≤ CReal.ofRat B →
      CReal.ofRat (-M) ≤ (polyDivDiffAux k Q (x, 0) (y, 0)).1 ∧
      (polyDivDiffAux k Q (x, 0) (y, 0)).1 ≤ CReal.ofRat M := by
    intro Q; induction Q with
    | nil =>
      intro _; refine ⟨0, Rat.le_refl, fun _ _ _ _ _ _ => ?_⟩
      change CReal.ofRat (-0) ≤ (0 : CReal) ∧ (0 : CReal) ≤ CReal.ofRat 0
      rw [Rat.neg_zero, CReal.ofRat_zero]; exact ⟨CReal.le_refl _, CReal.le_refl _⟩
    | cons c cs ih =>
      intro k; obtain ⟨M2, hM2, h2⟩ := ih (k + 1)
      let M1 : Rat := (c.natAbs : Rat) * ((k : Rat) * B ^ (k - 1))
      have hM1 : 0 ≤ M1 := Rat.mul_nonneg Rat.natCast_nonneg
        (Rat.mul_nonneg Rat.natCast_nonneg (@Rat.pow_nonneg B (k - 1) hB))
      refine ⟨M1 + M2, Rat.add_nonneg hM1 hM2, fun x y hx1 hx2 hy1 hy2 => ?_⟩
      have hcs := r_int_abs_bounds c
      have hcm := cr_mul_abs_bound
        (Rat.mul_nonneg Rat.natCast_nonneg (@Rat.pow_nonneg B (k - 1) hB))
        ⟨(CReal.ofRat_le_iff _ _).mpr hcs.1, (CReal.ofRat_le_iff _ _).mpr hcs.2⟩
        (hmono k x y hx1 hx2 hy1 hy2)
      have hr2 := h2 x y hx1 hx2 hy1 hy2
      simp only [polyDivDiffAux]
      change CReal.ofRat (-(M1 + M2)) ≤
          (CReal.ofRat (c : Rat) * (monoDivDiff k (x, 0) (y, 0)).1 - 0 * (monoDivDiff k (x, 0) (y,
            0)).2) + (polyDivDiffAux (k + 1) cs (x, 0) (y, 0)).1 ∧
        (CReal.ofRat (c : Rat) * (monoDivDiff k (x, 0) (y, 0)).1 - 0 * (monoDivDiff k (x, 0) (y,
          0)).2) + (polyDivDiffAux (k + 1) cs (x, 0) (y, 0)).1 ≤ CReal.ofRat (M1 + M2)
      rw [CReal.zero_mul, CReal.sub_zero, CReal.ofRat_neg, CReal.ofRat_add]
      rw [CReal.ofRat_neg] at hcm hr2; exact cr_sym_add2 hcm hr2
  cases P with
  | nil =>
    refine ⟨0, Rat.le_refl, fun _ _ _ _ _ _ => ?_⟩
    change CReal.ofRat (-0) ≤ (0 : CReal) ∧ (0 : CReal) ≤ CReal.ofRat 0
    rw [Rat.neg_zero, CReal.ofRat_zero]; exact ⟨CReal.le_refl _, CReal.le_refl _⟩
  | cons _ cs => exact haux cs 1

/-- **Real Polynomial Lipschitz Continuity:** on any bounded interval `[-B, B]`, `P(x)` is
Lipschitz with an explicit rational constant `M ≥ 0`. -/
theorem evalZPolyC_real_lipschitz (P : FmpzPoly) (B : Rat) (hB : 0 ≤ B) :
    ∃ M : Rat, 0 ≤ M ∧ ∀ x y : CReal,
      CReal.ofRat (-B) ≤ x → x ≤ CReal.ofRat B →
      CReal.ofRat (-B) ≤ y → y ≤ CReal.ofRat B →
      cRealAbs ((evalZPolyC P (x, 0)).1 - (evalZPolyC P (y, 0)).1) ≤
        CReal.ofRat M * cRealAbs (x - y) := by
  obtain ⟨M, hM, hbd⟩ := evalZPolyC_real_divDiff_bound P B hB
  refine ⟨M, hM, fun x y hx1 hx2 hy1 hy2 => ?_⟩
  have hfst := congrArg Prod.fst (evalZPolyComplex_sub_eq_mul_divDiff P (x, 0) (y, 0))
  rw [← evalZPolyC_eq_evalZPolyComplex, ← evalZPolyC_eq_evalZPolyComplex] at hfst
  change (evalZPolyC P (x, 0)).1 - (evalZPolyC P (y, 0)).1 =
    (x - y) * (polyDivDiff P (x, 0) (y, 0)).1 - (0 - 0) * (polyDivDiff P (x, 0) (y, 0)).2 at hfst
  rw [CReal.sub_self, CReal.zero_mul, CReal.sub_zero] at hfst; rw [hfst]
  obtain ⟨hl, hu⟩ := hbd x y hx1 hx2 hy1 hy2; rw [CReal.ofRat_neg] at hl
  rcases CReal.le_total 0 (x - y) with hxy | hxy
  · rw [cRealAbs_eq_of_nonneg hxy]
    have a := CReal.mul_le_mul_of_nonneg_left hl hxy
    rw [CReal.mul_neg, CReal.mul_comm (x - y) (CReal.ofRat M)] at a
    have b := CReal.mul_le_mul_of_nonneg_left hu hxy
    rw [CReal.mul_comm (x - y) (CReal.ofRat M)] at b
    exact cRealAbs_le_of_bounds a b
  · rw [cRealAbs_eq_of_nonpos hxy]
    have hny := cr_neg_nonneg hxy
    have a := CReal.mul_le_mul_of_nonneg_left hu hny
    rw [CReal.neg_mul, CReal.mul_comm (-(x - y)) (CReal.ofRat M)] at a
    have a' := CReal.neg_le_neg a; rw [CReal.neg_neg] at a'
    have b := CReal.mul_le_mul_of_nonneg_left hl hny
    rw [CReal.mul_neg, CReal.neg_mul (x - y) (polyDivDiff P (x, 0) (y, 0)).1] at b
    have b' := CReal.neg_le_neg b
    rw [CReal.neg_neg, CReal.neg_neg, CReal.mul_comm (-(x - y))] at b'
    exact cRealAbs_le_of_bounds a' b'

private def bisectRatStep (P : FmpzPoly) (ab : Rat × Rat) : Rat × Rat :=
  let m := (ab.1 + ab.2) / 2
  if evalZPoly P m ≤ 0 then (m, ab.2) else (ab.1, m)

private def bisectRatSeq (P : FmpzPoly) (lo hi : Rat) : Nat → Rat × Rat
  | 0 => (lo, hi)
  | n + 1 => bisectRatStep P (bisectRatSeq P lo hi n)

private theorem cr_approx_box (t : CReal) :
    ∃ B : Rat, 0 ≤ B ∧ CReal.ofRat (-(B - 1)) ≤ t ∧ t ≤ CReal.ofRat (B - 1) := by
  obtain ⟨qt0, ht0⟩ := creal_approx_rat t 0
  rw [twoPowInv_zero_m, CReal.ofRat_neg, CReal.ofRat_one] at ht0
  let B : Rat := qt0.abs + 3
  have hs := r_abs_sym qt0
  have hB0 : 0 ≤ B := Rat.add_nonneg (Rat.abs_nonneg (x := qt0)) (by decide)
  have hB1 : B - 1 = qt0.abs + 2 := by
    dsimp [B]; rw [Rat.sub_eq_add_neg, Rat.add_assoc, show (3 : Rat) + -1 = 2 by
      rw [← r_nadd 2 1 3 rfl, Rat.add_assoc, Rat.add_neg_cancel, Rat.add_zero]]
  refine ⟨B, hB0, ?_, ?_⟩
  · have h1 : -(B - 1) ≤ qt0 - 1 := by
      rw [hB1, Rat.neg_add, Rat.sub_eq_add_neg qt0, ← r_nadd 1 1 2 rfl, Rat.neg_add,
        ← Rat.add_assoc]
      exact r_add_le (Rat.le_trans
        (Rat.sub_eq_add_neg (-qt0.abs) 1 ▸ r_sub_le_self (by decide : (0 : Rat) ≤ 1)) hs.1)
        Rat.le_refl
    have c1 := (CReal.ofRat_le_iff _ _).mpr h1; rw [CReal.ofRat_sub, CReal.ofRat_one] at c1
    exact CReal.le_trans c1 (by
      have h := CReal.add_le_add_left (CReal.ofRat qt0) ht0.1
      rwa [← CReal.sub_eq_add_neg, CReal.sub_eq_add_neg t, CReal.add_comm t, ← CReal.add_assoc,
        CReal.add_neg_cancel, CReal.zero_add] at h)
  · have h2 : qt0 + 1 ≤ B - 1 := by
      rw [hB1, ← r_nadd 1 1 2 rfl, ← Rat.add_assoc, ← Rat.add_zero (qt0 + 1)]
      exact r_add_le (r_add_le hs.2 Rat.le_refl) (by decide)
    have c2 := (CReal.ofRat_le_iff _ _).mpr h2; rw [CReal.ofRat_add, CReal.ofRat_one] at c2
    exact CReal.le_trans (cr_le_add_of_sub_le ht0.2) c2

private theorem cr_lip_delta_mul_lt {M v : CReal} (hM : 0 ≤ M) (hv : (0 : CReal) < v) :
    let M1 := M + 1; let δ0 := v * M1⁻¹
    (0 : CReal) < δ0 ∧ ∀ d : CReal, 0 ≤ d → d < δ0 → M * d < v := by
  dsimp only
  have hM1 : (0 : CReal) < M + 1 := cr_lt_of_lt_of_le CReal.zero_lt_one (by
    rw [CReal.add_comm]; exact cr_self_le_add hM)
  refine ⟨cReal_mul_pos hv (cr_inv_pos hM1), fun d hd hlt => ?_⟩
  have h1 := CReal.mul_le_mul_of_nonneg_right (cr_self_le_add (a := M) CReal.zero_lt_one.1) hd
  have h2 := CReal.mul_lt_mul_of_pos_left hlt hM1
  rw [show (M + 1) * (v * (M + 1)⁻¹) = v * ((M + 1)⁻¹ * (M + 1)) by ac_rfl,
    CReal.inv_mul_cancel hM1.2.symm, CReal.mul_one] at h2
  exact cr_lt_of_le_of_lt h1 h2

private theorem cr_same_sign_of_abs_diff_lt {vx vy : CReal}
    (h : cRealAbs (vy - vx) < cRealAbs vx) : (0 : CReal) < vx * vy := by
  have hb := cr_abs_bounds (vy - vx)
  rcases CReal.le_total 0 vx with hpx | hpx
  · rw [cRealAbs_eq_of_nonneg hpx] at h
    have hpxp : (0 : CReal) < vx := cr_lt_of_le_of_lt (cRealAbs_nonneg _) h
    have hvy : (0 : CReal) < vy := by
      have h1 := cr_lt_of_lt_of_le (cr_neg_lt_neg h) hb.1
      have h2 := cr_add_lt_add_right vx h1
      rwa [CReal.neg_add_cancel, CReal.sub_eq_add_neg, CReal.add_assoc, CReal.neg_add_cancel,
        CReal.add_zero] at h2
    exact cReal_mul_pos hpxp hvy
  · rw [cRealAbs_eq_of_nonpos hpx] at h
    have hpxn : (0 : CReal) < -vx := cr_lt_of_le_of_lt (cRealAbs_nonneg _) h
    have hvy : (0 : CReal) < -vy := by
      have h1 := cr_lt_of_le_of_lt hb.2 h
      have h2 := cr_add_lt_add_right vx h1
      rw [CReal.neg_add_cancel, CReal.sub_eq_add_neg, CReal.add_assoc, CReal.neg_add_cancel,
        CReal.add_zero] at h2
      exact cr_neg_pos h2
    have hm := cReal_mul_pos hpxn hvy
    rwa [CReal.neg_mul, CReal.mul_neg, CReal.neg_neg] at hm

private theorem zPoly_ivt_rat_pos {P : FmpzPoly} {lo hi : Rat}
    (hlt : lo < hi) (hlo : evalZPoly P lo ≤ 0) (hhi : 0 ≤ evalZPoly P hi) :
    ∃ r : CReal, CReal.ofRat lo ≤ r ∧ r ≤ CReal.ofRat hi ∧ evalZPolyC P (r, 0) = (0, 0) := by
  let s := bisectRatSeq P lo hi
  have hinv : ∀ n : Nat,
      lo ≤ (s n).1 ∧ (s n).1 ≤ (s n).2 ∧ (s n).2 ≤ hi ∧
      (s n).2 - (s n).1 = (hi - lo) * twoPowInv n ∧
      evalZPoly P (s n).1 ≤ 0 ∧ 0 ≤ evalZPoly P (s n).2 := by
    intro n; induction n with
    | zero =>
      dsimp [s, bisectRatSeq]; rw [twoPowInv_zero_m, Rat.mul_one]
      exact ⟨Rat.le_refl, Rat.le_of_lt hlt, Rat.le_refl, rfl, hlo, hhi⟩
    | succ k ih =>
      obtain ⟨h1, h2, h3, h4, h5, h6⟩ := ih
      have hm := r_mid_bounds h2
      change lo ≤ (bisectRatStep P (s k)).1 ∧
        (bisectRatStep P (s k)).1 ≤ (bisectRatStep P (s k)).2 ∧
        (bisectRatStep P (s k)).2 ≤ hi ∧
        (bisectRatStep P (s k)).2 - (bisectRatStep P (s k)).1 = (hi - lo) * twoPowInv (k + 1) ∧
        evalZPoly P (bisectRatStep P (s k)).1 ≤ 0 ∧ 0 ≤ evalZPoly P (bisectRatStep P (s k)).2
      unfold bisectRatStep; dsimp only; split
      · rename_i hmid
        refine ⟨Rat.le_trans h1 hm.1, hm.2.1, h3, ?_, hmid, h6⟩
        rw [hm.2.2.2, h4, twoPowInv_succ_m, Rat.div_def, Rat.div_def, Rat.mul_assoc]
      · rename_i hmid
        refine ⟨h1, hm.1, Rat.le_trans hm.2.1 h3, ?_, h5, Rat.le_of_lt (Rat.not_le.mp hmid)⟩
        rw [hm.2.2.1, h4, twoPowInv_succ_m, Rat.div_def, Rat.div_def, Rat.mul_assoc]
  have hmono : ∀ m n : Nat, m ≤ n → (s m).1 ≤ (s n).1 ∧ (s n).2 ≤ (s m).2 := by
    intro m n hle; induction hle with
    | refl => exact ⟨Rat.le_refl, Rat.le_refl⟩
    | @step k _ ih =>
      have hm := r_mid_bounds (hinv k).2.1
      change _ ≤ (bisectRatStep P (s k)).1 ∧ (bisectRatStep P (s k)).2 ≤ _
      unfold bisectRatStep; dsimp only; split
      · exact ⟨Rat.le_trans ih.1 hm.1, ih.2⟩
      · exact ⟨ih.1, Rat.le_trans hm.2.1 ih.2⟩
  obtain ⟨K, hK⟩ := exists_two_pow_ge_rat (hi - lo)
  have hlenK : ∀ n : Nat, (s (n + K)).2 - (s (n + K)).1 ≤ twoPowInv n := by
    intro n; rw [(hinv (n + K)).2.2.2.1, twoPowInv_add_m]
    have h2K : ((2 ^ K : Nat) : Rat) * twoPowInv K = 1 := by
      unfold twoPowInv; rw [Rat.natCast_pow, Rat.div_def, Rat.one_mul]
      exact Rat.mul_inv_cancel _ (Rat.ne_of_gt (Rat.pow_pos (by decide)))
    have h1 := Rat.mul_le_mul_of_nonneg_right hK (Rat.le_of_lt (twoPowInv_pos_m K))
    rw [h2K] at h1
    have h2 := Rat.mul_le_mul_of_nonneg_left h1 (Rat.le_of_lt (twoPowInv_pos_m n))
    rw [Rat.mul_one] at h2
    rwa [show (hi - lo) * (twoPowInv n * twoPowInv K) =
      twoPowInv n * ((hi - lo) * twoPowInv K) by ac_rfl]
  have hcauchy : ∀ m n : Nat,
      CReal.ofRat (-(twoPowInv m + twoPowInv n)) ≤
        CReal.ofRat (s (m + K)).1 - CReal.ofRat (s (n + K)).1 ∧
      CReal.ofRat (s (m + K)).1 - CReal.ofRat (s (n + K)).1 ≤
        CReal.ofRat (twoPowInv m + twoPowInv n) := by
    intro m n; rw [← CReal.ofRat_sub, CReal.ofRat_le_iff, CReal.ofRat_le_iff]
    have hpM := Rat.le_of_lt (twoPowInv_pos_m m); have hpN := Rat.le_of_lt (twoPowInv_pos_m n)
    have hord : ∀ {a b : Nat}, a ≤ b →
        0 ≤ (s (b + K)).1 - (s (a + K)).1 ∧ (s (b + K)).1 - (s (a + K)).1 ≤ twoPowInv a := by
      intro a b hab; have hm := hmono (a + K) (b + K) (Nat.add_le_add_right hab K)
      exact ⟨r_sub_nn hm.1,
        Rat.le_trans (r_sub_le_sub (Rat.le_trans (hinv (b + K)).2.1 hm.2) Rat.le_refl) (hlenK a)⟩
    rcases Nat.le_total m n with hmn | hnm
    · have ho := hord hmn
      have h1 := Rat.neg_le_neg (Rat.le_trans ho.2 (r_self_le_add hpN))
      have h2 := Rat.neg_le_neg ho.1
      rw [Rat.neg_sub] at h1 h2; rw [Rat.neg_zero] at h2
      exact ⟨h1, Rat.le_trans h2 (Rat.add_nonneg hpM hpN)⟩
    · have ho := hord hnm
      exact ⟨r_neg_le_of_nonneg ho.1 (Rat.add_nonneg hpM hpN),
        Rat.le_trans ho.2 (by rw [Rat.add_comm]; exact r_self_le_add hpM)⟩
  obtain ⟨L, hL⟩ := creal_cauchy_complete (fun n => CReal.ofRat (s (n + K)).1) hcauchy
  have hL_in : CReal.ofRat lo ≤ L ∧ L ≤ CReal.ofRat hi :=
    ⟨CReal.le_of_forall_add_twoPowInv (C := 4) (by decide) fun n =>
        CReal.le_trans ((CReal.ofRat_le_iff _ _).mpr (hinv (n + K)).1)
          (cr_le_add_of_sub_le (hL n).2),
     CReal.le_of_forall_add_twoPowInv (C := 4) (by decide) fun n => by
        have h1 := CReal.neg_le_neg (hL n).1; rw [CReal.ofRat_neg, CReal.neg_neg, cr_neg_sub] at h1
        exact CReal.le_trans (cr_le_add_of_sub_le h1) (CReal.add_le_add_right _
          ((CReal.ofRat_le_iff _ _).mpr (Rat.le_trans (hinv (n + K)).2.1 (hinv (n + K)).2.2.1)))⟩
  let B : Rat := max lo.abs hi.abs + 1
  have hB0 : 0 ≤ B := Rat.add_nonneg (Rat.le_trans (Rat.abs_nonneg (x := lo)) (r_le_max_left _ _))
    (by decide)
  obtain ⟨M, hM0, hLip⟩ := evalZPolyC_real_lipschitz P B hB0
  have hBin : ∀ r : CReal, CReal.ofRat lo ≤ r → r ≤ CReal.ofRat hi →
      CReal.ofRat (-B) ≤ r ∧ r ≤ CReal.ofRat B := fun r h1 h2 => by
    have hloB : -B ≤ lo := Rat.le_trans (Rat.neg_le_neg (Rat.le_trans (r_le_max_left _ _)
      (r_self_le_add (by decide)))) (r_abs_sym lo).1
    have hhiB : hi ≤ B := Rat.le_trans (r_abs_sym hi).2
      (Rat.le_trans (r_le_max_right _ _) (r_self_le_add (by decide)))
    exact ⟨CReal.le_trans ((CReal.ofRat_le_iff _ _).mpr hloB) h1,
      CReal.le_trans h2 ((CReal.ofRat_le_iff _ _).mpr hhiB)⟩
  have hPL0 : (evalZPolyC P (L, 0)).1 = 0 := by
    apply CReal.le_antisymm
    · apply CReal.le_of_forall_add_twoPowInv (C := M * 4) (Rat.mul_nonneg hM0 (by decide)); intro n
      have haIn : CReal.ofRat lo ≤ CReal.ofRat (s (n + K)).1 ∧
          CReal.ofRat (s (n + K)).1 ≤ CReal.ofRat hi :=
        ⟨(CReal.ofRat_le_iff _ _).mpr (hinv (n + K)).1,
         (CReal.ofRat_le_iff _ _).mpr (Rat.le_trans (hinv (n + K)).2.1 (hinv (n + K)).2.2.1)⟩
      have hlp := hLip L (CReal.ofRat (s (n + K)).1)
        (hBin L hL_in.1 hL_in.2).1 (hBin L hL_in.1 hL_in.2).2
        (hBin _ haIn.1 haIn.2).1 (hBin _ haIn.1 haIn.2).2
      have hdist : cRealAbs (L - CReal.ofRat (s (n + K)).1) ≤ CReal.ofRat (4 * twoPowInv n) :=
        cRealAbs_le_of_bounds
          (by have h := CReal.neg_le_neg (hL n).2; rwa [cr_neg_sub] at h)
          (by have h := CReal.neg_le_neg (hL n).1
              rwa [CReal.ofRat_neg, CReal.neg_neg, cr_neg_sub] at h)
      have hPa : (evalZPolyC P (CReal.ofRat (s (n + K)).1, 0)).1 ≤ 0 := by
        rw [evalZPolyC_ofRat]; exact (CReal.ofRat_le_iff _ 0).mpr (hinv (n + K)).2.2.2.2.1
      have hle2 := CReal.mul_le_mul_of_nonneg_left hdist ((CReal.ofRat_le_iff 0 _).mpr hM0)
      rw [← CReal.ofRat_mul, ← Rat.mul_assoc] at hle2
      have hbd := CReal.le_trans (cr_abs_bounds _).2 (CReal.le_trans hlp hle2)
      rw [CReal.zero_add]
      exact CReal.le_trans (cr_le_add_of_sub_le hbd)
        (by have h := CReal.add_le_add_right (CReal.ofRat (M * 4 * twoPowInv n)) hPa
            rwa [CReal.zero_add] at h)
    · apply CReal.le_of_forall_add_twoPowInv (C := M * 5) (Rat.mul_nonneg hM0 (by decide)); intro n
      have hbIn : CReal.ofRat lo ≤ CReal.ofRat (s (n + K)).2 ∧
          CReal.ofRat (s (n + K)).2 ≤ CReal.ofRat hi :=
        ⟨(CReal.ofRat_le_iff _ _).mpr (Rat.le_trans (hinv (n + K)).1 (hinv (n + K)).2.1),
         (CReal.ofRat_le_iff _ _).mpr (hinv (n + K)).2.2.1⟩
      have hlp := hLip (CReal.ofRat (s (n + K)).2) L
        (hBin _ hbIn.1 hbIn.2).1 (hBin _ hbIn.1 hbIn.2).2
        (hBin L hL_in.1 hL_in.2).1 (hBin L hL_in.1 hL_in.2).2
      have hdist : cRealAbs (CReal.ofRat (s (n + K)).2 - L) ≤ CReal.ofRat (5 * twoPowInv n) := by
        have hba : -CReal.ofRat (twoPowInv n) ≤ CReal.ofRat (s (n + K)).2 -
              CReal.ofRat (s (n + K)).1 ∧
            CReal.ofRat (s (n + K)).2 - CReal.ofRat (s (n + K)).1 ≤ CReal.ofRat (twoPowInv n) := by
          rw [← CReal.ofRat_neg, ← CReal.ofRat_sub, CReal.ofRat_le_iff, CReal.ofRat_le_iff]
          exact ⟨r_neg_le_of_nonneg (r_sub_nn (hinv (n + K)).2.1)
              (Rat.le_of_lt (twoPowInv_pos_m n)), hlenK n⟩
        have h4 := hL n; rw [CReal.ofRat_neg] at h4
        have hs := cr_sym_add2 h4 hba
        rw [show CReal.ofRat (s (n + K)).1 - L +
              (CReal.ofRat (s (n + K)).2 - CReal.ofRat (s (n + K)).1) =
              CReal.ofRat (s (n + K)).2 - L by
                simp only [CReal.sub_eq_add_neg]
                rw [show CReal.ofRat (s (n + K)).1 + -L + (CReal.ofRat (s (n + K)).2 +
                      -CReal.ofRat (s (n + K)).1) = CReal.ofRat (s (n + K)).2 + -L +
                      (CReal.ofRat (s (n + K)).1 + -CReal.ofRat (s (n + K)).1) by ac_rfl,
                  CReal.add_neg_cancel, CReal.add_zero],
            ← CReal.ofRat_add, show 4 * twoPowInv n + twoPowInv n = 5 * twoPowInv n by
              rw [← r_nadd 4 1 5 rfl, Rat.add_mul, Rat.one_mul]] at hs
        exact cRealAbs_le_of_bounds hs.1 hs.2
      have hPb : (0 : CReal) ≤ (evalZPolyC P (CReal.ofRat (s (n + K)).2, 0)).1 := by
        rw [evalZPolyC_ofRat]; exact (CReal.ofRat_le_iff 0 _).mpr (hinv (n + K)).2.2.2.2.2
      have hle2 := CReal.mul_le_mul_of_nonneg_left hdist ((CReal.ofRat_le_iff 0 _).mpr hM0)
      rw [← CReal.ofRat_mul, ← Rat.mul_assoc] at hle2
      exact CReal.le_trans hPb (cr_le_add_of_sub_le (CReal.le_trans (cr_abs_bounds _).2
        (CReal.le_trans hlp hle2)))
  exact ⟨L, hL_in.1, hL_in.2, Prod.ext hPL0 (evalZPolyC_real_im_zero P L)⟩

/-- **Constructive Intermediate Value Theorem on `Rat` endpoints:**
if `lo < hi` and `P(lo) * P(hi) < 0`, then `∃ r ∈ (lo, hi)` with `evalZPolyC P (r, 0) = (0, 0)`. -/
theorem zPoly_ivt_real {P : FmpzPoly} {lo hi : Rat}
    (hlt : lo < hi) (hopp : evalZPoly P lo * evalZPoly P hi < 0) :
    ∃ r : CReal, CReal.ofRat lo < r ∧ r < CReal.ofRat hi ∧ evalZPolyC P (r, 0) = (0, 0) := by
  have hneLo : evalZPoly P lo ≠ 0 := fun h0 => by
    rw [h0, Rat.zero_mul] at hopp; exact Rat.lt_irrefl hopp
  have hneHi : evalZPoly P hi ≠ 0 := fun h0 => by
    rw [h0, Rat.mul_zero] at hopp; exact Rat.lt_irrefl hopp
  have hex : ∃ r : CReal, CReal.ofRat lo ≤ r ∧ r ≤ CReal.ofRat hi ∧
      evalZPolyC P (r, 0) = (0, 0) := by
    by_cases hneg : evalZPoly P lo ≤ 0
    · have hpos : 0 ≤ evalZPoly P hi := by
        apply Classical.byContradiction; intro hnot
        have h1 := Rat.mul_pos (r_neg_pos (Rat.lt_of_le_of_ne hneg hneLo))
          (r_neg_pos (Rat.not_le.mp hnot))
        rw [Rat.neg_mul, Rat.mul_neg, Rat.neg_neg] at h1
        exact Rat.lt_irrefl (r_lt_trans hopp h1)
      exact zPoly_ivt_rat_pos hlt hneg hpos
    · have hposLo : 0 < evalZPoly P lo := Rat.not_le.mp hneg
      have hnegHi : evalZPoly P hi ≤ 0 := by
        apply Classical.byContradiction; intro hnot
        exact Rat.lt_irrefl (r_lt_trans hopp (Rat.mul_pos hposLo (Rat.not_le.mp hnot)))
      have hnegEval : ∀ x : Rat, evalZPoly (zPolyNeg P) x = -evalZPoly P x := fun x => by
        have h1 : evalZPolyC (zPolyNeg P) (CReal.ofRat x, 0) =
            -(evalZPolyC P (CReal.ofRat x, 0)) := by
          rw [evalZPolyC_eq_evalZPolyComplex, evalZPolyC_eq_evalZPolyComplex, evalZPolyComplex_neg]
        rw [evalZPolyC_ofRat, evalZPolyC_ofRat] at h1
        have h2 := congrArg Prod.fst h1
        change CReal.ofRat (evalZPoly (zPolyNeg P) x) = -CReal.ofRat (evalZPoly P x) at h2
        rw [← CReal.ofRat_neg] at h2; exact CReal.ofRat_inj.mp h2
      obtain ⟨r, hr1, hr2, hroot⟩ := zPoly_ivt_rat_pos (P := zPolyNeg P) hlt
        (by rw [hnegEval]; exact r_neg_le_of_nonneg Rat.le_refl (Rat.le_of_lt hposLo))
        (by rw [hnegEval]; exact Rat.neg_zero ▸ Rat.neg_le_neg hnegHi)
      refine ⟨r, hr1, hr2, ?_⟩
      rw [evalZPolyC_eq_evalZPolyComplex] at hroot ⊢; rw [evalZPolyComplex_neg] at hroot
      exact Prod.ext
        (by have h := congrArg Neg.neg (congrArg Prod.fst hroot)
            change -(-(evalZPolyComplex P (r, 0)).1) = -0 at h
            rwa [CReal.neg_neg, CReal.neg_zero] at h)
        (by have h := congrArg Neg.neg (congrArg Prod.snd hroot)
            change -(-(evalZPolyComplex P (r, 0)).2) = -0 at h
            rwa [CReal.neg_neg, CReal.neg_zero] at h)
  obtain ⟨r, hr1, hr2, hroot⟩ := hex
  have hne1 : CReal.ofRat lo ≠ r := fun heq => by
    subst heq; rw [evalZPolyC_ofRat] at hroot
    exact hneLo (CReal.ofRat_inj.mp (congrArg Prod.fst hroot))
  have hne2 : r ≠ CReal.ofRat hi := fun heq => by
    subst heq; rw [evalZPolyC_ofRat] at hroot
    exact hneHi (CReal.ofRat_inj.mp (congrArg Prod.fst hroot))
  exact ⟨r, ⟨hr1, hne1⟩, ⟨hr2, hne2⟩, hroot⟩

/-- **Constructive Intermediate Value Theorem on `CReal` endpoints:**
if `a < b` and `P(a)` and `P(b)` have opposite nonzero signs, then `∃ r ∈ (a, b)` with `P(r) = 0`.
-/
theorem zPoly_ivt_creal {P : FmpzPoly} {a b : CReal} (hlt : a < b)
    (hopp : (evalZPolyC P (a, 0)).1 * (evalZPolyC P (b, 0)).1 < 0) :
    ∃ r : CReal, a < r ∧ r < b ∧ evalZPolyC P (r, 0) = (0, 0) := by
  obtain ⟨Ba, _, ha1, ha2⟩ := cr_approx_box a; obtain ⟨Bb, _, hb1, hb2⟩ := cr_approx_box b
  let B : Rat := max Ba Bb
  have hB0 : 0 ≤ B := Rat.le_trans ‹0 ≤ Ba› (r_le_max_left _ _)
  have hbm : ∀ {x : CReal} {Bx : Rat}, Bx ≤ B → CReal.ofRat (-(Bx - 1)) ≤ x →
      x ≤ CReal.ofRat (Bx - 1) → CReal.ofRat (-B) ≤ x ∧ x ≤ CReal.ofRat B := fun hle hx1 hx2 =>
    ⟨CReal.le_trans ((CReal.ofRat_le_iff _ _).mpr (Rat.neg_le_neg (Rat.le_trans
        (r_sub_le_self (by decide)) hle))) hx1,
     CReal.le_trans hx2 ((CReal.ofRat_le_iff _ _).mpr (Rat.le_trans
        (r_sub_le_self (by decide)) hle))⟩
  have haB := hbm (r_le_max_left _ _) ha1 ha2; have hbB := hbm (r_le_max_right _ _) hb1 hb2
  obtain ⟨M, hM0, hLip⟩ := evalZPolyC_real_lipschitz P B hB0
  have hnear : ∀ x : CReal, CReal.ofRat (-B) ≤ x → x ≤ CReal.ofRat B →
      (evalZPolyC P (x, 0)).1 ≠ 0 →
      ∃ δ : CReal, 0 < δ ∧ ∀ y : CReal, CReal.ofRat (-B) ≤ y → y ≤ CReal.ofRat B →
        cRealAbs (y - x) < δ → (0 : CReal) < (evalZPolyC P (x, 0)).1 * (evalZPolyC P (y, 0)).1 := by
    intro x hx1 hx2 hnx
    have hdl := cr_lip_delta_mul_lt ((CReal.ofRat_le_iff 0 M).mpr hM0) (cr_abs_pos_of_ne hnx)
    exact ⟨_, hdl.1, fun y hy1 hy2 hd => cr_same_sign_of_abs_diff_lt (cr_lt_of_le_of_lt
      (hLip y x hy1 hy2 hx1 hx2) (hdl.2 _ (cRealAbs_nonneg _) hd))⟩
  have hna : (evalZPolyC P (a, 0)).1 ≠ 0 := fun h0 => by
    rw [h0, CReal.zero_mul] at hopp; exact hopp.2 rfl
  have hnb : (evalZPolyC P (b, 0)).1 ≠ 0 := fun h0 => by
    rw [h0, CReal.mul_zero] at hopp; exact hopp.2 rfl
  obtain ⟨δa, hδa, hnaSpec⟩ := hnear a haB.1 haB.2 hna
  obtain ⟨δb, hδb, hnbSpec⟩ := hnear b hbB.1 hbB.2 hnb
  let mid : CReal := CReal.ofRat (1 / 2) * (a + b)
  have hamid := cReal_half_between hlt
  let a' := cRealMin mid (a + δa); let b' := cRealMax mid (b - δb)
  have ha' : a < a' ∧ a' ≤ mid ∧ a' ≤ a + δa := by
    obtain ⟨h1, h2, h3⟩ := cRealMin_spec mid (a + δa)
    refine ⟨?_, h1, h2⟩; dsimp only [a']
    rcases h3 with h3 | h3 <;> rw [h3]; exact hamid.1; exact cr_self_lt_add hδa
  have hb' : b' < b ∧ mid ≤ b' ∧ b - δb ≤ b' := by
    obtain ⟨h1, h2, h3⟩ := cRealMax_spec mid (b - δb)
    refine ⟨?_, h1, h2⟩; dsimp only [b']
    rcases h3 with h3 | h3 <;> rw [h3]; exact hamid.2; exact cr_sub_lt_self hδb
  obtain ⟨qa, hqa1, hqa2⟩ := cReal_exists_rat_between ha'.1
  obtain ⟨qb, hqb1, hqb2⟩ := cReal_exists_rat_between hb'.1
  have hqa_lt_qb : qa < qb := (CReal.ofRat_lt_iff qa qb).mp
    (cr_lt_trans (cr_lt_of_lt_of_le hqa2 ha'.2.1) (cr_lt_of_le_of_lt hb'.2.1 hqb1))
  have hqa_lt_b : CReal.ofRat qa < b := cr_lt_trans (cr_lt_of_lt_of_le hqa2 ha'.2.1) hamid.2
  have ha_lt_qb : a < CReal.ofRat qb := cr_lt_trans hamid.1 (cr_lt_of_le_of_lt hb'.2.1 hqb1)
  have hsameA := hnaSpec (CReal.ofRat qa) (CReal.le_trans haB.1 hqa1.1)
    (CReal.le_trans hqa_lt_b.1 hbB.2)
    (by rw [cRealAbs_eq_of_nonneg (CReal.sub_nonneg_iff.mpr hqa1.1)]
        exact cr_sub_lt_of_lt_add (cr_lt_of_lt_of_le hqa2 ha'.2.2))
  have hsameB := hnbSpec (CReal.ofRat qb) (CReal.le_trans haB.1 ha_lt_qb.1)
    (CReal.le_trans hqb2.1 hbB.2)
    (by rw [cRealAbs_eq_of_nonpos (CReal.neg_zero ▸ CReal.neg_le_neg
            (CReal.sub_nonneg_iff.mpr hqb2.1) |> fun h => by rwa [cr_neg_sub] at h), cr_neg_sub]
        have h1 := cr_lt_of_le_of_lt hb'.2.2 hqb1
        have h2 := cr_add_lt_add_right (-CReal.ofRat qb + δb) h1
        rw [CReal.sub_eq_add_neg b (CReal.ofRat qb)]
        rwa [CReal.sub_eq_add_neg b δb,
          show b + -δb + (-CReal.ofRat qb + δb) = b + -CReal.ofRat qb + (δb + -δb) by ac_rfl,
          show CReal.ofRat qb + (-CReal.ofRat qb + δb) = δb + (CReal.ofRat qb + -CReal.ofRat qb) by
            ac_rfl,
          CReal.add_neg_cancel, CReal.add_neg_cancel, CReal.add_zero, CReal.add_zero] at h2)
  have hoppQ : evalZPoly P qa * evalZPoly P qb < 0 := by
    rw [← CReal.ofRat_lt_iff, CReal.ofRat_mul, CReal.ofRat_zero]
    rw [evalZPolyC_ofRat] at hsameA hsameB; dsimp only at hsameA hsameB
    have hprod := cReal_mul_pos hsameA hsameB
    rw [show ((evalZPolyC P (a, 0)).1 * CReal.ofRat (evalZPoly P qa)) *
          ((evalZPolyC P (b, 0)).1 * CReal.ofRat (evalZPoly P qb)) =
        ((evalZPolyC P (a, 0)).1 * (evalZPolyC P (b, 0)).1) *
          (CReal.ofRat (evalZPoly P qa) * CReal.ofRat (evalZPoly P qb)) by ac_rfl] at hprod
    rcases CReal.le_total 0 (CReal.ofRat (evalZPoly P qa) * CReal.ofRat (evalZPoly P qb)) with h | h
    · exfalso
      have h1 := CReal.mul_nonneg (cr_neg_pos hopp).1 h; rw [CReal.neg_mul] at h1
      have h2 := CReal.neg_le_neg h1; rw [CReal.neg_neg, CReal.neg_zero] at h2
      exact cr_not_lt_of_le h2 hprod
    · exact ⟨h, fun h0 => by rw [h0, CReal.mul_zero] at hprod; exact hprod.2 rfl⟩
  obtain ⟨r, hr1, hr2, hroot⟩ := zPoly_ivt_real hqa_lt_qb hoppQ
  exact ⟨r, cr_lt_trans hqa1 hr1, cr_lt_trans hr2 hqb2, hroot⟩

/-! ## 2. Bisection + Derivative-Nonzero Uniqueness (`zPoly_bisect_cert_sound`) -/

private theorem arbVal_contains_between {v : ArbVal} {x y z : CReal}
    (hx : v.contains x) (hy : v.contains y) (h1 : x ≤ z) (h2 : z ≤ y) : v.contains z := by
  cases v with
  | indet => trivial
  | ball b => exact ⟨CReal.le_trans hx.1 h1, CReal.le_trans h2 hy.2⟩

/-- **Bisection Certification Soundness (`qqbar_bisect_refine_real`):**
handles BOTH IVT sign-change brackets (`P(lo) * P(hi) < 0`) and exact midpoint roots
(`P((lo + hi) / 2) = 0`) uniformly when `0 ∉ P'(hull([lo], [hi]) × {0})`:
proves `P ≠ []`, `P(lo) * P(hi) < 0`, and unique root `(r, 0)` in both `[lo, hi]` and `zw`! -/
theorem zPoly_bisect_cert_sound {P : FmpzPoly} {lo hi : Rat} {hullRe : ArbVal} {D : AcbVal}
    (hlt : lo < hi)
    (hbr : evalZPoly P lo * evalZPoly P hi < 0 ∨ evalZPoly P ((lo + hi) / 2) = 0)
    (hloIn : hullRe.contains (CReal.ofRat lo))
    (hhiIn : hullRe.contains (CReal.ofRat hi))
    (hD : ∀ u : CComplex, AcbVal.contains u (hullRe, .ball (RatBall.point 0)) →
      D.contains (evalZPolyC (zPolyDeriv P) u))
    (hD0 : ¬ D.contains (0, 0)) :
    let zw : AcbVal := (hullRe, .ball (RatBall.point 0))
    P ≠ [] ∧ evalZPoly P lo * evalZPoly P hi < 0 ∧
    ∃ r : CReal,
      CReal.ofRat lo < r ∧ r < CReal.ofRat hi ∧
      evalZPolyC P (r, 0) = (0, 0) ∧
      (∀ r2 : CReal, CReal.ofRat lo ≤ r2 → r2 ≤ CReal.ofRat hi →
        evalZPolyC P (r2, 0) = (0, 0) → r2 = r) ∧
      zw.contains (r, 0) ∧
      (∀ w : CComplex, zw.contains w → evalZPolyC P w = (0, 0) → w = (r, 0)) := by
  intro zw
  have hD' : ∀ u : CComplex, zw.contains u → D.contains (evalZPolyComplex (zPolyDeriv P) u) := by
    intro u hu; rw [← evalZPolyC_eq_evalZPolyComplex]; exact hD u hu
  have huniqZw := qqbar_unique_root_of_any_deriv_encl hD' hD0
  have h0in : ArbVal.contains (0 : CReal) (.ball (RatBall.point 0)) := ArbVal.contains_point 0
  have hzwIn : ∀ r : CReal, CReal.ofRat lo ≤ r → r ≤ CReal.ofRat hi → zw.contains (r, 0) :=
    fun r h1 h2 => ⟨arbVal_contains_between hloIn hhiIn h1 h2, h0in⟩
  have hPne : P ≠ [] := by
    intro h0; subst h0
    have hDlo := hD (CReal.ofRat lo, 0) ⟨hloIn, h0in⟩
    exact hD0 hDlo
  have hD1nz : ¬ D.1.contains 0 := by
    intro h0
    have hDlo := hD (CReal.ofRat lo, 0) ⟨hloIn, h0in⟩
    have him0 : (evalZPolyC (zPolyDeriv P) (CReal.ofRat lo, 0)).2 = 0 :=
      evalZPolyC_real_im_zero _ _
    have hD20 : D.2.contains 0 := him0 ▸ hDlo.2
    exact hD0 ⟨h0, hD20⟩
  have hDsign : (∀ d : CReal, D.1.contains d → (0 : CReal) < d) ∨
      (∀ d : CReal, D.1.contains d → d < (0 : CReal)) := by
    cases hD1 : D.1 with
    | indet => rw [hD1] at hD1nz; exact absurd trivial hD1nz
    | ball b =>
      rw [hD1] at hD1nz
      have hnot : ¬ (b.mid - b.rad ≤ 0 ∧ 0 ≤ b.mid + b.rad) := fun ⟨h1, h2⟩ =>
        hD1nz ⟨(CReal.ofRat_le_iff _ 0).mpr h1, (CReal.ofRat_le_iff 0 _).mpr h2⟩
      by_cases hpos : 0 < b.mid - b.rad
      · exact Or.inl fun d hd => cr_lt_of_lt_of_le ((CReal.ofRat_lt_iff 0 _).mpr hpos) hd.1
      · refine Or.inr fun d hd => cr_lt_of_le_of_lt hd.2 ((CReal.ofRat_lt_iff _ 0).mpr ?_)
        exact Rat.not_le.mp fun hge => hnot ⟨Rat.not_lt.mp hpos, hge⟩
  have hstrictMono : ∀ (x y : Rat), lo ≤ x → x < y → y ≤ hi →
      (evalZPoly P x < evalZPoly P y ∧ ∀ d, D.1.contains d → (0 : CReal) < d) ∨
      (evalZPoly P y < evalZPoly P x ∧ ∀ d, D.1.contains d → d < (0 : CReal)) := by
    intro x y hx hxy hy
    have hdiv := any_deriv_encl_contains_divDiff P
      (hzwIn (CReal.ofRat y) ((CReal.ofRat_le_iff _ _).mpr (Rat.le_trans hx (Rat.le_of_lt hxy)))
        ((CReal.ofRat_le_iff _ _).mpr hy))
      (hzwIn (CReal.ofRat x) ((CReal.ofRat_le_iff _ _).mpr hx)
        ((CReal.ofRat_le_iff _ _).mpr (Rat.le_trans (Rat.le_of_lt hxy) hy))) hD'
    have hfst := congrArg Prod.fst
      (evalZPolyComplex_sub_eq_mul_divDiff P (CReal.ofRat y, 0) (CReal.ofRat x, 0))
    rw [← evalZPolyC_eq_evalZPolyComplex, ← evalZPolyC_eq_evalZPolyComplex,
      evalZPolyC_ofRat, evalZPolyC_ofRat] at hfst
    change CReal.ofRat (evalZPoly P y) - CReal.ofRat (evalZPoly P x) =
      (CReal.ofRat y - CReal.ofRat x) * (polyDivDiff P (CReal.ofRat y, 0) (CReal.ofRat x, 0)).1 -
      (0 - 0) * _ at hfst
    rw [CReal.sub_self, CReal.zero_mul, CReal.sub_zero] at hfst
    have hyx : (0 : CReal) < CReal.ofRat y - CReal.ofRat x :=
      cr_sub_pos ((CReal.ofRat_lt_iff x y).mpr hxy)
    rcases hDsign with hpos | hneg
    · exact Or.inl ⟨(CReal.ofRat_lt_iff _ _).mp
        (cr_lt_of_sub_pos (hfst.symm ▸ cReal_mul_pos hyx (hpos _ hdiv.1))), hpos⟩
    · refine Or.inr ⟨(CReal.ofRat_lt_iff _ _).mp (cr_lt_of_sub_pos ?_), hneg⟩
      have hm := cReal_mul_pos hyx (cr_neg_pos (hneg _ hdiv.1))
      rwa [CReal.mul_neg, ← hfst, cr_neg_sub] at hm
  have hopp : evalZPoly P lo * evalZPoly P hi < 0 := by
    rcases hbr with h1 | hm0
    · exact h1
    · let m := (lo + hi) / 2
      have hm := rat_mid_strict_between hlt
      have hcontra : (∀ d, D.1.contains d → (0 : CReal) < d) →
          (∀ d, D.1.contains d → d < (0 : CReal)) → False := fun hp hn => by
        have hdiv := any_deriv_encl_contains_divDiff P
          (hzwIn (CReal.ofRat hi) ((CReal.ofRat_le_iff _ _).mpr (Rat.le_of_lt hlt))
            (CReal.le_refl _))
          (hzwIn (CReal.ofRat lo) (CReal.le_refl _)
            ((CReal.ofRat_le_iff _ _).mpr (Rat.le_of_lt hlt)))
          hD'
        exact cr_not_lt_of_le (hp _ hdiv.1).1 (hn _ hdiv.1)
      rcases hstrictMono lo m Rat.le_refl hm.1 (Rat.le_of_lt hm.2) with ⟨h1, hpos⟩ | ⟨h1, hneg⟩
      · rcases hstrictMono m hi (Rat.le_of_lt hm.1) hm.2 Rat.le_refl with ⟨h2, _⟩ | ⟨_, hneg⟩
        · rw [hm0] at h1 h2
          have h := Rat.neg_lt_neg (Rat.mul_pos (r_neg_pos h1) h2)
          rwa [Rat.neg_mul, Rat.neg_neg, Rat.neg_zero] at h
        · exact False.elim (hcontra hpos hneg)
      · rcases hstrictMono m hi (Rat.le_of_lt hm.1) hm.2 Rat.le_refl with ⟨_, hpos⟩ | ⟨h2, _⟩
        · exact False.elim (hcontra hpos hneg)
        · rw [hm0] at h1 h2
          have h := Rat.neg_lt_neg (Rat.mul_pos h1 (r_neg_pos h2))
          rwa [Rat.mul_neg, Rat.neg_neg, Rat.neg_zero] at h
  obtain ⟨r, hr1, hr2, hroot⟩ := zPoly_ivt_real hlt hopp
  refine ⟨hPne, hopp, r, hr1, hr2, hroot, ?_, hzwIn r hr1.1 hr2.1, ?_⟩
  · intro r2 h1 h2 hr20
    have heq := huniqZw (r2, 0) (r, 0) (hzwIn r2 h1 h2) (hzwIn r hr1.1 hr2.1)
      (by rwa [← evalZPolyC_eq_evalZPolyComplex]) (by rwa [← evalZPolyC_eq_evalZPolyComplex])
    exact congrArg Prod.fst heq
  · intro w hw hpw
    exact huniqZw w (r, 0) hw (hzwIn r hr1.1 hr2.1)
      (by rwa [← evalZPolyC_eq_evalZPolyComplex]) (by rwa [← evalZPolyC_eq_evalZPolyComplex])

/-! ## 3. Sturm's Theorem (`sturm_var_diff_ge_card_roots`, `sturm_roots_complete`) -/

private noncomputable def zPolySgnReal (P : FmpzPoly) (x : CReal) : Int :=
  haveI := Classical.propDecidable
  let v := (evalZPolyC P (x, 0)).1
  if v < 0 then -1 else if 0 < v then 1 else 0

private noncomputable def sturmVarReal (S : List FmpzPoly) (x : CReal) : Nat :=
  sturmVarAux 0 (S.map fun P => zPolySgnReal P x)

private theorem zPolySgnReal_ofRat (P : FmpzPoly) (x : Rat) :
    zPolySgnReal P (CReal.ofRat x) = zPolySgnRat P x := by
  unfold zPolySgnReal zPolySgnRat
  rw [evalZPolyC_ofRat]; dsimp only
  by_cases h1 : evalZPoly P x < 0
  · have c1 : CReal.ofRat (evalZPoly P x) < 0 := (CReal.ofRat_lt_iff _ 0).mpr h1
    simp [h1, c1]
  · have c1 : ¬ CReal.ofRat (evalZPoly P x) < 0 := fun h => h1 ((CReal.ofRat_lt_iff _ 0).mp h)
    by_cases h2 : 0 < evalZPoly P x
    · have c2 : 0 < CReal.ofRat (evalZPoly P x) := (CReal.ofRat_lt_iff 0 _).mpr h2
      simp [h1, c1, h2, c2]
    · have c2 : ¬ 0 < CReal.ofRat (evalZPoly P x) := fun h => h2 ((CReal.ofRat_lt_iff 0 _).mp h)
      simp [h1, c1, h2, c2]

private theorem sturmVarReal_ofRat (S : List FmpzPoly) (x : Rat) :
    sturmVarReal S (CReal.ofRat x) = sturmVarList S x := by
  unfold sturmVarReal sturmVarList
  congr 1; apply List.map_congr_left; intro P _; exact zPolySgnReal_ofRat P x

private theorem sturm_head_eq {S : List FmpzPoly} {P : FmpzPoly} (hS : IsSturmChain S P) :
    (0 < S.length) ∧ (1 < S.length) ∧
    (∀ h0 : 0 < S.length, S[0]'h0 = P) ∧
    (∀ h1 : 1 < S.length, S[1]'h1 = zPolyDeriv P) ∧ P ∈ S := by
  obtain ⟨hS2, hS0, hS1, _, _, _⟩ := hS
  have h0 : 0 < S.length := Nat.lt_of_lt_of_le (by decide) hS2
  have h1 : 1 < S.length := Nat.lt_of_lt_of_le (by decide) hS2
  have heq0 : ∀ h : 0 < S.length, S[0]'h = P := fun h => by
    have ht := List.getElem?_eq_getElem h (l := S); rw [hS0] at ht; exact Option.some.inj ht.symm
  have heq1 : ∀ h : 1 < S.length, S[1]'h = zPolyDeriv P := fun h => by
    have ht := List.getElem?_eq_getElem h (l := S); rw [hS1] at ht; exact Option.some.inj ht.symm
  exact ⟨h0, h1, heq0, heq1, heq0 h0 ▸ List.getElem_mem h0⟩

private theorem sturmChain_no_common_and_last_nz {S : List FmpzPoly} {P : FmpzPoly}
    (hS : IsSturmChain S P) (hSimp : ZPolySimpleRoots P) (r : CReal) :
    (∀ (k : Nat) (hk : k + 1 < S.length),
      ¬ (evalZPolyC (S[k]'(Nat.lt_of_succ_lt hk)) (r, 0) = (0, 0) ∧
         evalZPolyC (S[k + 1]'hk) (r, 0) = (0, 0))) ∧
    (∀ (hLast : S.length - 1 < S.length), evalZPolyC (S[S.length - 1]'hLast) (r, 0) ≠ (0, 0)) := by
  have ⟨h0L, _, heq0, heq1, _⟩ := sturm_head_eq hS
  obtain ⟨hS2, _, _, hNorm, hStep, hTerm⟩ := hS
  have hnoAdj : ∀ (k : Nat) (hk : k + 1 < S.length),
      ¬ (evalZPolyC (S[k]'(Nat.lt_of_succ_lt hk)) (r, 0) = (0, 0) ∧
         evalZPolyC (S[k + 1]'hk) (r, 0) = (0, 0)) := by
    intro k; induction k with
    | zero =>
      intro hk ⟨h0, h1⟩; rw [heq0 h0L] at h0; rw [heq1 hk] at h1; exact hSimp (r, 0) h0 h1
    | succ j ih =>
      intro hk ⟨h1, h2⟩
      obtain ⟨Q, c, _, hrel⟩ := hStep j hk
      have hev := congrArg (fun p => evalQPolyC p (r, 0)) hrel
      rw [evalQPolyC_ofZPoly_one, evalQPolyC_sub, evalQPolyC_mul, evalQPolyC_scale,
        evalQPolyC_ofZPoly_one, evalQPolyC_ofZPoly_one, h1, h2] at hev
      have h0 : evalZPolyC (S[j]'(Nat.lt_of_succ_lt (Nat.lt_of_succ_lt hk))) (r, 0) = (0, 0) := by
        have hre := congrArg Prod.fst hev; have him := congrArg Prod.snd hev
        change (evalZPolyC (S[j]'_) (r, 0)).1 =
          ((evalQPolyC Q (r, 0)).1 * 0 - (evalQPolyC Q (r, 0)).2 * 0) -
          (CReal.ofRat c * 0 - 0 * 0) at hre
        change (evalZPolyC (S[j]'_) (r, 0)).2 =
          ((evalQPolyC Q (r, 0)).1 * 0 + (evalQPolyC Q (r, 0)).2 * 0) -
          (CReal.ofRat c * 0 + 0 * 0) at him
        simp only [CReal.mul_zero, CReal.sub_zero, CReal.add_zero] at hre him
        exact Prod.ext hre him
      exact ih (Nat.lt_of_succ_lt hk) ⟨h0, h1⟩
  refine ⟨hnoAdj, fun hLast hlast0 => ?_⟩
  have hPrev : S.length - 2 < S.length := Nat.sub_lt h0L (by decide)
  rcases hTerm hLast hPrev with hlen1 | hdvd
  · obtain ⟨hnL, hneL⟩ := hNorm _ (List.getElem_mem hLast)
    cases hEqL : S[S.length - 1]'hLast with
    | nil => exact hneL hEqL
    | cons c cs =>
      cases cs with
      | cons _ _ => rw [hEqL] at hlen1; simp at hlen1
      | nil =>
        have hcnz : c ≠ 0 := by
          have := zPolyIsNormal_last_ne_zero hnL hneL; simpa [hEqL] using this
        rw [hEqL] at hlast0; unfold evalZPolyC at hlast0
        have h1 := congrArg Prod.fst hlast0
        change CReal.ofRat (c : Rat) + (r * 0 - 0 * 0) = 0 at h1
        simp only [CReal.mul_zero, CReal.sub_zero, CReal.add_zero] at h1
        exact hcnz (Rat.intCast_inj.mp (CReal.ofRat_inj.mp h1))
  · obtain ⟨Q, hQ⟩ := hdvd
    have hev := congrArg (fun p => evalQPolyC p (r, 0)) hQ
    rw [evalQPolyC_eq_evalQPolyComplex, evalQPolyComplex_normalise,
      ← evalQPolyC_eq_evalQPolyComplex, evalQPolyC_ofZPoly_one,
      evalQPolyC_mul, evalQPolyC_ofZPoly_one, hlast0] at hev
    have hprev0 : evalZPolyC (S[S.length - 2]'hPrev) (r, 0) = (0, 0) := by
      have hre := congrArg Prod.fst hev; have him := congrArg Prod.snd hev
      change (evalZPolyC (S[S.length - 2]'hPrev) (r, 0)).1 =
        (evalQPolyC Q (r, 0)).1 * 0 - (evalQPolyC Q (r, 0)).2 * 0 at hre
      change (evalZPolyC (S[S.length - 2]'hPrev) (r, 0)).2 =
        (evalQPolyC Q (r, 0)).1 * 0 + (evalQPolyC Q (r, 0)).2 * 0 at him
      simp only [CReal.mul_zero, CReal.sub_zero, CReal.add_zero] at hre him
      exact Prod.ext hre him
    have hidx : S.length - 2 + 1 = S.length - 1 := by
      have h1 : S.length - 2 + 2 = S.length := Nat.sub_add_cancel hS2; rw [← h1]; rfl
    exact hnoAdj (S.length - 2) (hidx.symm ▸ hLast) ⟨hprev0, by simpa [hidx] using hlast0⟩

private theorem sturmVarAux_change_sign_middle (last a b : Int) (x y : Int)
    (ha : a = -1 ∨ a = 1) (hb : b = -a)
    (hx : x = -1 ∨ x = 0 ∨ x = 1) (hy : y = -1 ∨ y = 0 ∨ y = 1) (rest : List Int) :
    sturmVarAux last (a :: x :: b :: rest) = sturmVarAux last (a :: y :: b :: rest) := by
  subst hb
  rcases ha with rfl | rfl <;> rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;>
    simp [sturmVarAux]

private theorem list_nodup_card_le {α : Type _} :
    ∀ (l1 l2 : List α), l1.Nodup → (∀ x ∈ l1, x ∈ l2) → l1.length ≤ l2.length := by
  intro l1; induction l1 with
  | nil => intro _ _ _; exact Nat.zero_le _
  | cons x xs ih =>
    intro l2 hnd hsub
    obtain ⟨hxNot, hxsNd⟩ := List.nodup_cons.mp hnd
    let p : α → Bool := fun y => haveI := Classical.propDecidable; !decide (y = x)
    let l2' := l2.filter p
    have hlt : l2'.length < l2.length := by
      have hxIn : x ∈ l2 := hsub x (List.mem_cons_self ..)
      clear ih hsub hnd hxNot hxsNd
      induction l2 with
      | nil => simp at hxIn
      | cons a as iha =>
        dsimp only [l2'] at iha ⊢
        rcases List.mem_cons.mp hxIn with rfl | hm
        · have hp : p x = false := by simp [p]
          simp only [List.filter_cons, hp, Bool.false_eq_true, ↓reduceIte, List.length_cons]
          exact Nat.lt_succ_of_le (List.length_filter_le p as)
        · have hsub' := iha hm
          simp only [List.filter_cons, List.length_cons]
          cases p a
          · simp only [Bool.false_eq_true, ↓reduceIte]; exact Nat.lt_succ_of_lt hsub'
          · simp only [↓reduceIte, List.length_cons]; exact Nat.succ_lt_succ hsub'
    have hsub' : ∀ y ∈ xs, y ∈ l2' := fun y hy => List.mem_filter.mpr
      ⟨hsub y (List.mem_cons_of_mem x hy), by simp [p]; exact fun h => hxNot (h ▸ hy)⟩
    exact Nat.le_trans (Nat.succ_le_succ (ih l2' hxsNd hsub')) hlt

private theorem nodup_getElem_inj {α : Type _} :
    ∀ {l : List α} (_hnd : l.Nodup) {i j : Nat} (hi : i < l.length) (hj : j < l.length),
      l[i]'hi = l[j]'hj → i = j := by
  intro l; induction l with
  | nil => intro _ _ _ hi; simp at hi
  | cons a as ih =>
    intro hnd i j hi hj heq
    obtain ⟨ha, has⟩ := List.nodup_cons.mp hnd
    cases i with
    | zero =>
      cases j with
      | zero => rfl
      | succ j' =>
        simp only [List.getElem_cons_zero, List.getElem_cons_succ] at heq
        exact absurd (heq ▸ List.getElem_mem (Nat.lt_of_succ_lt_succ hj)) ha
    | succ i' =>
      cases j with
      | zero =>
        simp only [List.getElem_cons_zero, List.getElem_cons_succ] at heq
        exact absurd (heq.symm ▸ List.getElem_mem (Nat.lt_of_succ_lt_succ hi)) ha
      | succ j' =>
        simp only [List.getElem_cons_succ] at heq
        exact congrArg Nat.succ (ih has (Nat.lt_of_succ_lt_succ hi) (Nat.lt_of_succ_lt_succ hj) heq)

private theorem sturmVarAux_congr_opp :
    ∀ (n : Nat) (last : Int) (xs ys : List Int),
      xs.length ≤ n → (hlen : xs.length = ys.length) →
      (∀ x ∈ xs, x = -1 ∨ x = 0 ∨ x = 1) →
      (∀ y ∈ ys, y = -1 ∨ y = 0 ∨ y = 1) →
      (∀ i (h1 : i < xs.length) (h2 : i < ys.length),
        xs[i]'h1 = ys[i]'h2 ∨
        ∃ (_ : 0 < i) (hi1 : i + 1 < xs.length) (a : Int), (a = -1 ∨ a = 1) ∧
          xs[i - 1]'(Nat.lt_of_le_of_lt (Nat.sub_le i 1) h1) = a ∧
          ys[i - 1]'(hlen ▸ Nat.lt_of_le_of_lt (Nat.sub_le i 1) h1) = a ∧
          xs[i + 1]'hi1 = -a ∧ ys[i + 1]'(hlen ▸ hi1) = -a) →
      sturmVarAux last xs = sturmVarAux last ys := by
  intro n; induction n using Nat.strongRecOn with
  | ind n ih =>
    intro last xs ys hle hlen hxs hys hcond
    cases xs with
    | nil => cases ys with | nil => rfl | cons _ _ => simp at hlen
    | cons x0 xr =>
      cases ys with
      | nil => simp at hlen
      | cons y0 yr =>
        have h0 : x0 = y0 := (hcond 0 (by simp) (by simp)).elim id
          fun ⟨hpos, _⟩ => absurd hpos (Nat.lt_irrefl 0)
        subst h0
        cases xr with
        | nil => cases yr with | nil => rfl | cons _ _ => simp at hlen
        | cons x1 xr2 =>
          cases yr with
          | nil => simp at hlen
          | cons y1 yr2 =>
            rcases hcond 1 (by simp) (by simp) with h1eq | ⟨_, hlt2, a, ha, ha0, _, ha2, hb2⟩
            · simp only [List.getElem_cons_succ, List.getElem_cons_zero] at h1eq; subst h1eq
              have htail : ∀ l0 : Int, sturmVarAux l0 (x1 :: xr2) = sturmVarAux l0 (x1 :: yr2) :=
                fun l0 => ih (x1 :: xr2).length (Nat.lt_of_lt_of_le (Nat.lt_succ_self _) hle) l0
                  (x1 :: xr2) (x1 :: yr2) (Nat.le_refl _) (Nat.succ.inj hlen)
                  (fun x hx => hxs x (List.mem_cons_of_mem _ hx))
                  (fun y hy => hys y (List.mem_cons_of_mem _ hy)) fun i hi1 hi2 => by
                    rcases hcond (i + 1) (Nat.succ_lt_succ hi1) (Nat.succ_lt_succ hi2) with
                      heq | ⟨_, h2, b, hb, h1', h2', h3', h4'⟩
                    · exact Or.inl heq
                    · cases i with
                      | zero => exact Or.inl rfl
                      | succ j =>
                        exact Or.inr ⟨Nat.succ_pos j, Nat.lt_of_succ_lt_succ h2, b, hb,
                          h1', h2', h3', h4'⟩
              unfold sturmVarAux; by_cases hx0 : x0 = 0
              · simp only [hx0, ↓reduceIte]; exact htail last
              · simp only [hx0, ↓reduceIte]; exact congrArg (_ + ·) (htail x0)
            · cases xr2 with
              | nil => simp at hlt2
              | cons x2 xr3 =>
                cases yr2 with
                | nil => simp at hlen
                | cons y2 yr3 =>
                  simp only [Nat.sub_self, List.getElem_cons_zero,
                    List.getElem_cons_succ] at ha0 ha2 hb2
                  rw [ha0, ha2, hb2,
                    sturmVarAux_change_sign_middle last a (-a) x1 0 ha rfl (hxs x1 (by simp))
                      (Or.inr (Or.inl rfl)) xr3,
                    sturmVarAux_change_sign_middle last a (-a) y1 0 ha rfl (hys y1 (by simp))
                      (Or.inr (Or.inl rfl)) yr3]
                  have han : a ≠ 0 := by rcases ha with rfl | rfl <;> decide
                  simp only [sturmVarAux, han, ↓reduceIte]; congr 1
                  have hlt3 : ((-a) :: xr3).length < n :=
                    Nat.lt_of_lt_of_le (Nat.lt_trans (Nat.lt_succ_self _) (Nat.lt_succ_self _)) hle
                  have hlen3 : ((-a) :: xr3).length = ((-a) :: yr3).length :=
                    Nat.succ.inj (Nat.succ.inj hlen)
                  apply ih ((-a) :: xr3).length hlt3 a ((-a) :: xr3) ((-a) :: yr3) (Nat.le_refl _)
                    hlen3
                    (fun x hx => (List.mem_cons.mp hx).elim
                      (fun h => h ▸ by rcases ha with rfl | rfl <;> simp)
                      (fun hm => hxs x (by simp [hm])))
                    (fun y hy => (List.mem_cons.mp hy).elim
                      (fun h => h ▸ by rcases ha with rfl | rfl <;> simp)
                      (fun hm => hys y (by simp [hm])))
                  intro i hi1 hi2
                  cases i with
                  | zero => exact Or.inl rfl
                  | succ j =>
                    rcases hcond (j + 3) (Nat.succ_lt_succ (Nat.succ_lt_succ hi1))
                        (Nat.succ_lt_succ (Nat.succ_lt_succ hi2)) with
                      heq | ⟨_, h2, b, hb, h1', h2', h3', h4'⟩
                    · exact Or.inl heq
                    · refine Or.inr ⟨Nat.succ_pos j,
                        Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ h2), b, hb, ?_, ?_, h3', h4'⟩
                      · cases j with
                        | zero => change -a = b; rw [← ha2]; exact h1'
                        | succ _ => exact h1'
                      · cases j with
                        | zero => change -a = b; rw [← hb2]; exact h2'
                        | succ _ => exact h2'

private theorem exists_all_real_roots_pred (P : FmpzPoly) (hn : zPolyIsNormal P) (hne : P ≠ [])
    (Q : CReal → Prop) :
    ∃ rs : List CReal, rs.Nodup ∧
      ∀ r : CReal, r ∈ rs ↔ Q r ∧ evalZPolyC P (r, 0) = (0, 0) := by
  have hbound : ∀ l : List CReal, l.Nodup →
      (∀ r ∈ l, Q r ∧ evalZPolyC P (r, 0) = (0, 0)) → l.length ≤ P.length - 1 := by
    intro l hnd hl
    let zs : List CComplex := l.map fun r => (r, 0)
    have hznd : zs.Nodup := by
      dsimp [zs]; clear hl; induction l with
      | nil => exact List.nodup_nil
      | cons x xs ih =>
        obtain ⟨hx, hxs⟩ := List.nodup_cons.mp hnd
        exact List.nodup_cons.mpr ⟨fun hmem => by
          obtain ⟨y, hy, heq⟩ := List.mem_map.mp hmem
          have hxy : y = x := congrArg Prod.fst heq; exact hx (hxy ▸ hy), ih hxs⟩
    have hzr : ∀ z ∈ zs, evalZPolyC P z = (0, 0) := fun z hz => by
      obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hz; exact (hl r hr).2
    simpa [zs] using evalZPolyC_root_count_le_deg hn hne hznd hzr
  suffices h : ∀ n : Nat,
      (∀ l : List CReal, l.Nodup → (∀ r ∈ l, Q r ∧ evalZPolyC P (r, 0) = (0, 0)) → l.length ≤ n) →
      ∃ rs : List CReal, rs.Nodup ∧ ∀ r : CReal, r ∈ rs ↔ Q r ∧ evalZPolyC P (r, 0) = (0, 0) from
    h (P.length - 1) hbound
  intro n; induction n with
  | zero =>
    intro h0; refine ⟨[], List.nodup_nil, fun r => ⟨fun h => absurd h (by simp), fun hr => ?_⟩⟩
    have := h0 [r] (by simp) (by intro x hx; simp at hx; subst hx; exact hr); simp at this
  | succ k ih =>
    intro hk
    by_cases hex : ∃ l : List CReal, l.Nodup ∧
        (∀ r ∈ l, Q r ∧ evalZPolyC P (r, 0) = (0, 0)) ∧ l.length = k + 1
    · obtain ⟨l, hnd, hl, hlen⟩ := hex
      refine ⟨l, hnd, fun r => ⟨hl r, fun hr => ?_⟩⟩
      apply Classical.byContradiction; intro hnot
      have hle := hk (r :: l) (List.nodup_cons.mpr ⟨hnot, hnd⟩) fun x hx =>
        (List.mem_cons.mp hx).elim (fun h => h ▸ hr) (hl x)
      rw [List.length_cons, hlen] at hle; exact Nat.not_succ_le_self (k + 1) hle
    · apply ih; intro l hnd hl
      exact Nat.le_of_lt_succ (Nat.lt_of_le_of_ne (hk l hnd hl) fun heq => hex ⟨l, hnd, hl, heq⟩)

private theorem exists_all_real_roots_in (P : FmpzPoly) (hn : zPolyIsNormal P) (hne : P ≠ [])
    (a b : CReal) :
    ∃ rs : List CReal, rs.Nodup ∧
      ∀ r : CReal, r ∈ rs ↔ a < r ∧ r < b ∧ evalZPolyC P (r, 0) = (0, 0) := by
  obtain ⟨rs, hnd, hmem⟩ := exists_all_real_roots_pred P hn hne fun r => a < r ∧ r < b
  exact ⟨rs, hnd, fun r => (hmem r).trans ⟨fun ⟨⟨h1, h2⟩, h3⟩ => ⟨h1, h2, h3⟩,
    fun ⟨h1, h2, h3⟩ => ⟨⟨h1, h2⟩, h3⟩⟩⟩

private noncomputable def cRealInsert (x : CReal) : List CReal → List CReal
  | [] => [x]
  | y :: ys =>
    haveI := Classical.propDecidable
    if x < y then x :: y :: ys
    else if x = y then y :: ys
    else y :: cRealInsert x ys

private noncomputable def cRealSortDedup : List CReal → List CReal
  | [] => []
  | x :: xs => cRealInsert x (cRealSortDedup xs)

private def cRealStrictlySorted : List CReal → Prop
  | [] => True
  | [_] => True
  | a :: b :: rest => a < b ∧ cRealStrictlySorted (b :: rest)

private theorem cRealInsert_mem (x z : CReal) (l : List CReal) :
    z ∈ cRealInsert x l ↔ z = x ∨ z ∈ l := by
  induction l with
  | nil => simp [cRealInsert]
  | cons y ys ih =>
    unfold cRealInsert; split
    · simp [List.mem_cons]
    · split
      · rename_i hEq; subst hEq; simp [List.mem_cons]
      · simp only [List.mem_cons, ih]
        exact ⟨fun h => h.elim (fun h1 => Or.inr (Or.inl h1))
          (fun h2 => h2.elim Or.inl (fun h3 => Or.inr (Or.inr h3))),
          fun h => h.elim (fun h1 => Or.inr (Or.inl h1))
          (fun h2 => h2.elim Or.inl (fun h3 => Or.inr (Or.inr h3)))⟩

private theorem cRealInsert_sorted (x : CReal) (l : List CReal) (hl : cRealStrictlySorted l) :
    cRealStrictlySorted (cRealInsert x l) := by
  induction l with
  | nil => trivial
  | cons y ys ih =>
    unfold cRealInsert; split
    · rename_i hlt; exact ⟨hlt, hl⟩
    · split
      · exact hl
      · rename_i hnotLt hne
        have hyx : y < x := ⟨cr_le_of_not_lt hnotLt, Ne.symm hne⟩
        cases ys with
        | nil => exact ⟨hyx, trivial⟩
        | cons y2 ys2 =>
          obtain ⟨hyy2, hrest⟩ := hl
          have ih' := ih hrest; unfold cRealInsert at ih' ⊢
          by_cases h1 : x < y2
          · simp only [h1, ↓reduceIte] at ih' ⊢; exact ⟨hyx, ih'⟩
          · simp only [h1, ↓reduceIte] at ih' ⊢
            by_cases h2 : x = y2 <;> simp only [h2, ↓reduceIte] at ih' ⊢ <;> exact ⟨hyy2, ih'⟩

private theorem cRealSortDedup_spec (l : List CReal) :
    cRealStrictlySorted (cRealSortDedup l) ∧ ∀ x : CReal, x ∈ cRealSortDedup l ↔ x ∈ l := by
  induction l with
  | nil => exact ⟨trivial, fun _ => Iff.rfl⟩
  | cons a as ih =>
    refine ⟨cRealInsert_sorted a _ ih.1, fun x => ?_⟩
    rw [cRealSortDedup, cRealInsert_mem, ih.2, List.mem_cons]

private theorem zPolySgnReal_of_pos {P : FmpzPoly} {x : CReal}
    (h : (0 : CReal) < (evalZPolyC P (x, 0)).1) : zPolySgnReal P x = 1 := by
  unfold zPolySgnReal; dsimp only
  have hn : ¬ (evalZPolyC P (x, 0)).1 < 0 := fun hlt => cr_not_lt_of_le h.1 hlt
  simp [h, hn]

private theorem zPolySgnReal_of_neg {P : FmpzPoly} {x : CReal}
    (h : (evalZPolyC P (x, 0)).1 < 0) : zPolySgnReal P x = -1 := by
  unfold zPolySgnReal; dsimp only; simp [h]

private theorem zPolySgnReal_eq_of_mul_pos {P Q : FmpzPoly} {u v : CReal}
    (h : (0 : CReal) < (evalZPolyC P (u, 0)).1 * (evalZPolyC Q (v, 0)).1) :
    zPolySgnReal P u = zPolySgnReal Q v := by
  have hne : (evalZPolyC P (u, 0)).1 ≠ 0 ∧ (evalZPolyC Q (v, 0)).1 ≠ 0 :=
    ⟨fun h0 => by rw [h0, CReal.zero_mul] at h; exact h.2 rfl,
     fun h0 => by rw [h0, CReal.mul_zero] at h; exact h.2 rfl⟩
  rcases CReal.le_total 0 (evalZPolyC P (u, 0)).1 with hu | hu <;>
  rcases CReal.le_total 0 (evalZPolyC Q (v, 0)).1 with hv | hv
  · rw [zPolySgnReal_of_pos ⟨hu, hne.1.symm⟩, zPolySgnReal_of_pos ⟨hv, hne.2.symm⟩]
  · exfalso; have h1 := cReal_mul_pos ⟨hu, hne.1.symm⟩ (cr_neg_pos ⟨hv, hne.2⟩)
    rw [CReal.mul_neg] at h1; exact cr_not_lt_of_le h.1 (cr_lt_of_neg_pos h1)
  · exfalso; have h1 := cReal_mul_pos (cr_neg_pos ⟨hu, hne.1⟩) ⟨hv, hne.2.symm⟩
    rw [CReal.neg_mul] at h1; exact cr_not_lt_of_le h.1 (cr_lt_of_neg_pos h1)
  · rw [zPolySgnReal_of_neg ⟨hu, hne.1⟩, zPolySgnReal_of_neg ⟨hv, hne.2⟩]

private theorem zPolySgnReal_neg_of_mul_neg {P Q : FmpzPoly} {u v : CReal}
    (h : (evalZPolyC P (u, 0)).1 * (evalZPolyC Q (v, 0)).1 < 0) :
    zPolySgnReal P u = -zPolySgnReal Q v := by
  have hne : (evalZPolyC P (u, 0)).1 ≠ 0 ∧ (evalZPolyC Q (v, 0)).1 ≠ 0 :=
    ⟨fun h0 => by rw [h0, CReal.zero_mul] at h; exact h.2 rfl,
     fun h0 => by rw [h0, CReal.mul_zero] at h; exact h.2 rfl⟩
  rcases CReal.le_total 0 (evalZPolyC P (u, 0)).1 with hu | hu <;>
  rcases CReal.le_total 0 (evalZPolyC Q (v, 0)).1 with hv | hv
  · exact False.elim (cr_not_lt_of_le (CReal.mul_nonneg hu hv) h)
  · rw [zPolySgnReal_of_pos ⟨hu, hne.1.symm⟩, zPolySgnReal_of_neg ⟨hv, hne.2⟩]; rfl
  · rw [zPolySgnReal_of_neg ⟨hu, hne.1⟩, zPolySgnReal_of_pos ⟨hv, hne.2.symm⟩]
  · exfalso; have h1 := cReal_mul_pos (cr_neg_pos ⟨hu, hne.1⟩) (cr_neg_pos ⟨hv, hne.2⟩)
    rw [CReal.neg_mul, CReal.mul_neg, CReal.neg_neg] at h1; exact cr_not_lt_of_le h1.1 h

private theorem zPolySgnReal_const_of_no_root {P : FmpzPoly} {u v : CReal} (huv : u < v)
    (hno : ∀ r : CReal, u ≤ r → r ≤ v → evalZPolyC P (r, 0) ≠ (0, 0)) :
    zPolySgnReal P u = zPolySgnReal P v := by
  have hu : (evalZPolyC P (u, 0)).1 ≠ 0 := fun h0 =>
    hno u (CReal.le_refl u) huv.1 (Prod.ext h0 (evalZPolyC_real_im_zero P u))
  have hv : (evalZPolyC P (v, 0)).1 ≠ 0 := fun h0 =>
    hno v huv.1 (CReal.le_refl v) (Prod.ext h0 (evalZPolyC_real_im_zero P v))
  have hsame : ¬ ((evalZPolyC P (u, 0)).1 * (evalZPolyC P (v, 0)).1 < 0) := fun hopp => by
    obtain ⟨r, hr1, hr2, hr0⟩ := zPoly_ivt_creal huv hopp; exact hno r hr1.1 hr2.1 hr0
  exact zPolySgnReal_eq_of_mul_pos ⟨cr_le_of_not_lt hsame,
    fun h0 => (CReal.mul_eq_zero_iff.mp h0.symm).elim hu hv⟩

private theorem zPolySgnReal_values (P : FmpzPoly) (x : CReal) :
    zPolySgnReal P x = -1 ∨ zPolySgnReal P x = 0 ∨ zPolySgnReal P x = 1 := by
  unfold zPolySgnReal; dsimp only; split
  · exact Or.inl rfl
  · split
    · exact Or.inr (Or.inr rfl)
    · exact Or.inr (Or.inl rfl)

private theorem cr_box_and_abs_of_near {B t u δ : CReal}
    (ht1 : -(B - 1) ≤ t) (ht2 : t ≤ B - 1) (hδ1 : δ ≤ 1)
    (hu1 : t - δ ≤ u) (hu2 : u ≤ t + δ) :
    (-B ≤ t ∧ t ≤ B) ∧ (-B ≤ u ∧ u ≤ B) ∧ cRealAbs (u - t) ≤ δ := by
  have h1 : B - 1 ≤ B := cr_sub_le_self CReal.zero_lt_one.1
  refine ⟨⟨CReal.le_trans (CReal.neg_le_neg h1) ht1, CReal.le_trans ht2 h1⟩,
    ⟨CReal.le_trans ?_ hu1, CReal.le_trans hu2 ?_⟩,
    cRealAbs_le_of_bounds ?_ (cr_sub_le_of_le_add hu2)⟩
  · have h := cr_sub_le_sub ht1 hδ1
    rwa [CReal.sub_eq_add_neg, show -(B - 1) = -B + 1 by
      rw [CReal.sub_eq_add_neg, CReal.neg_add, CReal.neg_neg],
      CReal.add_assoc, CReal.add_neg_cancel, CReal.add_zero] at h
  · have h := cr_add_le ht2 hδ1
    rwa [CReal.sub_eq_add_neg, CReal.add_assoc, CReal.neg_add_cancel, CReal.add_zero] at h
  · have h := CReal.add_le_add_right (-t) hu1
    rwa [CReal.sub_eq_add_neg, CReal.add_comm t (-δ), CReal.add_assoc, CReal.add_neg_cancel,
      CReal.add_zero, ← CReal.sub_eq_add_neg] at h

private theorem cr_abs_lt_of_near {t u δ : CReal} (h1 : t - δ < u) (h2 : u < t + δ) :
    cRealAbs (u - t) < δ := cr_abs_lt_of_bounds
  (by have h := cr_add_lt_add_right (-t) h1
      rwa [CReal.sub_eq_add_neg, CReal.add_comm t (-δ), CReal.add_assoc, CReal.add_neg_cancel,
        CReal.add_zero, ← CReal.sub_eq_add_neg] at h)
  (cr_sub_lt_of_lt_add h2)

private theorem evalZPolyC_real_near_nonzero {P : FmpzPoly} {t : CReal}
    (hnz : evalZPolyC P (t, 0) ≠ (0, 0)) :
    ∃ δ : CReal, 0 < δ ∧ ∀ x : CReal, t - δ < x → x < t + δ →
      zPolySgnReal P x = zPolySgnReal P t := by
  obtain ⟨B, hB0, ht1, ht2⟩ := cr_approx_box t
  obtain ⟨M, hM0, hLip⟩ := evalZPolyC_real_lipschitz P B hB0
  have hfst : (evalZPolyC P (t, 0)).1 ≠ 0 := fun h0 =>
    hnz (Prod.ext h0 (evalZPolyC_real_im_zero P t))
  have hdl := cr_lip_delta_mul_lt ((CReal.ofRat_le_iff 0 M).mpr hM0) (cr_abs_pos_of_ne hfst)
  let δ0 := cRealAbs (evalZPolyC P (t, 0)).1 * (CReal.ofRat M + 1)⁻¹
  let δ := cRealMin δ0 1; obtain ⟨hδle0, hδle1, hδEq⟩ := cRealMin_spec δ0 1
  have hδPos : 0 < δ := by
    dsimp only [δ]; rcases hδEq with h | h <;> rw [h]; exact hdl.1; exact CReal.zero_lt_one
  refine ⟨δ, hδPos, fun x hx1 hx2 => ?_⟩
  rw [CReal.ofRat_neg, CReal.ofRat_sub, CReal.ofRat_one] at ht1
  rw [CReal.ofRat_sub, CReal.ofRat_one] at ht2
  obtain ⟨htB, hxB, _⟩ := cr_box_and_abs_of_near ht1 ht2 hδle1 hx1.1 hx2.1
  rw [← CReal.ofRat_neg] at htB hxB
  have hxt : cRealAbs (x - t) < δ0 := cr_lt_of_lt_of_le (cr_abs_lt_of_near hx1 hx2) hδle0
  exact (zPolySgnReal_eq_of_mul_pos (cr_same_sign_of_abs_diff_lt
    (cr_lt_of_le_of_lt (hLip x t hxB.1 hxB.2 htB.1 htB.2)
      (hdl.2 _ (cRealAbs_nonneg _) hxt)))).symm

private theorem evalZPolyC_real_near_simple_root {P : FmpzPoly} {t : CReal}
    (hroot : evalZPolyC P (t, 0) = (0, 0))
    (hderiv : evalZPolyC (zPolyDeriv P) (t, 0) ≠ (0, 0)) :
    ∃ δ : CReal, 0 < δ ∧ ∀ x : CReal, t - δ < x → x < t + δ →
      (x < t → zPolySgnReal P x = -zPolySgnReal (zPolyDeriv P) t) ∧
      (t < x → zPolySgnReal P x = zPolySgnReal (zPolyDeriv P) t) := by
  obtain ⟨B, hB0, ht1, ht2⟩ := cr_approx_box t
  obtain ⟨M, hM0, hLipD⟩ := evalZPolyC_real_lipschitz (zPolyDeriv P) B hB0
  have hdNe : (evalZPolyC (zPolyDeriv P) (t, 0)).1 ≠ 0 := fun h0 =>
    hderiv (Prod.ext h0 (evalZPolyC_real_im_zero _ t))
  have hdl := cr_lip_delta_mul_lt ((CReal.ofRat_le_iff 0 M).mpr hM0) (cr_abs_pos_of_ne hdNe)
  let δ0 := cRealAbs (evalZPolyC (zPolyDeriv P) (t, 0)).1 * (CReal.ofRat M + 1)⁻¹
  let δ := cRealMin δ0 1; obtain ⟨hδle0, hδle1, hδEq⟩ := cRealMin_spec δ0 1
  have hδPos : 0 < δ := by
    dsimp only [δ]; rcases hδEq with h | h <;> rw [h]; exact hdl.1; exact CReal.zero_lt_one
  refine ⟨δ, hδPos, fun x hx1 hx2 => ?_⟩
  rw [CReal.ofRat_neg, CReal.ofRat_sub, CReal.ofRat_one] at ht1
  rw [CReal.ofRat_sub, CReal.ofRat_one] at ht2
  have hdivSign : (0 : CReal) < (evalZPolyC (zPolyDeriv P) (t, 0)).1 *
      (polyDivDiff P (x, 0) (t, 0)).1 := by
    have hxtD : cRealAbs (x - t) < δ := cr_abs_lt_of_near hx1 hx2
    let δ' := CReal.ofRat (1 / 2) * (cRealAbs (x - t) + δ0)
    have hxt_lt := cReal_half_between (cr_lt_of_lt_of_le hxtD hδle0)
    let δ'' := cRealMin δ' 1; obtain ⟨hδ''le', hδ''le1, hδ''Eq⟩ := cRealMin_spec δ' 1
    have hδ'' : cRealAbs (x - t) < δ'' ∧ δ'' ≤ 1 ∧ δ'' < δ0 :=
      ⟨by dsimp only [δ'']; rcases hδ''Eq with h | h <;> rw [h]
          exact hxt_lt.1; exact cr_lt_of_lt_of_le hxtD hδle1,
       hδ''le1, cr_lt_of_le_of_lt hδ''le' hxt_lt.2⟩
    have hδ''_nn : 0 ≤ δ'' := CReal.le_trans (cRealAbs_nonneg _) hδ''.1.1
    let radD' : CReal := CReal.ofRat M * δ''
    have hradLt' : radD' < cRealAbs (evalZPolyC (zPolyDeriv P) (t, 0)).1 :=
      hdl.2 δ'' hδ''_nn hδ''.2.2
    obtain ⟨qL2, hqL2a, hqL2b⟩ := cReal_exists_rat_between
      (cr_add_lt_add_left (evalZPolyC (zPolyDeriv P) (t, 0)).1 (cr_neg_lt_neg hradLt') |>
        fun h => by rwa [← CReal.sub_eq_add_neg, ← CReal.sub_eq_add_neg] at h)
    obtain ⟨qH2, hqH2a, hqH2b⟩ := cReal_exists_rat_between
      (cr_add_lt_add_left (evalZPolyC (zPolyDeriv P) (t, 0)).1 hradLt')
    have hradNN : 0 ≤ radD' := CReal.mul_nonneg ((CReal.ofRat_le_iff 0 M).mpr hM0) hδ''_nn
    have hq2Lt : qL2 < qH2 := (CReal.ofRat_lt_iff _ _).mp
      (cr_lt_trans hqL2b (cr_lt_of_le_of_lt (CReal.le_trans (cr_sub_le_self hradNN)
        (cr_self_le_add hradNN)) hqH2a))
    let bD2 : RatBall := ⟨(qL2 + qH2) / 2, (qH2 - qL2) / 2,
      by rw [r_div_two]; exact Rat.mul_nonneg (r_sub_nn (Rat.le_of_lt hq2Lt)) r_half_nn⟩
    let D2 : AcbVal := (.ball bD2, .ball (RatBall.point 0))
    let loXT := cRealMin x t; let hiXT := cRealMax x t
    obtain ⟨hloX, hloT, hloEq⟩ := cRealMin_spec x t
    obtain ⟨hhiX, hhiT, hhiEq⟩ := cRealMax_spec x t
    have hMinLt : t - δ'' < loXT := by
      dsimp only [loXT]; rcases hloEq with h | h <;> rw [h]
      · have h1 := cr_lt_of_lt_of_le (cr_neg_lt_neg hδ''.1) (cr_abs_bounds (x - t)).1
        have h2 := cr_add_lt_add_left t h1
        rwa [← CReal.sub_eq_add_neg, CReal.sub_eq_add_neg x t, CReal.add_comm x (-t),
          ← CReal.add_assoc, CReal.add_neg_cancel, CReal.zero_add] at h2
      · exact cr_sub_lt_self (cr_lt_of_le_of_lt (cRealAbs_nonneg _) hδ''.1)
    have hMaxLt : hiXT < t + δ'' := by
      dsimp only [hiXT]; rcases hhiEq with h | h <;> rw [h]
      · exact cr_lt_add_of_sub_lt (cr_lt_of_le_of_lt (cr_abs_bounds (x - t)).2 hδ''.1)
      · exact cr_self_lt_add (cr_lt_of_le_of_lt (cRealAbs_nonneg _) hδ''.1)
    obtain ⟨aQ, haQ1, haQ2⟩ := cReal_exists_rat_between hMinLt
    obtain ⟨bQ, hbQ1, hbQ2⟩ := cReal_exists_rat_between hMaxLt
    have habQ : aQ < bQ := (CReal.ofRat_lt_iff _ _).mp
      (cr_lt_trans (cr_lt_of_lt_of_le haQ2 (CReal.le_trans hloT hhiT)) hbQ1)
    let box : AcbVal := (.ball ⟨(aQ + bQ) / 2, (bQ - aQ) / 2,
      by rw [r_div_two]; exact Rat.mul_nonneg (r_sub_nn (Rat.le_of_lt habQ)) r_half_nn⟩,
      .ball (RatBall.point 0))
    have hboxD : ∀ u : CComplex, box.contains u →
        D2.contains (evalZPolyComplex (zPolyDeriv P) u) := by
      intro u hu
      have hu2 : u.2 = 0 := by
        have h1 := hu.2.1; have h2 := hu.2.2
        change CReal.ofRat (0 - 0) ≤ u.2 at h1; change u.2 ≤ CReal.ofRat (0 + 0) at h2
        rw [r_sub_zero, CReal.ofRat_zero] at h1; rw [Rat.add_zero, CReal.ofRat_zero] at h2
        exact CReal.le_antisymm h2 h1
      have huEq : u = (u.1, 0) := Prod.ext rfl hu2
      rw [huEq, ← evalZPolyC_eq_evalZPolyComplex]
      have hu1Lo : CReal.ofRat aQ ≤ u.1 := by
        have h1 := hu.1.1; dsimp [box] at h1; rwa [(r_mid_eqs aQ bQ).1] at h1
      have hu1Hi : u.1 ≤ CReal.ofRat bQ := by
        have h2 := hu.1.2; dsimp [box] at h2; rwa [(r_mid_eqs aQ bQ).2] at h2
      obtain ⟨htB, huB, hut⟩ := cr_box_and_abs_of_near ht1 ht2 hδ''.2.1
        (CReal.le_trans haQ1.1 hu1Lo) (CReal.le_trans hu1Hi hbQ2.1)
      rw [← CReal.ofRat_neg] at htB huB
      have hbd := CReal.le_trans (hLipD u.1 t huB.1 huB.2 htB.1 htB.2)
        (CReal.mul_le_mul_of_nonneg_left hut ((CReal.ofRat_le_iff 0 M).mpr hM0))
      have hbds := cr_abs_bounds ((evalZPolyC (zPolyDeriv P) (u.1, 0)).1 -
        (evalZPolyC (zPolyDeriv P) (t, 0)).1)
      refine ⟨?_, by rw [evalZPolyC_real_im_zero]; exact ArbVal.contains_point 0⟩
      change CReal.ofRat (bD2.mid - bD2.rad) ≤ _ ∧ _ ≤ CReal.ofRat (bD2.mid + bD2.rad)
      dsimp [bD2]; rw [(r_mid_eqs qL2 qH2).1, (r_mid_eqs qL2 qH2).2]
      exact ⟨CReal.le_trans hqL2b.1 (by
          have h := CReal.add_le_add_left (evalZPolyC (zPolyDeriv P) (t, 0)).1
            (CReal.le_trans (CReal.neg_le_neg hbd) hbds.1)
          rw [← CReal.sub_eq_add_neg, CReal.sub_eq_add_neg (evalZPolyC (zPolyDeriv P) (u.1, 0)).1,
            CReal.add_comm (evalZPolyC (zPolyDeriv P) (u.1, 0)).1, ← CReal.add_assoc,
            CReal.add_neg_cancel, CReal.zero_add] at h
          exact h),
        CReal.le_trans (cr_le_add_of_sub_le (CReal.le_trans hbds.2 hbd)) hqH2a.1⟩
    have hinBox : ∀ {w : CReal}, CReal.ofRat aQ ≤ w → w ≤ CReal.ofRat bQ → box.contains (w, 0) := by
      intro w hw1 hw2; refine ⟨⟨?_, ?_⟩, ArbVal.contains_point 0⟩ <;> dsimp [box]
      · rwa [(r_mid_eqs aQ bQ).1]
      · rwa [(r_mid_eqs aQ bQ).2]
    have hdivIn := any_deriv_encl_contains_divDiff P
      (hinBox (CReal.le_trans haQ2.1 hloX) (CReal.le_trans hhiX hbQ1.1))
      (hinBox (CReal.le_trans haQ2.1 hloT) (CReal.le_trans hhiT hbQ1.1)) hboxD
    have hdivLo := hdivIn.1.1; have hdivHi := hdivIn.1.2
    dsimp [D2, bD2] at hdivLo hdivHi
    rw [(r_mid_eqs qL2 qH2).1] at hdivLo; rw [(r_mid_eqs qL2 qH2).2] at hdivHi
    rcases CReal.le_total 0 (evalZPolyC (zPolyDeriv P) (t, 0)).1 with hp | hn
    · rw [cRealAbs_eq_of_nonneg hp, CReal.sub_self] at hqL2a
      exact cReal_mul_pos ⟨hp, hdNe.symm⟩ (cr_lt_of_lt_of_le hqL2a hdivLo)
    · rw [cRealAbs_eq_of_nonpos hn, CReal.add_neg_cancel] at hqH2b
      have h := cReal_mul_pos (cr_neg_pos ⟨hn, hdNe⟩) (cr_neg_pos (cr_lt_of_le_of_lt hdivHi hqH2b))
      rwa [CReal.neg_mul, CReal.mul_neg, CReal.neg_neg] at h
  have hfst := congrArg Prod.fst (evalZPolyComplex_sub_eq_mul_divDiff P (x, 0) (t, 0))
  rw [← evalZPolyC_eq_evalZPolyComplex, ← evalZPolyC_eq_evalZPolyComplex, hroot] at hfst
  change (evalZPolyC P (x, 0)).1 - 0 =
    (x - t) * (polyDivDiff P (x, 0) (t, 0)).1 - (0 - 0) * _ at hfst
  rw [CReal.sub_zero, CReal.sub_self, CReal.zero_mul, CReal.sub_zero] at hfst
  constructor
  · intro hxt; apply zPolySgnReal_neg_of_mul_neg; rw [hfst]
    have h1 := cReal_mul_pos (cr_sub_pos hxt) hdivSign
    rw [show (t - x) * ((evalZPolyC (zPolyDeriv P) (t, 0)).1 * (polyDivDiff P (x, 0) (t, 0)).1) =
        -((x - t) * (polyDivDiff P (x, 0) (t, 0)).1 * (evalZPolyC (zPolyDeriv P) (t, 0)).1) by
          rw [← cr_neg_sub x t, CReal.neg_mul]; ac_rfl] at h1
    exact cr_lt_of_neg_pos h1
  · intro htx; apply zPolySgnReal_eq_of_mul_pos; rw [hfst]
    have h1 := cReal_mul_pos (cr_sub_pos htx) hdivSign
    rwa [show (x - t) * ((evalZPolyC (zPolyDeriv P) (t, 0)).1 * (polyDivDiff P (x, 0) (t, 0)).1) =
        (x - t) * (polyDivDiff P (x, 0) (t, 0)).1 * (evalZPolyC (zPolyDeriv P) (t, 0)).1 by
          ac_rfl] at h1

private theorem zPolySgnReal_pm1_of_nz {P : FmpzPoly} {t : CReal}
    (hnz : evalZPolyC P (t, 0) ≠ (0, 0)) : zPolySgnReal P t = -1 ∨ zPolySgnReal P t = 1 := by
  have hR : (evalZPolyC P (t, 0)).1 ≠ 0 := fun h0 => hnz (Prod.ext h0 (evalZPolyC_real_im_zero _ t))
  rcases CReal.le_total 0 (evalZPolyC P (t, 0)).1 with h | h
  · exact Or.inr (zPolySgnReal_of_pos ⟨h, hR.symm⟩)
  · exact Or.inl (zPolySgnReal_of_neg ⟨h, hR⟩)

private theorem cRealStrictlySorted_head_lt {a : CReal} {l : List CReal}
    (hs : cRealStrictlySorted (a :: l)) : ∀ r ∈ l, a < r := by
  induction l generalizing a with
  | nil => intro _ h; simp at h
  | cons r0 rs ih =>
    intro r hr; rcases List.mem_cons.mp hr with rfl | hm
    · exact hs.1
    · exact cr_lt_trans hs.1 (ih hs.2 r hm)

private theorem cr_in_sub_add_of_le {t u δ1 δ2 : CReal} (hle : δ1 ≤ δ2)
    (h1 : t - δ1 < u) (h2 : u < t + δ1) : t - δ2 < u ∧ u < t + δ2 :=
  ⟨cr_lt_of_le_of_lt (cr_sub_le_sub (CReal.le_refl t) hle) h1,
   cr_lt_of_lt_of_le h2 (CReal.add_le_add_left t hle)⟩

private theorem sturm_local_jump {S : List FmpzPoly} {P : FmpzPoly}
    (hS : IsSturmChain S P) (hSimp : ZPolySimpleRoots P) (t : CReal) :
    ∃ δ : CReal, 0 < δ ∧
      ∀ x y : CReal, t - δ < x → x < t → t < y → y < t + δ →
        (evalZPolyC P (t, 0) ≠ (0, 0) →
          sturmVarReal S x = sturmVarReal S t ∧ sturmVarReal S y = sturmVarReal S t) ∧
        (evalZPolyC P (t, 0) = (0, 0) →
          sturmVarReal S x = sturmVarReal S y + 1) := by
  have ⟨hnoAdj, hlastNz⟩ := sturmChain_no_common_and_last_nz hS hSimp t
  have ⟨h0L, h1L, heq0, heq1, _⟩ := sturm_head_eq hS
  obtain ⟨hS2, hS0, hS1, _, hStep, _⟩ := hS
  have hexAll : ∀ (L : List FmpzPoly),
      ∃ δ : CReal, 0 < δ ∧ ∀ Q ∈ L, evalZPolyC Q (t, 0) ≠ (0, 0) →
        ∀ u : CReal, t - δ < u → u < t + δ → zPolySgnReal Q u = zPolySgnReal Q t := by
    intro L; induction L with
    | nil => exact ⟨1, CReal.zero_lt_one, fun _ h => absurd h (by simp)⟩
    | cons Q Qs ih =>
      obtain ⟨δ1, hδ1, h1⟩ := ih
      by_cases hQ : evalZPolyC Q (t, 0) = (0, 0)
      · refine ⟨δ1, hδ1, fun R hR hRnz u hu1 hu2 => ?_⟩
        rcases List.mem_cons.mp hR with rfl | hmem
        · exact absurd hQ hRnz
        · exact h1 R hmem hRnz u hu1 hu2
      · obtain ⟨δ2, hδ2, h2⟩ := evalZPolyC_real_near_nonzero hQ
        let δ := cRealMin δ1 δ2
        obtain ⟨hle1, hle2, hδEq⟩ := cRealMin_spec δ1 δ2
        have hδ : 0 < δ := by
          dsimp only [δ]; rcases hδEq with h | h <;> rw [h]; exact hδ1; exact hδ2
        refine ⟨δ, hδ, fun R hR hRnz u hu1 hu2 => ?_⟩
        rcases List.mem_cons.mp hR with rfl | hmem
        · have hu := cr_in_sub_add_of_le hle2 hu1 hu2; exact h2 u hu.1 hu.2
        · have hu := cr_in_sub_add_of_le hle1 hu1 hu2; exact h1 R hmem hRnz u hu.1 hu.2
  obtain ⟨δA, hδA, hA⟩ := hexAll S
  have hexRoot : ∃ δB : CReal, 0 < δB ∧ (evalZPolyC P (t, 0) = (0, 0) →
      ∀ u : CReal, t - δB < u → u < t + δB →
        (u < t → zPolySgnReal P u = -zPolySgnReal (zPolyDeriv P) t) ∧
        (t < u → zPolySgnReal P u = zPolySgnReal (zPolyDeriv P) t)) := by
    by_cases hr : evalZPolyC P (t, 0) = (0, 0)
    · obtain ⟨δB, hδB, hB⟩ := evalZPolyC_real_near_simple_root hr (hSimp (t, 0) hr)
      exact ⟨δB, hδB, fun _ => hB⟩
    · exact ⟨1, CReal.zero_lt_one, fun h => absurd h hr⟩
  obtain ⟨δB, hδB, hB⟩ := hexRoot
  let δ := cRealMin δA δB
  obtain ⟨hδleA, hδleB, hδEq⟩ := cRealMin_spec δA δB
  have hδ : 0 < δ := by dsimp only [δ]; rcases hδEq with h | h <;> rw [h]; exact hδA; exact hδB
  refine ⟨δ, hδ, fun x y hx1 hx2 hy1 hy2 => ?_⟩
  have hxA := cr_in_sub_add_of_le hδleA hx1 (cr_lt_trans hx2 (cr_self_lt_add hδ))
  have hyA := cr_in_sub_add_of_le hδleA (cr_lt_trans (cr_sub_lt_self hδ) hy1) hy2
  have hxB := cr_in_sub_add_of_le hδleB hx1 (cr_lt_trans hx2 (cr_self_lt_add hδ))
  have hyB := cr_in_sub_add_of_le hδleB (cr_lt_trans (cr_sub_lt_self hδ) hy1) hy2
  have hoppAt : ∀ (k : Nat) (hk : k < S.length),
      (hpos : 0 < k) → evalZPolyC (S[k]'hk) (t, 0) = (0, 0) →
      ∃ hltL : k + 1 < S.length, ∃ a : Int, (a = -1 ∨ a = 1) ∧
        zPolySgnReal (S[k - 1]'(Nat.lt_of_le_of_lt (Nat.sub_le k 1) hk)) t = a ∧
        zPolySgnReal (S[k + 1]'hltL) t = -a ∧
        evalZPolyC (S[k - 1]'(Nat.lt_of_le_of_lt (Nat.sub_le k 1) hk)) (t, 0) ≠ (0, 0) ∧
        evalZPolyC (S[k + 1]'hltL) (t, 0) ≠ (0, 0) := by
    intro k hk hpos hk0
    have hprevIdx : k - 1 < S.length := Nat.lt_of_le_of_lt (Nat.sub_le k 1) hk
    have hltL : k + 1 < S.length := by
      by_cases heq : k = S.length - 1
      · subst heq; exact absurd hk0 (hlastNz hk)
      · exact Nat.lt_of_le_of_ne (Nat.succ_le_of_lt hk) fun h1 =>
          heq (h1 ▸ (Nat.add_sub_cancel k 1).symm)
    have hi1 : k - 1 + 1 = k := Nat.sub_add_cancel hpos
    have hi2 : k - 1 + 2 = k + 1 := by rw [show k - 1 + 2 = k - 1 + 1 + 1 from rfl, hi1]
    have hprevNz : evalZPolyC (S[k - 1]'hprevIdx) (t, 0) ≠ (0, 0) := fun hp0 =>
      hnoAdj (k - 1) (hi1.symm ▸ hk) ⟨hp0, by simpa [hi1] using hk0⟩
    have hnextNz : evalZPolyC (S[k + 1]'hltL) (t, 0) ≠ (0, 0) := fun hn0 =>
      hnoAdj k hltL ⟨hk0, hn0⟩
    obtain ⟨Q, c, hc, hrel⟩ := hStep (k - 1) (hi2.symm ▸ hltL)
    have hev := congrArg (fun p => evalQPolyC p (t, 0)) hrel
    rw [evalQPolyC_ofZPoly_one, evalQPolyC_sub, evalQPolyC_mul, evalQPolyC_scale,
      evalQPolyC_ofZPoly_one, evalQPolyC_ofZPoly_one] at hev
    simp only [hi1, hi2] at hev
    rw [hk0] at hev
    have hfst := congrArg Prod.fst hev
    change (evalZPolyC (S[k - 1]'hprevIdx) (t, 0)).1 =
      ((evalQPolyC Q (t, 0)).1 * 0 - (evalQPolyC Q (t, 0)).2 * 0) -
      (CReal.ofRat c * (evalZPolyC (S[k + 1]'hltL) (t, 0)).1 - 0 * _) at hfst
    simp only [CReal.mul_zero, CReal.zero_mul, CReal.sub_zero] at hfst
    rw [CReal.sub_eq_add_neg, CReal.zero_add] at hfst
    have hcPos : (0 : CReal) < CReal.ofRat c := (CReal.ofRat_lt_iff 0 c).mpr hc
    have hnextR : (evalZPolyC (S[k + 1]'hltL) (t, 0)).1 ≠ 0 := fun h0 =>
      hnextNz (Prod.ext h0 (evalZPolyC_real_im_zero _ t))
    refine ⟨hltL, zPolySgnReal (S[k - 1]'hprevIdx) t, zPolySgnReal_pm1_of_nz hprevNz, rfl, ?_,
      hprevNz, hnextNz⟩
    rcases CReal.le_total 0 (evalZPolyC (S[k + 1]'hltL) (t, 0)).1 with h | h
    · have hp : (0 : CReal) < (evalZPolyC (S[k + 1]'hltL) (t, 0)).1 := ⟨h, hnextR.symm⟩
      have hneg : (evalZPolyC (S[k - 1]'hprevIdx) (t, 0)).1 < 0 := by
        rw [hfst]; exact cr_lt_of_neg_pos (by rw [CReal.neg_neg]; exact cReal_mul_pos hcPos hp)
      rw [zPolySgnReal_of_pos hp, zPolySgnReal_of_neg hneg]; rfl
    · have hn : (evalZPolyC (S[k + 1]'hltL) (t, 0)).1 < 0 := ⟨h, hnextR⟩
      have hpos : (0 : CReal) < (evalZPolyC (S[k - 1]'hprevIdx) (t, 0)).1 := by
        rw [hfst]; have h1 := cReal_mul_pos hcPos (cr_neg_pos hn); rwa [CReal.mul_neg] at h1
      rw [zPolySgnReal_of_neg hn, zPolySgnReal_of_pos hpos]
  constructor
  · intro hpNz
    have hmatch : ∀ u : CReal, t - δ < u → u < t + δ → sturmVarReal S u = sturmVarReal S t := by
      intro u hu1 hu2
      have huA := cr_in_sub_add_of_le hδleA hu1 hu2
      unfold sturmVarReal
      apply sturmVarAux_congr_opp S.length 0 _ _ (by simp) (by simp)
        (fun _ hv => by obtain ⟨Q, _, rfl⟩ := List.mem_map.mp hv; exact zPolySgnReal_values Q u)
        (fun _ hv => by obtain ⟨Q, _, rfl⟩ := List.mem_map.mp hv; exact zPolySgnReal_values Q t)
      intro i hi1 hi2
      simp only [List.length_map] at hi1 hi2; simp only [List.getElem_map]
      by_cases hi0 : evalZPolyC (S[i]'hi1) (t, 0) = (0, 0)
      · have hpos : 0 < i := Nat.pos_of_ne_zero fun iz => by
          subst iz; rw [heq0 h0L] at hi0; exact absurd hi0 hpNz
        obtain ⟨hltL, a, ha, haL, haR, hprevNz, hnextNz⟩ := hoppAt i hi1 hpos hi0
        have hpU := hA (S[i - 1]'(Nat.lt_of_le_of_lt (Nat.sub_le i 1) hi1))
          (List.getElem_mem _) hprevNz u huA.1 huA.2
        have hnU := hA (S[i + 1]'hltL) (List.getElem_mem _) hnextNz u huA.1 huA.2
        exact Or.inr ⟨hpos, by simp [hltL], a, ha, by simp [hpU, haL], by simp [haL],
          by simp [hnU, haR], by simp [haR]⟩
      · exact Or.inl (hA (S[i]'hi1) (List.getElem_mem _) hi0 u huA.1 huA.2)
    exact ⟨hmatch x hx1 (cr_lt_trans hx2 (cr_self_lt_add hδ)),
      hmatch y (cr_lt_trans (cr_sub_lt_self hδ) hy1) hy2⟩
  · intro hp0
    have hScons : ∃ sr2 : List FmpzPoly, S = P :: zPolyDeriv P :: sr2 := by
      cases hSc : S with
      | nil => rw [hSc] at hS2; simp at hS2
      | cons s0 sr =>
        cases sr with
        | nil => rw [hSc] at hS2; simp at hS2
        | cons s1 sr2 =>
          have hs0 : s0 = P := Option.some.inj ((by rw [hSc]; rfl : S[0]? = some s0).symm.trans hS0)
          have hs1 : s1 = zPolyDeriv P :=
            Option.some.inj ((by rw [hSc]; rfl : S[1]? = some s1).symm.trans hS1)
          exact ⟨sr2, by rw [hs0, hs1]⟩
    obtain ⟨sr2, hSc⟩ := hScons
    have hgetSr : ∀ (k : Nat) (hk : k < sr2.length) (hkS : k + 2 < S.length),
        S[k + 2]'hkS = sr2[k]'hk := fun k hk hkS => Option.some.inj
      ((List.getElem?_eq_getElem hkS).symm.trans
        ((by rw [hSc]; rfl : S[k + 2]? = sr2[k]?).trans (List.getElem?_eq_getElem hk)))
    have hpx : zPolySgnReal P x = -zPolySgnReal (zPolyDeriv P) t := (hB hp0 x hxB.1 hxB.2).1 hx2
    have hpy : zPolySgnReal P y = zPolySgnReal (zPolyDeriv P) t := (hB hp0 y hyB.1 hyB.2).2 hy1
    have hdNz : evalZPolyC (zPolyDeriv P) (t, 0) ≠ (0, 0) := hSimp (t, 0) hp0
    have hdx : zPolySgnReal (zPolyDeriv P) x = zPolySgnReal (zPolyDeriv P) t :=
      hA (zPolyDeriv P) (by rw [hSc]; simp) hdNz x hxA.1 hxA.2
    have hdy : zPolySgnReal (zPolyDeriv P) y = zPolySgnReal (zPolyDeriv P) t :=
      hA (zPolyDeriv P) (by rw [hSc]; simp) hdNz y hyA.1 hyA.2
    have hdSgn : zPolySgnReal (zPolyDeriv P) t = -1 ∨ zPolySgnReal (zPolyDeriv P) t = 1 :=
      zPolySgnReal_pm1_of_nz hdNz
    let sgnD := zPolySgnReal (zPolyDeriv P) t
    have hsg : sgnD ≠ 0 ∧ -sgnD ≠ 0 ∧ sgnD ≠ -sgnD := by
      rcases hdSgn with h | h <;> dsimp [sgnD] <;> rw [h] <;> decide
    unfold sturmVarReal; rw [hSc]; simp only [List.map_cons, hpx, hpy, hdx, hdy]
    change sturmVarAux 0 ((-sgnD) :: sgnD :: sr2.map fun Q => zPolySgnReal Q x) =
      sturmVarAux 0 (sgnD :: sgnD :: sr2.map fun Q => zPolySgnReal Q y) + 1
    simp only [sturmVarAux, hsg.1, hsg.2.1, hsg.2.2, ↓reduceIte, ne_eq, not_false_eq_true,
      and_self, not_true_eq_false, and_false, false_and, Nat.zero_add]
    have htailEq : sturmVarAux sgnD (sr2.map fun Q => zPolySgnReal Q x) =
        sturmVarAux sgnD (sr2.map fun Q => zPolySgnReal Q y) := by
      have hbig : sturmVarAux 0 (sgnD :: sr2.map fun Q => zPolySgnReal Q x) =
          sturmVarAux 0 (sgnD :: sr2.map fun Q => zPolySgnReal Q y) := by
        apply sturmVarAux_congr_opp (sr2.length + 1) 0 _ _ (by simp) (by simp)
          (fun v hv => (List.mem_cons.mp hv).elim
            (fun h => h ▸ by rcases hdSgn with h' | h' <;> dsimp [sgnD] <;> simp [h'])
            (fun hm => by obtain ⟨Q, _, rfl⟩ := List.mem_map.mp hm; exact zPolySgnReal_values Q x))
          (fun v hv => (List.mem_cons.mp hv).elim
            (fun h => h ▸ by rcases hdSgn with h' | h' <;> dsimp [sgnD] <;> simp [h'])
            (fun hm => by obtain ⟨Q, _, rfl⟩ := List.mem_map.mp hm; exact zPolySgnReal_values Q y))
        intro i hi1 hi2
        simp only [List.length_cons, List.length_map] at hi1 hi2
        cases i with
        | zero => exact Or.inl rfl
        | succ j =>
          simp only [List.getElem_cons_succ, List.getElem_map]
          have hj : j < sr2.length := Nat.lt_of_succ_lt_succ hi1
          have hjS : j + 2 < S.length := by
            rw [hSc]; exact Nat.succ_lt_succ (Nat.succ_lt_succ hj)
          have hjEq : S[j + 2]'hjS = sr2[j]'hj := hgetSr j hj hjS
          by_cases hj0 : evalZPolyC (sr2[j]'hj) (t, 0) = (0, 0)
          · obtain ⟨hltL, a, ha, haL, haR, hprevNz, hnextNz⟩ :=
              hoppAt (j + 2) hjS (Nat.succ_pos _) (hjEq ▸ hj0)
            have hpIdx : j + 1 < S.length := Nat.lt_of_succ_lt hjS
            have hpX := hA (S[j + 1]'hpIdx) (List.getElem_mem _) hprevNz x hxA.1 hxA.2
            have hpY := hA (S[j + 1]'hpIdx) (List.getElem_mem _) hprevNz y hyA.1 hyA.2
            have hnX := hA (S[j + 3]'hltL) (List.getElem_mem _) hnextNz x hxA.1 hxA.2
            have hnY := hA (S[j + 3]'hltL) (List.getElem_mem _) hnextNz y hyA.1 hyA.2
            have hj3 : j + 1 < sr2.length := by
              rw [hSc] at hltL; exact Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ hltL)
            have hnextEq : S[j + 3]'hltL = sr2[j + 1]'hj3 := hgetSr (j + 1) hj3 hltL
            refine Or.inr ⟨Nat.succ_pos j,
              by simp only [List.length_cons, List.length_map]; exact Nat.succ_lt_succ hj3,
              a, ha, ?_, ?_, ?_, ?_⟩
            · cases j with
              | zero => rw [heq1 h1L] at haL; exact haL
              | succ j' =>
                have hprevEq : S[j' + 2]'hpIdx = sr2[j']'(Nat.lt_of_succ_lt hj) :=
                  hgetSr j' (Nat.lt_of_succ_lt hj) hpIdx
                simp only [Nat.add_sub_cancel, List.getElem_cons_succ, List.getElem_map]
                rw [← hprevEq]; exact hpX.trans haL
            · cases j with
              | zero => rw [heq1 h1L] at haL; exact haL
              | succ j' =>
                have hprevEq : S[j' + 2]'hpIdx = sr2[j']'(Nat.lt_of_succ_lt hj) :=
                  hgetSr j' (Nat.lt_of_succ_lt hj) hpIdx
                simp only [Nat.add_sub_cancel, List.getElem_cons_succ, List.getElem_map]
                rw [← hprevEq]; exact hpY.trans haL
            · change zPolySgnReal (sr2[j + 1]'hj3) x = -a; rw [← hnextEq]; exact hnX.trans haR
            · change zPolySgnReal (sr2[j + 1]'hj3) y = -a; rw [← hnextEq]; exact hnY.trans haR
          · have hmemSr : sr2[j]'hj ∈ S := by rw [hSc]; simp [List.getElem_mem]
            exact Or.inl ((hA _ hmemSr hj0 x hxA.1 hxA.2).trans
              (hA _ hmemSr hj0 y hyA.1 hyA.2).symm)
      simp only [sturmVarAux, hsg.1, ↓reduceIte, ne_eq, not_true_eq_false, false_and,
        Nat.zero_add] at hbig
      exact hbig
    rw [htailEq, Nat.add_comm]

private theorem sturm_var_const_no_zeros {S : List FmpzPoly} {u v : CReal} (huv : u < v)
    (hno : ∀ Q ∈ S, ∀ r : CReal, u ≤ r → r ≤ v → evalZPolyC Q (r, 0) ≠ (0, 0)) :
    sturmVarReal S u = sturmVarReal S v := by
  unfold sturmVarReal; congr 1
  apply List.map_congr_left; intro Q hQ
  exact zPolySgnReal_const_of_no_root huv (hno Q hQ)

private theorem sturm_var_step_between {S : List FmpzPoly} {P : FmpzPoly}
    (hS : IsSturmChain S P) (hSimp : ZPolySimpleRoots P)
    {u v : CReal} (huv : u < v)
    (hno : ∀ Q ∈ S, ∀ r : CReal, u < r → r < v → evalZPolyC Q (r, 0) ≠ (0, 0))
    (huP : evalZPolyC P (u, 0) ≠ (0, 0)) (hvP : evalZPolyC P (v, 0) ≠ (0, 0)) :
    sturmVarReal S u = sturmVarReal S v := by
  obtain ⟨δu, hδu, hLu⟩ := sturm_local_jump hS hSimp u
  obtain ⟨δv, hδv, hLv⟩ := sturm_local_jump hS hSimp v
  let m : CReal := CReal.ofRat (1 / 2) * (u + v)
  have hm : u < m ∧ m < v := cReal_half_between huv
  let uCap := cRealMin m (u + δu)
  let vCap := cRealMax m (v - δv)
  obtain ⟨huC1, huC2, huCEq⟩ := cRealMin_spec m (u + δu)
  obtain ⟨hvC1, hvC2, hvCEq⟩ := cRealMax_spec m (v - δv)
  let u1 := CReal.ofRat (1 / 2) * (u + uCap)
  let v1 := CReal.ofRat (1 / 2) * (vCap + v)
  have hu1 : u < u1 ∧ u1 < m ∧ u1 < u + δu := by
    have hlt : u < uCap := by
      dsimp only [uCap]; rcases huCEq with h | h <;> rw [h]; exact hm.1; exact cr_self_lt_add hδu
    have h := cReal_half_between hlt
    exact ⟨h.1, cr_lt_of_lt_of_le h.2 huC1, cr_lt_of_lt_of_le h.2 huC2⟩
  have hv1 : m < v1 ∧ v1 < v ∧ v - δv < v1 := by
    have hlt : vCap < v := by
      dsimp only [vCap]; rcases hvCEq with h | h <;> rw [h]; exact hm.2; exact cr_sub_lt_self hδv
    have h := cReal_half_between hlt
    exact ⟨cr_lt_of_le_of_lt hvC1 h.1, h.2, cr_lt_of_le_of_lt hvC2 h.1⟩
  have huL := cReal_half_between (cr_sub_lt_self (a := u) hδu)
  have hvR := cReal_half_between (cr_self_lt_add (a := v) hδv)
  have h1 : sturmVarReal S u1 = sturmVarReal S u :=
    ((hLu (CReal.ofRat (1 / 2) * ((u - δu) + u)) u1 huL.1 huL.2 hu1.1 hu1.2.2).1 huP).2
  have h2 : sturmVarReal S v1 = sturmVarReal S v :=
    ((hLv v1 (CReal.ofRat (1 / 2) * (v + (v + δv))) hv1.2.2 hv1.2.1 hvR.1 hvR.2).1 hvP).1
  have h3 : sturmVarReal S u1 = sturmVarReal S v1 :=
    sturm_var_const_no_zeros (cr_lt_trans hu1.2.1 hv1.1) fun Q hQ r hr1 hr2 =>
      hno Q hQ r (cr_lt_of_lt_of_le hu1.1 hr1) (cr_lt_of_le_of_lt hr2 hv1.2.1)
  exact h1.symm.trans (h3.trans h2)

/-- **Sturm's Exact Root-Counting Theorem:** for any valid Sturm chain `S` of a simple-root
polynomial `P` and any `a < b` with `P(a) ≠ 0`, `P(b) ≠ 0`, there exists a `Nodup` list `rs`
containing precisely the real roots of `P` in `(a, b)`, and `V(a) = V(b) + rs.length`. -/
theorem sturm_var_exact_roots {S : List FmpzPoly} {P : FmpzPoly}
    (hS : IsSturmChain S P) (hSimp : ZPolySimpleRoots P)
    {a b : Rat} (hab : a < b)
    (ha : evalZPoly P a ≠ 0) (hb : evalZPoly P b ≠ 0) :
    ∃ rs : List CReal, rs.Nodup ∧
      (∀ r : CReal, r ∈ rs ↔ CReal.ofRat a < r ∧ r < CReal.ofRat b ∧ evalZPolyC P (r, 0) = (0, 0)) ∧
      sturmVarList S a = sturmVarList S b + rs.length := by
  have haC : evalZPolyC P (CReal.ofRat a, 0) ≠ (0, 0) := fun h0 => by
    rw [evalZPolyC_ofRat] at h0; exact ha (CReal.ofRat_inj.mp (congrArg Prod.fst h0))
  have hbC : evalZPolyC P (CReal.ofRat b, 0) ≠ (0, 0) := fun h0 => by
    rw [evalZPolyC_ofRat] at h0; exact hb (CReal.ofRat_inj.mp (congrArg Prod.fst h0))
  have hexCrit : ∀ L : List FmpzPoly, (∀ Q ∈ L, zPolyIsNormal Q ∧ Q ≠ []) →
      ∃ cs : List CReal, ∀ r : CReal, r ∈ cs ↔
        CReal.ofRat a < r ∧ r < CReal.ofRat b ∧ ∃ Q ∈ L, evalZPolyC Q (r, 0) = (0, 0) := by
    intro L; induction L with
    | nil => exact fun _ =>
        ⟨[], fun r => ⟨fun h => absurd h (by simp), fun ⟨_, _, Q, hQ, _⟩ => absurd hQ (by simp)⟩⟩
    | cons Q Qs ih =>
      intro hL
      obtain ⟨hQn, hQne⟩ := hL Q (List.mem_cons_self ..)
      obtain ⟨rQ, _, hrQ⟩ := exists_all_real_roots_in Q hQn hQne (CReal.ofRat a) (CReal.ofRat b)
      obtain ⟨rQs, hrQs⟩ := ih fun R hR => hL R (List.mem_cons_of_mem Q hR)
      refine ⟨rQ ++ rQs, fun r => ?_⟩
      rw [List.mem_append, hrQ, hrQs]
      constructor
      · rintro (⟨h1, h2, h3⟩ | ⟨h1, h2, R, hR, h3⟩)
        · exact ⟨h1, h2, Q, List.mem_cons_self .., h3⟩
        · exact ⟨h1, h2, R, List.mem_cons_of_mem Q hR, h3⟩
      · rintro ⟨h1, h2, R, hR, h3⟩
        rcases List.mem_cons.mp hR with rfl | hmem
        · exact Or.inl ⟨h1, h2, h3⟩
        · exact Or.inr ⟨h1, h2, R, hmem, h3⟩
  obtain ⟨csRaw, hcsRaw⟩ := hexCrit S hS.2.2.2.1
  let ts := cRealSortDedup csRaw
  have htsSort : cRealStrictlySorted ts := (cRealSortDedup_spec csRaw).1
  have htsMem : ∀ r : CReal, r ∈ ts ↔
      CReal.ofRat a < r ∧ r < CReal.ofRat b ∧ ∃ Q ∈ S, evalZPolyC Q (r, 0) = (0, 0) := fun r =>
    ((cRealSortDedup_spec csRaw).2 r).trans (hcsRaw r)
  have hPmemS : P ∈ S := (sturm_head_eq hS).2.2.2.2
  let countP : List CReal → Nat := fun l =>
    haveI := Classical.propDecidable
    (l.filter fun r => decide (evalZPolyC P (r, 0) = (0, 0))).length
  have htele : ∀ (ts : List CReal) (u v : CReal),
      u < v → cRealStrictlySorted ts →
      (∀ r ∈ ts, u < r ∧ r < v) →
      (∀ Q ∈ S, ∀ r : CReal, u < r → r < v → evalZPolyC Q (r, 0) = (0, 0) → r ∈ ts) →
      evalZPolyC P (u, 0) ≠ (0, 0) → evalZPolyC P (v, 0) ≠ (0, 0) →
      sturmVarReal S u = sturmVarReal S v + countP ts := by
    intro ts; induction ts with
    | nil =>
      intro u v huv _ _ hall huP hvP
      have h0 : countP [] = 0 := rfl
      rw [h0, Nat.add_zero]
      exact sturm_var_step_between hS hSimp huv
        (fun Q hQ r h1 h2 hr0 => by have := hall Q hQ r h1 h2 hr0; simp at this) huP hvP
    | cons t rest ih =>
      intro u v huv hsort hbounds hall huP hvP
      have htB : u < t ∧ t < v := hbounds t (List.mem_cons_self ..)
      have hrestGt : ∀ r ∈ rest, t < r := cRealStrictlySorted_head_lt hsort
      let upper : CReal := rest.headD v
      have htu : t < upper ∧ upper ≤ v := by
        cases rest with
        | nil => exact ⟨htB.2, CReal.le_refl v⟩
        | cons t2 rs2 => exact ⟨hsort.1, (hbounds t2 (by simp)).2.1⟩
      have hrestGeUpper : ∀ r ∈ rest, upper ≤ r := by
        cases rest with
        | nil => intro _ h; simp at h
        | cons t2 rs2 =>
          intro r hr; rcases List.mem_cons.mp hr with rfl | hm
          · exact CReal.le_refl _
          · exact (cRealStrictlySorted_head_lt hsort.2 r hm).1
      obtain ⟨δt, hδt, hLt⟩ := sturm_local_jump hS hSimp t
      let lCap := cRealMax u (t - δt)
      let rCap := cRealMin (t + δt) upper
      obtain ⟨hl1, hl2, hlEq⟩ := cRealMax_spec u (t - δt)
      obtain ⟨hr1, hr2, hrEq⟩ := cRealMin_spec (t + δt) upper
      let xL := CReal.ofRat (1 / 2) * (lCap + t)
      let xR := CReal.ofRat (1 / 2) * (t + rCap)
      have hxL : u < xL ∧ t - δt < xL ∧ xL < t := by
        have hlt : lCap < t := by
          dsimp only [lCap]; rcases hlEq with h | h <;> rw [h]
          exact htB.1; exact cr_sub_lt_self hδt
        have h := cReal_half_between hlt
        exact ⟨cr_lt_of_le_of_lt hl1 h.1, cr_lt_of_le_of_lt hl2 h.1, h.2⟩
      have hxR : t < xR ∧ xR < upper ∧ xR < t + δt := by
        have hlt : t < rCap := by
          dsimp only [rCap]; rcases hrEq with h | h <;> rw [h]
          exact cr_self_lt_add hδt; exact htu.1
        have h := cReal_half_between hlt
        exact ⟨h.1, cr_lt_of_lt_of_le h.2 hr2, cr_lt_of_lt_of_le h.2 hr1⟩
      have hnoU : ∀ Q ∈ S, ∀ r : CReal, u < r → r < xL → evalZPolyC Q (r, 0) ≠ (0, 0) := by
        intro Q hQ r hr1 hr2 hr0
        have hrt : r < t := cr_lt_trans hr2 hxL.2.2
        rcases List.mem_cons.mp (hall Q hQ r hr1 (cr_lt_trans hrt htB.2) hr0) with rfl | hmr
        · exact hrt.2 rfl
        · exact cr_not_lt_of_le (hrestGt r hmr).1 hrt
      have hnoX : ∀ Q ∈ S, evalZPolyC Q (xL, 0) ≠ (0, 0) ∧ evalZPolyC Q (xR, 0) ≠ (0, 0) := by
        intro Q hQ; constructor
        · intro hr0
          rcases List.mem_cons.mp (hall Q hQ xL hxL.1 (cr_lt_trans hxL.2.2 htB.2) hr0) with
            heq | hmr
          · exact hxL.2.2.2 heq
          · exact cr_not_lt_of_le (hrestGt xL hmr).1 hxL.2.2
        · intro hr0
          rcases List.mem_cons.mp (hall Q hQ xR (cr_lt_trans htB.1 hxR.1)
              (cr_lt_of_lt_of_le hxR.2.1 htu.2) hr0) with heq | hmr
          · exact hxR.1.2 heq.symm
          · exact cr_not_lt_of_le (hrestGeUpper xR hmr) hxR.2.1
      have hstepL : sturmVarReal S u = sturmVarReal S xL :=
        sturm_var_step_between hS hSimp hxL.1 hnoU huP (hnoX P hPmemS).1
      have hrestSort : cRealStrictlySorted rest := by
        cases hrc : rest with | nil => trivial | cons _ _ => rw [hrc] at hsort; exact hsort.2
      have hrestBounds : ∀ r ∈ rest, xR < r ∧ r < v := fun r hr =>
        ⟨cr_lt_of_lt_of_le hxR.2.1 (hrestGeUpper r hr), (hbounds r (List.mem_cons_of_mem t hr)).2⟩
      have hrestAll : ∀ Q ∈ S, ∀ r : CReal, xR < r → r < v →
          evalZPolyC Q (r, 0) = (0, 0) → r ∈ rest := by
        intro Q hQ r hr1 hr2 hr0
        rcases List.mem_cons.mp
            (hall Q hQ r (cr_lt_trans (cr_lt_trans htB.1 hxR.1) hr1) hr2 hr0) with rfl | hmr
        · exact absurd (cr_lt_trans hxR.1 hr1) fun h => h.2 rfl
        · exact hmr
      have hstepR := ih xR v (cr_lt_of_lt_of_le hxR.2.1 htu.2) hrestSort hrestBounds hrestAll
        (hnoX P hPmemS).2 hvP
      have hjump := hLt xL xR hxL.2.1 hxL.2.2 hxR.1 hxR.2.2
      by_cases htP : evalZPolyC P (t, 0) = (0, 0)
      · rw [hstepL, hjump.2 htP, hstepR,
          show countP (t :: rest) = countP rest + 1 by dsimp [countP]; simp [htP], Nat.add_assoc]
      · rw [hstepL, (hjump.1 htP).1, ← (hjump.1 htP).2, hstepR,
          show countP (t :: rest) = countP rest by dsimp [countP]; simp [htP]]
  have heqTotal := htele ts (CReal.ofRat a) (CReal.ofRat b)
    ((CReal.ofRat_lt_iff a b).mpr hab) htsSort
    (fun r hr => ⟨(htsMem r).mp hr |>.1, (htsMem r).mp hr |>.2.1⟩)
    (fun Q hQ r h1 h2 h0 => (htsMem r).mpr ⟨h1, h2, Q, hQ, h0⟩) haC hbC
  rw [sturmVarReal_ofRat, sturmVarReal_ofRat] at heqTotal
  let rootsP : List CReal :=
    haveI := Classical.propDecidable; ts.filter fun r => decide (evalZPolyC P (r, 0) = (0, 0))
  have htsNd : ts.Nodup := by
    suffices haux : ∀ l : List CReal, cRealStrictlySorted l → l.Nodup from haux ts htsSort
    intro l; induction l with
    | nil => intro _; exact List.nodup_nil
    | cons x xs ih =>
      intro hs
      refine List.nodup_cons.mpr ⟨fun hm => (cRealStrictlySorted_head_lt hs x hm).2 rfl, ?_⟩
      cases hxs : xs with
      | nil => exact List.nodup_nil
      | cons _ _ => rw [hxs] at hs; exact hxs ▸ ih (hxs.symm ▸ hs.2)
  have hndP : rootsP.Nodup := by
    suffices hfilt : ∀ (p : CReal → Bool) (l : List CReal), l.Nodup → (l.filter p).Nodup from
      hfilt _ ts htsNd
    intro p l; induction l with
    | nil => intro _; exact List.nodup_nil
    | cons x xs ih =>
      intro h; obtain ⟨hx, hxs⟩ := List.nodup_cons.mp h; simp only [List.filter_cons]
      cases p x
      · exact ih hxs
      · exact List.nodup_cons.mpr ⟨fun hm => hx (List.mem_filter.mp hm).1, ih hxs⟩
  refine ⟨rootsP, hndP, fun r => ?_, heqTotal⟩
  dsimp [rootsP]; rw [List.mem_filter]
  exact ⟨fun ⟨hrTs, hrDec⟩ =>
      ⟨(htsMem r).mp hrTs |>.1, (htsMem r).mp hrTs |>.2.1, by simpa using hrDec⟩,
    fun ⟨h1, h2, h3⟩ => ⟨(htsMem r).mpr ⟨h1, h2, P, hPmemS, h3⟩, by simp [h3]⟩⟩

/-- **Sturm's Theorem (Upper Bound Form):** every `Nodup` list of real roots of `P` in `(a, b)`
has length `≤ V(a) - V(b)`. -/
theorem sturm_var_diff_ge_card_roots {S : List FmpzPoly} {P : FmpzPoly}
    (hS : IsSturmChain S P) (hSimp : ZPolySimpleRoots P)
    {a b : Rat} (hab : a < b)
    (ha : evalZPoly P a ≠ 0) (hb : evalZPoly P b ≠ 0)
    {rs : List CReal} (hnd : rs.Nodup)
    (hroots : ∀ r ∈ rs, CReal.ofRat a < r ∧ r < CReal.ofRat b ∧ evalZPolyC P (r, 0) = (0, 0)) :
    rs.length ≤ sturmVarList S a - sturmVarList S b := by
  obtain ⟨rootsP, _, hmem, heq⟩ := sturm_var_exact_roots hS hSimp hab ha hb
  rw [heq, Nat.add_sub_cancel_left]
  exact list_nodup_card_le rs rootsP hnd fun r hr => (hmem r).mpr (hroots r hr)

/-- **Sturm Variation Monotonicity:** for `a < b` with `P(a) ≠ 0`, `P(b) ≠ 0`, `V(b) ≤ V(a)`. -/
theorem sturm_var_mono {S : List FmpzPoly} {P : FmpzPoly}
    (hS : IsSturmChain S P) (hSimp : ZPolySimpleRoots P)
    {a b : Rat} (hab : a < b)
    (ha : evalZPoly P a ≠ 0) (hb : evalZPoly P b ≠ 0) :
    sturmVarList S b ≤ sturmVarList S a := by
  obtain ⟨_, _, _, heq⟩ := sturm_var_exact_roots hS hSimp hab ha hb
  rw [heq]; exact Nat.le_add_right _ _

private theorem exists_all_real_roots (P : FmpzPoly) (hn : zPolyIsNormal P) (hne : P ≠ []) :
    ∃ rs : List CReal, rs.Nodup ∧
      ∀ r : CReal, r ∈ rs ↔ evalZPolyC P (r, 0) = (0, 0) := by
  obtain ⟨rs, hnd, hmem⟩ := exists_all_real_roots_pred P hn hne fun _ => True
  exact ⟨rs, hnd, fun r => (hmem r).trans ⟨fun h => h.2, fun h => ⟨trivial, h⟩⟩⟩

private theorem exists_rat_gap_of_list : ∀ (rs : List CReal),
    ∃ δ : Rat, 0 < δ ∧ ∀ r1 ∈ rs, ∀ r2 ∈ rs, r1 < r2 → CReal.ofRat δ < r2 - r1
  | [] => ⟨1, by decide, fun _ h => absurd h (by simp)⟩
  | r :: rest => by
    have hmin : ∀ {a b : Rat}, 0 < a → 0 < b → ∃ m : Rat, 0 < m ∧ m ≤ a ∧ m ≤ b :=
      fun {a b} ha hb => by
        by_cases h : a ≤ b
        · exact ⟨a, ha, Rat.le_refl, h⟩
        · exact ⟨b, hb, Rat.le_of_lt (Rat.not_le.mp h), Rat.le_refl⟩
    obtain ⟨δ0, hδ0, hrest⟩ := exists_rat_gap_of_list rest
    have hexOne : ∀ (l : List CReal),
        ∃ d : Rat, 0 < d ∧ ∀ x ∈ l, (r < x → CReal.ofRat d < x - r) ∧
          (x < r → CReal.ofRat d < r - x) := by
      intro l; induction l with
      | nil => exact ⟨1, by decide, fun _ h => absurd h (by simp)⟩
      | cons y ys ih =>
        obtain ⟨dy, hdy, hys⟩ := ih
        have hpair : ∃ q : Rat, 0 < q ∧
            (r < y → CReal.ofRat q < y - r) ∧ (y < r → CReal.ofRat q < r - y) := by
          by_cases hry : r < y
          · obtain ⟨q, hq1, hq2⟩ := cReal_exists_rat_between (cr_sub_pos hry)
            exact ⟨q, (CReal.ofRat_lt_iff 0 q).mp (by rwa [CReal.ofRat_zero]),
              fun _ => hq2, fun h => absurd (cr_lt_trans hry h) fun h' => h'.2 rfl⟩
          · by_cases hyr : y < r
            · obtain ⟨q, hq1, hq2⟩ := cReal_exists_rat_between (cr_sub_pos hyr)
              exact ⟨q, (CReal.ofRat_lt_iff 0 q).mp (by rwa [CReal.ofRat_zero]),
                fun h => absurd h hry, fun _ => hq2⟩
            · exact ⟨1, by decide, fun h => absurd h hry, fun h => absurd h hyr⟩
        obtain ⟨q, hqPos, hq⟩ := hpair
        obtain ⟨d1, hd1Pos, hdq, hddy⟩ := hmin hqPos hdy
        have hofq := (CReal.ofRat_le_iff _ _).mpr hdq
        have hofdy := (CReal.ofRat_le_iff _ _).mpr hddy
        refine ⟨d1, hd1Pos, fun x hx => ?_⟩
        rcases List.mem_cons.mp hx with rfl | hxm
        · exact ⟨fun h => cr_lt_of_le_of_lt hofq (hq.1 h),
            fun h => cr_lt_of_le_of_lt hofq (hq.2 h)⟩
        · exact ⟨fun h => cr_lt_of_le_of_lt hofdy ((hys x hxm).1 h),
            fun h => cr_lt_of_le_of_lt hofdy ((hys x hxm).2 h)⟩
    obtain ⟨d1, hd1, hr1⟩ := hexOne rest
    obtain ⟨δ, hδPos, hle0, hle1⟩ := hmin hδ0 hd1
    have hof0 := (CReal.ofRat_le_iff _ _).mpr hle0
    have hof1 := (CReal.ofRat_le_iff _ _).mpr hle1
    refine ⟨δ, hδPos, fun a ha b hb hab => ?_⟩
    rcases List.mem_cons.mp ha with rfl | ha' <;> rcases List.mem_cons.mp hb with rfl | hb'
    · exact absurd hab fun h => h.2 rfl
    · exact cr_lt_of_le_of_lt hof1 ((hr1 b hb').1 hab)
    · exact cr_lt_of_le_of_lt hof1 ((hr1 a ha').2 hab)
    · exact cr_lt_of_le_of_lt hof0 (hrest a ha' b hb' hab)

/-- **Sturm Minimum-Gap Theorem:** every squarefree polynomial `P` with Sturm chain `S` has a
positive rational lower bound `δ > 0` on the width of any interval `(a, b)` containing `≥ 2`
real roots (`2 ≤ V(a) - V(b)`). -/
theorem sturm_var_diff_ge_two_gap {S : List FmpzPoly} {P : FmpzPoly}
    (hS : IsSturmChain S P) (hSimp : ZPolySimpleRoots P) :
    ∃ δ : Rat, 0 < δ ∧
      ∀ a b : Rat, a < b → evalZPoly P a ≠ 0 → evalZPoly P b ≠ 0 →
        2 ≤ sturmVarList S a - sturmVarList S b → δ < b - a := by
  obtain ⟨hPn, hPne⟩ := hS.2.2.2.1 P (sturm_head_eq hS).2.2.2.2
  obtain ⟨allR, _, hallMem⟩ := exists_all_real_roots P hPn hPne
  obtain ⟨δ, hδ, hgap⟩ := exists_rat_gap_of_list allR
  refine ⟨δ, hδ, fun a b hab ha hb hge2 => ?_⟩
  obtain ⟨rs, hnd, hrsMem, heq⟩ := sturm_var_exact_roots hS hSimp hab ha hb
  have hlen2 : 2 ≤ rs.length := by rw [heq, Nat.add_sub_cancel_left] at hge2; exact hge2
  match hrs : rs with
  | [] | [_] => simp at hlen2
  | r1 :: r2 :: _ =>
    have hne : r1 ≠ r2 := fun h => (List.nodup_cons.mp hnd).1 (h ▸ List.mem_cons_self ..)
    have hr1 := (hrsMem r1).mp (by simp)
    have hr2 := (hrsMem r2).mp (by simp)
    have hsubLt : ∀ {u v : CReal}, CReal.ofRat a < u → v < CReal.ofRat b → u < v →
        evalZPolyC P (u, 0) = (0, 0) → evalZPolyC P (v, 0) = (0, 0) →
        CReal.ofRat δ < CReal.ofRat b - CReal.ofRat a := fun {u v} hu hv huv hu0 hv0 =>
      cr_lt_of_lt_of_le (hgap u ((hallMem u).mpr hu0) v ((hallMem v).mpr hv0) huv)
        (cr_sub_le_sub hv.1 hu.1)
    have h12 : CReal.ofRat δ < CReal.ofRat (b - a) := by
      rw [CReal.ofRat_sub]
      rcases CReal.le_total r1 r2 with hle | hle
      · exact hsubLt hr1.1 hr2.2.1 ⟨hle, hne⟩ hr1.2.2 hr2.2.2
      · exact hsubLt hr2.1 hr1.2.1 ⟨hle, hne.symm⟩ hr2.2.2 hr1.2.2
    exact (CReal.ofRat_lt_iff δ (b - a)).mp h12

private theorem exists_rat_halving_bound (δ : Rat) (hδ : 0 < δ) (w : Rat) :
    ∃ n : Nat, w ≤ δ * ((2 ^ n : Nat) : Rat) := by
  obtain ⟨n, hn⟩ := exists_two_pow_ge_rat (w / δ)
  refine ⟨n, ?_⟩
  have h1 := Rat.mul_le_mul_of_nonneg_left hn (Rat.le_of_lt hδ)
  have hne : δ ≠ 0 := fun h0 => by rw [h0] at hδ; exact Rat.lt_irrefl hδ
  have h2 : δ * (w / δ) = w := by rw [Rat.mul_comm, Rat.div_mul_cancel hne]
  rw [h2] at h1; exact h1

private theorem nat_exists_min (P : Nat → Prop) (h : ∃ n, P n) :
    ∃ m, P m ∧ ∀ k, k < m → ¬ P k := by
  obtain ⟨n, hn⟩ := h
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases hlt : ∃ k, k < n ∧ P k
    · obtain ⟨k, hkn, hk⟩ := hlt; exact ih k hkn hk
    · exact ⟨n, hn, fun k hkn hk => hlt ⟨k, hkn, hk⟩⟩

/-- Minimum number of halvings needed to shrink rational width `w` to `≤ δ`. -/
noncomputable def ratHalvingSteps (δ : Rat) (hδ : 0 < δ) (w : Rat) : Nat :=
  Classical.choose (nat_exists_min (fun n => w ≤ δ * ((2 ^ n : Nat) : Rat))
    (exists_rat_halving_bound δ hδ w))

private theorem ratHalvingSteps_spec (δ : Rat) (hδ : 0 < δ) (w : Rat) :
    w ≤ δ * ((2 ^ ratHalvingSteps δ hδ w : Nat) : Rat) ∧
    ∀ k, k < ratHalvingSteps δ hδ w → ¬ (w ≤ δ * ((2 ^ k : Nat) : Rat)) :=
  Classical.choose_spec (nat_exists_min (fun n => w ≤ δ * ((2 ^ n : Nat) : Rat))
    (exists_rat_halving_bound δ hδ w))

theorem ratHalvingSteps_mono (δ : Rat) (hδ : 0 < δ) {w1 w2 : Rat} (h : w1 ≤ w2) :
    ratHalvingSteps δ hδ w1 ≤ ratHalvingSteps δ hδ w2 := by
  apply Classical.byContradiction; intro hgt
  exact (ratHalvingSteps_spec δ hδ w1).2 _ (Nat.not_le.mp hgt)
    (Rat.le_trans h (ratHalvingSteps_spec δ hδ w2).1)

theorem ratHalvingSteps_half_lt (δ : Rat) (hδ : 0 < δ) {w1 w2 : Rat}
    (hgt : δ < w2) (hhalf : w1 ≤ w2 / 2) :
    ratHalvingSteps δ hδ w1 < ratHalvingSteps δ hδ w2 := by
  have hspec := (ratHalvingSteps_spec δ hδ w2).1
  cases hk : ratHalvingSteps δ hδ w2 with
  | zero =>
    rw [hk, show ((2 ^ 0 : Nat) : Rat) = 1 from rfl, Rat.mul_one] at hspec
    exact False.elim (Rat.not_le.mpr hgt hspec)
  | succ k' =>
    rw [hk] at hspec
    have hpow : ((2 ^ (k' + 1) : Nat) : Rat) = 2 * ((2 ^ k' : Nat) : Rat) := by
      rw [Nat.pow_succ, Nat.mul_comm, Rat.natCast_mul]; rfl
    rw [hpow] at hspec
    have hle1 : w1 ≤ δ * ((2 ^ k' : Nat) : Rat) := by
      refine Rat.le_trans hhalf ?_
      rw [r_div_two]
      have h1 := Rat.mul_le_mul_of_nonneg_right hspec r_half_nn
      rwa [show δ * (2 * ((2 ^ k' : Nat) : Rat)) * (1 / 2) =
          δ * ((2 ^ k' : Nat) : Rat) * (2 * (1 / 2)) by ac_rfl,
        r_two_mul_half, Rat.mul_one] at h1
    apply Classical.byContradiction; intro hge
    exact (ratHalvingSteps_spec δ hδ w1).2 k' (Nat.lt_of_succ_le (Nat.not_lt.mp hge)) hle1

/-- **Sturm Real-Root Completeness Corollary:** if `found = V(-B) - V(B)` distinct real roots of
squarefree `P` have been isolated inside a Cauchy bound `B`, then EVERY real root of `P` is in
that list! -/
theorem sturm_roots_complete {S : List FmpzPoly} {P : FmpzPoly} {B : Int}
    (hS : IsSturmChain S P) (hSimp : ZPolySimpleRoots P) (hCauchy : IsCauchyBound P B)
    {rs : List CReal} (hnd : rs.Nodup)
    (hroots : ∀ r ∈ rs, evalZPolyC P (r, 0) = (0, 0))
    (hlen : rs.length = sturmVarList S ((-B : Int) : Rat) - sturmVarList S (B : Rat)) :
    ∀ r : CReal, evalZPolyC P (r, 0) = (0, 0) → r ∈ rs := by
  intro r hr
  have hBpos : (0 : Rat) < (B : Rat) := Rat.intCast_pos.mpr hCauchy.1
  have hltB : ((-B : Int) : Rat) < (B : Rat) := by
    rw [Rat.intCast_neg]
    exact r_lt_trans (by have h := Rat.neg_lt_neg hBpos; rwa [Rat.neg_zero] at h) hBpos
  have hneNeg : evalZPoly P ((-B : Int) : Rat) ≠ 0 := fun h0 => by
    have hC : evalZPolyC P (CReal.ofRat ((-B : Int) : Rat), 0) = (0, 0) := by
      rw [evalZPolyC_ofRat, h0]; rfl
    exact (hCauchy.2 _ hC).1.2 rfl
  have hnePos : evalZPoly P (B : Rat) ≠ 0 := fun h0 => by
    have hC : evalZPolyC P (CReal.ofRat (B : Rat), 0) = (0, 0) := by
      rw [evalZPolyC_ofRat, h0]; rfl
    exact (hCauchy.2 _ hC).2.2 rfl
  apply Classical.byContradiction; intro hnot
  have hnd' : (r :: rs).Nodup := List.nodup_cons.mpr ⟨hnot, hnd⟩
  have hr' : ∀ x ∈ r :: rs, CReal.ofRat ((-B : Int) : Rat) < x ∧ x < CReal.ofRat (B : Rat) ∧
      evalZPolyC P (x, 0) = (0, 0) := by
    intro x hx
    have hx0 : evalZPolyC P (x, 0) = (0, 0) := by
      rcases List.mem_cons.mp hx with rfl | hm; exact hr; exact hroots x hm
    exact ⟨(hCauchy.2 x hx0).1, (hCauchy.2 x hx0).2, hx0⟩
  have hle := sturm_var_diff_ge_card_roots hS hSimp hltB hneNeg hnePos hnd' hr'
  rw [List.length_cons, hlen] at hle; exact Nat.not_succ_le_self _ hle

/-! ## 4. Pigeonhole Root-Merge, Linear Real-Root Cert, & Permutation Preservation -/

/-- **Pigeonhole Real+Complex Merge Distinctness (`qqbar_roots_fmpq_poly`):**
combining a complete `Nodup` list of `nr` real roots with the `d - nr` kept entries of a complete
`Nodup` list of all `d` complex roots (where every dropped entry is certified real) yields `d`
pairwise-distinct complex roots exhausting all complex roots of `P`! -/
theorem qqbar_roots_merge_cert {P : FmpqPoly} {Psf : FmpzPoly}
    (hNorm : zPolyIsNormal Psf) (hNe : Psf ≠ [])
    (hEquiv : ∀ z : CComplex, evalZPolyC Psf z = (0, 0) ↔ evalQPolyC P z = (0, 0))
    {realRoots allRoots keptRoots : List CComplex}
    (hRealNd : realRoots.Nodup)
    (hRealMem : ∀ z ∈ realRoots, evalQPolyC P z = (0, 0) ∧ z.2 = 0)
    (hRealComp : ∀ r : CReal, evalQPolyC P (r, 0) = (0, 0) → (r, 0) ∈ realRoots)
    (hAllNd : allRoots.Nodup) (hAllLen : allRoots.length = Psf.length - 1)
    (hAllMem : ∀ z ∈ allRoots, evalZPolyC Psf z = (0, 0))
    (hKeptSub : ∃ dropped : List CComplex,
      List.Perm allRoots (dropped ++ keptRoots) ∧
      ∀ z ∈ dropped, z.2 = 0)
    (hTotal : realRoots.length + keptRoots.length = Psf.length - 1) :
    (realRoots ++ keptRoots).Nodup ∧
    (realRoots ++ keptRoots).length = Psf.length - 1 ∧
    (∀ z ∈ realRoots ++ keptRoots, evalQPolyC P z = (0, 0)) ∧
    (∀ z : CComplex, evalQPolyC P z = (0, 0) → z ∈ realRoots ++ keptRoots) := by
  obtain ⟨dropped, hPerm, hDropReal⟩ := hKeptSub
  have hPermLen : allRoots.length = dropped.length + keptRoots.length := by
    have := hPerm.length_eq; rwa [List.length_append] at this
  have hDropLen : dropped.length = realRoots.length :=
    Nat.add_right_cancel (hPermLen.symm.trans (hAllLen.trans hTotal.symm))
  have hBothNd : (dropped ++ keptRoots).Nodup := hPerm.nodup_iff.mp hAllNd
  have hDropNd : dropped.Nodup := (List.nodup_append.mp hBothNd).1
  have hKeptNd : keptRoots.Nodup := (List.nodup_append.mp hBothNd).2.1
  have hDisjDK : ∀ z ∈ dropped, z ∉ keptRoots := fun z hz hk =>
    (List.nodup_append.mp hBothNd).2.2 z hz z hk rfl
  have hDropInReal : ∀ z ∈ dropped, z ∈ realRoots := by
    intro z hz
    have hzAll : z ∈ allRoots := hPerm.symm.subset (List.mem_append_left _ hz)
    have hzP : evalQPolyC P z = (0, 0) := (hEquiv z).mp (hAllMem z hzAll)
    have hz2 : z.2 = 0 := hDropReal z hz
    have hpair : z = (z.1, 0) := Prod.ext rfl hz2
    rw [hpair]; exact hRealComp z.1 (hpair ▸ hzP)
  have hRealInDrop : ∀ z ∈ realRoots, z ∈ dropped := by
    intro z hz
    apply Classical.byContradiction; intro hnot
    have hle :=
      list_nodup_card_le (z :: dropped) realRoots (List.nodup_cons.mpr ⟨hnot, hDropNd⟩) (by
      intro w hw; rcases List.mem_cons.mp hw with rfl | hm
      · exact hz
      · exact hDropInReal w hm)
    rw [List.length_cons, hDropLen] at hle; exact Nat.not_succ_le_self _ hle
  have hDisjRK : ∀ z ∈ realRoots, ∀ w ∈ keptRoots, z ≠ w :=
    fun z hz w hw heq => hDisjDK z (hRealInDrop z hz) (heq ▸ hw)
  have hNdAll : (realRoots ++ keptRoots).Nodup := List.nodup_append.mpr ⟨hRealNd, hKeptNd, hDisjRK⟩
  have hLenAll : (realRoots ++ keptRoots).length = Psf.length - 1 := by
    rw [List.length_append, hTotal]
  have hMemAll : ∀ z ∈ realRoots ++ keptRoots, evalQPolyC P z = (0, 0) := by
    intro z hz; rcases List.mem_append.mp hz with h1 | h2
    · exact (hRealMem z h1).1
    · exact (hEquiv z).mp (hAllMem z (hPerm.symm.subset (List.mem_append_right _ h2)))
  have hCompAll : ∀ z : CComplex, evalQPolyC P z = (0, 0) → z ∈ realRoots ++ keptRoots := by
    intro z hz
    exact evalZPolyC_roots_complete_of_deg hNorm hNe hNdAll hLenAll
      (fun w hw => (hEquiv w).mpr (hMemAll w hw)) z ((hEquiv z).mpr hz)
  exact ⟨hNdAll, hLenAll, hMemAll, hCompAll⟩

/-- Helper turning `Nodup` into indexed distinctness for `ComplexRootsCert`. -/
theorem complexRootsCert_of_nodup {P : FmpqPoly} {roots : List (FmpzPoly × CComplex)}
    (hlen : roots.length ≤ P.length - 1)
    (hmem : ∀ r ∈ roots, evalQPolyC P r.2 = (0, 0))
    (hnd : (roots.map Prod.snd).Nodup)
    (hcomp : ∀ z : CComplex, evalQPolyC P z = (0, 0) → z ∈ roots.map Prod.snd) :
    ComplexRootsCert P roots := by
  refine ⟨hlen, hmem, ?_, ?_⟩
  · intro i j hi hj hne heq
    have h1 : i < (roots.map Prod.snd).length := by simp [hi]
    have h2 : j < (roots.map Prod.snd).length := by simp [hj]
    have heq' : (roots.map Prod.snd)[i]'h1 = (roots.map Prod.snd)[j]'h2 := by
      simp only [List.getElem_map]; exact heq
    exact hne (nodup_getElem_inj hnd h1 h2 heq')
  · intro z hz
    obtain ⟨i, hi, heq⟩ := List.getElem_of_mem (hcomp z hz)
    simp only [List.length_map] at hi
    simp only [List.getElem_map] at heq
    exact ⟨i, hi, heq⟩

/-- Permutation preserves `ComplexRootsCert` (used by insertion sort in `qqbar_roots_fmpq_poly`). -/
theorem complexRootsCert_of_perm {P : FmpqPoly} {r1 r2 : List (FmpzPoly × CComplex)}
    (hPerm : List.Perm r1 r2) (h : ComplexRootsCert P r1) : ComplexRootsCert P r2 := by
  obtain ⟨hlen, hmem, hdist, hcomp⟩ := h
  have hnd1 : (r1.map Prod.snd).Nodup := by
    have haux : ∀ (l : List (FmpzPoly × CComplex)),
        (∀ i j (hi : i < l.length) (hj : j < l.length), i ≠ j → (l[i]'hi).2 ≠ (l[j]'hj).2) →
        (l.map Prod.snd).Nodup := by
      intro l; induction l with
      | nil => intro _; exact List.nodup_nil
      | cons a as ih =>
        intro hd
        refine List.nodup_cons.mpr ⟨fun hm => ?_, ih fun i j hi hj hne =>
          hd (i + 1) (j + 1) (Nat.succ_lt_succ hi) (Nat.succ_lt_succ hj)
            fun h => hne (Nat.succ.inj h)⟩
        obtain ⟨y, hy, heq⟩ := List.mem_map.mp hm
        obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hy
        exact hd 0 (k + 1) (Nat.succ_pos _) (Nat.succ_lt_succ hk) Nat.noConfusion heq.symm
    exact haux r1 hdist
  have hPermS : List.Perm (r1.map Prod.snd) (r2.map Prod.snd) := hPerm.map Prod.snd
  exact complexRootsCert_of_nodup (hPerm.length_eq ▸ hlen)
    (fun r hr => hmem r (hPerm.symm.subset hr))
    (hPermS.nodup_iff.mp hnd1)
    (fun z hz => by
      obtain ⟨i, hi, heq⟩ := hcomp z hz
      exact hPermS.subset (heq ▸ List.mem_map_of_mem (List.getElem_mem hi)))

/-- Linear `deg = 1` real-root certification (`qqbar_roots_fmpq_poly_real_cert` fast path). -/
theorem linear_realRootCert {P : FmpqPoly} {c0 c1 : Int} {Pr : FmpzPoly}
    (hc1 : 0 < c1) (hLenP : 2 ≤ P.length)
    (hEquiv : ∀ z : CComplex, evalZPolyC [c0, c1] z = (0, 0) ↔ evalQPolyC P z = (0, 0)) :
    let r : Rat := (-c0 : Rat) / (c1 : Rat)
    RealRootCert P [(r - 1, r + 1)] [(Pr, (CReal.ofRat r, 0))] := by
  intro r
  have hc1ne : c1 ≠ 0 := fun h => by rw [h] at hc1; exact absurd hc1 (by decide)
  have hNorm : zPolyIsNormal [c0, c1] := by
    change [c0, c1] = match (if c1 = 0 then [] else [c1]) with | [] => _ | cs' => c0 :: cs'
    simp [hc1ne]
  have hSimp : ZPolySimpleRoots [c0, c1] := by
    intro z _ hd
    have hD : zPolyDeriv [c0, c1] = [c1] := by
      change (if (1 : Int) * c1 = 0 then [] else [(1 : Int) * c1]) = [c1]; simp [hc1ne]
    rw [hD] at hd; unfold evalZPolyC at hd
    have h1 : CReal.ofRat (c1 : Rat) = 0 := by
      have h := congrArg Prod.fst hd
      change CReal.ofRat (c1 : Rat) + (z.1 * 0 - z.2 * 0) = 0 at h
      simpa only [CReal.mul_zero, CReal.sub_zero, CReal.add_zero] using h
    exact hc1ne (Rat.intCast_inj.mp (CReal.ofRat_inj.mp h1))
  have hc1r : (c1 : Rat) ≠ 0 := rat_intCast_ne_zero hc1ne
  have hm : (-c0 : Rat) / (c1 : Rat) * (c1 : Rat) = (-c0 : Rat) := Rat.div_mul_cancel hc1r
  have hEvR : evalZPoly [c0, c1] r = 0 := by
    change (c0 : Rat) + r * ((c1 : Rat) + r * 0) = 0; dsimp [r]
    rw [Rat.mul_zero, Rat.add_zero, hm, Rat.add_neg_cancel]
  have hEvLo : evalZPoly [c0, c1] (r - 1) = -(c1 : Rat) := by
    change (c0 : Rat) + (r - 1) * ((c1 : Rat) + (r - 1) * 0) = -(c1 : Rat); dsimp [r]
    rw [Rat.mul_zero, Rat.add_zero, r_sub_mul, Rat.one_mul, hm, Rat.sub_eq_add_neg,
      ← Rat.add_assoc, Rat.add_neg_cancel, Rat.zero_add]
  have hEvHi : evalZPoly [c0, c1] (r + 1) = (c1 : Rat) := by
    change (c0 : Rat) + (r + 1) * ((c1 : Rat) + (r + 1) * 0) = (c1 : Rat); dsimp [r]
    rw [Rat.mul_zero, Rat.add_zero, Rat.add_mul, Rat.one_mul, hm, ← Rat.add_assoc,
      Rat.add_neg_cancel, Rat.zero_add]
  have hRootLin : ∀ z : CComplex, evalZPolyC [c0, c1] z = (0, 0) ↔ z = (CReal.ofRat r, 0) := by
    intro z; rw [evalZPolyC_eq_evalZPolyComplex, evalZPolyComplex_linear_iff hc1ne z]
  refine ⟨[c0, c1], by simp, hNorm, hLenP, hSimp, hEquiv, rfl,
    Nat.le_sub_of_add_le hLenP, ?_, ?_, ?_, ?_⟩
  · intro i hr hi
    have hi0 : i = 0 := Nat.lt_one_iff.mp hr
    subst hi0; dsimp only [List.getElem_cons_zero]
    have hc1pos : (0 : Rat) < (c1 : Rat) := Rat.intCast_pos.mpr hc1
    have hrLo : r - 1 < r := by
      rw [Rat.sub_eq_add_neg]
      have h := Rat.add_lt_add_left (c := r).mpr (by decide : (-1 : Rat) < 0)
      rwa [Rat.add_zero] at h
    have hrHi : r < r + 1 := by
      have h := Rat.add_lt_add_left (c := r).mpr (by decide : (0 : Rat) < 1)
      rwa [Rat.add_zero] at h
    refine ⟨r_lt_trans hrLo hrHi, ?_, (hEquiv _).mp ((hRootLin _).mpr rfl), rfl,
      (CReal.ofRat_lt_iff _ _).mpr hrLo, (CReal.ofRat_lt_iff _ _).mpr hrHi,
      fun r2 _ _ hr2 => congrArg Prod.fst ((hRootLin (r2, 0)).mp ((hEquiv _).mpr hr2))⟩
    rw [hEvLo, hEvHi, Rat.neg_mul]
    have h := Rat.neg_lt_neg (Rat.mul_pos hc1pos hc1pos); rwa [Rat.neg_zero] at h
  · intro i j hi hj hlt
    rw [Nat.lt_one_iff.mp hi, Nat.lt_one_iff.mp hj] at hlt; exact absurd hlt (Nat.lt_irrefl 0)
  · intro i j hi hj hne
    exact absurd ((Nat.lt_one_iff.mp hi).trans (Nat.lt_one_iff.mp hj).symm) hne
  · intro r0 hr0
    exact ⟨0, by simp, (hRootLin (r0, 0)).mp ((hEquiv _).mpr hr0) |>.symm⟩

#assert_std3 zPoly_ivt_real
#assert_std3 zPoly_bisect_cert_sound
#assert_std3 sturm_var_exact_roots
#assert_std3 sturm_var_diff_ge_card_roots
#assert_std3 sturm_var_mono
#assert_std3 sturm_var_diff_ge_two_gap
#assert_std3 ratHalvingSteps_mono
#assert_std3 ratHalvingSteps_half_lt
#assert_std3 sturm_roots_complete
#assert_std3 qqbar_roots_merge_cert
#assert_std3 linear_realRootCert

end

end LeanQbe.T.Examples.Flint.Proofs
