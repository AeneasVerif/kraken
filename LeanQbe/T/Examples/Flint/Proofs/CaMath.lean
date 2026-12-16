/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Flint.Ref.Ca
public import LeanQbe.T.Examples.Flint.Spec.Arb
public import LeanQbe.T.Examples.Flint.Proofs.RealAlgebra
public import LeanQbe.T.Examples.Flint.Proofs.RealGrind
public import LeanQbe.T.Examples.Flint.Proofs.CaSoundness
public import LeanQbe.T.Examples.Flint.Proofs.QqbarMath
public import LeanQbe.T.Examples.Flint.Proofs.MatrixCharpolyMath
import Init.Data.Rat.Lemmas
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Native.Std3Guard

/-!
# Pure Mathematical Soundness Library for Calcium (`Flint/Proofs/CaMath.lean`)

Zero-Mathlib (`<= std3`, `0` `sorry`) mathematical foundations powering all `107` Calcium WP proofs:
1. **Quarter-Separated `qqbar` Deduplication (`QqbarQuarterSep`)**: proves that two overlapping
   quarter-separated `qqbar` enclosures of the same polynomial MUST enclose the exact same complex
   root (`qqbarQuarterSep_eq_of_overlaps`), plus exact constructors for point balls (`i`) and
   `√d`.
2. **Universal Complex Krawczyk / Interval Newton Refinement (`caQqbarRefine_step_contains`)**:
   proves that every iteration of `ca_qqbar_refine_acb` preserves root membership for ALL `AcbVal`
   inputs (finite or indeterminate) using `QqbarMath.any_deriv_encl_contains_divDiff`.
3. **Closed-Form Vieta Complete-Homogeneous Ideal Theorem (`vieta_complete_homog_vanishes`)**:
   proves that all `n` monic triangular divided-difference generators
   `g_k = ∑_{j=0}^{k+1} q_{n-k-1+j} h_j(y_k, ..., y_{n-1})` built by `ca_field_build_ideal_vieta`
   vanish identically at scaled distinct roots `(D λ_0, ..., D λ_{n-1})`, establishing
   `CaFieldRef.Valid` for `hilbert_matrix.c`.
4. **Multivariate Remapping & Univariate Embedding Preservation**: `evalMpolyC_remap`,
   `evalMpolyC_fromZPolyVar`, `evalMpolyC_const`, `evalMpolyC_single_var`, and
   `caComplexSqrt` denesting/conjugate/ratio identities (`huge_expr.c`, `binet.c`).
5. **Parametric Transcendental Identities (`CaTransLaws`)**: minimal textbook real-analysis laws
   over `Ref/Real.lean` deriving exact complex `exp`, `sin`, `cos`, `log`, `atan`, `atanh`,
   roots of unity (`q ∈ {1,2,3,4,6,8,12}` & general), and the certified log-product zero test
   `caCheckLogLincomb_sound` (`elementary.c`, `machin.c`, `dft.c`).
6. **Exact `CaPoly` & `CaMat` Complex Algebra**: polynomial evaluation, normalization, schoolbook
   multiplication, balanced product tree (`ca_poly_set_roots` for `swinnerton_dyer_poly.c`),
   Horner evaluation, matrix multiplication/trace/Hilbert/DFT (`DFT⁻¹ · DFT = I_N`), and
   Faddeev–LeVerrier characteristic polynomial exactness over `CComplex`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Flint.Proofs

open LeanQbe.T.Examples.Flint.Ref
open LeanQbe.T.Examples.Flint.Spec

/-! ## 0. Private Pure-Kernel `Rat`, `CReal`, `CComplex`, & `Int` Micro-Kit -/

private local instance : Std.Associative (α := Rat) (· + ·) := ⟨Rat.add_assoc⟩
private local instance : Std.Commutative (α := Rat) (· + ·) := ⟨Rat.add_comm⟩
private local instance : Std.Associative (α := Rat) (· * ·) := ⟨Rat.mul_assoc⟩
private local instance : Std.Commutative (α := Rat) (· * ·) := ⟨Rat.mul_comm⟩
private local instance : Std.Associative (α := CReal) (· + ·) := ⟨CReal.add_assoc⟩
private local instance : Std.Commutative (α := CReal) (· + ·) := ⟨CReal.add_comm⟩
private local instance : Std.Associative (α := CReal) (· * ·) := ⟨CReal.mul_assoc⟩
private local instance : Std.Commutative (α := CReal) (· * ·) := ⟨CReal.mul_comm⟩
private local instance : Std.Associative (α := CComplex) (· + ·) := ⟨CComplex.cAdd_assoc⟩
private local instance : Std.Commutative (α := CComplex) (· + ·) := ⟨CComplex.cAdd_comm⟩
private local instance : Std.Associative (α := CComplex) (· * ·) := ⟨CComplex.cMul_assoc⟩
private local instance : Std.Commutative (α := CComplex) (· * ·) := ⟨CComplex.cMul_comm⟩

private theorem r_nadd (a b c : Nat) (h : (a + b == c) = true) :
    OfNat.ofNat (α := Rat) a + OfNat.ofNat b = OfNat.ofNat c := by
  change (a : Rat) + (b : Rat) = (c : Rat); rw [← Rat.natCast_add, beq_iff_eq.mp h]
private theorem r_two_ne : (2 : Rat) ≠ 0 := by decide
private theorem r_two_mul (x : Rat) : 2 * x = x + x := by
  rw [← r_nadd 1 1 2 rfl, Rat.add_mul, Rat.one_mul]
private theorem r_four_mul (x : Rat) : 4 * x = 2 * x + 2 * x := by
  rw [← r_nadd 2 2 4 rfl, Rat.add_mul]
private theorem r_half_mul_two : (1 / 2 : Rat) * 2 = 1 := by
  rw [Rat.div_def, Rat.one_mul, Rat.inv_mul_cancel 2 r_two_ne]
private theorem r_two_mul_half : (2 : Rat) * (1 / 2) = 1 := Rat.mul_comm 2 (1 / 2) ▸ r_half_mul_two
private theorem r_half_pos : (0 : Rat) < 1 / 2 := by
  rw [Rat.div_def, Rat.one_mul]; exact Rat.inv_pos.mpr (by decide)
private theorem r_div_two (x : Rat) : x / 2 = x * (1 / 2) := by
  rw [Rat.div_def, Rat.div_def, Rat.one_mul]
private theorem r_sub_zero (a : Rat) : a - 0 = a := by
  rw [Rat.sub_eq_add_neg, Rat.neg_zero, Rat.add_zero]
private theorem r_add_le {a b c d : Rat} (h1 : a ≤ b) (h2 : c ≤ d) : a + c ≤ b + d :=
  Rat.le_trans (Rat.add_le_add_right.mpr h1) (Rat.add_le_add_left.mpr h2)
private theorem r_self_le_add {a b : Rat} (hb : 0 ≤ b) : a ≤ a + b := by
  have h := Rat.add_le_add_left (a := 0) (b := b) (c := a) |>.mpr hb; rwa [Rat.add_zero] at h
private theorem r_sub_le_self {a b : Rat} (hb : 0 ≤ b) : a - b ≤ a := by
  rw [Rat.sub_eq_add_neg]
  have h := Rat.add_le_add_left (a := -b) (b := 0) (c := a) |>.mpr
    (Rat.neg_zero ▸ Rat.neg_le_neg hb)
  rwa [Rat.add_zero] at h
private theorem r_le_max_left (a b : Rat) : a ≤ max a b := by
  change a ≤ if a ≤ b then b else a; split; assumption; exact Rat.le_refl
private theorem r_le_max_right (a b : Rat) : b ≤ max a b := by
  change b ≤ if a ≤ b then b else a; split; exact Rat.le_refl
  rename_i h; exact Rat.le_of_lt (Rat.not_le.mp h)
private theorem r_lt_of_le_of_lt {a b c : Rat} (h1 : a ≤ b) (h2 : b < c) : a < c :=
  Rat.lt_of_le_of_ne (Rat.le_trans h1 (Rat.le_of_lt h2)) fun heq => Rat.not_le.mpr h2 (heq ▸ h1)
private theorem r_lt_trans {a b c : Rat} (h1 : a < b) (h2 : b < c) : a < c :=
  r_lt_of_le_of_lt (Rat.le_of_lt h1) h2
private theorem r_ball_span (m r : Rat) : m + r - (m - r) = 2 * r := by
  rw [Rat.sub_eq_add_neg (m + r), Rat.neg_sub, Rat.sub_eq_add_neg r,
    show m + r + (r + -m) = (r + r) + (m + -m) by ac_rfl, Rat.add_neg_cancel, Rat.add_zero,
    r_two_mul]
private theorem r_abs_sym (x : Rat) : -x.abs ≤ x ∧ x ≤ x.abs := by
  unfold Rat.abs; split
  · rename_i h; exact ⟨Rat.le_trans (Rat.neg_zero ▸ Rat.neg_le_neg h) h, Rat.le_refl⟩
  · rename_i h; have hx := Rat.le_of_lt (Rat.not_le.mp h)
    exact ⟨by rw [Rat.neg_neg]; exact Rat.le_refl,
      Rat.le_trans hx (Rat.neg_zero ▸ Rat.neg_le_neg hx)⟩

private theorem cr_half_mul_two : CReal.ofRat (1 / 2) * CReal.ofRat 2 = 1 := by
  rw [← CReal.ofRat_mul, r_half_mul_two]; rfl
private theorem cr_half_two_cancel (x : CReal) : CReal.ofRat (1 / 2) * x * CReal.ofRat 2 = x := by
  rw [show CReal.ofRat (1 / 2) * x * CReal.ofRat 2 =
    x * (CReal.ofRat (1 / 2) * CReal.ofRat 2) by ac_rfl, cr_half_mul_two, CReal.mul_one]
private theorem cr_two_mul (x : CReal) : CReal.ofRat 2 * x = x + x := by
  rw [← r_nadd 1 1 2 rfl, CReal.ofRat_add, CReal.ofRat_one, CReal.add_mul, CReal.one_mul]
private theorem cr_half_add_half (x : CReal) :
    CReal.ofRat (1 / 2) * x + CReal.ofRat (1 / 2) * x = x := by
  rw [← CReal.add_mul, ← CReal.ofRat_add, ← r_two_mul, r_two_mul_half, CReal.ofRat_one,
    CReal.one_mul]
private theorem cr_half_two_mul (x : CReal) : CReal.ofRat (1 / 2) * (x + x) = x := by
  rw [CReal.mul_add, cr_half_add_half]
private theorem cr_neg_sub (a b : CReal) : -(a - b) = b - a := by
  rw [CReal.sub_eq_add_neg, CReal.neg_add, CReal.neg_neg, CReal.add_comm, ← CReal.sub_eq_add_neg]
private theorem cr_neg_nonneg {a : CReal} (h : a ≤ 0) : 0 ≤ -a :=
  CReal.neg_zero ▸ CReal.neg_le_neg h
private theorem cr_neg_mul_neg (a b : CReal) : (-a) * (-b) = a * b := by
  rw [CReal.neg_mul, CReal.mul_neg, CReal.neg_neg]
private theorem cr_neg_pos {a : CReal} (h : a < 0) : (0 : CReal) < -a :=
  ⟨cr_neg_nonneg h.1, fun h0 => h.2 (Eq.symm (by
    have h1 := congrArg Neg.neg h0; rwa [CReal.neg_zero, CReal.neg_neg] at h1))⟩
private theorem cr_neg_lt_neg {a b : CReal} (h : a < b) : -b < -a :=
  ⟨CReal.neg_le_neg h.1, fun heq => h.2 (Eq.symm (by
    have h1 := congrArg Neg.neg heq; rwa [CReal.neg_neg, CReal.neg_neg] at h1))⟩
private theorem cr_mul_cancel_left {c a b : CReal} (hc : c ≠ 0) (h : c * a = c * b) : a = b := by
  have h1 := congrArg (c⁻¹ * ·) h
  rwa [← CReal.mul_assoc, ← CReal.mul_assoc, CReal.mul_comm c⁻¹ c, CReal.mul_inv_cancel hc,
    CReal.one_mul, CReal.one_mul] at h1
private theorem cr_inv_neg {x : CReal} (hx : x ≠ 0) : (-x)⁻¹ = -x⁻¹ := by
  have hnx : -x ≠ 0 := fun h => hx (by
    have h1 := congrArg Neg.neg h; rwa [CReal.neg_neg, CReal.neg_zero] at h1)
  exact cr_mul_cancel_left hnx (by
    rw [CReal.mul_inv_cancel hnx, cr_neg_mul_neg, CReal.mul_inv_cancel hx])
private theorem cr_inv_mul_inv {b c : CReal} (hb : b ≠ 0) (hc : c ≠ 0) : (b * c⁻¹)⁻¹ = c * b⁻¹ := by
  have hne : b * c⁻¹ ≠ 0 := fun h => (CReal.mul_eq_zero_iff.mp h).elim hb fun hci => by
    have h1 := CReal.mul_inv_cancel hc; rw [hci, CReal.mul_zero] at h1
    exact CReal.one_ne_zero h1.symm
  exact cr_mul_cancel_left hne (by
    rw [CReal.mul_inv_cancel hne, show b * c⁻¹ * (c * b⁻¹) = (b * b⁻¹) * (c * c⁻¹) by ac_rfl,
      CReal.mul_inv_cancel hb, CReal.mul_inv_cancel hc, CReal.one_mul])
private theorem cr_add_le {a b c d : CReal} (h1 : a ≤ b) (h2 : c ≤ d) : a + c ≤ b + d :=
  CReal.le_trans (CReal.add_le_add_right c h1) (CReal.add_le_add_left b h2)
private theorem cr_sub_le_sub {a b c d : CReal} (h1 : a ≤ b) (h2 : c ≤ d) : a - d ≤ b - c := by
  rw [CReal.sub_eq_add_neg, CReal.sub_eq_add_neg]; exact cr_add_le h1 (CReal.neg_le_neg h2)
private theorem cr_lt_of_le_of_lt {a b c : CReal} (h1 : a ≤ b) (h2 : b < c) : a < c :=
  ⟨CReal.le_trans h1 h2.1, fun heq => h2.2 (CReal.le_antisymm h2.1 (heq ▸ h1))⟩
private theorem cr_lt_of_lt_of_le {a b c : CReal} (h1 : a < b) (h2 : b ≤ c) : a < c :=
  ⟨CReal.le_trans h1.1 h2, fun heq => h1.2 (CReal.le_antisymm h1.1 (heq ▸ h2))⟩
private theorem cr_lt_trans {a b c : CReal} (h1 : a < b) (h2 : b < c) : a < c :=
  cr_lt_of_lt_of_le h1 h2.1
private theorem cr_not_lt_of_le {a b : CReal} (h1 : a ≤ b) (h2 : b < a) : False :=
  h2.2 (CReal.le_antisymm h2.1 h1)
private theorem cr_sub_pos {a b : CReal} (h : a < b) : (0 : CReal) < b - a :=
  ⟨CReal.sub_nonneg_iff.mpr h.1, fun h0 => h.2 (CReal.sub_eq_zero_iff.mp h0.symm).symm⟩
private theorem cr_inv_pos {x : CReal} (hx : (0 : CReal) < x) : (0 : CReal) < x⁻¹ := by
  rcases CReal.le_total 0 x⁻¹ with hle | hle
  · refine ⟨hle, fun h0 => ?_⟩
    have h1 := CReal.mul_inv_cancel hx.2.symm; rw [← h0, CReal.mul_zero] at h1
    exact CReal.one_ne_zero h1.symm
  · exfalso; have h1 := CReal.mul_le_mul_of_nonneg_left hle hx.1
    rw [CReal.mul_zero, CReal.mul_inv_cancel hx.2.symm] at h1
    exact cr_not_lt_of_le h1 CReal.zero_lt_one
private theorem cr_sq_eq_zero {x : CReal} (h : x * x = 0) : x = 0 :=
  (CReal.mul_eq_zero_iff.mp h).elim id id
private theorem cr_add_sq_eq_zero {x y : CReal} (h : x * x + y * y = 0) : x = 0 ∧ y = 0 := by
  have hx := CReal.sq_nonneg x; have hy := CReal.sq_nonneg y
  have hx0 : x * x = 0 := CReal.le_antisymm
    (by have h1 := CReal.add_le_add_left (x * x) hy; rwa [CReal.add_zero, h] at h1) hx
  rw [hx0, CReal.zero_add] at h; exact ⟨cr_sq_eq_zero hx0, cr_sq_eq_zero h⟩
private theorem cr_eq_neg_of_add_eq_zero {a b : CReal} (h : a + b = 0) : a = -b := by
  have h1 := congrArg (· + -b) h
  rwa [CReal.add_assoc, CReal.add_neg_cancel, CReal.add_zero, CReal.zero_add] at h1
private theorem cr_eq_of_sub_eq_zero {a b : CReal} (h : a - b = 0) : a = b :=
  CReal.sub_eq_zero_iff.mp h
private theorem cr_sub_mul (a b c : CReal) : (a - b) * c = a * c - b * c := by
  rw [CReal.sub_eq_add_neg, CReal.add_mul, CReal.neg_mul, ← CReal.sub_eq_add_neg]
private theorem cr_mul_sub (a b c : CReal) : a * (b - c) = a * b - a * c := by
  rw [CReal.sub_eq_add_neg, CReal.mul_add, CReal.mul_neg, ← CReal.sub_eq_add_neg]
private theorem cr_zero_sub (a : CReal) : 0 - a = -a := by rw [CReal.sub_eq_add_neg, CReal.zero_add]
private theorem cr_sub_lt_of_lt_add {a b c : CReal} (h : a < b + c) : a - b < c := by
  have h1 : a + -b < b + c + -b := ⟨CReal.add_le_add_right (-b) h.1, fun heq => h.2 (by
    have h2 := congrArg (· + b) heq
    rwa [CReal.add_assoc, CReal.neg_add_cancel, CReal.add_zero, CReal.add_assoc,
      CReal.neg_add_cancel, CReal.add_zero] at h2)⟩
  rwa [← CReal.sub_eq_add_neg, CReal.add_comm b c, CReal.add_assoc, CReal.add_neg_cancel,
    CReal.add_zero] at h1

private theorem cc_add_zero (a : CComplex) : a + 0 = a := CComplex.cAdd_zero a
private theorem cc_zero_add (a : CComplex) : 0 + a = a := CComplex.zero_cAdd a
private theorem cc_mul_one (a : CComplex) : a * 1 = a := CComplex.cMul_one a
private theorem cc_one_mul (a : CComplex) : 1 * a = a := CComplex.one_cMul a
private theorem cc_mul_zero (a : CComplex) : a * 0 = 0 := CComplex.cMul_zero a
private theorem cc_zero_mul (a : CComplex) : 0 * a = 0 := CComplex.zero_cMul a
private theorem cc_add_comm (a b : CComplex) : a + b = b + a := CComplex.cAdd_comm a b
private theorem cc_add_assoc (a b c : CComplex) : a + b + c = a + (b + c) :=
  CComplex.cAdd_assoc a b c
private theorem cc_mul_comm (a b : CComplex) : a * b = b * a := CComplex.cMul_comm a b
private theorem cc_mul_add (a b c : CComplex) : a * (b + c) = a * b + a * c :=
  CComplex.cMul_cAdd a b c
private theorem cc_add_mul (a b c : CComplex) : (a + b) * c = a * c + b * c :=
  CComplex.cAdd_cMul a b c
private theorem cc_sub_eq (a b : CComplex) : a - b = a + -b := CComplex.cSub_eq_cAdd_cNeg a b
private theorem cc_add_neg (a : CComplex) : a + -a = 0 := CComplex.cAdd_cNeg a
private theorem cc_neg_neg (a : CComplex) : -(-a) = a :=
  CComplex.ext (CReal.neg_neg a.1) (CReal.neg_neg a.2)
private theorem cc_cNeg_cNeg (a : CComplex) : CComplex.cNeg (CComplex.cNeg a) = a := cc_neg_neg a
private theorem cc_neg_add (a b : CComplex) : -(a + b) = -a + -b :=
  CComplex.ext (CReal.neg_add a.1 b.1) (CReal.neg_add a.2 b.2)
private theorem cc_mul_neg (a b : CComplex) : a * -b = -(a * b) := CComplex.cMul_cNeg a b
private theorem cc_neg_mul (a b : CComplex) : -a * b = -(a * b) := CComplex.cNeg_cMul a b
private theorem cc_sub_self (a : CComplex) : a - a = 0 := by rw [cc_sub_eq, cc_add_neg]
private theorem cc_sub_zero (a : CComplex) : a - 0 = a := by
  rw [cc_sub_eq, show -(0 : CComplex) = 0 from CComplex.ext CReal.neg_zero CReal.neg_zero,
    cc_add_zero]
private theorem cc_sub_mul (a b c : CComplex) : (a - b) * c = a * c - b * c := by
  rw [cc_sub_eq, cc_add_mul, cc_neg_mul, ← cc_sub_eq]
private theorem cc_sq_sub_sq (a b : CComplex) : (a - b) * (a + b) = a * a - b * b := by
  rw [cc_sub_mul, cc_mul_add, cc_mul_add, cc_sub_eq, cc_neg_add,
    show a * a + a * b + (-(b * a) + -(b * b)) = a * a + -(b * b) + (a * b + -(a * b)) by
      rw [cc_mul_comm b a]; ac_rfl,
    cc_add_neg, cc_add_zero, ← cc_sub_eq]
private theorem cc_mul_ne_zero {a b : CComplex} (ha : a ≠ (0, 0)) (hb : b ≠ (0, 0)) :
    CComplex.cMul a b ≠ (0, 0) := fun h => (CComplex.cMul_eq_zero_iff.mp h).elim ha hb
private theorem cc_two_ne_zero : (CReal.ofRat 2, (0 : CReal)) ≠ (0, 0) := fun h =>
  r_two_ne ((CReal.ofRat_inj (p := 2) (q := 0)).mp (congrArg Prod.fst h))
private theorem cc_two_i_ne_zero : ((0 : CReal), CReal.ofRat 2) ≠ (0, 0) := fun h =>
  r_two_ne ((CReal.ofRat_inj (p := 2) (q := 0)).mp (congrArg Prod.snd h))
private theorem cc_cSum_shift (f : Nat → CComplex) (k : Nat) :
    cSum f (k + 1) = f 0 + cSum (fun j => f (j + 1)) k := by
  induction k with
  | zero => simp only [cSum]; change (0 : CComplex) + f 0 = f 0 + 0; rw [cc_zero_add, cc_add_zero]
  | succ t iht =>
    change cSum f (t + 1) + f (t + 1) = f 0 + (cSum (fun j => f (j + 1)) t + f (t + 1))
    rw [iht]; ac_rfl
private theorem cc_cConj_add (a b : CComplex) :
    CComplex.cConj (CComplex.cAdd a b) = CComplex.cAdd (CComplex.cConj a) (CComplex.cConj b) :=
  CComplex.ext rfl (CReal.neg_add _ _)
private theorem cc_cConj_mul (a b : CComplex) :
    CComplex.cConj (CComplex.cMul a b) = CComplex.cMul (CComplex.cConj a) (CComplex.cConj b) := by
  apply CComplex.ext <;> dsimp only [CComplex.cConj, CComplex.cMul]
  · rw [cr_neg_mul_neg]
  · rw [CReal.neg_add, CReal.mul_neg, CReal.neg_mul]
private theorem cc_cConj_zero : CComplex.cConj (0, 0) = (0, 0) := CComplex.ext rfl CReal.neg_zero
private theorem cc_cConj_one : CComplex.cConj (1, 0) = (1, 0) := CComplex.ext rfl CReal.neg_zero

private theorem i_neg_nn_of_not_nn {a : Int} (h : ¬ (0 : Int) ≤ a) : (0 : Int) ≤ -a :=
  Int.le_of_lt (Int.neg_pos.mpr (Int.not_le.mp h))
private theorem i_eq_neg_toNat {a : Int} (h : ¬ (0 : Int) ≤ a) : a = -((-a).toNat : Int) := by
  rw [Int.toNat_of_nonneg (i_neg_nn_of_not_nn h), Int.neg_neg]
private theorem i_sub_nat_nn {m n : Nat} (h : n ≤ m) : (0 : Int) ≤ (m : Int) - (n : Int) :=
  Int.sub_nonneg.mpr (Int.ofNat_le.mpr h)
private theorem i_sub_nat_toNat {m n : Nat} (h : n ≤ m) :
    ((m : Int) - (n : Int)).toNat = m - n := by
  rw [← Int.ofNat_sub h, Int.toNat_natCast]
private theorem i_toNat_mod2 {k : Int} (hk : 0 ≤ k) : k.toNat % 2 = 0 ↔ k % 2 = 0 := by
  cases k with
  | ofNat n =>
    change n % 2 = 0 ↔ (Int.ofNat (n % 2) : Int) = Int.ofNat 0
    exact ⟨fun h => congrArg Int.ofNat h, Int.ofNat.inj⟩
  | negSucc n => exact absurd hk (Int.not_le.mpr (Int.negSucc_lt_zero n))
private theorem i_neg_toNat_mod2 {k : Int} (hk : ¬ (0 : Int) ≤ k) :
    (-k).toNat % 2 = 0 ↔ k % 2 = 0 := by
  cases k with
  | ofNat n => exact absurd (Int.natCast_nonneg n) hk
  | negSucc n =>
    change (n + 1) % 2 = 0 ↔ Int.subNatNat 2 (n % 2 + 1) = 0
    match hm : n % 2 with
    | 0 => rw [Nat.add_mod, hm]; simp
    | 1 => rw [Nat.add_mod, hm]; simp
    | m + 2 =>
      have hlt := Nat.mod_lt n (by decide : 0 < 2); rw [hm] at hlt
      exact absurd hlt (Nat.not_lt_of_le (Nat.le_add_left 2 m))

public section

/-! ## 1. Basic `CReal` / `CComplex` & `AcbVal` Helpers -/

theorem cReal_ofRat_lt_iff (p q : Rat) : CReal.ofRat p < CReal.ofRat q ↔ p < q := by
  constructor
  · rintro ⟨hle, hne⟩
    exact Rat.lt_of_le_of_ne ((CReal.ofRat_le_iff p q).mp hle) fun h => hne (congrArg CReal.ofRat h)
  · intro hlt
    exact ⟨(CReal.ofRat_le_iff p q).mpr (Rat.le_of_lt hlt),
      fun h => Rat.lt_irrefl (((CReal.ofRat_inj (p := p) (q := q)).mp h) ▸ hlt)⟩

theorem cComplex_cAdd_eq (a b : CComplex) : CComplex.cAdd a b = a + b := rfl
theorem cComplex_cSub_eq (a b : CComplex) : CComplex.cSub a b = a - b := rfl
theorem cComplex_cMul_eq (a b : CComplex) : CComplex.cMul a b = a * b := rfl

theorem cMul_one_pair (z : CComplex) : CComplex.cMul z (1, 0) = z := CComplex.cMul_one z
theorem one_cMul_pair (z : CComplex) : CComplex.cMul (1, 0) z = z := CComplex.one_cMul z

theorem cComplex_mul_cInv_self {z : CComplex} (hz : z ≠ (0, 0)) :
    CComplex.cMul z (caComplexInv z) = (1, 0) := by
  have hnsq : z.1 * z.1 + z.2 * z.2 ≠ 0 := fun h0 =>
    let ⟨h1, h2⟩ := cr_add_sq_eq_zero h0; hz (CComplex.ext h1 h2)
  unfold caComplexInv CComplex.cMul; dsimp only
  apply CComplex.ext <;> dsimp only
  · rw [CReal.neg_mul, CReal.mul_neg, CReal.sub_eq_add_neg, CReal.neg_neg, ← CReal.mul_assoc,
      ← CReal.mul_assoc, ← CReal.add_mul, CReal.mul_inv_cancel hnsq]
  · rw [CReal.neg_mul, CReal.mul_neg, ← CReal.mul_assoc, ← CReal.mul_assoc, CReal.mul_comm z.2 z.1,
      CReal.add_comm, CReal.add_neg_cancel]

theorem cComplex_cInv_mul_self {z : CComplex} (hz : z ≠ (0, 0)) :
    CComplex.cMul (caComplexInv z) z = (1, 0) := by
  rw [CComplex.cMul_comm]; exact cComplex_mul_cInv_self hz

theorem cComplex_cDiv_mul_cancel {z w : CComplex} (hw : w ≠ (0, 0)) :
    CComplex.cMul (caComplexDiv z w) w = z := by
  unfold caComplexDiv
  rw [CComplex.cMul_assoc, cComplex_cInv_mul_self hw, cMul_one_pair]

theorem cComplex_cDiv_eq_iff {z w q : CComplex} (hw : w ≠ (0, 0)) :
    caComplexDiv z w = q ↔ z = CComplex.cMul q w := by
  constructor
  · intro h; subst h; exact (cComplex_cDiv_mul_cancel hw).symm
  · intro h; subst h; unfold caComplexDiv
    rw [CComplex.cMul_assoc, cComplex_mul_cInv_self hw, cMul_one_pair]

theorem cComplex_cDiv_zero_left (w : CComplex) : caComplexDiv (0, 0) w = (0, 0) := by
  unfold caComplexDiv; exact CComplex.zero_cMul _

theorem cComplex_cDiv_one (z : CComplex) : caComplexDiv z (1, 0) = z := by
  have h1 : ((1 : CReal), (0 : CReal)) ≠ (0, 0) := CComplex.zero_ne_one.symm
  rw [cComplex_cDiv_eq_iff h1]
  exact (cMul_one_pair z).symm

theorem cComplex_cMul_cDiv_cMul {a b c d : CComplex} (hb : b ≠ (0, 0)) (hd : d ≠ (0, 0)) :
    CComplex.cMul (caComplexDiv a b) (caComplexDiv c d) =
      caComplexDiv (CComplex.cMul a c) (CComplex.cMul b d) := by
  rw [eq_comm, cComplex_cDiv_eq_iff (cc_mul_ne_zero hb hd)]
  calc
    CComplex.cMul a c = CComplex.cMul (CComplex.cMul (caComplexDiv a b) b)
        (CComplex.cMul (caComplexDiv c d) d) := by
      rw [cComplex_cDiv_mul_cancel hb, cComplex_cDiv_mul_cancel hd]
    _ = CComplex.cMul (CComplex.cMul (caComplexDiv a b) (caComplexDiv c d))
        (CComplex.cMul b d) := by
      change (caComplexDiv a b * b) * (caComplexDiv c d * d) =
        (caComplexDiv a b * caComplexDiv c d) * (b * d)
      ac_rfl

theorem cComplex_cDiv_add_cDiv {a b c d : CComplex} (hb : b ≠ (0, 0)) (hd : d ≠ (0, 0)) :
    CComplex.cAdd (caComplexDiv a b) (caComplexDiv c d) =
      caComplexDiv (CComplex.cAdd (CComplex.cMul a d) (CComplex.cMul c b)) (CComplex.cMul b d) := by
  rw [eq_comm, cComplex_cDiv_eq_iff (cc_mul_ne_zero hb hd)]
  change a * d + c * b = (caComplexDiv a b + caComplexDiv c d) * (b * d)
  have h1 : caComplexDiv a b * b = a := cComplex_cDiv_mul_cancel hb
  have h2 : caComplexDiv c d * d = c := cComplex_cDiv_mul_cancel hd
  rw [cc_add_mul, show caComplexDiv a b * (b * d) = (caComplexDiv a b * b) * d by ac_rfl,
    show caComplexDiv c d * (b * d) = (caComplexDiv c d * d) * b by ac_rfl, h1, h2]

theorem cComplex_cDiv_sub_cDiv {a b c d : CComplex} (hb : b ≠ (0, 0)) (hd : d ≠ (0, 0)) :
    CComplex.cSub (caComplexDiv a b) (caComplexDiv c d) =
      caComplexDiv (CComplex.cSub (CComplex.cMul a d) (CComplex.cMul c b)) (CComplex.cMul b d) := by
  rw [eq_comm, cComplex_cDiv_eq_iff (cc_mul_ne_zero hb hd)]
  change a * d - c * b = (caComplexDiv a b - caComplexDiv c d) * (b * d)
  have h1 : caComplexDiv a b * b = a := cComplex_cDiv_mul_cancel hb
  have h2 : caComplexDiv c d * d = c := cComplex_cDiv_mul_cancel hd
  rw [cc_sub_mul, show caComplexDiv a b * (b * d) = (caComplexDiv a b * b) * d by ac_rfl,
    show caComplexDiv c d * (b * d) = (caComplexDiv c d * d) * b by ac_rfl, h1, h2]

theorem cComplex_cDiv_cancel_right {a b g : CComplex} (hb : b ≠ (0, 0)) (hg : g ≠ (0, 0)) :
    caComplexDiv (CComplex.cMul a g) (CComplex.cMul b g) = caComplexDiv a b := by
  rw [cComplex_cDiv_eq_iff (cc_mul_ne_zero hb hg)]
  change a * g = caComplexDiv a b * (b * g)
  have h1 : caComplexDiv a b * b = a := cComplex_cDiv_mul_cancel hb
  conv => lhs; rw [← h1]
  ac_rfl

theorem zero_cMul_pair (z : CComplex) : CComplex.cMul (0, 0) z = (0, 0) := CComplex.zero_cMul z
theorem zero_cAdd_pair (z : CComplex) : CComplex.cAdd (0, 0) z = z := CComplex.zero_cAdd z
theorem cAdd_zero_pair (z : CComplex) : CComplex.cAdd z (0, 0) = z := CComplex.cAdd_zero z

theorem cReal_mul_pos {a b : CReal} (ha : (0 : CReal) < a) (hb : (0 : CReal) < b) :
    (0 : CReal) < a * b :=
  ⟨CReal.mul_nonneg ha.1 hb.1,
    fun h0 => (CReal.mul_eq_zero_iff.mp h0.symm).elim ha.2.symm hb.2.symm⟩

theorem cComplex_cInv_cDiv {a b : CComplex} (ha : a ≠ (0, 0)) (hb : b ≠ (0, 0)) :
    caComplexInv (caComplexDiv a b) = caComplexDiv b a := by
  have hne : caComplexDiv a b ≠ (0, 0) := fun h => by
    have hc := cComplex_cDiv_mul_cancel (z := a) hb
    rw [h, zero_cMul_pair] at hc; exact ha hc.symm
  have hprod : CComplex.cMul (caComplexDiv b a) (caComplexDiv a b) = (1, 0) := by
    rw [cComplex_cMul_cDiv_cMul ha hb, CComplex.cMul_comm b a,
      cComplex_cDiv_eq_iff (cc_mul_ne_zero ha hb)]
    exact (one_cMul_pair _).symm
  have h := CComplex.cMul_assoc (caComplexDiv b a) (caComplexDiv a b)
    (caComplexInv (caComplexDiv a b))
  rw [hprod, one_cMul_pair, cComplex_mul_cInv_self hne, cMul_one_pair] at h; exact h

theorem caComplexPow_add (z : CComplex) (m n : Nat) :
    caComplexPow z (m + n) = CComplex.cMul (caComplexPow z m) (caComplexPow z n) := by
  induction n with
  | zero => simp [caComplexPow]; exact (CComplex.cMul_one _).symm
  | succ k ih =>
    rw [Nat.add_succ, caComplexPow, caComplexPow, ih]; exact CComplex.cMul_assoc _ _ _

theorem caComplexPow_mul_base (z w : CComplex) (n : Nat) :
    caComplexPow (CComplex.cMul z w) n = CComplex.cMul (caComplexPow z n) (caComplexPow w n) := by
  induction n with
  | zero => simp [caComplexPow]; exact (CComplex.one_cMul _).symm
  | succ k ih =>
    simp only [caComplexPow, ih]
    change (caComplexPow z k * caComplexPow w k) * (z * w) =
      (caComplexPow z k * z) * (caComplexPow w k * w)
    ac_rfl

theorem caComplexPow_ne_zero {z : CComplex} (hz : z ≠ (0, 0)) (n : Nat) :
    caComplexPow z n ≠ (0, 0) := by
  induction n with
  | zero => exact CComplex.zero_ne_one.symm
  | succ k ih => exact cc_mul_ne_zero ih hz

/-- Signed integer power `z^e` on `CComplex` (`0^{-k} = 0`). -/
@[expose] public noncomputable def caComplexZPow (z : CComplex) (e : Int) : CComplex :=
  if 0 ≤ e then caComplexPow z e.toNat else caComplexInv (caComplexPow z (-e).toNat)

theorem caComplexZPow_nat (z : CComplex) (n : Nat) :
    caComplexZPow z (n : Int) = caComplexPow z n := by
  unfold caComplexZPow
  have h0 : (0 : Int) ≤ (n : Int) := Int.natCast_nonneg n
  simp only [h0, ↓reduceIte, Int.toNat_natCast]

theorem caComplexZPow_neg {z : CComplex} (hz : z ≠ (0, 0)) (e : Int) :
    caComplexZPow z (-e) = caComplexInv (caComplexZPow z e) := by
  unfold caComplexZPow
  by_cases h0 : (0 : Int) ≤ e
  · by_cases he0 : e = 0
    · subst he0; simp only [caComplexPow, Int.neg_zero, Int.le_refl, ↓reduceIte, Int.toNat_zero]
      have h1 : ((1 : CReal), (0 : CReal)) ≠ (0, 0) := CComplex.zero_ne_one.symm
      have h := cComplex_mul_cInv_self h1; rw [one_cMul_pair] at h; exact h.symm
    · have hneg : ¬ (0 : Int) ≤ -e := fun h => he0 (Int.le_antisymm
        (by have h1 := Int.neg_le_neg h; rwa [Int.neg_neg, Int.neg_zero] at h1) h0)
      simp only [h0, hneg, ↓reduceIte, Int.neg_neg]
  · have hpos : (0 : Int) ≤ -e := i_neg_nn_of_not_nn h0
    simp only [h0, hpos, ↓reduceIte]
    have hpnz : caComplexPow z (-e).toNat ≠ (0, 0) := caComplexPow_ne_zero hz _
    have hinv_inv : ∀ w : CComplex, w ≠ (0, 0) → caComplexInv (caComplexInv w) = w := fun w hw => by
      have h1 : ((1 : CReal), (0 : CReal)) ≠ (0, 0) := CComplex.zero_ne_one.symm
      have h := cComplex_cInv_cDiv h1 hw; rw [cComplex_cDiv_one] at h
      have h2 : caComplexDiv (1, 0) w = caComplexInv w := one_cMul_pair _
      rwa [h2] at h
    exact (hinv_inv _ hpnz).symm

theorem caComplexZPow_add {z : CComplex} (hz : z ≠ (0, 0)) (a b : Int) :
    caComplexZPow z (a + b) = CComplex.cMul (caComplexZPow z a) (caComplexZPow z b) := by
  have hsub_nat : ∀ m n : Nat,
      caComplexZPow z ((m : Int) - (n : Int)) =
        CComplex.cMul (caComplexPow z m) (caComplexInv (caComplexPow z n)) := fun m n => by
    by_cases hle : n ≤ m
    · unfold caComplexZPow; simp only [i_sub_nat_nn hle, ↓reduceIte, i_sub_nat_toNat hle]
      have hp := caComplexPow_add z (m - n) n; rw [Nat.sub_add_cancel hle] at hp
      rw [hp, CComplex.cMul_assoc, cComplex_mul_cInv_self (caComplexPow_ne_zero hz n),
        cMul_one_pair]
    · have hlt : ¬ (0 : Int) ≤ (m : Int) - (n : Int) := fun h0 =>
        hle (Int.ofNat_le.mp (Int.sub_nonneg.mp h0))
      have hml : m ≤ n := Nat.le_of_lt (Nat.not_le.mp hle)
      have hto : (-((m : Int) - (n : Int))).toNat = n - m := by
        rw [Int.neg_sub, i_sub_nat_toNat hml]
      unfold caComplexZPow; simp only [hlt, ↓reduceIte, hto]
      have hp := caComplexPow_add z m (n - m); rw [Nat.add_sub_cancel' hml] at hp
      have hmul : CComplex.cMul (caComplexInv (caComplexPow z (n - m))) (caComplexPow z n) =
          caComplexPow z m := by
        rw [hp, CComplex.cMul_comm (caComplexPow z m), ← CComplex.cMul_assoc,
          cComplex_cInv_mul_self (caComplexPow_ne_zero hz (n - m)), one_cMul_pair]
      have h2 := congrArg (fun u => CComplex.cMul u (caComplexInv (caComplexPow z n))) hmul
      rwa [CComplex.cMul_assoc, cComplex_mul_cInv_self (caComplexPow_ne_zero hz n),
        cMul_one_pair] at h2
  by_cases ha : 0 ≤ a <;> by_cases hb : 0 ≤ b
  · rw [← Int.toNat_of_nonneg ha, ← Int.toNat_of_nonneg hb, ← Int.natCast_add,
      caComplexZPow_nat, caComplexZPow_nat, caComplexZPow_nat]
    exact caComplexPow_add z a.toNat b.toNat
  · rw [← Int.toNat_of_nonneg ha, i_eq_neg_toNat hb, ← Int.sub_eq_add_neg, hsub_nat,
      caComplexZPow_nat, caComplexZPow_neg hz, caComplexZPow_nat]
  · rw [i_eq_neg_toNat ha, ← Int.toNat_of_nonneg hb, Int.add_comm, ← Int.sub_eq_add_neg, hsub_nat,
      caComplexZPow_neg hz, caComplexZPow_nat, caComplexZPow_nat, CComplex.cMul_comm]
  · rw [i_eq_neg_toNat ha, i_eq_neg_toNat hb, ← Int.neg_add, ← Int.natCast_add,
      caComplexZPow_neg hz, caComplexZPow_neg hz, caComplexZPow_neg hz,
      caComplexZPow_nat, caComplexZPow_nat, caComplexZPow_nat, caComplexPow_add]
    have h1 := cComplex_cMul_cDiv_cMul (caComplexPow_ne_zero hz (-a).toNat)
      (caComplexPow_ne_zero hz (-b).toNat) (a := (1, 0)) (c := (1, 0))
    have hinv : ∀ w, caComplexDiv (1, 0) w = caComplexInv w := fun w => one_cMul_pair _
    rw [hinv, hinv, one_cMul_pair, hinv] at h1; exact h1.symm

/-! ## 2. Quarter-Separated `qqbar` Deduplication (`QqbarQuarterSep`) -/

/-- Clean explicit `|a - b|` via `CReal` inequalities (avoids `Abs` instance assumptions). -/
@[expose] public def cRealDistGt (d x y : CReal) : Prop :=
  d < x - y ∨ d < y - x

/-- Clean `QqbarQuarterSep` using `cRealDistGt`: `b` is a finite box enclosing `z` whose `L∞`
radius `R = max(br.rad, bi.rad)` satisfies `4 R < max(|z.1 - w.1|, |z.2 - w.2|)` for every other
root `w ≠ z` of `P`. -/
@[expose] public def QqbarQSep (P : FmpzPoly) (z : CComplex) (b : AcbVal) : Prop :=
  ∃ br bi : RatBall,
    b = (.ball br, .ball bi) ∧
    b.contains z ∧
    ∀ w : CComplex, evalZPolyC P w = (0, 0) → w ≠ z →
      cRealDistGt (CReal.ofRat (4 * max br.rad bi.rad)) z.1 w.1 ∨
      cRealDistGt (CReal.ofRat (4 * max br.rad bi.rad)) z.2 w.2

/-- Two `ArbVal` balls overlap iff some real point belongs to both (or either is `.indet`). -/
@[expose] public def ArbVal.overlaps (a b : ArbVal) : Prop :=
  ∃ x : CReal, a.contains x ∧ b.contains x

/-- Two `AcbVal` boxes overlap iff some complex point belongs to both. -/
@[expose] public def AcbVal.overlaps (a b : AcbVal) : Prop :=
  ∃ u : CComplex, a.contains u ∧ b.contains u

private theorem cReal_dist_of_ball_overlap {b1 b2 : RatBall} {x1 x2 u : CReal}
    (h1 : CReal.inBall x1 b1) (h2 : CReal.inBall x2 b2)
    (hu1 : CReal.inBall u b1) (hu2 : CReal.inBall u b2) :
    ¬ cRealDistGt (CReal.ofRat (2 * b1.rad + 2 * b2.rad)) x1 x2 := by
  have heq : CReal.ofRat (2 * b1.rad + 2 * b2.rad) =
      (CReal.ofRat (b1.mid + b1.rad) - CReal.ofRat (b1.mid - b1.rad)) +
      (CReal.ofRat (b2.mid + b2.rad) - CReal.ofRat (b2.mid - b2.rad)) := by
    rw [← CReal.ofRat_sub, ← CReal.ofRat_sub, ← CReal.ofRat_add, r_ball_span, r_ball_span]
  have htele : ∀ a b c : CReal, a - b = (a - c) + (c - b) := fun a b c => by
    simp only [CReal.sub_eq_add_neg]
    rw [show a + -c + (c + -b) = a + -b + (c + -c) by ac_rfl, CReal.add_neg_cancel, CReal.add_zero]
  rintro (hgt | hgt)
  · exact cr_not_lt_of_le (heq ▸ htele x1 x2 u ▸
      cr_add_le (cr_sub_le_sub h1.2 hu1.1) (cr_sub_le_sub hu2.2 h2.1)) hgt
  · have hsum : x2 - x1 ≤ CReal.ofRat (2 * b1.rad + 2 * b2.rad) := by
      rw [heq, htele x2 x1 u, CReal.add_comm]
      exact cr_add_le (cr_sub_le_sub hu1.2 h1.1) (cr_sub_le_sub h2.2 hu2.1)
    exact cr_not_lt_of_le hsum hgt

private theorem qqbarQSep_4le {x y m : Rat} (hx : x ≤ m) (hy : y ≤ m) :
    CReal.ofRat (2 * x + 2 * y) ≤ CReal.ofRat (4 * m) :=
  (CReal.ofRat_le_iff _ _).mpr (by
    rw [r_four_mul]; exact r_add_le (Rat.mul_le_mul_of_nonneg_left hx (by decide))
      (Rat.mul_le_mul_of_nonneg_left hy (by decide)))

/-- **Overlap-Deduplication Uniqueness (`qqbarQSep_eq_of_overlaps`):**
if two quarter-separated enclosures `b1, b2` of roots `z1, z2` of the SAME polynomial `P` overlap,
then `z1 = z2`! Powers `ca_ctx_ext_find_or_add_qqbar`. -/
public theorem qqbarQSep_eq_of_overlaps {P : FmpzPoly} {z1 z2 : CComplex} {b1 b2 : AcbVal}
    (hp1 : evalZPolyC P z1 = (0, 0)) (hp2 : evalZPolyC P z2 = (0, 0))
    (hs1 : QqbarQSep P z1 b1) (hs2 : QqbarQSep P z2 b2)
    (hov : AcbVal.overlaps b1 b2) : z1 = z2 := by
  apply Classical.byContradiction; intro hne
  obtain ⟨br1, bi1, rfl, hz1, hsep1⟩ := hs1; obtain ⟨br2, bi2, rfl, hz2, hsep2⟩ := hs2
  obtain ⟨u, hu1, hu2⟩ := hov
  let r1 := max br1.rad bi1.rad; let r2 := max br2.rad bi2.rad
  have hnr := cReal_dist_of_ball_overlap hz1.1 hz2.1 hu1.1 hu2.1
  have hni := cReal_dist_of_ball_overlap hz1.2 hz2.2 hu1.2 hu2.2
  by_cases hle : r2 ≤ r1
  · have hleR := qqbarQSep_4le (r_le_max_left br1.rad bi1.rad)
      (Rat.le_trans (r_le_max_left br2.rad bi2.rad) hle)
    have hleI := qqbarQSep_4le (r_le_max_right br1.rad bi1.rad)
      (Rat.le_trans (r_le_max_right br2.rad bi2.rad) hle)
    rcases hsep1 z2 hp2 (fun h => hne h.symm) with (h | h) | (h | h)
    · exact hnr (Or.inl (cr_lt_of_le_of_lt hleR h))
    · exact hnr (Or.inr (cr_lt_of_le_of_lt hleR h))
    · exact hni (Or.inl (cr_lt_of_le_of_lt hleI h))
    · exact hni (Or.inr (cr_lt_of_le_of_lt hleI h))
  · have hle' := Rat.le_of_lt (Rat.not_le.mp hle)
    have hleR := qqbarQSep_4le (Rat.le_trans (r_le_max_left br1.rad bi1.rad) hle')
      (r_le_max_left br2.rad bi2.rad)
    have hleI := qqbarQSep_4le (Rat.le_trans (r_le_max_right br1.rad bi1.rad) hle')
      (r_le_max_right br2.rad bi2.rad)
    rcases hsep2 z1 hp1 hne with (h | h) | (h | h)
    · exact hnr (Or.inr (cr_lt_of_le_of_lt hleR h))
    · exact hnr (Or.inl (cr_lt_of_le_of_lt hleR h))
    · exact hni (Or.inr (cr_lt_of_le_of_lt hleI h))
    · exact hni (Or.inl (cr_lt_of_le_of_lt hleI h))

/-- `QqbarQSep` implies unique root isolation (`QqbarRootUnique`). -/
public theorem qqbarQSep_unique {P : FmpzPoly} {z : CComplex} {b : AcbVal}
    (hs : QqbarQSep P z b) :
    ∀ w : CComplex, b.contains w → evalZPolyC P w = (0, 0) → w = z := by
  intro w hw hpw; apply Classical.byContradiction; intro hne
  obtain ⟨br, bi, rfl, hz, hsep⟩ := hs
  have hnr := cReal_dist_of_ball_overlap (b1 := br) (b2 := br) hz.1 hw.1 hw.1 hw.1
  have hni := cReal_dist_of_ball_overlap (b1 := bi) (b2 := bi) hz.2 hw.2 hw.2 hw.2
  have hleR := qqbarQSep_4le (r_le_max_left br.rad bi.rad) (r_le_max_left br.rad bi.rad)
  have hleI := qqbarQSep_4le (r_le_max_right br.rad bi.rad) (r_le_max_right br.rad bi.rad)
  rcases hsep w hpw hne with (h | h) | (h | h)
  · exact hnr (Or.inl (cr_lt_of_le_of_lt hleR h))
  · exact hnr (Or.inr (cr_lt_of_le_of_lt hleR h))
  · exact hni (Or.inl (cr_lt_of_le_of_lt hleI h))
  · exact hni (Or.inr (cr_lt_of_le_of_lt hleI h))

/-- Any exact rational point box `([q1 ± 0], [q2 ± 0])` satisfies `QqbarQSep` for any polynomial
`P` having `(q1, q2)` as a root (in particular, `ca_i`!). -/
public theorem qqbarQSep_of_point {P : FmpzPoly} (q1 q2 : Rat) :
    QqbarQSep P (CReal.ofRat q1, CReal.ofRat q2)
      (.ball (RatBall.point q1), .ball (RatBall.point q2)) := by
  refine ⟨RatBall.point q1, RatBall.point q2, rfl,
    ⟨ArbVal.contains_point q1, ArbVal.contains_point q2⟩, fun w _ hne => ?_⟩
  have h0 : 4 * max (RatBall.point q1).rad (RatBall.point q2).rad = 0 := by
    simp only [RatBall.point]
    rw [show max (0 : Rat) 0 = 0 by
      change (if (0 : Rat) ≤ 0 then (0 : Rat) else 0) = 0; split <;> rfl, Rat.mul_zero]
  rw [h0, CReal.ofRat_zero]
  have hdist : ∀ {a b : CReal}, a ≠ b → cRealDistGt 0 a b := fun {a b} hab =>
    (CReal.le_total a b).elim (fun hle => Or.inr (cr_sub_pos ⟨hle, hab⟩))
      (fun hge => Or.inl (cr_sub_pos ⟨hge, hab.symm⟩))
  by_cases h1 : CReal.ofRat q1 = w.1
  · exact Or.inr (hdist fun heq => hne (CComplex.ext h1.symm heq.symm))
  · exact Or.inl (hdist h1)

/-- Positive-real root `+√d` (`d ≥ 1`) of `x^2 - d = 0` enclosed in `([m ± r], [0 ± 0])` with
`2 * r < 1` satisfies `QqbarQSep` (powers `ca_sqrt_squarefree_int`!). -/
public theorem qqbarQSep_sqrt_pos {d : Int} (hd : 1 ≤ d) {br : RatBall}
    (hmem : CReal.inBall (cSqrt (CReal.ofRat (d : Rat))) br)
    (hrad : 2 * br.rad < (1 : Rat)) :
    QqbarQSep [-d, 0, 1] (cSqrt (CReal.ofRat (d : Rat)), 0)
      (.ball br, .ball (RatBall.point 0)) := by
  refine ⟨br, RatBall.point 0, rfl, ⟨hmem, ArbVal.contains_point 0⟩, fun w hpw hne => ?_⟩
  have hnn : (0 : CReal) ≤ CReal.ofRat (d : Rat) :=
    (CReal.ofRat_le_iff 0 _).mpr (Rat.intCast_nonneg.mpr (Int.le_trans (by decide) hd))
  have hs_ge1 : (1 : CReal) ≤ cSqrt (CReal.ofRat (d : Rat)) := by
    have hd1 : (1 : CReal) ≤ CReal.ofRat (d : Rat) :=
      (CReal.ofRat_le_iff 1 _).mpr (by simpa using Rat.intCast_le_intCast.mpr hd)
    have hsq : cSqrt (CReal.ofRat (d : Rat)) * cSqrt (CReal.ofRat (d : Rat)) =
        CReal.ofRat (d : Rat) := cSqrt_mul_self hnn
    rcases CReal.le_total 1 (cSqrt (CReal.ofRat (d : Rat))) with hle | hlt
    · exact hle
    · have h1 := CReal.mul_le_mul_of_nonneg_left hlt (cSqrt_nonneg (CReal.ofRat (d : Rat)))
      have h2 := CReal.mul_le_mul_of_nonneg_right hlt CReal.zero_lt_one.1
      rw [CReal.mul_one] at h1; rw [CReal.mul_one, CReal.one_mul] at h2
      have heq : CReal.ofRat (d : Rat) = 1 :=
        CReal.le_antisymm (hsq ▸ CReal.le_trans h1 h2) hd1
      have hs1 : cSqrt (CReal.ofRat (d : Rat)) = 1 :=
        CReal.eq_of_sq_eq (cSqrt_nonneg _) CReal.zero_lt_one.1 (by rw [hsq, heq, CReal.one_mul])
      exact hs1 ▸ CReal.le_refl 1
  have hroot : w * w = (CReal.ofRat (d : Rat), 0) := by
    simp only [evalZPolyC, Rat.intCast_neg, Rat.intCast_zero, Rat.intCast_one, CReal.ofRat_neg,
      CReal.ofRat_zero, CReal.ofRat_one] at hpw
    have hre := congrArg Prod.fst hpw; have him := congrArg Prod.snd hpw
    dsimp only [CComplex.cAdd, CComplex.cMul] at hre him
    simp only [CReal.mul_zero, CReal.sub_zero, CReal.add_zero, CReal.zero_add,
      CReal.mul_one] at hre him
    apply CComplex.ext
    · change w.1 * w.1 - w.2 * w.2 = CReal.ofRat (d : Rat)
      have h1 := congrArg Neg.neg (cr_eq_neg_of_add_eq_zero hre)
      rw [CReal.neg_neg, CReal.neg_neg] at h1; exact h1.symm
    · exact him
  have hs_sq : (cSqrt (CReal.ofRat (d : Rat)), (0 : CReal)) *
      (cSqrt (CReal.ofRat (d : Rat)), (0 : CReal)) = (CReal.ofRat (d : Rat), 0) := by
    apply CComplex.ext
    · change cSqrt (CReal.ofRat (d : Rat)) * cSqrt (CReal.ofRat (d : Rat)) - 0 * 0 = _
      rw [cSqrt_mul_self hnn, CReal.mul_zero, CReal.sub_zero]
    · change cSqrt (CReal.ofRat (d : Rat)) * 0 + 0 * cSqrt (CReal.ofRat (d : Rat)) = 0
      rw [CReal.mul_zero, CReal.zero_mul, CReal.add_zero]
  have hfac : (w - (cSqrt (CReal.ofRat (d : Rat)), 0)) *
      (w + (cSqrt (CReal.ofRat (d : Rat)), 0)) = 0 := by
    rw [cc_sq_sub_sq, hroot, hs_sq, cc_sub_self]
  have hw_neg : w = (-cSqrt (CReal.ofRat (d : Rat)), 0) := by
    rcases CComplex.cMul_eq_zero_iff.mp hfac with h1 | h2
    · exfalso; apply hne; apply CComplex.ext
      · exact cr_eq_of_sub_eq_zero (congrArg Prod.fst h1)
      · have h1s := congrArg Prod.snd h1; change w.2 - 0 = 0 at h1s; rwa [CReal.sub_zero] at h1s
    · apply CComplex.ext
      · exact cr_eq_neg_of_add_eq_zero (congrArg Prod.fst h2)
      · have h2s := congrArg Prod.snd h2; change w.2 + 0 = 0 at h2s; rwa [CReal.add_zero] at h2s
  have hmax : max br.rad (RatBall.point 0).rad = br.rad := by
    change (if br.rad ≤ 0 then (0 : Rat) else br.rad) = br.rad
    split
    · rename_i h; exact Rat.le_antisymm br.rad_nonneg h
    · rfl
  left; left; rw [hmax, hw_neg]; dsimp only
  have h4 : CReal.ofRat (4 * br.rad) < CReal.ofRat 2 := (cReal_ofRat_lt_iff _ _).mpr (by
    rw [r_four_mul]; conv => rhs; rw [← r_nadd 1 1 2 rfl]
    exact r_lt_trans (Rat.add_lt_add_right.mpr hrad) (Rat.add_lt_add_left.mpr hrad))
  have h2 : CReal.ofRat 2 ≤ cSqrt (CReal.ofRat (d : Rat)) - -cSqrt (CReal.ofRat (d : Rat)) := by
    rw [CReal.sub_eq_add_neg, CReal.neg_neg, ← r_nadd 1 1 2 rfl, CReal.ofRat_add, CReal.ofRat_one]
    exact cr_add_le hs_ge1 hs_ge1
  exact cr_lt_of_lt_of_le h4 h2

/-! ## 3. Universal Complex Krawczyk / Interval Newton Refinement (`ca_qqbar_refine_acb`) -/

/-- Zeroing the radius of any `ArbVal` (finite or `.indet`) leaves a common real point `m0`
belonging to BOTH the original ball and the zero-radius midpoint ball. -/
public theorem arbVal_zero_rad_common_point (v vMid : ArbVal) (mv : ArfVal) (rv : Option Rat)
    (hv : match v with
      | .ball b => mv = .finite b.mid ∧ rv = some b.rad
      | .indet => (∀ q, mv ≠ .finite q) ∨ rv = none)
    (hvm : match vMid with
      | .ball b => mv = .finite b.mid ∧ some (0 : Rat) = some b.rad
      | .indet => (∀ q, mv ≠ .finite q) ∨ some (0 : Rat) = none)
    (fallback : CReal) :
    ∃ m0 : CReal, v.contains m0 ∧ vMid.contains m0 := by
  cases mv with
  | finite q =>
    refine ⟨CReal.ofRat q, ?_, ?_⟩
    · cases v with
      | indet => trivial
      | ball b =>
        rcases hv with ⟨h1, _⟩; cases h1
        exact ⟨(CReal.ofRat_le_iff _ _).mpr (r_sub_le_self b.rad_nonneg),
          (CReal.ofRat_le_iff _ _).mpr (r_self_le_add b.rad_nonneg)⟩
    · cases vMid with
      | indet => trivial
      | ball b =>
        rcases hvm with ⟨h1, h2⟩; cases h1; have hr := Option.some.inj h2
        change CReal.ofRat (b.mid - b.rad) ≤ CReal.ofRat b.mid ∧
          CReal.ofRat b.mid ≤ CReal.ofRat (b.mid + b.rad)
        rw [← hr, r_sub_zero, Rat.add_zero]; exact ⟨CReal.le_refl _, CReal.le_refl _⟩
  | posInf | negInf | nan =>
    refine ⟨fallback, ?_, ?_⟩
    · cases v with | indet => trivial | ball b => cases hv.1
    · cases vMid with | indet => trivial | ball b => cases hvm.1

/-- **Universal Complex Interval-Newton Soundness (`caQqbarRefine_step_contains`):**
for ANY polynomial `P`, root `r` with `evalZPolyC P r = (0, 0)`, box `z ∋ r`, midpoint box `mid`,
`pm ∋ P(m0)`, `dpz` enclosing `P'(u)` for all `u ∈ z` with `0 ∉ dpz`, `step ∋ P(m0) / A`, and
`nxt ∋ m0 - step`, we have `nxt.contains r`! -/
public theorem caQqbarRefine_step_contains {P : FmpzPoly} {r m0 : CComplex}
    {z mid pm dpz step nxt : AcbVal}
    (hroot : evalZPolyC P r = (0, 0))
    (hz : z.contains r) (hmz : z.contains m0) (hmm : mid.contains m0)
    (hpm : pm.contains (evalZPolyC P m0))
    (hdpz : ∀ u : CComplex, z.contains u → dpz.contains (evalZPolyC (zPolyDeriv P) u))
    (hdpz0 : ¬ dpz.contains (0, 0))
    (hstep : ∀ u v : CComplex, pm.contains u → dpz.contains v → v ≠ (0, 0) →
      step.contains (cComplexDiv u v))
    (hnxt : ∀ u v : CComplex, mid.contains u → step.contains v →
      nxt.contains (CComplex.cSub u v)) :
    nxt.contains r := by
  have hdpz' : ∀ u : CComplex, z.contains u →
      dpz.contains (evalZPolyComplex (zPolyDeriv P) u) := fun u hu => by
    rw [← evalZPolyC_eq]; exact hdpz u hu
  have hdd_mem : dpz.contains (polyDivDiff P m0 r) :=
    any_deriv_encl_contains_divDiff P hmz hz hdpz'
  have hdd_ne : polyDivDiff P m0 r ≠ (0, 0) := fun h0 => hdpz0 (h0 ▸ hdd_mem)
  have hdiff := evalZPolyComplex_sub_eq_mul_divDiff P m0 r
  rw [← evalZPolyC_eq, ← evalZPolyC_eq, hroot] at hdiff
  have hpm_eq : evalZPolyC P m0 = (m0 - r) * polyDivDiff P m0 r := by
    have : evalZPolyC P m0 - (0, 0) = evalZPolyC P m0 := cc_sub_zero _
    rw [← this]; exact hdiff
  have hdiv_eq : cComplexDiv (evalZPolyC P m0) (polyDivDiff P m0 r) = m0 - r := by
    have hc : cComplexDiv (evalZPolyC P m0) (polyDivDiff P m0 r) =
        caComplexDiv (evalZPolyC P m0) (polyDivDiff P m0 r) := by
      unfold cComplexDiv caComplexDiv cComplexInv caComplexInv
      simp only [CReal.div_eq_mul_inv]
    rw [hc, cComplex_cDiv_eq_iff hdd_ne]; exact hpm_eq
  have hst : step.contains (m0 - r) := hdiv_eq ▸ hstep _ _ hpm hdd_mem hdd_ne
  have hsub : CComplex.cSub m0 (m0 - r) = r := by
    change m0 - (m0 - r) = r
    rw [cc_sub_eq, cc_sub_eq, cc_neg_add, cc_neg_neg,
      show m0 + (-m0 + r) = r + (m0 + -m0) by ac_rfl, cc_add_neg, cc_add_zero]
  exact hsub ▸ hnxt m0 (m0 - r) hmm hst

/-! ## 4. Closed-Form Monic Vieta Complete-Homogeneous Ideal (`ca_field_build_ideal_vieta`) -/

/-- Exact complete homogeneous symmetric polynomial `h_j(y_k, ..., y_{n-1})` evaluated on `y`,
matching `h_arr[j]` at step `k` of `ca_field_build_ideal_vieta` verbatim! -/
@[expose] public def completeHomogEval (y : Nat → CComplex) (n : Nat) : Nat → Nat → CComplex
  | 0, 0 => (1, 0)
  | 0, _ + 1 => (0, 0)
  | _ + 1, 0 => (1, 0)
  | m + 1, j + 1 =>
    completeHomogEval y n m (j + 1) + y (n - 1 - m) * completeHomogEval y n (m + 1) j

/-- Coefficient of `u^d` in `E_k(u) = ∏_{r=0}^{k-1} (1 - y_r u)`. -/
@[expose] public def prodLinCoeff (y : Nat → CComplex) : Nat → Nat → CComplex
  | 0, 0 => (1, 0)
  | 0, _ + 1 => (0, 0)
  | _ + 1, 0 => (1, 0)
  | k + 1, d + 1 => prodLinCoeff y k (d + 1) - y k * prodLinCoeff y k d

theorem prodLinCoeff_eq_zero_of_gt (y : Nat → CComplex) :
    ∀ k d : Nat, k < d → prodLinCoeff y k d = (0, 0)
  | 0, d + 1, _ => rfl
  | k + 1, d + 1, hlt => by
    simp only [prodLinCoeff]
    have hkd : k < d := Nat.lt_of_succ_lt_succ hlt
    rw [prodLinCoeff_eq_zero_of_gt y k (d + 1) (Nat.lt_succ_of_lt hkd),
        prodLinCoeff_eq_zero_of_gt y k d hkd]
    change (0 : CComplex) - y k * 0 = 0; rw [cc_mul_zero, cc_sub_zero]

/-- **Complete-Homogeneous Vieta Recurrence Identity:**
if `q_{n-d} = prodLinCoeff y n d` for all `d ≤ n`
(i.e. `Q(t) = ∑_{i=0}^n q_i t^i = ∏_{r<n}(t - y_r)`),
then at step `m` (`0 ≤ m ≤ n`, corresponding to `k = n - m` remaining variables):
`∑_{j=0}^d q_{n - d + j} * h_j(y_{n-m}, ..., y_{n-1}) = prodLinCoeff y (n - m) d`!
Setting `d = (n - m) + 1` gives `g_{n - m} = 0`! -/
public theorem vieta_complete_homog_identity (y : Nat → CComplex) (q : Nat → CComplex) (n : Nat)
    (hq : ∀ d, d ≤ n → q (n - d) = prodLinCoeff y n d) :
    ∀ m, m ≤ n → ∀ d, d ≤ n →
      cSum (fun j => q (n - d + j) * completeHomogEval y n m j) (d + 1) =
        prodLinCoeff y (n - m) d := by
  intro m
  induction m with
  | zero =>
    intro _ d hd
    rw [Nat.sub_zero, cSum_single _ (idx := 0) (Nat.succ_pos d)]
    · simp only [Nat.add_zero, completeHomogEval]; rw [hq d hd]; exact cc_mul_one _
    · intro j _ hne
      cases j with
      | zero => exact absurd rfl hne
      | succ j' => simp only [completeHomogEval]; exact cc_mul_zero _
  | succ m' ih =>
    intro hm d
    induction d with
    | zero =>
      intro _
      simp only [cSum, Nat.sub_zero, Nat.add_zero, completeHomogEval]
      have hqn : q n = (1, 0) := by
        have h0 := hq 0 (Nat.zero_le n); rw [Nat.sub_zero] at h0
        have hp0 : ∀ k, prodLinCoeff y k 0 = (1, 0) := fun k => by cases k <;> rfl
        rwa [hp0] at h0
      have hp0 : prodLinCoeff y (n - (m' + 1)) 0 = (1, 0) := by cases n - (m' + 1) <;> rfl
      rw [hqn, hp0]; change (0 : CComplex) + 1 * 1 = 1; rw [cc_zero_add, cc_mul_one]
    | succ d' ihd =>
      intro hd
      have hih_m := ih (Nat.le_of_succ_le hm) (d' + 1) hd
      have hih_d := ihd (Nat.le_of_succ_le hd)
      have hkm : n - m' = (n - (m' + 1)) + 1 := (Nat.eq_sub_of_add_eq (by
        rw [Nat.add_right_comm]; exact Nat.sub_add_cancel hm)).symm
      have hstep : prodLinCoeff y (n - m') (d' + 1) =
          prodLinCoeff y (n - (m' + 1)) (d' + 1) -
          y (n - 1 - m') * prodLinCoeff y (n - (m' + 1)) d' := by
        rw [hkm]; simp only [prodLinCoeff]
        rw [Nat.sub_sub, Nat.add_comm 1 m']
      have hL : cSum (fun j => q (n - (d' + 1) + j) * completeHomogEval y n (m' + 1) j) (d' + 2) =
          cSum (fun j => q (n - (d' + 1) + j) * completeHomogEval y n m' j) (d' + 2) +
          y (n - 1 - m') *
            cSum (fun j => q (n - d' + j) * completeHomogEval y n (m' + 1) j) (d' + 1) := by
        rw [cc_cSum_shift _ (d' + 1), cc_cSum_shift (fun j => q (n - (d' + 1) + j) *
            completeHomogEval y n m' j) (d' + 1)]
        have h0eq : completeHomogEval y n (m' + 1) 0 = completeHomogEval y n m' 0 := by
          cases m' <;> simp [completeHomogEval]
        rw [h0eq, cSum_mul_left]
        have hcon : cSum (fun j => q (n - (d' + 1) + (j + 1)) *
              completeHomogEval y n (m' + 1) (j + 1)) (d' + 1) =
            cSum (fun j => q (n - (d' + 1) + (j + 1)) * completeHomogEval y n m' (j + 1) +
              y (n - 1 - m') * (q (n - d' + j) * completeHomogEval y n (m' + 1) j)) (d' + 1) := by
          apply cSum_congr; intro j _
          have h1 : n - (d' + 1) + 1 = n - d' := Nat.eq_sub_of_add_eq (by
            rw [Nat.add_right_comm]; exact Nat.sub_add_cancel hd)
          have hidx : n - (d' + 1) + (j + 1) = n - d' + j := by
            rw [Nat.add_comm j 1, ← Nat.add_assoc, h1]
          simp only [completeHomogEval, hidx]; rw [cc_mul_add]; congr 1; ac_rfl
        rw [hcon, cSum_add]; ac_rfl
      rw [hL, hih_m, hih_d, hstep, cc_sub_eq, cc_add_assoc, cc_add_comm (-_),
        cc_add_neg, cc_add_zero]

/-- **Main Vieta Generator Vanishing Corollary (`vieta_complete_homog_vanishes`):**
every generator `g_k` (`0 ≤ k < n`) built by `ca_field_build_ideal_vieta` vanishes at `y`! -/
public theorem vieta_complete_homog_vanishes (y : Nat → CComplex) (q : Nat → CComplex) (n : Nat)
    (hq : ∀ d, d ≤ n → q (n - d) = prodLinCoeff y n d)
    {k : Nat} (hk : k < n) :
    cSum (fun j => q (n - (k + 1) + j) * completeHomogEval y n (n - k) j) (k + 2) = (0, 0) := by
  have hid := vieta_complete_homog_identity y q n hq (n - k) (Nat.sub_le n k) (k + 1) hk
  rw [Nat.sub_sub_self (Nat.le_of_lt hk)] at hid
  rw [hid]
  exact prodLinCoeff_eq_zero_of_gt y k (k + 1) (Nat.lt_succ_self k)

/-- Link `prodLinCoeff` to monic polynomial evaluation `Q(t) = ∏_{r < n} (t - y_r)` via
scaled rational polynomial `cp(x) = ∑ a_j x^j / D` with `n` distinct real roots `rs`. -/
public theorem prodLinCoeff_eq_scaled_vieta (p : FmpqPoly) (rs : List CReal) (D : Int)
    (hdistinct : ∀ (i j : Nat) (hi : i < rs.length) (hj : j < rs.length),
      i < j → rs[i]'hi ≠ rs[j]'hj)
    (hlen : p.length = rs.length + 1)
    (hmonic : polyLastD p 0 = 1)
    (hroots : ∀ r ∈ rs, evalQPolyReal p r = 0)
    (d : Nat) (hd : d ≤ rs.length) :
    let y : Nat → CComplex := fun i => CComplex.ofRat (D : Rat) * CComplex.ofReal (rs.getD i 0)
    CComplex.ofRat ((D : Rat) ^ d * p.getD (rs.length - d) 0) = prodLinCoeff y rs.length d := by
  intro y
  have hv := vieta_elemSym p rs hdistinct hlen hmonic hroots hd
  have haux : ∀ (n : Nat) (l : List CReal), l.length = n → ∀ (k : Nat),
      prodLinCoeff (fun i => CComplex.ofRat (D : Rat) * CComplex.ofReal (l.getD i 0)) l.length k =
        CComplex.ofReal (CReal.pow (-CReal.ofRat (D : Rat)) k * elemSymReal k l) := by
    intro n
    induction n with
    | zero =>
      intro l hl k
      cases l with
      | nil =>
        cases k with
        | zero =>
          simp only [List.length_nil, prodLinCoeff, elemSymReal, CReal.pow, CReal.one_mul]; rfl
        | succ k' =>
          simp only [List.length_nil, prodLinCoeff, elemSymReal, CReal.mul_zero]; rfl
      | cons _ _ => simp at hl
    | succ m ih =>
      intro l hl k
      have hne : l ≠ [] := fun h => by subst h; simp at hl
      have hsplit : ∀ (ys : List CReal), ys ≠ [] →
          ∃ xs a, ys = xs ++ [a] ∧ xs.length + 1 = ys.length := by
        intro ys; induction ys with
        | nil => intro h; exact absurd rfl h
        | cons y yt ihy =>
          intro _
          cases yt with
          | nil => exact ⟨[], y, rfl, rfl⟩
          | cons y2 yt2 =>
            obtain ⟨xs', a', heq', hlen'⟩ := ihy (by simp)
            exact ⟨y :: xs', a', by simp [heq'], by simp [hlen']⟩
      obtain ⟨xs, a, hle, hxs_len1⟩ := hsplit l hne
      have hxs_len : xs.length = m := Nat.succ.inj (hxs_len1.trans hl)
      rw [hle]
      have hlen_app : (xs ++ [a]).length = xs.length + 1 := by simp
      rw [hlen_app]
      have hcongr : ∀ rLen r, rLen ≤ xs.length →
          prodLinCoeff (fun i => CComplex.ofRat (D : Rat) *
            CComplex.ofReal ((xs ++ [a]).getD i 0)) rLen r =
          prodLinCoeff (fun i => CComplex.ofRat (D : Rat) *
            CComplex.ofReal (xs.getD i 0)) rLen r := by
        intro rLen
        induction rLen with
        | zero => intro r _; cases r <;> rfl
        | succ m' ihm =>
          intro r hm
          cases r with
          | zero => rfl
          | succ r' =>
            simp only [prodLinCoeff]
            rw [ihm (r' + 1) (Nat.le_of_succ_le hm), ihm r' (Nat.le_of_succ_le hm)]
            have hget : (xs ++ [a]).getD m' 0 = xs.getD m' 0 := by
              simp [List.getD_eq_getElem?_getD, List.getElem?_append_left (Nat.lt_of_succ_le hm)]
            rw [hget]
      cases k with
      | zero =>
        simp only [prodLinCoeff, CReal.pow, CReal.one_mul]
        have he0 : ∀ l' : List CReal, elemSymReal 0 l' = 1 := fun l' => by cases l' <;> rfl
        rw [he0]; rfl
      | succ k' =>
        simp only [prodLinCoeff]
        rw [hcongr xs.length (k' + 1) (Nat.le_refl _), hcongr xs.length k' (Nat.le_refl _),
          ih xs hxs_len (k' + 1), ih xs hxs_len k']
        have hgetA : (xs ++ [a]).getD xs.length 0 = a := by simp [List.getD_eq_getElem?_getD]
        rw [hgetA]
        have helem : ∀ (l1 : List CReal) (t : Nat),
            elemSymReal (t + 1) (l1 ++ [a]) = elemSymReal (t + 1) l1 + a * elemSymReal t l1 := by
          intro l1
          induction l1 with
          | nil =>
            intro t; cases t with
            | zero =>
              simp only [List.nil_append, elemSymReal, CReal.zero_add, CReal.add_zero,
                CReal.mul_one]
            | succ t' => simp only [List.nil_append, elemSymReal, CReal.mul_zero, CReal.add_zero]
          | cons b bs ihb =>
            intro t
            cases t with
            | zero =>
              have h0 : ∀ l' : List CReal, elemSymReal 0 l' = 1 := fun l' => by cases l' <;> rfl
              simp only [List.cons_append, elemSymReal, h0]
              rw [ihb 0, h0, CReal.mul_one, CReal.mul_one]; ac_rfl
            | succ t' =>
              simp only [List.cons_append, elemSymReal, ihb (t' + 1), ihb t', CReal.mul_add]; ac_rfl
        rw [helem xs k']
        apply CComplex.ext
        · change CReal.pow (-CReal.ofRat (D : Rat)) (k' + 1) * elemSymReal (k' + 1) xs -
            ((CReal.ofRat (D : Rat) * a - 0 * 0) * (CReal.pow (-CReal.ofRat (D : Rat)) k' *
              elemSymReal k' xs) - (CReal.ofRat (D : Rat) * 0 + 0 * a) * 0) =
            CReal.pow (-CReal.ofRat (D : Rat)) (k' + 1) *
              (elemSymReal (k' + 1) xs + a * elemSymReal k' xs)
          simp only [CReal.mul_zero, CReal.zero_mul, CReal.add_zero, CReal.pow,
            CReal.mul_add, CReal.sub_eq_add_neg, CReal.neg_zero, CReal.neg_mul]
          congr 1; congr 1; ac_rfl
        · change 0 - ((CReal.ofRat (D : Rat) * a - 0 * 0) * 0 +
            (CReal.ofRat (D : Rat) * 0 + 0 * a) *
              (CReal.pow (-CReal.ofRat (D : Rat)) k' * elemSymReal k' xs)) = 0
          simp only [CReal.mul_zero, CReal.zero_mul, CReal.sub_zero, CReal.add_zero]
  rw [haux rs.length rs rfl d]
  have hpow : ∀ t : Nat, CReal.pow (-CReal.ofRat (D : Rat)) t =
      CReal.ofRat ((D : Rat) ^ t) * CReal.pow (-1) t := fun t => by
    induction t with
    | zero => simp only [CReal.pow, Rat.pow_zero, CReal.ofRat_one, CReal.one_mul]
    | succ s ihs =>
      change (-CReal.ofRat (D : Rat)) * CReal.pow (-CReal.ofRat (D : Rat)) s =
        CReal.ofRat ((D : Rat) ^ (s + 1)) * ((-1 : CReal) * CReal.pow (-1) s)
      rw [ihs, Rat.pow_succ, CReal.ofRat_mul, CReal.neg_mul, CReal.neg_mul, CReal.one_mul,
        CReal.mul_neg]; congr 1; ac_rfl
  rw [hpow d, CReal.mul_assoc]
  have hsign : CReal.pow (-1) d * elemSymReal d rs = CReal.ofRat (p.getD (rs.length - d) 0) := by
    have hsq : ∀ t : Nat, CReal.pow (-1) t * CReal.pow (-1) t = 1 := fun t => by
      induction t with
      | zero => exact CReal.one_mul 1
      | succ s ihs =>
        change ((-1 : CReal) * CReal.pow (-1) s) * ((-1 : CReal) * CReal.pow (-1) s) = 1
        rw [show ((-1 : CReal) * CReal.pow (-1) s) * ((-1 : CReal) * CReal.pow (-1) s) =
            ((-1 : CReal) * (-1)) * (CReal.pow (-1) s * CReal.pow (-1) s) by ac_rfl,
          ihs, cr_neg_mul_neg, CReal.one_mul, CReal.one_mul]
    rw [hv, ← CReal.mul_assoc, hsq d, CReal.one_mul]
  rw [hsign, ← CReal.ofRat_mul]; rfl

/-! ## 5. Multivariate Remapping, Univariate Embedding, & `caComplexSqrt` Identities -/

/-- Monomial evaluation under injective variable remapping `map : Nat → Nat`. -/
public theorem evalMonomialCAux_remap {vSrc vDst : Nat → CComplex} {map : Nat → Nat}
    (es : List Nat)
    (hmap : ∀ i, i < es.length → vDst (map i) = vSrc i)
    (hinj : ∀ i j, i < es.length → j < es.length → map i = map j → i = j)
    (nvDst : Nat) (hlt : ∀ i, i < es.length → map i < nvDst) :
    let eDst : List Nat := List.ofFn fun idx : Fin nvDst =>
      (List.range es.length).foldl (fun acc i => if map i = idx.1 then es.getD i 0 else acc) 0
    evalMonomialCAux vDst 0 eDst = evalMonomialCAux vSrc 0 es := by
  intro eDst
  have hpow_prod : ∀ (v : Nat → CComplex) (idx : Nat) (l : List Nat),
      evalMonomialCAux v idx l =
        (List.range l.length).foldl
          (fun acc j => CComplex.cMul acc (caComplexPow (v (idx + j)) (l.getD j 0))) (1, 0) := by
    intro v idx l
    have hshift : ∀ (xs : List Nat) (a : CComplex) (f : Nat → CComplex),
        xs.foldl (fun acc j => CComplex.cMul acc (f j)) a =
          CComplex.cMul a (xs.foldl (fun acc j => CComplex.cMul acc (f j)) (1, 0)) := by
      intro xs; induction xs with
      | nil => intro a _; exact (cMul_one_pair a).symm
      | cons x xt ih =>
        intro a f; simp only [List.foldl_cons, one_cMul_pair]
        rw [ih (CComplex.cMul a (f x)), ih (f x), CComplex.cMul_assoc]
    induction l generalizing idx with
    | nil => rfl
    | cons e rest ih =>
      simp only [evalMonomialCAux, List.length_cons, List.range_succ_eq_map, List.foldl_cons,
        List.foldl_map, Nat.add_zero, List.getD_cons_zero, one_cMul_pair]
      rw [hshift (List.range rest.length) (caComplexPow (v idx) e)]
      congr 1; rw [ih (idx + 1)]
      have hcon : ∀ (xs : List Nat) (a : CComplex),
          xs.foldl (fun acc j => CComplex.cMul acc (caComplexPow (v (idx + (j + 1)))
            ((e :: rest).getD (j + 1) 0))) a =
          xs.foldl (fun acc j => CComplex.cMul acc (caComplexPow (v (idx + 1 + j))
            (rest.getD j 0))) a := by
        intro xs; induction xs with
        | nil => intro _; rfl
        | cons x xt ihx =>
          intro a; simp only [List.foldl_cons, List.getD_cons_succ,
            show idx + (x + 1) = idx + 1 + x by rw [Nat.add_comm x 1, Nat.add_assoc]]
          exact ihx _
      exact (hcon (List.range rest.length) (1, 0)).symm
  have hget : ∀ j : Nat, j < nvDst →
      eDst.getD j 0 =
        (List.range es.length).foldl (fun acc i => if map i = j then es.getD i 0 else acc) 0 := by
    intro j hj
    simp only [eDst, List.getD_eq_getElem?_getD, List.getElem?_ofFn, hj, ↓reduceDIte,
      Option.getD_some]
  have hfold_hit : ∀ (k i : Nat), k ≤ es.length → i < k →
      (List.range k).foldl (fun acc r => if map r = map i then es.getD r 0 else acc) 0 =
        es.getD i 0 := by
    intro k; induction k with
    | zero => intro _ _ hi; exact absurd hi (Nat.not_lt_zero _)
    | succ t iht =>
      intro i ht hi
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      by_cases hit : i = t
      · subst hit; simp
      · have hi' : i < t := Nat.lt_of_le_of_ne (Nat.le_of_lt_succ hi) hit
        have hne : map t ≠ map i := fun h => hit (hinj t i ht (Nat.lt_trans hi' ht) h).symm
        simp only [hne, ↓reduceIte]; exact iht i (Nat.le_of_succ_le ht) hi'
  have hfold_miss : ∀ (k j : Nat), (∀ i, i < k → map i ≠ j) →
      (List.range k).foldl (fun acc r => if map r = j then es.getD r 0 else acc) 0 = 0 := by
    intro k; induction k with
    | zero => intro _ _; rfl
    | succ t iht =>
      intro j hno
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      have hnt : map t ≠ j := hno t (Nat.lt_succ_self t)
      simp only [hnt, ↓reduceIte]; exact iht j fun i hi => hno i (Nat.lt_succ_of_lt hi)
  let fDst : Nat → CComplex := fun j => caComplexPow (vDst j) (eDst.getD j 0)
  let fSrc : Nat → CComplex := fun i => caComplexPow (vSrc i) (es.getD i 0)
  let inImg : Nat → Nat → Bool := fun k j => (List.range k).any (fun i => decide (map i = j))
  have hinImg_iff : ∀ k j, inImg k j = true ↔ ∃ i, i < k ∧ map i = j := fun k j => by
    simp only [inImg, List.any_eq_true, List.mem_range, decide_eq_true_eq]
  have hinImg_step : ∀ (t u : Nat), u ≠ map t → inImg (t + 1) u = inImg t u := fun t u hu => by
    cases hb1 : inImg (t + 1) u <;> cases hb2 : inImg t u
    · rfl
    · obtain ⟨i, hi, hm⟩ := (hinImg_iff t u).mp hb2
      have htr := (hinImg_iff (t + 1) u).mpr ⟨i, Nat.lt_succ_of_lt hi, hm⟩
      rw [hb1] at htr; cases htr
    · obtain ⟨i, hi, hm⟩ := (hinImg_iff (t + 1) u).mp hb1
      have hne_i : i ≠ t := fun hit => hu (hit ▸ hm).symm
      have htr := (hinImg_iff t u).mpr ⟨i, Nat.lt_of_le_of_ne (Nat.le_of_lt_succ hi) hne_i, hm⟩
      rw [hb2] at htr; cases htr
    · rfl
  have hmain : ∀ k, k ≤ es.length →
      (List.range nvDst).foldl (fun acc j =>
        CComplex.cMul acc (if inImg k j then fDst j else (1, 0))) (1, 0) =
      (List.range k).foldl (fun acc i => CComplex.cMul acc (fSrc i)) (1, 0) := by
    intro k; induction k with
    | zero =>
      intro _
      have h1 : ∀ l : List Nat, l.foldl (fun acc j =>
          CComplex.cMul acc (if inImg 0 j then fDst j else (1, 0))) (1, 0) = (1, 0) := by
        intro l; induction l with
        | nil => rfl
        | cons x xt ihx =>
          have h0 : inImg 0 x = false := rfl
          simp only [List.foldl_cons, h0, Bool.false_eq_true, ↓reduceIte, one_cMul_pair]; exact ihx
      exact h1 (List.range nvDst)
    | succ t iht =>
      intro ht
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
        ← iht (Nat.le_of_succ_le ht)]
      have hmt_lt : map t < nvDst := hlt t ht
      have hfd : fDst (map t) = fSrc t := by
        dsimp only [fDst, fSrc]
        rw [hget (map t) hmt_lt, hfold_hit es.length t (Nat.le_refl _) ht, hmap t ht]
      rw [← hfd]
      have hsplit : ∀ (M : Nat), map t < M →
          (List.range M).foldl (fun acc j =>
            CComplex.cMul acc (if inImg (t + 1) j then fDst j else (1, 0))) (1, 0) =
          CComplex.cMul
            ((List.range M).foldl (fun acc j =>
              CComplex.cMul acc (if inImg t j then fDst j else (1, 0))) (1, 0))
            (fDst (map t)) := by
        intro M; induction M with
        | zero => intro h; exact absurd h (Nat.not_lt_zero _)
        | succ m ihm =>
          intro hm
          rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
              List.foldl_append, List.foldl_cons, List.foldl_nil]
          by_cases hmeq : m = map t
          · subst hmeq
            have hsame : (List.range (map t)).foldl (fun acc j =>
                CComplex.cMul acc (if inImg (t + 1) j then fDst j else (1, 0))) (1, 0) =
              (List.range (map t)).foldl (fun acc j =>
                CComplex.cMul acc (if inImg t j then fDst j else (1, 0))) (1, 0) := by
              have hgen : ∀ (xs : List Nat) (a : CComplex), (∀ j ∈ xs, j ≠ map t) →
                  xs.foldl (fun acc j =>
                    CComplex.cMul acc (if inImg (t + 1) j then fDst j else (1, 0))) a =
                  xs.foldl (fun acc j =>
                    CComplex.cMul acc (if inImg t j then fDst j else (1, 0))) a := by
                intro xs; induction xs with
                | nil => intro _ _; rfl
                | cons x xt ihx =>
                  intro a hne
                  simp only [List.foldl_cons, hinImg_step t x (hne x (by simp))]
                  exact ihx _ fun j hj => hne j (by simp [hj])
              exact hgen _ (1, 0) fun j hj => Nat.ne_of_lt (List.mem_range.mp hj)
            have hex1 : inImg (t + 1) (map t) = true :=
              (hinImg_iff (t + 1) (map t)).mpr ⟨t, Nat.lt_succ_self t, rfl⟩
            have hno0 : inImg t (map t) = false := by
              cases hb : inImg t (map t)
              · rfl
              · obtain ⟨i, hi, hm'⟩ := (hinImg_iff t (map t)).mp hb
                exact absurd ((hinj i t (Nat.lt_trans hi ht) ht hm') ▸ hi) (Nat.lt_irrefl t)
            rw [hsame]; simp only [hex1, hno0, Bool.false_eq_true, ↓reduceIte, cMul_one_pair]
          · have hltm : map t < m := Nat.lt_of_le_of_ne (Nat.le_of_lt_succ hm) (Ne.symm hmeq)
            rw [ihm hltm]; simp only [hinImg_step t m hmeq]
            change (_ * fDst (map t)) * _ = (_ * _) * fDst (map t); ac_rfl
      exact hsplit nvDst hmt_lt
  rw [hpow_prod vDst 0 eDst, hpow_prod vSrc 0 es]
  simp only [Nat.zero_add, List.length_ofFn, eDst]
  rw [← hmain es.length (Nat.le_refl _)]
  have hgen : ∀ (xs : List Nat) (a : CComplex), (∀ j ∈ xs, j < nvDst) →
      xs.foldl (fun acc j => CComplex.cMul acc (fDst j)) a =
      xs.foldl (fun acc j =>
        CComplex.cMul acc (if inImg es.length j then fDst j else (1, 0))) a := by
    intro xs; induction xs with
    | nil => intro _ _; rfl
    | cons x xt ihx =>
      intro a hlt'
      have hx : x < nvDst := hlt' x (by simp)
      simp only [List.foldl_cons]
      cases hex : inImg es.length x
      · simp only [Bool.false_eq_true, ↓reduceIte]
        have hfx : fDst x = (1, 0) := by
          dsimp only [fDst]
          rw [hget x hx, hfold_miss es.length x (fun i hi hm => by
            have htr := (hinImg_iff es.length x).mpr ⟨i, hi, hm⟩; rw [hex] at htr; cases htr)]; rfl
        rw [hfx]; exact ihx _ fun j hj => hlt' j (by simp [hj])
      · simp only [↓reduceIte]; exact ihx _ fun j hj => hlt' j (by simp [hj])
  exact hgen (List.range nvDst) (1, 0) fun j hj => List.mem_range.mp hj

/-- Evaluating a single-variable monomial `x_pos^deg` in `nvars` yields `(v pos)^deg`. -/
public theorem evalMonomialCAux_single_var (v : Nat → CComplex) (nvars pos deg : Nat)
    (hpos : pos < nvars) :
    evalMonomialCAux v 0 (List.ofFn fun j : Fin nvars => if j.1 = pos then deg else 0) =
      caComplexPow (v pos) deg := by
  have hgen : ∀ (k idx : Nat),
      evalMonomialCAux v idx (List.ofFn fun j : Fin k => if idx + j.1 = pos then deg else 0) =
        if idx ≤ pos ∧ pos < idx + k then caComplexPow (v pos) deg else (1, 0) := by
    intro k; induction k with
    | zero =>
      intro idx
      have hno : ¬ (idx ≤ pos ∧ pos < idx + 0) := fun ⟨h1, h2⟩ =>
        Nat.not_lt_of_le h1 (Nat.add_zero idx ▸ h2)
      simp only [List.ofFn_zero, evalMonomialCAux, hno, ↓reduceIte]
    | succ t iht =>
      intro idx
      simp only [List.ofFn_succ, Fin.val_zero, Nat.add_zero, Fin.val_succ, evalMonomialCAux]
      have hshift : (List.ofFn fun j : Fin t => if idx + (j.1 + 1) = pos then deg else 0) =
          (List.ofFn fun j : Fin t => if (idx + 1) + j.1 = pos then deg else 0) := by
        congr 1; funext j
        simp only [show idx + (j.1 + 1) = (idx + 1) + j.1 by rw [Nat.add_comm j.1 1, Nat.add_assoc]]
      rw [hshift, iht (idx + 1)]
      by_cases heq : idx = pos
      · subst heq
        have h1 : idx ≤ idx ∧ idx < idx + (t + 1) :=
          ⟨Nat.le_refl _, Nat.lt_add_of_pos_right (Nat.succ_pos t)⟩
        have h2 : ¬ (idx + 1 ≤ idx ∧ idx < idx + 1 + t) := fun ⟨h, _⟩ => Nat.not_succ_le_self idx h
        simp only [↓reduceIte, h1, h2, cMul_one_pair, and_self]
      · simp only [heq, ↓reduceIte, caComplexPow, one_cMul_pair]
        have hiff : (idx + 1 ≤ pos ∧ pos < idx + 1 + t) ↔ (idx ≤ pos ∧ pos < idx + (t + 1)) :=
          ⟨fun ⟨h1, h2⟩ => ⟨Nat.le_of_succ_le h1, by rwa [Nat.add_assoc, Nat.add_comm 1 t] at h2⟩,
           fun ⟨h1, h2⟩ => ⟨Nat.succ_le_of_lt (Nat.lt_of_le_of_ne h1 heq),
             by rwa [Nat.add_assoc, Nat.add_comm 1 t]⟩⟩
        simp only [hiff]
  have h0 := hgen nvars 0
  have ht0 : 0 ≤ pos ∧ pos < 0 + nvars := ⟨Nat.zero_le _, by rwa [Nat.zero_add]⟩
  rw [ite_eq_left_iff.mpr fun h => absurd ht0 h] at h0
  simpa only [Nat.zero_add] using h0

/-- Constant monomial `[0, ..., 0]` evaluates to `(1, 0)`. -/
public theorem evalMonomialCAux_zeros (v : Nat → CComplex) (n : Nat) :
    evalMonomialCAux v 0 (List.replicate n 0) = (1, 0) := by
  have hgen : ∀ idx k, evalMonomialCAux v idx (List.replicate k 0) = (1, 0) := by
    intro idx k; induction k generalizing idx with
    | zero => rfl
    | succ t iht =>
      simp only [List.replicate_succ, evalMonomialCAux, caComplexPow, iht, one_cMul_pair]
  exact hgen 0 n

/-- Constant `fmpz_mpoly` with single term `(c, 0..0)` evaluates to `(ofRat c, 0)`. -/
public theorem evalMpolyC_const (v : Nat → CComplex) (nvars : Nat) (c : Int) :
    evalMpolyC ⟨nvars, [⟨c, List.replicate nvars 0⟩]⟩ v = (CReal.ofRat (c : Rat), 0) := by
  simp only [evalMpolyC, List.foldl_cons, List.foldl_nil, evalMonomialCAux_zeros,
    cMul_one_pair, zero_cAdd_pair]

/-- `evalZPolyC p z` equals `∑_{i=0}^{p.length-1} p[i] * z^i`. -/
public theorem evalZPolyC_eq_cSum (p : FmpzPoly) (z : CComplex) :
    evalZPolyC p z = cSum (fun i => CComplex.ofRat (p.getD i 0 : Rat) * caComplexPow z i)
      p.length := by
  induction p with
  | nil => rfl
  | cons c cs ih =>
    simp only [evalZPolyC, List.length_cons, ih]
    rw [cComplex_cMul_eq, cSum_mul_left,
      cc_cSum_shift (fun i => CComplex.ofRat ((c :: cs).getD i 0 : Rat) * caComplexPow z i)]
    congr 1
    · exact (cMul_one_pair (CReal.ofRat (c : Rat), 0)).symm
    · apply cSum_congr; intro j _
      simp only [List.getD_cons_succ, caComplexPow]
      change z * (CComplex.ofRat (cs.getD j 0 : Rat) * caComplexPow z j) =
        CComplex.ofRat (cs.getD j 0 : Rat) * (caComplexPow z j * z)
      ac_rfl

/-- Exact evaluation of a univariate `fmpz_mpoly` built from `fmpz_poly` at variable `pos`:
matches `ca_mpoly_from_fmpz_poly_var`! -/
public theorem evalMpolyC_fromZPolyVar (p : FmpzPoly) (v : Nat → CComplex) (pos nvars : Nat)
    (hpos : pos < nvars) :
    let terms : List MpolyTerm := (List.range p.length).reverse.filterMap fun i =>
      let c := p.getD i 0
      if c = 0 then none
      else some ⟨c, List.ofFn fun j : Fin nvars => if j.1 = pos then i else 0⟩
    evalMpolyC ⟨nvars, terms⟩ v = evalZPolyC p (v pos) := by
  intro terms
  have hfold : ∀ (idxs : List Nat) (acc : CComplex),
      (idxs.filterMap fun i =>
        let c := p.getD i 0
        if c = 0 then (none : Option MpolyTerm)
        else some ⟨c, List.ofFn fun j : Fin nvars => if j.1 = pos then i else 0⟩).foldl
        (fun a t => CComplex.cAdd a (CComplex.cMul (CReal.ofRat (t.coeff : Rat), 0)
          (evalMonomialCAux v 0 t.exp))) acc =
      idxs.foldl (fun a i =>
        CComplex.cAdd a (CComplex.cMul (CReal.ofRat (p.getD i 0 : Rat), 0)
          (caComplexPow (v pos) i))) acc := by
    intro idxs; induction idxs with
    | nil => intro _; rfl
    | cons i rest ih =>
      intro acc; simp only [List.filterMap_cons, List.foldl_cons]
      by_cases hc : p.getD i 0 = 0
      · simp only [hc, ↓reduceIte, Rat.intCast_zero, CReal.ofRat_zero, zero_cMul_pair,
          cAdd_zero_pair]
        exact ih acc
      · simp only [hc, ↓reduceIte, List.foldl_cons, evalMonomialCAux_single_var v nvars pos i hpos]
        exact ih _
  have hrev : ∀ (l : List Nat) (f : Nat → CComplex) (acc : CComplex),
      l.reverse.foldl (fun a i => CComplex.cAdd a (f i)) acc =
      l.foldl (fun a i => CComplex.cAdd a (f i)) acc := by
    intro l f
    have hshift : ∀ (xs : List Nat) (a : CComplex),
        xs.foldl (fun u i => CComplex.cAdd u (f i)) a =
        CComplex.cAdd a (xs.foldl (fun u i => CComplex.cAdd u (f i)) (0, 0)) := by
      intro xs; induction xs with
      | nil => intro a; exact (cAdd_zero_pair a).symm
      | cons x xt ih =>
        intro a; simp only [List.foldl_cons, zero_cAdd_pair]
        rw [ih (CComplex.cAdd a (f x)), ih (f x), CComplex.cAdd_assoc]
    induction l with
    | nil => intro _; rfl
    | cons x xt ih =>
      intro acc
      simp only [List.reverse_cons, List.foldl_append, List.foldl_cons, List.foldl_nil]
      rw [ih acc, hshift xt (CComplex.cAdd acc (f x)), hshift xt acc]
      change (acc + xt.foldl _ (0, 0)) + f x = (acc + f x) + xt.foldl _ (0, 0); ac_rfl
  have hsum : ∀ (k : Nat) (f : Nat → CComplex),
      (List.range k).foldl (fun a i => CComplex.cAdd a (f i)) (0, 0) = cSum f k := fun k f => by
    induction k with
    | zero => rfl
    | succ t iht =>
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, iht]; rfl
  unfold evalMpolyC; dsimp only [terms]
  rw [hfold, hrev, hsum, evalZPolyC_eq_cSum]; rfl

/-- Exact complex conjugate of `evalQPolyC p z` equals `evalQPolyC p (cConj z)`. -/
public theorem cConj_evalQPolyC (p : FmpqPoly) (z : CComplex) :
    CComplex.cConj (evalQPolyC p z) = evalQPolyC p (CComplex.cConj z) := by
  induction p with
  | nil => exact cc_cConj_zero
  | cons c cs ih =>
    simp only [evalQPolyC]
    rw [cc_cConj_add, cc_cConj_mul, show CComplex.cConj (CReal.ofRat c, 0) = (CReal.ofRat c, 0) from
      CComplex.ext rfl CReal.neg_zero, ih]

/-- Exact complex conjugate of `evalMpolyC p env` equals `evalMpolyC p (fun i => cConj (env i))`. -/
public theorem cConj_evalMpolyC (p : FmpzMpoly) (env : Nat → CComplex) :
    CComplex.cConj (evalMpolyC p env) = evalMpolyC p (fun i => CComplex.cConj (env i)) := by
  have hpow : ∀ (z : CComplex) (n : Nat),
      CComplex.cConj (caComplexPow z n) = caComplexPow (CComplex.cConj z) n := fun z n => by
    induction n with
    | zero => exact cc_cConj_one
    | succ k ih => simp only [caComplexPow]; rw [cc_cConj_mul, ih]
  have hmon : ∀ (idx : Nat) (es : List Nat),
      CComplex.cConj (evalMonomialCAux env idx es) =
        evalMonomialCAux (fun i => CComplex.cConj (env i)) idx es := by
    intro idx es; induction es generalizing idx with
    | nil => exact cc_cConj_one
    | cons e rest ih => simp only [evalMonomialCAux]; rw [cc_cConj_mul, hpow, ih]
  have hfold : ∀ (ts : List MpolyTerm) (acc : CComplex),
      CComplex.cConj (ts.foldl (fun a t => CComplex.cAdd a
        (CComplex.cMul (CReal.ofRat (t.coeff : Rat), 0) (evalMonomialCAux env 0 t.exp))) acc) =
      ts.foldl (fun a t => CComplex.cAdd a
        (CComplex.cMul (CReal.ofRat (t.coeff : Rat), 0)
          (evalMonomialCAux (fun i => CComplex.cConj (env i)) 0 t.exp))) (CComplex.cConj acc) := by
    intro ts; induction ts with
    | nil => intro _; rfl
    | cons t rest ih =>
      intro acc; simp only [List.foldl_cons, ih]
      congr 1
      rw [cc_cConj_add, cc_cConj_mul, hmon,
        show CComplex.cConj (CReal.ofRat (t.coeff : Rat), 0) = (CReal.ofRat (t.coeff : Rat), 0)
          from CComplex.ext rfl CReal.neg_zero]
  unfold evalMpolyC; rw [hfold, cc_cConj_zero]

/-- Exact complex conjugate of `caComplexDiv a b`. -/
public theorem cConj_caComplexDiv (a b : CComplex) :
    CComplex.cConj (caComplexDiv a b) = caComplexDiv (CComplex.cConj a) (CComplex.cConj b) := by
  unfold caComplexDiv caComplexInv CComplex.cConj CComplex.cMul
  apply CComplex.ext <;> dsimp only
  · rw [cr_neg_mul_neg, CReal.neg_neg, CReal.neg_mul, CReal.mul_neg, CReal.neg_mul,
      CReal.sub_eq_add_neg]
  · rw [cr_neg_mul_neg, CReal.neg_neg, CReal.neg_add, CReal.neg_mul, CReal.mul_neg,
      CReal.neg_neg, CReal.neg_mul]

/-- `re(z) = (z + conj(z)) / 2` and `im(z) = (z - conj(z)) / (2i)` and `|z|^2 = z * conj(z)`. -/
public theorem cComplex_re_eq_half_add_conj (z : CComplex) :
    caComplexDiv (CComplex.cAdd z (CComplex.cConj z)) (CReal.ofRat 2, 0) = (z.1, 0) := by
  rw [cComplex_cDiv_eq_iff cc_two_ne_zero]
  apply CComplex.ext <;> dsimp only [CComplex.cAdd, CComplex.cConj, CComplex.cMul]
  · rw [CReal.zero_mul, CReal.sub_zero, CReal.mul_comm, cr_two_mul]
  · rw [CReal.add_neg_cancel, CReal.mul_zero, CReal.zero_mul, CReal.add_zero]

public theorem cComplex_im_eq_div_two_i (z : CComplex) :
    caComplexDiv (CComplex.cSub z (CComplex.cConj z)) (0, CReal.ofRat 2) = (z.2, 0) := by
  rw [cComplex_cDiv_eq_iff cc_two_i_ne_zero]
  apply CComplex.ext <;> dsimp only [CComplex.cSub, CComplex.cConj, CComplex.cMul]
  · rw [CReal.sub_self, CReal.mul_zero, CReal.zero_mul, CReal.sub_zero]
  · rw [CReal.sub_eq_add_neg, CReal.neg_neg, CReal.zero_mul, CReal.add_zero, CReal.mul_comm,
      cr_two_mul]

public theorem cComplex_abs2_eq_mul_conj (z : CComplex) :
    CComplex.cMul z (CComplex.cConj z) = (z.1 * z.1 + z.2 * z.2, 0) := by
  apply CComplex.ext <;> dsimp only [CComplex.cMul, CComplex.cConj]
  · rw [CReal.mul_neg, CReal.sub_eq_add_neg, CReal.neg_neg]
  · rw [CReal.mul_neg, CReal.mul_comm z.2 z.1, CReal.add_comm, CReal.add_neg_cancel]

/-- Principal `caComplexSqrt` of a non-negative real `(a, 0)` is `(cSqrt a, 0)`. -/
public theorem caComplexSqrt_real_nonneg {a : CReal} (ha : 0 ≤ a) :
    caComplexSqrt (a, 0) = (cSqrt a, 0) := by
  unfold caComplexSqrt caComplexAbs; dsimp only
  simp only [CReal.le_refl 0, ↓reduceIte]
  have hr : cSqrt (a * a + 0 * 0) = a := by
    rw [CReal.zero_mul, CReal.add_zero]
    exact CReal.eq_of_sq_eq (cSqrt_nonneg _) ha (cSqrt_mul_self (CReal.sq_nonneg a))
  rw [hr]; apply CComplex.ext
  · rw [cr_half_two_mul]
  · rw [CReal.sub_self, CReal.mul_zero]
    exact CReal.eq_of_sq_eq (cSqrt_nonneg _) (CReal.le_refl 0)
      (by rw [cSqrt_mul_self (CReal.le_refl 0), CReal.zero_mul])

/-- Principal `caComplexSqrt` of a negative real `(a, 0)` (`a < 0`) is `(0, cSqrt (-a))`. -/
public theorem caComplexSqrt_real_neg {a : CReal} (ha : a < 0) :
    caComplexSqrt (a, 0) = (0, cSqrt (-a)) := by
  unfold caComplexSqrt caComplexAbs; dsimp only
  simp only [CReal.le_refl 0, ↓reduceIte]
  have hna : 0 ≤ -a := cr_neg_nonneg ha.1
  have hr : cSqrt (a * a + 0 * 0) = -a := by
    rw [CReal.zero_mul, CReal.add_zero, ← cr_neg_mul_neg a a]
    exact CReal.eq_of_sq_eq (cSqrt_nonneg _) hna (cSqrt_mul_self (CReal.sq_nonneg (-a)))
  rw [hr]; apply CComplex.ext
  · rw [CReal.neg_add_cancel, CReal.mul_zero]
    exact CReal.eq_of_sq_eq (cSqrt_nonneg _) (CReal.le_refl 0)
      (by rw [cSqrt_mul_self (CReal.le_refl 0), CReal.zero_mul])
  · rw [CReal.sub_eq_add_neg, cr_half_two_mul]

/-- If `w * w = z`, then `w = caComplexSqrt z ∨ w = -caComplexSqrt z`. -/
public theorem sq_eq_iff_pm_caComplexSqrt {w z : CComplex} :
    CComplex.cMul w w = z ↔ w = caComplexSqrt z ∨ w = CComplex.cNeg (caComplexSqrt z) := by
  constructor
  · intro h
    have hfac : (w - caComplexSqrt z) * (w + caComplexSqrt z) = 0 := by
      rw [cc_sq_sub_sq]
      change CComplex.cMul w w - CComplex.cMul (caComplexSqrt z) (caComplexSqrt z) = 0
      rw [h, caComplexSqrt_mul_self z, cc_sub_self]
    rcases CComplex.cMul_eq_zero_iff.mp hfac with h1 | h2
    · exact Or.inl (CComplex.ext (cr_eq_of_sub_eq_zero (congrArg Prod.fst h1))
        (cr_eq_of_sub_eq_zero (congrArg Prod.snd h1)))
    · exact Or.inr (CComplex.ext (cr_eq_neg_of_add_eq_zero (congrArg Prod.fst h2))
        (cr_eq_neg_of_add_eq_zero (congrArg Prod.snd h2)))
  · rintro (rfl | rfl)
    · exact caComplexSqrt_mul_self z
    · change (-caComplexSqrt z) * (-caComplexSqrt z) = z
      rw [cc_neg_mul, cc_mul_neg, cc_neg_neg]; exact caComplexSqrt_mul_self z

/-- Soundness of `ca_certify_sqrt_sign`: if `w^2 = z`, and `tb ∋ √z`, `cb ∋ w`, `ncb ∋ -w`,
then non-overlap with `ncb` certifies `w = +√z`, non-overlap with `cb` certifies `-w = +√z`! -/
public theorem caCertifySqrtSign_pos {w z : CComplex} {tb ncb : AcbVal}
    (hsq : CComplex.cMul w w = z)
    (htb : tb.contains (caComplexSqrt z))
    (hncb : ncb.contains (CComplex.cNeg w))
    (hdisj : ¬ AcbVal.overlaps ncb tb) : w = caComplexSqrt z := by
  rcases sq_eq_iff_pm_caComplexSqrt.mp hsq with h | h
  · exact h
  · exfalso
    exact hdisj ⟨caComplexSqrt z, (by rw [h, cc_cNeg_cNeg] : CComplex.cNeg w = _) ▸ hncb, htb⟩

public theorem caCertifySqrtSign_neg {w z : CComplex} {tb cb : AcbVal}
    (hsq : CComplex.cMul w w = z)
    (htb : tb.contains (caComplexSqrt z))
    (hcb : cb.contains w)
    (hdisj : ¬ AcbVal.overlaps cb tb) : CComplex.cNeg w = caComplexSqrt z := by
  rcases sq_eq_iff_pm_caComplexSqrt.mp hsq with h | h
  · exfalso; exact hdisj ⟨caComplexSqrt z, h ▸ hcb, htb⟩
  · rw [h, cc_cNeg_cNeg]

/-- Quadratic denesting (Case 1, Gaussian `a + b*i`, `c^2 = a^2 + b^2`, `c ≥ 0`):
`(√((c+a)/2) + sgn(b)*i*√((c-a)/2))^2 = a + b*i`. -/
public theorem caSqrt_denest_gauss_sq {a b c : Rat} (hc : 0 ≤ c) (hnorm : c * c = a * a + b * b) :
    let u := cSqrt (CReal.ofRat ((c + a) / 2))
    let v := cSqrt (CReal.ofRat ((c - a) / 2))
    let w : CComplex := if b < 0 then (u, -v) else (u, v)
    w = caComplexSqrt (CReal.ofRat a, CReal.ofRat b) := by
  intro u v w
  have habs : caComplexAbs (CReal.ofRat a, CReal.ofRat b) = CReal.ofRat c := by
    unfold caComplexAbs; dsimp only
    rw [← CReal.ofRat_mul, ← CReal.ofRat_mul, ← CReal.ofRat_add, ← hnorm, CReal.ofRat_mul]
    exact CReal.eq_of_sq_eq (cSqrt_nonneg _) ((CReal.ofRat_le_iff 0 c).mpr hc)
      (cSqrt_mul_self (CReal.sq_nonneg _))
  unfold caComplexSqrt; dsimp only [caComplexAbs]
  rw [show cSqrt (CReal.ofRat a * CReal.ofRat a + CReal.ofRat b * CReal.ofRat b) = CReal.ofRat c
    from habs]
  have h1 : CReal.ofRat (1 / 2) * (CReal.ofRat c + CReal.ofRat a) = CReal.ofRat ((c + a) / 2) := by
    rw [← CReal.ofRat_add, ← CReal.ofRat_mul, r_div_two (c + a), Rat.mul_comm]
  have h2 : CReal.ofRat (1 / 2) * (CReal.ofRat c - CReal.ofRat a) = CReal.ofRat ((c - a) / 2) := by
    rw [← CReal.ofRat_sub, ← CReal.ofRat_mul, r_div_two (c - a), Rat.mul_comm]
  rw [h1, h2]
  by_cases hb : b < 0
  · have hnb : ¬ (0 : CReal) ≤ CReal.ofRat b := fun h =>
      Rat.not_le.mpr hb ((CReal.ofRat_le_iff 0 b).mp h)
    simp only [w, u, v, hb, hnb, ↓reduceIte]
  · have hpb : (0 : CReal) ≤ CReal.ofRat b := (CReal.ofRat_le_iff 0 b).mpr (Rat.not_lt.mp hb)
    simp only [w, u, v, hb, hpb, ↓reduceIte]

/-- Quadratic denesting (Case 2, real quadratic `a + b*√d`, `d > 0`, `a > 0`, `c^2 = a^2 - d*b^2`):
`(√((a+c)/2) + sgn(b)*√((a-c)/2))^2 = a + b*√d`! -/
public theorem caSqrt_denest_quad_sq {a b c d : Rat} (hd : 0 < d) (ha : 0 < a) (hc : 0 ≤ c)
    (hamc : 0 ≤ (a - c) / 2) (hnorm : c * c = a * a - d * (b * b)) :
    let u := cSqrt (CReal.ofRat ((a + c) / 2))
    let v := cSqrt (CReal.ofRat ((a - c) / 2))
    let w : CReal := if b < 0 then u - v else u + v
    w * w = CReal.ofRat a + CReal.ofRat b * cSqrt (CReal.ofRat d) := by
  intro u v w
  have hapc : 0 ≤ (a + c) / 2 := by
    rw [r_div_two]
    exact Rat.mul_nonneg (Rat.add_nonneg (Rat.le_of_lt ha) hc) (Rat.le_of_lt r_half_pos)
  have hu2 : u * u = CReal.ofRat ((a + c) / 2) :=
    cSqrt_mul_self ((CReal.ofRat_le_iff 0 _).mpr hapc)
  have hv2 : v * v = CReal.ofRat ((a - c) / 2) :=
    cSqrt_mul_self ((CReal.ofRat_le_iff 0 _).mpr hamc)
  have hsum : u * u + v * v = CReal.ofRat a := by
    rw [hu2, hv2, ← CReal.ofRat_add, r_div_two (a + c), r_div_two (a - c), ← Rat.add_mul,
      Rat.sub_eq_add_neg a c, show a + c + (a + -c) = (a + a) + (c + -c) by ac_rfl,
      Rat.add_neg_cancel, Rat.add_zero, ← r_two_mul, Rat.mul_comm 2 a, Rat.mul_assoc,
      r_two_mul_half, Rat.mul_one]
  have h4eq : (4 : Rat) = 2 * 2 := by rw [r_two_mul, r_nadd 2 2 4 rfl]
  have huv_sq : (CReal.ofRat 2 * (u * v)) * (CReal.ofRat 2 * (u * v)) =
      (CReal.ofRat b * cSqrt (CReal.ofRat d)) * (CReal.ofRat b * cSqrt (CReal.ofRat d)) := by
    have h4 : (CReal.ofRat 2 * (u * v)) * (CReal.ofRat 2 * (u * v)) =
        CReal.ofRat 4 * ((u * u) * (v * v)) := by
      rw [show CReal.ofRat 4 = CReal.ofRat 2 * CReal.ofRat 2 by rw [← CReal.ofRat_mul, h4eq]]
      ac_rfl
    rw [h4, hu2, hv2, ← CReal.ofRat_mul, ← CReal.ofRat_mul]
    have hsd : cSqrt (CReal.ofRat d) * cSqrt (CReal.ofRat d) = CReal.ofRat d :=
      cSqrt_mul_self ((CReal.ofRat_le_iff 0 _).mpr (Rat.le_of_lt hd))
    have hR : (CReal.ofRat b * cSqrt (CReal.ofRat d)) * (CReal.ofRat b * cSqrt (CReal.ofRat d)) =
        CReal.ofRat (b * b * d) := by
      rw [show (CReal.ofRat b * cSqrt (CReal.ofRat d)) * (CReal.ofRat b * cSqrt (CReal.ofRat d)) =
          (CReal.ofRat b * CReal.ofRat b) * (cSqrt (CReal.ofRat d) * cSqrt (CReal.ofRat d)) by
            ac_rfl,
        hsd, ← CReal.ofRat_mul, ← CReal.ofRat_mul]
    rw [hR]; congr 1
    rw [r_div_two (a + c), r_div_two (a - c),
      show 4 * ((a + c) * (1 / 2) * ((a - c) * (1 / 2))) =
        (2 * (1 / 2)) * (2 * (1 / 2)) * ((a + c) * (a - c)) by rw [h4eq]; ac_rfl,
      r_two_mul_half, Rat.one_mul, Rat.one_mul, Rat.add_mul,
      Rat.sub_eq_add_neg a c, Rat.mul_add, Rat.mul_add, Rat.mul_neg, Rat.mul_neg,
      show a * a + -(a * c) + (c * a + -(c * c)) = a * a + -(c * c) + (c * a + -(c * a)) by
        rw [Rat.mul_comm a c]; ac_rfl,
      Rat.add_neg_cancel, Rat.add_zero, hnorm, Rat.sub_eq_add_neg, Rat.neg_add, Rat.neg_neg,
      show a * a + (-(a * a) + d * (b * b)) = d * (b * b) + (a * a + -(a * a)) by ac_rfl,
      Rat.add_neg_cancel, Rat.add_zero, Rat.mul_comm]
  have huv_nn : 0 ≤ CReal.ofRat 2 * (u * v) :=
    CReal.mul_nonneg ((CReal.ofRat_le_iff 0 2).mpr (by decide))
      (CReal.mul_nonneg (cSqrt_nonneg _) (cSqrt_nonneg _))
  by_cases hb : b < 0
  · simp only [w, hb, ↓reduceIte]
    have hnb : 0 ≤ -(CReal.ofRat b * cSqrt (CReal.ofRat d)) := by
      have hb0 : 0 ≤ CReal.ofRat (-b) := (CReal.ofRat_le_iff 0 _).mpr
        (Rat.le_of_lt (Rat.neg_zero ▸ Rat.neg_lt_neg hb))
      have h1 := CReal.mul_nonneg hb0 (cSqrt_nonneg (CReal.ofRat d))
      rwa [CReal.ofRat_neg, CReal.neg_mul] at h1
    have h2uv : CReal.ofRat 2 * (u * v) = -(CReal.ofRat b * cSqrt (CReal.ofRat d)) :=
      CReal.eq_of_sq_eq huv_nn hnb (by rw [huv_sq, cr_neg_mul_neg])
    have hexp : (u - v) * (u - v) = (u * u + v * v) - CReal.ofRat 2 * (u * v) := by
      rw [cr_sub_mul, cr_mul_sub, cr_mul_sub, cr_two_mul, CReal.sub_eq_add_neg,
        CReal.sub_eq_add_neg, CReal.sub_eq_add_neg, CReal.sub_eq_add_neg, CReal.neg_add,
        CReal.neg_neg, CReal.neg_add, CReal.mul_comm v u]
      ac_rfl
    rw [hexp, hsum, h2uv, CReal.sub_eq_add_neg, CReal.neg_neg]
  · simp only [w, hb, ↓reduceIte]
    have hpb : 0 ≤ CReal.ofRat b * cSqrt (CReal.ofRat d) :=
      CReal.mul_nonneg ((CReal.ofRat_le_iff 0 _).mpr (Rat.not_lt.mp hb)) (cSqrt_nonneg _)
    have h2uv : CReal.ofRat 2 * (u * v) = CReal.ofRat b * cSqrt (CReal.ofRat d) :=
      CReal.eq_of_sq_eq huv_nn hpb huv_sq
    have hexp : (u + v) * (u + v) = (u * u + v * v) + CReal.ofRat 2 * (u * v) := by
      rw [CReal.add_mul, CReal.mul_add, CReal.mul_add, cr_two_mul, CReal.mul_comm v u]; ac_rfl
    rw [hexp, hsum, h2uv]

/-! ## 6. Parametric Transcendental Identities (`CaTransLaws`) -/

/-- Minimal textbook real-analysis identities over `Ref/Real.lean`'s opaque transcendental defs
(`0` `sorry`, `<= std3`; matching `AcbMath.RealTransLaws` & `QqbarAuxMath.QqbarTrigLaws`). -/
structure CaTransLaws : Prop where
  cPi_gt_three : CReal.ofRat 3 < cPi
  cExp_zero : cExp 0 = 1
  cExp_pos : ∀ x : CReal, (0 : CReal) < cExp x
  cExp_add : ∀ x y : CReal, cExp (x + y) = cExp x * cExp y
  cSin_zero : cSin 0 = 0
  cCos_zero : cCos 0 = 1
  cSin_neg : ∀ x : CReal, cSin (-x) = -cSin x
  cCos_neg : ∀ x : CReal, cCos (-x) = cCos x
  cSin_cCos_add : ∀ x y : CReal,
    cSin (x + y) = cSin x * cCos y + cCos x * cSin y ∧
    cCos (x + y) = cCos x * cCos y - cSin x * cSin y
  cSin_cCos_half_pi : cSin (CReal.ofRat (1 / 2) * cPi) = 1 ∧ cCos (CReal.ofRat (1 / 2) * cPi) = 0
  cSin_pos_of_pos_lt_pi : ∀ θ : CReal, (0 : CReal) < θ → θ < cPi → (0 : CReal) < cSin θ
  cLog_cExp : ∀ x : CReal, cLog (cExp x) = x
  cExp_cLog : ∀ x : CReal, (0 : CReal) < x → cExp (cLog x) = x
  cLog_two : cLog (CReal.ofRat 2) = cLog2
  cAtan_zero : cAtan 0 = 0
  cAtan_neg : ∀ x : CReal, cAtan (-x) = -cAtan x
  cAtan_lt_half_pi : ∀ x : CReal, cAtan x < CReal.ofRat (1 / 2) * cPi
  cSin_cCos_cAtan : ∀ x : CReal,
    cSin (cAtan x) = x / cSqrt (1 + x * x) ∧ cCos (cAtan x) = 1 / cSqrt (1 + x * x)

theorem CaTransLaws.cPi_pos (hT : CaTransLaws) : (0 : CReal) < cPi :=
  cr_lt_trans ((cReal_ofRat_lt_iff 0 3).mpr (by decide)) hT.cPi_gt_three

theorem CaTransLaws.cSin_sq_add_cCos_sq (hT : CaTransLaws) (x : CReal) :
    cSin x * cSin x + cCos x * cCos x = 1 := by
  have h := (hT.cSin_cCos_add x (-x)).2
  rw [CReal.add_neg_cancel, hT.cCos_zero, hT.cCos_neg, hT.cSin_neg, CReal.mul_neg,
    CReal.sub_eq_add_neg, CReal.neg_neg, CReal.add_comm] at h
  exact h.symm

private theorem CaTransLaws.cSin_zero_of_cos_double_eq_one (hT : CaTransLaws) {x : CReal}
    (h : cCos (x + x) = 1) : cSin x = 0 := by
  have hdbl := (hT.cSin_cCos_add x x).2; rw [h] at hdbl
  have hsq1 := hT.cSin_sq_add_cCos_sq x
  have hdiff : (cSin x * cSin x + cCos x * cCos x) - (cCos x * cCos x - cSin x * cSin x) = 0 := by
    rw [hsq1, ← hdbl, CReal.sub_self]
  rw [CReal.sub_eq_add_neg, cr_neg_sub, CReal.sub_eq_add_neg,
    show cSin x * cSin x + cCos x * cCos x + (cSin x * cSin x + -(cCos x * cCos x)) =
      (cSin x * cSin x + cSin x * cSin x) + (cCos x * cCos x + -(cCos x * cCos x)) by ac_rfl,
    CReal.add_neg_cancel, CReal.add_zero, ← cr_two_mul] at hdiff
  exact cr_sq_eq_zero ((CReal.mul_eq_zero_iff.mp hdiff).resolve_left fun h2 =>
    r_two_ne ((CReal.ofRat_inj (p := 2) (q := 0)).mp h2))

theorem CaTransLaws.cSin_cCos_pi (hT : CaTransLaws) : cSin cPi = 0 ∧ cCos cPi = -1 := by
  have h := hT.cSin_cCos_add (CReal.ofRat (1 / 2) * cPi) (CReal.ofRat (1 / 2) * cPi)
  simp only [cr_half_add_half, hT.cSin_cCos_half_pi.1, hT.cSin_cCos_half_pi.2, CReal.mul_zero,
    CReal.zero_mul, CReal.add_zero, CReal.one_mul, cr_zero_sub] at h
  exact h

theorem CaTransLaws.cSin_cCos_two_pi (hT : CaTransLaws) :
    cSin (CReal.ofRat 2 * cPi) = 0 ∧ cCos (CReal.ofRat 2 * cPi) = 1 := by
  have h := hT.cSin_cCos_add cPi cPi; have hp := hT.cSin_cCos_pi
  simp only [← cr_two_mul, hp.1, hp.2, CReal.mul_zero, CReal.zero_mul,
    cr_neg_mul_neg, CReal.one_mul, CReal.sub_zero] at h
  exact h

theorem CaTransLaws.caComplexExp_zero (hT : CaTransLaws) : caComplexExp (0, 0) = (1, 0) := by
  unfold caComplexExp; dsimp only
  rw [hT.cExp_zero, hT.cCos_zero, hT.cSin_zero, CReal.mul_one, CReal.mul_zero]

theorem CaTransLaws.caComplexExp_add (hT : CaTransLaws) (z w : CComplex) :
    caComplexExp (CComplex.cAdd z w) = CComplex.cMul (caComplexExp z) (caComplexExp w) := by
  unfold caComplexExp CComplex.cAdd CComplex.cMul; dsimp only
  have ha := hT.cSin_cCos_add z.2 w.2
  rw [hT.cExp_add, ha.1, ha.2]
  apply CComplex.ext <;> dsimp only
  · rw [cr_mul_sub]
    rw [show cExp z.1 * cExp w.1 * (cCos z.2 * cCos w.2) =
          (cExp z.1 * cCos z.2) * (cExp w.1 * cCos w.2) by ac_rfl,
        show cExp z.1 * cExp w.1 * (cSin z.2 * cSin w.2) =
          (cExp z.1 * cSin z.2) * (cExp w.1 * cSin w.2) by ac_rfl]
  · rw [CReal.mul_add]
    rw [show cExp z.1 * cExp w.1 * (cSin z.2 * cCos w.2) =
          (cExp z.1 * cSin z.2) * (cExp w.1 * cCos w.2) by ac_rfl,
        show cExp z.1 * cExp w.1 * (cCos z.2 * cSin w.2) =
          (cExp z.1 * cCos z.2) * (cExp w.1 * cSin w.2) by ac_rfl, CReal.add_comm]

theorem CaTransLaws.caComplexExp_ne_zero (hT : CaTransLaws) (z : CComplex) :
    caComplexExp z ≠ (0, 0) := by
  intro h0
  have hexp : cExp z.1 ≠ 0 := (hT.cExp_pos z.1).2.symm
  have hcos : cCos z.2 = 0 := (CReal.mul_eq_zero_iff.mp (congrArg Prod.fst h0)).resolve_left hexp
  have hsin : cSin z.2 = 0 := (CReal.mul_eq_zero_iff.mp (congrArg Prod.snd h0)).resolve_left hexp
  have h1 := hT.cSin_sq_add_cCos_sq z.2
  rw [hsin, hcos, CReal.mul_zero, CReal.add_zero] at h1
  exact CReal.one_ne_zero h1.symm

theorem CaTransLaws.caComplexExp_neg (hT : CaTransLaws) (z : CComplex) :
    caComplexExp (CComplex.cNeg z) = caComplexInv (caComplexExp z) := by
  have hne := hT.caComplexExp_ne_zero z
  have hm := hT.caComplexExp_add z (CComplex.cNeg z)
  rw [CComplex.cAdd_cNeg] at hm; change caComplexExp (0, 0) = _ at hm
  rw [hT.caComplexExp_zero] at hm
  have h := CComplex.cMul_assoc (caComplexInv (caComplexExp z)) (caComplexExp z)
    (caComplexExp (CComplex.cNeg z))
  rw [cComplex_cInv_mul_self hne, one_cMul_pair, ← hm, cMul_one_pair] at h; exact h

theorem CaTransLaws.caComplexExp_mul_nat (hT : CaTransLaws) (z : CComplex) (n : Nat) :
    caComplexExp (CComplex.cMul (CReal.ofRat (n : Rat), 0) z) =
      caComplexPow (caComplexExp z) n := by
  induction n with
  | zero =>
    simp only [caComplexPow, Rat.natCast_ofNat, CReal.ofRat_zero, zero_cMul_pair]
    exact hT.caComplexExp_zero
  | succ k ih =>
    simp only [caComplexPow, ← ih]
    have hadd : CComplex.cMul (CReal.ofRat ((k + 1 : Nat) : Rat), 0) z =
        CComplex.cAdd (CComplex.cMul (CReal.ofRat (k : Rat), 0) z) z := by
      apply CComplex.ext <;> dsimp only [CComplex.cMul, CComplex.cAdd] <;>
        simp only [Rat.natCast_add, show ((1 : Nat) : Rat) = 1 from rfl, CReal.ofRat_add,
          CReal.ofRat_one, CReal.add_mul, CReal.one_mul, CReal.zero_mul, CReal.sub_zero,
          CReal.add_zero]
    rw [hadd, hT.caComplexExp_add]

theorem CaTransLaws.caComplexExp_mul_int (hT : CaTransLaws) (z : CComplex) (m : Int) :
    caComplexExp (CComplex.cMul (CReal.ofRat (m : Rat), 0) z) =
      caComplexZPow (caComplexExp z) m := by
  by_cases hm : 0 ≤ m
  · rw [← Int.toNat_of_nonneg hm, caComplexZPow_nat, Rat.intCast_natCast]
    exact hT.caComplexExp_mul_nat z m.toNat
  · rw [i_eq_neg_toNat hm, caComplexZPow_neg (hT.caComplexExp_ne_zero z), caComplexZPow_nat,
      Rat.intCast_neg, Rat.intCast_natCast, CReal.ofRat_neg]
    have hneg : CComplex.cMul (-CReal.ofRat (((-m).toNat : Nat) : Rat), 0) z =
        CComplex.cNeg (CComplex.cMul (CReal.ofRat (((-m).toNat : Nat) : Rat), 0) z) := by
      apply CComplex.ext <;> dsimp only [CComplex.cMul, CComplex.cNeg] <;>
        simp only [CReal.zero_mul, CReal.sub_zero, CReal.add_zero, CReal.neg_mul]
    rw [hneg, hT.caComplexExp_neg, hT.caComplexExp_mul_nat]

theorem CaTransLaws.caComplexCos_eq_exp (hT : CaTransLaws) (z : CComplex) :
    caComplexCos z =
      caComplexDiv
        (CComplex.cAdd (caComplexExp (-z.2, z.1)) (caComplexInv (caComplexExp (-z.2, z.1))))
        (CReal.ofRat 2, 0) := by
  rw [← hT.caComplexExp_neg, eq_comm, cComplex_cDiv_eq_iff cc_two_ne_zero]
  unfold caComplexCos caComplexExp CComplex.cNeg CComplex.cAdd CComplex.cMul; dsimp only
  rw [hT.cCos_neg, hT.cSin_neg, CReal.neg_neg]
  apply CComplex.ext <;> dsimp only
  · rw [CReal.mul_zero, CReal.sub_zero, CReal.mul_assoc, cr_half_two_cancel, CReal.mul_add]; ac_rfl
  · rw [CReal.mul_zero, CReal.zero_add, CReal.neg_mul, CReal.mul_assoc, cr_half_two_cancel,
      cr_mul_sub, cr_neg_sub, CReal.sub_eq_add_neg, CReal.mul_neg, CReal.mul_comm (cSin z.1),
      CReal.mul_comm (cSin z.1)]

theorem CaTransLaws.caComplexSin_eq_exp (hT : CaTransLaws) (z : CComplex) :
    caComplexSin z =
      caComplexDiv
        (CComplex.cSub (caComplexExp (-z.2, z.1)) (caComplexInv (caComplexExp (-z.2, z.1))))
        (0, CReal.ofRat 2) := by
  rw [← hT.caComplexExp_neg, eq_comm, cComplex_cDiv_eq_iff cc_two_i_ne_zero]
  unfold caComplexSin caComplexExp CComplex.cNeg CComplex.cSub CComplex.cMul; dsimp only
  rw [hT.cCos_neg, hT.cSin_neg, CReal.neg_neg]
  apply CComplex.ext <;> dsimp only
  · rw [CReal.mul_zero, cr_zero_sub, CReal.mul_assoc, cr_half_two_cancel, cr_mul_sub, cr_neg_sub,
      CReal.mul_comm (cCos z.1), CReal.mul_comm (cCos z.1)]
  · rw [CReal.mul_zero, CReal.add_zero, CReal.mul_neg, CReal.sub_eq_add_neg, CReal.neg_neg,
      CReal.mul_assoc, cr_half_two_cancel, CReal.mul_add]; ac_rfl

theorem CaTransLaws.caComplexExp_log (hT : CaTransLaws) {z : CComplex} (hz : z ≠ (0, 0)) :
    caComplexExp (caComplexLog z) = z := by
  unfold caComplexLog caComplexExp; dsimp only
  have hnsq_pos : (0 : CReal) < z.1 * z.1 + z.2 * z.2 :=
    ⟨CReal.add_nonneg (CReal.sq_nonneg z.1) (CReal.sq_nonneg z.2),
      fun h0 => let ⟨h1, h2⟩ := cr_add_sq_eq_zero h0.symm; hz (CComplex.ext h1 h2)⟩
  have hr_pos : (0 : CReal) < caComplexAbs z := by
    unfold caComplexAbs; refine ⟨cSqrt_nonneg _, fun h0 => ?_⟩
    have hsq := cSqrt_mul_self hnsq_pos.1; rw [← h0, CReal.zero_mul] at hsq
    exact hnsq_pos.2 hsq
  have hr_sq : caComplexAbs z * caComplexAbs z = z.1 * z.1 + z.2 * z.2 := cSqrt_mul_self hnsq_pos.1
  have hrne : caComplexAbs z ≠ 0 := hr_pos.2.symm
  rw [hT.cExp_cLog _ hr_pos]
  have hrad_aux : ∀ {s : CReal}, (0 : CReal) < s → s * s = z.1 * z.1 →
      s⁻¹ * s⁻¹ = z.1⁻¹ * z.1⁻¹ →
      cSqrt (1 + (z.2 / z.1) * (z.2 / z.1)) = caComplexAbs z / s := fun {s} hs hss hinv => by
    have hnn1 : 0 ≤ 1 + (z.2 / z.1) * (z.2 / z.1) :=
      CReal.add_nonneg CReal.zero_lt_one.1 (CReal.sq_nonneg _)
    have hnn2 : 0 ≤ caComplexAbs z / s := by
      rw [CReal.div_eq_mul_inv]; exact CReal.mul_nonneg hr_pos.1 (cr_inv_pos hs).1
    apply CReal.eq_of_sq_eq (cSqrt_nonneg _) hnn2; rw [cSqrt_mul_self hnn1]
    rw [CReal.div_eq_mul_inv, CReal.div_eq_mul_inv,
      show (caComplexAbs z * s⁻¹) * (caComplexAbs z * s⁻¹) =
        (caComplexAbs z * caComplexAbs z) * (s⁻¹ * s⁻¹) by ac_rfl,
      hr_sq, CReal.add_mul, ← hss,
      show s * s * (s⁻¹ * s⁻¹) = (s * s⁻¹) * (s * s⁻¹) by ac_rfl,
      CReal.mul_inv_cancel hs.2.symm, CReal.one_mul, hinv]
    congr 1; ac_rfl
  have hcos_aux : ∀ {s : CReal}, (0 : CReal) < s →
      caComplexAbs z * (1 / (caComplexAbs z / s)) = s := fun {s} hs => by
    rw [CReal.div_eq_mul_inv, CReal.div_eq_mul_inv, cr_inv_mul_inv hrne hs.2.symm, CReal.one_mul,
      show caComplexAbs z * (s * (caComplexAbs z)⁻¹) =
        s * (caComplexAbs z * (caComplexAbs z)⁻¹) by ac_rfl,
      CReal.mul_inv_cancel hrne, CReal.mul_one]
  have hsin_aux : ∀ {s : CReal}, (0 : CReal) < s →
      caComplexAbs z * ((z.2 / z.1) / (caComplexAbs z / s)) = z.2 * (s * z.1⁻¹) := fun {s} hs => by
    rw [CReal.div_eq_mul_inv, CReal.div_eq_mul_inv, CReal.div_eq_mul_inv,
      cr_inv_mul_inv hrne hs.2.symm,
      show caComplexAbs z * (z.2 * z.1⁻¹ * (s * (caComplexAbs z)⁻¹)) =
        z.2 * (s * z.1⁻¹) * (caComplexAbs z * (caComplexAbs z)⁻¹) by ac_rfl,
      CReal.mul_inv_cancel hrne, CReal.mul_one]
  unfold caComplexArg
  by_cases hxp : (0 : CReal) < z.1
  · simp only [hxp, ↓reduceIte]
    have hsc := hT.cSin_cCos_cAtan (z.2 / z.1)
    rw [hsc.1, hsc.2, hrad_aux hxp rfl rfl]
    apply CComplex.ext <;> dsimp only
    · exact hcos_aux hxp
    · rw [hsin_aux hxp, CReal.mul_inv_cancel hxp.2.symm, CReal.mul_one]
  · by_cases hxn : z.1 < 0
    · simp only [hxp, hxn, ↓reduceIte]
      have hnxp : (0 : CReal) < -z.1 := cr_neg_pos hxn
      have hrad := hrad_aux hnxp (cr_neg_mul_neg z.1 z.1)
        (by rw [cr_inv_neg hxn.2, cr_neg_mul_neg])
      have hsc := hT.cSin_cCos_cAtan (z.2 / z.1); have hpi := hT.cSin_cCos_pi
      have hre_neg : caComplexAbs z * (1 / (caComplexAbs z / -z.1) * -1) = z.1 := by
        rw [← CReal.mul_assoc, hcos_aux hnxp, CReal.mul_neg, CReal.mul_one, CReal.neg_neg]
      have him_neg : caComplexAbs z * ((z.2 / z.1) / (caComplexAbs z / -z.1) * -1) = z.2 := by
        rw [← CReal.mul_assoc, hsin_aux hnxp, CReal.neg_mul, CReal.mul_inv_cancel hxn.2,
          CReal.mul_neg, CReal.mul_neg, CReal.mul_one, CReal.mul_one, CReal.neg_neg]
      by_cases hy : 0 ≤ z.2
      · simp only [hy, ↓reduceIte]
        have ha := hT.cSin_cCos_add (cAtan (z.2 / z.1)) cPi
        simp only [ha.1, ha.2, hpi.1, hpi.2, hsc.1, hsc.2, hrad, CReal.mul_zero, CReal.sub_zero,
          CReal.add_zero]
        exact CComplex.ext hre_neg him_neg
      · simp only [hy, ↓reduceIte]
        have ha := hT.cSin_cCos_add (cAtan (z.2 / z.1)) (-cPi)
        rw [CReal.sub_eq_add_neg]
        simp only [ha.1, ha.2, hT.cSin_neg, hT.cCos_neg, hpi.1, hpi.2, hsc.1, hsc.2, hrad,
          CReal.neg_zero, CReal.mul_zero, CReal.sub_zero, CReal.add_zero]
        exact CComplex.ext hre_neg him_neg
    · have hx0 : z.1 = 0 := by
        rcases CReal.le_total 0 z.1 with h1 | h2
        · exact Classical.byContradiction fun hne => hxp ⟨h1, fun heq => hne heq.symm⟩
        · exact Classical.byContradiction fun hne => hxn ⟨h2, hne⟩
      simp only [hxp, hxn, ↓reduceIte]
      by_cases hyp : (0 : CReal) < z.2
      · simp only [hyp, ↓reduceIte, hT.cSin_cCos_half_pi.1, hT.cSin_cCos_half_pi.2]
        have hr : caComplexAbs z = z.2 :=
          CReal.eq_of_sq_eq hr_pos.1 hyp.1 (by rw [hr_sq, hx0, CReal.zero_mul, CReal.zero_add])
        exact CComplex.ext (by change caComplexAbs z * 0 = z.1; rw [CReal.mul_zero, hx0])
          (by change caComplexAbs z * 1 = z.2; rw [hr, CReal.mul_one])
      · have hyn : z.2 < 0 := by
          rcases CReal.le_total 0 z.2 with h1 | h2
          · by_cases hy0 : z.2 = 0
            · exact absurd (CComplex.ext hx0 hy0) hz
            · exact absurd ⟨h1, fun heq => hy0 heq.symm⟩ hyp
          · exact ⟨h2, fun hy0 => hz (CComplex.ext hx0 hy0)⟩
        simp only [hyp, hyn, ↓reduceIte, hT.cCos_neg, hT.cSin_neg,
          hT.cSin_cCos_half_pi.1, hT.cSin_cCos_half_pi.2]
        have hr : caComplexAbs z = -z.2 := CReal.eq_of_sq_eq hr_pos.1 (cr_neg_nonneg hyn.1)
          (by rw [hr_sq, hx0, CReal.zero_mul, CReal.zero_add, cr_neg_mul_neg])
        exact CComplex.ext (by change caComplexAbs z * 0 = z.1; rw [CReal.mul_zero, hx0])
          (by change caComplexAbs z * -1 = z.2
              rw [hr, CReal.mul_neg, CReal.mul_one, CReal.neg_neg])

theorem CaTransLaws.cLog_mul_pos (hT : CaTransLaws) {a b : CReal}
    (ha : (0 : CReal) < a) (hb : (0 : CReal) < b) :
    cLog (a * b) = cLog a + cLog b := by
  have h1 : cExp (cLog (a * b)) = cExp (cLog a + cLog b) := by
    rw [hT.cExp_cLog _ (cReal_mul_pos ha hb), hT.cExp_add, hT.cExp_cLog _ ha, hT.cExp_cLog _ hb]
  have h2 := congrArg cLog h1; rwa [hT.cLog_cExp, hT.cLog_cExp] at h2

theorem CaTransLaws.caComplexLog_real_pos (hT : CaTransLaws) {a : CReal} (ha : (0 : CReal) < a) :
    caComplexLog (a, 0) = (cLog a, 0) := by
  unfold caComplexLog caComplexAbs caComplexArg; dsimp only
  simp only [ha, ↓reduceIte]
  rw [show (0 : CReal) / a = 0 by rw [CReal.div_eq_mul_inv, CReal.zero_mul], hT.cAtan_zero,
    CReal.zero_mul, CReal.add_zero]
  rw [CReal.eq_of_sq_eq (cSqrt_nonneg _) ha.1 (cSqrt_mul_self (CReal.sq_nonneg a))]

theorem CaTransLaws.caComplexLog_real_neg (hT : CaTransLaws) {a : CReal} (ha : a < 0) :
    caComplexLog (a, 0) = (cLog (-a), cPi) := by
  unfold caComplexLog caComplexAbs caComplexArg; dsimp only
  have hnp : ¬ (0 : CReal) < a := fun h => cr_not_lt_of_le ha.1 h
  simp only [hnp, ha, CReal.le_refl 0, ↓reduceIte]
  rw [show (0 : CReal) / a = 0 by rw [CReal.div_eq_mul_inv, CReal.zero_mul], hT.cAtan_zero,
    CReal.zero_add, CReal.zero_mul, CReal.add_zero]
  rw [CReal.eq_of_sq_eq (cSqrt_nonneg _) (cr_neg_nonneg ha.1)
    (by rw [cSqrt_mul_self (CReal.sq_nonneg a), cr_neg_mul_neg])]

theorem CaTransLaws.caComplexLog_i (hT : CaTransLaws) :
    caComplexLog (0, 1) = (0, CReal.ofRat (1 / 2) * cPi) := by
  unfold caComplexLog caComplexAbs caComplexArg; dsimp only
  have h0 : ¬ (0 : CReal) < 0 := fun h => h.2 rfl
  simp only [h0, CReal.zero_lt_one, ↓reduceIte, CReal.zero_mul, CReal.one_mul, CReal.zero_add]
  rw [CReal.eq_of_sq_eq (cSqrt_nonneg _) CReal.zero_lt_one.1
    (by rw [cSqrt_mul_self CReal.zero_lt_one.1, CReal.one_mul]), ← hT.cExp_zero, hT.cLog_cExp]

theorem CaTransLaws.caComplexLog_neg_i (hT : CaTransLaws) :
    caComplexLog (0, -1) = (0, -(CReal.ofRat (1 / 2) * cPi)) := by
  unfold caComplexLog caComplexAbs caComplexArg; dsimp only
  have h0 : ¬ (0 : CReal) < 0 := fun h => h.2 rfl
  have hm1 : (-1 : CReal) < 0 := by
    have h1 := (cReal_ofRat_lt_iff (-1) 0).mpr (by decide)
    rwa [CReal.ofRat_neg, CReal.ofRat_one, CReal.ofRat_zero] at h1
  have hn1 : ¬ (0 : CReal) < (-1 : CReal) := fun h => cr_not_lt_of_le hm1.1 h
  simp only [h0, hn1, hm1, ↓reduceIte, CReal.zero_mul, CReal.zero_add, cr_neg_mul_neg,
    CReal.one_mul]
  rw [CReal.eq_of_sq_eq (cSqrt_nonneg _) CReal.zero_lt_one.1
    (by rw [cSqrt_mul_self CReal.zero_lt_one.1, CReal.one_mul]), ← hT.cExp_zero, hT.cLog_cExp]

/-- **Certified Log-Product Zero-Test Theorem (`caCheckLogLincomb_sound`):**
if `caComplexExp S = (1, 0)` and `|S.2| < 1` (`< 2π`), then `S = (0, 0)`!
Powers `ca_check_log_lincomb_zero_cand` (and all 6 `machin.c` `π` & `log 2` proofs)! -/
public theorem CaTransLaws.caCheckLogLincomb_sound (hT : CaTransLaws) {S : CComplex}
    (hexp : caComplexExp S = (1, 0))
    (him_lo : -(1 : CReal) < S.2) (him_hi : S.2 < 1) :
    S = (0, 0) := by
  have h1 : cExp S.1 * cCos S.2 = 1 := congrArg Prod.fst hexp
  have hsin0 : cSin S.2 = 0 :=
    (CReal.mul_eq_zero_iff.mp (congrArg Prod.snd hexp)).resolve_left (hT.cExp_pos S.1).2.symm
  have h1_lt_pi : (1 : CReal) < cPi :=
    cr_lt_trans ((cReal_ofRat_lt_iff 1 3).mpr (by decide)) hT.cPi_gt_three
  have hy0 : S.2 = 0 := by
    apply Classical.byContradiction; intro hne
    have hlt_pi : S.2 < cPi := cr_lt_trans him_hi h1_lt_pi
    have hgt_npi : -cPi < S.2 := cr_lt_trans (cr_neg_lt_neg h1_lt_pi) him_lo
    rcases CReal.le_total 0 S.2 with hge | hle
    · exact (hT.cSin_pos_of_pos_lt_pi S.2 ⟨hge, fun h => hne h.symm⟩ hlt_pi).2 hsin0.symm
    · have hpos : (0 : CReal) < -S.2 := cr_neg_pos ⟨hle, hne⟩
      have hlt : -S.2 < cPi := by have h := cr_neg_lt_neg hgt_npi; rwa [CReal.neg_neg] at h
      have hs := hT.cSin_pos_of_pos_lt_pi (-S.2) hpos hlt
      rw [hT.cSin_neg, hsin0, CReal.neg_zero] at hs; exact hs.2 rfl
  rw [hy0, hT.cCos_zero, CReal.mul_one] at h1
  have hx0 : S.1 = 0 := by
    have h := congrArg cLog h1; rwa [hT.cLog_cExp, ← hT.cExp_zero, hT.cLog_cExp] at h
  exact CComplex.ext hx0 hy0

/-- `caComplexExp (0, cPi * k) = ((-1)^k, 0)` (in fact `(1, 0)` if even, `(-1, 0)` if odd),
regardless of sign `±i` (`e^2 = -1`)! -/
public theorem CaTransLaws.caComplexExp_pm_i_pi_int (hT : CaTransLaws) {e : CComplex}
    (he : e = (0, 1) ∨ e = (0, -1)) (k : Int) :
    caComplexExp (CComplex.cMul (CReal.ofRat (k : Rat), 0) (CComplex.cMul e (cPi, 0))) =
      if k % 2 = 0 then (1, 0) else (-1, 0) := by
  have hbase : caComplexExp (CComplex.cMul e (cPi, 0)) = (-1, 0) := by
    rcases he with rfl | rfl
    · unfold caComplexExp CComplex.cMul; dsimp only
      simp only [CReal.zero_mul, CReal.mul_zero, CReal.sub_zero, CReal.zero_add, CReal.one_mul,
        hT.cExp_zero, hT.cSin_cCos_pi.1, hT.cSin_cCos_pi.2]
    · unfold caComplexExp CComplex.cMul; dsimp only
      simp only [CReal.zero_mul, CReal.mul_zero, CReal.sub_zero, CReal.zero_add, CReal.neg_mul,
        CReal.one_mul, hT.cExp_zero, hT.cCos_neg, hT.cSin_neg, hT.cSin_cCos_pi.1,
        hT.cSin_cCos_pi.2, CReal.neg_zero]
  rw [hT.caComplexExp_mul_int, hbase]
  have hmul_m1 : CComplex.cMul ((-1 : CReal), (0 : CReal)) ((-1 : CReal), (0 : CReal)) = (1, 0) :=
    CComplex.ext (by change (-1 : CReal) * (-1) - 0 * 0 = 1
                     rw [cr_neg_mul_neg, CReal.one_mul, CReal.mul_zero, CReal.sub_zero])
      (by change (-1 : CReal) * 0 + 0 * (-1) = 0
          rw [CReal.mul_zero, CReal.zero_mul, CReal.add_zero])
  have hnat : ∀ n : Nat, caComplexPow ((-1 : CReal), (0 : CReal)) n =
      if n % 2 = 0 then (1, 0) else (-1, 0) := fun n => by
    induction n with
    | zero => simp [caComplexPow]
    | succ t iht =>
      simp only [caComplexPow, iht]
      match hmod : t % 2 with
      | 0 =>
        have hodd : (t + 1) % 2 ≠ 0 := by rw [Nat.add_mod, hmod]; decide
        simp only [hodd, ↓reduceIte, one_cMul_pair]
      | 1 =>
        have hev' : (t + 1) % 2 = 0 := by rw [Nat.add_mod, hmod]
        simp only [hev', Nat.one_ne_zero, ↓reduceIte, hmul_m1]
      | m + 2 =>
        have hlt := Nat.mod_lt t (by decide : 0 < 2); rw [hmod] at hlt
        exact absurd hlt (Nat.not_lt_of_le (Nat.le_add_left 2 m))
  have hinv_1 : caComplexInv ((1 : CReal), (0 : CReal)) = (1, 0) := by
    have h1 : ((1 : CReal), (0 : CReal)) ≠ (0, 0) := CComplex.zero_ne_one.symm
    have h := cComplex_mul_cInv_self h1; rwa [one_cMul_pair] at h
  have hinv_neg1 : caComplexInv ((-1 : CReal), (0 : CReal)) = (-1, 0) := by
    have hne : ((-1 : CReal), (0 : CReal)) ≠ (0, 0) := fun h => CReal.one_ne_zero (by
      have h1 := congrArg Neg.neg (congrArg Prod.fst h); rwa [CReal.neg_neg, CReal.neg_zero] at h1)
    have h := CComplex.cMul_assoc ((-1 : CReal), 0) ((-1 : CReal), 0)
      (caComplexInv ((-1 : CReal), 0))
    rw [hmul_m1, one_cMul_pair, cComplex_mul_cInv_self hne, cMul_one_pair] at h; exact h
  unfold caComplexZPow
  by_cases hk : 0 ≤ k
  · simp only [hk, ↓reduceIte, hnat, i_toNat_mod2 hk]
  · simp only [hk, ↓reduceIte, hnat]
    have hiff := i_neg_toNat_mod2 hk
    by_cases hev : (-k).toNat % 2 = 0
    · simp only [hev, hiff.mp hev, ↓reduceIte, hinv_1]
    · have hk2 : k % 2 ≠ 0 := fun h => hev (hiff.mpr h)
      simp only [hev, hk2, ↓reduceIte, hinv_neg1]

/-- Exact `atan(z) = log((1 + iz) / (1 - iz)) / (2i)` matching `ca_atan`. -/
public theorem caComplexAtan_eq_div_two_i (z : CComplex) :
    caComplexAtan z =
      caComplexDiv
        (caComplexLog (caComplexDiv (CComplex.cAdd (1, 0) (CComplex.cMul (0, 1) z))
                                    (CComplex.cSub (1, 0) (CComplex.cMul (0, 1) z))))
        (0, CReal.ofRat 2) := by
  rw [eq_comm, cComplex_cDiv_eq_iff cc_two_i_ne_zero]
  have hiz : CComplex.cMul (0, 1) z = (-z.2, z.1) := CComplex.ext
    (by change 0 * z.1 - 1 * z.2 = -z.2; rw [CReal.zero_mul, CReal.one_mul, cr_zero_sub])
    (by change 0 * z.2 + 1 * z.1 = z.1; rw [CReal.zero_mul, CReal.one_mul, CReal.zero_add])
  rw [hiz]; unfold caComplexAtan; dsimp only
  let lg := caComplexLog (caComplexDiv (CComplex.cAdd (1, 0) (-z.2, z.1))
    (CComplex.cSub (1, 0) (-z.2, z.1)))
  change lg = CComplex.cMul (CReal.ofRat (1 / 2) * lg.2, -(CReal.ofRat (1 / 2) * lg.1))
    (0, CReal.ofRat 2)
  apply CComplex.ext <;> dsimp only [CComplex.cMul]
  · rw [CReal.mul_zero, CReal.neg_mul, cr_zero_sub, CReal.neg_neg, cr_half_two_cancel]
  · rw [CReal.mul_zero, CReal.add_zero, cr_half_two_cancel]

/-- Exact `atanh(z) = log((1 + z) / (1 - z)) / 2` matching `ca_atanh`. -/
public theorem caComplexAtanh_eq_div_two (z : CComplex) :
    caComplexAtanh z =
      caComplexDiv
        (caComplexLog (caComplexDiv (CComplex.cAdd (1, 0) z) (CComplex.cSub (1, 0) z)))
        (CReal.ofRat 2, 0) := by
  rw [eq_comm, cComplex_cDiv_eq_iff cc_two_ne_zero]
  unfold caComplexAtanh; dsimp only
  let lg := caComplexLog (caComplexDiv (CComplex.cAdd (1, 0) z) (CComplex.cSub (1, 0) z))
  change lg = CComplex.cMul (CReal.ofRat (1 / 2) * lg.1, CReal.ofRat (1 / 2) * lg.2)
    (CReal.ofRat 2, 0)
  apply CComplex.ext <;> dsimp only [CComplex.cMul]
  · rw [CReal.mul_zero, CReal.sub_zero, cr_half_two_cancel]
  · rw [CReal.mul_zero, CReal.zero_add, cr_half_two_cancel]

/-- `caComplexLog (caComplexExp y)` differs from `y` by `(0, 2π k)` for some `k : Int`! -/
public theorem CaTransLaws.caComplexLog_exp_exists_int (hT : CaTransLaws) (y : CComplex) :
    ∃ k : Int, caComplexLog (caComplexExp y) =
      CComplex.cAdd y (0, CReal.ofRat (k : Rat) * (CReal.ofRat 2 * cPi)) := by
  have hre : (caComplexLog (caComplexExp y)).1 = y.1 := by
    unfold caComplexLog caComplexExp caComplexAbs; dsimp only
    have hsq : (cExp y.1 * cCos y.2) * (cExp y.1 * cCos y.2) +
        (cExp y.1 * cSin y.2) * (cExp y.1 * cSin y.2) = cExp y.1 * cExp y.1 := by
      have h1 := hT.cSin_sq_add_cCos_sq y.2
      rw [show (cExp y.1 * cCos y.2) * (cExp y.1 * cCos y.2) +
            (cExp y.1 * cSin y.2) * (cExp y.1 * cSin y.2) =
          (cExp y.1 * cExp y.1) * (cSin y.2 * cSin y.2 + cCos y.2 * cCos y.2) by
            rw [CReal.mul_add, CReal.add_comm]; congr 1 <;> ac_rfl,
        h1, CReal.mul_one]
    rw [hsq, CReal.eq_of_sq_eq (cSqrt_nonneg _) (hT.cExp_pos y.1).1
      (cSqrt_mul_self (CReal.sq_nonneg _)), hT.cLog_cExp]
  let twoPi := CReal.ofRat 2 * cPi
  have htp_pos : (0 : CReal) < twoPi :=
    cReal_mul_pos ((cReal_ofRat_lt_iff 0 2).mpr (by decide)) hT.cPi_pos
  let δ := (caComplexLog (caComplexExp y)).2 - y.2
  have hexp_eq : caComplexExp (caComplexLog (caComplexExp y)) = caComplexExp y :=
    hT.caComplexExp_log (hT.caComplexExp_ne_zero y)
  have hcos_eq : cCos (caComplexLog (caComplexExp y)).2 = cCos y.2 := by
    have h1 := congrArg Prod.fst hexp_eq
    change cExp (caComplexLog (caComplexExp y)).1 * cCos (caComplexLog (caComplexExp y)).2 =
      cExp y.1 * cCos y.2 at h1
    rw [hre] at h1; exact cr_mul_cancel_left (hT.cExp_pos y.1).2.symm h1
  have hsin_eq : cSin (caComplexLog (caComplexExp y)).2 = cSin y.2 := by
    have h2 := congrArg Prod.snd hexp_eq
    change cExp (caComplexLog (caComplexExp y)).1 * cSin (caComplexLog (caComplexExp y)).2 =
      cExp y.1 * cSin y.2 at h2
    rw [hre] at h2; exact cr_mul_cancel_left (hT.cExp_pos y.1).2.symm h2
  have hδ_sc : cSin δ = 0 ∧ cCos δ = 1 := by
    have ha := hT.cSin_cCos_add (caComplexLog (caComplexExp y)).2 (-y.2)
    rw [← CReal.sub_eq_add_neg, hT.cSin_neg, hT.cCos_neg, hcos_eq, hsin_eq] at ha
    exact ⟨by rw [ha.1, CReal.mul_neg, CReal.mul_comm (cCos y.2), CReal.add_neg_cancel],
      by rw [ha.2, CReal.mul_neg, CReal.sub_eq_add_neg, CReal.neg_neg, CReal.add_comm,
        hT.cSin_sq_add_cCos_sq y.2]⟩
  have hex_int : ∀ x : CReal, ∃ k : Int, CReal.ofRat (k : Rat) * twoPi ≤ x ∧
      x < CReal.ofRat ((k + 1 : Int) : Rat) * twoPi := fun x => by
    let q := x / twoPi
    have hex_nat : ∃ N : Nat, -(CReal.ofRat (N : Rat)) ≤ q ∧ q < CReal.ofRat (N : Rat) := by
      obtain ⟨u, hu⟩ := Quotient.exists_rep q
      have ht0 : twoPowInv 0 = 1 := by
        unfold twoPowInv; rw [Rat.pow_zero, Rat.div_def, Rat.one_mul]
        have h := Rat.mul_inv_cancel (1 : Rat) (by decide); rwa [Rat.one_mul] at h
      have ht0_nn : (0 : Rat) ≤ twoPowInv 0 := by rw [ht0]; decide
      have hb : CReal.inBall q ⟨u.approx 0, twoPowInv 0, ht0_nn⟩ := by
        rw [← hu]
        exact CReal.inBall_of_approx u _ fun n => by rw [Rat.add_comm]; exact u.regular n 0
      let B : Rat := (u.approx 0).abs + 1
      let N : Nat := B.num.natAbs + 2
      have hB_le : B ≤ ((B.num.natAbs + 1 : Nat) : Rat) := by
        have hposD : (0 : Rat) < (B.den : Rat) := Rat.natCast_pos.mpr B.den_pos
        have hden : (1 : Rat) ≤ (B.den : Rat) := Rat.natCast_le_natCast.mpr B.den_pos
        have hinv : (B.den : Rat)⁻¹ ≤ 1 := by
          have h := Rat.mul_le_mul_of_nonneg_right hden (Rat.le_of_lt (Rat.inv_pos.mpr hposD))
          rwa [Rat.one_mul, Rat.mul_inv_cancel _ (Rat.ne_of_gt hposD)] at h
        have h1 := Rat.mul_le_mul_of_nonneg_right
          (Rat.intCast_natCast _ ▸ Rat.intCast_le_intCast.mpr (Int.le_natAbs (a := B.num)))
          (Rat.le_of_lt (Rat.inv_pos.mpr hposD))
        have h2 := Rat.mul_le_mul_of_nonneg_left hinv (Rat.natCast_nonneg (a := B.num.natAbs))
        rw [Rat.mul_one] at h2
        conv => lhs; rw [show B = (B.num : Rat) / (B.den : Rat) by
          rw [← Rat.mkRat_eq_div, Rat.mkRat_self], Rat.div_def]
        rw [Rat.natCast_add]
        exact Rat.le_trans (Rat.le_trans h1 h2) (r_self_le_add Rat.natCast_nonneg)
      have hB_ltN : B < (N : Rat) :=
        r_lt_of_le_of_lt hB_le (Rat.natCast_lt_natCast.mpr (Nat.lt_succ_self _))
      have hs := r_abs_sym (u.approx 0)
      refine ⟨N, ?_, ?_⟩
      · rw [← CReal.ofRat_neg]
        refine CReal.le_trans ((CReal.ofRat_le_iff _ _).mpr ?_) hb.1
        dsimp only; rw [ht0, Rat.sub_eq_add_neg]
        exact Rat.le_trans (Rat.le_of_lt (Rat.neg_lt_neg hB_ltN))
          (by dsimp only [B]; rw [Rat.neg_add]; exact Rat.add_le_add_right.mpr hs.1)
      · exact cr_lt_of_le_of_lt hb.2 ((cReal_ofRat_lt_iff _ _).mpr
          (by dsimp only; rw [ht0]; exact r_lt_of_le_of_lt (Rat.add_le_add_right.mpr hs.2) hB_ltN))
    obtain ⟨N, hlo, hhi⟩ := hex_nat
    have hstep : ∀ (a : Int) (d : Nat), CReal.ofRat (a : Rat) ≤ q →
        ¬ CReal.ofRat ((a + d : Int) : Rat) ≤ q →
        ∃ k : Int, CReal.ofRat (k : Rat) ≤ q ∧ q < CReal.ofRat ((k + 1 : Int) : Rat) := by
      intro a d; induction d with
      | zero => intro h1 h2; exact absurd (by simpa using h1) h2
      | succ t iht =>
        intro h1 h2
        by_cases hm : CReal.ofRat ((a + t : Int) : Rat) ≤ q
        · have hnot : ¬ CReal.ofRat (((a + t) + 1 : Int) : Rat) ≤ q := by
            simpa [Int.add_assoc] using h2
          exact ⟨a + t, hm, (CReal.le_total q _).elim
            (fun h => ⟨h, fun e => hnot (e ▸ CReal.le_refl _)⟩) (fun h => absurd h hnot)⟩
        · exact iht h1 hm
    have hlo' : CReal.ofRat ((-(N : Int)) : Rat) ≤ q := by
      simpa [Rat.intCast_neg, Rat.intCast_natCast, CReal.ofRat_neg] using hlo
    have hhi' : ¬ CReal.ofRat (((-(N : Int) + ((2 * N : Nat) : Int)) : Int) : Rat) ≤ q := by
      rw [show ((-(N : Int) + ((2 * N : Nat) : Int)) : Int) = (N : Int) by
        rw [Nat.two_mul, Int.natCast_add, ← Int.add_assoc, Int.add_left_neg, Int.zero_add],
        Rat.intCast_natCast]
      exact fun hge => cr_not_lt_of_le hge hhi
    obtain ⟨k, hk1, hk2⟩ := hstep (-(N : Int)) (2 * N) hlo' hhi'
    have hcancel : q * twoPi = x := by
      dsimp only [q]; rw [CReal.div_eq_mul_inv, CReal.mul_assoc,
        CReal.mul_comm twoPi⁻¹, CReal.mul_inv_cancel htp_pos.2.symm, CReal.mul_one]
    refine ⟨k, ?_, ?_⟩
    · have hm := CReal.mul_le_mul_of_nonneg_right hk1 htp_pos.1; rwa [hcancel] at hm
    · have hm := CReal.mul_le_mul_of_nonneg_right hk2.1 htp_pos.1; rw [hcancel] at hm
      refine ⟨hm, fun heq => hk2.2 ?_⟩
      dsimp only [q]; rw [heq, CReal.div_eq_mul_inv, CReal.mul_assoc,
        CReal.mul_inv_cancel htp_pos.2.symm, CReal.mul_one]
  obtain ⟨k, hk_lo, hk_hi⟩ := hex_int δ
  let r := δ - CReal.ofRat (k : Rat) * twoPi
  have hr_ge : 0 ≤ r := CReal.sub_nonneg_iff.mpr hk_lo
  have hr_lt : r < twoPi := by
    dsimp only [r]
    rw [Rat.intCast_add, Rat.intCast_one, CReal.ofRat_add, CReal.ofRat_one, CReal.add_mul,
      CReal.one_mul] at hk_hi
    exact cr_sub_lt_of_lt_add hk_hi
  have h2pik : cSin (CReal.ofRat (k : Rat) * twoPi) = 0 ∧
      cCos (CReal.ofRat (k : Rat) * twoPi) = 1 := by
    have hnat : ∀ n : Nat, cSin (CReal.ofRat (n : Rat) * twoPi) = 0 ∧
        cCos (CReal.ofRat (n : Rat) * twoPi) = 1 := fun n => by
      induction n with
      | zero =>
        rw [show ((0 : Nat) : Rat) = 0 from rfl, CReal.ofRat_zero, CReal.zero_mul,
          hT.cSin_zero, hT.cCos_zero]
        exact ⟨rfl, rfl⟩
      | succ t iht =>
        rw [Rat.natCast_add, show ((1 : Nat) : Rat) = 1 from rfl, CReal.ofRat_add, CReal.ofRat_one,
          CReal.add_mul, CReal.one_mul]
        have ha := hT.cSin_cCos_add (CReal.ofRat (t : Rat) * twoPi) twoPi
        simp only [iht.1, iht.2, twoPi, hT.cSin_cCos_two_pi.1, hT.cSin_cCos_two_pi.2,
          CReal.mul_zero, CReal.zero_mul, CReal.add_zero, CReal.one_mul, CReal.sub_zero] at ha
        exact ha
    by_cases hk0 : 0 ≤ k
    · rw [← Int.toNat_of_nonneg hk0, Rat.intCast_natCast]; exact hnat k.toNat
    · rw [i_eq_neg_toNat hk0, Rat.intCast_neg, Rat.intCast_natCast, CReal.ofRat_neg, CReal.neg_mul,
        hT.cSin_neg, hT.cCos_neg, (hnat (-k).toNat).1, (hnat (-k).toNat).2, CReal.neg_zero]
      exact ⟨rfl, rfl⟩
  have hr_sc : cSin r = 0 ∧ cCos r = 1 := by
    dsimp only [r]
    have ha := hT.cSin_cCos_add δ (-(CReal.ofRat (k : Rat) * twoPi))
    rw [← CReal.sub_eq_add_neg] at ha
    simp only [hT.cSin_neg, hT.cCos_neg, hδ_sc.1, hδ_sc.2, h2pik.1, h2pik.2, CReal.neg_zero,
      CReal.mul_zero, CReal.add_zero, CReal.mul_one, CReal.sub_zero] at ha
    exact ha
  have hr0 : r = 0 := by
    apply Classical.byContradiction; intro hne
    have hhalf_pos : (0 : CReal) < CReal.ofRat (1 / 2) * r :=
      cReal_mul_pos ((cReal_ofRat_lt_iff 0 (1 / 2)).mpr r_half_pos) ⟨hr_ge, fun h => hne h.symm⟩
    have hhalf_lt : CReal.ofRat (1 / 2) * r < cPi := by
      have h2half : CReal.ofRat (1 / 2) * twoPi = cPi := by
        dsimp only [twoPi]; rw [← CReal.mul_assoc, cr_half_mul_two, CReal.one_mul]
      have hm := CReal.mul_le_mul_of_nonneg_left hr_lt.1
        ((CReal.ofRat_le_iff 0 _).mpr (Rat.le_of_lt r_half_pos))
      rw [h2half] at hm
      refine ⟨hm, fun heq => hr_lt.2 ?_⟩
      have h2 := congrArg (fun u => CReal.ofRat 2 * u) heq
      rwa [← CReal.mul_assoc, CReal.mul_comm (CReal.ofRat 2), cr_half_mul_two, CReal.one_mul] at h2
    have hsin_half := hT.cSin_pos_of_pos_lt_pi _ hhalf_pos hhalf_lt
    exact hsin_half.2 (hT.cSin_zero_of_cos_double_eq_one (by rw [cr_half_add_half, hr_sc.2])).symm
  refine ⟨k, CComplex.ext ?_ ?_⟩
  · change (caComplexLog (caComplexExp y)).1 = y.1 + 0; rw [hre, CReal.add_zero]
  · change (caComplexLog (caComplexExp y)).2 = y.2 + CReal.ofRat (k : Rat) * twoPi
    have h := congrArg (· + CReal.ofRat (k : Rat) * twoPi) hr0
    dsimp only [r, δ] at h
    rw [CReal.sub_eq_add_neg, CReal.add_assoc, CReal.neg_add_cancel, CReal.add_zero,
      CReal.zero_add] at h
    have h2 := congrArg (y.2 + ·) h
    rwa [CReal.sub_eq_add_neg, CReal.add_comm _ (-y.2), ← CReal.add_assoc, CReal.add_neg_cancel,
      CReal.zero_add] at h2

/-! ## 7. `CaPoly` & `CaMat` Exact Complex Algebra -/

/-- Exact complex evaluation of a `List CComplex` polynomial (Horner). -/
@[expose] public def evalCPoly (p : List CComplex) (z : CComplex) : CComplex :=
  match p with
  | [] => (0, 0)
  | c :: cs => CComplex.cAdd c (CComplex.cMul z (evalCPoly cs z))

/-- Strip trailing `(0, 0)` entries (matches `ca_poly_normalise` semantically). -/
public theorem evalCPoly_append_zeros (p : List CComplex) (k : Nat) (z : CComplex) :
    evalCPoly (p ++ List.replicate k (0, 0)) z = evalCPoly p z := by
  induction p with
  | nil =>
    simp only [List.nil_append, evalCPoly]
    induction k with
    | zero => rfl
    | succ t iht =>
      simp only [List.replicate_succ, evalCPoly, iht]
      change (0 : CComplex) + z * 0 = 0; rw [cc_mul_zero, cc_zero_add]
  | cons c cs ih => simp only [List.cons_append, evalCPoly, ih]

/-- Horner evaluation from top coefficient down equals `evalCPoly` (matches `ca_poly_evaluate`). -/
public theorem evalCPoly_horner_down (p : List CComplex) (z : CComplex) :
    p.reverse.foldl (fun acc c => CComplex.cAdd (CComplex.cMul acc z) c) (0, 0) =
      evalCPoly p z := by
  induction p with
  | nil => rfl
  | cons c cs ih =>
    simp only [List.reverse_cons, List.foldl_append, List.foldl_cons, List.foldl_nil, evalCPoly, ih]
    change evalCPoly cs z * z + c = c + z * evalCPoly cs z; ac_rfl

/-- Schoolbook convolution product of complex polynomials (matches `ca_poly_mul`). -/
@[expose] public def cPolyMul (a b : List CComplex) : List CComplex :=
  if a.isEmpty || b.isEmpty then []
  else
    List.ofFn fun k : Fin (a.length + b.length - 1) =>
      cSum (fun i =>
        if i ≤ k.1 ∧ k.1 - i < b.length then
          CComplex.cMul (a.getD i (0, 0)) (b.getD (k.1 - i) (0, 0))
        else (0, 0)) a.length

/-- `evalCPoly` as `cSum` over coefficients. -/
public theorem evalCPoly_eq_cSum (p : List CComplex) (z : CComplex) :
    evalCPoly p z =
      cSum (fun i => CComplex.cMul (p.getD i (0, 0)) (caComplexPow z i)) p.length := by
  induction p with
  | nil => rfl
  | cons c cs ih =>
    simp only [evalCPoly, List.length_cons, ih]
    rw [cComplex_cMul_eq, cSum_mul_left,
      cc_cSum_shift (fun i => CComplex.cMul ((c :: cs).getD i (0, 0)) (caComplexPow z i))]
    congr 1
    · exact (cMul_one_pair c).symm
    · apply cSum_congr; intro j _
      simp only [List.getD_cons_succ, caComplexPow]
      change z * (cs.getD j (0, 0) * caComplexPow z j) = cs.getD j (0, 0) * (caComplexPow z j * z)
      ac_rfl

/-- Exact schoolbook polynomial product:
`evalCPoly (cPolyMul a b) z = evalCPoly a z * evalCPoly b z`! -/
public theorem evalCPoly_mul (a b : List CComplex) (z : CComplex) :
    evalCPoly (cPolyMul a b) z = CComplex.cMul (evalCPoly a z) (evalCPoly b z) := by
  cases a with
  | nil => simp [cPolyMul, evalCPoly]; exact (CComplex.zero_cMul _).symm
  | cons a0 as =>
    cases b with
    | nil => simp [cPolyMul, evalCPoly]; exact (CComplex.cMul_zero _).symm
    | cons b0 bs =>
      let A := a0 :: as; let B := b0 :: bs
      rw [evalCPoly_eq_cSum, evalCPoly_eq_cSum, evalCPoly_eq_cSum]
      change cSum (fun i => CComplex.cMul ((cPolyMul A B).getD i (0, 0)) (caComplexPow z i))
          (cPolyMul A B).length = _
      have hmul_def : cPolyMul A B = List.ofFn fun k : Fin (A.length + B.length - 1) =>
          cSum (fun i => if i ≤ k.1 ∧ k.1 - i < B.length then
            CComplex.cMul (A.getD i (0, 0)) (B.getD (k.1 - i) (0, 0)) else (0, 0)) A.length := rfl
      rw [hmul_def, List.length_ofFn]
      have hcon1 : cSum (fun k =>
            CComplex.cMul ((List.ofFn fun k' : Fin (A.length + B.length - 1) =>
              cSum (fun i => if i ≤ k'.1 ∧ k'.1 - i < B.length then
                CComplex.cMul (A.getD i (0, 0)) (B.getD (k'.1 - i) (0, 0)) else (0, 0))
              A.length).getD k (0, 0)) (caComplexPow z k)) (A.length + B.length - 1) =
          cSum (fun k => cSum (fun i => if i ≤ k ∧ k - i < B.length then
              (A.getD i (0, 0) * caComplexPow z i) *
                (B.getD (k - i) (0, 0) * caComplexPow z (k - i))
            else 0) A.length) (A.length + B.length - 1) := by
        apply cSum_congr; intro k hk
        simp only [List.getD_eq_getElem?_getD, List.getElem?_ofFn, hk, ↓reduceDIte,
          Option.getD_some, cComplex_cMul_eq, cSum_mul_right]
        apply cSum_congr; intro i _
        by_cases hc : i ≤ k ∧ k - i < B.length
        · simp only [hc]
          have hp := caComplexPow_add z i (k - i); rw [Nat.add_sub_cancel' hc.1] at hp
          rw [hp]; change (A.getD i (0, 0) * B.getD (k - i) (0, 0)) *
            (caComplexPow z i * caComplexPow z (k - i)) = _; ac_rfl
        · simp only [hc, ↓reduceIte]; exact cc_zero_mul _
      rw [hcon1, cSum_swap, cComplex_cMul_eq, cSum_mul_right]
      apply cSum_congr; intro i hi; rw [cSum_mul_left]
      have hshift_zero : ∀ (M : Nat) (f : Nat → CComplex), i + B.length ≤ M →
          cSum (fun k => if i ≤ k ∧ k - i < B.length then f (k - i) else 0) M =
            cSum f B.length := by
        intro M f hM; induction M with
        | zero =>
          exact absurd (Nat.le_trans (Nat.le_add_left B.length i) hM) (Nat.not_succ_le_zero _)
        | succ m ihm =>
          by_cases hm : i + B.length ≤ m
          · simp only [cSum, ihm hm]
            have hno : ¬ (i ≤ m ∧ m - i < B.length) := fun ⟨h1, h2⟩ => Nat.not_lt_of_le hm
              (by have h := Nat.add_lt_add_left h2 i; rwa [Nat.add_sub_cancel' h1] at h)
            simp only [hno, ↓reduceIte]; exact cc_add_zero _
          · have hm_eq : m + 1 = i + B.length :=
              Nat.le_antisymm (Nat.succ_le_of_lt (Nat.not_le.mp hm)) hM
            rw [hm_eq]; clear hm hM ihm hm_eq
            suffices hgen : ∀ L, cSum (fun k => if i ≤ k ∧ k - i < L then f (k - i) else 0) (i + L)
                = cSum f L from hgen B.length
            intro L; induction L with
            | zero =>
              rw [Nat.add_zero]
              suffices hz : ∀ n, cSum (fun k => if i ≤ k ∧ k - i < 0 then f (k - i) else 0) n = 0
                from hz i
              intro n; induction n with
              | zero => rfl
              | succ s ihs =>
                simp only [cSum, ihs, show ¬ (i ≤ s ∧ s - i < 0) from fun ⟨_, h⟩ =>
                  Nat.not_lt_zero _ h, ↓reduceIte]; exact cc_add_zero _
            | succ l ihl =>
              rw [← Nat.add_assoc]; simp only [cSum]
              have hlast : i ≤ i + l ∧ (i + l) - i < l + 1 :=
                ⟨Nat.le_add_right i l, by rw [Nat.add_sub_cancel_left]; exact Nat.lt_succ_self l⟩
              rw [ite_eq_left_iff.mpr fun h => absurd hlast h, Nat.add_sub_cancel_left]
              congr 1; rw [← ihl]; apply cSum_congr; intro k hk
              simp only [show (i ≤ k ∧ k - i < l + 1) ↔ (i ≤ k ∧ k - i < l) from
                ⟨fun ⟨h1, _⟩ => ⟨h1, Nat.sub_lt_left_of_lt_add h1 hk⟩,
                 fun ⟨h1, h2⟩ => ⟨h1, Nat.lt_succ_of_lt h2⟩⟩]
      exact hshift_zero (A.length + B.length - 1)
        (fun j => (A.getD i (0, 0) * caComplexPow z i) * (B.getD j (0, 0) * caComplexPow z j))
        (by change i + B.length ≤ (as.length + 1) + B.length - 1
            rw [Nat.add_right_comm, Nat.add_sub_cancel]
            exact Nat.add_le_add_right (Nat.le_of_lt_succ hi) B.length)

/-- Exact product `∏_{r ∈ roots} (z - r)` (matches `ca_poly_set_roots`!). -/
@[expose] public def cPolyRootProd (roots : List CComplex) (z : CComplex) : CComplex :=
  roots.foldl (fun acc r => CComplex.cMul acc (CComplex.cSub z r)) (1, 0)

public theorem evalCPoly_linear_root (r z : CComplex) :
    evalCPoly [CComplex.cNeg r, (1, 0)] z = CComplex.cSub z r := by
  simp only [evalCPoly]
  apply CComplex.ext <;> dsimp only [CComplex.cAdd, CComplex.cMul, CComplex.cSub, CComplex.cNeg] <;>
    (simp only [CReal.mul_zero, CReal.add_zero, CReal.sub_zero, CReal.zero_add, CReal.mul_one]
     rw [CReal.add_comm, ← CReal.sub_eq_add_neg])

/-- **Exact `DFT⁻¹ · DFT = I_N` Theorem (`dft_mat_mul_identity`):**
for any `N ≥ 1`, multiplying the scaled inverse DFT matrix `(1/N) ζ_N^{i k}` by the forward
unscaled DFT matrix `ζ_N^{-k j}` (where `ζ_N = caComplexExp (0, 2π / N)`) yields the exact
`N × N` identity matrix `δ_{i,j}`! -/
public theorem CaTransLaws.dft_mat_mul_identity (hT : CaTransLaws) {N : Nat} (hN : 1 ≤ N)
    {i j : Nat} (hi : i < N) (hj : j < N) :
    let ζ := caComplexExp (0, CReal.ofRat (2 / (N : Rat)) * cPi)
    cSum (fun k =>
      CComplex.cMul
        (caComplexDiv (caComplexPow ζ ((i * k) % N)) (CReal.ofRat (N : Rat), 0))
        (caComplexPow ζ (if (k * j) % N = 0 then 0 else N - (k * j) % N))) N =
    if i = j then (1, 0) else (0, 0) := by
  intro ζ
  have hNp : (0 : Rat) < (N : Rat) := Rat.natCast_pos.mpr hN
  have hNnz : (CReal.ofRat (N : Rat), (0 : CReal)) ≠ (0, 0) := fun h =>
    Rat.ne_of_gt hNp ((CReal.ofRat_inj (p := (N : Rat)) (q := 0)).mp (congrArg Prod.fst h))
  have hζ_powN : caComplexPow ζ N = (1, 0) := by
    rw [← hT.caComplexExp_mul_nat]
    have heq : CComplex.cMul (CReal.ofRat (N : Rat), 0) (0, CReal.ofRat (2 / (N : Rat)) * cPi) =
        (0, CReal.ofRat 2 * cPi) := by
      apply CComplex.ext <;> dsimp only [CComplex.cMul]
      · rw [CReal.mul_zero, CReal.zero_mul, CReal.sub_zero]
      · have hq : (N : Rat) * (2 / (N : Rat)) = 2 := by
          rw [Rat.div_def, show (N : Rat) * (2 * (N : Rat)⁻¹) = 2 * ((N : Rat) * (N : Rat)⁻¹) by
              ac_rfl,
            Rat.mul_inv_cancel _ (Rat.ne_of_gt hNp), Rat.mul_one]
        rw [CReal.zero_mul, CReal.add_zero, ← CReal.mul_assoc, ← CReal.ofRat_mul, hq]
    rw [heq]; unfold caComplexExp; dsimp only
    rw [hT.cExp_zero, hT.cSin_cCos_two_pi.1, hT.cSin_cCos_two_pi.2, CReal.mul_one, CReal.mul_zero]
  have hpow_mul : ∀ (w : CComplex) (a b : Nat),
      caComplexPow (caComplexPow w a) b = caComplexPow w (a * b) := fun w a b => by
    induction b with
    | zero => simp [caComplexPow]
    | succ t iht => rw [Nat.mul_succ, caComplexPow, iht, caComplexPow_add]
  have h1pow : ∀ k : Nat, caComplexPow (1, 0) k = (1, 0) := fun k => by
    induction k with | zero => rfl | succ t iht => simp only [caComplexPow, iht, one_cMul_pair]
  have hζ_mod : ∀ a : Nat, caComplexPow ζ (a % N) = caComplexPow ζ a := fun a => by
    conv => rhs; rw [(Nat.div_add_mod a N).symm]
    rw [caComplexPow_add, ← hpow_mul, hζ_powN, h1pow, one_cMul_pair]
  have hζ_neg : ∀ b : Nat,
      caComplexPow ζ (if b % N = 0 then 0 else N - b % N) = caComplexInv (caComplexPow ζ b) := by
    intro b
    have hbnz := caComplexPow_ne_zero
      (hT.caComplexExp_ne_zero (0, CReal.ofRat (2 / (N : Rat)) * cPi)) b
    have hprod : CComplex.cMul (caComplexPow ζ (if b % N = 0 then 0 else N - b % N))
        (caComplexPow ζ b) = (1, 0) := by
      rw [← hζ_mod b, ← caComplexPow_add]
      by_cases h0 : b % N = 0
      · simp [h0, caComplexPow]
      · simp only [h0, ↓reduceIte, Nat.sub_add_cancel (Nat.le_of_lt (Nat.mod_lt b hN)), hζ_powN]
    have h := CComplex.cMul_assoc (caComplexPow ζ (if b % N = 0 then 0 else N - b % N))
      (caComplexPow ζ b) (caComplexInv (caComplexPow ζ b))
    rw [cComplex_mul_cInv_self hbnz, cMul_one_pair, hprod, one_cMul_pair] at h; exact h.symm
  let d : Nat := if j ≤ i then i - j else N + i - j
  have hd_lt : d < N := by
    dsimp only [d]; split
    · exact Nat.lt_of_le_of_lt (Nat.sub_le i j) hi
    · rename_i hji
      exact Nat.sub_lt_left_of_lt_add (Nat.le_trans (Nat.le_of_lt hj) (Nat.le_add_right N i))
        (by rw [Nat.add_comm j N]; exact Nat.add_lt_add_left (Nat.not_le.mp hji) N)
  have hterm : ∀ k : Nat,
      CComplex.cMul (caComplexPow ζ ((i * k) % N))
        (caComplexPow ζ (if (k * j) % N = 0 then 0 else N - (k * j) % N)) =
      caComplexPow (caComplexPow ζ d) k := by
    intro k
    rw [hζ_mod (i * k), hζ_neg (k * j), hpow_mul]
    have hbnz := caComplexPow_ne_zero
      (hT.caComplexExp_ne_zero (0, CReal.ofRat (2 / (N : Rat)) * cPi)) (k * j)
    have hcheck : CComplex.cMul (caComplexPow ζ (d * k)) (caComplexPow ζ (k * j)) =
        caComplexPow ζ (i * k) := by
      rw [← caComplexPow_add, ← hζ_mod (d * k + k * j), ← hζ_mod (i * k)]
      congr 1; dsimp only [d]
      by_cases hji : j ≤ i
      · simp only [hji, ↓reduceIte]
        rw [Nat.mul_comm k j, ← Nat.add_mul, Nat.sub_add_cancel hji]
      · simp only [hji, ↓reduceIte]
        rw [Nat.mul_comm k j, ← Nat.add_mul,
          Nat.sub_add_cancel (Nat.le_trans (Nat.le_of_lt hj) (Nat.le_add_right N i)),
          Nat.add_mul, Nat.mul_add_mod]
    have h := congrArg (fun u => CComplex.cMul u (caComplexInv (caComplexPow ζ (k * j)))) hcheck
    rw [CComplex.cMul_assoc, cComplex_mul_cInv_self hbnz, cMul_one_pair] at h; exact h.symm
  have hfac : cSum (fun k =>
      CComplex.cMul
        (caComplexDiv (caComplexPow ζ ((i * k) % N)) (CReal.ofRat (N : Rat), 0))
        (caComplexPow ζ (if (k * j) % N = 0 then 0 else N - (k * j) % N))) N =
      caComplexDiv (cSum (fun k => caComplexPow (caComplexPow ζ d) k) N)
        (CReal.ofRat (N : Rat), 0) := by
    rw [eq_comm, cComplex_cDiv_eq_iff hNnz, cComplex_cMul_eq, cSum_mul_right]
    apply cSum_congr; intro k _; rw [← hterm k]
    have h1 : caComplexDiv (caComplexPow ζ ((i * k) % N)) (CReal.ofRat (N : Rat), 0) *
        (CReal.ofRat (N : Rat), 0) = caComplexPow ζ ((i * k) % N) :=
      cComplex_cDiv_mul_cancel hNnz (z := caComplexPow ζ ((i * k) % N))
    change caComplexPow ζ ((i * k) % N) * _ = (_ * _) * (CReal.ofRat (N : Rat), 0)
    conv => lhs; arg 1; rw [← h1]
    ac_rfl
  rw [hfac]
  by_cases hij : i = j
  · subst hij; have hd0 : d = 0 := by simp [d]
    simp only [↓reduceIte, hd0, caComplexPow]
    have hones : ∀ m : Nat, cSum (fun _ => ((1 : CReal), (0 : CReal))) m =
        (CReal.ofRat (m : Rat), 0) := fun m => by
      induction m with
      | zero => rfl
      | succ t iht =>
        simp only [cSum, iht]; exact CComplex.ext
          (by change CReal.ofRat (t : Rat) + 1 = CReal.ofRat ((t + 1 : Nat) : Rat)
              rw [Rat.natCast_add, CReal.ofRat_add]; rfl)
          (CReal.add_zero 0)
    rw [cSum_congr fun k _ => h1pow k, hones N, cComplex_cDiv_eq_iff hNnz, one_cMul_pair]
  · simp only [hij, ↓reduceIte]
    have hd_pos : 0 < d := by
      dsimp only [d]; split
      · exact Nat.sub_pos_of_lt (Nat.lt_of_le_of_ne ‹_› (Ne.symm hij))
      · exact Nat.sub_pos_of_lt (Nat.lt_of_lt_of_le hj (Nat.le_add_right N i))
    have hgeom_mul : ∀ (w : CComplex) (m : Nat),
        (CComplex.one - w) * cSum (fun k => caComplexPow w k) m =
          CComplex.one - caComplexPow w m := fun w m => by
      induction m with
      | zero => simp only [cSum, caComplexPow]; change ((1 : CComplex) - w) * 0 = 1 - 1
                rw [cc_mul_zero, cc_sub_self]
      | succ t iht =>
        simp only [cSum, caComplexPow]; rw [cc_mul_add, iht]
        change (1 - caComplexPow w t) + (1 - w) * caComplexPow w t = 1 - caComplexPow w t * w
        rw [cc_sub_mul, cc_one_mul, cc_sub_eq, cc_sub_eq, cc_sub_eq,
          show 1 + -caComplexPow w t + (caComplexPow w t + -(w * caComplexPow w t)) =
            1 + -(caComplexPow w t * w) + (caComplexPow w t + -caComplexPow w t) by
              rw [cc_mul_comm w]; ac_rfl, cc_add_neg, cc_add_zero]
    have hpow_eq1 : caComplexPow (caComplexPow ζ d) N = CComplex.one := by
      rw [hpow_mul, Nat.mul_comm, ← hpow_mul, hζ_powN, h1pow]; rfl
    have hne1 : caComplexPow ζ d ≠ CComplex.one := by
      intro heq; rw [← hT.caComplexExp_mul_nat] at heq
      have harg : CComplex.cMul (CReal.ofRat (d : Rat), 0) (0, CReal.ofRat (2 / (N : Rat)) * cPi) =
          (0, CReal.ofRat (2 * (d : Rat) / (N : Rat)) * cPi) := by
        apply CComplex.ext <;> dsimp only [CComplex.cMul]
        · rw [CReal.mul_zero, CReal.zero_mul, CReal.sub_zero]
        · rw [← CReal.mul_assoc, ← CReal.ofRat_mul, CReal.zero_mul, CReal.add_zero]
          congr 2; rw [Rat.div_def, Rat.div_def]; ac_rfl
      rw [harg] at heq
      have hcos1 : cCos (CReal.ofRat (2 * (d : Rat) / (N : Rat)) * cPi) = 1 := by
        have h := congrArg Prod.fst heq; unfold caComplexExp at h; dsimp only at h
        rwa [hT.cExp_zero, CReal.one_mul] at h
      let θ := CReal.ofRat ((d : Rat) / (N : Rat)) * cPi
      have hθ_pos : (0 : CReal) < θ := cReal_mul_pos ((cReal_ofRat_lt_iff 0 _).mpr (by
        rw [Rat.div_def]; exact Rat.mul_pos (Rat.natCast_pos.mpr hd_pos) (Rat.inv_pos.mpr hNp)))
        hT.cPi_pos
      have hθ_lt : θ < cPi := by
        have hlt := (cReal_ofRat_lt_iff _ 1).mpr (by
          rw [Rat.div_lt_iff hNp, Rat.one_mul]; exact Rat.natCast_lt_natCast.mpr hd_lt)
        have hm := CReal.mul_le_mul_of_nonneg_right hlt.1 hT.cPi_pos.1
        rw [CReal.ofRat_one, CReal.one_mul] at hm
        refine ⟨hm, fun h => hlt.2 ?_⟩
        have h1 := congrArg (· * cPi⁻¹) h; dsimp only [θ] at h1
        rwa [CReal.mul_assoc, CReal.mul_inv_cancel hT.cPi_pos.2.symm, CReal.mul_one,
          ← CReal.ofRat_one] at h1
      have hsin_pos := hT.cSin_pos_of_pos_lt_pi θ hθ_pos hθ_lt
      have h2θ : θ + θ = CReal.ofRat (2 * (d : Rat) / (N : Rat)) * cPi := by
        dsimp only [θ]; rw [← CReal.add_mul, ← CReal.ofRat_add]
        congr 2; rw [Rat.div_def, Rat.div_def, ← Rat.add_mul, ← r_two_mul]
      exact hsin_pos.2 (hT.cSin_zero_of_cos_double_eq_one (by rw [h2θ, hcos1])).symm
    have hsum0 : cSum (fun k => caComplexPow (caComplexPow ζ d) k) N = (0, 0) := by
      have hm := hgeom_mul (caComplexPow ζ d) N
      rw [hpow_eq1, cc_sub_self] at hm
      rcases CComplex.cMul_eq_zero_iff.mp hm with h1 | h2
      · exfalso; apply hne1
        exact CComplex.ext (cr_eq_of_sub_eq_zero (congrArg Prod.fst h1)).symm
          (cr_eq_of_sub_eq_zero (congrArg Prod.snd h1)).symm
      · exact h2
    rw [hsum0]; exact cComplex_cDiv_zero_left _

#assert_std3 qqbarQSep_eq_of_overlaps
#assert_std3 caQqbarRefine_step_contains
#assert_std3 vieta_complete_homog_vanishes
#assert_std3 CaTransLaws.caCheckLogLincomb_sound
#assert_std3 CaTransLaws.dft_mat_mul_identity

end

end LeanQbe.T.Examples.Flint.Proofs
