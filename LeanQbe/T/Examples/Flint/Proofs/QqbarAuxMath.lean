/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Flint.Ref.Real
public import LeanQbe.T.Examples.Flint.Ref.Poly
public import LeanQbe.T.Examples.Flint.Ref.Ca
public import LeanQbe.T.Examples.Flint.Spec.Mag
public import LeanQbe.T.Examples.Flint.Spec.Arb
public import LeanQbe.T.Examples.Flint.Spec.Arf
public import LeanQbe.T.Examples.Flint.Spec.FmpzPolyFull
public import LeanQbe.T.Examples.Flint.Proofs.RealAlgebra
public import LeanQbe.T.Examples.Flint.Proofs.RealGrind
public import LeanQbe.T.Examples.Flint.Proofs.QqbarMath
public import LeanQbe.T.Examples.Flint.Proofs.QqbarNewtonMath
public import LeanQbe.T.Examples.Flint.Proofs.FmpzPolyMath
import Init.Data.Rat.Lemmas
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Native.Std3Guard

/-!
# Auxiliary Pure Math for FLINT `qqbar` WP Proofs (`Flint/Proofs/QqbarAuxMath.lean`)

Zero-Mathlib (`<= std3`, `0` `sorry`) mathematical bridge complementing `QqbarMath.lean` and
`QqbarNewtonMath.lean` for all `75` functions in `Flint/Src/Qqbar.lean`:
1. Reference bridges: `evalZPolyC = evalZPolyComplex`, `caComplex* = cComplex*`.
2. Layer 1 ball-geometry soundness (`qqbar_arb_contains`, `qqbar_arb_hull`, `qqbar_arb_intersect`).
3. Layer 2 Horner evaluation (`hornerSuffix`), `CReal` Cauchy completeness, zero-calculus Banach
   fixed-point theorem on complex boxes, full existence+uniqueness of `qqbar_krawczyk_cert`, and
   interval-Newton containment (`qqbar_interval_newton_step`).
4. Layer 3–4 linear/quadratic root uniqueness, conjugate realness (`qqbar_poly_cert_real_sound`),
   squarefree radical root equivalence (`zPoly_sqfree_rad_root_iff`), factor verification
   (`qqbar_verify_factor_div_sound`), and generalized Horner-derivative equality.
5. Layer 5–7 `QqbarTrigLaws` & De Moivre root-of-unity soundness, scaling/unscaling
   (`qqbar_poly_smart_scale`, `qqbar_poly_make_monic_scaled`, `qqbar_poly_unscale`), rational
   shift/scale, composed-op bridges, and derived `sub`/`div`/`abs2`/`abs` identities.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Flint.Proofs

open LeanQbe.T.Examples.Flint.Ref
open LeanQbe.T.Examples.Flint.Spec

/-! ## 0. Private Pure-Kernel `Rat`, `CReal`, & `CComplex` Micro-Kit -/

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
private theorem r_half_mul_two : (1 / 2 : Rat) * 2 = 1 := by
  rw [Rat.div_def, Rat.one_mul, Rat.inv_mul_cancel 2 r_two_ne]
private theorem r_two_mul_half : (2 : Rat) * (1 / 2) = 1 := Rat.mul_comm 2 (1 / 2) ▸ r_half_mul_two
private theorem r_half_nn : (0 : Rat) ≤ 1 / 2 := by
  rw [Rat.div_def, Rat.one_mul]; exact Rat.le_of_lt (Rat.inv_pos.mpr (by decide))
private theorem r_sub_mul (a b c : Rat) : (a - b) * c = a * c - b * c := by
  rw [Rat.sub_eq_add_neg, Rat.add_mul, Rat.neg_mul, ← Rat.sub_eq_add_neg]
private theorem r_sub_zero (a : Rat) : a - 0 = a := by
  rw [Rat.sub_eq_add_neg, Rat.neg_zero, Rat.add_zero]
private theorem r_zero_sub (a : Rat) : 0 - a = -a := by rw [Rat.sub_eq_add_neg, Rat.zero_add]
private theorem r_sub_pos {a b : Rat} (h : a < b) : 0 < b - a := by
  have h1 := Rat.add_lt_add_right (c := -a).mpr h
  rwa [Rat.add_neg_cancel, ← Rat.sub_eq_add_neg] at h1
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
private theorem r_arf_sym {x d e : Rat} (h : ArfRatErrCovers x (.finite d) (some e)) :
    -(d.abs + e) ≤ x ∧ x ≤ d.abs + e := by
  obtain ⟨_, hlo, hhi⟩ := h; have hs := r_abs_sym d
  exact ⟨Rat.le_trans
      (by rw [Rat.neg_add, ← Rat.sub_eq_add_neg]; exact r_sub_le_sub hs.1 Rat.le_refl) hlo,
    Rat.le_trans hhi (r_add_le hs.2 Rat.le_refl)⟩
private theorem r_mul_half_both {s d eS eD x y : Rat}
    (hsL : s - eS ≤ x + y) (hsU : x + y ≤ s + eS)
    (hdL : -(d.abs + eD) ≤ x - y) (hdU : x - y ≤ d.abs + eD) :
    let w := (d.abs + eD) * (1 / 2) + eS * (1 / 2)
    (s * (1 / 2) - w ≤ x ∧ x ≤ s * (1 / 2) + w) ∧
    (s * (1 / 2) - w ≤ y ∧ y ≤ s * (1 / 2) + w) := by
  have hone : ∀ {a b : Rat}, s - eS ≤ a + b → a + b ≤ s + eS →
      -(d.abs + eD) ≤ a - b → a - b ≤ d.abs + eD →
      s * (1 / 2) - ((d.abs + eD) * (1 / 2) + eS * (1 / 2)) ≤ a ∧
      a ≤ s * (1 / 2) + ((d.abs + eD) * (1 / 2) + eS * (1 / 2)) := by
    intro a b h1 h2 h3 h4
    have ha2 : a + a = (a + b) + (a - b) := by
      rw [Rat.sub_eq_add_neg, show a + b + (a + -b) = (a + a) + (b + -b) by ac_rfl,
        Rat.add_neg_cancel, Rat.add_zero]
    have hL := Rat.mul_le_mul_of_nonneg_right (r_add_le h1 h3) r_half_nn
    have hU := Rat.mul_le_mul_of_nonneg_right (r_add_le h2 h4) r_half_nn
    rw [← ha2, ← r_two_mul, Rat.mul_comm 2, Rat.mul_assoc, r_two_mul_half, Rat.mul_one] at hL hU
    rw [Rat.add_mul, r_sub_mul, Rat.neg_mul, Rat.sub_eq_add_neg (s * _),
      show s * (1 / 2) + -(eS * (1 / 2)) + -((d.abs + eD) * (1 / 2)) =
        s * (1 / 2) - ((d.abs + eD) * (1 / 2) + eS * (1 / 2)) by
          rw [Rat.sub_eq_add_neg, Rat.neg_add]; ac_rfl] at hL
    rw [Rat.add_mul, Rat.add_mul, show s * (1 / 2) + eS * (1 / 2) + (d.abs + eD) * (1 / 2) =
      s * (1 / 2) + ((d.abs + eD) * (1 / 2) + eS * (1 / 2)) by ac_rfl] at hU
    exact ⟨hL, hU⟩
  exact ⟨hone hsL hsU hdL hdU, hone (Rat.add_comm x y ▸ hsL) (Rat.add_comm x y ▸ hsU)
    (by have h := Rat.neg_le_neg hdU; rwa [Rat.neg_sub] at h)
    (by have h := Rat.neg_le_neg hdL; rwa [Rat.neg_neg, Rat.neg_sub] at h)⟩

private theorem cr_neg_sub (a b : CReal) : -(a - b) = b - a := by
  rw [CReal.sub_eq_add_neg, CReal.neg_add, CReal.neg_neg, CReal.add_comm, ← CReal.sub_eq_add_neg]
private theorem cr_neg_nonneg {a : CReal} (h : a ≤ 0) : 0 ≤ -a :=
  CReal.neg_zero ▸ CReal.neg_le_neg h
private theorem cr_neg_le_of_nonneg {a b : CReal} (ha : 0 ≤ a) (hb : 0 ≤ b) : -b ≤ a :=
  CReal.le_trans (CReal.neg_zero ▸ CReal.neg_le_neg hb) ha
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
private theorem cr_le_sub_of_add_le {a b c : CReal} (h : a + b ≤ c) : a ≤ c - b := by
  have h1 := CReal.add_le_add_right (-b) h
  rwa [CReal.add_assoc, CReal.add_neg_cancel, CReal.add_zero, ← CReal.sub_eq_add_neg] at h1
private theorem cr_inBall_sub {x : CReal} {m rad : Rat} {h : 0 ≤ rad}
    (hb : CReal.inBall x ⟨m, rad, h⟩) :
    CReal.ofRat (-rad) ≤ x - CReal.ofRat m ∧ x - CReal.ofRat m ≤ CReal.ofRat rad := by
  have h1 := hb.1; have h2 := hb.2; dsimp only at h1 h2
  rw [CReal.ofRat_sub] at h1; rw [CReal.ofRat_add] at h2
  exact ⟨by rw [CReal.ofRat_neg]
            have h' := CReal.add_le_add_right (-CReal.ofRat m) h1
            rwa [← CReal.sub_eq_add_neg x, CReal.sub_eq_add_neg (CReal.ofRat m),
              CReal.add_comm (CReal.ofRat m), CReal.add_assoc, CReal.add_neg_cancel,
              CReal.add_zero] at h',
         cr_sub_le_of_le_add h2⟩
private theorem cr_neg_eq_of_zero_eq_add {x y : CReal} (h : 0 = y + x) : x = -y := by
  have h1 := congrArg (· + -y) h
  rw [CReal.zero_add, CReal.add_comm y x, CReal.add_assoc, CReal.add_neg_cancel,
    CReal.add_zero] at h1; exact h1.symm
private theorem cr_self_le_add {a b : CReal} (hb : 0 ≤ b) : a ≤ a + b := by
  have h := CReal.add_le_add_left a hb; rwa [CReal.add_zero] at h
private theorem cr_sub_le_self {a b : CReal} (hb : 0 ≤ b) : a - b ≤ a := by
  have h := cr_sub_le_sub (CReal.le_refl a) hb; rwa [CReal.sub_zero] at h
private theorem cr_mul_neg_one (x : CReal) : (-1 : CReal) * x = -x := by
  rw [CReal.neg_mul, CReal.one_mul]
private theorem cr_two_mul (x : CReal) : CReal.ofRat 2 * x = x + x := by
  rw [← r_nadd 1 1 2 rfl, CReal.ofRat_add, CReal.ofRat_one, CReal.add_mul, CReal.one_mul]
private theorem cr_nonneg_of_sym {x B : CReal} (h1 : -B ≤ x) (h2 : x ≤ B) : 0 ≤ B := by
  have h := CReal.add_le_add_right B (CReal.le_trans h1 h2)
  rw [CReal.neg_add_cancel, ← cr_two_mul] at h
  have h3 := CReal.mul_le_mul_of_nonneg_left h ((CReal.ofRat_le_iff 0 _).mpr r_half_nn)
  rwa [CReal.mul_zero, ← CReal.mul_assoc, ← CReal.ofRat_mul, r_half_mul_two, CReal.ofRat_one,
    CReal.one_mul] at h3
private theorem cr_inv_pos {x : CReal} (hx : (0 : CReal) < x) : (0 : CReal) < x⁻¹ := by
  rcases CReal.le_total 0 x⁻¹ with hle | hle
  · refine ⟨hle, fun h0 => ?_⟩
    have h1 := CReal.mul_inv_cancel hx.2.symm; rw [← h0, CReal.mul_zero] at h1
    exact CReal.one_ne_zero h1.symm
  · exfalso
    have h1 := CReal.mul_le_mul_of_nonneg_left hle hx.1
    rw [CReal.mul_zero, CReal.mul_inv_cancel hx.2.symm] at h1
    exact CReal.zero_lt_one.2 (CReal.le_antisymm CReal.zero_lt_one.1 h1)
private theorem cr_sym_add2 {x1 x2 B1 B2 : CReal}
    (h1 : -B1 ≤ x1 ∧ x1 ≤ B1) (h2 : -B2 ≤ x2 ∧ x2 ≤ B2) :
    -(B1 + B2) ≤ x1 + x2 ∧ x1 + x2 ≤ B1 + B2 :=
  ⟨by rw [CReal.neg_add]; exact cr_add_le h1.1 h2.1, cr_add_le h1.2 h2.2⟩
private theorem cr_sym_sub2 {x1 x2 B1 B2 : CReal}
    (h1 : -B1 ≤ x1 ∧ x1 ≤ B1) (h2 : -B2 ≤ x2 ∧ x2 ≤ B2) :
    -(B1 + B2) ≤ x1 - x2 ∧ x1 - x2 ≤ B1 + B2 := by
  rw [CReal.sub_eq_add_neg]
  exact cr_sym_add2 h1
    ⟨CReal.neg_le_neg h2.2, by have h := CReal.neg_le_neg h2.1; rwa [CReal.neg_neg] at h⟩
private theorem cr_sym_swap {a b B : CReal} (h : -B ≤ a - b ∧ a - b ≤ B) :
    -B ≤ b - a ∧ b - a ≤ B :=
  ⟨by have h' := CReal.neg_le_neg h.2; rwa [cr_neg_sub] at h',
   by have h' := CReal.neg_le_neg h.1; rwa [CReal.neg_neg, cr_neg_sub] at h'⟩
private theorem cr_sym_lift {x B1 B2 : CReal} (h : -B1 ≤ x ∧ x ≤ B1) (hle : B1 ≤ B2) :
    -B2 ≤ x ∧ x ≤ B2 := ⟨CReal.le_trans (CReal.neg_le_neg hle) h.1, CReal.le_trans h.2 hle⟩
private theorem cr_sub_tele3 (a b c d : CReal) : a - d = (a - b) + (b - c) - (d - c) := by
  simp only [CReal.sub_eq_add_neg, CReal.neg_add, CReal.neg_neg]
  rw [show a + -b + (b + -c) + (-d + c) = a + -d + (b + -b) + (c + -c) by ac_rfl,
    CReal.add_neg_cancel, CReal.add_neg_cancel, CReal.add_zero, CReal.add_zero]

private theorem cc_add_comm (a b : CComplex) : a + b = b + a := CComplex.cAdd_comm a b
private theorem cc_add_assoc {a b c : CComplex} : a + b + c = a + (b + c) :=
  CComplex.cAdd_assoc a b c
private theorem cc_mul_comm (a b : CComplex) : a * b = b * a := CComplex.cMul_comm a b
private theorem cc_mul_assoc {a b c : CComplex} : a * b * c = a * (b * c) :=
  CComplex.cMul_assoc a b c
private theorem cc_mul_add {a b c : CComplex} : a * (b + c) = a * b + a * c :=
  CComplex.cMul_cAdd a b c
private theorem cc_add_mul {a b c : CComplex} : (a + b) * c = a * c + b * c :=
  CComplex.cAdd_cMul a b c
private theorem cc_mul_sub {a b c : CComplex} : a * (b - c) = a * b - a * c :=
  CComplex.cMul_cSub a b c
private theorem cc_sub_mul (a b c : CComplex) : (a - b) * c = a * c - b * c :=
  CComplex.cSub_cMul a b c
private theorem cc_sub_eq_add_neg {a b : CComplex} : a - b = a + -b :=
  CComplex.cSub_eq_cAdd_cNeg a b
private theorem cc_mul_neg {a b : CComplex} : a * -b = -(a * b) := CComplex.cMul_cNeg a b
private theorem cc_neg_mul {a b : CComplex} : -a * b = -(a * b) := CComplex.cNeg_cMul a b
private theorem cc_mul_inv_cancel {z : CComplex} (hz : z ≠ (0, 0)) : z * CComplex.cInv z = 1 :=
  CComplex.cMul_cInv_cancel hz
private theorem cc_inv_mul_cancel {z : CComplex} (hz : z ≠ (0, 0)) : CComplex.cInv z * z = 1 :=
  CComplex.cInv_cMul_cancel hz
private theorem cc_add_zero (z : CComplex) : z + 0 = z := CComplex.cAdd_zero z
private theorem cc_zero_add (z : CComplex) : 0 + z = z := CComplex.zero_cAdd z
private theorem cc_mul_zero (z : CComplex) : z * 0 = 0 := CComplex.cMul_zero z
private theorem cc_zero_mul (z : CComplex) : 0 * z = 0 := CComplex.zero_cMul z
private theorem cc_mul_one (z : CComplex) : z * 1 = z := CComplex.cMul_one z
private theorem cc_one_mul (z : CComplex) : 1 * z = z := CComplex.one_cMul z
private theorem cc_add_neg (z : CComplex) : z + -z = 0 := CComplex.cAdd_cNeg z
private theorem cc_neg_add_cancel (z : CComplex) : -z + z = 0 := cc_add_comm (-z) z ▸ cc_add_neg z
private theorem cc_sub_self (z : CComplex) : z - z = 0 := cc_sub_eq_add_neg ▸ cc_add_neg z
private theorem cc_sub_zero (z : CComplex) : z - 0 = z :=
  Prod.ext (CReal.sub_zero _) (CReal.sub_zero _)
private theorem cc_neg_zero : -(0 : CComplex) = 0 := Prod.ext CReal.neg_zero CReal.neg_zero
private theorem cc_neg_one_mul (z : CComplex) : (-1 : CComplex) * z = -z := by
  rw [cc_neg_mul, cc_one_mul]
private theorem cc_add_sub_cancel (a b : CComplex) : a + b - b = a := by
  rw [cc_sub_eq_add_neg, cc_add_assoc, cc_add_neg, cc_add_zero]
private theorem cc_sub_add_cancel (a b : CComplex) : a - b + b = a := by
  rw [cc_sub_eq_add_neg, cc_add_assoc, cc_neg_add_cancel, cc_add_zero]
private theorem cc_eq_of_sub_eq_zero {a b : CComplex} (h : a - b = 0) : a = b := by
  have h1 := congrArg (· + b) h; rwa [cc_sub_add_cancel, cc_zero_add] at h1
private theorem cc_eq_of_add_neg_eq_zero {a b : CComplex} (h : a + -b = 0) : a = b :=
  cc_eq_of_sub_eq_zero (by rwa [cc_sub_eq_add_neg])
private theorem cc_neg_add (a b : CComplex) : -(a + b) = -a + -b :=
  Prod.ext (CReal.neg_add _ _) (CReal.neg_add _ _)
private theorem cc_neg_neg (a : CComplex) : - -a = a :=
  Prod.ext (CReal.neg_neg _) (CReal.neg_neg _)

/-! ## 1. Reference Definition Bridges (`Ref/Ca` ↔ `Ref/Poly` / `Spec/Arb`) -/

public section

theorem evalZPolyC_eq_evalZPolyComplex (P : FmpzPoly) (z : CComplex) :
    evalZPolyC P z = evalZPolyComplex P z := by
  induction P with
  | nil => rfl
  | cons _ _ ih =>
    unfold evalZPolyC evalZPolyComplex evalComplexPoly; simp only [List.map_cons]; rw [ih]; rfl

theorem evalQPolyC_eq_evalQPolyComplex (P : FmpqPoly) (z : CComplex) :
    evalQPolyC P z = evalQPolyComplex P z := by
  induction P with
  | nil => rfl
  | cons _ _ ih =>
    unfold evalQPolyC evalQPolyComplex evalComplexPoly; simp only [List.map_cons]; rw [ih]; rfl

theorem caComplexInv_eq_cComplexInv (z : CComplex) : caComplexInv z = cComplexInv z := by
  unfold caComplexInv cComplexInv; simp only [CReal.div_eq_mul_inv]

theorem caComplexDiv_eq_cComplexDiv (z w : CComplex) : caComplexDiv z w = cComplexDiv z w := by
  unfold caComplexDiv cComplexDiv; rw [caComplexInv_eq_cComplexInv]

theorem caComplexAbs_eq_cComplexAbs (z : CComplex) : caComplexAbs z = cComplexAbs z := rfl

theorem caComplexSqrt_eq_cComplexSqrt (z : CComplex) : caComplexSqrt z = cComplexSqrt z := rfl

theorem cComplexPow_eq_cPow (z : CComplex) (n : Nat) : cComplexPow z n = z ^ n := by
  induction n with
  | zero => rfl
  | succ k ih => change cComplexPow z k * z = z * z ^ k; rw [ih, cc_mul_comm]

theorem cComplexInv_eq_cInv (z : CComplex) : cComplexInv z = CComplex.cInv z := by
  unfold cComplexInv CComplex.cInv CComplex.normSq; simp only [CReal.div_eq_mul_inv]

theorem cComplexDiv_eq_cDiv (z w : CComplex) : cComplexDiv z w = CComplex.cDiv z w := by
  unfold cComplexDiv CComplex.cDiv; rw [cComplexInv_eq_cInv]

theorem zPolyPrimitivePart_root_iff {P : FmpzPoly} (z : CComplex) :
    evalZPolyComplex (zPolyPrimitivePart P) z = (0, 0) ↔ evalZPolyComplex P z = (0, 0) := by
  by_cases hN : zPolyNormalise P = []
  · rw [show zPolyPrimitivePart P = [] by unfold zPolyPrimitivePart; rw [hN],
      show evalZPolyComplex P z = (0, 0) by rw [← evalZPolyComplex_normalise, hN]; rfl]; rfl
  · have hsc := zPolyScale_content_primitivePart P; dsimp only at hsc
    let d : Int := if zPolyLead P < 0 then -(zPolyContent P : Int) else (zPolyContent P : Int)
    have hcpos := zPolyContent_pos hN
    have hdnz : d ≠ 0 := by
      dsimp only [d]; split
      · intro h0; exact Nat.ne_of_gt hcpos (Int.ofNat.inj (Int.neg_eq_zero.mp h0))
      · intro h0; exact Nat.ne_of_gt hcpos (Int.ofNat.inj h0)
    have hev : CComplex.ofRat (d : Rat) * evalZPolyComplex (zPolyPrimitivePart P) z =
        evalZPolyComplex P z := by rw [← evalZPolyComplex_scale, hsc, evalZPolyComplex_normalise]
    have hdC : CComplex.ofRat (d : Rat) ≠ (0, 0) := fun h0 =>
      hdnz (Rat.intCast_inj.mp (show (d : Rat) = ((0 : Int) : Rat) from
        CReal.ofRat_inj.mp (congrArg Prod.fst h0)))
    exact ⟨fun h0 => by rw [← hev, h0]; exact cc_mul_zero _,
      fun h0 => (CComplex.cMul_eq_zero_iff.mp (by rwa [← hev] at h0)).resolve_left hdC⟩

theorem zPolyPrimitivePart_ne_nil {P : FmpzPoly} (hnorm : zPolyIsNormal P) (hne : P ≠ []) :
    zPolyPrimitivePart P ≠ [] :=
  (zPolyPrimitivePart_props (by rw [← hnorm]; exact hne)).1.2.1

/-! ## 2. Layer 1 Ball-Geometry Soundness -/

theorem qqbar_arb_contains_sound {bo bi : RatBall} {dm em rad1 : Rat}
    (hcov : ArfRatErrCovers (bi.mid - bo.mid) (.finite dm) (some em))
    (hr1 : dm.abs + em + bi.rad ≤ rad1) (hle : rad1 ≤ bo.rad) :
    ∀ r : CReal, CReal.inBall r bi → CReal.inBall r bo := by
  have hdiff := r_arf_sym hcov; have hrad := Rat.le_trans hr1 hle
  intro r ⟨hrlo, hrhi⟩
  have h1 : bo.mid - bo.rad ≤ bi.mid - bi.rad := by
    have h' := Rat.add_le_add_right (c := bo.mid - bi.rad - bo.rad).mpr (r_add_le hdiff.1 hrad)
    rwa [show -(dm.abs + em) + (dm.abs + em + bi.rad) + (bo.mid - bi.rad - bo.rad) =
          bo.mid - bo.rad by
        simp only [Rat.sub_eq_add_neg, Rat.neg_add]
        rw [show -dm.abs + -em + (dm.abs + em + bi.rad) + (bo.mid + -bi.rad + -bo.rad) =
            bo.mid + -bo.rad + (dm.abs + -dm.abs) + (em + -em) + (bi.rad + -bi.rad) by ac_rfl,
          Rat.add_neg_cancel, Rat.add_neg_cancel, Rat.add_neg_cancel, Rat.add_zero, Rat.add_zero,
          Rat.add_zero],
      show bi.mid - bo.mid + bo.rad + (bo.mid - bi.rad - bo.rad) = bi.mid - bi.rad by
        simp only [Rat.sub_eq_add_neg]
        rw [show bi.mid + -bo.mid + bo.rad + (bo.mid + -bi.rad + -bo.rad) =
            bi.mid + -bi.rad + (bo.mid + -bo.mid) + (bo.rad + -bo.rad) by ac_rfl,
          Rat.add_neg_cancel, Rat.add_neg_cancel, Rat.add_zero, Rat.add_zero]] at h'
  have h2 : bi.mid + bi.rad ≤ bo.mid + bo.rad := by
    have h := Rat.add_le_add_right (c := bo.mid).mpr
      (Rat.le_trans (r_add_le hdiff.2 Rat.le_refl) hrad)
    rwa [show bi.mid - bo.mid + bi.rad + bo.mid = bi.mid + bi.rad by
      rw [Rat.sub_eq_add_neg, show bi.mid + -bo.mid + bi.rad + bo.mid =
          bi.mid + bi.rad + (bo.mid + -bo.mid) by ac_rfl, Rat.add_neg_cancel, Rat.add_zero],
      Rat.add_comm bo.rad] at h
  exact ⟨CReal.le_trans ((CReal.ofRat_le_iff _ _).mpr h1) hrlo,
         CReal.le_trans hrhi ((CReal.ofRat_le_iff _ _).mpr h2)⟩

theorem qqbar_arb_hull_sound {bx by_ : RatBall} {sVal dVal eSum eDiff rOut : Rat}
    (hSum : ArfRatErrCovers (bx.mid + by_.mid) (.finite sVal) (some eSum))
    (hDiff : ArfRatErrCovers (bx.mid - by_.mid) (.finite dVal) (some eDiff))
    (hr : max bx.rad by_.rad + (dVal.abs + eDiff) * (1 / 2) + eSum * (1 / 2) ≤ rOut)
    (hr_nn : 0 ≤ rOut) :
    let bOut : RatBall := ⟨sVal * (1 / 2), rOut, hr_nn⟩
    (∀ r : CReal, CReal.inBall r bx → CReal.inBall r bOut) ∧
    (∀ r : CReal, CReal.inBall r by_ → CReal.inBall r bOut) := by
  obtain ⟨_, hsLo, hsHi⟩ := hSum; have h1 := r_arf_sym hDiff
  obtain ⟨hhalfX, hhalfY⟩ := r_mul_half_both hsLo hsHi h1.1 h1.2
  let w := (dVal.abs + eDiff) * (1 / 2) + eSum * (1 / 2)
  have hstep : ∀ {b : RatBall}, b.rad ≤ max bx.rad by_.rad →
      (sVal * (1 / 2) - w ≤ b.mid ∧ b.mid ≤ sVal * (1 / 2) + w) →
      ∀ r : CReal, CReal.inBall r b → CReal.inBall r ⟨sVal * (1 / 2), rOut, hr_nn⟩ := by
    intro b hbm hm r ⟨hlo, hhi⟩
    have hr' : b.rad + w ≤ rOut := by
      dsimp only [w]; rw [← Rat.add_assoc]
      exact Rat.le_trans (r_add_le (r_add_le hbm Rat.le_refl) Rat.le_refl) hr
    have hL : sVal * (1 / 2) - rOut ≤ b.mid - b.rad := by
      have h' := r_sub_le_sub (Rat.le_refl (a := sVal * (1 / 2))) hr'
      rw [show sVal * (1 / 2) - (b.rad + w) = sVal * (1 / 2) - w - b.rad by
        simp only [Rat.sub_eq_add_neg, Rat.neg_add]; ac_rfl] at h'
      exact Rat.le_trans h' (r_sub_le_sub hm.1 Rat.le_refl)
    have hU : b.mid + b.rad ≤ sVal * (1 / 2) + rOut := by
      have h' := r_add_le (Rat.le_refl (a := sVal * (1 / 2))) hr'
      rw [show sVal * (1 / 2) + (b.rad + w) = sVal * (1 / 2) + w + b.rad by ac_rfl] at h'
      exact Rat.le_trans (r_add_le hm.2 Rat.le_refl) h'
    exact ⟨CReal.le_trans ((CReal.ofRat_le_iff _ _).mpr hL) hlo,
           CReal.le_trans hhi ((CReal.ofRat_le_iff _ _).mpr hU)⟩
  exact ⟨hstep (r_le_max_left _ _) hhalfX, hstep (r_le_max_right _ _) hhalfY⟩

theorem qqbar_arb_intersect_sound {bx by_ : RatBall}
    {loM hiM eLo eHi mid2 dif2 eMid eDif rCand : Rat}
    (hlo : loM - eLo ≤ bx.mid - bx.rad ∨ loM - eLo ≤ by_.mid - by_.rad)
    (hhi : bx.mid + bx.rad ≤ hiM + eHi ∨ by_.mid + by_.rad ≤ hiM + eHi)
    (heLo : 0 ≤ eLo) (heHi : 0 ≤ eHi)
    (hSum : ArfRatErrCovers (loM + hiM) (.finite mid2) (some eMid))
    (hDif : ArfRatErrCovers (hiM - loM) (.finite dif2) (some eDif))
    (hr : (dif2.abs + eDif) * (1 / 2) + eLo + eHi + eMid * (1 / 2) ≤ rCand)
    (hr_nn : 0 ≤ rCand) :
    let bCand : RatBall := ⟨mid2 * (1 / 2), rCand, hr_nn⟩
    ∀ r : CReal, CReal.inBall r bx → CReal.inBall r by_ → CReal.inBall r bCand := by
  obtain ⟨_, hsLo, hsHi⟩ := hSum; have h1 := r_arf_sym hDif
  obtain ⟨hhiP, hloP⟩ := r_mul_half_both (Rat.add_comm loM hiM ▸ hsLo)
    (Rat.add_comm loM hiM ▸ hsHi) h1.1 h1.2
  let w := (dif2.abs + eDif) * (1 / 2) + eMid * (1 / 2)
  dsimp only; intro r ⟨hxl, hxu⟩ ⟨hyl, hyu⟩
  have hrLo : CReal.ofRat (loM - eLo) ≤ r :=
    hlo.elim (fun h => CReal.le_trans ((CReal.ofRat_le_iff _ _).mpr h) hxl)
      (fun h => CReal.le_trans ((CReal.ofRat_le_iff _ _).mpr h) hyl)
  have hrHi : r ≤ CReal.ofRat (hiM + eHi) :=
    hhi.elim (fun h => CReal.le_trans hxu ((CReal.ofRat_le_iff _ _).mpr h))
      (fun h => CReal.le_trans hyu ((CReal.ofRat_le_iff _ _).mpr h))
  have hL : mid2 * (1 / 2) - rCand ≤ loM - eLo := by
    have h2 : w + eLo ≤ rCand := by
      have h'' := Rat.le_trans
        (r_add_le (r_self_le_add heHi) (Rat.le_refl (a := eMid * (1 / 2)))) hr
      rwa [show (dif2.abs + eDif) * (1 / 2) + eLo + eMid * (1 / 2) = w + eLo by
        dsimp [w]; ac_rfl] at h''
    have h3 := r_sub_le_sub (Rat.le_refl (a := mid2 * (1 / 2))) h2
    rw [show mid2 * (1 / 2) - (w + eLo) = mid2 * (1 / 2) - w - eLo by
      simp only [Rat.sub_eq_add_neg, Rat.neg_add]; ac_rfl] at h3
    exact Rat.le_trans h3 (r_sub_le_sub hloP.1 Rat.le_refl)
  have hU : hiM + eHi ≤ mid2 * (1 / 2) + rCand := by
    have h2 : w + eHi ≤ rCand := by
      have h'' := Rat.le_trans (r_add_le (r_add_le (r_self_le_add heLo) (Rat.le_refl (a := eHi)))
        (Rat.le_refl (a := eMid * (1 / 2)))) hr
      rwa [show (dif2.abs + eDif) * (1 / 2) + eHi + eMid * (1 / 2) = w + eHi by
        dsimp [w]; ac_rfl] at h''
    exact Rat.le_trans (r_add_le hhiP.2 Rat.le_refl)
      (by rw [Rat.add_assoc]; exact r_add_le Rat.le_refl h2)
  exact ⟨CReal.le_trans ((CReal.ofRat_le_iff _ _).mpr hL) hrLo,
         CReal.le_trans hrHi ((CReal.ofRat_le_iff _ _).mpr hU)⟩

/-! ## 3. Layer 2 Horner Top-Down Evaluation, Cauchy Completeness, & Krawczyk Banach Proof -/

/-- Exact top-down Horner suffix accumulator `∑_{j=i}^{d} c_j' z^{j-i}` matching
`qqbar_eval_poly_core` (`isDeriv = false` for `P`, `isDeriv = true` for `P'`). -/
@[expose] def hornerSuffix (P : FmpzPoly) (isDeriv : Bool) (i : Nat) (z : CComplex) : CComplex :=
  match P.drop i with
  | [] => (0, 0)
  | cs =>
    if isDeriv then evalZPolyComplex (zPolyDerivAux i cs) z
    else evalZPolyComplex cs z

theorem hornerSuffix_top {P : FmpzPoly} {isDeriv : Bool} {z : CComplex}
    (hlen : (if isDeriv then 1 else 0) < P.length) :
    let d := P.length - 1
    let c := P.getD d 0
    hornerSuffix P isDeriv d z =
      if isDeriv then CComplex.ofRat (((c * (d : Int)) : Int) : Rat)
      else CComplex.ofRat (c : Rat) := by
  dsimp only
  have hpos : 0 < P.length := by
    cases isDeriv; simpa using hlen; exact Nat.lt_trans Nat.zero_lt_one (by simpa using hlen)
  have hlt := Nat.sub_lt hpos Nat.zero_lt_one
  have hdrop : P.drop (P.length - 1) = [P.getD (P.length - 1) 0] := by
    rw [list_getD_lt hlt]
    apply List.ext_getElem (by simp [List.length_drop, Nat.sub_sub_self hpos])
    intro k _ hk2; have hk0 := Nat.lt_one_iff.mp (by simpa using hk2); subst hk0; simp
  unfold hornerSuffix; rw [hdrop]
  cases isDeriv
  · simp only [Bool.false_eq_true, ↓reduceIte]
    change CComplex.ofRat ((P.getD (P.length - 1) 0 : Int) : Rat) + z * 0 = _
    rw [cc_mul_zero, cc_add_zero]
  · simp only [↓reduceIte, zPolyDerivAux]
    change CComplex.ofRat (((((P.length - 1 : Nat) : Int) * P.getD (P.length - 1) 0) : Int) : Rat)
      + z * 0 = _
    rw [Int.mul_comm, cc_mul_zero, cc_add_zero]

theorem hornerSuffix_step {P : FmpzPoly} {isDeriv : Bool} {i : Nat} {z : CComplex}
    (hi : i + 1 < P.length) :
    let ci := P.getD i 0
    let cTerm : Int := if isDeriv then ci * (i : Int) else ci
    hornerSuffix P isDeriv i z =
      hornerSuffix P isDeriv (i + 1) z * z + CComplex.ofRat (cTerm : Rat) := by
  dsimp only; have hilt := Nat.lt_of_succ_lt hi
  have hdrop : P.drop i = P.getD i 0 :: P.drop (i + 1) := by
    rw [list_getD_lt hilt, List.drop_eq_getElem_cons hilt]
  have hdropNe : P.drop (i + 1) ≠ [] := fun h0 => by
    have hlen := congrArg List.length h0; rw [List.length_drop, List.length_nil] at hlen
    exact Nat.ne_of_gt (Nat.sub_pos_of_lt hi) hlen
  unfold hornerSuffix; rw [hdrop]
  cases hrest : P.drop (i + 1) with
  | nil => exact absurd hrest hdropNe
  | cons b bs =>
    cases isDeriv
    · simp only [Bool.false_eq_true, ↓reduceIte]
      change CComplex.ofRat ((P.getD i 0 : Int) : Rat) + z * evalZPolyComplex (b :: bs) z =
        evalZPolyComplex (b :: bs) z * z + CComplex.ofRat ((P.getD i 0 : Int) : Rat)
      rw [cc_add_comm, cc_mul_comm]
    · simp only [↓reduceIte, zPolyDerivAux]
      change CComplex.ofRat ((((i : Int) * P.getD i 0) : Int) : Rat) +
          z * evalZPolyComplex (zPolyDerivAux (i + 1) (b :: bs)) z =
        evalZPolyComplex (zPolyDerivAux (i + 1) (b :: bs)) z * z +
          CComplex.ofRat (((P.getD i 0 * (i : Int)) : Int) : Rat)
      rw [Int.mul_comm (P.getD i 0) (i : Int), cc_add_comm, cc_mul_comm]

theorem hornerSuffix_zero_false (P : FmpzPoly) (z : CComplex) :
    hornerSuffix P false 0 z = evalZPolyComplex P z := by
  unfold hornerSuffix; simp only [List.drop_zero, Bool.false_eq_true, ↓reduceIte]
  cases P <;> rfl

theorem hornerSuffix_one_true (P : FmpzPoly) (z : CComplex) :
    hornerSuffix P true 1 z = evalZPolyComplex (zPolyDeriv P) z := by
  unfold hornerSuffix
  cases P with
  | nil => rfl
  | cons _ cs =>
    simp only [List.drop_succ_cons, List.drop_zero, zPolyDeriv, evalZPolyComplex_normalise]
    cases cs with
    | nil => rfl
    | cons _ _ => simp only [↓reduceIte]

/-! ### Shared `twoPowInv`, Boundedness, Continuity, & Banach Fixed-Point Helpers -/

private theorem twoPowInv_zero_aux : twoPowInv 0 = 1 := by
  unfold twoPowInv; rw [Rat.pow_zero, Rat.div_def, Rat.one_mul]
  have h := Rat.mul_inv_cancel (1 : Rat) (by decide); rwa [Rat.one_mul] at h

private theorem twoPowInv_pos_aux (n : Nat) : (0 : Rat) < twoPowInv n := by
  unfold twoPowInv; rw [Rat.div_def, Rat.one_mul]
  exact Rat.inv_pos.mpr (Rat.pow_pos (by decide))

private theorem twoPowInv_succ_aux (n : Nat) : twoPowInv (n + 1) = twoPowInv n / 2 := by
  unfold twoPowInv; rw [Rat.pow_succ, Rat.div_def, Rat.div_def, Rat.div_def, Rat.inv_mul_rev]
  ac_rfl

private theorem twoPowInv_add_self_aux (n : Nat) :
    twoPowInv (n + 1) + twoPowInv (n + 1) = twoPowInv n := by
  rw [twoPowInv_succ_aux, Rat.div_def, ← r_two_mul,
    show 2 * (twoPowInv n * 2⁻¹) = twoPowInv n * (2 * 2⁻¹) by ac_rfl,
    Rat.mul_inv_cancel 2 r_two_ne, Rat.mul_one]

private theorem twoPowInv_anti_aux {m n : Nat} (h : m ≤ n) : twoPowInv n ≤ twoPowInv m := by
  induction h with
  | refl => exact Rat.le_refl
  | @step k _ ih =>
    have h1 := r_self_le_add (a := twoPowInv (k + 1)) (Rat.le_of_lt (twoPowInv_pos_aux (k + 1)))
    rw [twoPowInv_add_self_aux] at h1; exact Rat.le_trans h1 ih

private theorem cComplex_exists_rat_bound (x : CComplex) :
    ∃ B : Rat, 0 ≤ B ∧
      CReal.ofRat (-B) ≤ x.1 ∧ x.1 ≤ CReal.ofRat B ∧
      CReal.ofRat (-B) ≤ x.2 ∧ x.2 ≤ CReal.ofRat B := by
  obtain ⟨u1, hu1⟩ := Quotient.exists_rep x.1; obtain ⟨u2, hu2⟩ := Quotient.exists_rep x.2
  have hmk : ∀ (u : RegSeq) (B : Rat), (u.approx 0).abs + 1 ≤ B →
      CReal.ofRat (-B) ≤ Quotient.mk RegSeq.setoid u ∧
      Quotient.mk RegSeq.setoid u ≤ CReal.ofRat B := by
    intro u B hB
    have hb := CReal.inBall_of_approx u ⟨u.approx 0, 1, by decide⟩
      fun j => by dsimp only; rw [← twoPowInv_zero_aux, Rat.add_comm]; exact u.regular j 0
    have hs := r_abs_sym (u.approx 0)
    exact ⟨CReal.le_trans ((CReal.ofRat_le_iff _ _).mpr (Rat.le_trans (Rat.neg_le_neg hB)
        (by rw [Rat.neg_add, ← Rat.sub_eq_add_neg]; exact r_sub_le_sub hs.1 Rat.le_refl))) hb.1,
      CReal.le_trans hb.2
        ((CReal.ofRat_le_iff _ _).mpr (Rat.le_trans (r_add_le hs.2 Rat.le_refl) hB))⟩
  let B : Rat := max ((u1.approx 0).abs + 1) ((u2.approx 0).abs + 1)
  have h1 := hmk u1 B (r_le_max_left _ _); have h2 := hmk u2 B (r_le_max_right _ _)
  rw [hu1] at h1; rw [hu2] at h2
  exact ⟨B, Rat.le_trans (Rat.add_nonneg (Rat.abs_nonneg (x := u1.approx 0)) (by decide))
    (r_le_max_left _ _), h1.1, h1.2, h2.1, h2.2⟩

private theorem creal_mul_abs_bound {u v : CReal} {Bu Bv : Rat}
    (hu : CReal.ofRat (-Bu) ≤ u ∧ u ≤ CReal.ofRat Bu)
    (hv : CReal.ofRat (-Bv) ≤ v ∧ v ≤ CReal.ofRat Bv) :
    CReal.ofRat (-(Bu * Bv)) ≤ u * v ∧ u * v ≤ CReal.ofRat (Bu * Bv) := by
  have hBv : (0 : CReal) ≤ CReal.ofRat Bv := cr_nonneg_of_sym (CReal.ofRat_neg Bv ▸ hv.1) hv.2
  have hpos : ∀ {x y : CReal}, 0 ≤ x → x ≤ CReal.ofRat Bu →
      -CReal.ofRat Bv ≤ y → y ≤ CReal.ofRat Bv →
      -(CReal.ofRat Bu * CReal.ofRat Bv) ≤ x * y ∧ x * y ≤ CReal.ofRat Bu * CReal.ofRat Bv := by
    intro x y hx0 hxB hy1 hy2
    have h1 := CReal.mul_le_mul_of_nonneg_left hy1 hx0; rw [CReal.mul_neg] at h1
    have h3 := CReal.mul_le_mul_of_nonneg_right hxB hBv
    exact ⟨CReal.le_trans (CReal.neg_le_neg h3) h1,
      CReal.le_trans (CReal.mul_le_mul_of_nonneg_left hy2 hx0) h3⟩
  rw [CReal.ofRat_neg, CReal.ofRat_mul]; rw [CReal.ofRat_neg] at hu hv
  rcases CReal.le_total 0 u with hu0 | hu0
  · exact hpos hu0 hu.2 hv.1 hv.2
  · have h := hpos (cr_neg_nonneg hu0)
      (by have h' := CReal.neg_le_neg hu.1; rwa [CReal.neg_neg] at h')
      (CReal.neg_le_neg hv.2) (by have h' := CReal.neg_le_neg hv.1; rwa [CReal.neg_neg] at h')
    rwa [CReal.neg_mul, CReal.mul_neg, CReal.neg_neg] at h

private theorem evalComplexPoly_bound_near (l : List CComplex) (z : CComplex) :
    ∃ B : Rat, 0 ≤ B ∧ ∀ n : Nat,
      let v := evalComplexPoly l (z + (CReal.ofRat (twoPowInv n), 0))
      CReal.ofRat (-B) ≤ v.1 ∧ v.1 ≤ CReal.ofRat B ∧
      CReal.ofRat (-B) ≤ v.2 ∧ v.2 ≤ CReal.ofRat B := by
  obtain ⟨Bz, hBz, hz1, hz2, hz3, hz4⟩ := cComplex_exists_rat_bound z
  induction l with
  | nil =>
    refine ⟨0, Rat.le_refl, fun _ => ?_⟩
    change CReal.ofRat (-0) ≤ (0 : CReal) ∧ (0 : CReal) ≤ CReal.ofRat 0 ∧
      CReal.ofRat (-0) ≤ (0 : CReal) ∧ (0 : CReal) ≤ CReal.ofRat 0
    rw [Rat.neg_zero, CReal.ofRat_zero]
    exact ⟨CReal.le_refl _, CReal.le_refl _, CReal.le_refl _, CReal.le_refl _⟩
  | cons a as ihas =>
    obtain ⟨Ba, hBa, ha1, ha2, ha3, ha4⟩ := cComplex_exists_rat_bound a
    obtain ⟨Bs, hBs, hs⟩ := ihas
    refine ⟨Ba + 2 * (Bz + 1) * Bs, Rat.add_nonneg hBa (Rat.mul_nonneg
      (Rat.mul_nonneg (by decide) (Rat.add_nonneg hBz (by decide))) hBs), fun n => ?_⟩
    have hsn := hs n; dsimp only at hsn ⊢
    have hloB : -CReal.ofRat Bz + -1 ≤ -CReal.ofRat Bz := by
      rw [← CReal.sub_eq_add_neg]; exact cr_sub_le_self CReal.zero_lt_one.1
    have h1 : CReal.ofRat (-(Bz + 1)) ≤ z.1 + CReal.ofRat (twoPowInv n) ∧
        z.1 + CReal.ofRat (twoPowInv n) ≤ CReal.ofRat (Bz + 1) := by
      rw [CReal.ofRat_neg, CReal.ofRat_add, CReal.neg_add, CReal.ofRat_one]
      rw [CReal.ofRat_neg] at hz1
      exact ⟨CReal.le_trans hloB (CReal.le_trans hz1
          (cr_self_le_add ((CReal.ofRat_le_iff 0 _).mpr (Rat.le_of_lt (twoPowInv_pos_aux n))))),
        cr_add_le hz2 ((CReal.ofRat_le_iff _ 1).mpr
          (twoPowInv_zero_aux ▸ twoPowInv_anti_aux (Nat.zero_le n)))⟩
    have h2 : CReal.ofRat (-(Bz + 1)) ≤ z.2 + 0 ∧ z.2 + 0 ≤ CReal.ofRat (Bz + 1) := by
      rw [CReal.add_zero, CReal.ofRat_neg, CReal.ofRat_add, CReal.neg_add, CReal.ofRat_one]
      rw [CReal.ofRat_neg] at hz3
      exact ⟨CReal.le_trans hloB hz3, CReal.le_trans hz4 (cr_self_le_add CReal.zero_lt_one.1)⟩
    have m1 := creal_mul_abs_bound h1 ⟨hsn.1, hsn.2.1⟩
    have m2 := creal_mul_abs_bound h2 ⟨hsn.2.2.1, hsn.2.2.2⟩
    have m3 := creal_mul_abs_bound h1 ⟨hsn.2.2.1, hsn.2.2.2⟩
    have m4 := creal_mul_abs_bound h2 ⟨hsn.1, hsn.2.1⟩
    rw [CReal.ofRat_neg] at ha1 ha3 m1 m2 m3 m4
    have hsum1 : CReal.ofRat (Ba + 2 * (Bz + 1) * Bs) =
        CReal.ofRat Ba + (CReal.ofRat ((Bz + 1) * Bs) + CReal.ofRat ((Bz + 1) * Bs)) := by
      rw [← CReal.ofRat_add, ← CReal.ofRat_add, Rat.mul_assoc 2, r_two_mul]
    change CReal.ofRat (-(Ba + 2 * (Bz + 1) * Bs)) ≤
        a.1 + ((z.1 + CReal.ofRat (twoPowInv n)) * _ - (z.2 + 0) * _) ∧
      a.1 + ((z.1 + CReal.ofRat (twoPowInv n)) * _ - (z.2 + 0) * _) ≤
        CReal.ofRat (Ba + 2 * (Bz + 1) * Bs) ∧
      CReal.ofRat (-(Ba + 2 * (Bz + 1) * Bs)) ≤
        a.2 + ((z.1 + CReal.ofRat (twoPowInv n)) * _ + (z.2 + 0) * _) ∧
      a.2 + ((z.1 + CReal.ofRat (twoPowInv n)) * _ + (z.2 + 0) * _) ≤
        CReal.ofRat (Ba + 2 * (Bz + 1) * Bs)
    rw [CReal.ofRat_neg, hsum1]
    have hre := cr_sym_add2 ⟨ha1, ha2⟩ (cr_sym_sub2 m1 m2)
    have him := cr_sym_add2 ⟨ha3, ha4⟩ (cr_sym_add2 m3 m4)
    exact ⟨hre.1, hre.2, him.1, him.2⟩

private def cRuffini : List CComplex → CComplex → List CComplex
  | [], _ => []
  | [_], _ => []
  | _ :: d :: ds, r => evalComplexPoly (d :: ds) r :: cRuffini (d :: ds) r

private theorem cRuffini_length (p : List CComplex) (r : CComplex) :
    (cRuffini p r).length = p.length - 1 := by
  induction p with
  | nil => rfl
  | cons _ cs ih =>
    cases cs with
    | nil => rfl
    | cons d ds =>
      simp only [cRuffini, List.length_cons, ih, Nat.add_sub_cancel]

private theorem cRuffini_eval (p : List CComplex) (r z : CComplex) :
    evalComplexPoly p z =
      (z - r) * evalComplexPoly (cRuffini p r) z + evalComplexPoly p r := by
  induction p with
  | nil => change (0 : CComplex) = (z - r) * 0 + 0; rw [cc_mul_zero, cc_add_zero]
  | cons c cs ih =>
    cases cs with
    | nil =>
      simp only [cRuffini, evalComplexPoly]
      change c + z * 0 = (z - r) * 0 + (c + r * 0)
      rw [cc_mul_zero, cc_mul_zero, cc_mul_zero, cc_add_zero, cc_zero_add]
    | cons d ds =>
      simp only [cRuffini, evalComplexPoly]
      change c + z * evalComplexPoly (d :: ds) z =
        (z - r) * (evalComplexPoly (d :: ds) r + z * evalComplexPoly (cRuffini (d :: ds) r) z) +
          (c + r * evalComplexPoly (d :: ds) r)
      rw [ih, cc_mul_add, cc_mul_add, cc_sub_mul z r (evalComplexPoly (d :: ds) r),
        cc_sub_eq_add_neg (a := z * evalComplexPoly (d :: ds) r)]
      rw [show (z * evalComplexPoly (d :: ds) r + -(r * evalComplexPoly (d :: ds) r)) +
            (z - r) * (z * evalComplexPoly (cRuffini (d :: ds) r) z) +
            (c + r * evalComplexPoly (d :: ds) r) =
          c + (z * ((z - r) * evalComplexPoly (cRuffini (d :: ds) r) z) +
            z * evalComplexPoly (d :: ds) r) +
            (r * evalComplexPoly (d :: ds) r + -(r * evalComplexPoly (d :: ds) r)) by ac_rfl,
        cc_add_neg, cc_add_zero]

private theorem evalComplexPoly_zero_at_limit {p : List CComplex} {z : CComplex}
    (h : ∀ n : Nat, evalComplexPoly p (z + (CReal.ofRat (twoPowInv n), 0)) = (0, 0)) :
    evalComplexPoly p z = (0, 0) := by
  obtain ⟨B, hB, hbd⟩ := evalComplexPoly_bound_near (cRuffini p z) z
  have hle : ∀ n : Nat,
      CReal.ofRat (-(B * twoPowInv n)) ≤ (evalComplexPoly p z).1 ∧
      (evalComplexPoly p z).1 ≤ CReal.ofRat (B * twoPowInv n) ∧
      CReal.ofRat (-(B * twoPowInv n)) ≤ (evalComplexPoly p z).2 ∧
      (evalComplexPoly p z).2 ≤ CReal.ofRat (B * twoPowInv n) := fun n => by
    have hrf := cRuffini_eval p z (z + (CReal.ofRat (twoPowInv n), 0))
    rw [h n] at hrf
    have hsub : z + (CReal.ofRat (twoPowInv n), 0) - z = (CReal.ofRat (twoPowInv n), 0) := by
      rw [cc_add_comm, cc_add_sub_cancel]
    rw [hsub] at hrf
    have hre := congrArg Prod.fst hrf; have him := congrArg Prod.snd hrf
    change 0 = (CReal.ofRat (twoPowInv n) * _ - 0 * _) + (evalComplexPoly p z).1 at hre
    change 0 = (CReal.ofRat (twoPowInv n) * _ + 0 * _) + (evalComplexPoly p z).2 at him
    rw [CReal.zero_mul, CReal.sub_zero] at hre; rw [CReal.zero_mul, CReal.add_zero] at him
    have hre' := cr_neg_eq_of_zero_eq_add hre
    have him' := cr_neg_eq_of_zero_eq_add him
    have h2 := hbd n; dsimp only at h2
    have ht := (CReal.ofRat_le_iff 0 _).mpr (Rat.le_of_lt (twoPowInv_pos_aux n))
    have hnn : ∀ q : Rat, -(CReal.ofRat (twoPowInv n) * CReal.ofRat q) =
        CReal.ofRat (twoPowInv n) * CReal.ofRat (-q) := fun q => by
      rw [CReal.ofRat_neg, CReal.mul_neg]
    rw [show CReal.ofRat (B * twoPowInv n) = CReal.ofRat (twoPowInv n) * CReal.ofRat B by
          rw [← CReal.ofRat_mul, Rat.mul_comm],
      show CReal.ofRat (-(B * twoPowInv n)) = CReal.ofRat (twoPowInv n) * CReal.ofRat (-B) by
          rw [← CReal.ofRat_mul, Rat.mul_neg, Rat.mul_comm], hre', him']
    exact ⟨hnn B ▸ CReal.neg_le_neg (CReal.mul_le_mul_of_nonneg_left h2.2.1 ht),
           (by simpa [Rat.neg_neg] using hnn (-B)) ▸
             CReal.neg_le_neg (CReal.mul_le_mul_of_nonneg_left h2.1 ht),
           hnn B ▸ CReal.neg_le_neg (CReal.mul_le_mul_of_nonneg_left h2.2.2.2 ht),
           (by simpa [Rat.neg_neg] using hnn (-B)) ▸
             CReal.neg_le_neg (CReal.mul_le_mul_of_nonneg_left h2.2.2.1 ht)⟩
  have hzero : ∀ {u : CReal},
      (∀ n, CReal.ofRat (-(B * twoPowInv n)) ≤ u ∧ u ≤ CReal.ofRat (B * twoPowInv n)) → u = 0 := by
    intro u hu
    exact CReal.le_antisymm
      (CReal.le_of_forall_add_twoPowInv hB fun n => by rw [CReal.zero_add]; exact (hu n).2)
      (CReal.le_of_forall_add_twoPowInv hB fun n => by
        have h1 := CReal.add_le_add_right (CReal.ofRat (B * twoPowInv n)) (hu n).1
        rwa [CReal.ofRat_neg, CReal.neg_add_cancel] at h1)
  exact Prod.ext (hzero fun n => ⟨(hle n).1, (hle n).2.1⟩)
    (hzero fun n => ⟨(hle n).2.2.1, (hle n).2.2.2⟩)

theorem creal_approx_rat (x : CReal) (n : Nat) :
    ∃ q : Rat, CReal.ofRat (-twoPowInv n) ≤ x - CReal.ofRat q ∧
      x - CReal.ofRat q ≤ CReal.ofRat (twoPowInv n) := by
  obtain ⟨u, hu⟩ := Quotient.exists_rep x
  refine ⟨u.approx n, cr_inBall_sub (h := Rat.le_of_lt (twoPowInv_pos_aux n)) ?_⟩
  rw [← hu]
  exact CReal.inBall_of_approx u _ fun m => by rw [Rat.add_comm]; exact u.regular m n

/-- **Cauchy Completeness of `CReal`:** any `twoPowInv`-Cauchy sequence converges in `CReal`. -/
theorem creal_cauchy_complete (x : Nat → CReal)
    (hcauchy : ∀ m n : Nat,
      CReal.ofRat (-(twoPowInv m + twoPowInv n)) ≤ x m - x n ∧
      x m - x n ≤ CReal.ofRat (twoPowInv m + twoPowInv n)) :
    ∃ L : CReal, ∀ n : Nat,
      CReal.ofRat (-(4 * twoPowInv n)) ≤ x n - L ∧
      x n - L ≤ CReal.ofRat (4 * twoPowInv n) := by
  let q : Nat → Rat := fun n => Classical.choose (creal_approx_rat (x (n + 1)) (n + 1))
  have hq : ∀ n : Nat,
      CReal.ofRat (-twoPowInv (n + 1)) ≤ x (n + 1) - CReal.ofRat (q n) ∧
      x (n + 1) - CReal.ofRat (q n) ≤ CReal.ofRat (twoPowInv (n + 1)) :=
    fun n => Classical.choose_spec (creal_approx_rat (x (n + 1)) (n + 1))
  let seq : RegSeq :=
    { approx := q
      regular := fun m n => by
        have hm := hq m; have hn := hq n; have hc := hcauchy (m + 1) (n + 1)
        rw [CReal.ofRat_neg] at hm hn hc
        have hsym := cr_sym_sub2 (cr_sym_add2 (cr_sym_swap hm) hc) (cr_sym_swap hn)
        rw [← cr_sub_tele3, ← CReal.ofRat_sub, ← CReal.ofRat_add, ← CReal.ofRat_add,
          ← CReal.ofRat_neg] at hsym
        have h1 := (CReal.ofRat_le_iff _ _).mp hsym.1; have h2 := (CReal.ofRat_le_iff _ _).mp hsym.2
        rw [show twoPowInv (m + 1) + (twoPowInv (m + 1) + twoPowInv (n + 1)) + twoPowInv (n + 1) =
            twoPowInv m + twoPowInv n by
              rw [show twoPowInv (m + 1) + (twoPowInv (m + 1) + twoPowInv (n + 1)) +
                    twoPowInv (n + 1) = (twoPowInv (m + 1) + twoPowInv (m + 1)) +
                    (twoPowInv (n + 1) + twoPowInv (n + 1)) by ac_rfl,
                twoPowInv_add_self_aux m, twoPowInv_add_self_aux n]] at h1 h2
        unfold Rat.abs; split
        · exact h2
        · have h := Rat.neg_le_neg h1; rwa [Rat.neg_neg] at h }
  refine ⟨Quotient.mk RegSeq.setoid seq, fun n => ?_⟩
  have hLn := cr_inBall_sub (CReal.inBall_of_approx seq
    ⟨q n, twoPowInv n, Rat.le_of_lt (twoPowInv_pos_aux n)⟩
    fun m => by rw [Rat.add_comm]; exact seq.regular m n)
  have hqn := hq n; have hcn := hcauchy n (n + 1); rw [CReal.ofRat_neg] at hLn hqn hcn
  have hsym := cr_sym_sub2 (cr_sym_add2 hcn hqn) hLn
  rw [← cr_sub_tele3 (x n) (x (n + 1)) (CReal.ofRat (q n)), ← CReal.ofRat_add,
    ← CReal.ofRat_add] at hsym
  have hbd : CReal.ofRat (twoPowInv n + twoPowInv (n + 1) + twoPowInv (n + 1) + twoPowInv n) ≤
      CReal.ofRat (4 * twoPowInv n) := by
    apply (CReal.ofRat_le_iff _ _).mpr
    rw [show twoPowInv n + twoPowInv (n + 1) + twoPowInv (n + 1) + twoPowInv n =
        twoPowInv n + (twoPowInv (n + 1) + twoPowInv (n + 1)) + twoPowInv n by ac_rfl,
      twoPowInv_add_self_aux n]
    have h34 : (3 : Rat) * twoPowInv n ≤ 4 * twoPowInv n :=
      Rat.mul_le_mul_of_nonneg_right (by decide) (Rat.le_of_lt (twoPowInv_pos_aux n))
    rwa [show (3 : Rat) * twoPowInv n = twoPowInv n + twoPowInv n + twoPowInv n by
      rw [← r_nadd 2 1 3 rfl, Rat.add_mul, Rat.one_mul, r_two_mul]] at h34
  rw [CReal.ofRat_neg]; exact cr_sym_lift hsym hbd

theorem rat_pow_lt_of_lt_one {q C ε : Rat} (hq0 : 0 ≤ q) (hq1 : q < 1)
    (hC : 0 ≤ C) (hε : 0 < ε) : ∃ k : Nat, C * q ^ k ≤ ε := by
  by_cases hqZ : q = 0
  · subst hqZ; refine ⟨1, ?_⟩; simp; exact Rat.le_of_lt hε
  have hqp : 0 < q := Rat.lt_of_le_of_ne hq0 (Ne.symm hqZ)
  let δ : Rat := (1 - q) / q
  have hδp : 0 < δ := by
    dsimp only [δ]; rw [Rat.div_def]; exact Rat.mul_pos (r_sub_pos hq1) (Rat.inv_pos.mpr hqp)
  have hbern : ∀ k : Nat, 1 + (k : Rat) * δ ≤ (1 + δ) ^ k := fun k => by
    induction k with
    | zero =>
      rw [Rat.pow_zero, show ((0 : Nat) : Rat) = 0 from rfl, Rat.zero_mul, Rat.add_zero]
      exact Rat.le_refl
    | succ j ih =>
      rw [Rat.pow_succ, Rat.natCast_add, show ((1 : Nat) : Rat) = 1 from rfl]
      have h1 := Rat.mul_le_mul_of_nonneg_right ih
        (Rat.add_nonneg (by decide : (0 : Rat) ≤ 1) (Rat.le_of_lt hδp))
      rw [show (1 + (j : Rat) * δ) * (1 + δ) = 1 + ((j : Rat) + 1) * δ + (j : Rat) * δ * δ by
        rw [Rat.mul_add, Rat.mul_one, Rat.add_mul 1, Rat.one_mul, Rat.add_mul (j : Rat) 1,
          Rat.one_mul]; ac_rfl] at h1
      exact Rat.le_trans (r_self_le_add (Rat.mul_nonneg (Rat.mul_nonneg (@Rat.natCast_nonneg j)
        (Rat.le_of_lt hδp)) (Rat.le_of_lt hδp))) h1
  have h1d : (1 + δ) * q = 1 := by
    dsimp only [δ]; rw [Rat.add_mul, Rat.one_mul, Rat.div_mul_cancel (Rat.ne_of_gt hqp),
      Rat.add_comm, Rat.sub_add_cancel]
  have hpowMul : ∀ k : Nat, (1 + δ) ^ k * q ^ k = 1 := fun k => by
    induction k with
    | zero => simp
    | succ j ih =>
      rw [Rat.pow_succ, Rat.pow_succ, show (1 + δ) ^ j * (1 + δ) * (q ^ j * q) =
        ((1 + δ) ^ j * q ^ j) * ((1 + δ) * q) by ac_rfl, ih, h1d, Rat.one_mul]
  let target : Rat := C / (ε * δ)
  have htnn : 0 ≤ target := by
    dsimp only [target]; rw [Rat.div_def]
    exact Rat.mul_nonneg hC (Rat.le_of_lt (Rat.inv_pos.mpr (Rat.mul_pos hε hδp)))
  let k : Nat := target.num.natAbs + 1
  have hk_ge : target ≤ (k : Rat) := by
    have h1 : target ≤ target * (target.den : Rat) := by
      have hden : (1 : Rat) ≤ (target.den : Rat) := Rat.natCast_le_natCast.mpr target.den_pos
      have := Rat.mul_le_mul_of_nonneg_left hden htnn; rwa [Rat.mul_one] at this
    rw [show target * (target.den : Rat) = (target.num : Rat) by
      conv => lhs; arg 1; rw [← Rat.mkRat_self target, Rat.mkRat_eq_div]
      exact Rat.div_mul_cancel (Rat.ne_of_gt (Rat.natCast_pos.mpr target.den_pos))] at h1
    have h2 : (target.num : Rat) ≤ (target.num.natAbs : Rat) := by
      rw [← Rat.intCast_natCast]; exact Rat.intCast_le_intCast.mpr Int.le_natAbs
    rw [show (k : Rat) = (target.num.natAbs : Rat) + 1 by dsimp only [k]; rw [Rat.natCast_add]; rfl]
    exact Rat.le_trans (Rat.le_trans h1 h2) (r_self_le_add (by decide))
  refine ⟨k, ?_⟩
  have hC_le : C ≤ ε * ((k : Rat) * δ) := by
    have hm := Rat.mul_le_mul_of_nonneg_right hk_ge (Rat.le_of_lt (Rat.mul_pos hε hδp))
    dsimp only [target] at hm; rw [Rat.div_mul_cancel (Rat.ne_of_gt (Rat.mul_pos hε hδp))] at hm
    rwa [show (k : Rat) * (ε * δ) = ε * ((k : Rat) * δ) by ac_rfl] at hm
  have hfin := Rat.mul_le_mul_of_nonneg_right (Rat.le_trans hC_le (Rat.mul_le_mul_of_nonneg_left
    (Rat.le_trans (by rw [Rat.add_comm]; exact r_self_le_add (by decide)) (hbern k))
    (Rat.le_of_lt hε))) (@Rat.pow_nonneg q k hq0)
  rwa [Rat.mul_assoc, hpowMul k, Rat.mul_one] at hfin

/-- `ℓ_∞` distance predicate `‖u - v‖_∞ ≤ B` on `CComplex`. -/
@[expose] def cInfDistLe (u v : CComplex) (B : CReal) : Prop :=
  -B ≤ u.1 - v.1 ∧ u.1 - v.1 ≤ B ∧ -B ≤ u.2 - v.2 ∧ u.2 - v.2 ≤ B

/-- **Zero-Mathlib Banach Fixed-Point Theorem on a Closed Complex Box.** -/
theorem banach_fixed_point_box {bRe bIm : RatBall} {g : CComplex → CComplex} {q : Rat}
    (hq0 : 0 ≤ q) (hq1 : q < 1)
    (hself : ∀ u : CComplex, AcbVal.contains u (.ball bRe, .ball bIm) →
      AcbVal.contains (g u) (.ball bRe, .ball bIm))
    (hcontr : ∀ (u v : CComplex) (B : CReal),
      AcbVal.contains u (.ball bRe, .ball bIm) →
      AcbVal.contains v (.ball bRe, .ball bIm) →
      cInfDistLe u v B → cInfDistLe (g u) (g v) (CReal.ofRat q * B)) :
    ∃ z : CComplex, AcbVal.contains z (.ball bRe, .ball bIm) ∧ g z = z := by
  let box : AcbVal := (.ball bRe, .ball bIm)
  let u0 : CComplex := (CReal.ofRat bRe.mid, CReal.ofRat bIm.mid)
  have hu0 : box.contains u0 :=
    ⟨⟨(CReal.ofRat_le_iff _ _).mpr (r_sub_le_self bRe.rad_nonneg),
      (CReal.ofRat_le_iff _ _).mpr (r_self_le_add bRe.rad_nonneg)⟩,
     ⟨(CReal.ofRat_le_iff _ _).mpr (r_sub_le_self bIm.rad_nonneg),
      (CReal.ofRat_le_iff _ _).mpr (r_self_le_add bIm.rad_nonneg)⟩⟩
  let iter : Nat → CComplex := fun k => Nat.rec u0 (fun _ acc => g acc) k
  have hiter_in : ∀ k : Nat, box.contains (iter k) := fun k => by
    induction k with
    | zero => exact hu0
    | succ j ih => exact hself (iter j) ih
  let D : Rat := 2 * max bRe.rad bIm.rad + 1
  have hD0 : 0 ≤ D :=
    Rat.add_nonneg (Rat.mul_nonneg (by decide) (Rat.le_trans bRe.rad_nonneg (r_le_max_left _ _)))
      (by decide)
  have hdist_iter : ∀ k n : Nat,
      cInfDistLe (iter (k + n)) (iter k) (CReal.ofRat (D * q ^ k)) := fun k => by
    induction k with
    | zero =>
      intro n; rw [Nat.zero_add, Rat.pow_zero, Rat.mul_one]
      have hu := hiter_in n; have hv := hiter_in 0
      have hcoord : ∀ {b : RatBall} {x y : CReal}, b.rad ≤ max bRe.rad bIm.rad →
          CReal.inBall x b → CReal.inBall y b → -CReal.ofRat D ≤ x - y ∧ x - y ≤ CReal.ofRat D := by
        intro b x y hbm hx hy
        have hxs := cr_inBall_sub hx; have hys := cr_inBall_sub hy
        rw [CReal.ofRat_neg] at hxs hys
        have hs := cr_sym_sub2 hxs hys
        rw [show x - CReal.ofRat b.mid - (y - CReal.ofRat b.mid) = x - y by
          simp only [CReal.sub_eq_add_neg, CReal.neg_add, CReal.neg_neg]
          rw [show x + -CReal.ofRat b.mid + (-y + CReal.ofRat b.mid) =
              x + -y + (CReal.ofRat b.mid + -CReal.ofRat b.mid) by ac_rfl,
            CReal.add_neg_cancel, CReal.add_zero]] at hs
        have h2r : CReal.ofRat b.rad + CReal.ofRat b.rad ≤ CReal.ofRat D := by
          rw [← CReal.ofRat_add, ← r_two_mul]
          exact (CReal.ofRat_le_iff _ _).mpr (Rat.le_trans
            (Rat.mul_le_mul_of_nonneg_left hbm (by decide)) (r_self_le_add (by decide)))
        exact ⟨CReal.le_trans (CReal.neg_le_neg h2r) hs.1, CReal.le_trans hs.2 h2r⟩
      have c1 := hcoord (r_le_max_left _ _) hu.1 hv.1
      have c2 := hcoord (r_le_max_right _ _) hu.2 hv.2
      exact ⟨c1.1, c1.2, c2.1, c2.2⟩
    | succ j ih =>
      intro n
      have hc := hcontr (iter (j + n)) (iter j) (CReal.ofRat (D * q ^ j))
        (hiter_in (j + n)) (hiter_in j) (ih n)
      rw [show iter (j + 1 + n) = g (iter (j + n)) by rw [Nat.add_right_comm]]
      rwa [show CReal.ofRat q * CReal.ofRat (D * q ^ j) = CReal.ofRat (D * q ^ (j + 1)) by
        rw [← CReal.ofRat_mul, Rat.pow_succ]; congr 1; ac_rfl] at hc
  have hexIdx : ∀ n : Nat, ∃ k : Nat, D * q ^ k ≤ twoPowInv n := fun n =>
    rat_pow_lt_of_lt_one hq0 hq1 hD0 (twoPowInv_pos_aux n)
  let idx : Nat → Nat := fun n => Classical.choose (hexIdx n)
  have hidx : ∀ n : Nat, D * q ^ (idx n) ≤ twoPowInv n :=
    fun n => Classical.choose_spec (hexIdx n)
  have hsub_cauchy : ∀ m n : Nat,
      cInfDistLe (iter (idx m)) (iter (idx n)) (CReal.ofRat (twoPowInv m + twoPowInv n)) := by
    intro m n
    have hm := (CReal.ofRat_le_iff 0 _).mpr (Rat.le_of_lt (twoPowInv_pos_aux m))
    have hn := (CReal.ofRat_le_iff 0 _).mpr (Rat.le_of_lt (twoPowInv_pos_aux n))
    have hlift : ∀ {u v : CComplex} {B1 B2 : CReal}, cInfDistLe u v B1 → B1 ≤ B2 →
        cInfDistLe u v B2 := fun h hle =>
      have a := cr_sym_lift ⟨h.1, h.2.1⟩ hle; have b := cr_sym_lift ⟨h.2.2.1, h.2.2.2⟩ hle
      ⟨a.1, a.2, b.1, b.2⟩
    have hsym_inf : ∀ {u v : CComplex} {B : CReal}, cInfDistLe u v B → cInfDistLe v u B := fun h =>
      have a := cr_sym_swap ⟨h.1, h.2.1⟩; have b := cr_sym_swap ⟨h.2.2.1, h.2.2.2⟩
      ⟨a.1, a.2, b.1, b.2⟩
    rcases Nat.le_total (idx m) (idx n) with hle | hle
    · obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hle
      exact hsym_inf (hlift (hd ▸ hdist_iter (idx m) d) (by
        rw [CReal.ofRat_add]
        exact CReal.le_trans ((CReal.ofRat_le_iff _ _).mpr (hidx m)) (cr_self_le_add hn)))
    · obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hle
      exact hlift (hd ▸ hdist_iter (idx n) d) (by
        rw [CReal.ofRat_add, CReal.add_comm]
        exact CReal.le_trans ((CReal.ofRat_le_iff _ _).mpr (hidx n)) (cr_self_le_add hm))
  obtain ⟨L1, hL1⟩ := creal_cauchy_complete (fun n => (iter (idx n)).1) fun m n =>
    ⟨by have := (hsub_cauchy m n).1; rwa [CReal.ofRat_neg], (hsub_cauchy m n).2.1⟩
  obtain ⟨L2, hL2⟩ := creal_cauchy_complete (fun n => (iter (idx n)).2) fun m n =>
    ⟨by have := (hsub_cauchy m n).2.2.1; rwa [CReal.ofRat_neg], (hsub_cauchy m n).2.2.2⟩
  let z : CComplex := (L1, L2)
  have hlim_ball : ∀ {b : RatBall} {f : Nat → CReal} {L : CReal},
      (∀ n, CReal.inBall (f n) b) →
      (∀ n, CReal.ofRat (-(4 * twoPowInv n)) ≤ f n - L ∧ f n - L ≤ CReal.ofRat (4 * twoPowInv n)) →
      CReal.inBall L b := fun hfb hfl =>
    ⟨CReal.le_of_forall_add_twoPowInv (C := 4) (by decide) fun n =>
        CReal.le_trans (hfb n).1 (cr_le_add_of_sub_le (hfl n).2),
      CReal.le_of_forall_add_twoPowInv (C := 4) (by decide) fun n =>
        CReal.le_trans (cr_le_add_of_sub_le (cr_sym_swap (CReal.ofRat_neg _ ▸ hfl n)).2)
          (CReal.add_le_add_right _ (hfb n).2)⟩
  have hz_in : box.contains z :=
    ⟨hlim_ball (fun n => (hiter_in (idx n)).1) hL1, hlim_ball (fun n => (hiter_in (idx n)).2) hL2⟩
  refine ⟨z, hz_in, ?_⟩
  have hgz : ∀ n : Nat, cInfDistLe (g z) z (CReal.ofRat (10 * twoPowInv n)) := fun n => by
    have hz_n : cInfDistLe (iter (idx n)) z (CReal.ofRat (4 * twoPowInv n)) :=
      ⟨CReal.ofRat_neg _ ▸ (hL1 n).1, (hL1 n).2, CReal.ofRat_neg _ ▸ (hL2 n).1, (hL2 n).2⟩
    have hg_n := hcontr (iter (idx n)) z (CReal.ofRat (4 * twoPowInv n))
      (hiter_in (idx n)) hz_in hz_n
    have hstep := hdist_iter (idx n) 1
    have hq4 : CReal.ofRat q * CReal.ofRat (4 * twoPowInv n) ≤ CReal.ofRat (4 * twoPowInv n) := by
      rw [← CReal.ofRat_mul]; exact (CReal.ofRat_le_iff _ _).mpr (by
        have h1 := Rat.mul_nonneg (by decide : (0 : Rat) ≤ 4) (Rat.le_of_lt (twoPowInv_pos_aux n))
        have h2 := Rat.mul_le_mul_of_nonneg_right (Rat.le_of_lt hq1) h1; rwa [Rat.one_mul] at h2)
    have hidxn := (CReal.ofRat_le_iff _ _).mpr (hidx n)
    have h9_10 : CReal.ofRat (4 * twoPowInv n) + CReal.ofRat (twoPowInv n) +
        CReal.ofRat (4 * twoPowInv n) ≤ CReal.ofRat (10 * twoPowInv n) := by
      rw [← CReal.ofRat_add, ← CReal.ofRat_add]; apply (CReal.ofRat_le_iff _ _).mpr
      rw [show 4 * twoPowInv n + twoPowInv n + 4 * twoPowInv n = 9 * twoPowInv n by
        rw [show 4 * twoPowInv n + twoPowInv n + 4 * twoPowInv n =
            (4 + 4 + 1) * twoPowInv n by rw [Rat.add_mul, Rat.add_mul, Rat.one_mul]; ac_rfl,
          r_nadd 4 4 8 rfl, r_nadd 8 1 9 rfl]]
      exact Rat.mul_le_mul_of_nonneg_right (by decide) (Rat.le_of_lt (twoPowInv_pos_aux n))
    have htri : ∀ {a b c d : CReal},
        (-CReal.ofRat (4 * twoPowInv n) ≤ b - a ∧ b - a ≤ CReal.ofRat (4 * twoPowInv n)) →
        (-CReal.ofRat (twoPowInv n) ≤ b - c ∧ b - c ≤ CReal.ofRat (twoPowInv n)) →
        (-CReal.ofRat (4 * twoPowInv n) ≤ c - d ∧ c - d ≤ CReal.ofRat (4 * twoPowInv n)) →
        -CReal.ofRat (10 * twoPowInv n) ≤ a - d ∧ a - d ≤ CReal.ofRat (10 * twoPowInv n) :=
      fun h1 h2 h3 => cr_sym_lift (cr_sub_tele3 _ _ _ _ ▸
        cr_sym_sub2 (cr_sym_add2 (cr_sym_swap h1) h2) (cr_sym_swap h3)) h9_10
    change cInfDistLe (g (iter (idx n))) (iter (idx n)) _ at hstep
    have hg1 := htri (cr_sym_lift ⟨hg_n.1, hg_n.2.1⟩ hq4)
      (cr_sym_lift ⟨hstep.1, hstep.2.1⟩ hidxn) ⟨hz_n.1, hz_n.2.1⟩
    have hg2 := htri (cr_sym_lift ⟨hg_n.2.2.1, hg_n.2.2.2⟩ hq4)
      (cr_sym_lift ⟨hstep.2.2.1, hstep.2.2.2⟩ hidxn) ⟨hz_n.2.2.1, hz_n.2.2.2⟩
    exact ⟨hg1.1, hg1.2, hg2.1, hg2.2⟩
  have heq : ∀ {a b : CReal},
      (∀ n, -CReal.ofRat (10 * twoPowInv n) ≤ a - b ∧ a - b ≤ CReal.ofRat (10 * twoPowInv n)) →
      a = b := fun h =>
    CReal.le_antisymm
      (CReal.le_of_forall_add_twoPowInv (C := 10) (by decide) fun n => cr_le_add_of_sub_le (h n).2)
      (CReal.le_of_forall_add_twoPowInv (C := 10) (by decide) fun n =>
        cr_le_add_of_sub_le (cr_sym_swap (h n)).2)
  exact Prod.ext (heq fun n => ⟨(hgz n).1, (hgz n).2.1⟩)
    (heq fun n => ⟨(hgz n).2.2.1, (hgz n).2.2.2⟩)

private theorem polyDivDiff_im_zero_of_real (P : FmpzPoly) {u v : CComplex}
    (hu : u.2 = 0) (hv : v.2 = 0) : (polyDivDiff P u v).2 = 0 := by
  have hpow_im : ∀ (w : CComplex), w.2 = 0 → ∀ t : Nat, (w ^ t).2 = 0 := by
    intro w hw2 t; induction t with
    | zero => rfl
    | succ n ihn =>
      change w.1 * (w ^ n).2 + w.2 * (w ^ n).1 = 0
      rw [hw2, ihn, CReal.mul_zero, CReal.zero_mul, CReal.add_zero]
  have haux : ∀ (Q : FmpzPoly) (k : Nat), (polyDivDiffAux k Q u v).2 = 0 := by
    intro Q; induction Q with
    | nil => intro _; rfl
    | cons c cs ih =>
      intro k
      have hmono : (monoDivDiff k u v).2 = 0 := by
        unfold monoDivDiff; rw [cSum_snd]
        have hrz : ∀ n : Nat, rSum (fun j => (u ^ j * v ^ (k - 1 - j)).2) n = 0 := by
          intro n; induction n with
          | zero => rfl
          | succ t iht =>
            simp only [rSum, iht]
            change 0 + ((u ^ t).1 * (v ^ (k - 1 - t)).2 + (u ^ t).2 * (v ^ (k - 1 - t)).1) = 0
            rw [hpow_im u hu t, hpow_im v hv (k - 1 - t), CReal.mul_zero, CReal.zero_mul,
              CReal.add_zero, CReal.add_zero]
        exact hrz k
      simp only [polyDivDiffAux]
      change (CReal.ofRat (c : Rat) * (monoDivDiff k u v).2 + 0 * (monoDivDiff k u v).1) +
        (polyDivDiffAux (k + 1) cs u v).2 = 0
      rw [hmono, ih (k + 1), CReal.mul_zero, CReal.zero_mul, CReal.add_zero, CReal.add_zero]
  cases P with | nil => rfl | cons _ cs => exact haux cs 1

private theorem creal_ne_zero_exists_rat_pos {x : CReal} (hne : x ≠ 0) :
    ∃ δ : Rat, 0 < δ ∧ (CReal.ofRat δ ≤ x ∨ CReal.ofRat δ ≤ -x) := by
  obtain ⟨u, hu⟩ := Quotient.exists_rep x
  have hex : ∃ n : Nat, twoPowInv n + twoPowInv n < (u.approx n).abs := by
    apply Classical.byContradiction; intro hall; apply hne; rw [← hu]
    apply Quotient.sound; intro n
    change (u.approx n - 0).abs ≤ _
    rw [r_sub_zero]
    exact Rat.not_lt.mp fun h => hall ⟨n, h⟩
  obtain ⟨n, hn⟩ := hex
  let δ : Rat := (u.approx n).abs - (twoPowInv n + twoPowInv n)
  have hb : CReal.inBall x ⟨u.approx n, twoPowInv n, Rat.le_of_lt (twoPowInv_pos_aux n)⟩ := by
    rw [← hu]; exact CReal.inBall_of_approx u _ fun k => by rw [Rat.add_comm]; exact u.regular k n
  refine ⟨δ, r_sub_pos hn, ?_⟩
  by_cases hge : 0 ≤ u.approx n
  · left
    have h1 : δ ≤ u.approx n - twoPowInv n := by
      dsimp only [δ]; rw [Rat.abs_of_nonneg hge]
      exact r_sub_le_sub Rat.le_refl (r_self_le_add (Rat.le_of_lt (twoPowInv_pos_aux n)))
    exact CReal.le_trans ((CReal.ofRat_le_iff _ _).mpr h1) hb.1
  · right
    have habs : (u.approx n).abs = -u.approx n :=
      Rat.abs_of_nonpos (Rat.le_of_lt (Rat.not_le.mp hge))
    have h1 : δ ≤ -(u.approx n + twoPowInv n) := by
      dsimp only [δ]; rw [habs, Rat.neg_add, ← Rat.sub_eq_add_neg]
      exact r_sub_le_sub Rat.le_refl (r_self_le_add (Rat.le_of_lt (twoPowInv_pos_aux n)))
    exact CReal.le_trans ((CReal.ofRat_le_iff _ _).mpr h1)
      (by rw [CReal.ofRat_neg]; exact CReal.neg_le_neg hb.2)

private theorem creal_lincomb_abs_le {q : Rat} {B a b x y : CReal} (hB : 0 ≤ B)
    (hpp : a + b ≤ CReal.ofRat q) (hpm : a - b ≤ CReal.ofRat q)
    (hmp : -a + b ≤ CReal.ofRat q) (hmm : -a - b ≤ CReal.ofRat q)
    (hxl : -B ≤ x) (hxu : x ≤ B) (hyl : -B ≤ y) (hyu : y ≤ B) :
    -(CReal.ofRat q * B) ≤ a * x + b * y ∧ a * x + b * y ≤ CReal.ofRat q * B := by
  have hstep : ∀ {c d : CReal}, 0 ≤ c → 0 ≤ d → c + d ≤ CReal.ofRat q →
      ∀ {u v : CReal}, (-B ≤ u ∧ u ≤ B) → (-B ≤ v ∧ v ≤ B) →
      -(CReal.ofRat q * B) ≤ c * u + d * v ∧ c * u + d * v ≤ CReal.ofRat q * B := by
    intro c d hc hd hcd u v hu hv
    have hm : ∀ {w t : CReal}, 0 ≤ w → (-B ≤ t ∧ t ≤ B) → -(w * B) ≤ w * t ∧ w * t ≤ w * B :=
      fun hw ht => ⟨by have h := CReal.mul_le_mul_of_nonneg_left ht.1 hw; rwa [CReal.mul_neg] at h,
        CReal.mul_le_mul_of_nonneg_left ht.2 hw⟩
    have h3 := CReal.mul_le_mul_of_nonneg_right hcd hB; rw [CReal.add_mul] at h3
    exact cr_sym_lift (cr_sym_add2 (hm hc hu) (hm hd hv)) h3
  have hnx : -B ≤ -x ∧ -x ≤ B :=
    ⟨CReal.neg_le_neg hxu, by have h := CReal.neg_le_neg hxl; rwa [CReal.neg_neg] at h⟩
  have hny : -B ≤ -y ∧ -y ≤ B :=
    ⟨CReal.neg_le_neg hyu, by have h := CReal.neg_le_neg hyl; rwa [CReal.neg_neg] at h⟩
  rcases CReal.le_total 0 a with ha | ha <;> rcases CReal.le_total 0 b with hb | hb
  · exact hstep ha hb hpp ⟨hxl, hxu⟩ ⟨hyl, hyu⟩
  · have h := hstep ha (cr_neg_nonneg hb) (by rwa [← CReal.sub_eq_add_neg]) ⟨hxl, hxu⟩ hny
    rwa [CReal.neg_mul, CReal.mul_neg, CReal.neg_neg] at h
  · have h := hstep (cr_neg_nonneg ha) hb hmp hnx ⟨hyl, hyu⟩
    rwa [CReal.neg_mul, CReal.mul_neg, CReal.neg_neg] at h
  · have h := hstep (cr_neg_nonneg ha) (cr_neg_nonneg hb) (by rwa [← CReal.sub_eq_add_neg]) hnx hny
    rwa [CReal.neg_mul, CReal.mul_neg, CReal.neg_neg, CReal.neg_mul, CReal.mul_neg,
      CReal.neg_neg] at h

private theorem cComplexDiv_im_zero_of_real {a b : CComplex} (ha : a.2 = 0) (hb : b.2 = 0) :
    (cComplexDiv a b).2 = 0 := by
  dsimp only [cComplexDiv, cComplexInv]
  change a.1 * ((-b.2) / (b.1 * b.1 + b.2 * b.2)) + a.2 * (b.1 / (b.1 * b.1 + b.2 * b.2)) = 0
  rw [ha, hb, CReal.neg_zero, CReal.div_eq_mul_inv 0, CReal.zero_mul, CReal.mul_zero,
    CReal.zero_mul, CReal.add_zero]

/-- **Krawczyk Existence & Uniqueness Theorem (Zero Calculus, `<= std3`):**
certifies that when `qqbar_krawczyk_cert` succeeds (`0 ∉ w2`, `0 ∉ w6`, `w9 ⊆ w4`),
there exists a UNIQUE root `z*` of `P` in `w9` (and any root of `P` in `w4` lies in `w9` and equals
`z*`)! -/
theorem qqbar_krawczyk_exists_unique {P : FmpzPoly} {mRe mIm r : Rat} {isReal : Bool}
    {w1 w2 w3 w6 w7 w8 w9 : AcbVal}
    (hr : 0 < r) (hrealM : isReal = true → mIm = 0)
    (hw1 : w1.contains (evalZPolyComplex P (CReal.ofRat mRe, CReal.ofRat mIm)))
    (hw2 : w2.contains (evalZPolyComplex (zPolyDeriv P) (CReal.ofRat mRe, CReal.ofRat mIm)))
    (hw2_nz : ¬ w2.contains (0, 0))
    (hw3 : ∀ u v : CComplex, w1.contains u → w2.contains v → v ≠ (0, 0) →
      w3.contains (cComplexDiv u v)) :
    let let_w4 : AcbVal := (.ball ⟨mRe, r, Rat.le_of_lt hr⟩,
      if isReal then .ball (RatBall.point 0) else .ball ⟨mIm, r, Rat.le_of_lt hr⟩)
    let let_w5 : AcbVal := (.ball ⟨0, r, Rat.le_of_lt hr⟩,
      if isReal then .ball (RatBall.point 0) else .ball ⟨0, r, Rat.le_of_lt hr⟩)
    (∀ u : CComplex, let_w4.contains u →
      w6.contains (evalZPolyComplex (zPolyDeriv P) u)) →
    (¬ w6.contains (0, 0)) →
    (∀ d v δ : CComplex, w6.contains d → w2.contains v → v ≠ (0, 0) →
      let_w5.contains δ →
      w7.contains (CComplex.cMul (CComplex.cSub (1, 0) (cComplexDiv d v)) δ)) →
    (∀ s : CComplex, w3.contains s →
      w8.contains (CComplex.cSub (CReal.ofRat mRe, CReal.ofRat mIm) s)) →
    (∀ a b : CComplex, w8.contains a → w7.contains b →
      (isReal = true → (CComplex.cAdd a b).2 = 0) → w9.contains (CComplex.cAdd a b)) →
    (∀ u : CComplex, w9.contains u → let_w4.contains u) →
    (∃ z : CComplex, w9.contains z ∧ evalZPolyComplex P z = (0, 0) ∧
      ∀ w : CComplex, w9.contains w → evalZPolyComplex P w = (0, 0) → w = z) ∧
    (∀ u : CComplex, let_w4.contains u → evalZPolyComplex P u = (0, 0) → w9.contains u) := by
  intro let_w4 let_w5 hw6 hw6_nz hw7 hw8 hw9 hsub
  let m : CComplex := (CReal.ofRat mRe, CReal.ofRat mIm)
  let pm : CComplex := evalZPolyComplex P m
  let dpm : CComplex := evalZPolyComplex (zPolyDeriv P) m
  have hdpm_ne : dpm ≠ (0, 0) := fun h0 => hw2_nz (h0 ▸ hw2)
  have hm_im : isReal = true → m.2 = 0 := fun hR => by dsimp only [m]; rw [hrealM hR]; rfl
  have hpm_im : isReal = true → pm.2 = 0 := fun hR => by
    dsimp only [pm, m]; rw [hrealM hR]
    change (evalZPolyComplex P (CComplex.ofReal (CReal.ofRat mRe))).2 = 0
    rw [evalZPolyComplex_ofReal]; rfl
  have hdpm_im : isReal = true → dpm.2 = 0 := fun hR => by
    dsimp only [dpm, m]; rw [hrealM hR]
    change (evalZPolyComplex (zPolyDeriv P) (CComplex.ofReal (CReal.ofRat mRe))).2 = 0
    rw [evalZPolyComplex_ofReal]; rfl
  have hw4_im : ∀ u : CComplex, isReal = true → let_w4.contains u → u.2 = 0 := fun u hR hu => by
    dsimp only [let_w4] at hu; simp only [hR, ↓reduceIte] at hu
    have hl := hu.2.1; have hr' := hu.2.2
    change CReal.ofRat (0 - 0) ≤ u.2 at hl; change u.2 ≤ CReal.ofRat (0 + 0) at hr'
    rw [r_sub_zero, CReal.ofRat_zero] at hl; rw [Rat.add_zero, CReal.ofRat_zero] at hr'
    exact CReal.le_antisymm hr' hl
  have hm_in_w4 : let_w4.contains m := by
    have hr0 := Rat.le_of_lt hr
    have hpt : ∀ c : Rat, CReal.inBall (CReal.ofRat c) ⟨c, r, hr0⟩ := fun _ =>
      ⟨(CReal.ofRat_le_iff _ _).mpr (r_sub_le_self hr0),
       (CReal.ofRat_le_iff _ _).mpr (r_self_le_add hr0)⟩
    dsimp only [let_w4, m]; refine ⟨hpt mRe, ?_⟩
    cases hR : isReal
    · simp only [Bool.false_eq_true, ↓reduceIte]; exact hpt mIm
    · simp only [↓reduceIte, hrealM hR]; exact ArbVal.contains_point 0
  have huniq_w4 := qqbar_unique_root_of_any_deriv_encl hw6 hw6_nz
  let g : CComplex → CComplex := fun u => CComplex.cSub u (cComplexDiv (evalZPolyComplex P u) dpm)
  have hg_repr : ∀ u : CComplex,
      g u = CComplex.cAdd (CComplex.cSub m (cComplexDiv pm dpm))
        (CComplex.cMul (CComplex.cSub (1, 0) (cComplexDiv (polyDivDiff P u m) dpm))
          (CComplex.cSub u m)) := fun u => by
    have hdd := evalZPolyComplex_sub_eq_mul_divDiff P u m
    dsimp only [g, pm, dpm]; rw [cComplexDiv_eq_cDiv, cComplexDiv_eq_cDiv, cComplexDiv_eq_cDiv]
    have hmul : evalZPolyComplex P u = pm + (u - m) * polyDivDiff P u m := by
      have h1 := congrArg (· + pm) hdd
      rwa [cc_sub_add_cancel, cc_add_comm _ pm] at h1
    change u - evalZPolyComplex P u * CComplex.cInv dpm =
      (m - pm * CComplex.cInv dpm) + (1 - polyDivDiff P u m * CComplex.cInv dpm) * (u - m)
    rw [hmul, cc_add_mul, cc_sub_mul 1, cc_one_mul]
    simp only [cc_sub_eq_add_neg, cc_neg_add]
    rw [show m + -(pm * CComplex.cInv dpm) +
          (u + -m + -((polyDivDiff P u m * CComplex.cInv dpm) * (u + -m))) =
        u + (-(pm * CComplex.cInv dpm) + -((u + -m) * polyDivDiff P u m * CComplex.cInv dpm)) +
          (m + -m) by
            rw [show (polyDivDiff P u m * CComplex.cInv dpm) * (u + -m) =
                (u + -m) * polyDivDiff P u m * CComplex.cInv dpm by ac_rfl]; ac_rfl,
      cc_add_neg, cc_add_zero]
  have hg_in_w9 : ∀ u : CComplex, let_w4.contains u → w9.contains (g u) := fun u hu => by
    rw [hg_repr u]
    have hcent : ∀ {c : Rat} {x : CReal}, CReal.inBall x ⟨c, r, Rat.le_of_lt hr⟩ →
        CReal.ofRat (0 - r) ≤ x - CReal.ofRat c ∧ x - CReal.ofRat c ≤ CReal.ofRat (0 + r) := by
      intro c x hb; rw [r_zero_sub, Rat.zero_add]; exact cr_inBall_sub hb
    have hdiff_in : let_w5.contains (CComplex.cSub u m) := by
      dsimp only [let_w4, let_w5, m] at hu ⊢
      refine ⟨hcent hu.1, ?_⟩
      cases hR : isReal
      · simp only [hR, Bool.false_eq_true, ↓reduceIte] at hu ⊢; exact hcent hu.2
      · simp only [hR, ↓reduceIte] at hu ⊢
        have hu2 := hw4_im u hR (by dsimp only [let_w4]; simp only [hR, ↓reduceIte]; exact hu)
        change CReal.ofRat (0 - 0) ≤ u.2 - CReal.ofRat mIm ∧
          u.2 - CReal.ofRat mIm ≤ CReal.ofRat (0 + 0)
        rw [hu2, hrealM hR, CReal.ofRat_zero, CReal.sub_zero, r_sub_zero, Rat.add_zero,
          CReal.ofRat_zero]
        exact ⟨CReal.le_refl _, CReal.le_refl _⟩
    apply hw9 _ _ (hw8 _ (hw3 pm dpm hw1 hw2 hdpm_ne))
      (hw7 _ dpm _ (any_deriv_encl_contains_divDiff P hu hm_in_w4 hw6) hw2 hdpm_ne hdiff_in)
    intro hR; rw [← hg_repr u]; have hu2 := hw4_im u hR hu
    have hpu_im : (evalZPolyComplex P u).2 = 0 := by
      have huR : u = CComplex.ofReal u.1 := Prod.ext rfl hu2
      rw [huR, evalZPolyComplex_ofReal]; rfl
    have hd_im := cComplexDiv_im_zero_of_real hpu_im (hdpm_im hR)
    change u.2 - (cComplexDiv (evalZPolyComplex P u) dpm).2 = 0
    rw [hu2, hd_im, CReal.sub_zero]
  have hroot_in_w9 : ∀ u : CComplex, let_w4.contains u → evalZPolyComplex P u = (0, 0) →
      w9.contains u := fun u hu hp => by
    have hgu : g u = u := by
      dsimp only [g]; rw [hp, cComplexDiv_eq_cDiv]
      change u - 0 * CComplex.cInv dpm = u; rw [cc_zero_mul, cc_sub_zero]
    rw [← hgu]; exact hg_in_w9 u hu
  suffices hex : ∃ z : CComplex, w9.contains z ∧ evalZPolyComplex P z = (0, 0) by
    obtain ⟨z, hzw9, hzp⟩ := hex
    exact ⟨⟨z, hzw9, hzp, fun w hww9 hwp => huniq_w4 w z (hsub w hww9) (hsub z hzw9) hwp hzp⟩,
      hroot_in_w9⟩
  by_cases hpm0 : pm = (0, 0)
  · exact ⟨m, hroot_in_w9 m hm_in_w4 hpm0, hpm0⟩
  · let step : CComplex := cComplexDiv pm dpm
    have hdiv_nz : ∀ {u : CComplex}, cComplexDiv u dpm = (0, 0) → u = (0, 0) := by
      intro u h0; rw [cComplexDiv_eq_cDiv] at h0
      have hm := congrArg (fun t => CComplex.cMul t dpm) h0
      change (u * CComplex.cInv dpm) * dpm = (0 : CComplex) * dpm at hm
      rwa [cc_mul_assoc, cc_inv_mul_cancel hdpm_ne, cc_mul_one, cc_zero_mul] at hm
    have hstep_ne : step ≠ (0, 0) := fun h0 => hpm0 (hdiv_nz h0)
    have hstep_im : isReal = true → step.2 = 0 := fun hR =>
      cComplexDiv_im_zero_of_real (hpm_im hR) (hdpm_im hR)
    have hexDelta : ∃ δ : Rat, 0 < δ ∧
        (CReal.ofRat δ ≤ step.1 ∨ CReal.ofRat δ ≤ -step.1 ∨
         (isReal = false ∧ (CReal.ofRat δ ≤ step.2 ∨ CReal.ofRat δ ≤ -step.2))) := by
      by_cases hs1 : step.1 ≠ 0
      · obtain ⟨δ, hδp, h1 | h2⟩ := creal_ne_zero_exists_rat_pos hs1
        · exact ⟨δ, hδp, Or.inl h1⟩
        · exact ⟨δ, hδp, Or.inr (Or.inl h2)⟩
      · have hs2 : step.2 ≠ 0 := fun h2 => hstep_ne (Prod.ext (Classical.not_not.mp hs1) h2)
        have hnotReal : isReal = false := by
          cases hR : isReal with | false => rfl | true => exact absurd (hstep_im hR) hs2
        obtain ⟨δ, hδp, h1 | h2⟩ := creal_ne_zero_exists_rat_pos hs2
        · exact ⟨δ, hδp, Or.inr (Or.inr ⟨hnotReal, Or.inl h1⟩)⟩
        · exact ⟨δ, hδp, Or.inr (Or.inr ⟨hnotReal, Or.inr h2⟩)⟩
    obtain ⟨δ, hδp, hδ_case⟩ := hexDelta
    have h_corner : ∀ (u v : CComplex) (s1 s2 : Rat), let_w4.contains u → let_w4.contains v →
        -r ≤ s1 → s1 ≤ r → (isReal = true → s2 = 0) → -r ≤ s2 → s2 ≤ r →
        let α := CComplex.cSub (1, 0) (cComplexDiv (polyDivDiff P u v) dpm)
        let_w4.contains (CComplex.cAdd (CComplex.cSub m step)
          (CComplex.cMul α (CReal.ofRat s1, CReal.ofRat s2))) := by
      intro u v s1 s2 hu hv hs1l hs1u hs2R hs2l hs2u
      have hs_in : let_w5.contains (CReal.ofRat s1, CReal.ofRat s2) := by
        have h1 : ∀ s, -r ≤ s → s ≤ r → CReal.inBall (CReal.ofRat s) ⟨0, r, Rat.le_of_lt hr⟩ :=
          fun _ hl hu => ⟨(CReal.ofRat_le_iff _ _).mpr (by rwa [r_zero_sub]),
            (CReal.ofRat_le_iff _ _).mpr (by rwa [Rat.zero_add])⟩
        dsimp only [let_w5]; refine ⟨h1 s1 hs1l hs1u, ?_⟩
        cases hR : isReal
        · simp only [Bool.false_eq_true, ↓reduceIte]; exact h1 s2 hs2l hs2u
        · simp only [↓reduceIte, hs2R hR]; exact ArbVal.contains_point 0
      apply hsub
      apply hw9 _ _ (hw8 step (hw3 pm dpm hw1 hw2 hdpm_ne))
        (hw7 (polyDivDiff P u v) dpm _ (any_deriv_encl_contains_divDiff P hu hv hw6) hw2
          hdpm_ne hs_in)
      intro hR
      have hα_im : (CComplex.cSub (1, 0) (cComplexDiv (polyDivDiff P u v) dpm)).2 = 0 := by
        have hd := cComplexDiv_im_zero_of_real
          (polyDivDiff_im_zero_of_real P (hw4_im u hR hu) (hw4_im v hR hv)) (hdpm_im hR)
        change (0 : CReal) - _ = 0; rw [hd, CReal.sub_zero]
      change (m.2 - step.2) + (_ * CReal.ofRat s2 + _ * CReal.ofRat s1) = 0
      rw [hm_im hR, hstep_im hR, hs2R hR, hα_im, CReal.ofRat_zero, CReal.sub_zero, CReal.mul_zero,
        CReal.zero_mul, CReal.add_zero, CReal.add_zero]
    have hhi_fin : ∀ {c s t : CReal}, CReal.ofRat δ ≤ -s →
        (c - s) + t ≤ c + CReal.ofRat r → t ≤ CReal.ofRat (r - δ) := by
      intro c s t hs hle
      have h1 := CReal.add_le_add_left (-c) hle
      rw [CReal.sub_eq_add_neg c s, ← CReal.add_assoc, ← CReal.add_assoc, ← CReal.add_assoc,
        CReal.neg_add_cancel, CReal.zero_add, CReal.zero_add, CReal.add_comm (-s)] at h1
      rw [CReal.ofRat_sub]
      exact CReal.le_trans (cr_le_sub_of_add_le h1) (cr_sub_le_sub (CReal.le_refl _) hs)
    have hlo_fin : ∀ {c s t : CReal}, CReal.ofRat δ ≤ s →
        c - CReal.ofRat r ≤ (c - s) + (-t) → t ≤ CReal.ofRat (r - δ) := by
      intro c s t hs hle
      have h1 := CReal.neg_le_neg hle
      rw [CReal.sub_eq_add_neg c, CReal.sub_eq_add_neg c, CReal.neg_add, CReal.neg_add,
        CReal.neg_add, CReal.neg_neg, CReal.neg_neg, CReal.neg_neg, ← CReal.neg_neg s,
        ← CReal.sub_eq_add_neg (-c) (-s)] at h1
      exact hhi_fin (s := -s) (by rwa [CReal.neg_neg]) h1
    have hδ_le_r : δ ≤ r := by
      have hr0 := Rat.le_of_lt hr
      have h4 := h_corner m m 0 0 hm_in_w4 hm_in_w4 (r_neg_le_of_nonneg Rat.le_refl hr0) hr0
        (fun _ => rfl) (r_neg_le_of_nonneg Rat.le_refl hr0) hr0
      dsimp only at h4
      rw [show CComplex.cAdd (CComplex.cSub m step)
          (CComplex.cMul (CComplex.cSub (1, 0) (cComplexDiv (polyDivDiff P m m) dpm))
            (CReal.ofRat 0, CReal.ofRat 0)) = CComplex.cSub m step by
        change (m - step) + _ * (0 : CComplex) = m - step; rw [cc_mul_zero, cc_add_zero]] at h4
      have hfin0 : (0 : CReal) ≤ CReal.ofRat (r - δ) → δ ≤ r := fun h => by
        rw [CReal.ofRat_sub] at h; exact (CReal.ofRat_le_iff δ r).mp (CReal.sub_nonneg_iff.mp h)
      rcases hδ_case with h1 | h2 | ⟨hR, h3 | h4'⟩
      · have hl := h4.1.1; change CReal.ofRat (mRe - r) ≤ CReal.ofRat mRe - step.1 at hl
        rw [CReal.ofRat_sub] at hl
        exact hfin0 (hlo_fin h1 (by rwa [CReal.neg_zero, CReal.add_zero]))
      · have hu' := h4.1.2; change CReal.ofRat mRe - step.1 ≤ CReal.ofRat (mRe + r) at hu'
        rw [CReal.ofRat_add] at hu'; exact hfin0 (hhi_fin h2 (by rwa [CReal.add_zero]))
      · dsimp only [let_w4] at h4; simp only [hR, Bool.false_eq_true, ↓reduceIte] at h4
        have hl := h4.2.1; change CReal.ofRat (mIm - r) ≤ CReal.ofRat mIm - step.2 at hl
        rw [CReal.ofRat_sub] at hl
        exact hfin0 (hlo_fin h3 (by rwa [CReal.neg_zero, CReal.add_zero]))
      · dsimp only [let_w4] at h4; simp only [hR, Bool.false_eq_true, ↓reduceIte] at h4
        have hu' := h4.2.2; change CReal.ofRat mIm - step.2 ≤ CReal.ofRat (mIm + r) at hu'
        rw [CReal.ofRat_add] at hu'; exact hfin0 (hhi_fin h4' (by rwa [CReal.add_zero]))
    let q : Rat := 1 - δ / r
    have hq0 : 0 ≤ q := by
      dsimp only [q]; rw [Rat.div_def]
      have hm := Rat.mul_le_mul_of_nonneg_right hδ_le_r (Rat.le_of_lt (Rat.inv_pos.mpr hr))
      rw [Rat.mul_inv_cancel r (Rat.ne_of_gt hr)] at hm
      have h1 := r_sub_le_sub (Rat.le_refl (a := (1 : Rat))) hm; rwa [Rat.sub_self] at h1
    have hq1 : q < 1 := by
      dsimp only [q]; rw [Rat.div_def]
      have h := Rat.add_lt_add_left (c := (1 : Rat)).mpr
        (by have h' := Rat.neg_lt_neg (Rat.mul_pos hδp (Rat.inv_pos.mpr hr))
            rwa [Rat.neg_zero] at h')
      rwa [← Rat.sub_eq_add_neg, Rat.add_zero] at h
    have hq_mul_r : q * r = r - δ := by
      dsimp only [q]; rw [r_sub_mul, Rat.one_mul, Rat.div_mul_cancel (Rat.ne_of_gt hr)]
    let bRe : RatBall := ⟨mRe, r, Rat.le_of_lt hr⟩
    let bIm : RatBall := if isReal then RatBall.point 0 else ⟨mIm, r, Rat.le_of_lt hr⟩
    have hw4_eq : let_w4 = (ArbVal.ball bRe, ArbVal.ball bIm) := by
      dsimp only [let_w4, bRe, bIm]; cases isReal <;> rfl
    have hcontr : ∀ (u v : CComplex) (B : CReal),
        AcbVal.contains u (.ball bRe, .ball bIm) →
        AcbVal.contains v (.ball bRe, .ball bIm) →
        cInfDistLe u v B → cInfDistLe (g u) (g v) (CReal.ofRat q * B) := by
      intro u v B hu hv hB; rw [← hw4_eq] at hu hv
      let α : CComplex := CComplex.cSub (1, 0) (cComplexDiv (polyDivDiff P u v) dpm)
      have hdiff_g : g u - g v = α * (u - v) := by
        have hdd := evalZPolyComplex_sub_eq_mul_divDiff P u v
        dsimp only [g, α]; rw [cComplexDiv_eq_cDiv, cComplexDiv_eq_cDiv, cComplexDiv_eq_cDiv]
        change (u - evalZPolyComplex P u * CComplex.cInv dpm) -
            (v - evalZPolyComplex P v * CComplex.cInv dpm) =
          (1 - polyDivDiff P u v * CComplex.cInv dpm) * (u - v)
        rw [cc_sub_mul, cc_one_mul,
          show (polyDivDiff P u v * CComplex.cInv dpm) * (u - v) =
              ((u - v) * polyDivDiff P u v) * CComplex.cInv dpm by ac_rfl,
          ← hdd, cc_sub_mul]
        simp only [cc_sub_eq_add_neg, cc_neg_add, cc_neg_neg]; ac_rfl
      have hα_bound : ∀ (e1 e2 : Int), (e1 = 1 ∨ e1 = -1) →
          (if isReal then e2 = 0 else e2 = 1 ∨ e2 = -1) →
          CReal.ofRat (e1 : Rat) * α.1 + CReal.ofRat (e2 : Rat) * α.2 ≤ CReal.ofRat q := by
        intro e1 e2 he1 he2
        have hr_pos : (0 : CReal) < CReal.ofRat r := (CReal.ofRat_lt_iff 0 r).mpr hr
        suffices (CReal.ofRat (e1 : Rat) * α.1 + CReal.ofRat (e2 : Rat) * α.2) * CReal.ofRat r ≤
            CReal.ofRat (r - δ) by
          have hm := CReal.mul_le_mul_of_nonneg_right this (cr_inv_pos hr_pos).1
          rw [← hq_mul_r, CReal.ofRat_mul, CReal.mul_assoc, CReal.mul_assoc,
            CReal.mul_inv_cancel hr_pos.2.symm, CReal.mul_one, CReal.mul_one] at hm; exact hm
        have hr0 := Rat.le_of_lt hr
        have he2_bd : ∀ s : Int, s = 1 ∨ s = -1 → -r ≤ (s : Rat) * r ∧ (s : Rat) * r ≤ r := by
          intro s hs; rcases hs with rfl | rfl
          · rw [Rat.intCast_one, Rat.one_mul]; exact ⟨r_neg_le_of_nonneg hr0 hr0, Rat.le_refl⟩
          · rw [Rat.intCast_neg, Rat.intCast_one, Rat.neg_mul, Rat.one_mul]
            exact ⟨Rat.le_refl, r_neg_le_of_nonneg hr0 hr0⟩
        have he2_bd' : -r ≤ (e2 : Rat) * r ∧ (e2 : Rat) * r ≤ r := by
          cases hR : isReal <;> simp only [hR, ↓reduceIte] at he2
          · exact he2_bd e2 he2
          · rw [he2, Rat.intCast_zero, Rat.zero_mul]
            exact ⟨r_neg_le_of_nonneg Rat.le_refl hr0, hr0⟩
        have he1_bd := he2_bd e1 he1
        have hneg_mul : ∀ {x : Rat}, -r ≤ x * r ∧ x * r ≤ r → -r ≤ (-x) * r ∧ (-x) * r ≤ r :=
          fun hx => by
            rw [Rat.neg_mul]
            exact ⟨Rat.neg_le_neg hx.2, by have h := Rat.neg_le_neg hx.1; rwa [Rat.neg_neg] at h⟩
        have he1_neg := hneg_mul he1_bd; have he2_neg := hneg_mul he2_bd'
        have he2_z : isReal = true → (e2 : Rat) * r = 0 := fun hR => by
          simp only [hR, ↓reduceIte] at he2; rw [he2, Rat.intCast_zero, Rat.zero_mul]
        rcases hδ_case with h1 | h2 | ⟨hR, h3 | h4'⟩
        · have hlo := (h_corner u v (-(e1 : Rat) * r) ((e2 : Rat) * r) hu hv
            he1_neg.1 he1_neg.2 he2_z he2_bd'.1 he2_bd'.2).1.1
          change CReal.ofRat (mRe - r) ≤ (CReal.ofRat mRe - step.1) +
            (α.1 * CReal.ofRat (-(e1 : Rat) * r) - α.2 * CReal.ofRat ((e2 : Rat) * r)) at hlo
          rw [CReal.ofRat_sub, CReal.ofRat_mul, CReal.ofRat_neg, CReal.ofRat_mul,
            show α.1 * (-CReal.ofRat (e1 : Rat) * CReal.ofRat r) -
                α.2 * (CReal.ofRat (e2 : Rat) * CReal.ofRat r) =
              -((CReal.ofRat (e1 : Rat) * α.1 + CReal.ofRat (e2 : Rat) * α.2) * CReal.ofRat r) by
                rw [CReal.add_mul, CReal.neg_add, CReal.sub_eq_add_neg, CReal.neg_mul,
                  CReal.mul_neg]; ac_rfl] at hlo
          exact hlo_fin h1 hlo
        · have hhi := (h_corner u v ((e1 : Rat) * r) (-(e2 : Rat) * r) hu hv he1_bd.1 he1_bd.2
            (fun hR => by rw [Rat.neg_mul, he2_z hR, Rat.neg_zero]) he2_neg.1 he2_neg.2).1.2
          change (CReal.ofRat mRe - step.1) +
            (α.1 * CReal.ofRat ((e1 : Rat) * r) - α.2 * CReal.ofRat (-(e2 : Rat) * r)) ≤
            CReal.ofRat (mRe + r) at hhi
          rw [CReal.ofRat_add, CReal.ofRat_mul, CReal.ofRat_mul, CReal.ofRat_neg,
            show α.1 * (CReal.ofRat (e1 : Rat) * CReal.ofRat r) -
                α.2 * (-CReal.ofRat (e2 : Rat) * CReal.ofRat r) =
              (CReal.ofRat (e1 : Rat) * α.1 + CReal.ofRat (e2 : Rat) * α.2) * CReal.ofRat r by
                rw [CReal.add_mul, CReal.sub_eq_add_neg, CReal.neg_mul, CReal.mul_neg,
                  CReal.neg_neg]; ac_rfl] at hhi
          exact hhi_fin h2 hhi
        · have hs := h_corner u v (-(e2 : Rat) * r) (-(e1 : Rat) * r) hu hv he2_neg.1 he2_neg.2
            (fun hc => by rw [hR] at hc; cases hc) he1_neg.1 he1_neg.2
          dsimp only [let_w4] at hs; simp only [hR, Bool.false_eq_true, ↓reduceIte] at hs
          have hlo := hs.2.1
          change CReal.ofRat (mIm - r) ≤ (CReal.ofRat mIm - step.2) +
            (α.1 * CReal.ofRat (-(e1 : Rat) * r) + α.2 * CReal.ofRat (-(e2 : Rat) * r)) at hlo
          rw [CReal.ofRat_sub, CReal.ofRat_mul, CReal.ofRat_neg, CReal.ofRat_mul, CReal.ofRat_neg,
            show α.1 * (-CReal.ofRat (e1 : Rat) * CReal.ofRat r) +
                α.2 * (-CReal.ofRat (e2 : Rat) * CReal.ofRat r) =
              -((CReal.ofRat (e1 : Rat) * α.1 + CReal.ofRat (e2 : Rat) * α.2) * CReal.ofRat r) by
                rw [CReal.add_mul, CReal.neg_add, CReal.neg_mul, CReal.neg_mul, CReal.mul_neg,
                  CReal.mul_neg]; ac_rfl] at hlo
          exact hlo_fin h3 hlo
        · have hs := h_corner u v ((e2 : Rat) * r) ((e1 : Rat) * r) hu hv
            he2_bd'.1 he2_bd'.2 (fun hc => by rw [hR] at hc; cases hc) he1_bd.1 he1_bd.2
          dsimp only [let_w4] at hs; simp only [hR, Bool.false_eq_true, ↓reduceIte] at hs
          have hhi := hs.2.2
          change (CReal.ofRat mIm - step.2) +
            (α.1 * CReal.ofRat ((e1 : Rat) * r) + α.2 * CReal.ofRat ((e2 : Rat) * r)) ≤
            CReal.ofRat (mIm + r) at hhi
          rw [CReal.ofRat_add, CReal.ofRat_mul, CReal.ofRat_mul,
            show α.1 * (CReal.ofRat (e1 : Rat) * CReal.ofRat r) +
                α.2 * (CReal.ofRat (e2 : Rat) * CReal.ofRat r) =
              (CReal.ofRat (e1 : Rat) * α.1 + CReal.ofRat (e2 : Rat) * α.2) * CReal.ofRat r by
                rw [CReal.add_mul]; ac_rfl] at hhi
          exact hhi_fin h4' hhi
      have hB_nn : 0 ≤ B := cr_nonneg_of_sym hB.1 hB.2.1
      dsimp only [cInfDistLe] at hB ⊢
      have hg1 : (g u).1 - (g v).1 = α.1 * (u.1 - v.1) + (-α.2) * (u.2 - v.2) := by
        have h := congrArg Prod.fst hdiff_g
        change (g u).1 - (g v).1 = α.1 * (u.1 - v.1) - α.2 * (u.2 - v.2) at h
        rwa [CReal.sub_eq_add_neg (α.1 * _), ← CReal.neg_mul] at h
      have hg2 : (g u).2 - (g v).2 = α.1 * (u.2 - v.2) + α.2 * (u.1 - v.1) :=
        congrArg Prod.snd hdiff_g
      have h1R : CReal.ofRat ((1 : Int) : Rat) = 1 := rfl
      have hm1R : CReal.ofRat ((-1 : Int) : Rat) = -1 := by
        rw [Rat.intCast_neg, Rat.intCast_one, CReal.ofRat_neg]; rfl
      cases hR : isReal
      · have hpp := hα_bound 1 1 (Or.inl rfl) (by simp [hR])
        have hpm := hα_bound 1 (-1) (Or.inl rfl) (by simp [hR])
        have hmp := hα_bound (-1) 1 (Or.inr rfl) (by simp [hR])
        have hmm := hα_bound (-1) (-1) (Or.inr rfl) (by simp [hR])
        simp only [h1R, hm1R, CReal.one_mul, cr_mul_neg_one] at hpp hpm hmp hmm
        have hre := creal_lincomb_abs_le hB_nn hpm (by rwa [CReal.sub_eq_add_neg, CReal.neg_neg])
          hmm (by rwa [CReal.sub_eq_add_neg, CReal.neg_neg]) hB.1 hB.2.1 hB.2.2.1 hB.2.2.2
        have him := creal_lincomb_abs_le hB_nn hpp (by rwa [CReal.sub_eq_add_neg]) hmp
          (by rwa [CReal.sub_eq_add_neg]) hB.2.2.1 hB.2.2.2 hB.1 hB.2.1
        rw [hg1, hg2]; exact ⟨hre.1, hre.2, him.1, him.2⟩
      · have hu2 := hw4_im u hR hu; have hv2 := hw4_im v hR hv
        have hp := hα_bound 1 0 (Or.inl rfl) (by simp [hR])
        have hm := hα_bound (-1) 0 (Or.inr rfl) (by simp [hR])
        have h0R : CReal.ofRat ((0 : Int) : Rat) = 0 := rfl
        simp only [h1R, hm1R, h0R, CReal.one_mul, cr_mul_neg_one, CReal.zero_mul,
          CReal.add_zero] at hp hm
        have hα2 : α.2 = 0 := by
          have hd := cComplexDiv_im_zero_of_real
            (polyDivDiff_im_zero_of_real P hu2 hv2) (hdpm_im hR)
          dsimp only [α]; change (0 : CReal) - _ = 0; rw [hd, CReal.sub_zero]
        have hqB := CReal.mul_nonneg ((CReal.ofRat_le_iff 0 q).mpr hq0) hB_nn
        have hre := creal_lincomb_abs_le (a := α.1) (b := 0) (x := u.1 - v.1) (y := 0) hB_nn
          (by rw [CReal.add_zero]; exact hp) (by rw [CReal.sub_zero]; exact hp)
          (by rw [CReal.add_zero]; exact hm) (by rw [CReal.sub_zero]; exact hm)
          hB.1 hB.2.1 (cr_neg_le_of_nonneg (CReal.le_refl 0) hB_nn) hB_nn
        rw [CReal.mul_zero, CReal.add_zero] at hre
        rw [hg1, hg2, hu2, hv2, hα2, CReal.sub_zero, CReal.mul_zero, CReal.mul_zero,
          CReal.zero_mul, CReal.add_zero, CReal.add_zero]
        exact ⟨hre.1, hre.2, cr_neg_le_of_nonneg (CReal.le_refl 0) hqB, hqB⟩
    obtain ⟨z, hzw4, hgz⟩ := banach_fixed_point_box hq0 hq1
      (fun u hu => hw4_eq ▸ hsub (g u) (hg_in_w9 u (hw4_eq ▸ hu))) hcontr
    have hzp : evalZPolyComplex P z = (0, 0) := by
      apply hdiv_nz; dsimp only [g] at hgz
      change z - cComplexDiv (evalZPolyComplex P z) dpm = z at hgz
      have h1 := congrArg (· + cComplexDiv (evalZPolyComplex P z) dpm - z) hgz
      rw [cc_sub_add_cancel, cc_sub_self, cc_add_comm z, cc_add_sub_cancel] at h1; exact h1.symm
    exact ⟨z, hroot_in_w9 z (hw4_eq ▸ hzw4) hzp, hzp⟩

/-- **Interval Newton Containment Step (`qqbar_interval_newton_step`).** -/
theorem qqbar_interval_newton_step {P : FmpzPoly} {w w2 w3 w4 w5 : AcbVal} {z0 m : CComplex}
    (hz : w.contains z0) (hm : w.contains m) (hroot : evalZPolyComplex P z0 = (0, 0))
    (hw2 : w2.contains (evalZPolyComplex P m))
    (hw3 : ∀ u : CComplex, w.contains u → w3.contains (evalZPolyComplex (zPolyDeriv P) u))
    (hw3_nz : ¬ w3.contains (0, 0))
    (hw5 : ∀ u v : CComplex, w2.contains u → w3.contains v → v ≠ (0, 0) →
      w5.contains (cComplexDiv u v))
    (hw4 : ∀ s : CComplex, w5.contains s → w4.contains (CComplex.cSub m s)) :
    w4.contains z0 := by
  have hdd := evalZPolyComplex_sub_eq_mul_divDiff P m z0
  rw [hroot] at hdd
  have hd_in : w3.contains (polyDivDiff P m z0) := any_deriv_encl_contains_divDiff P hm hz hw3
  have hd_ne : polyDivDiff P m z0 ≠ (0, 0) := fun h0 => hw3_nz (h0 ▸ hd_in)
  have h4 := hw4 _ (hw5 _ _ hw2 hd_in hd_ne)
  have heq : CComplex.cSub m (cComplexDiv (evalZPolyComplex P m) (polyDivDiff P m z0)) = z0 := by
    rw [cComplexDiv_eq_cDiv]
    change evalZPolyComplex P m - (0 : CComplex) = (m - z0) * polyDivDiff P m z0 at hdd
    rw [cc_sub_zero] at hdd
    change m - evalZPolyComplex P m * CComplex.cInv (polyDivDiff P m z0) = z0
    rw [hdd, cc_mul_assoc, cc_mul_inv_cancel hd_ne, cc_mul_one,
      cc_sub_eq_add_neg, cc_sub_eq_add_neg, cc_neg_add, cc_neg_neg,
      show m + (-m + z0) = z0 + (m + -m) by ac_rfl, cc_add_neg, cc_add_zero]
  rwa [heq] at h4

/-! ## 4. Layer 3–4 Linear, Realness, Squarefree Radical, Factor, & Equality Soundness -/

theorem evalZPolyComplex_linear_iff {c0 c1 : Int} (hc1 : c1 ≠ 0) (z : CComplex) :
    evalZPolyComplex [c0, c1] z = (0, 0) ↔
      z = (CReal.ofRat (-(c0 : Rat) / (c1 : Rat)), 0) := by
  have h1 : (c1 : Rat) ≠ 0 := fun h =>
    hc1 (Rat.intCast_inj.mp (show (c1 : Rat) = ((0 : Int) : Rat) from h))
  have h1C : CComplex.ofRat (c1 : Rat) ≠ (0, 0) := fun h0 =>
    h1 (CReal.ofRat_inj.mp (congrArg Prod.fst h0))
  have hmul : CComplex.ofRat (-(c0 : Rat) / (c1 : Rat)) * CComplex.ofRat (c1 : Rat) =
      -CComplex.ofRat (c0 : Rat) := by
    rw [← CComplex.ofRat_mul_grind, Rat.div_mul_cancel h1, CComplex.ofRat_neg_grind]
  constructor
  · intro hev
    change CComplex.ofRat (c0 : Rat) + z * (CComplex.ofRat (c1 : Rat) + z * 0) = 0 at hev
    rw [cc_mul_zero, cc_add_zero] at hev
    have hfac : CComplex.ofRat (c1 : Rat) *
        (z - CComplex.ofRat (-(c0 : Rat) / (c1 : Rat))) = 0 := by
      rw [cc_mul_sub, cc_mul_comm (CComplex.ofRat (c1 : Rat)) (CComplex.ofRat _), hmul,
        cc_sub_eq_add_neg, cc_neg_neg, cc_add_comm, cc_mul_comm (CComplex.ofRat (c1 : Rat)) z]
      exact hev
    exact cc_eq_of_sub_eq_zero ((CComplex.cMul_eq_zero_iff.mp hfac).resolve_left h1C)
  · intro hz; rw [hz]
    change CComplex.ofRat (c0 : Rat) +
      CComplex.ofRat (-(c0 : Rat) / (c1 : Rat)) * (CComplex.ofRat (c1 : Rat) + _ * 0) = 0
    rw [cc_mul_zero, cc_add_zero, hmul, cc_add_neg]

theorem evalZPolyComplex_x2_plus_1_iff (z : CComplex) :
    evalZPolyComplex [1, 0, 1] z = (0, 0) ↔ z = (0, 1) ∨ z = (0, -1) := by
  have hev : evalZPolyComplex [1, 0, 1] z = CComplex.cMul (z - (0, 1)) (z - (0, -1)) := by
    change (1 : CComplex) + z * ((0 : CComplex) + z * ((1 : CComplex) + z * 0)) =
      (z - (0, 1)) * (z - (0, -1))
    rw [cc_mul_zero, cc_add_zero, cc_mul_one, cc_zero_add]
    have hsq : ((0, 1) : CComplex) * (0, -1) = (1 : CComplex) := Prod.ext
      (by change (0 : CReal) * 0 - 1 * (-1) = 1
          rw [CReal.mul_zero, CReal.one_mul, CReal.zero_sub, CReal.neg_neg])
      (by change (0 : CReal) * (-1) + 1 * 0 = 0
          rw [CReal.zero_mul, CReal.mul_zero, CReal.add_zero])
    have hsum : ((0, 1) : CComplex) + (0, -1) = (0 : CComplex) :=
      Prod.ext (CReal.add_zero 0) (CReal.add_neg_cancel 1)
    rw [cc_sub_mul, cc_mul_sub, cc_mul_sub, cc_sub_eq_add_neg, cc_sub_eq_add_neg,
      cc_sub_eq_add_neg, cc_neg_add, cc_neg_neg, hsq,
      show z * z + -(z * (0, -1)) + (-((0, 1) * z) + 1) =
        1 + z * z + -(z * ((0, 1) + (0, -1))) by
          rw [cc_mul_add, cc_neg_add, cc_mul_comm (0, 1) z]; ac_rfl,
      hsum, cc_mul_zero, cc_neg_zero, cc_add_zero]
  rw [hev, CComplex.cMul_eq_zero_iff]
  exact ⟨fun h => h.elim (fun h1 => Or.inl (cc_eq_of_sub_eq_zero h1))
      (fun h2 => Or.inr (cc_eq_of_sub_eq_zero h2)),
    fun h => h.elim (fun h1 => Or.inl (h1 ▸ cc_sub_self _))
      (fun h2 => Or.inr (h2 ▸ cc_sub_self _))⟩

theorem evalZPolyComplex_x2_minus_n_pos_unique {n : Nat} {z : CComplex}
    (hre : (0 : CReal) < z.1) (him : z.2 = 0)
    (hroot : evalZPolyComplex [-(n : Int), 0, 1] z = (0, 0)) :
    z = (cSqrt (CReal.ofRat (n : Rat)), 0) := by
  change CComplex.ofRat ((-(n : Int) : Int) : Rat) +
      z * ((0 : CComplex) + z * ((1 : CComplex) + z * 0)) = (0 : CComplex) at hroot
  rw [Rat.intCast_neg, Rat.intCast_natCast, CComplex.ofRat_neg_grind, cc_mul_zero,
    cc_add_zero, cc_mul_one, cc_zero_add, cc_add_comm] at hroot
  have hre_eq := congrArg Prod.fst (cc_eq_of_add_neg_eq_zero hroot)
  change z.1 * z.1 - z.2 * z.2 = CReal.ofRat (n : Rat) at hre_eq
  rw [him, CReal.mul_zero, CReal.sub_zero] at hre_eq
  exact Prod.ext (CReal.eq_of_sq_eq hre.1 (cSqrt_nonneg _)
    (hre_eq.trans (cSqrt_mul_self ((CReal.ofRat_le_iff 0 (n : Rat)).mpr Rat.natCast_nonneg)).symm))
    him

theorem qqbar_poly_cert_real_sound {P : FmpzPoly} {bRe bIm : RatBall} {imHi : Rat} {D : AcbVal}
    {z0 : CComplex}
    (hz : AcbVal.contains z0 (.ball bRe, .ball bIm))
    (hroot : evalZPolyComplex P z0 = (0, 0))
    (him : bIm.mid.abs + bIm.rad ≤ imHi) (him_nn : 0 ≤ imHi)
    (hD : ∀ u : CComplex, AcbVal.contains u (.ball bRe, .ball ⟨0, imHi, him_nn⟩) →
      D.contains (evalZPolyComplex (zPolyDeriv P) u))
    (hD0 : ¬ D.contains (0, 0)) : z0.2 = 0 := by
  let symBox : AcbVal := (ArbVal.ball bRe, ArbVal.ball ⟨0, imHi, him_nn⟩)
  have hs := r_abs_sym bIm.mid
  have h1 : 0 - imHi ≤ bIm.mid - bIm.rad := by
    rw [r_zero_sub]
    exact Rat.le_trans (Rat.neg_le_neg him)
      (by rw [Rat.neg_add, ← Rat.sub_eq_add_neg]; exact r_sub_le_sub hs.1 Rat.le_refl)
  have h2 : bIm.mid + bIm.rad ≤ 0 + imHi := by
    rw [Rat.zero_add]; exact Rat.le_trans (r_add_le hs.2 Rat.le_refl) him
  have hz_sym : symBox.contains z0 := ⟨hz.1,
    ⟨CReal.le_trans ((CReal.ofRat_le_iff _ _).mpr h1) hz.2.1,
     CReal.le_trans hz.2.2 ((CReal.ofRat_le_iff _ _).mpr h2)⟩⟩
  have hconj_sym : symBox.contains (CComplex.cConj z0) :=
    ⟨hz.1, ⟨by have h := CReal.neg_le_neg hz_sym.2.2
               change -CReal.ofRat (0 + imHi) ≤ -z0.2 at h
               rwa [Rat.zero_add, ← CReal.ofRat_neg, ← r_zero_sub] at h,
            by have h := CReal.neg_le_neg hz_sym.2.1
               change -z0.2 ≤ -CReal.ofRat (0 - imHi) at h
               rwa [r_zero_sub, CReal.ofRat_neg, CReal.neg_neg, ← Rat.zero_add imHi] at h⟩⟩
  have heq := qqbar_unique_root_of_any_deriv_encl hD hD0 z0 (CComplex.cConj z0)
    hz_sym hconj_sym hroot (qqbar_conj_poly hroot)
  have hsum : CReal.ofRat 2 * z0.2 = 0 := by
    rw [cr_two_mul]; conv => lhs; arg 2; rw [congrArg Prod.snd heq]
    exact CReal.add_neg_cancel _
  exact (CReal.mul_eq_zero_iff.mp hsum).resolve_left
    ((CReal.ofRat_lt_iff 0 2).mpr (by decide)).2.symm

/-! ### Complex Formal Polynomial Derivative & Squarefree Radical Equivalence -/

private def cPolyAddRaw : List CComplex → List CComplex → List CComplex
  | [], bs => bs
  | as, [] => as
  | a :: as, b :: bs => (a + b) :: cPolyAddRaw as bs

private def cPolyMulRaw : List CComplex → List CComplex → List CComplex
  | [], _ => []
  | a :: as, b => cPolyAddRaw (b.map (a * ·)) ((0, 0) :: cPolyMulRaw as b)

private def cPolyDerivAux (k : Nat) : List CComplex → List CComplex
  | [] => []
  | c :: cs => ((k : CComplex) * c) :: cPolyDerivAux (k + 1) cs

private def cPolyDeriv : List CComplex → List CComplex
  | [] => []
  | _ :: cs => cPolyDerivAux 1 cs

private def cPolyLinPow (r : CComplex) : Nat → List CComplex
  | 0 => [(1, 0)]
  | n + 1 => cPolyMulRaw [-r, (1, 0)] (cPolyLinPow r n)

private theorem evalComplexPoly_addRaw (a b : List CComplex) (z : CComplex) :
    evalComplexPoly (cPolyAddRaw a b) z = evalComplexPoly a z + evalComplexPoly b z := by
  induction a generalizing b with
  | nil => simp only [cPolyAddRaw]; exact (cc_zero_add _).symm
  | cons u us ih =>
    cases b with
    | nil => simp only [cPolyAddRaw]; exact (cc_add_zero _).symm
    | cons v vs =>
      simp only [cPolyAddRaw, evalComplexPoly]
      change (u + v) + z * evalComplexPoly (cPolyAddRaw us vs) z =
        (u + z * evalComplexPoly us z) + (v + z * evalComplexPoly vs z)
      rw [ih vs, cc_mul_add]; ac_rfl

private theorem evalComplexPoly_map_mul (c : CComplex) (p : List CComplex) (z : CComplex) :
    evalComplexPoly (p.map (c * ·)) z = c * evalComplexPoly p z := by
  induction p with
  | nil => exact (cc_mul_zero c).symm
  | cons a as ih =>
    simp only [List.map_cons, evalComplexPoly]
    change c * a + z * evalComplexPoly (as.map (c * ·)) z = c * (a + z * evalComplexPoly as z)
    rw [ih, cc_mul_add]; congr 1; ac_rfl

private theorem evalComplexPoly_mulRaw (a b : List CComplex) (z : CComplex) :
    evalComplexPoly (cPolyMulRaw a b) z = evalComplexPoly a z * evalComplexPoly b z := by
  induction a with
  | nil => exact (cc_zero_mul _).symm
  | cons u us ih =>
    simp only [cPolyMulRaw]; rw [evalComplexPoly_addRaw, evalComplexPoly_map_mul]
    change u * evalComplexPoly b z + ((0 : CComplex) + z * evalComplexPoly (cPolyMulRaw us b) z) =
      (u + z * evalComplexPoly us z) * evalComplexPoly b z
    rw [ih, cc_zero_add, cc_add_mul, cc_mul_assoc]

private theorem cPoly_lin_mul (r : CComplex) (q : List CComplex) (z : CComplex) :
    evalComplexPoly (cPolyMulRaw [-r, (1, 0)] q) z = (z - r) * evalComplexPoly q z := by
  rw [evalComplexPoly_mulRaw]; change (-r + z * ((1 : CComplex) + z * 0)) * _ = _
  rw [cc_mul_zero, cc_add_zero, cc_mul_one, cc_add_comm, ← cc_sub_eq_add_neg]

private theorem evalComplexPoly_linPow (r : CComplex) (e : Nat) (z : CComplex) :
    evalComplexPoly (cPolyLinPow r e) z = (z - r) ^ e := by
  induction e with
  | zero => change (1 : CComplex) + z * 0 = 1; rw [cc_mul_zero, cc_add_zero]
  | succ j ih => simp only [cPolyLinPow]; rw [cPoly_lin_mul, ih]; rfl

private theorem cPolyDeriv_lin_mul (r : CComplex) (q : List CComplex) (z : CComplex) :
    evalComplexPoly (cPolyDeriv (cPolyMulRaw [-r, (1, 0)] q)) z =
      evalComplexPoly q z + (z - r) * evalComplexPoly (cPolyDeriv q) z := by
  have hadd : ∀ (k : Nat) (a b : List CComplex),
      evalComplexPoly (cPolyDerivAux k (cPolyAddRaw a b)) z =
        evalComplexPoly (cPolyDerivAux k a) z + evalComplexPoly (cPolyDerivAux k b) z := by
    intro k a; induction a generalizing k with
    | nil => intro b; simp only [cPolyAddRaw, cPolyDerivAux]; exact (cc_zero_add _).symm
    | cons u us ih =>
      intro b; cases b with
      | nil => simp only [cPolyAddRaw, cPolyDerivAux]; exact (cc_add_zero _).symm
      | cons v vs =>
        simp only [cPolyAddRaw, cPolyDerivAux, evalComplexPoly]
        change (k : CComplex) * (u + v) + z * evalComplexPoly (cPolyDerivAux (k + 1) _) z =
          ((k : CComplex) * u + z * evalComplexPoly (cPolyDerivAux (k + 1) us) z) +
          ((k : CComplex) * v + z * evalComplexPoly (cPolyDerivAux (k + 1) vs) z)
        rw [ih (k + 1) vs, cc_mul_add, cc_mul_add]; ac_rfl
  have hscale : ∀ (k : Nat) (c : CComplex) (p : List CComplex),
      evalComplexPoly (cPolyDerivAux k (p.map (c * ·))) z =
        c * evalComplexPoly (cPolyDerivAux k p) z := by
    intro k c p; induction p generalizing k with
    | nil => simp only [List.map_nil, cPolyDerivAux]; exact (cc_mul_zero c).symm
    | cons a as ih =>
      simp only [List.map_cons, cPolyDerivAux, evalComplexPoly]
      change (k : CComplex) * (c * a) + z * evalComplexPoly (cPolyDerivAux (k + 1) _) z =
        c * ((k : CComplex) * a + z * evalComplexPoly (cPolyDerivAux (k + 1) as) z)
      rw [ih (k + 1), cc_mul_add]; congr 1 <;> ac_rfl
  have hshift : ∀ (k : Nat) (p : List CComplex),
      evalComplexPoly (cPolyDerivAux (k + 1) p) z =
        evalComplexPoly p z + evalComplexPoly (cPolyDerivAux k p) z := by
    intro k p; induction p generalizing k with
    | nil => simp only [cPolyDerivAux]; exact (cc_add_zero 0).symm
    | cons a as ih =>
      simp only [cPolyDerivAux, evalComplexPoly]
      have hc : ((k + 1 : Nat) : CComplex) = (1 : CComplex) + (k : CComplex) := by
        change CComplex.ofRat ((k + 1 : Nat) : Rat) = _
        rw [Rat.natCast_add, CComplex.ofRat_add_grind, cc_add_comm]; rfl
      change ((k + 1 : Nat) : CComplex) * a + z * evalComplexPoly (cPolyDerivAux (k + 2) as) z =
        (a + z * evalComplexPoly as z) + ((k : CComplex) * a + z * evalComplexPoly _ z)
      rw [hc, ih (k + 1), cc_add_mul, cc_one_mul, cc_mul_add]; ac_rfl
  cases q with
  | nil =>
    simp only [cPolyMulRaw, cPolyAddRaw, cPolyDeriv, cPolyDerivAux, List.map_nil, evalComplexPoly]
    change ((1 : Nat) : CComplex) * (0 : CComplex) + z * 0 = (0 : CComplex) + (z - r) * 0
    rw [cc_mul_zero, cc_mul_zero, cc_mul_zero, cc_add_zero]
  | cons c cs =>
    have h1 : cPolyMulRaw [-r, (1, 0)] (c :: cs) = (-r * c + (0, 0)) ::
        cPolyAddRaw (cs.map (-r * ·)) (cPolyAddRaw ((c :: cs).map ((1, 0) * ·)) [(0, 0)]) := by
      simp [cPolyMulRaw, cPolyAddRaw]
    have htrail : ∀ p, evalComplexPoly (cPolyDerivAux 1 (cPolyAddRaw p [(0, 0)])) z =
        evalComplexPoly (cPolyDerivAux 1 p) z := fun p => by
      rw [hadd 1 p [(0, 0)]]; simp only [cPolyDerivAux, evalComplexPoly]
      change _ + ((1 : CComplex) * (0 : CComplex) + z * 0) = _
      rw [cc_mul_zero, cc_mul_zero, cc_add_zero, cc_add_zero]
    rw [h1, cPolyDeriv, hadd 1, hscale 1, htrail, hscale 1]
    have hderiv0 : evalComplexPoly (cPolyDerivAux 0 (c :: cs)) z =
        z * evalComplexPoly (cPolyDeriv (c :: cs)) z := by
      simp only [cPolyDerivAux, cPolyDeriv, evalComplexPoly]
      change (0 : CComplex) * c + z * evalComplexPoly (cPolyDerivAux 1 cs) z = _
      rw [cc_zero_mul, cc_zero_add]
    rw [show evalComplexPoly (cPolyDerivAux 1 cs) z = evalComplexPoly (cPolyDeriv (c :: cs)) z
      from rfl, hshift 0 (c :: cs), hderiv0]
    change -r * evalComplexPoly (cPolyDeriv (c :: cs)) z + (1 : CComplex) *
        (evalComplexPoly (c :: cs) z + z * evalComplexPoly (cPolyDeriv (c :: cs)) z) =
      evalComplexPoly (c :: cs) z + (z - r) * evalComplexPoly (cPolyDeriv (c :: cs)) z
    rw [cc_one_mul, cc_sub_mul, cc_sub_eq_add_neg, cc_neg_mul]; ac_rfl

private theorem zPoly_eval_deriv_eq_cPolyDeriv (P : FmpzPoly) (z : CComplex) :
    evalZPolyComplex (zPolyDeriv P) z =
      evalComplexPoly (cPolyDeriv (P.map fun c : Int => CComplex.ofRat (c : Rat))) z := by
  cases P with
  | nil => rfl
  | cons _ cs =>
    simp only [zPolyDeriv, evalZPolyComplex_normalise, List.map_cons, cPolyDeriv]
    suffices ∀ k : Nat, evalZPolyComplex (zPolyDerivAux k cs) z =
        evalComplexPoly (cPolyDerivAux k (cs.map fun c : Int => CComplex.ofRat (c : Rat))) z from
      this 1
    induction cs with
    | nil => intro _; rfl
    | cons a as ih =>
      intro k; simp only [zPolyDerivAux, List.map_cons, cPolyDerivAux, evalZPolyComplex,
        evalComplexPoly]
      change CComplex.ofRat (((k : Int) * a : Int) : Rat) + z * evalZPolyComplex _ z =
        (k : CComplex) * CComplex.ofRat (a : Rat) + z * evalComplexPoly _ z
      rw [ih (k + 1), Rat.intCast_mul, Rat.intCast_natCast, CComplex.ofRat_mul_grind]; rfl

private theorem cPoly_eval_eq_of_poly_eq {a b : List CComplex}
    (h : ∀ z : CComplex, evalComplexPoly a z = evalComplexPoly b z) :
    ∀ z : CComplex, evalComplexPoly (cPolyDeriv a) z = evalComplexPoly (cPolyDeriv b) z := by
  have hsub : ∀ p : List CComplex, (∀ z : CComplex, evalComplexPoly p z = (0, 0)) →
      ∀ i, p.getD i (0, 0) = (0, 0) := by
    intro p; induction p with
    | nil => intro _ i; simp
    | cons c cs ih =>
      intro hall i
      have hc0 : c = (0, 0) := by
        have h0 := hall (0, 0); change c + (0 : CComplex) * _ = (0 : CComplex) at h0
        rwa [cc_zero_mul, cc_add_zero] at h0
      subst hc0
      cases i with
      | zero => rfl
      | succ j =>
        apply ih; intro z
        have hnz : ∀ w : CComplex, w ≠ (0, 0) → evalComplexPoly cs w = (0, 0) := fun w hw => by
          have hn := hall w; change (0 : CComplex) + w * evalComplexPoly cs w = 0 at hn
          rw [cc_zero_add] at hn; exact (CComplex.cMul_eq_zero_iff.mp hn).resolve_left hw
        by_cases hz : z = (0, 0)
        · subst hz; apply evalComplexPoly_zero_at_limit; intro n
          exact hnz _ fun h0 => Rat.ne_of_gt (twoPowInv_pos_aux n) (CReal.ofRat_inj.mp (by
            have h := congrArg Prod.fst h0
            change (0 : CReal) + _ = 0 at h; rwa [CReal.zero_add] at h))
        · exact hnz z hz
  have hget : ∀ i, a.getD i (0, 0) = b.getD i (0, 0) := by
    let diff := cPolyAddRaw a (b.map ((-1 : CComplex) * ·))
    have hdiff0 : ∀ z, evalComplexPoly diff z = (0, 0) := fun z => by
      dsimp only [diff]; rw [evalComplexPoly_addRaw, evalComplexPoly_map_mul, h z, cc_neg_one_mul]
      exact cc_add_neg _
    have hadd_getD : ∀ (u v : List CComplex) (i : Nat),
        (cPolyAddRaw u v).getD i (0, 0) = u.getD i (0, 0) + v.getD i (0, 0) := by
      intro u; induction u with
      | nil => intro v i; simp [cPolyAddRaw]; exact (cc_zero_add _).symm
      | cons x xs ih =>
        intro v i; cases v with
        | nil => simp [cPolyAddRaw]; exact (cc_add_zero _).symm
        | cons y ys => cases i with | zero => rfl | succ j => exact ih ys j
    have hmul_getD : ∀ (v : List CComplex) (i : Nat),
        (v.map ((-1 : CComplex) * ·)).getD i (0, 0) = -(v.getD i (0, 0)) := by
      intro v; induction v with
      | nil => intro _; simp; exact cc_neg_zero.symm
      | cons y ys ih =>
        intro i; cases i with
        | zero => simp; exact cc_neg_one_mul y
        | succ j => exact ih j
    intro i; have hi := hsub diff hdiff0 i
    dsimp only [diff] at hi; rw [hadd_getD, hmul_getD] at hi
    exact cc_eq_of_add_neg_eq_zero hi
  intro z
  have hderiv_eq : ∀ (k : Nat) (u v : List CComplex), (∀ i, u.getD i (0, 0) = v.getD i (0, 0)) →
      evalComplexPoly (cPolyDerivAux k u) z = evalComplexPoly (cPolyDerivAux k v) z := by
    intro k u; induction u generalizing k with
    | nil =>
      intro v hv; induction v generalizing k with
      | nil => rfl
      | cons y ys ihv =>
        have hy0 : y = (0, 0) := (hv 0).symm; subst hy0
        simp only [cPolyDerivAux, evalComplexPoly]
        change (0 : CComplex) = (k : CComplex) * 0 + z * evalComplexPoly _ z
        rw [← ihv (k + 1) (fun j => hv (j + 1)), cc_mul_zero]
        change (0 : CComplex) = 0 + z * 0; rw [cc_mul_zero, cc_add_zero]
    | cons x xs ih =>
      intro v hv; cases v with
      | nil =>
        have hx0 : x = (0, 0) := hv 0; subst hx0
        simp only [cPolyDerivAux, evalComplexPoly]
        change (k : CComplex) * 0 + z * evalComplexPoly _ z = (0 : CComplex)
        rw [ih (k + 1) [] (fun j => hv (j + 1)), cc_mul_zero]
        change (0 : CComplex) + z * 0 = 0; rw [cc_mul_zero, cc_add_zero]
      | cons y ys =>
        have hxy : x = y := hv 0; subst hxy
        simp only [cPolyDerivAux, evalComplexPoly]; rw [ih (k + 1) ys (fun j => hv (j + 1))]
  cases a with
  | nil => cases b with | nil => rfl | cons _ bs => exact hderiv_eq 1 [] bs (fun j => hget (j + 1))
  | cons _ as => cases b with
    | nil => exact hderiv_eq 1 as [] (fun j => hget (j + 1))
    | cons _ bs => exact hderiv_eq 1 as bs (fun j => hget (j + 1))

private theorem cPoly_factor_multiplicity :
    ∀ (n : Nat) (p : List CComplex) (r : CComplex),
      p.length ≤ n → (∃ z, evalComplexPoly p z ≠ (0, 0)) →
      ∃ (m : Nat) (q : List CComplex),
        evalComplexPoly q r ≠ (0, 0) ∧
        ∀ z : CComplex, evalComplexPoly p z = (z - r) ^ m * evalComplexPoly q z := by
  intro n; induction n with
  | zero =>
    intro p _ hlen ⟨z, hz⟩; cases p with | nil => exact absurd rfl hz | cons _ _ => simp at hlen
  | succ k ih =>
    intro p r hlen ⟨z0, hz0⟩
    by_cases hpr : evalComplexPoly p r = (0, 0)
    · let q1 := cRuffini p r
      have hq1_eval : ∀ z : CComplex, evalComplexPoly p z = (z - r) * evalComplexPoly q1 z :=
        fun z => by
          have h := cRuffini_eval p r z; rw [hpr] at h
          change _ = _ + (0 : CComplex) at h; rwa [cc_add_zero] at h
      have hq1_nz : evalComplexPoly q1 z0 ≠ (0, 0) := fun h0 => by
        apply hz0; rw [hq1_eval z0, h0]; exact cc_mul_zero _
      obtain ⟨m, q, hqr, hqeq⟩ := ih q1 r
        (by dsimp only [q1]; rw [cRuffini_length]; exact Nat.sub_le_of_le_add hlen) ⟨z0, hq1_nz⟩
      refine ⟨m + 1, q, hqr, fun z => ?_⟩
      rw [hq1_eval z, hqeq z]; exact cc_mul_assoc.symm
    · exact ⟨0, p, hpr, fun _ => (cc_one_mul _).symm⟩

private theorem cPoly_pow_lin_deriv (m : Nat) (r : CComplex) (q : List CComplex) :
    ∃ p : List CComplex,
      (∀ z : CComplex, evalComplexPoly p z = (z - r) ^ m * evalComplexPoly q z) ∧
      (∀ z : CComplex, evalComplexPoly (cPolyDeriv p) z =
        if m = 0 then evalComplexPoly (cPolyDeriv q) z
        else (m : CComplex) * (z - r) ^ (m - 1) * evalComplexPoly q z +
          (z - r) ^ m * evalComplexPoly (cPolyDeriv q) z) := by
  induction m with
  | zero => exact ⟨q, fun _ => (cc_one_mul _).symm, fun _ => rfl⟩
  | succ k ih =>
    obtain ⟨pk, hpk, hdk⟩ := ih
    refine ⟨cPolyMulRaw [-r, (1, 0)] pk, fun z => ?_, fun z => ?_⟩
    · rw [cPoly_lin_mul, hpk z]; exact cc_mul_assoc.symm
    · simp only [Nat.add_eq_zero_iff, Nat.one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
      rw [cPolyDeriv_lin_mul, hpk z, hdk z]
      cases k with
      | zero =>
        simp only [↓reduceIte]
        change (1 : CComplex) * evalComplexPoly q z + (z - r) * evalComplexPoly (cPolyDeriv q) z =
          ((1 : Nat) : CComplex) * 1 * evalComplexPoly q z +
            ((z - r) * 1) * evalComplexPoly (cPolyDeriv q) z
        rw [show ((1 : Nat) : CComplex) = 1 from rfl, cc_mul_one, cc_mul_one]
      | succ j =>
        simp only [Nat.add_eq_zero_iff, Nat.one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
        have hcast : ((j + 2 : Nat) : CComplex) = ((j + 1 : Nat) : CComplex) + 1 := by
          change CComplex.ofRat (((j + 1) + 1 : Nat) : Rat) =
            CComplex.ofRat ((j + 1 : Nat) : Rat) + 1
          rw [Rat.natCast_add, CComplex.ofRat_add_grind]; rfl
        have h1 : (z - r) ^ (j + 1) = (z - r) * (z - r) ^ j := rfl
        have h2 : (z - r) ^ (j + 2) = (z - r) * (z - r) ^ (j + 1) := rfl
        rw [hcast, h2, cc_mul_add, cc_add_mul, cc_add_mul, cc_one_mul, ← cc_add_assoc]
        congr 1
        · rw [show (z - r) * (((j + 1 : Nat) : CComplex) * (z - r) ^ j * evalComplexPoly q z) =
              ((j + 1 : Nat) : CComplex) * ((z - r) * (z - r) ^ j) * evalComplexPoly q z by ac_rfl,
            ← h1, cc_add_comm]
        · exact cc_mul_assoc.symm

private theorem cPoly_eval_nonzero_of_zPoly_ne_nil {P : FmpzPoly}
    (hnorm : zPolyIsNormal P) (hne : P ≠ []) :
    ∃ z : CComplex, evalZPolyComplex P z ≠ (0, 0) := by
  apply Classical.byContradiction; intro hall
  have hzero : ∀ z : CComplex, evalZPolyComplex P z = evalZPolyComplex [] z := fun z =>
    Classical.not_not.mp fun hne0 => hall ⟨z, hne0⟩
  have heq := zPolyNormalise_eq_of_eval_complex hzero
  rw [← hnorm] at heq; exact hne heq

private theorem cComplex_pow_ne_zero {w : CComplex} (hw : w ≠ (0, 0)) (e : Nat) :
    w ^ e ≠ (0, 0) := by
  induction e with
  | zero => exact CComplex.zero_ne_one.symm
  | succ j ih =>
    intro h0; change w * w ^ j = 0 at h0
    rcases CComplex.cMul_eq_zero_iff.mp h0 with h1 | h2
    · exact hw h1
    · exact ih h2

/-- **Squarefree Radical Root Equivalence (`zPoly_sqfree_rad_root_iff`):**
if `P ≠ []` is normalized, `G = gcd(P, P')`, and `Rad * G = P`, then `Rad` and `P` have the
EXACT same complex roots! -/
theorem zPoly_sqfree_rad_root_iff {P G Rad : FmpzPoly}
    (hPnorm : zPolyIsNormal P) (hPne : P ≠ [])
    (hG : zPolyIsGcd G P (zPolyDeriv P))
    (hdiv : zPolyMul Rad G = P) (z : CComplex) :
    evalZPolyComplex Rad z = (0, 0) ↔ evalZPolyComplex P z = (0, 0) := by
  constructor
  · intro hRad; have h := evalZPolyComplex_mul Rad G z; rw [hdiv, hRad] at h
    exact h.trans (cc_zero_mul _)
  · intro hPz
    have hGne : G ≠ [] := fun h0 => by rw [h0, zPolyMul_zero] at hdiv; exact hPne hdiv.symm
    let pC := P.map fun c : Int => CComplex.ofRat (c : Rat)
    let gC := G.map fun c : Int => CComplex.ofRat (c : Rat)
    obtain ⟨m, q, hqz, hpeq⟩ := cPoly_factor_multiplicity pC.length pC z (Nat.le_refl _)
      (cPoly_eval_nonzero_of_zPoly_ne_nil hPnorm hPne)
    have hm_pos : 1 ≤ m := by
      cases m with
      | zero =>
        have h0 := hpeq z; change evalZPolyComplex P z = (1 : CComplex) * evalComplexPoly q z at h0
        rw [hPz, cc_one_mul] at h0; exact absurd h0.symm hqz
      | succ _ => exact Nat.succ_le_succ (Nat.zero_le _)
    obtain ⟨k, h, hhz, hgeq⟩ := cPoly_factor_multiplicity gC.length gC z (Nat.le_refl _)
      (cPoly_eval_nonzero_of_zPoly_ne_nil hG.1 hGne)
    have hkm : k < m := by
      apply Classical.byContradiction; intro hge
      have hmk : m ≤ k := Nat.le_of_not_lt hge
      obtain ⟨p', hp'eq, hp'deriv⟩ := cPoly_pow_lin_deriv m z q
      obtain ⟨Q, hQ⟩ := hG.2.2.2.1
      have hdiv_eval : ∀ w : CComplex,
          (m : CComplex) * (w - z) ^ (m - 1) * evalComplexPoly q w +
            (w - z) ^ m * evalComplexPoly (cPolyDeriv q) w =
          (w - z) ^ k * (evalZPolyComplex Q w * evalComplexPoly h w) := fun w => by
        have h1 : evalZPolyComplex (zPolyDeriv P) w = evalComplexPoly (cPolyDeriv p') w := by
          rw [zPoly_eval_deriv_eq_cPolyDeriv]
          exact cPoly_eval_eq_of_poly_eq (fun u => (hpeq u).trans (hp'eq u).symm) w
        rw [hp'deriv w] at h1
        have hm0 : m ≠ 0 := Nat.ne_of_gt hm_pos
        simp only [hm0, ↓reduceIte] at h1
        have h2 := congrArg (fun poly => evalZPolyComplex poly w) hQ
        rw [evalZPolyComplex_normalise, evalZPolyComplex_mul] at h2
        have h3 : evalZPolyComplex G w = (w - z) ^ k * evalComplexPoly h w := hgeq w
        rw [h3] at h2; rw [← h1, h2]; ac_rfl
      let lhsP := cPolyAddRaw (q.map ((m : CComplex) * ·))
        (cPolyMulRaw [-z, (1, 0)] (cPolyDeriv q))
      let rhsP := cPolyMulRaw [-z, (1, 0)]
        (cPolyMulRaw (cPolyLinPow z (k - m))
          (cPolyMulRaw (Q.map fun c : Int => CComplex.ofRat (c : Rat)) h))
      let diffP := cPolyAddRaw lhsP (rhsP.map ((-1 : CComplex) * ·))
      have hdiff_z : evalComplexPoly diffP z = (0, 0) := by
        apply evalComplexPoly_zero_at_limit; intro n
        let t : CComplex := (CReal.ofRat (twoPowInv n), 0)
        have htnz : t ≠ (0, 0) := fun h0 =>
          Rat.ne_of_gt (twoPowInv_pos_aux n) (CReal.ofRat_inj.mp (congrArg Prod.fst h0))
        have hstep := hdiv_eval (z + t)
        have hsub : z + t - z = t := by rw [cc_add_comm, cc_add_sub_cancel]
        rw [hsub] at hstep
        have hm_pow : t ^ m = t ^ (m - 1) * t := by
          conv => lhs; rw [← Nat.sub_add_cancel hm_pos]
          change t * t ^ (m - 1) = _; exact cc_mul_comm _ _
        have hk_pow : t ^ k = t ^ (m - 1) * (t * t ^ (k - m)) := by
          have h1 := CComplex.cPow_add t (m - 1) ((k - m) + 1)
          rw [show (m - 1) + ((k - m) + 1) = k by
            rw [← Nat.add_assoc, Nat.add_right_comm, Nat.sub_add_cancel hm_pos,
              Nat.add_sub_cancel' hmk]] at h1; exact h1
        rw [hm_pow, hk_pow] at hstep
        have hfac : t ^ (m - 1) * (((m : CComplex) * evalComplexPoly q (z + t) +
            t * evalComplexPoly (cPolyDeriv q) (z + t)) -
            t * (t ^ (k - m) * (evalZPolyComplex Q (z + t) * evalComplexPoly h (z + t)))) =
            (0 : CComplex) := by
          rw [cc_mul_sub, cc_mul_add,
            show t ^ (m - 1) * ((m : CComplex) * evalComplexPoly q (z + t)) =
              (m : CComplex) * t ^ (m - 1) * evalComplexPoly q (z + t) by ac_rfl,
            show t ^ (m - 1) * (t * evalComplexPoly (cPolyDeriv q) (z + t)) =
              t ^ (m - 1) * t * evalComplexPoly (cPolyDeriv q) (z + t) by ac_rfl,
            hstep, show t ^ (m - 1) * (t * (t ^ (k - m) *
                (evalZPolyComplex Q (z + t) * evalComplexPoly h (z + t)))) =
              t ^ (m - 1) * (t * t ^ (k - m)) *
                (evalZPolyComplex Q (z + t) * evalComplexPoly h (z + t)) by ac_rfl,
            cc_sub_self]
        have hcancel : (m : CComplex) * evalComplexPoly q (z + t) +
            t * evalComplexPoly (cPolyDeriv q) (z + t) =
            t * (t ^ (k - m) * (evalZPolyComplex Q (z + t) * evalComplexPoly h (z + t))) :=
          cc_eq_of_sub_eq_zero ((CComplex.cMul_eq_zero_iff.mp hfac).resolve_left
            (cComplex_pow_ne_zero htnz (m - 1)))
        dsimp only [diffP, lhsP, rhsP]
        rw [evalComplexPoly_addRaw, evalComplexPoly_map_mul, evalComplexPoly_addRaw,
          evalComplexPoly_map_mul, cPoly_lin_mul, cPoly_lin_mul, evalComplexPoly_mulRaw,
          evalComplexPoly_linPow, evalComplexPoly_mulRaw]
        change ((m : CComplex) * evalComplexPoly q (z + t) +
            (z + t - z) * evalComplexPoly (cPolyDeriv q) (z + t)) +
          (-1 : CComplex) * ((z + t - z) * ((z + t - z) ^ (k - m) *
            (evalZPolyComplex Q (z + t) * evalComplexPoly h (z + t)))) = (0 : CComplex)
        rw [hsub, hcancel, cc_neg_one_mul, cc_add_neg]
      dsimp only [diffP, lhsP, rhsP] at hdiff_z
      rw [evalComplexPoly_addRaw, evalComplexPoly_map_mul, evalComplexPoly_addRaw,
        evalComplexPoly_map_mul, cPoly_lin_mul, cPoly_lin_mul] at hdiff_z
      have h1 : (m : CComplex) * evalComplexPoly q z = (0, 0) := by
        change ((m : CComplex) * evalComplexPoly q z + (z - z) * _) +
          (-1 : CComplex) * ((z - z) * _) = (0 : CComplex) at hdiff_z
        rwa [cc_sub_self, cc_zero_mul, cc_zero_mul, cc_mul_zero, cc_add_zero,
          cc_add_zero] at hdiff_z
      exact hqz ((CComplex.cMul_eq_zero_iff.mp h1).resolve_left fun h0 =>
        Rat.ne_of_gt (Rat.natCast_pos.mpr hm_pos) (CReal.ofRat_inj.mp (congrArg Prod.fst h0)))
    let rC := Rad.map fun c : Int => CComplex.ofRat (c : Rat)
    let diffP := cPolyAddRaw (cPolyMulRaw rC h)
      ((cPolyMulRaw (cPolyLinPow z (m - k)) q).map ((-1 : CComplex) * ·))
    have hdiff_z : evalComplexPoly diffP z = (0, 0) := by
      apply evalComplexPoly_zero_at_limit; intro n
      let t : CComplex := (CReal.ofRat (twoPowInv n), 0)
      have htnz : t ≠ (0, 0) := fun h0 =>
        Rat.ne_of_gt (twoPowInv_pos_aux n) (CReal.ofRat_inj.mp (congrArg Prod.fst h0))
      have hsub : z + t - z = t := by rw [cc_add_comm, cc_add_sub_cancel]
      have hstep : t ^ k * t ^ (m - k) * evalComplexPoly q (z + t) =
          evalZPolyComplex Rad (z + t) * (t ^ k * evalComplexPoly h (z + t)) := by
        have h1 := evalZPolyComplex_mul Rad G (z + t); rw [hdiv] at h1
        have h2 := hpeq (z + t); have h3 := hgeq (z + t); rw [hsub] at h2 h3
        have hm : t ^ m = t ^ k * t ^ (m - k) := by
          have h' := CComplex.cPow_add t k (m - k)
          rwa [Nat.add_sub_cancel' (Nat.le_of_lt hkm)] at h'
        change evalZPolyComplex P (z + t) = _ at h2; change evalZPolyComplex G (z + t) = _ at h3
        rw [← hm, ← h2, ← h3, h1]
      have hfac : t ^ k * (t ^ (m - k) * evalComplexPoly q (z + t) -
          evalZPolyComplex Rad (z + t) * evalComplexPoly h (z + t)) = (0 : CComplex) := by
        rw [cc_mul_sub, ← cc_mul_assoc, hstep,
          show t ^ k * (evalZPolyComplex Rad (z + t) * evalComplexPoly h (z + t)) =
            evalZPolyComplex Rad (z + t) * (t ^ k * evalComplexPoly h (z + t)) by ac_rfl,
          cc_sub_self]
      have heq0 := (cc_eq_of_sub_eq_zero ((CComplex.cMul_eq_zero_iff.mp hfac).resolve_left
        (cComplex_pow_ne_zero htnz k))).symm
      dsimp only [diffP]
      rw [evalComplexPoly_addRaw, evalComplexPoly_mulRaw, evalComplexPoly_map_mul,
        evalComplexPoly_mulRaw, evalComplexPoly_linPow]
      change evalZPolyComplex Rad (z + t) * evalComplexPoly h (z + t) +
        (-1 : CComplex) * ((z + t - z) ^ (m - k) * evalComplexPoly q (z + t)) = (0 : CComplex)
      rw [hsub, heq0, cc_neg_one_mul, cc_add_neg]
    dsimp only [diffP] at hdiff_z
    rw [evalComplexPoly_addRaw, evalComplexPoly_mulRaw, evalComplexPoly_map_mul,
      evalComplexPoly_mulRaw, evalComplexPoly_linPow] at hdiff_z
    rw [show (z - z) ^ (m - k) = (0, 0) by
      rw [← Nat.sub_add_cancel (Nat.sub_pos_of_lt hkm)]
      change (z - z) * (z - z) ^ (m - k - 1) = (0 : CComplex)
      rw [cc_sub_self, cc_zero_mul]] at hdiff_z
    change evalZPolyComplex Rad z * evalComplexPoly h z + (-1 : CComplex) * ((0 : CComplex) * _) = 0
      at hdiff_z
    rw [cc_zero_mul, cc_mul_zero, cc_add_zero] at hdiff_z
    exact (CComplex.cMul_eq_zero_iff.mp hdiff_z).resolve_right hhz

theorem qqbar_verify_factor_div_sound {P Cof Fac : FmpzPoly} {enc ev : AcbVal} {z0 : CComplex}
    (hdiv : zPolyMul Cof Fac = P) (hFacNe : Fac ≠ [])
    (hroot : evalZPolyComplex P z0 = (0, 0)) (hz : enc.contains z0)
    (hev : ∀ w : CComplex, enc.contains w → ev.contains (evalZPolyComplex Cof w))
    (hev0 : ¬ ev.contains (0, 0))
    (huniq : ∀ w : CComplex, enc.contains w → evalZPolyComplex P w = (0, 0) → w = z0) :
    Fac ≠ [] ∧ evalZPolyComplex Fac z0 = (0, 0) ∧
    (∀ w : CComplex, enc.contains w → evalZPolyComplex Fac w = (0, 0) → w = z0) := by
  have hmul : ∀ w : CComplex, evalZPolyComplex Cof w * evalZPolyComplex Fac w =
      evalZPolyComplex P w := fun w => by rw [← evalZPolyComplex_mul, hdiv]
  refine ⟨hFacNe, (CComplex.cMul_eq_zero_iff.mp (hroot ▸ hmul z0)).resolve_left
    (fun h0 => hev0 (h0 ▸ hev z0 hz)), fun w hw hfw => by
      apply huniq w hw; rw [← hmul w, hfw]; exact cc_mul_zero _⟩

/-- Generalized `qqbar_equal` soundness supporting any sound Horner derivative enclosure `D`
and the constant-quotient (`qx.length ≤ 1` / `qy.length ≤ 1`) fast branches! -/
theorem qqbar_equal_general_sound {Px Py G Qx Qy : FmpzPoly} {bx by_ hull D : AcbVal}
    {zx zy : CComplex}
    (hPxNe : Px ≠ []) (hPyNe : Py ≠ [])
    (hQx : zPolyMul Qx G = Px) (hQy : zPolyMul Qy G = Py)
    (hrootx : evalZPolyComplex Px zx = (0, 0)) (hrooty : evalZPolyComplex Py zy = (0, 0))
    (hx : bx.contains zx) (hy : by_.contains zy)
    (hxOk : Qx.length ≤ 1 ∨ ∃ ev : AcbVal,
      (∀ w : CComplex, bx.contains w → ev.contains (evalZPolyComplex Qx w)) ∧
      ¬ ev.contains (0, 0))
    (hyOk : Qy.length ≤ 1 ∨ ∃ ev : AcbVal,
      (∀ w : CComplex, by_.contains w → ev.contains (evalZPolyComplex Qy w)) ∧
      ¬ ev.contains (0, 0))
    (hQxNorm : zPolyIsNormal Qx) (hQyNorm : zPolyIsNormal Qy)
    (hsubx : ∀ w : CComplex, bx.contains w → hull.contains w)
    (hsuby : ∀ w : CComplex, by_.contains w → hull.contains w)
    (hD : ∀ u : CComplex, hull.contains u → D.contains (evalZPolyComplex (zPolyDeriv G) u))
    (hD0 : ¬ D.contains (0, 0)) :
    zx = zy := by
  have hconst_nz : ∀ (Q P : FmpzPoly) (z : CComplex), zPolyIsNormal Q → Q.length ≤ 1 →
      zPolyMul Q G = P → P ≠ [] → evalZPolyComplex Q z ≠ (0, 0) := by
    intro Q P z hQn hQl hQG hPne
    cases Q with
    | nil => rw [zPolyZero_mul] at hQG; exact absurd hQG.symm hPne
    | cons c cs =>
      cases cs with
      | cons _ _ => simp at hQl
      | nil =>
        have hc_ne : c ≠ 0 := by
          have := zPolyIsNormal_last_ne_zero hQn (by simp); simpa using this
        intro h0; change CComplex.ofRat (c : Rat) + z * 0 = (0, 0) at h0
        have h1 := congrArg Prod.fst h0
        change CReal.ofRat (c : Rat) + (z.1 * 0 - z.2 * 0) = CReal.ofRat 0 at h1
        rw [CReal.mul_zero, CReal.mul_zero, CReal.sub_zero, CReal.add_zero] at h1
        exact hc_ne (Rat.intCast_inj.mp (show (c : Rat) = ((0 : Int) : Rat) from
          CReal.ofRat_inj.mp h1))
  have hg_zero : ∀ (Q P : FmpzPoly) (b : AcbVal) (z : CComplex), P ≠ [] → zPolyMul Q G = P →
      evalZPolyComplex P z = (0, 0) → b.contains z → zPolyIsNormal Q →
      (Q.length ≤ 1 ∨ ∃ ev : AcbVal,
        (∀ w, b.contains w → ev.contains (evalZPolyComplex Q w)) ∧ ¬ ev.contains (0, 0)) →
      evalZPolyComplex G z = (0, 0) := by
    intro Q P b z hPne hQG hroot hb hQn hOk
    have hmul := evalZPolyComplex_mul Q G z; rw [hQG, hroot] at hmul
    rcases CComplex.cMul_eq_zero_iff.mp hmul.symm with hq0 | hg0
    · rcases hOk with hlen | ⟨ev, hev, hev0⟩
      · exact absurd hq0 (hconst_nz Q P z hQn hlen hQG hPne)
      · exact absurd (hq0 ▸ hev z hb) hev0
    · exact hg0
  exact qqbar_unique_root_of_any_deriv_encl hD hD0 zx zy (hsubx zx hx) (hsuby zy hy)
    (hg_zero Qx Px bx zx hPxNe hQx hrootx hx hQxNorm hxOk)
    (hg_zero Qy Py by_ zy hPyNe hQy hrooty hy hQyNorm hyOk)

/-! ## 5. Layer 5–7 Roots of Unity, Scaling, Composed Ops, & Derived Arithmetic -/

/-- Minimal trigonometric identities over `Ref/Real.lean` required for `qqbar_root_of_unity`
(`qr ∉ {1, 2, 4}`), matching `AcbMath.RealTransLaws` cleanly (`0` `sorry`). -/
structure QqbarTrigLaws : Prop where
  cPi_pos : (0 : CReal) < cPi
  cExp_zero : cExp 0 = 1
  cSin_zero : cSin 0 = 0
  cCos_zero : cCos 0 = 1
  cSin_cCos_add : ∀ x y : CReal,
    cSin (x + y) = cSin x * cCos y + cCos x * cSin y ∧
    cCos (x + y) = cCos x * cCos y - cSin x * cSin y
  cSin_cCos_half_pi : cSin (CReal.ofRat (1 / 2) * cPi) = 1 ∧ cCos (CReal.ofRat (1 / 2) * cPi) = 0
  cCos_ne_one_of_pos_lt_two_pi : ∀ θ : CReal, (0 : CReal) < θ → θ < CReal.ofRat 2 * cPi →
    cCos θ ≠ 1

theorem cComplexExp_imag_pow (hT : QqbarTrigLaws) (θ : CReal) (n : Nat) :
    (cComplexExp (0, θ)) ^ n = cComplexExp (0, (n : CReal) * θ) := by
  induction n with
  | zero =>
    unfold cComplexExp; dsimp only
    rw [show ((0 : Nat) : CReal) * θ = 0 from CReal.zero_mul θ, hT.cExp_zero, hT.cCos_zero,
      hT.cSin_zero]
    exact Prod.ext (CReal.mul_one 1).symm (CReal.mul_zero 1).symm
  | succ k ih =>
    change CComplex.cMul (cComplexExp (0, θ)) ((cComplexExp (0, θ)) ^ k) = _
    rw [ih]; unfold cComplexExp; dsimp only; rw [hT.cExp_zero]
    have hadd := hT.cSin_cCos_add θ ((k : CReal) * θ)
    rw [show ((k + 1 : Nat) : CReal) * θ = θ + (k : CReal) * θ by
      change CReal.ofRat ((k + 1 : Nat) : Rat) * θ = _
      rw [Rat.natCast_add, show ((1 : Nat) : Rat) = 1 from rfl, CReal.ofRat_add, CReal.ofRat_one,
        CReal.add_mul, CReal.one_mul, CReal.add_comm]; rfl, hadd.1, hadd.2]
    exact Prod.ext (by simp only [CComplex.cMul, CReal.one_mul])
      (by simp only [CComplex.cMul, CReal.one_mul, CReal.add_comm])

theorem cSin_cCos_two_pi_nat (hT : QqbarTrigLaws) (k : Nat) :
    cSin ((k : CReal) * (CReal.ofRat 2 * cPi)) = 0 ∧
    cCos ((k : CReal) * (CReal.ofRat 2 * cPi)) = 1 := by
  have hpi : cSin cPi = 0 ∧ cCos cPi = -1 := by
    have h := hT.cSin_cCos_add (CReal.ofRat (1 / 2) * cPi) (CReal.ofRat (1 / 2) * cPi)
    rw [show CReal.ofRat (1 / 2) * cPi + CReal.ofRat (1 / 2) * cPi = cPi by
          rw [← CReal.add_mul, ← CReal.ofRat_add, ← r_two_mul, r_two_mul_half, CReal.ofRat_one,
            CReal.one_mul], hT.cSin_cCos_half_pi.1, hT.cSin_cCos_half_pi.2] at h
    exact ⟨by rw [h.1, CReal.mul_zero, CReal.zero_mul, CReal.add_zero],
           by rw [h.2, CReal.mul_zero, CReal.mul_one, CReal.zero_sub]⟩
  have h2pi : cSin (CReal.ofRat 2 * cPi) = 0 ∧ cCos (CReal.ofRat 2 * cPi) = 1 := by
    have h := hT.cSin_cCos_add cPi cPi; rw [← cr_two_mul, hpi.1, hpi.2] at h
    exact ⟨by rw [h.1, CReal.zero_mul, CReal.mul_zero, CReal.add_zero],
           by rw [h.2, CReal.neg_mul, CReal.mul_neg, CReal.neg_neg, CReal.mul_one, CReal.mul_zero,
                  CReal.sub_zero]⟩
  induction k with
  | zero =>
    rw [show ((0 : Nat) : CReal) * (CReal.ofRat 2 * cPi) = 0 from CReal.zero_mul _]
    exact ⟨hT.cSin_zero, hT.cCos_zero⟩
  | succ j ih =>
    have h := hT.cSin_cCos_add ((j : CReal) * (CReal.ofRat 2 * cPi)) (CReal.ofRat 2 * cPi)
    rw [show ((j + 1 : Nat) : CReal) * (CReal.ofRat 2 * cPi) =
      (j : CReal) * (CReal.ofRat 2 * cPi) + CReal.ofRat 2 * cPi by
      change CReal.ofRat ((j + 1 : Nat) : Rat) * _ = _
      rw [Rat.natCast_add, show ((1 : Nat) : Rat) = 1 from rfl, CReal.ofRat_add, CReal.ofRat_one,
        CReal.add_mul, CReal.one_mul]; rfl, h.1, h.2, ih.1, ih.2, h2pi.1, h2pi.2]
    exact ⟨by rw [CReal.zero_mul, CReal.mul_zero, CReal.add_zero],
           by rw [CReal.mul_one, CReal.mul_zero, CReal.sub_zero]⟩

theorem qqbar_root_of_unity_primitive (hT : QqbarTrigLaws) {pr qr g : Nat}
    (hqr : 2 ≤ qr) (_hpr1 : 1 ≤ pr) (_hprLt : pr < qr) (hcop : Nat.gcd pr qr = 1) :
    let θ : CReal := CReal.ofRat 2 * cPi * CReal.ofRat ((pr : Rat) / (qr : Rat))
    let z : CComplex := cComplexExp (0, θ)
    IsPrimitiveRootOfUnity qr z ∧ cComplexPow z (qr * g) = (1, 0) := by
  dsimp only
  let θ : CReal := CReal.ofRat 2 * cPi * CReal.ofRat ((pr : Rat) / (qr : Rat))
  let z : CComplex := cComplexExp (0, θ)
  have hqr_pos : 0 < qr := Nat.lt_of_lt_of_le (by decide) hqr
  have hqrNe : (qr : Rat) ≠ 0 := Rat.ne_of_gt (Rat.natCast_pos.mpr hqr_pos)
  have hz_qr : z ^ qr = (1, 0) := by
    rw [cComplexExp_imag_pow hT, show (qr : CReal) * θ = (pr : CReal) * (CReal.ofRat 2 * cPi) by
      dsimp only [θ]
      have h1 : CReal.ofRat (qr : Rat) * CReal.ofRat ((pr : Rat) / (qr : Rat)) =
          CReal.ofRat (pr : Rat) := by
        rw [← CReal.ofRat_mul, Rat.mul_comm, Rat.div_mul_cancel hqrNe]
      change CReal.ofRat (qr : Rat) * (CReal.ofRat 2 * cPi * _) = CReal.ofRat (pr : Rat) * _
      rw [← h1]; ac_rfl]
    unfold cComplexExp; dsimp only
    rw [hT.cExp_zero, (cSin_cCos_two_pi_nat hT pr).1, (cSin_cCos_two_pi_nat hT pr).2]
    exact Prod.ext (CReal.mul_one 1) (CReal.mul_zero 1)
  have hprim : IsPrimitiveRootOfUnity qr z := by
    refine ⟨hqr_pos, hz_qr, fun d hd1 hdlt hzd => ?_⟩
    have hndvd : ¬ qr ∣ d * pr := fun hdvd => by
      have hcop' : Nat.gcd qr pr = 1 := Nat.gcd_comm pr qr ▸ hcop
      exact Nat.not_le.mpr hdlt (Nat.le_of_dvd hd1 (Nat.Coprime.dvd_of_dvd_mul_right hcop' hdvd))
    have hmod_pos : 0 < (d * pr) % qr :=
      Nat.pos_of_ne_zero fun h => hndvd (Nat.dvd_of_mod_eq_zero h)
    let qDiv := (d * pr) / qr; let rMod := (d * pr) % qr
    have hdm : d * pr = qDiv * qr + rMod := by
      have := Nat.div_add_mod (d * pr) qr; rw [Nat.mul_comm] at this; exact this.symm
    rw [cComplexExp_imag_pow hT] at hzd; have hre := congrArg Prod.fst hzd
    unfold cComplexExp at hre; dsimp only at hre; rw [hT.cExp_zero, CReal.one_mul] at hre
    let rem : CReal := CReal.ofRat ((rMod : Rat) / (qr : Rat)) * (CReal.ofRat 2 * cPi)
    have harg : (d : CReal) * θ = (qDiv : CReal) * (CReal.ofRat 2 * cPi) + rem := by
      dsimp only [θ, rem]
      have hqRat : (d : Rat) * ((pr : Rat) / (qr : Rat)) =
          (qDiv : Rat) + (rMod : Rat) / (qr : Rat) := by
        have hdmR : (d : Rat) * (pr : Rat) = (qDiv : Rat) * (qr : Rat) + (rMod : Rat) := by
          simpa [Rat.natCast_mul, Rat.natCast_add] using congrArg (fun t : Nat => (t : Rat)) hdm
        rw [Rat.div_def, ← Rat.mul_assoc, hdmR, Rat.add_mul, Rat.mul_assoc,
          Rat.mul_inv_cancel _ hqrNe, Rat.mul_one, ← Rat.div_def]
      change CReal.ofRat (d : Rat) * (CReal.ofRat 2 * cPi * _) = CReal.ofRat (qDiv : Rat) * _ + _
      rw [show CReal.ofRat (d : Rat) *
            (CReal.ofRat 2 * cPi * CReal.ofRat ((pr : Rat) / (qr : Rat))) =
          (CReal.ofRat (d : Rat) * CReal.ofRat ((pr : Rat) / (qr : Rat))) * (CReal.ofRat 2 * cPi)
          by ac_rfl, ← CReal.ofRat_mul, hqRat, CReal.ofRat_add, CReal.add_mul]
    rw [harg, (hT.cSin_cCos_add _ rem).2, (cSin_cCos_two_pi_nat hT qDiv).1,
      (cSin_cCos_two_pi_nat hT qDiv).2] at hre
    have hcos1 : cCos rem = 1 := by
      change 1 * cCos rem - 0 * cSin rem = 1 at hre
      rwa [CReal.one_mul, CReal.zero_mul, CReal.sub_zero] at hre
    have h2pi_pos : (0 : CReal) < CReal.ofRat 2 * cPi := by
      have := CReal.mul_lt_mul_of_pos_left hT.cPi_pos
        ((CReal.ofRat_lt_iff 0 2).mpr (by decide)); rwa [CReal.mul_zero] at this
    have hfrac_pos : (0 : CReal) < CReal.ofRat ((rMod : Rat) / (qr : Rat)) := by
      apply (CReal.ofRat_lt_iff 0 _).mpr; rw [Rat.div_def]
      exact Rat.mul_pos (Rat.natCast_pos.mpr hmod_pos)
        (Rat.inv_pos.mpr (Rat.natCast_pos.mpr hqr_pos))
    have hfrac_lt1 : CReal.ofRat ((rMod : Rat) / (qr : Rat)) < 1 := by
      apply (CReal.ofRat_lt_iff _ 1).mpr
      have hm := Rat.mul_lt_mul_of_pos_right
        (Rat.natCast_lt_natCast.mpr (Nat.mod_lt (d * pr) hqr_pos))
        (Rat.inv_pos.mpr (Rat.natCast_pos.mpr hqr_pos))
      rw [Rat.mul_inv_cancel _ hqrNe] at hm; rwa [Rat.div_def]
    exact hT.cCos_ne_one_of_pos_lt_two_pi rem
      (by have := CReal.mul_lt_mul_of_pos_left h2pi_pos hfrac_pos; rwa [CReal.mul_zero] at this)
      (by have := CReal.mul_lt_mul_of_pos_right hfrac_lt1 h2pi_pos; rwa [CReal.one_mul] at this)
      hcos1
  refine ⟨hprim, ?_⟩; rw [cComplexPow_eq_cPow]
  induction g with
  | zero => simp; rfl
  | succ k ih =>
    rw [Nat.mul_succ]; change CComplex.cPow z (qr * k + qr) = (1, 0)
    rw [CComplex.cPow_add]; change z ^ (qr * k) * z ^ qr = (1 : CComplex)
    rw [ih, hz_qr]; exact cc_mul_one 1

private theorem evalZPolyComplex_eq_cSum (Q : FmpzPoly) (w : CComplex) :
    evalZPolyComplex Q w =
      cSum (fun j => CComplex.ofRat ((Q.getD j 0 : Int) : Rat) * w ^ j) Q.length := by
  induction Q with
  | nil => rfl
  | cons c cs ih =>
    simp only [List.length_cons]
    change CComplex.ofRat (c : Rat) + w * evalZPolyComplex cs w = _
    rw [ih, cSum_mul_left]
    have hshift : ∀ (f : Nat → CComplex) (n : Nat),
        f 0 + cSum (fun j => f (j + 1)) n = cSum f (n + 1) := by
      intro f n; induction n with
      | zero => simp only [cSum]; exact (cc_add_zero _).trans (cc_zero_add _).symm
      | succ t iht =>
        change f 0 + (cSum (fun j => f (j + 1)) t + f (t + 1)) = cSum f (t + 1) + f (t + 1)
        rw [← iht, cc_add_assoc]
    rw [← hshift (fun j => CComplex.ofRat (((c :: cs).getD j 0 : Int) : Rat) * w ^ j) cs.length]
    congr 1
    · exact (cc_mul_one _).symm
    · exact cSum_congr fun j _ => by
        simp only [List.getD_cons_succ]; change w * (_ * w ^ j) = _ * (w * w ^ j); ac_rfl

private theorem cComplex_mul_pow (a b : CComplex) (n : Nat) : (a * b) ^ n = a ^ n * b ^ n := by
  induction n with
  | zero => exact (cc_mul_one 1).symm
  | succ t iht => change (a * b) * (a * b) ^ t = (a * a ^ t) * (b * b ^ t); rw [iht]; ac_rfl

private theorem cComplex_ofRat_polyIntPow (s : Int) (n : Nat) :
    CComplex.ofRat ((polyIntPow s n : Int) : Rat) = CComplex.ofRat (s : Rat) ^ n := by
  induction n with
  | zero => rfl
  | succ t iht => simp only [polyIntPow, Rat.intCast_mul, CComplex.ofRat_mul_grind, iht]; rfl

theorem qqbar_make_monic_scaled_eval {P Out : FmpzPoly} {scale : Int}
    (hPlen : 2 ≤ P.length) (hOlen : Out.length = P.length)
    (hlead : Out.getD (P.length - 1) 0 = 1)
    (hcoeff : ∀ k : Nat, 1 ≤ k → k ≤ P.length - 1 →
      Out.getD (P.length - 1 - k) 0 * P.getD (P.length - 1) 0 =
        P.getD (P.length - 1 - k) 0 * polyIntPow scale k)
    (z : CComplex) :
    CComplex.ofRat ((P.getD (P.length - 1) 0 : Int) : Rat) *
      evalZPolyComplex Out (CComplex.ofRat (scale : Rat) * z) =
    CComplex.ofRat (scale : Rat) ^ (P.length - 1) * evalZPolyComplex P z := by
  have _ := hPlen
  rw [evalZPolyComplex_eq_cSum Out, evalZPolyComplex_eq_cSum P, hOlen, cSum_mul_left, cSum_mul_left]
  apply cSum_congr; intro j hj
  rw [cComplex_mul_pow]
  by_cases hjd : j = P.length - 1
  · subst hjd; rw [hlead]
    change CComplex.ofRat ((P.getD (P.length - 1) 0 : Int) : Rat) *
        ((1 : CComplex) * (CComplex.ofRat (scale : Rat) ^ (P.length - 1) *
          z ^ (P.length - 1))) = _
    rw [cc_one_mul]; ac_rfl
  · let k := P.length - 1 - j
    have hj_le := Nat.le_sub_one_of_lt hj
    have hc := hcoeff k (Nat.sub_pos_of_lt (Nat.lt_of_le_of_ne hj_le hjd))
      (Nat.sub_le (P.length - 1) j)
    rw [Nat.sub_sub_self hj_le] at hc
    have hcC : CComplex.ofRat ((Out.getD j 0 : Int) : Rat) *
        CComplex.ofRat ((P.getD (P.length - 1) 0 : Int) : Rat) =
        CComplex.ofRat ((P.getD j 0 : Int) : Rat) * CComplex.ofRat (scale : Rat) ^ k := by
      rw [← cComplex_ofRat_polyIntPow scale k, ← CComplex.ofRat_mul_grind,
        ← CComplex.ofRat_mul_grind, ← Rat.intCast_mul, ← Rat.intCast_mul, hc]
    have hspow : CComplex.ofRat (scale : Rat) ^ k * CComplex.ofRat (scale : Rat) ^ j =
        CComplex.ofRat (scale : Rat) ^ (P.length - 1) := by
      have h := CComplex.cPow_add (CComplex.ofRat (scale : Rat)) k j
      rw [Nat.sub_add_cancel hj_le] at h; exact h.symm
    rw [show CComplex.ofRat ((P.getD (P.length - 1) 0 : Int) : Rat) *
          (CComplex.ofRat ((Out.getD j 0 : Int) : Rat) *
            (CComplex.ofRat (scale : Rat) ^ j * z ^ j)) =
        (CComplex.ofRat ((Out.getD j 0 : Int) : Rat) *
          CComplex.ofRat ((P.getD (P.length - 1) 0 : Int) : Rat)) *
          (CComplex.ofRat (scale : Rat) ^ j * z ^ j) by ac_rfl,
      hcC, show CComplex.ofRat ((P.getD j 0 : Int) : Rat) * CComplex.ofRat (scale : Rat) ^ k *
          (CComplex.ofRat (scale : Rat) ^ j * z ^ j) =
        (CComplex.ofRat (scale : Rat) ^ k * CComplex.ofRat (scale : Rat) ^ j) *
          (CComplex.ofRat ((P.getD j 0 : Int) : Rat) * z ^ j) by ac_rfl, hspow]

theorem qqbar_poly_unscale_eval {F Out : FmpzPoly} {scale : Int}
    (hOlen : Out.length = F.length)
    (hcoeff : ∀ i : Nat, i < F.length → Out.getD i 0 = F.getD i 0 * polyIntPow scale i)
    (z : CComplex) :
    evalZPolyComplex Out z = evalZPolyComplex F (CComplex.ofRat (scale : Rat) * z) := by
  rw [evalZPolyComplex_eq_cSum Out, evalZPolyComplex_eq_cSum F, hOlen]
  apply cSum_congr; intro j hj
  rw [hcoeff j hj, Rat.intCast_mul, CComplex.ofRat_mul_grind, cComplex_ofRat_polyIntPow,
    cComplex_mul_pow]; ac_rfl

theorem qqbar_add_rat_horner_step {p q : Int} (hq : q ≠ 0) (α : CComplex) :
    let r : CComplex := (CReal.ofRat ((p : Rat) / (q : Rat)), 0)
    evalZPolyComplex [-p, q] (α + r) = CComplex.ofRat (q : Rat) * α := by
  dsimp only
  have hqR : (q : Rat) ≠ 0 := fun h =>
    hq (Rat.intCast_inj.mp (show (q : Rat) = ((0 : Int) : Rat) from h))
  have hmul : CComplex.ofRat ((p : Rat) / (q : Rat)) * CComplex.ofRat (q : Rat) =
      CComplex.ofRat (p : Rat) := by
    rw [← CComplex.ofRat_mul_grind, Rat.div_mul_cancel hqR]
  change CComplex.ofRat ((-p : Int) : Rat) +
      (α + CComplex.ofRat ((p : Rat) / (q : Rat))) * (CComplex.ofRat (q : Rat) + _ * 0) =
    CComplex.ofRat (q : Rat) * α
  rw [Rat.intCast_neg, CComplex.ofRat_neg_grind, cc_mul_zero, cc_add_zero, cc_add_mul, hmul,
    show -CComplex.ofRat (p : Rat) + (α * CComplex.ofRat (q : Rat) + CComplex.ofRat (p : Rat)) =
      CComplex.ofRat (q : Rat) * α + (CComplex.ofRat (p : Rat) + -CComplex.ofRat (p : Rat)) by
        ac_rfl, cc_add_neg, cc_add_zero]

theorem qqbar_mul_rat_eval {P Out : FmpzPoly} {p q : Int} (hq : q ≠ 0)
    (hOlen : Out.length = P.length)
    (hcoeff : ∀ i : Nat, i < P.length →
      Out.getD i 0 = P.getD i 0 * (polyIntPow q i * polyIntPow p (P.length - 1 - i)))
    (α : CComplex) :
    evalZPolyComplex Out (CComplex.ofRat ((p : Rat) / (q : Rat)) * α) =
      CComplex.ofRat (p : Rat) ^ (P.length - 1) * evalZPolyComplex P α := by
  have hqR : (q : Rat) ≠ 0 := fun h =>
    hq (Rat.intCast_inj.mp (show (q : Rat) = ((0 : Int) : Rat) from h))
  have hcancel : ∀ j : Nat,
      CComplex.ofRat (q : Rat) ^ j * CComplex.ofRat ((p : Rat) / (q : Rat)) ^ j =
        CComplex.ofRat (p : Rat) ^ j := fun j => by
    rw [← cComplex_mul_pow, ← CComplex.ofRat_mul_grind, Rat.mul_comm, Rat.div_mul_cancel hqR]
  rw [evalZPolyComplex_eq_cSum Out, evalZPolyComplex_eq_cSum P, hOlen, cSum_mul_left]
  apply cSum_congr; intro j hj
  rw [hcoeff j hj, Rat.intCast_mul, Rat.intCast_mul, CComplex.ofRat_mul_grind,
    CComplex.ofRat_mul_grind, cComplex_ofRat_polyIntPow q j,
    cComplex_ofRat_polyIntPow p (P.length - 1 - j), cComplex_mul_pow]
  have hpowP : CComplex.ofRat (p : Rat) ^ (P.length - 1 - j) * CComplex.ofRat (p : Rat) ^ j =
      CComplex.ofRat (p : Rat) ^ (P.length - 1) := by
    have h := CComplex.cPow_add (CComplex.ofRat (p : Rat)) (P.length - 1 - j) j
    rw [Nat.sub_add_cancel (Nat.le_sub_one_of_lt hj)] at h; exact h.symm
  rw [show CComplex.ofRat ((P.getD j 0 : Int) : Rat) *
        (CComplex.ofRat (q : Rat) ^ j * CComplex.ofRat (p : Rat) ^ (P.length - 1 - j)) *
        (CComplex.ofRat ((p : Rat) / (q : Rat)) ^ j * α ^ j) =
      CComplex.ofRat ((P.getD j 0 : Int) : Rat) * α ^ j *
        (CComplex.ofRat (p : Rat) ^ (P.length - 1 - j) *
          (CComplex.ofRat (q : Rat) ^ j * CComplex.ofRat ((p : Rat) / (q : Rat)) ^ j)) by ac_rfl,
    hcancel j, hpowP, cc_mul_comm]

private theorem zPoly_toQ_monic {P : FmpzPoly} (hPn : zPolyIsNormal P) (hPl : 2 ≤ P.length)
    (hPd : zPolyLead P = 1) : qPolyIsMonic (P.map fun c : Int => (c : Rat)) := by
  have hQn : qPolyIsNormal (P.map fun c : Int => (c : Rat)) := by
    have h1 := zPolyToQ_normalise P; rw [← hPn] at h1; exact h1.symm
  refine ⟨hQn, by cases P <;> simp at hPl ⊢, ?_⟩
  unfold qPolyLead; rw [← hQn]
  have hlast : ∀ l : FmpzPoly, polyLastD (l.map fun c : Int => (c : Rat)) 0 =
      ((polyLastD l (0 : Int) : Int) : Rat) := by
    intro l; induction l with
    | nil => rfl
    | cons a as ih => cases as with | nil => rfl | cons b bs => simpa [polyLastD] using ih
  rw [hlast P, ← show zPolyLead P = polyLastD P (0 : Int) by unfold zPolyLead; rw [← hPn], hPd]
  rfl

theorem composed_pow_spec_root {M Rz : FmpzPoly} {α : CComplex} {e : Nat}
    (hMnorm : zPolyIsNormal M) (hMlen : 2 ≤ M.length) (hMlead : zPolyLead M = 1)
    (hroot : evalZPolyComplex M α = (0, 0))
    (hRz : (Rz.map fun c : Int => (c : Rat)) =
      charpoly (qMatPowSpec (companionMatSpec (M.map fun c : Int => (c : Rat))) e)) :
    evalZPolyComplex Rz (α ^ e) = (0, 0) := by
  let MQ : FmpqPoly := M.map fun c : Int => (c : Rat)
  have h := companionPow_root (zPoly_toQ_monic hMnorm hMlen hMlead)
    (by rw [List.length_map]; exact hMlen)
    (by change evalQPolyComplex (zPolyToQ M) α = (0, 0)
        rwa [← evalZPolyComplex_eq_evalQPolyComplex]) e
  have hspec_eq : qMatPowSpec (companionMatSpec MQ) e = qMatPow (companionMat MQ) e := by
    change qMatPowSpec (companionMat MQ) e = qMatPow (companionMat MQ) e
    clear hRz h; induction e with | zero => rfl | succ k ihk => unfold qMatPowSpec qMatPow; rw [ihk]
  rw [evalZPolyComplex_eq_evalQPolyComplex]
  change evalQPolyComplex (Rz.map fun c : Int => (c : Rat)) (α ^ e) = (0, 0)
  rw [hRz, hspec_eq]; exact h

theorem composed_op_spec_root {PA PB Rz : FmpzPoly} {α β : CComplex} {isMul : Bool}
    (hAnorm : zPolyIsNormal PA) (hAlen : 2 ≤ PA.length) (hAlead : zPolyLead PA = 1)
    (hBnorm : zPolyIsNormal PB) (hBlen : 2 ≤ PB.length) (hBlead : zPolyLead PB = 1)
    (hrootA : evalZPolyComplex PA α = (0, 0)) (hrootB : evalZPolyComplex PB β = (0, 0))
    (hRz : (Rz.map fun c : Int => (c : Rat)) =
      charpoly (if isMul = false
        then kroneckerSumSpec (companionMatSpec (PA.map fun c : Int => (c : Rat)))
          (companionMatSpec (PB.map fun c : Int => (c : Rat)))
        else kroneckerProdSpec (companionMatSpec (PA.map fun c : Int => (c : Rat)))
          (companionMatSpec (PB.map fun c : Int => (c : Rat))))) :
    evalZPolyComplex Rz (if isMul = false then α + β else α * β) = (0, 0) := by
  have hAm := zPoly_toQ_monic hAnorm hAlen hAlead; have hBm := zPoly_toQ_monic hBnorm hBlen hBlead
  have hAr : evalQPolyComplex (PA.map fun c : Int => (c : Rat)) α = (0, 0) := by
    change evalQPolyComplex (zPolyToQ PA) α = (0, 0); rwa [← evalZPolyComplex_eq_evalQPolyComplex]
  have hBr : evalQPolyComplex (PB.map fun c : Int => (c : Rat)) β = (0, 0) := by
    change evalQPolyComplex (zPolyToQ PB) β = (0, 0); rwa [← evalZPolyComplex_eq_evalQPolyComplex]
  have hAd : 2 ≤ (PA.map fun c : Int => (c : Rat)).length := by rw [List.length_map]; exact hAlen
  have hBd : 2 ≤ (PB.map fun c : Int => (c : Rat)).length := by rw [List.length_map]; exact hBlen
  rw [evalZPolyComplex_eq_evalQPolyComplex]
  change evalQPolyComplex (Rz.map fun c : Int => (c : Rat)) _ = (0, 0); rw [hRz]
  cases isMul
  · exact composedSum_root hAm hAd hBm hBd hAr hBr
  · exact composedProd_root hAm hAd hBm hBd hAr hBr

theorem qqbar_abs_real_pos {x : CReal} (hx : 0 ≤ x) :
    (x, (0 : CReal)) = (cSqrt (x * x + 0 * 0), 0) := by
  rw [CReal.mul_zero, CReal.add_zero, CReal.eq_of_sq_eq (cSqrt_nonneg _) hx
    (cSqrt_mul_self (CReal.sq_nonneg x))]

theorem qqbar_abs_real_neg {x : CReal} (hx : x ≤ 0) :
    (-x, (0 : CReal)) = (cSqrt (x * x + 0 * 0), 0) := by
  rw [show x * x + (0 : CReal) * 0 = (-x) * (-x) by
      rw [CReal.mul_zero, CReal.add_zero, CReal.neg_mul, CReal.mul_neg, CReal.neg_neg],
    CReal.eq_of_sq_eq (cSqrt_nonneg _) (cr_neg_nonneg hx) (cSqrt_mul_self (CReal.sq_nonneg (-x)))]

theorem qqbar_abs_from_abs2 (z : CComplex) :
    caComplexSqrt (z.1 * z.1 + z.2 * z.2, 0) = (cSqrt (z.1 * z.1 + z.2 * z.2), 0) := by
  unfold caComplexSqrt caComplexAbs
  have hr : cSqrt ((z.1 * z.1 + z.2 * z.2) * (z.1 * z.1 + z.2 * z.2) + 0 * 0) =
      z.1 * z.1 + z.2 * z.2 := by
    rw [CReal.mul_zero, CReal.add_zero]
    exact CReal.eq_of_sq_eq (cSqrt_nonneg _)
      (CReal.add_nonneg (CReal.sq_nonneg z.1) (CReal.sq_nonneg z.2))
      (cSqrt_mul_self (CReal.sq_nonneg (z.1 * z.1 + z.2 * z.2)))
  dsimp only; simp only [CReal.le_refl, ↓reduceIte, hr]
  refine Prod.ext (congrArg cSqrt ?_) ?_
  · rw [← cr_two_mul, ← CReal.mul_assoc, ← CReal.ofRat_mul, r_half_mul_two, CReal.ofRat_one,
      CReal.one_mul]
  · dsimp only; rw [CReal.sub_self, CReal.mul_zero]
    exact CReal.eq_of_sq_eq (cSqrt_nonneg 0) (CReal.le_refl 0)
      (by rw [cSqrt_mul_self (CReal.le_refl 0), CReal.mul_zero])

end

/-! ## 6. `#assert_std3` Verification Guards -/

#assert_std3 qqbar_arb_contains_sound
#assert_std3 qqbar_arb_hull_sound
#assert_std3 qqbar_arb_intersect_sound
#assert_std3 banach_fixed_point_box
#assert_std3 qqbar_krawczyk_exists_unique
#assert_std3 qqbar_interval_newton_step
#assert_std3 qqbar_poly_cert_real_sound
#assert_std3 zPoly_sqfree_rad_root_iff
#assert_std3 qqbar_verify_factor_div_sound
#assert_std3 qqbar_equal_general_sound
#assert_std3 qqbar_root_of_unity_primitive
#assert_std3 qqbar_make_monic_scaled_eval
#assert_std3 qqbar_poly_unscale_eval
#assert_std3 qqbar_mul_rat_eval
#assert_std3 composed_pow_spec_root
#assert_std3 composed_op_spec_root
#assert_std3 qqbar_abs_from_abs2

end LeanQbe.T.Examples.Flint.Proofs
