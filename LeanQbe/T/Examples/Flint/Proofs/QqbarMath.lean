/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Flint.Ref.Real
public import LeanQbe.T.Examples.Flint.Ref.Poly
public import LeanQbe.T.Examples.Flint.Spec.Arb
public import LeanQbe.T.Examples.Flint.Proofs.RealAlgebra
public import LeanQbe.T.Examples.Flint.Proofs.RealGrind
import Init.Data.Rat.Lemmas
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Native.Std3Guard

/-!
# Zero-Mathlib `qqbar` Root-Isolation & Unary Closure Proofs (`Flint/Proofs/QqbarMath.lean`)

Pure `<= std3`, `0`-`sorry` mathematical foundation for FLINT 3 / `qqbar`:
1. `QqbarValid`, exact `ArbVal`/`AcbVal` arithmetic, `acbOverlaps`, `acbSubBox`,
   and `qqbar_ne_of_disjoint`.
2. Zero-calculus complex polynomial interval-derivative root uniqueness:
   exact algebraic divided difference `evalZPolyComplex_sub_eq_mul_divDiff`, direct power-sum
   enclosure `acbEvalPolyDeriv_contains_divDiff`, universal convex mean-value enclosure
   `any_deriv_encl_contains_divDiff` (covering Horner `qqbar_eval_poly_deriv_acb`),
   `qqbar_unique_root_of_deriv_nonzero`, `qqbar_unique_root_of_any_deriv_encl`,
   `qqbar_equal_of_common_poly_hull`, and `qqbar_equal_of_gcd_hull`.
3. Unary closure (`qqbar_neg_poly`, `qqbar_conj_poly`, `qqbar_inv_poly`, `qqbar_sqrt_poly`,
   `qqbar_rat_poly`), Musser factor selection (`qqbar_simplify_factor_sound`), and cyclotomic
   root-of-unity soundness (`qqbar_cyclotomic_root_of_primitive`, `qqbar_cyclotomic_factor_sound`).

Companion modules: `MatrixCharpolyMath.lean` (determinant, Faddeev–LeVerrier, Newton's identities)
and `QqbarNewtonMath.lean` (companion matrix, Kronecker & Newton–Girard composed sum/product).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Flint.Proofs

open LeanQbe.T.Examples.Flint.Ref
open LeanQbe.T.Examples.Flint.Spec

/-! ## 0. Private Pure-Kernel `Nat`, `Rat`, `CReal`, & `CComplex` Micro-Kit -/

private local instance : Std.Associative (α := Nat) (· + ·) := ⟨Nat.add_assoc⟩
private local instance : Std.Commutative (α := Nat) (· + ·) := ⟨Nat.add_comm⟩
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

private theorem r_inv_one : (1 : Rat)⁻¹ = 1 := by
  have h := Rat.mul_inv_cancel (1 : Rat) (by decide); rwa [Rat.one_mul] at h
private theorem r_div_one (a : Rat) : a / 1 = a := by rw [Rat.div_def, r_inv_one, Rat.mul_one]
private theorem r_sub_zero (a : Rat) : a - 0 = a := by
  rw [Rat.sub_eq_add_neg, Rat.neg_zero, Rat.add_zero]
private theorem r_sub_mul (a b c : Rat) : (a - b) * c = a * c - b * c := by
  rw [Rat.sub_eq_add_neg, Rat.add_mul, Rat.neg_mul, ← Rat.sub_eq_add_neg]
private theorem r_add_le {a b c d : Rat} (h1 : a ≤ b) (h2 : c ≤ d) : a + c ≤ b + d :=
  Rat.le_trans (Rat.add_le_add_right.mpr h1) (Rat.add_le_add_left.mpr h2)
private theorem r_sub_le_sub {a b c d : Rat} (h1 : a ≤ b) (h2 : c ≤ d) : a - d ≤ b - c := by
  rw [Rat.sub_eq_add_neg, Rat.sub_eq_add_neg]; exact r_add_le h1 (Rat.neg_le_neg h2)
private theorem r_sub_le_of_le_add {a b c : Rat} (h : a ≤ b + c) : a - b ≤ c := by
  have h1 := Rat.add_le_add_right (c := -b).mpr h
  rwa [← Rat.sub_eq_add_neg, show b + c + -b = c + (b + -b) by ac_rfl,
    Rat.add_neg_cancel, Rat.add_zero] at h1
private theorem r_le_sub_of_add_le {a b c : Rat} (h : a + b ≤ c) : a ≤ c - b := by
  have h1 := Rat.add_le_add_right (c := -b).mpr h
  rwa [Rat.add_assoc, Rat.add_neg_cancel, Rat.add_zero, ← Rat.sub_eq_add_neg] at h1
private theorem r_sub_nonneg {a b : Rat} (h : a ≤ b) : 0 ≤ b - a := by
  have h1 := Rat.add_le_add_right (c := -a).mpr h
  rwa [Rat.add_neg_cancel, ← Rat.sub_eq_add_neg] at h1
private theorem r_neg_le_of_nonneg {a b : Rat} (ha : 0 ≤ a) (hb : 0 ≤ b) : -b ≤ a :=
  Rat.le_trans (Rat.neg_zero ▸ Rat.neg_le_neg hb) ha
private theorem r_le_max_left (a b : Rat) : a ≤ max a b := by
  change a ≤ if a ≤ b then b else a; split; assumption; exact Rat.le_refl
private theorem r_le_max_right (a b : Rat) : b ≤ max a b := by
  change b ≤ if a ≤ b then b else a; split; exact Rat.le_refl
  rename_i h; exact Rat.le_of_lt (Rat.not_le.mp h)
private theorem r_half_nn : (0 : Rat) ≤ 1 / 2 := by
  rw [Rat.div_def, Rat.one_mul]; exact Rat.le_of_lt (Rat.inv_pos.mpr (by decide))
private theorem r_half_add_half : (1 / 2 : Rat) + (1 / 2 : Rat) = 1 := by
  have h11 : (1 : Rat) + 1 = 2 := by
    change ((1 : Nat) : Rat) + ((1 : Nat) : Rat) = ((2 : Nat) : Rat); rw [← Rat.natCast_add]
  rw [Rat.div_def, ← Rat.add_mul, h11, Rat.mul_inv_cancel (2 : Rat) (by decide)]
private theorem r_half_mul_half : (1 / 2 : Rat) * (1 / 2 : Rat) = 1 / 4 := by
  simp only [Rat.div_def, Rat.one_mul]; rw [← Rat.inv_mul_rev]
  congr 1; change ((2 : Nat) : Rat) * ((2 : Nat) : Rat) = ((4 : Nat) : Rat); rw [← Rat.natCast_mul]
private theorem cr_add_le {a b c d : CReal} (h1 : a ≤ b) (h2 : c ≤ d) : a + c ≤ b + d :=
  CReal.le_trans (CReal.add_le_add_right c h1) (CReal.add_le_add_left b h2)
private theorem cr_neg_nonneg {a : CReal} (h : a ≤ 0) : 0 ≤ -a :=
  CReal.neg_zero ▸ CReal.neg_le_neg h
private theorem cr_le_add_of_sub_le {a b c : CReal} (h : a - b ≤ c) : a ≤ b + c := by
  have h1 := CReal.add_le_add_left b h
  rwa [CReal.sub_eq_add_neg, show b + (a + -b) = a + (b + -b) by ac_rfl,
    CReal.add_neg_cancel, CReal.add_zero] at h1
private theorem cr_le_add_of_neg_le_sub {a b c : CReal} (h : -c ≤ a - b) : b ≤ a + c := by
  have h1 := CReal.neg_le_neg h
  rw [CReal.neg_neg, CReal.sub_eq_add_neg, CReal.neg_add, CReal.neg_neg, CReal.add_comm,
    ← CReal.sub_eq_add_neg] at h1
  exact cr_le_add_of_sub_le h1
private theorem cr_inv_pos {x : CReal} (hx : (0 : CReal) < x) : (0 : CReal) < x⁻¹ := by
  rcases CReal.le_total 0 x⁻¹ with hle | hge
  · refine ⟨hle, fun h0 => ?_⟩
    have h1 := CReal.mul_inv_cancel hx.2.symm; rw [← h0, CReal.mul_zero] at h1
    exact CReal.one_ne_zero h1.symm
  · exfalso
    have h1 := CReal.mul_le_mul_of_nonneg_left hge hx.1
    rw [CReal.mul_zero, CReal.mul_inv_cancel hx.2.symm] at h1
    exact CReal.zero_lt_one.2 (CReal.le_antisymm CReal.zero_lt_one.1 h1)
private theorem cc_add_comm (a b : CComplex) : a + b = b + a := CComplex.cAdd_comm a b
private theorem cc_add_assoc (a b c : CComplex) : (a + b) + c = a + (b + c) :=
  CComplex.cAdd_assoc a b c
private theorem cc_zero_add (a : CComplex) : 0 + a = a := CComplex.zero_cAdd a
private theorem cc_add_zero (a : CComplex) : a + 0 = a := CComplex.cAdd_zero a
private theorem cc_add_neg_cancel (a : CComplex) : a + -a = 0 := CComplex.cAdd_cNeg a
private theorem cc_neg_add_cancel (a : CComplex) : -a + a = 0 := by
  rw [cc_add_comm, cc_add_neg_cancel]
private theorem cc_sub_eq_add_neg (a b : CComplex) : a - b = a + -b :=
  CComplex.cSub_eq_cAdd_cNeg a b
private theorem cc_sub_self (a : CComplex) : a - a = 0 := by
  rw [cc_sub_eq_add_neg, cc_add_neg_cancel]
private theorem cc_sub_zero (a : CComplex) : a - 0 = a :=
  Prod.ext (CReal.sub_zero a.1) (CReal.sub_zero a.2)
private theorem cc_neg_zero : -(0 : CComplex) = 0 :=
  Prod.ext CReal.neg_zero CReal.neg_zero
private theorem cc_neg_neg (a : CComplex) : -(-a) = a :=
  Prod.ext (CReal.neg_neg a.1) (CReal.neg_neg a.2)
private theorem cc_neg_add (a b : CComplex) : -(a + b) = -a + -b :=
  Prod.ext (CReal.neg_add a.1 b.1) (CReal.neg_add a.2 b.2)
private theorem cc_mul_comm (a b : CComplex) : a * b = b * a := CComplex.cMul_comm a b
private theorem cc_mul_assoc (a b c : CComplex) : (a * b) * c = a * (b * c) :=
  CComplex.cMul_assoc a b c
private theorem cc_one_mul (a : CComplex) : 1 * a = a := CComplex.one_cMul a
private theorem cc_mul_one (a : CComplex) : a * 1 = a := CComplex.cMul_one a
private theorem cc_zero_mul (a : CComplex) : 0 * a = 0 := CComplex.zero_cMul a
private theorem cc_mul_zero (a : CComplex) : a * 0 = 0 := CComplex.cMul_zero a
private theorem cc_mul_add (a b c : CComplex) : a * (b + c) = a * b + a * c :=
  CComplex.cMul_cAdd a b c
private theorem cc_add_mul (a b c : CComplex) : (a + b) * c = a * c + b * c :=
  CComplex.cAdd_cMul a b c
private theorem cc_mul_sub (a b c : CComplex) : a * (b - c) = a * b - a * c :=
  CComplex.cMul_cSub a b c
private theorem cc_sub_mul (a b c : CComplex) : (a - b) * c = a * c - b * c :=
  CComplex.cSub_cMul a b c
private theorem cc_mul_neg (a b : CComplex) : a * -b = -(a * b) := CComplex.cMul_cNeg a b
private theorem cc_neg_mul (a b : CComplex) : -a * b = -(a * b) := CComplex.cNeg_cMul a b
private theorem cc_sub_eq_zero {a b : CComplex} (h : a - b = 0) : a = b := by
  have h1 := congrArg (· + b) h
  rwa [cc_sub_eq_add_neg, cc_add_assoc, cc_neg_add_cancel, cc_add_zero, cc_zero_add] at h1
private theorem cc_add_sub_cancel (a b : CComplex) : a + (b - a) = b := by
  rw [cc_sub_eq_add_neg, show a + (b + -a) = b + (a + -a) by ac_rfl, cc_add_neg_cancel, cc_add_zero]
private theorem cc_sub_add_sub (a b c : CComplex) : (a - b) + (b - c) = a - c := by
  rw [cc_sub_eq_add_neg, cc_sub_eq_add_neg, cc_sub_eq_add_neg,
    show a + -b + (b + -c) = a + (-b + b) + -c by ac_rfl, cc_neg_add_cancel, cc_add_zero]

/-! ## 1. `QqbarValid`, Exact `AcbVal` Arithmetic, & Overlap/Sub-Box Geometry -/

/-- Exact validity invariant of a `qqbar_t` encoding `(P, box)` representing `z ∈ ℂ`:
`P` is nonzero, vanishes at `z`, `box` encloses `z`, and `z` is the unique root of `P` in `box`. -/
@[expose] public def QqbarValid (P : FmpzPoly) (box : AcbVal) (z : CComplex) : Prop :=
  P ≠ [] ∧ evalZPolyComplex P z = (0, 0) ∧ box.contains z ∧
    ∀ w : CComplex, box.contains w → evalZPolyComplex P w = (0, 0) → w = z

@[expose] public def ArbVal.point (q : Rat) : ArbVal := .ball (RatBall.point q)

@[expose] public def ArbVal.neg : ArbVal → ArbVal
  | .ball b => .ball b.neg
  | .indet => .indet

@[expose] public def ArbVal.add : ArbVal → ArbVal → ArbVal
  | .ball a, .ball b => .ball (a.add b)
  | _, _ => .indet

@[expose] public def ArbVal.sub : ArbVal → ArbVal → ArbVal
  | .ball a, .ball b => .ball (a.sub b)
  | _, _ => .indet

@[expose] public def ArbVal.mul : ArbVal → ArbVal → ArbVal
  | .ball a, .ball b => .ball (a.mul b)
  | _, _ => .indet

@[expose] public def AcbVal.point (q : Rat) : AcbVal := (ArbVal.point q, ArbVal.point 0)

@[expose] public def AcbVal.neg (b : AcbVal) : AcbVal := (ArbVal.neg b.1, ArbVal.neg b.2)

@[expose] public def AcbVal.conj (b : AcbVal) : AcbVal := (b.1, ArbVal.neg b.2)

@[expose] public def AcbVal.add (a b : AcbVal) : AcbVal :=
  (ArbVal.add a.1 b.1, ArbVal.add a.2 b.2)

@[expose] public def AcbVal.sub (a b : AcbVal) : AcbVal :=
  (ArbVal.sub a.1 b.1, ArbVal.sub a.2 b.2)

@[expose] public def AcbVal.mul (a b : AcbVal) : AcbVal :=
  (ArbVal.sub (ArbVal.mul a.1 b.1) (ArbVal.mul a.2 b.2),
   ArbVal.add (ArbVal.mul a.1 b.2) (ArbVal.mul a.2 b.1))

@[expose] public def AcbVal.pow (b : AcbVal) : Nat → AcbVal
  | 0 => AcbVal.point 1
  | n + 1 => AcbVal.mul b (AcbVal.pow b n)

@[expose] public def ratBallOverlaps (a b : RatBall) : Prop :=
  (a.mid - b.mid).abs ≤ a.rad + b.rad

@[expose] public def arbValOverlaps : ArbVal → ArbVal → Prop
  | .ball a, .ball b => ratBallOverlaps a b
  | _, _ => True

@[expose] public def acbOverlaps (a b : AcbVal) : Prop :=
  arbValOverlaps a.1 b.1 ∧ arbValOverlaps a.2 b.2

@[expose] public def acbSubBox (inner outer : AcbVal) : Prop :=
  ∀ z : CComplex, inner.contains z → outer.contains z

public theorem ArbVal.contains_point (q : Rat) : (ArbVal.point q).contains (CReal.ofRat q) :=
  CReal.inBall_ofRat.mpr (inBall_point q)

public theorem ArbVal.contains_neg {x : CReal} {a : ArbVal} (hx : a.contains x) :
    (ArbVal.neg a).contains (-x) := by
  cases a with
  | indet => trivial
  | ball b => exact CReal.inBall_neg hx

public theorem ArbVal.contains_add {x y : CReal} {a b : ArbVal}
    (hx : a.contains x) (hy : b.contains y) : (ArbVal.add a b).contains (x + y) := by
  cases a with
  | indet => trivial
  | ball ba =>
    cases b with
    | indet => trivial
    | ball bb => exact CReal.inBall_add hx hy

public theorem ArbVal.contains_sub {x y : CReal} {a b : ArbVal}
    (hx : a.contains x) (hy : b.contains y) : (ArbVal.sub a b).contains (x - y) := by
  cases a with
  | indet => trivial
  | ball ba =>
    cases b with
    | indet => trivial
    | ball bb => exact CReal.inBall_sub hx hy

public theorem ArbVal.contains_mul {x y : CReal} {a b : ArbVal}
    (hx : a.contains x) (hy : b.contains y) : (ArbVal.mul a b).contains (x * y) := by
  cases a with
  | indet => trivial
  | ball ba =>
    cases b with
    | indet => trivial
    | ball bb => exact CReal.inBall_mul hx hy

public theorem AcbVal.contains_point (q : Rat) :
    (AcbVal.point q).contains (CComplex.ofRat q) :=
  ⟨ArbVal.contains_point q, ArbVal.contains_point 0⟩

public theorem AcbVal.contains_neg {z : CComplex} {a : AcbVal} (hz : a.contains z) :
    (AcbVal.neg a).contains (-z) :=
  ⟨ArbVal.contains_neg hz.1, ArbVal.contains_neg hz.2⟩

public theorem AcbVal.contains_conj {z : CComplex} {a : AcbVal} (hz : a.contains z) :
    (AcbVal.conj a).contains (CComplex.cConj z) :=
  ⟨hz.1, ArbVal.contains_neg hz.2⟩

public theorem AcbVal.contains_add {z w : CComplex} {a b : AcbVal}
    (hz : a.contains z) (hw : b.contains w) : (AcbVal.add a b).contains (z + w) :=
  ⟨ArbVal.contains_add hz.1 hw.1, ArbVal.contains_add hz.2 hw.2⟩

public theorem AcbVal.contains_sub {z w : CComplex} {a b : AcbVal}
    (hz : a.contains z) (hw : b.contains w) : (AcbVal.sub a b).contains (z - w) :=
  ⟨ArbVal.contains_sub hz.1 hw.1, ArbVal.contains_sub hz.2 hw.2⟩

public theorem AcbVal.contains_mul {z w : CComplex} {a b : AcbVal}
    (hz : a.contains z) (hw : b.contains w) : (AcbVal.mul a b).contains (z * w) :=
  ⟨ArbVal.contains_sub (ArbVal.contains_mul hz.1 hw.1) (ArbVal.contains_mul hz.2 hw.2),
   ArbVal.contains_add (ArbVal.contains_mul hz.1 hw.2) (ArbVal.contains_mul hz.2 hw.1)⟩

public theorem AcbVal.contains_pow {z : CComplex} {a : AcbVal} (hz : a.contains z) (n : Nat) :
    (AcbVal.pow a n).contains (z ^ n) := by
  induction n with
  | zero => exact AcbVal.contains_point 1
  | succ k ih => exact AcbVal.contains_mul hz ih

public theorem AcbVal.contains_pow_mul {z w : CComplex} {a : AcbVal}
    (hz : a.contains z) (hw : a.contains w) :
    ∀ j k : Nat, (AcbVal.pow a (j + k)).contains (z ^ j * w ^ k) := by
  intro j
  induction j with
  | zero =>
    intro k
    have h1 : z ^ 0 * w ^ k = w ^ k := cc_one_mul _
    rw [h1]
    simpa [Nat.zero_add] using AcbVal.contains_pow hw k
  | succ j' ih =>
    intro k
    have hidx : j' + 1 + k = (j' + k) + 1 := by ac_rfl
    rw [hidx]
    have hpow : z ^ (j' + 1) * w ^ k = z * (z ^ j' * w ^ k) := cc_mul_assoc z (z ^ j') (w ^ k)
    rw [hpow]
    exact AcbVal.contains_mul hz (ih k)

public theorem arbValOverlaps_of_mem {a b : ArbVal} {x : CReal}
    (ha : a.contains x) (hb : b.contains x) : arbValOverlaps a b := by
  cases a with
  | indet => trivial
  | ball ba =>
    cases b with
    | indet => trivial
    | ball bb =>
      change (ba.mid - bb.mid).abs ≤ ba.rad + bb.rad
      have h1 : CReal.ofRat (ba.mid - ba.rad) ≤ CReal.ofRat (bb.mid + bb.rad) :=
        CReal.le_trans ha.1 hb.2
      have h2 : CReal.ofRat (bb.mid - bb.rad) ≤ CReal.ofRat (ba.mid + ba.rad) :=
        CReal.le_trans hb.1 ha.2
      rw [CReal.ofRat_le_iff] at h1 h2
      have hhi : ba.mid - bb.mid ≤ ba.rad + bb.rad := by
        have h := Rat.add_le_add_right (c := ba.rad + -bb.mid).mpr h1
        rwa [Rat.sub_eq_add_neg, show ba.mid + -ba.rad + (ba.rad + -bb.mid) =
          ba.mid - bb.mid + (-ba.rad + ba.rad) by rw [Rat.sub_eq_add_neg]; ac_rfl,
          Rat.neg_add_cancel, Rat.add_zero, show bb.mid + bb.rad + (ba.rad + -bb.mid) =
          ba.rad + bb.rad + (bb.mid + -bb.mid) by ac_rfl, Rat.add_neg_cancel, Rat.add_zero] at h
      have hlo : bb.mid - ba.mid ≤ ba.rad + bb.rad := by
        have h := Rat.add_le_add_right (c := bb.rad + -ba.mid).mpr h2
        rwa [Rat.sub_eq_add_neg, show bb.mid + -bb.rad + (bb.rad + -ba.mid) =
          bb.mid - ba.mid + (-bb.rad + bb.rad) by rw [Rat.sub_eq_add_neg]; ac_rfl,
          Rat.neg_add_cancel, Rat.add_zero, show ba.mid + ba.rad + (bb.rad + -ba.mid) =
          ba.rad + bb.rad + (ba.mid + -ba.mid) by ac_rfl, Rat.add_neg_cancel, Rat.add_zero] at h
      unfold Rat.abs; split
      · exact hhi
      · rwa [Rat.sub_eq_add_neg, Rat.neg_add, Rat.neg_neg, Rat.add_comm, ← Rat.sub_eq_add_neg]

public theorem acbOverlaps_of_mem {a b : AcbVal} {z : CComplex}
    (ha : a.contains z) (hb : b.contains z) : acbOverlaps a b :=
  ⟨arbValOverlaps_of_mem ha.1 hb.1, arbValOverlaps_of_mem ha.2 hb.2⟩

/-- **Disjointness Corollary (`qqbar_equal` fast path):**
disjoint complex enclosures certify distinct algebraic numbers `zx ≠ zy`. -/
public theorem qqbar_ne_of_disjoint {bx by_ : AcbVal} {zx zy : CComplex}
    (hx : bx.contains zx) (hy : by_.contains zy) (hdisj : ¬ acbOverlaps bx by_) :
    zx ≠ zy := fun heq => hdisj (acbOverlaps_of_mem hx (heq ▸ hy))

/-- Horner complex-box evaluation of `P ∈ ℤ[x]`, matching `qqbar_eval_poly_acb`. -/
@[expose] public def acbEvalPoly : FmpzPoly → AcbVal → AcbVal
  | [], _ => AcbVal.point 0
  | c :: cs, box => AcbVal.add (AcbVal.point (c : Rat)) (AcbVal.mul box (acbEvalPoly cs box))

public theorem acbEvalPoly_contains (P : FmpzPoly) {box : AcbVal} {z : CComplex}
    (hz : box.contains z) : (acbEvalPoly P box).contains (evalZPolyComplex P z) := by
  induction P with
  | nil => exact AcbVal.contains_point 0
  | cons c cs ih =>
    exact AcbVal.contains_add (AcbVal.contains_point (c : Rat)) (AcbVal.contains_mul hz ih)

/-- Power-sum derivative enclosure `∑_{k=1}^d c_k * k * box^{k-1}` over `AcbVal`. -/
@[expose] public def acbEvalPolyDerivAux (k : Nat) : FmpzPoly → AcbVal → AcbVal
  | [], _ => AcbVal.point 0
  | c :: cs, box =>
    let term := AcbVal.mul (AcbVal.point (c : Rat))
      (AcbVal.mul (AcbVal.point (k : Rat)) (AcbVal.pow box (k - 1)))
    AcbVal.add term (acbEvalPolyDerivAux (k + 1) cs box)

/-- Exact power-sum derivative enclosure of `P'` on `box`. -/
@[expose] public def acbEvalPolyDeriv : FmpzPoly → AcbVal → AcbVal
  | [], _ => AcbVal.point 0
  | _ :: cs, box => acbEvalPolyDerivAux 1 cs box

/-- Exact Horner derivative enclosure of `P'` on `box` (matching `qqbar_eval_poly_deriv_acb`). -/
@[expose] public def acbEvalPolyDerivHorner (P : FmpzPoly) (box : AcbVal) : AcbVal :=
  acbEvalPoly (zPolyDeriv P) box

/-! ## 2. Exact Divided-Difference Identity & Interval-Derivative Root Uniqueness -/

/-- Exact complex sum `∑_{j < n} f j`. -/
@[expose] public def cSum (f : Nat → CComplex) : Nat → CComplex
  | 0 => 0
  | n + 1 => cSum f n + f n

/-- Exact real sum `∑_{j < n} f j`. -/
@[expose] public def rSum (f : Nat → CReal) : Nat → CReal
  | 0 => 0
  | n + 1 => rSum f n + f n

public theorem cSum_fst (f : Nat → CComplex) (n : Nat) :
    (cSum f n).1 = rSum (fun j => (f j).1) n := by
  induction n with
  | zero => rfl
  | succ k ih => change (cSum f k).1 + (f k).1 = rSum _ k + (f k).1; rw [ih]

public theorem cSum_snd (f : Nat → CComplex) (n : Nat) :
    (cSum f n).2 = rSum (fun j => (f j).2) n := by
  induction n with
  | zero => rfl
  | succ k ih => change (cSum f k).2 + (f k).2 = rSum _ k + (f k).2; rw [ih]

public theorem cSum_congr {f g : Nat → CComplex} {n : Nat}
    (h : ∀ j, j < n → f j = g j) : cSum f n = cSum g n := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [cSum]
    rw [ih (fun j hj => h j (Nat.lt_succ_of_lt hj)), h k (Nat.lt_succ_self k)]

public theorem cSum_add (f g : Nat → CComplex) (n : Nat) :
    cSum (fun j => f j + g j) n = cSum f n + cSum g n := by
  induction n with
  | zero => simp only [cSum, cc_add_zero]
  | succ k ih => simp only [cSum]; rw [ih]; ac_rfl

public theorem cSum_mul_left (c : CComplex) (f : Nat → CComplex) (n : Nat) :
    c * cSum f n = cSum (fun j => c * f j) n := by
  induction n with
  | zero => simp only [cSum, cc_mul_zero]
  | succ k ih => simp only [cSum, cc_mul_add, ih]

public theorem cSum_mul_right (f : Nat → CComplex) (c : CComplex) (n : Nat) :
    cSum f n * c = cSum (fun j => f j * c) n := by
  induction n with
  | zero => simp only [cSum, cc_zero_mul]
  | succ k ih => simp only [cSum, cc_add_mul, ih]

public theorem cSum_zero (n : Nat) : cSum (fun _ => (0 : CComplex)) n = 0 := by
  induction n with
  | zero => rfl
  | succ k ih => simp only [cSum, ih, cc_add_zero]

public theorem cSum_single (f : Nat → CComplex) {n idx : Nat} (hi : idx < n)
    (h0 : ∀ j, j < n → j ≠ idx → f j = 0) : cSum f n = f idx := by
  induction n with
  | zero => exact absurd hi (Nat.not_lt_zero _)
  | succ k ih =>
    simp only [cSum]
    by_cases hk : idx = k
    · subst hk
      have hrest : cSum f idx = 0 := by
        rw [cSum_congr (fun j hj => h0 j (Nat.lt_succ_of_lt hj) (Nat.ne_of_lt hj)), cSum_zero]
      rw [hrest, cc_zero_add]
    · have hlt : idx < k := Nat.lt_of_le_of_ne (Nat.le_of_lt_succ hi) hk
      rw [ih hlt (fun j hj hne => h0 j (Nat.lt_succ_of_lt hj) hne),
        h0 k (Nat.lt_succ_self k) (Ne.symm hk), cc_add_zero]

public theorem cSum_swap (f : Nat → Nat → CComplex) (m n : Nat) :
    cSum (fun i => cSum (fun j => f i j) n) m =
      cSum (fun j => cSum (fun i => f i j) m) n := by
  induction m with
  | zero => simp only [cSum, cSum_zero]
  | succ m' ih => simp only [cSum, ih, cSum_add]

/-- Divided difference of a monomial: `∑_{j=0}^{k-1} z^j * w^{k-1-j}`. -/
@[expose] public def monoDivDiff (k : Nat) (z w : CComplex) : CComplex :=
  cSum (fun j => z ^ j * w ^ (k - 1 - j)) k

public theorem pow_sub_pow_eq_mul_monoDivDiff (k : Nat) (z w : CComplex) :
    z ^ k - w ^ k = (z - w) * monoDivDiff k z w := by
  induction k with
  | zero =>
    unfold monoDivDiff cSum; change (1 : CComplex) - 1 = (z - w) * 0
    rw [cc_sub_self, cc_mul_zero]
  | succ m ih =>
    have hsplit : monoDivDiff (m + 1) z w = w * monoDivDiff m z w + z ^ m := by
      unfold monoDivDiff
      simp only [cSum, Nat.add_sub_cancel, Nat.sub_self]
      have hpow0 : w ^ 0 = 1 := rfl
      rw [hpow0, cc_mul_one]
      have hcongr : cSum (fun j => z ^ j * w ^ (m - j)) m =
          cSum (fun j => w * (z ^ j * w ^ (m - 1 - j))) m := by
        apply cSum_congr
        intro j hj
        have hidx : m - j = (m - 1 - j) + 1 := by
          cases m with
          | zero => exact absurd hj (Nat.not_lt_zero _)
          | succ m' => rw [Nat.add_sub_cancel]; exact Nat.sub_add_comm (Nat.le_of_lt_succ hj)
        rw [hidx]; change z ^ j * (w * w ^ (m - 1 - j)) = _; ac_rfl
      rw [hcongr, ← cSum_mul_left]
    rw [hsplit]
    have hstep : z ^ (m + 1) - w ^ (m + 1) =
        w * (z ^ m - w ^ m) + (z - w) * z ^ m := by
      change z * z ^ m - w * w ^ m = _
      rw [cc_mul_sub, cc_sub_mul, cc_mul_comm w (z ^ m), cc_add_comm, cc_sub_add_sub]
    rw [hstep, ih, cc_mul_add, show (z - w) * (w * monoDivDiff m z w) =
      w * ((z - w) * monoDivDiff m z w) by ac_rfl]

/-- Exact algebraic divided difference of `P ∈ ℤ[x]`:
`∑_{k=1}^d c_k * ∑_{j=0}^{k-1} z^j w^{k-1-j}`. -/
@[expose] public def polyDivDiffAux (k : Nat) : FmpzPoly → CComplex → CComplex → CComplex
  | [], _, _ => 0
  | c :: cs, z, w =>
    CComplex.ofRat (c : Rat) * monoDivDiff k z w + polyDivDiffAux (k + 1) cs z w

/-- Exact algebraic divided difference `polyDivDiff P z w` satisfying
`P(z) - P(w) = (z - w) * polyDivDiff P z w`. -/
@[expose] public def polyDivDiff : FmpzPoly → CComplex → CComplex → CComplex
  | [], _, _ => 0
  | _ :: cs, z, w => polyDivDiffAux 1 cs z w

private theorem evalZPolyComplex_as_sum_aux (k : Nat) (P : FmpzPoly) (z : CComplex) :
    z ^ k * evalZPolyComplex P z =
      match P with
      | [] => 0
      | c :: cs => CComplex.ofRat (c : Rat) * z ^ k + z ^ (k + 1) * evalZPolyComplex cs z := by
  cases P with
  | nil => exact cc_mul_zero _
  | cons c cs =>
    change z ^ k * (CComplex.ofRat (c : Rat) + z * evalZPolyComplex cs z) =
      CComplex.ofRat (c : Rat) * z ^ k + (z * z ^ k) * evalZPolyComplex cs z
    rw [cc_mul_add]; congr 1 <;> ac_rfl

private theorem evalZPolyComplex_sub_aux (k : Nat) (P : FmpzPoly) (z w : CComplex) :
    z ^ k * evalZPolyComplex P z - w ^ k * evalZPolyComplex P w =
      (z - w) * polyDivDiffAux k P z w := by
  induction P generalizing k with
  | nil =>
    simp only [polyDivDiffAux]; change z ^ k * 0 - w ^ k * 0 = (z - w) * 0
    rw [cc_mul_zero, cc_mul_zero, cc_mul_zero, cc_sub_self]
  | cons c cs ih =>
    rw [evalZPolyComplex_as_sum_aux, evalZPolyComplex_as_sum_aux]
    simp only [polyDivDiffAux]
    have hdiff := pow_sub_pow_eq_mul_monoDivDiff k z w
    have hih := ih (k + 1)
    rw [cc_mul_add, show (z - w) * (CComplex.ofRat (c : Rat) * monoDivDiff k z w) =
        CComplex.ofRat (c : Rat) * ((z - w) * monoDivDiff k z w) by ac_rfl,
      ← hdiff, ← hih, cc_mul_sub, cc_sub_eq_add_neg, cc_neg_add, cc_sub_eq_add_neg,
      cc_sub_eq_add_neg]; ac_rfl

/-- **Exact Algebraic Divided-Difference Identity (zero calculus):**
`evalZPolyComplex P z - evalZPolyComplex P w = (z - w) * polyDivDiff P z w`. -/
public theorem evalZPolyComplex_sub_eq_mul_divDiff (P : FmpzPoly) (z w : CComplex) :
    evalZPolyComplex P z - evalZPolyComplex P w = (z - w) * polyDivDiff P z w := by
  cases P with
  | nil =>
    simp only [polyDivDiff]; change (0 : CComplex) - 0 = (z - w) * 0
    rw [cc_sub_self, cc_mul_zero]
  | cons c cs =>
    simp only [polyDivDiff]
    have h1 := evalZPolyComplex_sub_aux 1 cs z w
    have hz1 : z ^ 1 = z := cc_mul_one z
    have hw1 : w ^ 1 = w := cc_mul_one w
    rw [hz1, hw1] at h1
    change (CComplex.ofRat (c : Rat) + z * evalZPolyComplex cs z) -
      (CComplex.ofRat (c : Rat) + w * evalZPolyComplex cs w) = _
    rw [← h1, cc_sub_eq_add_neg, cc_neg_add, cc_sub_eq_add_neg,
      show CComplex.ofRat (c : Rat) + z * evalZPolyComplex cs z +
        (-CComplex.ofRat (c : Rat) + -(w * evalZPolyComplex cs w)) =
        z * evalZPolyComplex cs z + -(w * evalZPolyComplex cs w) +
          (CComplex.ofRat (c : Rat) + -CComplex.ofRat (c : Rat)) by ac_rfl,
      cc_add_neg_cancel, cc_add_zero]

/-- Exact real-ball average/sum containment: if `x_j ∈ a` for all `j < n`, then `∑ x_j ∈ n * a`. -/
public theorem ArbVal.contains_rSum_scale {f : Nat → CReal} {a : ArbVal} (n : Nat)
    (hf : ∀ j, j < n → a.contains (f j)) :
    (ArbVal.mul (ArbVal.point (n : Rat)) a).contains (rSum f n) := by
  cases a with
  | indet => trivial
  | ball b =>
    change CReal.inBall (rSum f n) ((RatBall.point (n : Rat)).mul b)
    have hrad : ((RatBall.point (n : Rat)).mul b).rad = (n : Rat) * b.rad := by
      dsimp [RatBall.mul, RatBall.point]
      rw [Rat.abs_of_nonneg Rat.natCast_nonneg, Rat.mul_zero, Rat.zero_mul, Rat.add_zero,
        Rat.add_zero]
    have hmid : ((RatBall.point (n : Rat)).mul b).mid = (n : Rat) * b.mid := rfl
    suffices CReal.ofRat ((n : Rat) * b.mid - (n : Rat) * b.rad) ≤ rSum f n ∧
        rSum f n ≤ CReal.ofRat ((n : Rat) * b.mid + (n : Rat) * b.rad) by
      unfold CReal.inBall; rwa [hmid, hrad]
    clear hmid hrad
    induction n with
    | zero =>
      simp only [rSum, Rat.natCast_ofNat, Rat.zero_mul, Rat.sub_self, Rat.add_zero,
        CReal.ofRat_zero]
      exact ⟨CReal.le_refl 0, CReal.le_refl 0⟩
    | succ k ih =>
      have hih := ih (fun j hj => hf j (Nat.lt_succ_of_lt hj))
      have hk := hf k (Nat.lt_succ_self k)
      simp only [rSum]
      have hcast : ((k + 1 : Nat) : Rat) = (k : Rat) + 1 := by rw [Rat.natCast_add]; rfl
      rw [hcast]
      have hL : CReal.ofRat (((k : Rat) + 1) * b.mid - ((k : Rat) + 1) * b.rad) =
          CReal.ofRat ((k : Rat) * b.mid - (k : Rat) * b.rad) + CReal.ofRat (b.mid - b.rad) := by
        rw [← CReal.ofRat_add]; congr 1
        rw [Rat.add_mul, Rat.add_mul, Rat.one_mul, Rat.one_mul, Rat.sub_eq_add_neg, Rat.neg_add,
          Rat.sub_eq_add_neg, Rat.sub_eq_add_neg]; ac_rfl
      have hU : CReal.ofRat (((k : Rat) + 1) * b.mid + ((k : Rat) + 1) * b.rad) =
          CReal.ofRat ((k : Rat) * b.mid + (k : Rat) * b.rad) + CReal.ofRat (b.mid + b.rad) := by
        rw [← CReal.ofRat_add]; congr 1
        rw [Rat.add_mul, Rat.add_mul, Rat.one_mul, Rat.one_mul]; ac_rfl
      rw [hL, hU]
      exact ⟨cr_add_le hih.1 hk.1, cr_add_le hih.2 hk.2⟩

public theorem AcbVal.contains_cSum_scale {f : Nat → CComplex} {a : AcbVal} (n : Nat)
    (hf : ∀ j, j < n → a.contains (f j)) :
    (AcbVal.mul (AcbVal.point (n : Rat)) a).contains (cSum f n) := by
  have h1 := ArbVal.contains_rSum_scale n (fun j hj => (hf j hj).1)
  have h2 := ArbVal.contains_rSum_scale n (fun j hj => (hf j hj).2)
  rw [← cSum_fst] at h1; rw [← cSum_snd] at h2
  have hmul0 : ∀ v : ArbVal, (ArbVal.mul (ArbVal.point 0) v).contains (0 : CReal) := fun v => by
    cases v with
    | indet => trivial
    | ball b =>
      change CReal.inBall 0 ((RatBall.point 0).mul b)
      have hmid : ((RatBall.point 0).mul b).mid = 0 := by
        dsimp [RatBall.mul, RatBall.point]; exact Rat.zero_mul _
      have hrad : ((RatBall.point 0).mul b).rad = 0 := by
        dsimp [RatBall.mul, RatBall.point]
        rw [Rat.abs_zero, Rat.zero_mul, Rat.mul_zero, Rat.add_zero, Rat.add_zero]
      unfold CReal.inBall
      rw [hmid, hrad, Rat.sub_self, Rat.add_zero, CReal.ofRat_zero]
      exact ⟨CReal.le_refl 0, CReal.le_refl 0⟩
  constructor
  · have hsub := ArbVal.contains_sub h1 (hmul0 a.2)
    rwa [CReal.sub_zero] at hsub
  · have hadd := ArbVal.contains_add h2 (hmul0 a.1)
    rwa [CReal.add_zero] at hadd

public theorem AcbVal.contains_monoDivDiff {box : AcbVal} {z w : CComplex}
    (hz : box.contains z) (hw : box.contains w) (k : Nat) (hk : 1 ≤ k) :
    (AcbVal.mul (AcbVal.point (k : Rat)) (AcbVal.pow box (k - 1))).contains
      (monoDivDiff k z w) := by
  apply AcbVal.contains_cSum_scale k
  intro j hj
  have hidx : j + (k - 1 - j) = k - 1 := by
    have hle : j ≤ k - 1 := by
      cases k with
      | zero => exact absurd hk (by decide)
      | succ k' => rw [Nat.add_sub_cancel]; exact Nat.le_of_lt_succ hj
    exact Nat.add_sub_of_le hle
  have hmem := AcbVal.contains_pow_mul hz hw j (k - 1 - j)
  rwa [hidx] at hmem

/-- **Direct Algebraic Interval-Derivative Containment:**
for any `z, w ∈ box`, `acbEvalPolyDeriv P box` encloses `polyDivDiff P z w`. -/
public theorem acbEvalPolyDeriv_contains_divDiff (P : FmpzPoly) {box : AcbVal} {z w : CComplex}
    (hz : box.contains z) (hw : box.contains w) :
    (acbEvalPolyDeriv P box).contains (polyDivDiff P z w) := by
  cases P with
  | nil => exact AcbVal.contains_point 0
  | cons _ cs =>
    suffices ∀ (k : Nat), 1 ≤ k →
        (acbEvalPolyDerivAux k cs box).contains (polyDivDiffAux k cs z w) from
      this 1 (Nat.le_refl 1)
    induction cs with
    | nil => intro _ _; exact AcbVal.contains_point 0
    | cons c rest ih =>
      intro k hk
      simp only [acbEvalPolyDerivAux, polyDivDiffAux]
      exact AcbVal.contains_add
        (AcbVal.contains_mul (AcbVal.contains_point (c : Rat))
          (AcbVal.contains_monoDivDiff hz hw k hk))
        (ih (k + 1) (Nat.le_trans hk (Nat.le_succ k)))

/-- **Main Interval-Derivative Root Uniqueness Theorem (`qqbar_unique_root_of_deriv_nonzero`):**
if `0 ∉ acbEvalPolyDeriv P box`, then `P` has at most ONE complex root in `box`. -/
public theorem qqbar_unique_root_of_deriv_nonzero {P : FmpzPoly} {box : AcbVal}
    (hderiv : ¬ (acbEvalPolyDeriv P box).contains (0, 0)) :
    ∀ z w : CComplex, box.contains z → box.contains w →
      evalZPolyComplex P z = (0, 0) → evalZPolyComplex P w = (0, 0) → z = w := by
  intro z w hz hw hpz hpw
  have hdiff := evalZPolyComplex_sub_eq_mul_divDiff P z w
  rw [hpz, hpw] at hdiff
  have hprod : (z - w) * polyDivDiff P z w = (0, 0) :=
    hdiff.symm.trans (cc_sub_self 0)
  have hmem := acbEvalPolyDeriv_contains_divDiff P hz hw
  have hdd_ne : polyDivDiff P z w ≠ (0, 0) := fun h0 => hderiv (h0 ▸ hmem)
  rcases CComplex.cMul_eq_zero_iff.mp hprod with hzw | hdd0
  · exact cc_sub_eq_zero hzw
  · exact absurd hdd0 hdd_ne

/-! ### Universal Convex Mean-Value Enclosure (Zero-Calculus Faulhaber Proof for Horner `P'`) -/

@[expose] public def nat_choose_rec : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => nat_choose_rec n k + nat_choose_rec n (k + 1)

public theorem nat_choose_gt {n k : Nat} (h : n < k) : nat_choose_rec n k = 0 := by
  induction n generalizing k with
  | zero => cases k with | zero => exact absurd h (Nat.not_lt_zero _) | succ _ => rfl
  | succ m ih =>
    cases k with
    | zero => exact absurd h (Nat.not_lt_zero _)
    | succ j =>
      have hmj : m < j := Nat.lt_of_succ_lt_succ h
      simp only [nat_choose_rec, ih hmj, ih (Nat.lt_succ_of_lt hmj)]

public theorem nat_choose_self (n : Nat) : nat_choose_rec n n = 1 := by
  induction n with
  | zero => rfl
  | succ m ih => simp only [nat_choose_rec, ih, nat_choose_gt (Nat.lt_succ_self m)]

private theorem nat_choose_mul_succ (k r : Nat) :
    (k + 1) * nat_choose_rec k r = (r + 1) * nat_choose_rec (k + 1) (r + 1) := by
  induction k generalizing r with
  | zero =>
    cases r with
    | zero => decide
    | succ j => simp [nat_choose_rec]
  | succ m ih =>
    cases r with
    | zero =>
      have h1 : nat_choose_rec (m + 1) 0 = 1 := rfl
      have h2 : nat_choose_rec (m + 2) 1 = m + 2 := by
        clear ih h1
        induction m with
        | zero => decide
        | succ t iht =>
          change nat_choose_rec (t + 2) 0 + nat_choose_rec (t + 2) 1 = t + 3
          have h0 : nat_choose_rec (t + 2) 0 = 1 := rfl
          rw [h0, iht, Nat.add_comm]
      rw [h1, h2, Nat.mul_one, Nat.one_mul]
    | succ j =>
      have hrec1 : nat_choose_rec (m + 1) (j + 1) =
          nat_choose_rec m j + nat_choose_rec m (j + 1) := rfl
      have ih1 := ih j
      have ih2 : (m + 1) * nat_choose_rec m (j + 1) =
          (j + 2) * nat_choose_rec (m + 1) (j + 2) := ih (j + 1)
      change (m + 2) * (nat_choose_rec m j + nat_choose_rec m (j + 1)) =
        (j + 2) * (nat_choose_rec (m + 1) (j + 1) + nat_choose_rec (m + 1) (j + 2))
      rw [Nat.mul_add, Nat.mul_add, Nat.succ_mul (m + 1), Nat.succ_mul (m + 1),
        Nat.succ_mul (j + 1), ih1, ih2, hrec1, Nat.mul_add, Nat.succ_mul (j + 1)]
      ac_rfl

private theorem cComplex_binomial (a b : CComplex) (k : Nat) :
    (a + b) ^ k =
      cSum (fun r => (nat_choose_rec k r : CComplex) * a ^ (k - r) * b ^ r) (k + 1) := by
  induction k with
  | zero =>
    simp only [cSum, nat_choose_rec]
    change (1 : CComplex) = 0 + 1 * 1 * 1
    rw [cc_one_mul, cc_one_mul, cc_zero_add]
  | succ m ih =>
    have hstep : (a + b) ^ (m + 1) = a * (a + b) ^ m + b * (a + b) ^ m := by
      change (a + b) * (a + b) ^ m = _; exact cc_add_mul a b _
    rw [hstep, ih, cSum_mul_left, cSum_mul_left]
    have hA : cSum (fun r => a * ((nat_choose_rec m r : CComplex) * a ^ (m - r) * b ^ r)) (m + 1) =
        cSum (fun r => (nat_choose_rec m r : CComplex) * a ^ (m + 1 - r) * b ^ r) (m + 2) := by
      simp only [cSum, nat_choose_gt (Nat.lt_succ_self m)]
      have h0 : ((0 : Nat) : CComplex) = 0 := rfl
      rw [h0]
      have hc : cSum (fun r =>
            a * ((nat_choose_rec m r : CComplex) * a ^ (m - r) * b ^ r)) (m + 1) =
          cSum (fun r => (nat_choose_rec m r : CComplex) * a ^ (m + 1 - r) * b ^ r) (m + 1) := by
        apply cSum_congr; intro r hr
        rw [Nat.sub_add_comm (Nat.le_of_lt_succ hr)]
        change a * (_ * a ^ (m - r) * b ^ r) = _ * (a * a ^ (m - r)) * b ^ r; ac_rfl
      change cSum (fun r => a * ((nat_choose_rec m r : CComplex) * a ^ (m - r) * b ^ r)) (m + 1) =
        cSum (fun r => (nat_choose_rec m r : CComplex) * a ^ (m + 1 - r) * b ^ r) (m + 1) +
          0 * a ^ (m + 1 - (m + 1)) * b ^ (m + 1)
      rw [hc, cc_zero_mul, cc_zero_mul, cc_add_zero]
    have hB : cSum (fun r => b * ((nat_choose_rec m r : CComplex) * a ^ (m - r) * b ^ r)) (m + 1) =
        cSum (fun r => (if r = 0 then (0 : CComplex)
          else (nat_choose_rec m (r - 1) : CComplex) * a ^ (m + 1 - r) * b ^ r)) (m + 2) := by
      have hshift : ∀ n, n ≤ m + 1 →
          cSum (fun r => b * ((nat_choose_rec m r : CComplex) * a ^ (m - r) * b ^ r)) n =
          cSum (fun r => if r = 0 then (0 : CComplex)
            else (nat_choose_rec m (r - 1) : CComplex) * a ^ (m + 1 - r) * b ^ r) (n + 1) := by
        intro n
        induction n with
        | zero => intro _; simp only [cSum, ↓reduceIte, cc_add_zero]
        | succ j ihj =>
          intro hj
          simp only [cSum, ihj (Nat.le_of_succ_le hj)]
          have hne : j + 1 ≠ 0 := Nat.succ_ne_zero j
          simp only [hne, ↓reduceIte, Nat.add_sub_cancel]
          have hpowb : b ^ (j + 1) = b * b ^ j := rfl
          rw [hpowb, Nat.succ_sub_succ]; ac_rfl
      exact hshift (m + 1) (Nat.le_refl _)
    rw [hA, hB, ← cSum_add]
    apply cSum_congr; intro r _
    cases r with
    | zero => simp only [↓reduceIte, nat_choose_rec, cc_add_zero]
    | succ j =>
      simp only [Nat.add_eq_zero_iff, Nat.one_ne_zero, and_false, ↓reduceIte,
        Nat.add_sub_cancel, nat_choose_rec]
      have hcast : ((nat_choose_rec m j + nat_choose_rec m (j + 1) : Nat) : CComplex) =
          (nat_choose_rec m j : CComplex) + (nat_choose_rec m (j + 1) : CComplex) := by
        change CComplex.ofRat ((nat_choose_rec m j + nat_choose_rec m (j + 1) : Nat) : Rat) = _
        rw [Rat.natCast_add, CComplex.ofRat_add]; rfl
      rw [hcast, cc_add_mul, cc_add_mul, cc_add_comm]

@[expose] public def natSumPow : Nat → Nat → Nat
  | _, 0 => 0
  | r, n + 1 => natSumPow r n + n ^ r

private theorem nat_pow_diff_bounds (r m : Nat) :
    (r + 1) * m ^ r ≤ (m + 1) ^ (r + 1) - m ^ (r + 1) ∧
    (m + 1) ^ (r + 1) - m ^ (r + 1) ≤ (r + 1) * (m + 1) ^ r := by
  suffices h : (r + 1) * m ^ r + m ^ (r + 1) ≤ (m + 1) ^ (r + 1) ∧
      (m + 1) ^ (r + 1) ≤ (r + 1) * (m + 1) ^ r + m ^ (r + 1) by
    exact ⟨Nat.le_sub_of_add_le h.1, Nat.sub_le_of_le_add h.2⟩
  induction r with
  | zero => simp [Nat.add_comm]
  | succ k ih =>
    have hstep : (m + 1) ^ (k + 2) = (m + 1) ^ (k + 1) * m + (m + 1) ^ (k + 1) := by
      rw [Nat.pow_succ, Nat.mul_add, Nat.mul_one]
    have hpowm : m ^ (k + 2) = m ^ (k + 1) * m := Nat.pow_succ ..
    have hpow1 : m ^ (k + 1) ≤ (m + 1) ^ (k + 1) := Nat.pow_le_pow_left (Nat.le_succ m) _
    constructor
    · change (k + 2) * m ^ (k + 1) + m ^ (k + 2) ≤ (m + 1) ^ (k + 2)
      have h1 := Nat.mul_le_mul_right m ih.1
      rw [Nat.add_mul, Nat.mul_assoc, ← Nat.pow_succ, ← hpowm] at h1
      rw [hstep, Nat.succ_mul (k + 1), show (k + 1) * m ^ (k + 1) + m ^ (k + 1) + m ^ (k + 2) =
        ((k + 1) * m ^ (k + 1) + m ^ (k + 2)) + m ^ (k + 1) by ac_rfl]
      exact Nat.add_le_add h1 hpow1
    · change (m + 1) ^ (k + 2) ≤ (k + 2) * (m + 1) ^ (k + 1) + m ^ (k + 2)
      have h1 := Nat.mul_le_mul_right m ih.2
      rw [Nat.add_mul, ← hpowm] at h1
      have h2 : (k + 1) * (m + 1) ^ k * m ≤ (k + 1) * (m + 1) ^ (k + 1) := by
        rw [Nat.mul_assoc, Nat.pow_succ]
        exact Nat.mul_le_mul_left (k + 1) (Nat.mul_le_mul_left _ (Nat.le_succ m))
      have h1' := Nat.le_trans h1 (Nat.add_le_add_right h2 _)
      rw [hstep, Nat.succ_mul (k + 1), show (k + 1) * (m + 1) ^ (k + 1) + (m + 1) ^ (k + 1) +
        m ^ (k + 2) = ((k + 1) * (m + 1) ^ (k + 1) + m ^ (k + 2)) + (m + 1) ^ (k + 1) by ac_rfl]
      exact Nat.add_le_add_right h1' _

private theorem natSumPow_bounds (r N : Nat) :
    (r + 1) * natSumPow r N ≤ N ^ (r + 1) ∧
    N ^ (r + 1) ≤ (r + 1) * (natSumPow r N + N ^ r) := by
  induction N with
  | zero => simp [natSumPow]
  | succ k ih =>
    have hb := nat_pow_diff_bounds r k
    have hle : k ^ (r + 1) ≤ (k + 1) ^ (r + 1) := Nat.pow_le_pow_left (Nat.le_succ k) _
    simp only [natSumPow]
    have hsub1 : (r + 1) * k ^ r + k ^ (r + 1) ≤ (k + 1) ^ (r + 1) :=
      Nat.add_le_of_le_sub hle hb.1
    have hsub2 : (k + 1) ^ (r + 1) ≤ (r + 1) * (k + 1) ^ r + k ^ (r + 1) := by
      have h := Nat.add_le_add_right hb.2 (k ^ (r + 1))
      rwa [Nat.sub_add_cancel hle] at h
    constructor
    · rw [Nat.mul_add]
      exact Nat.le_trans (Nat.add_le_add_right ih.1 _) (Nat.add_comm _ _ ▸ hsub1)
    · rw [Nat.mul_add, Nat.mul_add]
      have h1 := Nat.add_le_add_left ih.2 ((r + 1) * (k + 1) ^ r)
      rw [Nat.mul_add] at h1
      have hre : (r + 1) * (k + 1) ^ r + ((r + 1) * natSumPow r k + (r + 1) * k ^ r) =
          (r + 1) * natSumPow r k + (r + 1) * k ^ r + (r + 1) * (k + 1) ^ r := by ac_rfl
      rw [hre] at h1; exact Nat.le_trans hsub2 h1

/-- Elementary telescoping Faulhaber bound over `Rat` (zero calculus):
`1/(r + 1) - 1/N ≤ (1/N) ∑_{m=0}^{N-1} (m/N)^r ≤ 1/(r + 1)` for `N ≥ 1`. -/
public theorem riemann_pow_bounds (r N : Nat) (hN : 1 ≤ N) :
    (1 : Rat) / ((r + 1 : Nat) : Rat) - (1 : Rat) / (N : Rat) ≤
      (natSumPow r N : Rat) / ((N : Rat) ^ (r + 1)) ∧
    (natSumPow r N : Rat) / ((N : Rat) ^ (r + 1)) ≤
      (1 : Rat) / ((r + 1 : Nat) : Rat) := by
  have hNb := natSumPow_bounds r N
  have hNp : (0 : Rat) < (N : Rat) := Rat.natCast_pos.mpr hN
  have hNr1 : (0 : Rat) < (N : Rat) ^ (r + 1) := Rat.pow_pos hNp
  have hrp : (0 : Rat) < ((r + 1 : Nat) : Rat) := Rat.natCast_pos.mpr (Nat.succ_pos r)
  have hdenp : (0 : Rat) < ((r + 1 : Nat) : Rat) * (N : Rat) ^ (r + 1) := Rat.mul_pos hrp hNr1
  have hloN : ((r + 1 : Nat) : Rat) * (natSumPow r N : Rat) ≤ (N : Rat) ^ (r + 1) := by
    simpa [Rat.natCast_mul, Rat.natCast_pow] using Rat.natCast_le_natCast.mpr hNb.1
  have hhiN : (N : Rat) ^ (r + 1) ≤
      ((r + 1 : Nat) : Rat) * ((natSumPow r N : Rat) + (N : Rat) ^ r) := by
    simpa [Rat.natCast_mul, Rat.natCast_add, Rat.natCast_pow] using
      Rat.natCast_le_natCast.mpr hNb.2
  have hNsplit : (N : Rat) ^ (r + 1) = (N : Rat) ^ r * (N : Rat) := Rat.pow_succ ..
  have hne1 : ((r + 1 : Nat) : Rat) ≠ 0 := Rat.ne_of_gt hrp
  have hne3 : (N : Rat) ^ (r + 1) ≠ 0 := Rat.ne_of_gt hNr1
  have hc1 : (N : Rat) ^ (r + 1) * (((r + 1 : Nat) : Rat) * (N : Rat) ^ (r + 1))⁻¹ =
      ((r + 1 : Nat) : Rat)⁻¹ := by
    rw [Rat.inv_mul_rev, show (N : Rat) ^ (r + 1) * (((N : Rat) ^ (r + 1))⁻¹ *
        ((r + 1 : Nat) : Rat)⁻¹) = ((N : Rat) ^ (r + 1) * ((N : Rat) ^ (r + 1))⁻¹) *
        ((r + 1 : Nat) : Rat)⁻¹ by ac_rfl, Rat.mul_inv_cancel _ hne3, Rat.one_mul]
  have hc3 : (((r + 1 : Nat) : Rat) * (natSumPow r N : Rat)) *
      (((r + 1 : Nat) : Rat) * (N : Rat) ^ (r + 1))⁻¹ =
      (natSumPow r N : Rat) / ((N : Rat) ^ (r + 1)) := by
    rw [Rat.div_def, Rat.inv_mul_rev, show ((r + 1 : Nat) : Rat) * (natSumPow r N : Rat) *
        (((N : Rat) ^ (r + 1))⁻¹ * ((r + 1 : Nat) : Rat)⁻¹) = (natSumPow r N : Rat) *
        ((N : Rat) ^ (r + 1))⁻¹ * (((r + 1 : Nat) : Rat) * ((r + 1 : Nat) : Rat)⁻¹) by ac_rfl,
      Rat.mul_inv_cancel _ hne1, Rat.mul_one]
  constructor
  · have hinv := Rat.inv_pos.mpr hdenp
    have hhiSub : (N : Rat) ^ (r + 1) - ((r + 1 : Nat) : Rat) * (N : Rat) ^ r ≤
        ((r + 1 : Nat) : Rat) * (natSumPow r N : Rat) := by
      rw [Rat.mul_add] at hhiN
      exact r_sub_le_of_le_add (Rat.add_comm _ _ ▸ hhiN)
    have hmul := Rat.mul_le_mul_of_nonneg_right hhiSub (Rat.le_of_lt hinv)
    have hc2 : (((r + 1 : Nat) : Rat) * (N : Rat) ^ r) *
        (((r + 1 : Nat) : Rat) * (N : Rat) ^ (r + 1))⁻¹ = (N : Rat)⁻¹ := by
      have hne5 : (N : Rat) ^ r ≠ 0 := Rat.ne_of_gt (Rat.pow_pos hNp)
      rw [hNsplit, Rat.inv_mul_rev, Rat.inv_mul_rev,
        show ((r + 1 : Nat) : Rat) * (N : Rat) ^ r *
          (((N : Rat)⁻¹ * ((N : Rat) ^ r)⁻¹) * ((r + 1 : Nat) : Rat)⁻¹) =
          (N : Rat)⁻¹ * (((r + 1 : Nat) : Rat) * ((r + 1 : Nat) : Rat)⁻¹) *
            ((N : Rat) ^ r * ((N : Rat) ^ r)⁻¹) by ac_rfl,
        Rat.mul_inv_cancel _ hne1, Rat.mul_inv_cancel _ hne5, Rat.mul_one, Rat.mul_one]
    rw [r_sub_mul, hc1, hc2, hc3] at hmul
    rwa [Rat.div_def, Rat.div_def, Rat.one_mul, Rat.one_mul]
  · have hmul := Rat.mul_le_mul_of_nonneg_right hloN (Rat.le_of_lt (Rat.inv_pos.mpr hdenp))
    rw [hc3, hc1] at hmul
    rwa [Rat.div_def (1 : Rat), Rat.one_mul]

/-- Convexity of `ArbVal`: any convex combination `(1 - t) * x + t * y` (`0 ≤ t ≤ 1`) of
points in `a` stays in `a`. -/
public theorem ArbVal.contains_convex {a : ArbVal} {x y t : CReal}
    (hx : a.contains x) (hy : a.contains y) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    a.contains ((1 - t) * x + t * y) := by
  cases a with
  | indet => trivial
  | ball b =>
    have h1t : 0 ≤ 1 - t := CReal.sub_nonneg_iff.mpr ht1
    have hcomb : ∀ c : CReal, (1 - t) * c + t * c = c := fun c => by
      rw [← CReal.add_mul, CReal.sub_eq_add_neg, CReal.add_assoc, CReal.neg_add_cancel,
        CReal.add_zero, CReal.one_mul]
    exact ⟨hcomb (CReal.ofRat (b.mid - b.rad)) ▸ cr_add_le
        (CReal.mul_le_mul_of_nonneg_left hx.1 h1t) (CReal.mul_le_mul_of_nonneg_left hy.1 ht0),
      hcomb (CReal.ofRat (b.mid + b.rad)) ▸ cr_add_le
        (CReal.mul_le_mul_of_nonneg_left hx.2 h1t) (CReal.mul_le_mul_of_nonneg_left hy.2 ht0)⟩

public theorem AcbVal.contains_convex {box : AcbVal} {z w : CComplex} {t : CReal}
    (hz : box.contains z) (hw : box.contains w) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    box.contains (w + CComplex.ofReal t * (z - w)) := by
  have heq1 : (w + CComplex.ofReal t * (z - w)).1 = (1 - t) * w.1 + t * z.1 := by
    change w.1 + (t * (z.1 - w.1) - 0 * (z.2 - w.2)) = (1 - t) * w.1 + t * z.1
    rw [CReal.zero_mul, CReal.sub_zero, CReal.mul_sub, CReal.sub_mul, CReal.one_mul,
      CReal.sub_eq_add_neg, CReal.sub_eq_add_neg]; ac_rfl
  have heq2 : (w + CComplex.ofReal t * (z - w)).2 = (1 - t) * w.2 + t * z.2 := by
    change w.2 + (t * (z.2 - w.2) + 0 * (z.1 - w.1)) = (1 - t) * w.2 + t * z.2
    rw [CReal.zero_mul, CReal.add_zero, CReal.mul_sub, CReal.sub_mul, CReal.one_mul,
      CReal.sub_eq_add_neg, CReal.sub_eq_add_neg]; ac_rfl
  exact ⟨heq1 ▸ ArbVal.contains_convex hw.1 hz.1 ht0 ht1,
         heq2 ▸ ArbVal.contains_convex hw.2 hz.2 ht0 ht1⟩

public theorem ArbVal.contains_avg {a : ArbVal} {f : Nat → CReal} {N : Nat} (hN : 1 ≤ N)
    (hf : ∀ m, m < N → a.contains (f m)) :
    a.contains (rSum f N / (N : CReal)) := by
  cases a with
  | indet => trivial
  | ball b =>
    have hsum := ArbVal.contains_rSum_scale N hf
    have hNp : (0 : CReal) < (N : CReal) := (CReal.ofRat_lt_iff 0 N).mpr (Rat.natCast_pos.mpr hN)
    have hNinv : (0 : CReal) ≤ (N : CReal)⁻¹ := (cr_inv_pos hNp).1
    have hNe : (N : CReal) ≠ 0 := hNp.2.symm
    have hlo : (N : CReal) * CReal.ofRat (b.mid - b.rad) ≤ rSum f N := by
      have h1 := hsum.1
      dsimp [RatBall.mul, RatBall.point] at h1
      rw [Rat.abs_of_nonneg Rat.natCast_nonneg, Rat.mul_zero, Rat.zero_mul, Rat.add_zero,
        Rat.add_zero, ← show (N : Rat) * (b.mid - b.rad) = (N : Rat) * b.mid - (N : Rat) * b.rad
          by rw [Rat.sub_eq_add_neg, Rat.mul_add, Rat.mul_neg, ← Rat.sub_eq_add_neg],
        CReal.ofRat_mul] at h1
      exact h1
    have hhi : rSum f N ≤ (N : CReal) * CReal.ofRat (b.mid + b.rad) := by
      have h2 := hsum.2
      dsimp [RatBall.mul, RatBall.point] at h2
      rw [Rat.abs_of_nonneg Rat.natCast_nonneg, Rat.mul_zero, Rat.zero_mul, Rat.add_zero,
        Rat.add_zero, ← Rat.mul_add, CReal.ofRat_mul] at h2
      exact h2
    have hm1 := CReal.mul_le_mul_of_nonneg_right hlo hNinv
    have hm2 := CReal.mul_le_mul_of_nonneg_right hhi hNinv
    have hcan : ∀ c : CReal, (N : CReal) * c * (N : CReal)⁻¹ = c := fun c => by
      rw [show (N : CReal) * c * (N : CReal)⁻¹ = c * ((N : CReal) * (N : CReal)⁻¹) by ac_rfl,
        CReal.mul_inv_cancel hNe, CReal.mul_one]
    rw [hcan, ← CReal.div_eq_mul_inv] at hm1 hm2
    exact ⟨hm1, hm2⟩

public theorem AcbVal.contains_avg {D : AcbVal} {f : Nat → CComplex} {N : Nat} (hN : 1 ≤ N)
    (hf : ∀ m, m < N → D.contains (f m)) :
    D.contains (cSum f N * CComplex.ofRat (1 / (N : Rat))) := by
  have h1 := ArbVal.contains_avg hN (fun m hm => (hf m hm).1)
  have h2 := ArbVal.contains_avg hN (fun m hm => (hf m hm).2)
  rw [← cSum_fst] at h1; rw [← cSum_snd] at h2
  have hdiv : CReal.ofRat (1 / (N : Rat)) = (N : CReal)⁻¹ := by
    have h1 : CReal.ofRat (1 / (N : Rat)) * (N : CReal) = 1 := by
      change CReal.ofRat (1 / (N : Rat)) * CReal.ofRat (N : Rat) = CReal.ofRat 1
      rw [← CReal.ofRat_mul, Rat.div_def, Rat.one_mul,
        Rat.inv_mul_cancel _ (Rat.ne_of_gt (Rat.natCast_pos.mpr hN))]
    have hNe : (N : CReal) ≠ 0 := fun h0 =>
      Rat.ne_of_gt (Rat.natCast_pos.mpr hN) (CReal.ofRat_inj.mp h0)
    have h2 := congrArg (· * (N : CReal)⁻¹) h1
    rwa [CReal.mul_assoc, CReal.mul_inv_cancel hNe, CReal.mul_one, CReal.one_mul] at h2
  have heq1 : (cSum f N * CComplex.ofRat (1 / (N : Rat))).1 = (cSum f N).1 / (N : CReal) := by
    change (cSum f N).1 * CReal.ofRat (1 / (N : Rat)) - (cSum f N).2 * 0 =
      (cSum f N).1 / (N : CReal)
    rw [hdiv, CReal.mul_zero, CReal.sub_zero, CReal.div_eq_mul_inv]
  have heq2 : (cSum f N * CComplex.ofRat (1 / (N : Rat))).2 = (cSum f N).2 / (N : CReal) := by
    change (cSum f N).1 * 0 + (cSum f N).2 * CReal.ofRat (1 / (N : Rat)) =
      (cSum f N).2 / (N : CReal)
    rw [hdiv, CReal.mul_zero, CReal.zero_add, CReal.div_eq_mul_inv]
  exact ⟨heq1 ▸ h1, heq2 ▸ h2⟩

private theorem evalZPolyComplex_derivAux_step {k : Nat} (hk : 1 ≤ k)
    (P : FmpzPoly) (u : CComplex) :
    u ^ (k - 1) * evalZPolyComplex (zPolyDerivAux k P) u =
      match P with
      | [] => 0
      | c :: cs =>
        CComplex.ofRat (c : Rat) * (k : CComplex) * u ^ (k - 1) +
        u ^ k * evalZPolyComplex (zPolyDerivAux (k + 1) cs) u := by
  cases P with
  | nil => simp only [zPolyDerivAux]; exact cc_mul_zero _
  | cons c cs =>
    cases k with
    | zero => exact absurd hk (by decide)
    | succ j =>
      simp only [zPolyDerivAux, Nat.add_sub_cancel]
      change u ^ j * (CComplex.ofRat ((((j + 1 : Nat) : Int) * c : Int) : Rat) +
          u * evalZPolyComplex _ u) =
        CComplex.ofRat (c : Rat) * ((j + 1 : Nat) : CComplex) * u ^ j +
        (u * u ^ j) * evalZPolyComplex _ u
      rw [Rat.intCast_mul, Rat.intCast_natCast, CComplex.ofRat_mul_grind, cc_mul_add]
      congr 1 <;> ac_rfl

private theorem monoDivDiff_eq_binomial (k : Nat) (z w : CComplex) :
    monoDivDiff (k + 1) z w =
      cSum (fun r => CComplex.ofRat (((k + 1 : Nat) : Rat) * (nat_choose_rec k r : Rat) /
          ((r + 1 : Nat) : Rat)) * w ^ (k - r) * (z - w) ^ r) (k + 1) := by
  have h1 := cComplex_binomial w (z - w) (k + 1)
  rw [cc_add_sub_cancel] at h1
  have hsplit : z ^ (k + 1) - w ^ (k + 1) =
      (z - w) * cSum (fun r => (nat_choose_rec (k + 1) (r + 1) : CComplex) *
        w ^ (k - r) * (z - w) ^ r) (k + 1) := by
    have hshift : ∀ n, n ≤ k + 1 →
        cSum (fun r => (nat_choose_rec (k + 1) r : CComplex) * w ^ (k + 1 - r) * (z - w) ^ r)
            (n + 1) =
          w ^ (k + 1) + (z - w) * cSum (fun r => (nat_choose_rec (k + 1) (r + 1) : CComplex) *
            w ^ (k - r) * (z - w) ^ r) n := by
      intro n
      induction n with
      | zero =>
        intro _
        simp only [cSum, nat_choose_rec, Nat.sub_zero]
        change 0 + 1 * w ^ (k + 1) * 1 = w ^ (k + 1) + (z - w) * 0
        rw [cc_one_mul, cc_mul_one, cc_zero_add, cc_mul_zero, cc_add_zero]
      | succ j ihj =>
        intro hj
        change cSum (fun r => (nat_choose_rec (k + 1) r : CComplex) *
            w ^ (k + 1 - r) * (z - w) ^ r) (j + 1) +
          (nat_choose_rec (k + 1) (j + 1) : CComplex) *
            w ^ (k + 1 - (j + 1)) * (z - w) ^ (j + 1) =
          w ^ (k + 1) + (z - w) * (cSum (fun r => (nat_choose_rec (k + 1) (r + 1) : CComplex) *
            w ^ (k - r) * (z - w) ^ r) j +
          (nat_choose_rec (k + 1) (j + 1) : CComplex) * w ^ (k - j) * (z - w) ^ j)
        rw [ihj (Nat.le_of_succ_le hj), Nat.succ_sub_succ]
        have hpow : (z - w) ^ (j + 1) = (z - w) * (z - w) ^ j := rfl
        rw [hpow, cc_mul_add, cc_add_assoc]; congr 2; ac_rfl
    have htop := hshift (k + 1) (Nat.le_refl _)
    rw [← h1] at htop
    have h2 := congrArg (· + -w ^ (k + 1)) htop
    rwa [← cc_sub_eq_add_neg, cc_add_comm (w ^ (k + 1)), cc_add_assoc, cc_add_neg_cancel,
      cc_add_zero] at h2
  have h2 := pow_sub_pow_eq_mul_monoDivDiff (k + 1) z w
  have hcoeff : ∀ r, r < k + 1 →
      (nat_choose_rec (k + 1) (r + 1) : CComplex) =
        CComplex.ofRat (((k + 1 : Nat) : Rat) * (nat_choose_rec k r : Rat) /
          ((r + 1 : Nat) : Rat)) := by
    intro r _
    have hm := nat_choose_mul_succ k r
    have hmQ : ((k + 1 : Nat) : Rat) * (nat_choose_rec k r : Rat) =
        ((r + 1 : Nat) : Rat) * (nat_choose_rec (k + 1) (r + 1) : Rat) := by
      simpa [Rat.natCast_mul] using congrArg (fun t : Nat => (t : Rat)) hm
    have hne : ((r + 1 : Nat) : Rat) ≠ 0 := Rat.ne_of_gt (Rat.natCast_pos.mpr (Nat.succ_pos r))
    have hdiv : ((k + 1 : Nat) : Rat) * (nat_choose_rec k r : Rat) / ((r + 1 : Nat) : Rat) =
        (nat_choose_rec (k + 1) (r + 1) : Rat) := by
      rw [hmQ, Rat.div_def, show ((r + 1 : Nat) : Rat) * (nat_choose_rec (k + 1) (r + 1) : Rat) *
          ((r + 1 : Nat) : Rat)⁻¹ = (nat_choose_rec (k + 1) (r + 1) : Rat) *
          (((r + 1 : Nat) : Rat) * ((r + 1 : Nat) : Rat)⁻¹) by ac_rfl,
        Rat.mul_inv_cancel _ hne, Rat.mul_one]
    rw [hdiv]; rfl
  have hsumEq : cSum (fun r => (nat_choose_rec (k + 1) (r + 1) : CComplex) *
        w ^ (k - r) * (z - w) ^ r) (k + 1) =
      cSum (fun r => CComplex.ofRat (((k + 1 : Nat) : Rat) * (nat_choose_rec k r : Rat) /
          ((r + 1 : Nat) : Rat)) * w ^ (k - r) * (z - w) ^ r) (k + 1) := by
    apply cSum_congr; intro r hr; rw [hcoeff r hr]
  rw [hsumEq] at hsplit
  by_cases hzw0 : z = w
  · subst hzw0
    have hL : monoDivDiff (k + 1) z z = ((k + 1 : Nat) : CComplex) * z ^ k := by
      unfold monoDivDiff
      simp only [Nat.add_sub_cancel]
      have hc : cSum (fun j => z ^ j * z ^ (k - j)) (k + 1) =
          cSum (fun _ => z ^ k) (k + 1) := by
        apply cSum_congr; intro j hj
        have hpa : ∀ a b : Nat, z ^ a * z ^ b = z ^ (a + b) := fun a b =>
          (CComplex.cPow_add z a b).symm
        rw [hpa j (k - j), Nat.add_sub_of_le (Nat.le_of_lt_succ hj)]
      rw [hc]
      have hconst : ∀ n : Nat, cSum (fun _ => z ^ k) n = (n : CComplex) * z ^ k := fun n => by
        induction n with
        | zero => exact (cc_zero_mul _).symm
        | succ t iht =>
          simp only [cSum, iht]
          have h1 : ((t + 1 : Nat) : CComplex) = (t : CComplex) + 1 := by
            change CComplex.ofRat ((t + 1 : Nat) : Rat) =
              CComplex.ofRat (t : Rat) + CComplex.ofRat 1
            rw [Rat.natCast_add, CComplex.ofRat_add]; rfl
          rw [h1, cc_add_mul, cc_one_mul]
      exact hconst (k + 1)
    have hR : cSum (fun r => CComplex.ofRat (((k + 1 : Nat) : Rat) * (nat_choose_rec k r : Rat) /
        ((r + 1 : Nat) : Rat)) * z ^ (k - r) * (z - z) ^ r) (k + 1) =
        ((k + 1 : Nat) : CComplex) * z ^ k := by
      rw [cSum_single _ (idx := 0) (Nat.succ_pos k)]
      · simp only [Nat.sub_zero, nat_choose_rec]
        have hpow0 : (z - z) ^ 0 = 1 := rfl
        have hq : (((k + 1 : Nat) : Rat) * ((1 : Nat) : Rat) / ((0 + 1 : Nat) : Rat)) =
            ((k + 1 : Nat) : Rat) := by
          rw [Nat.zero_add, Rat.natCast_ofNat, Rat.mul_one, r_div_one]
        rw [hpow0, hq]; exact cc_mul_one _
      · intro j _ hjne
        cases j with
        | zero => exact absurd rfl hjne
        | succ j' =>
          have hz0 : (z - z) ^ (j' + 1) = 0 := by
            change (z - z) * (z - z) ^ j' = 0; rw [cc_sub_self, cc_zero_mul]
          rw [hz0, cc_mul_zero]
    rw [hL, hR]
  · have hne : z - w ≠ 0 := fun h => hzw0 (cc_sub_eq_zero h)
    have hsub : (z - w) * (monoDivDiff (k + 1) z w -
        cSum (fun r => CComplex.ofRat (((k + 1 : Nat) : Rat) * (nat_choose_rec k r : Rat) /
          ((r + 1 : Nat) : Rat)) * w ^ (k - r) * (z - w) ^ r) (k + 1)) = 0 := by
      rw [cc_mul_sub, ← h2, ← hsplit, cc_sub_self]
    rcases CComplex.cMul_eq_zero_iff.mp hsub with h0 | h0
    · exact absurd h0 hne
    · exact cc_sub_eq_zero h0

private theorem cReal_exists_rat_bound (x : CReal) :
    ∃ B : Rat, 0 ≤ B ∧ CReal.ofRat (-B) ≤ x ∧ x ≤ CReal.ofRat B := by
  obtain ⟨u, hu⟩ := Quotient.exists_rep x
  have ht0 : twoPowInv 0 = 1 := by
    unfold twoPowInv; rw [Rat.pow_zero, r_div_one]
  have ht0_nn : (0 : Rat) ≤ twoPowInv 0 := by rw [ht0]; decide
  have hb : CReal.inBall x ⟨u.approx 0, twoPowInv 0, ht0_nn⟩ := by
    rw [← hu]
    exact CReal.inBall_of_approx u ⟨u.approx 0, twoPowInv 0, ht0_nn⟩
      fun n => by rw [Rat.add_comm]; exact u.regular n 0
  let B : Rat := (u.approx 0).abs + 1
  have hB : 0 ≤ B := Rat.add_nonneg Rat.abs_nonneg (by decide)
  have habs_sym : -(u.approx 0).abs ≤ u.approx 0 ∧ u.approx 0 ≤ (u.approx 0).abs := by
    unfold Rat.abs; split
    · rename_i h; exact ⟨r_neg_le_of_nonneg h h, Rat.le_refl⟩
    · rename_i h; have hx := Rat.le_of_lt (Rat.not_le.mp h)
      exact ⟨by rw [Rat.neg_neg]; exact Rat.le_refl,
        Rat.le_trans hx (Rat.neg_zero ▸ Rat.neg_le_neg hx)⟩
  have h1 : -B ≤ u.approx 0 - twoPowInv 0 := by
    rw [ht0]; dsimp only [B]; rw [Rat.neg_add, Rat.sub_eq_add_neg]
    exact r_add_le habs_sym.1 Rat.le_refl
  have h2 : u.approx 0 + twoPowInv 0 ≤ B := by
    rw [ht0]; dsimp only [B]; exact r_add_le habs_sym.2 Rat.le_refl
  exact ⟨B, hB,
    CReal.le_trans ((CReal.ofRat_le_iff _ _).mpr h1) hb.1,
    CReal.le_trans hb.2 ((CReal.ofRat_le_iff _ _).mpr h2)⟩

private theorem cReal_abs_mul_le {x y : CReal} {Bx By : Rat}
    (_hBx : 0 ≤ Bx) (_hBy : 0 ≤ By)
    (hx : CReal.ofRat (-Bx) ≤ x ∧ x ≤ CReal.ofRat Bx)
    (hy : CReal.ofRat (-By) ≤ y ∧ y ≤ CReal.ofRat By) :
    CReal.ofRat (-(Bx * By)) ≤ x * y ∧ x * y ≤ CReal.ofRat (Bx * By) := by
  have hx1 : 0 ≤ x + CReal.ofRat Bx := by
    have h := CReal.add_le_add_right (CReal.ofRat Bx) hx.1
    rwa [CReal.ofRat_neg, CReal.neg_add_cancel] at h
  have hx2 : 0 ≤ CReal.ofRat Bx - x := CReal.sub_nonneg_iff.mpr hx.2
  have hy1 : 0 ≤ y + CReal.ofRat By := by
    have h := CReal.add_le_add_right (CReal.ofRat By) hy.1
    rwa [CReal.ofRat_neg, CReal.neg_add_cancel] at h
  have hy2 : 0 ≤ CReal.ofRat By - y := CReal.sub_nonneg_iff.mpr hy.2
  have h2u : ∀ t : CReal, 0 ≤ t + t → 0 ≤ t := fun t ht => by
    rcases CReal.le_total 0 t with h | h
    · exact h
    · have h0 := cr_add_le h h; rw [CReal.add_zero] at h0
      have heq := CReal.le_antisymm h0 ht
      have h' := CReal.add_le_add_left t h; rw [CReal.add_zero, heq] at h'
      exact CReal.le_antisymm h h' ▸ CReal.le_refl 0
  let A := CReal.ofRat Bx; let B := CReal.ofRat By
  constructor
  · have hsum := CReal.add_nonneg (CReal.mul_nonneg hx1 hy1) (CReal.mul_nonneg hx2 hy2)
    have hrew : (x + A) * (y + B) + (A - x) * (B - y) = (x * y + A * B) + (x * y + A * B) := by
      rw [CReal.add_mul, CReal.mul_add, CReal.mul_add, CReal.sub_mul, CReal.mul_sub, CReal.mul_sub,
        CReal.sub_eq_add_neg, CReal.sub_eq_add_neg, CReal.sub_eq_add_neg, CReal.neg_add,
        CReal.neg_neg, show (x * y + x * B) + (A * y + A * B) +
          (A * B + -(A * y) + (-(x * B) + x * y)) =
          (x * y + A * B) + (x * y + A * B) + ((x * B + -(x * B)) + (A * y + -(A * y))) by ac_rfl,
        CReal.add_neg_cancel, CReal.add_neg_cancel, CReal.add_zero, CReal.add_zero]
    have h0 := h2u _ (hrew ▸ hsum)
    have h1 := CReal.add_le_add_right (-(A * B)) h0
    rw [CReal.zero_add, CReal.add_assoc, CReal.add_neg_cancel, CReal.add_zero] at h1
    rwa [CReal.ofRat_neg, CReal.ofRat_mul]
  · have hsum := CReal.add_nonneg (CReal.mul_nonneg hx1 hy2) (CReal.mul_nonneg hx2 hy1)
    have hrew : (x + A) * (B - y) + (A - x) * (y + B) = (A * B - x * y) + (A * B - x * y) := by
      rw [CReal.add_mul, CReal.mul_sub, CReal.mul_sub, CReal.sub_mul, CReal.mul_add, CReal.mul_add,
        CReal.sub_eq_add_neg, CReal.sub_eq_add_neg, CReal.sub_eq_add_neg, CReal.sub_eq_add_neg,
        CReal.neg_add, show (x * B + -(x * y)) + (A * B + -(A * y)) +
          (A * y + A * B + (-(x * y) + -(x * B))) =
          (A * B + -(x * y)) + (A * B + -(x * y)) +
          ((x * B + -(x * B)) + (-(A * y) + A * y)) by ac_rfl,
        CReal.add_neg_cancel, CReal.neg_add_cancel, CReal.add_zero, CReal.add_zero]
    rw [CReal.ofRat_mul]; exact CReal.sub_nonneg_iff.mp (h2u _ (hrew ▸ hsum))

private theorem cReal_add_le_add {a b c d : CReal} (h1 : a ≤ b) (h2 : c ≤ d) :
    a + c ≤ b + d := cr_add_le h1 h2

private theorem cComplex_avg_mono_diff_bound (z w : CComplex) (k : Nat) :
    ∃ C : Rat, 0 ≤ C ∧ ∀ N : Nat, 1 ≤ N →
      let avg := cSum (fun m =>
        ((k + 1 : Nat) : CComplex) *
          (w + CComplex.ofRat ((m : Rat) / (N : Rat)) * (z - w)) ^ k) N *
        CComplex.ofRat (1 / (N : Rat))
      let d := avg - monoDivDiff (k + 1) z w
      CReal.ofRat (-(C / (N : Rat))) ≤ d.1 ∧ d.1 ≤ CReal.ofRat (C / (N : Rat)) ∧
      CReal.ofRat (-(C / (N : Rat))) ≤ d.2 ∧ d.2 ≤ CReal.ofRat (C / (N : Rat)) := by
    have hexB : ∀ r : Nat, ∃ B : Rat, 0 ≤ B ∧
        let v := CComplex.ofRat (((k + 1 : Nat) : Rat) * (nat_choose_rec k r : Rat)) *
          w ^ (k - r) * (z - w) ^ r
        CReal.ofRat (-B) ≤ v.1 ∧ v.1 ≤ CReal.ofRat B ∧
        CReal.ofRat (-B) ≤ v.2 ∧ v.2 ≤ CReal.ofRat B := fun r => by
      let v := CComplex.ofRat (((k + 1 : Nat) : Rat) * (nat_choose_rec k r : Rat)) *
        w ^ (k - r) * (z - w) ^ r
      obtain ⟨B1, hB1, h1l, h1u⟩ := cReal_exists_rat_bound v.1
      obtain ⟨B2, _, h2l, h2u⟩ := cReal_exists_rat_bound v.2
      refine ⟨max B1 B2, Rat.le_trans hB1 (r_le_max_left B1 B2), ?_, ?_, ?_, ?_⟩
      · exact CReal.le_trans
          ((CReal.ofRat_le_iff _ _).mpr (Rat.neg_le_neg (r_le_max_left B1 B2))) h1l
      · exact CReal.le_trans h1u ((CReal.ofRat_le_iff _ _).mpr (r_le_max_left B1 B2))
      · exact CReal.le_trans
          ((CReal.ofRat_le_iff _ _).mpr (Rat.neg_le_neg (r_le_max_right B1 B2))) h2l
      · exact CReal.le_trans h2u ((CReal.ofRat_le_iff _ _).mpr (r_le_max_right B1 B2))
    let Bfn : Nat → Rat := fun r => Classical.choose (hexB r)
    have hBspec : ∀ r, 0 ≤ Bfn r ∧
        let v := CComplex.ofRat (((k + 1 : Nat) : Rat) * (nat_choose_rec k r : Rat)) *
          w ^ (k - r) * (z - w) ^ r
        CReal.ofRat (-(Bfn r)) ≤ v.1 ∧ v.1 ≤ CReal.ofRat (Bfn r) ∧
        CReal.ofRat (-(Bfn r)) ≤ v.2 ∧ v.2 ≤ CReal.ofRat (Bfn r) :=
      fun r => Classical.choose_spec (hexB r)
    refine ⟨polyRatSum Bfn (k + 1), ?_, ?_⟩
    · suffices ∀ M : Nat, 0 ≤ polyRatSum Bfn M from this (k + 1)
      intro M
      induction M with
      | zero => exact Rat.le_refl
      | succ j ih => exact Rat.add_nonneg ih (hBspec j).1
    · intro N hN
      have hNp : (0 : Rat) < (N : Rat) := Rat.natCast_pos.mpr hN
      have hpowEq : ∀ m r : Nat,
          (CComplex.ofRat ((m : Rat) / (N : Rat)) * (z - w)) ^ r =
            CComplex.ofRat (((m : Rat) / (N : Rat)) ^ r) * (z - w) ^ r := by
        intro m r
        induction r with
        | zero => simp only [Rat.pow_zero]; exact (cc_mul_one 1).symm
        | succ j ih =>
          rw [Rat.pow_succ, CComplex.ofRat_mul_grind]
          have h1 : (CComplex.ofRat ((m : Rat) / (N : Rat)) * (z - w)) ^ (j + 1) =
              (CComplex.ofRat ((m : Rat) / (N : Rat)) * (z - w)) *
                (CComplex.ofRat ((m : Rat) / (N : Rat)) * (z - w)) ^ j := rfl
          have h2 : (z - w) ^ (j + 1) = (z - w) * (z - w) ^ j := rfl
          rw [h1, h2, ih]; ac_rfl
      have hsumPow : ∀ r : Nat,
          cSum (fun m => CComplex.ofRat (((m : Rat) / (N : Rat)) ^ r)) N *
            CComplex.ofRat (1 / (N : Rat)) =
          CComplex.ofRat ((natSumPow r N : Rat) / ((N : Rat) ^ (r + 1))) := by
        intro r
        have hmul : ∀ M : Nat,
            cSum (fun m => CComplex.ofRat (((m : Rat) / (N : Rat)) ^ r)) M =
              CComplex.ofRat ((natSumPow r M : Rat) / ((N : Rat) ^ r)) := by
          intro M
          induction M with
          | zero =>
            simp only [cSum, natSumPow]
            have : ((0 : Nat) : Rat) / ((N : Rat) ^ r) = 0 := by rw [Rat.div_def]; simp
            rw [this]; rfl
          | succ j ih =>
            simp only [cSum, natSumPow, ih]
            rw [← CComplex.ofRat_add_grind]
            congr 1
            have hdiv : ((j : Rat) / (N : Rat)) ^ r = ((j ^ r : Nat) : Rat) / ((N : Rat) ^ r) := by
              rw [Rat.natCast_pow, Rat.div_def]
              clear ih
              induction r with
              | zero => rw [Rat.pow_zero, Rat.pow_zero, Rat.pow_zero, r_div_one]
              | succ t iht =>
                rw [Rat.pow_succ, Rat.pow_succ, Rat.pow_succ, iht, Rat.div_def, Rat.div_def,
                  Rat.inv_mul_rev]; ac_rfl
            rw [hdiv, Rat.natCast_add, Rat.div_def, Rat.div_def, Rat.div_def, Rat.add_mul]
        rw [hmul N, ← CComplex.ofRat_mul_grind]
        congr 1
        rw [Rat.pow_succ, Rat.div_def, Rat.div_def, Rat.div_def, Rat.one_mul, Rat.inv_mul_rev]
        ac_rfl
      have hdecomp :
          cSum (fun m => ((k + 1 : Nat) : CComplex) *
              (w + CComplex.ofRat ((m : Rat) / (N : Rat)) * (z - w)) ^ k) N *
            CComplex.ofRat (1 / (N : Rat)) - monoDivDiff (k + 1) z w =
          cSum (fun r =>
            CComplex.ofRat ((natSumPow r N : Rat) / ((N : Rat) ^ (r + 1)) -
              (1 : Rat) / ((r + 1 : Nat) : Rat)) *
            (CComplex.ofRat (((k + 1 : Nat) : Rat) * (nat_choose_rec k r : Rat)) *
              w ^ (k - r) * (z - w) ^ r)) (k + 1) := by
        have hL : cSum (fun m => ((k + 1 : Nat) : CComplex) *
              (w + CComplex.ofRat ((m : Rat) / (N : Rat)) * (z - w)) ^ k) N *
            CComplex.ofRat (1 / (N : Rat)) =
            cSum (fun r =>
              CComplex.ofRat ((natSumPow r N : Rat) / ((N : Rat) ^ (r + 1))) *
              (CComplex.ofRat (((k + 1 : Nat) : Rat) * (nat_choose_rec k r : Rat)) *
                w ^ (k - r) * (z - w) ^ r)) (k + 1) := by
          have hexp : cSum (fun m => ((k + 1 : Nat) : CComplex) *
                (w + CComplex.ofRat ((m : Rat) / (N : Rat)) * (z - w)) ^ k) N =
              cSum (fun m => cSum (fun r =>
                CComplex.ofRat (((m : Rat) / (N : Rat)) ^ r) *
                (CComplex.ofRat (((k + 1 : Nat) : Rat) * (nat_choose_rec k r : Rat)) *
                  w ^ (k - r) * (z - w) ^ r)) (k + 1)) N := by
            apply cSum_congr; intro m _
            rw [cComplex_binomial, cSum_mul_left]
            apply cSum_congr; intro r _
            have hnc : ∀ n : Nat, (n : CComplex) = CComplex.ofRat (n : Rat) := fun _ => rfl
            rw [hpowEq m r, CComplex.ofRat_mul_grind, hnc, hnc]; ac_rfl
          rw [hexp, cSum_swap, cSum_mul_right]
          apply cSum_congr; intro r _
          rw [← cSum_mul_right,
            show cSum (fun m => CComplex.ofRat (((m : Rat) / (N : Rat)) ^ r)) N *
              (CComplex.ofRat (((k + 1 : Nat) : Rat) * (nat_choose_rec k r : Rat)) * w ^ (k - r) *
                (z - w) ^ r) * CComplex.ofRat (1 / (N : Rat)) =
              (cSum (fun m => CComplex.ofRat (((m : Rat) / (N : Rat)) ^ r)) N *
                CComplex.ofRat (1 / (N : Rat))) *
              (CComplex.ofRat (((k + 1 : Nat) : Rat) * (nat_choose_rec k r : Rat)) * w ^ (k - r) *
                (z - w) ^ r) by ac_rfl, hsumPow r]
        rw [hL, monoDivDiff_eq_binomial]
        have hsub : ∀ (f g : Nat → CComplex) (n : Nat),
            cSum f n - cSum g n = cSum (fun r => f r - g r) n := by
          intro f g n; induction n with
          | zero => simp only [cSum, cc_sub_self]
          | succ j ihj =>
            simp only [cSum]; rw [← ihj, cc_sub_eq_add_neg, cc_neg_add, cc_sub_eq_add_neg,
              cc_sub_eq_add_neg]; ac_rfl
        rw [hsub]
        apply cSum_congr; intro r _
        have hdivQ : (((k + 1 : Nat) : Rat) * (nat_choose_rec k r : Rat) /
            ((r + 1 : Nat) : Rat)) =
            ((1 : Rat) / ((r + 1 : Nat) : Rat)) *
              (((k + 1 : Nat) : Rat) * (nat_choose_rec k r : Rat)) := by
          rw [Rat.div_def, Rat.div_def, Rat.one_mul, Rat.mul_comm]
        rw [hdivQ, CComplex.ofRat_mul_grind, CComplex.ofRat_mul_grind,
          CComplex.ofRat_mul_grind, CComplex.ofRat_sub, cc_sub_mul]; ac_rfl
      dsimp only
      rw [hdecomp]
      let g : Nat → CComplex := fun r =>
        CComplex.ofRat ((natSumPow r N : Rat) / ((N : Rat) ^ (r + 1)) -
          (1 : Rat) / ((r + 1 : Nat) : Rat)) *
        (CComplex.ofRat (((k + 1 : Nat) : Rat) * (nat_choose_rec k r : Rat)) *
          w ^ (k - r) * (z - w) ^ r)
      suffices ∀ M : Nat,
          let s := cSum g M
          CReal.ofRat (-(polyRatSum Bfn M / (N : Rat))) ≤ s.1 ∧
          s.1 ≤ CReal.ofRat (polyRatSum Bfn M / (N : Rat)) ∧
          CReal.ofRat (-(polyRatSum Bfn M / (N : Rat))) ≤ s.2 ∧
          s.2 ≤ CReal.ofRat (polyRatSum Bfn M / (N : Rat)) from this (k + 1)
      intro M
      induction M with
      | zero =>
        simp only [cSum, polyRatSum]
        have h0 : (0 : Rat) / (N : Rat) = 0 := by rw [Rat.div_def]; simp
        rw [h0, Rat.neg_zero]
        exact ⟨CReal.le_refl 0, CReal.le_refl 0, CReal.le_refl 0, CReal.le_refl 0⟩
      | succ j ih =>
        dsimp only at ih ⊢
        simp only [cSum, polyRatSum]
        have hrb := riemann_pow_bounds j N hN
        have hinv_nn : (0 : Rat) ≤ (1 : Rat) / (N : Rat) := by
          rw [Rat.div_def]; exact Rat.mul_nonneg (by decide) (Rat.le_of_lt (Rat.inv_pos.mpr hNp))
        let δ : Rat := (natSumPow j N : Rat) / ((N : Rat) ^ (j + 1)) -
          (1 : Rat) / ((j + 1 : Nat) : Rat)
        have hδ : -(1 / (N : Rat)) ≤ δ ∧ δ ≤ 1 / (N : Rat) := by
          refine ⟨?_, ?_⟩
          · have h := Rat.add_le_add_right (c := -(1 / ((j + 1 : Nat) : Rat))).mpr hrb.1
            rwa [Rat.sub_eq_add_neg, show (1 : Rat) / ((j + 1 : Nat) : Rat) + -(1 / (N : Rat)) +
              -(1 / ((j + 1 : Nat) : Rat)) = -(1 / (N : Rat)) +
                ((1 : Rat) / ((j + 1 : Nat) : Rat) + -(1 / ((j + 1 : Nat) : Rat))) by ac_rfl,
              Rat.add_neg_cancel, Rat.add_zero, ← Rat.sub_eq_add_neg] at h
          · exact Rat.le_trans (Rat.le_trans (r_sub_le_sub hrb.2 Rat.le_refl)
              (by rw [Rat.sub_self]; exact Rat.le_refl)) hinv_nn
        have hδR : CReal.ofRat (-(1 / (N : Rat))) ≤ CReal.ofRat δ ∧
            CReal.ofRat δ ≤ CReal.ofRat (1 / (N : Rat)) :=
          ⟨(CReal.ofRat_le_iff _ _).mpr hδ.1, (CReal.ofRat_le_iff _ _).mpr hδ.2⟩
        have hBj := hBspec j
        let v := CComplex.ofRat (((k + 1 : Nat) : Rat) * (nat_choose_rec k j : Rat)) *
          w ^ (k - j) * (z - w) ^ j
        have hm1 := cReal_abs_mul_le hinv_nn hBj.1 hδR ⟨hBj.2.1, hBj.2.2.1⟩
        have hm2 := cReal_abs_mul_le hinv_nn hBj.1 hδR ⟨hBj.2.2.2.1, hBj.2.2.2.2⟩
        have hprod1 : (g j).1 = CReal.ofRat δ * v.1 := by
          change CReal.ofRat δ * v.1 - 0 * v.2 = CReal.ofRat δ * v.1
          rw [CReal.zero_mul, CReal.sub_zero]
        have hprod2 : (g j).2 = CReal.ofRat δ * v.2 := by
          change CReal.ofRat δ * v.2 + 0 * v.1 = CReal.ofRat δ * v.2
          rw [CReal.zero_mul, CReal.add_zero]
        have hBdiv : (1 : Rat) / (N : Rat) * Bfn j = Bfn j / (N : Rat) := by
          rw [Rat.div_def, Rat.div_def, Rat.one_mul, Rat.mul_comm]
        rw [hBdiv] at hm1 hm2
        have hadd1 : (cSum g j + g j).1 = (cSum g j).1 + CReal.ofRat δ * v.1 := by
          change (cSum g j).1 + (g j).1 = _; rw [hprod1]
        have hadd2 : (cSum g j + g j).2 = (cSum g j).2 + CReal.ofRat δ * v.2 := by
          change (cSum g j).2 + (g j).2 = _; rw [hprod2]
        rw [hadd1, hadd2]
        have hsumDiv : (polyRatSum Bfn j + Bfn j) / (N : Rat) =
            polyRatSum Bfn j / (N : Rat) + Bfn j / (N : Rat) := by
          rw [Rat.div_def, Rat.div_def, Rat.div_def, Rat.add_mul]
        rw [hsumDiv]
        have hih1 := ih.1; have hih2 := ih.2.1; have hih3 := ih.2.2.1; have hih4 := ih.2.2.2
        have hm1l := hm1.1; have hm1u := hm1.2; have hm2l := hm2.1; have hm2u := hm2.2
        have hneg : CReal.ofRat (-(polyRatSum Bfn j / (N : Rat) + Bfn j / (N : Rat))) =
            CReal.ofRat (-(polyRatSum Bfn j / (N : Rat))) +
              CReal.ofRat (-(Bfn j / (N : Rat))) := by
          rw [← CReal.ofRat_add, Rat.neg_add]
        have hpos : CReal.ofRat (polyRatSum Bfn j / (N : Rat) + Bfn j / (N : Rat)) =
            CReal.ofRat (polyRatSum Bfn j / (N : Rat)) + CReal.ofRat (Bfn j / (N : Rat)) :=
          CReal.ofRat_add _ _
        rw [hneg, hpos]
        exact ⟨cReal_add_le_add hih1 hm1l, cReal_add_le_add hih2 hm1u,
          cReal_add_le_add hih3 hm2l, cReal_add_le_add hih4 hm2u⟩

private theorem cComplex_avg_deriv_diff_bound (P : FmpzPoly) (z w : CComplex) :
    ∃ C : Rat, 0 ≤ C ∧ ∀ N : Nat, 1 ≤ N →
      let avg := cSum (fun m =>
        evalZPolyComplex (zPolyDeriv P)
          (w + CComplex.ofRat ((m : Rat) / (N : Rat)) * (z - w))) N *
        CComplex.ofRat (1 / (N : Rat))
      let d := avg - polyDivDiff P z w
      CReal.ofRat (-(C / (N : Rat))) ≤ d.1 ∧ d.1 ≤ CReal.ofRat (C / (N : Rat)) ∧
      CReal.ofRat (-(C / (N : Rat))) ≤ d.2 ∧ d.2 ≤ CReal.ofRat (C / (N : Rat)) := by
  have hterm := cComplex_avg_mono_diff_bound z w
  cases P with
  | nil =>
    refine ⟨0, Rat.le_refl, fun N _ => ?_⟩
    simp only [zPolyDeriv, polyDivDiff]
    have h0 : (0 : Rat) / (N : Rat) = 0 := by rw [Rat.div_def]; simp
    rw [h0, Rat.neg_zero]
    have hsum0 : cSum (fun m => evalZPolyComplex []
        (w + CComplex.ofRat ((m : Rat) / (N : Rat)) * (z - w))) N = 0 := cSum_zero N
    rw [hsum0, cc_zero_mul, cc_sub_self]
    exact ⟨CReal.le_refl 0, CReal.le_refl 0, CReal.le_refl 0, CReal.le_refl 0⟩
  | cons _ cs =>
    have haux : ∀ (k : Nat) (Q : FmpzPoly), 1 ≤ k →
        ∃ C : Rat, 0 ≤ C ∧ ∀ N : Nat, 1 ≤ N →
          let avg := cSum (fun m =>
            let u := w + CComplex.ofRat ((m : Rat) / (N : Rat)) * (z - w)
            u ^ (k - 1) * evalZPolyComplex (zPolyDerivAux k Q) u) N *
            CComplex.ofRat (1 / (N : Rat))
          let d := avg - polyDivDiffAux k Q z w
          CReal.ofRat (-(C / (N : Rat))) ≤ d.1 ∧ d.1 ≤ CReal.ofRat (C / (N : Rat)) ∧
          CReal.ofRat (-(C / (N : Rat))) ≤ d.2 ∧ d.2 ≤ CReal.ofRat (C / (N : Rat)) := by
      intro k Q
      induction Q generalizing k with
      | nil =>
        intro _
        refine ⟨0, Rat.le_refl, fun N _ => ?_⟩
        simp only [zPolyDerivAux, polyDivDiffAux]
        have h0 : (0 : Rat) / (N : Rat) = 0 := by rw [Rat.div_def]; simp
        rw [h0, Rat.neg_zero]
        have hsum0 : cSum (fun m =>
            (w + CComplex.ofRat ((m : Rat) / (N : Rat)) * (z - w)) ^ (k - 1) *
              evalZPolyComplex []
                (w + CComplex.ofRat ((m : Rat) / (N : Rat)) * (z - w))) N = 0 := by
          rw [cSum_congr (fun m _ => by change _ * 0 = 0; exact cc_mul_zero _), cSum_zero]
        rw [hsum0, cc_zero_mul, cc_sub_self]
        exact ⟨CReal.le_refl 0, CReal.le_refl 0, CReal.le_refl 0, CReal.le_refl 0⟩
      | cons c rest ih =>
        intro hk
        obtain ⟨C1, hC1, h1⟩ := hterm (k - 1)
        obtain ⟨C2, hC2, h2⟩ := ih (k + 1) (Nat.le_trans hk (Nat.le_succ k))
        let C := ((c.natAbs : Nat) : Rat) * C1 + C2
        have hc_nn : (0 : Rat) ≤ ((c.natAbs : Nat) : Rat) := Rat.natCast_nonneg
        have hC : 0 ≤ C := Rat.add_nonneg (Rat.mul_nonneg hc_nn hC1) hC2
        refine ⟨C, hC, fun N hN => ?_⟩
        have hNp : (0 : Rat) < (N : Rat) := Rat.natCast_pos.mpr hN
        have hkm : k - 1 + 1 = k := Nat.sub_add_cancel hk
        have h1N := h1 N hN
        have h2N := h2 N hN
        dsimp only at h1N h2N ⊢
        simp only [polyDivDiffAux]
        have hstep :
            cSum (fun m =>
              let u := w + CComplex.ofRat ((m : Rat) / (N : Rat)) * (z - w)
              u ^ (k - 1) * evalZPolyComplex (zPolyDerivAux k (c :: rest)) u) N *
              CComplex.ofRat (1 / (N : Rat)) -
            (CComplex.ofRat (c : Rat) * monoDivDiff k z w + polyDivDiffAux (k + 1) rest z w) =
            CComplex.ofRat (c : Rat) *
              (cSum (fun m => ((k : Nat) : CComplex) *
                (w + CComplex.ofRat ((m : Rat) / (N : Rat)) * (z - w)) ^ (k - 1)) N *
                CComplex.ofRat (1 / (N : Rat)) - monoDivDiff k z w) +
            (cSum (fun m =>
              let u := w + CComplex.ofRat ((m : Rat) / (N : Rat)) * (z - w)
              u ^ k * evalZPolyComplex (zPolyDerivAux (k + 1) rest) u) N *
              CComplex.ofRat (1 / (N : Rat)) - polyDivDiffAux (k + 1) rest z w) := by
          have hcongr : cSum (fun m =>
                let u := w + CComplex.ofRat ((m : Rat) / (N : Rat)) * (z - w)
                u ^ (k - 1) * evalZPolyComplex (zPolyDerivAux k (c :: rest)) u) N =
              CComplex.ofRat (c : Rat) *
                cSum (fun m => ((k : Nat) : CComplex) *
                  (w + CComplex.ofRat ((m : Rat) / (N : Rat)) * (z - w)) ^ (k - 1)) N +
              cSum (fun m =>
                let u := w + CComplex.ofRat ((m : Rat) / (N : Rat)) * (z - w)
                u ^ k * evalZPolyComplex (zPolyDerivAux (k + 1) rest) u) N := by
            rw [cSum_mul_left, ← cSum_add]
            apply cSum_congr; intro m _
            rw [evalZPolyComplex_derivAux_step hk]; dsimp only; congr 1; ac_rfl
          rw [hcongr, cc_add_mul, cc_mul_sub, cc_sub_eq_add_neg, cc_neg_add, cc_sub_eq_add_neg,
            cc_sub_eq_add_neg, cc_sub_eq_add_neg, cc_mul_assoc]; ac_rfl
        rw [hstep]
        rw [hkm] at h1N
        let d1 := cSum (fun m => (k : CComplex) *
            (w + CComplex.ofRat ((m : Rat) / (N : Rat)) * (z - w)) ^ (k - 1)) N *
            CComplex.ofRat (1 / (N : Rat)) - monoDivDiff k z w
        let d2 := cSum (fun m =>
            (w + CComplex.ofRat ((m : Rat) / (N : Rat)) * (z - w)) ^ k *
              evalZPolyComplex (zPolyDerivAux (k + 1) rest)
                (w + CComplex.ofRat ((m : Rat) / (N : Rat)) * (z - w))) N *
            CComplex.ofRat (1 / (N : Rat)) - polyDivDiffAux (k + 1) rest z w
        have hC1N : (0 : Rat) ≤ C1 / (N : Rat) := by
          rw [Rat.div_def]; exact Rat.mul_nonneg hC1 (Rat.le_of_lt (Rat.inv_pos.mpr hNp))
        have hcB : CReal.ofRat (-((c.natAbs : Nat) : Rat)) ≤ CReal.ofRat (c : Rat) ∧
            CReal.ofRat (c : Rat) ≤ CReal.ofRat ((c.natAbs : Nat) : Rat) := by
          constructor <;> apply (CReal.ofRat_le_iff _ _).mpr
          · rw [← Rat.intCast_natCast, ← Rat.intCast_neg]
            apply Rat.intCast_le_intCast.mpr
            have h := Int.neg_le_neg (Int.le_natAbs (a := -c))
            rwa [Int.natAbs_neg, Int.neg_neg] at h
          · rw [← Rat.intCast_natCast]; exact Rat.intCast_le_intCast.mpr Int.le_natAbs
        have hm1 := cReal_abs_mul_le hc_nn hC1N hcB ⟨h1N.1, h1N.2.1⟩
        have hm2 := cReal_abs_mul_le hc_nn hC1N hcB ⟨h1N.2.2.1, h1N.2.2.2⟩
        have hp1 : (CComplex.ofRat (c : Rat) * d1 + d2).1 =
            CReal.ofRat (c : Rat) * d1.1 + d2.1 := by
          change (CReal.ofRat (c : Rat) * d1.1 - 0 * d1.2) + d2.1 = _
          rw [CReal.zero_mul, CReal.sub_zero]
        have hp2 : (CComplex.ofRat (c : Rat) * d1 + d2).2 =
            CReal.ofRat (c : Rat) * d1.2 + d2.2 := by
          change (CReal.ofRat (c : Rat) * d1.2 + 0 * d1.1) + d2.2 = _
          rw [CReal.zero_mul, CReal.add_zero]
        rw [hp1, hp2]
        have hCsplit : C / (N : Rat) =
            ((c.natAbs : Nat) : Rat) * (C1 / (N : Rat)) + C2 / (N : Rat) := by
          dsimp only [C]; rw [Rat.div_def, Rat.div_def, Rat.div_def, Rat.add_mul, Rat.mul_assoc]
        rw [hCsplit, Rat.neg_add, CReal.ofRat_add, CReal.ofRat_add]
        exact ⟨cr_add_le hm1.1 h2N.1, cr_add_le hm1.2 h2N.2.1,
          cr_add_le hm2.1 h2N.2.2.1, cr_add_le hm2.2 h2N.2.2.2⟩
    obtain ⟨C, hC, h⟩ := haux 1 cs (Nat.le_refl 1)
    refine ⟨C, hC, fun N hN => ?_⟩
    have hN' := h N hN
    dsimp only at hN' ⊢
    simp only [zPolyDeriv, polyDivDiff]
    have heq : cSum (fun m =>
          evalZPolyComplex (zPolyNormalise (zPolyDerivAux 1 cs))
            (w + CComplex.ofRat ((m : Rat) / (N : Rat)) * (z - w))) N =
        cSum (fun m =>
          (w + CComplex.ofRat ((m : Rat) / (N : Rat)) * (z - w)) ^ 0 *
            evalZPolyComplex (zPolyDerivAux 1 cs)
              (w + CComplex.ofRat ((m : Rat) / (N : Rat)) * (z - w))) N := by
      apply cSum_congr; intro m _
      rw [evalZPolyComplex_normalise]; exact (cc_one_mul _).symm
    rw [heq]; exact hN'

/-- **Universal Convex Mean-Value Enclosure Theorem (Zero Calculus):**
for ANY sound enclosure `D : AcbVal` of `P'` on `box`
(including Horner `qqbar_eval_poly_deriv_acb`),
`D` encloses `polyDivDiff P z w` for all `z, w ∈ box`! -/
public theorem any_deriv_encl_contains_divDiff (P : FmpzPoly) {box D : AcbVal} {z w : CComplex}
    (hz : box.contains z) (hw : box.contains w)
    (hD : ∀ u : CComplex, box.contains u → D.contains (evalZPolyComplex (zPolyDeriv P) u)) :
    D.contains (polyDivDiff P z w) := by
  obtain ⟨C, hC, hbd⟩ := cComplex_avg_deriv_diff_bound P z w
  have havg : ∀ n : Nat,
      let N : Nat := 2 ^ n
      D.contains (cSum (fun m =>
        evalZPolyComplex (zPolyDeriv P)
          (w + CComplex.ofRat ((m : Rat) / (N : Rat)) * (z - w))) N *
        CComplex.ofRat (1 / (N : Rat))) := fun n => by
    let N : Nat := 2 ^ n
    have hN : 1 ≤ N := Nat.one_le_two_pow
    apply AcbVal.contains_avg hN
    intro m hm
    apply hD
    have h0 : (0 : CReal) ≤ CReal.ofRat ((m : Rat) / (N : Rat)) := by
      apply (CReal.ofRat_le_iff 0 _).mpr
      rw [Rat.div_def]
      exact Rat.mul_nonneg Rat.natCast_nonneg
        (Rat.le_of_lt (Rat.inv_pos.mpr (Rat.natCast_pos.mpr hN)))
    have h1 : CReal.ofRat ((m : Rat) / (N : Rat)) ≤ 1 := by
      apply (CReal.ofRat_le_iff _ 1).mpr
      have hNp : (0 : Rat) < (N : Rat) := Rat.natCast_pos.mpr hN
      have hle : (m : Rat) ≤ (N : Rat) := Rat.natCast_le_natCast.mpr (Nat.le_of_lt hm)
      have hm1 := Rat.mul_le_mul_of_nonneg_right hle (Rat.le_of_lt (Rat.inv_pos.mpr hNp))
      rw [Rat.mul_inv_cancel _ (Rat.ne_of_gt hNp)] at hm1
      rwa [Rat.div_def]
    exact AcbVal.contains_convex hz hw h0 h1
  have hpowEq : ∀ n : Nat, C / ((2 ^ n : Nat) : Rat) = C * twoPowInv n := fun n => by
    unfold twoPowInv; rw [Rat.natCast_pow, Rat.div_def, Rat.div_def, Rat.one_mul]; rfl
  constructor
  · cases hD1 : D.1 with
    | indet => trivial
    | ball b =>
      constructor
      · apply CReal.le_of_forall_add_twoPowInv hC; intro n
        have hm := (havg n).1; rw [hD1] at hm
        have hd := hbd (2 ^ n) Nat.one_le_two_pow; dsimp only at hd
        rw [hpowEq n] at hd
        exact CReal.le_trans hm.1 (cr_le_add_of_sub_le hd.2.1)
      · apply CReal.le_of_forall_add_twoPowInv hC; intro n
        have hm := (havg n).1; rw [hD1] at hm
        have hd := hbd (2 ^ n) Nat.one_le_two_pow; dsimp only at hd
        rw [hpowEq n] at hd
        exact CReal.le_trans (cr_le_add_of_neg_le_sub (CReal.ofRat_neg _ ▸ hd.1))
          (CReal.add_le_add_right _ hm.2)
  · cases hD2 : D.2 with
    | indet => trivial
    | ball b =>
      constructor
      · apply CReal.le_of_forall_add_twoPowInv hC; intro n
        have hm := (havg n).2; rw [hD2] at hm
        have hd := hbd (2 ^ n) Nat.one_le_two_pow; dsimp only at hd
        rw [hpowEq n] at hd
        exact CReal.le_trans hm.1 (cr_le_add_of_sub_le hd.2.2.2)
      · apply CReal.le_of_forall_add_twoPowInv hC; intro n
        have hm := (havg n).2; rw [hD2] at hm
        have hd := hbd (2 ^ n) Nat.one_le_two_pow; dsimp only at hd
        rw [hpowEq n] at hd
        exact CReal.le_trans (cr_le_add_of_neg_le_sub (CReal.ofRat_neg _ ▸ hd.2.2.1))
          (CReal.add_le_add_right _ hm.2)

/-- **Universal Uniqueness Corollary:** works for ANY sound derivative enclosure `D`
(in particular Horner `acbEvalPolyDerivHorner P box` / `qqbar_eval_poly_deriv_acb`)! -/
public theorem qqbar_unique_root_of_any_deriv_encl {P : FmpzPoly} {box D : AcbVal}
    (hD : ∀ u : CComplex, box.contains u → D.contains (evalZPolyComplex (zPolyDeriv P) u))
    (hD0 : ¬ D.contains (0, 0)) :
    ∀ z w : CComplex, box.contains z → box.contains w →
      evalZPolyComplex P z = (0, 0) → evalZPolyComplex P w = (0, 0) → z = w := by
  intro z w hz hw hpz hpw
  have hdiff := evalZPolyComplex_sub_eq_mul_divDiff P z w
  rw [hpz, hpw] at hdiff
  have hprod : (z - w) * polyDivDiff P z w = (0, 0) := hdiff.symm.trans (cc_sub_self 0)
  have hmem := any_deriv_encl_contains_divDiff P hz hw hD
  have hdd_ne : polyDivDiff P z w ≠ (0, 0) := fun h0 => hD0 (h0 ▸ hmem)
  rcases CComplex.cMul_eq_zero_iff.mp hprod with hzw | hdd0
  · exact cc_sub_eq_zero hzw
  · exact absurd hdd0 hdd_ne

/-! ## 3. Unary `qqbar` Closure, Factor Selection, Equality, & Root-of-Unity Soundness -/

public theorem evalZPolyComplex_addRaw (a b : FmpzPoly) (z : CComplex) :
    evalZPolyComplex (zPolyAddRaw a b) z = evalZPolyComplex a z + evalZPolyComplex b z := by
  induction a generalizing b with
  | nil => simp only [zPolyAddRaw]; exact (cc_zero_add _).symm
  | cons u us ih =>
    cases b with
    | nil => simp only [zPolyAddRaw]; exact (cc_add_zero _).symm
    | cons v vs =>
      simp only [zPolyAddRaw, evalZPolyComplex, evalComplexPoly, List.map_cons]
      change CComplex.ofRat ((u + v : Int) : Rat) + z * evalZPolyComplex (zPolyAddRaw us vs) z =
        (CComplex.ofRat (u : Rat) + z * evalZPolyComplex us z) +
        (CComplex.ofRat (v : Rat) + z * evalZPolyComplex vs z)
      rw [ih vs, Rat.intCast_add, CComplex.ofRat_add_grind, cc_mul_add]; ac_rfl

public theorem evalZPolyComplex_map_scale (c : Int) (p : FmpzPoly) (z : CComplex) :
    evalZPolyComplex (p.map fun x => c * x) z =
      CComplex.ofRat (c : Rat) * evalZPolyComplex p z := by
  induction p with
  | nil => exact (cc_mul_zero _).symm
  | cons a as ih =>
    simp only [List.map_cons]
    change CComplex.ofRat ((c * a : Int) : Rat) + z * evalZPolyComplex (as.map fun x => c * x) z =
      CComplex.ofRat (c : Rat) * (CComplex.ofRat (a : Rat) + z * evalZPolyComplex as z)
    rw [ih, Rat.intCast_mul, CComplex.ofRat_mul_grind, cc_mul_add]; congr 1; ac_rfl

public theorem evalZPolyComplex_mulRaw (a b : FmpzPoly) (z : CComplex) :
    evalZPolyComplex (zPolyMulRaw a b) z = evalZPolyComplex a z * evalZPolyComplex b z := by
  induction a with
  | nil => exact (cc_zero_mul _).symm
  | cons c cs ih =>
    simp only [zPolyMulRaw]
    rw [evalZPolyComplex_addRaw, evalZPolyComplex_map_scale]
    change CComplex.ofRat (c : Rat) * evalZPolyComplex b z +
        (0 + z * evalZPolyComplex (zPolyMulRaw cs b) z) =
      (CComplex.ofRat (c : Rat) + z * evalZPolyComplex cs z) * evalZPolyComplex b z
    rw [ih, cc_zero_add, cc_add_mul, cc_mul_assoc]

public theorem evalZPolyComplex_mul (a b : FmpzPoly) (z : CComplex) :
    evalZPolyComplex (zPolyMul a b) z = evalZPolyComplex a z * evalZPolyComplex b z := by
  unfold zPolyMul; rw [evalZPolyComplex_normalise, evalZPolyComplex_mulRaw]

/-- **Squarefree & Factor Selection Soundness (`qqbar_simplify_factor_sound`):**
if `P = F * G`, `P(z) = 0`, `z ∈ box`, and `0 ∉ acbEvalPoly G box`, then `F(z) = 0`. -/
public theorem qqbar_simplify_factor_sound {P F G : FmpzPoly} {box : AcbVal} {z : CComplex}
    (hfac : zPolyNormalise P = zPolyMul F G)
    (hpz : evalZPolyComplex P z = (0, 0))
    (hz : box.contains z)
    (hG : ¬ (acbEvalPoly G box).contains (0, 0)) :
    evalZPolyComplex F z = (0, 0) := by
  have h0 : evalZPolyComplex F z * evalZPolyComplex G z = (0, 0) := by
    rw [← evalZPolyComplex_mul, ← hfac, evalZPolyComplex_normalise, hpz]
  have hGnz : evalZPolyComplex G z ≠ (0, 0) := fun h =>
    hG (h ▸ acbEvalPoly_contains G hz)
  rcases CComplex.cMul_eq_zero_iff.mp h0 with hF | hG0
  · exact hF
  · exact absurd hG0 hGnz

/-- **Equality Corollary (`qqbar_equal_of_common_poly_hull`):**
two roots of `g` enclosed in boxes inside `hull` where `0 ∉ g'(hull)` must be equal. -/
public theorem qqbar_equal_of_common_poly_hull {g : FmpzPoly} {bx by_ hull : AcbVal}
    {zx zy : CComplex}
    (hgx : evalZPolyComplex g zx = (0, 0)) (hgy : evalZPolyComplex g zy = (0, 0))
    (hx : bx.contains zx) (hy : by_.contains zy)
    (hsubx : acbSubBox bx hull) (hsuby : acbSubBox by_ hull)
    (hderiv : ¬ (acbEvalPolyDeriv g hull).contains (0, 0)) :
    zx = zy :=
  qqbar_unique_root_of_deriv_nonzero hderiv zx zy (hsubx zx hx) (hsuby zy hy) hgx hgy

/-- **Full `qqbar_equal` Soundness Corollary (`qqbar_equal_of_gcd_hull`):**
matches `Src/Qqbar.lean`'s exact `qqbar_equal` certificate (`Px = g * qx`, `Py = g * qy`,
`0 ∉ qx(bx)`, `0 ∉ qy(by)`, `hull ⊇ bx ∪ by`, `0 ∉ g'(hull)`). -/
public theorem qqbar_equal_of_gcd_hull {Px Py g qx qy : FmpzPoly}
    {bx by_ hull : AcbVal} {zx zy : CComplex}
    (hPx : zPolyNormalise Px = zPolyMul g qx) (hPy : zPolyNormalise Py = zPolyMul g qy)
    (hrootx : evalZPolyComplex Px zx = (0, 0)) (hrooty : evalZPolyComplex Py zy = (0, 0))
    (hx : bx.contains zx) (hy : by_.contains zy)
    (hqx : ¬ (acbEvalPoly qx bx).contains (0, 0))
    (hqy : ¬ (acbEvalPoly qy by_).contains (0, 0))
    (hsubx : acbSubBox bx hull) (hsuby : acbSubBox by_ hull)
    (hderiv : ¬ (acbEvalPolyDeriv g hull).contains (0, 0)) :
    zx = zy := by
  have hgx := qqbar_simplify_factor_sound hPx hrootx hx hqx
  have hgy := qqbar_simplify_factor_sound hPy hrooty hy hqy
  exact qqbar_equal_of_common_poly_hull hgx hgy hx hy hsubx hsuby hderiv

/-- Negated-argument polynomial `P(-x)` (flips signs of odd-index coefficients). -/
@[expose] public def zPolyNegArgAux (odd : Bool) : FmpzPoly → FmpzPoly
  | [] => []
  | c :: cs => (if odd then -c else c) :: zPolyNegArgAux (!odd) cs

@[expose] public def zPolyNegArg (P : FmpzPoly) : FmpzPoly := zPolyNegArgAux false P

private theorem evalZPolyComplex_negArgAux (P : FmpzPoly) (z : CComplex) :
    evalZPolyComplex (zPolyNegArgAux false P) (-z) = evalZPolyComplex P z ∧
    evalZPolyComplex (zPolyNegArgAux true P) (-z) = -evalZPolyComplex P z := by
  induction P with
  | nil =>
    simp only [zPolyNegArgAux]
    exact ⟨rfl, cc_neg_zero.symm⟩
  | cons c cs ih =>
    simp only [zPolyNegArgAux, Bool.false_eq_true, ↓reduceIte, Bool.not_false, Bool.not_true]
    constructor
    · change CComplex.ofRat (c : Rat) + (-z) * evalZPolyComplex (zPolyNegArgAux true cs) (-z) =
        CComplex.ofRat (c : Rat) + z * evalZPolyComplex cs z
      rw [ih.2, cc_neg_mul, cc_mul_neg, cc_neg_neg]
    · change CComplex.ofRat ((-c : Int) : Rat) +
          (-z) * evalZPolyComplex (zPolyNegArgAux false cs) (-z) =
        -(CComplex.ofRat (c : Rat) + z * evalZPolyComplex cs z)
      rw [ih.1, Rat.intCast_neg, CComplex.ofRat_neg, cc_neg_mul, cc_neg_add]; rfl

/-- **Negation Soundness (`qqbar_neg_poly`):** `P(z) = 0 → P(-x)` vanishes at `-z`. -/
public theorem qqbar_neg_poly {P : FmpzPoly} {z : CComplex}
    (hpz : evalZPolyComplex P z = (0, 0)) :
    evalZPolyComplex (zPolyNegArg P) (-z) = (0, 0) := by
  unfold zPolyNegArg; rw [(evalZPolyComplex_negArgAux P z).1, hpz]

public theorem CComplex.cConj_add (a b : CComplex) :
    CComplex.cConj (a + b) = CComplex.cConj a + CComplex.cConj b := by
  apply Prod.ext
  · change a.1 + b.1 = a.1 + b.1; rfl
  · change -(a.2 + b.2) = -a.2 + -b.2; exact CReal.neg_add a.2 b.2

public theorem CComplex.cConj_mul (a b : CComplex) :
    CComplex.cConj (a * b) = CComplex.cConj a * CComplex.cConj b := by
  apply Prod.ext
  · change a.1 * b.1 - a.2 * b.2 = a.1 * b.1 - (-a.2) * (-b.2)
    rw [CReal.neg_mul, CReal.mul_neg, CReal.neg_neg]
  · change -(a.1 * b.2 + a.2 * b.1) = a.1 * (-b.2) + (-a.2) * b.1
    rw [CReal.neg_add, CReal.mul_neg, CReal.neg_mul]

public theorem evalZPolyComplex_conj (P : FmpzPoly) (z : CComplex) :
    evalZPolyComplex P (CComplex.cConj z) = CComplex.cConj (evalZPolyComplex P z) := by
  induction P with
  | nil => exact Prod.ext rfl CReal.neg_zero.symm
  | cons c cs ih =>
    change CComplex.ofRat (c : Rat) + CComplex.cConj z * evalZPolyComplex cs (CComplex.cConj z) =
      CComplex.cConj (CComplex.ofRat (c : Rat) + z * evalZPolyComplex cs z)
    rw [ih, CComplex.cConj_add, CComplex.cConj_mul]
    have hcr : CComplex.cConj (CComplex.ofRat (c : Rat)) = CComplex.ofRat (c : Rat) :=
      Prod.ext rfl CReal.neg_zero
    rw [hcr]

/-- **Conjugation Soundness (`qqbar_conj_poly`):** real-coeff `P(z) = 0 → P(conj z) = 0`. -/
public theorem qqbar_conj_poly {P : FmpzPoly} {z : CComplex}
    (hpz : evalZPolyComplex P z = (0, 0)) :
    evalZPolyComplex P (CComplex.cConj z) = (0, 0) := by
  rw [evalZPolyComplex_conj, hpz]; exact Prod.ext rfl CReal.neg_zero

/-- Reciprocal polynomial `x^d P(1/x)` = reversed coefficient list. -/
@[expose] public def zPolyRecip (P : FmpzPoly) : FmpzPoly := P.reverse

private theorem evalZPolyComplex_append (a b : FmpzPoly) (z : CComplex) :
    evalZPolyComplex (a ++ b) z = evalZPolyComplex a z + z ^ a.length * evalZPolyComplex b z := by
  induction a with
  | nil => simp only [List.nil_append, List.length_nil]; change _ = 0 + 1 * _
           rw [cc_one_mul, cc_zero_add]
  | cons c cs ih =>
    simp only [List.cons_append, List.length_cons]
    change CComplex.ofRat (c : Rat) + z * evalZPolyComplex (cs ++ b) z =
      (CComplex.ofRat (c : Rat) + z * evalZPolyComplex cs z) +
      (z * z ^ cs.length) * evalZPolyComplex b z
    rw [ih, cc_mul_add, cc_add_assoc, cc_mul_assoc]

public theorem evalZPolyComplex_recip (P : FmpzPoly) {z : CComplex} (hz : z ≠ 0) :
    P ≠ [] → evalZPolyComplex (zPolyRecip P) z⁻¹ * z ^ (P.length - 1) =
      evalZPolyComplex P z := by
  induction P with
  | nil => intro h; exact absurd rfl h
  | cons c cs ih =>
    intro _
    cases cs with
    | nil =>
      simp only [zPolyRecip, List.reverse_cons, List.reverse_nil, List.nil_append,
        List.length_singleton, Nat.sub_self]
      change (CComplex.ofRat (c : Rat) + z⁻¹ * 0) * 1 = CComplex.ofRat (c : Rat) + z * 0
      rw [cc_mul_zero, cc_mul_zero, cc_add_zero, cc_mul_one]
    | cons d ds =>
      unfold zPolyRecip at ih ⊢
      rw [List.reverse_cons, evalZPolyComplex_append, List.length_reverse]
      simp only [List.length_cons, Nat.add_sub_cancel] at ih ⊢
      have hih := ih (by simp)
      have hinvz : z⁻¹ * z = 1 := CComplex.cInv_cMul_cancel hz
      have hpow : z⁻¹ ^ (ds.length + 1) * z ^ (ds.length + 1) = 1 := by
        clear hih ih
        induction (ds.length + 1) with
        | zero => exact cc_mul_one 1
        | succ t iht =>
          change (z⁻¹ * z⁻¹ ^ t) * (z * z ^ t) = 1
          rw [show (z⁻¹ * z⁻¹ ^ t) * (z * z ^ t) = (z⁻¹ * z) * (z⁻¹ ^ t * z ^ t) by ac_rfl,
            hinvz, iht, cc_mul_one]
      have hmul : evalZPolyComplex (d :: ds).reverse z⁻¹ * z ^ (ds.length + 1) =
          z * evalZPolyComplex (d :: ds) z := by
        change _ * (z * z ^ ds.length) = _
        rw [show evalZPolyComplex (d :: ds).reverse z⁻¹ * (z * z ^ ds.length) =
          z * (evalZPolyComplex (d :: ds).reverse z⁻¹ * z ^ ds.length) by ac_rfl, hih]
      change (evalZPolyComplex (d :: ds).reverse z⁻¹ +
          z⁻¹ ^ (ds.length + 1) * (CComplex.ofRat (c : Rat) + z⁻¹ * 0)) * z ^ (ds.length + 1) =
        CComplex.ofRat (c : Rat) + z * evalZPolyComplex (d :: ds) z
      have hrhs : z⁻¹ ^ (ds.length + 1) * (CComplex.ofRat (c : Rat) + z⁻¹ * 0) *
          z ^ (ds.length + 1) = CComplex.ofRat (c : Rat) := by
        rw [cc_mul_zero, cc_add_zero,
          show z⁻¹ ^ (ds.length + 1) * CComplex.ofRat (c : Rat) * z ^ (ds.length + 1) =
            CComplex.ofRat (c : Rat) * (z⁻¹ ^ (ds.length + 1) * z ^ (ds.length + 1)) by ac_rfl,
          hpow, cc_mul_one]
      rw [cc_add_mul, hmul, hrhs, cc_add_comm]

/-- **Reciprocal / Inverse Soundness (`qqbar_inv_poly`):**
`P ≠ [] → z ≠ 0 → P(z) = 0 → P.reverse(z⁻¹) = 0`. -/
public theorem qqbar_inv_poly {P : FmpzPoly} {z : CComplex}
    (hP : P ≠ []) (hz : z ≠ (0, 0)) (hpz : evalZPolyComplex P z = (0, 0)) :
    evalZPolyComplex (zPolyRecip P) z⁻¹ = (0, 0) := by
  have heq := evalZPolyComplex_recip P hz hP
  rw [hpz] at heq
  have hpow_ne : z ^ (P.length - 1) ≠ 0 := by
    induction (P.length - 1) with
    | zero => exact CComplex.zero_ne_one.symm
    | succ k ih =>
      intro h0
      change z * z ^ k = 0 at h0
      rcases CComplex.cMul_eq_zero_iff.mp h0 with h1 | h2
      · exact hz h1
      · exact ih h2
  rcases CComplex.cMul_eq_zero_iff.mp heq with h1 | h2
  · exact h1
  · exact absurd h2 hpow_ne

/-- Exact inflation evaluation:
`evalZPolyComplex (zPolyInflate P 2) w = evalZPolyComplex P (w * w)`. -/
public theorem evalZPolyComplex_inflate2 (P : FmpzPoly) (w : CComplex) :
    evalZPolyComplex (zPolyInflate P 2) w = evalZPolyComplex P (w * w) := by
  change evalZPolyComplex (zPolyNormalise (zPolyInflateAux 1 (zPolyNormalise P))) w =
    evalZPolyComplex P (w * w)
  rw [evalZPolyComplex_normalise]
  rw [← evalZPolyComplex_normalise P (w * w)]
  generalize zPolyNormalise P = Q
  induction Q with
  | nil => rfl
  | cons c cs ih =>
    cases cs with
    | nil =>
      simp only [zPolyInflateAux]
      change CComplex.ofRat (c : Rat) + w * 0 = CComplex.ofRat (c : Rat) + (w * w) * 0
      rw [cc_mul_zero, cc_mul_zero]
    | cons d ds =>
      simp only [zPolyInflateAux, List.replicate, List.cons_append, List.nil_append]
      change CComplex.ofRat (c : Rat) +
          w * (CComplex.ofRat (0 : Rat) + w * evalZPolyComplex (zPolyInflateAux 1 (d :: ds)) w) =
        CComplex.ofRat (c : Rat) + (w * w) * evalZPolyComplex (d :: ds) (w * w)
      rw [ih]; change _ + w * (0 + _) = _; rw [cc_zero_add, cc_mul_assoc]

/-- Principal complex square root `cComplexSqrt` (`Spec/Arb.lean`) satisfies `(√z)^2 = z`!
(Proved in ~18 lines via `RealGrind`!) -/
public theorem cComplexSqrt_mul_self (z : CComplex) :
    cComplexSqrt z * cComplexSqrt z = z := by
  unfold cComplexSqrt
  have hnn : 0 ≤ z.1 * z.1 + z.2 * z.2 :=
    CReal.add_nonneg (CReal.sq_nonneg z.1) (CReal.sq_nonneg z.2)
  have hrnn : 0 ≤ cComplexAbs z := cSqrt_nonneg _
  have hrsq : cComplexAbs z * cComplexAbs z = z.1 * z.1 + z.2 * z.2 := cSqrt_mul_self hnn
  have hle_abs : ∀ a : CReal, a * a ≤ cComplexAbs z * cComplexAbs z → a ≤ cComplexAbs z := by
    intro a ha
    rcases CReal.le_total 0 a with h0 | h0
    · rcases CReal.le_total a (cComplexAbs z) with hle | hgt
      · exact hle
      · have h1 := CReal.mul_le_mul_of_nonneg_left hgt hrnn
        have h2 := CReal.mul_le_mul_of_nonneg_right hgt h0
        have heq : cComplexAbs z * cComplexAbs z = a * a :=
          CReal.le_antisymm (CReal.le_trans h1 h2) ha
        exact (CReal.eq_of_sq_eq h0 hrnn heq.symm) ▸ CReal.le_refl _
    · exact CReal.le_trans h0 hrnn
  have hz2sq : 0 ≤ z.2 * z.2 := CReal.sq_nonneg z.2
  have hz1le : z.1 * z.1 ≤ cComplexAbs z * cComplexAbs z := by
    have h := CReal.add_le_add_left (z.1 * z.1) hz2sq; rwa [CReal.add_zero, ← hrsq] at h
  have hp : 0 ≤ cComplexAbs z + z.1 := by
    have h := hle_abs (-z.1) (by rw [CReal.neg_mul, CReal.mul_neg, CReal.neg_neg]; exact hz1le)
    have h1 := CReal.add_le_add_right z.1 h; rwa [CReal.neg_add_cancel] at h1
  have hm : 0 ≤ cComplexAbs z - z.1 := CReal.sub_nonneg_iff.mpr (hle_abs z.1 hz1le)
  have hhalf : (0 : CReal) ≤ CReal.ofRat (1 / 2) := (CReal.ofRat_le_iff 0 (1 / 2)).mpr r_half_nn
  let u := cSqrt (CReal.ofRat (1 / 2) * (cComplexAbs z + z.1))
  let v := cSqrt (CReal.ofRat (1 / 2) * (cComplexAbs z - z.1))
  have hu2 : u * u = CReal.ofRat (1 / 2) * (cComplexAbs z + z.1) :=
    cSqrt_mul_self (CReal.mul_nonneg hhalf hp)
  have hv2 : v * v = CReal.ofRat (1 / 2) * (cComplexAbs z - z.1) :=
    cSqrt_mul_self (CReal.mul_nonneg hhalf hm)
  have huv_nn : 0 ≤ u * v + v * u :=
    CReal.add_nonneg (CReal.mul_nonneg (cSqrt_nonneg _) (cSqrt_nonneg _))
      (CReal.mul_nonneg (cSqrt_nonneg _) (cSqrt_nonneg _))
  have hre : u * u - v * v = z.1 := by
    rw [hu2, hv2, ← CReal.mul_sub, CReal.sub_eq_add_neg (cComplexAbs z + z.1),
      CReal.sub_eq_add_neg (cComplexAbs z), CReal.neg_add, CReal.neg_neg,
      show cComplexAbs z + z.1 + (-cComplexAbs z + z.1) =
        (z.1 + z.1) + (cComplexAbs z + -cComplexAbs z) by ac_rfl,
      CReal.add_neg_cancel, CReal.add_zero, CReal.mul_add, ← CReal.add_mul,
      ← CReal.ofRat_add, r_half_add_half, CReal.ofRat_one, CReal.one_mul]
  have huv_sq : (u * v + v * u) * (u * v + v * u) = z.2 * z.2 := by
    have h4 : (CReal.ofRat 2 * CReal.ofRat 2) *
        (CReal.ofRat (1 / 2) * CReal.ofRat (1 / 2)) = 1 := by
      have h22 : (2 : Rat) * 2 = 4 := by
        change ((2 : Nat) : Rat) * ((2 : Nat) : Rat) = ((4 : Nat) : Rat); rw [← Rat.natCast_mul]
      rw [← CReal.ofRat_mul, ← CReal.ofRat_mul, r_half_mul_half, ← CReal.ofRat_mul,
        show ((2 : Rat) * 2) * (1 / 4) = 1 by
          rw [Rat.div_def, Rat.one_mul, h22, Rat.mul_inv_cancel (4 : Rat) (by decide)],
        CReal.ofRat_one]
    have h2 : (u * v + v * u) * (u * v + v * u) =
        (CReal.ofRat 2 * CReal.ofRat 2) * ((u * u) * (v * v)) := by
      have h2x : ∀ t : CReal, CReal.ofRat 2 * t = t + t := fun t => by
        rw [show (2 : Rat) = 1 + 1 by
          change ((2 : Nat) : Rat) = ((1 : Nat) : Rat) + ((1 : Nat) : Rat)
          rw [← Rat.natCast_add], CReal.ofRat_add, CReal.ofRat_one, CReal.add_mul, CReal.one_mul]
      rw [CReal.mul_comm v u, ← h2x (u * v)]
      rw [show (CReal.ofRat 2 * (u * v)) * (CReal.ofRat 2 * (u * v)) =
        (CReal.ofRat 2 * CReal.ofRat 2) * ((u * u) * (v * v)) by ac_rfl]
    rw [h2, hu2, hv2, show (CReal.ofRat 2 * CReal.ofRat 2) *
        ((CReal.ofRat (1 / 2) * (cComplexAbs z + z.1)) *
          (CReal.ofRat (1 / 2) * (cComplexAbs z - z.1))) =
        ((CReal.ofRat 2 * CReal.ofRat 2) * (CReal.ofRat (1 / 2) * CReal.ofRat (1 / 2))) *
        ((cComplexAbs z + z.1) * (cComplexAbs z - z.1)) by ac_rfl,
      h4, CReal.one_mul, CReal.add_mul, CReal.mul_sub, CReal.mul_sub,
      CReal.mul_comm z.1 (cComplexAbs z), CReal.sub_eq_add_neg, CReal.sub_eq_add_neg,
      show cComplexAbs z * cComplexAbs z + -(cComplexAbs z * z.1) +
        (cComplexAbs z * z.1 + -(z.1 * z.1)) =
        cComplexAbs z * cComplexAbs z + -(z.1 * z.1) +
        (-(cComplexAbs z * z.1) + cComplexAbs z * z.1) by ac_rfl,
      CReal.neg_add_cancel, CReal.add_zero, hrsq,
      show z.1 * z.1 + z.2 * z.2 + -(z.1 * z.1) =
        z.2 * z.2 + (z.1 * z.1 + -(z.1 * z.1)) by ac_rfl,
      CReal.add_neg_cancel, CReal.add_zero]
  dsimp only [u, v] at hre huv_sq huv_nn ⊢
  by_cases hz2 : 0 ≤ z.2
  · simp only [hz2, ↓reduceIte]
    apply Prod.ext
    · exact hre
    · exact CReal.eq_of_sq_eq huv_nn hz2 huv_sq
  · simp only [hz2, ↓reduceIte]
    have hnz2 : 0 ≤ -z.2 := cr_neg_nonneg ((CReal.le_total 0 z.2).resolve_left hz2)
    apply Prod.ext
    · change u * u - (-v) * (-v) = z.1
      rw [CReal.neg_mul, CReal.mul_neg, CReal.neg_neg]; exact hre
    · change u * (-v) + (-v) * u = z.2
      have heq : u * v + v * u = -z.2 := CReal.eq_of_sq_eq huv_nn hnz2
        (by rw [CReal.neg_mul, CReal.mul_neg, CReal.neg_neg]; exact huv_sq)
      rw [CReal.mul_neg, CReal.neg_mul, ← CReal.neg_add, heq, CReal.neg_neg]

/-- **Square-Root Soundness (`qqbar_sqrt_poly`):** `P(z) = 0 → P(x^2)` vanishes at `√z`. -/
public theorem qqbar_sqrt_poly {P : FmpzPoly} {z : CComplex}
    (hpz : evalZPolyComplex P z = (0, 0)) :
    evalZPolyComplex (zPolyInflate P 2) (cComplexSqrt z) = (0, 0) := by
  rw [evalZPolyComplex_inflate2, cComplexSqrt_mul_self, hpz]

/-- Canonical linear integer polynomial `q.den * x - q.num` for `q : Rat`. -/
@[expose] public def zPolyOfRat (q : Rat) : FmpzPoly := [-q.num, (q.den : Int)]

/-- **Rational Polynomial Soundness (`qqbar_rat_poly`):**
`q.den * x - q.num` has unique root `q`. -/
public theorem qqbar_rat_poly (q : Rat) :
    evalZPolyComplex (zPolyOfRat q) (CComplex.ofRat q) = (0, 0) ∧
    ∀ w : CComplex, evalZPolyComplex (zPolyOfRat q) w = (0, 0) → w = CComplex.ofRat q := by
  have hd_ne : (q.den : Rat) ≠ 0 := Rat.ne_of_gt (Rat.natCast_pos.mpr q.den_pos)
  have hq : q * (q.den : Rat) = (q.num : Rat) := by
    conv => lhs; arg 1; rw [← Rat.mkRat_self q, Rat.mkRat_eq_div]
    exact Rat.div_mul_cancel hd_ne
  have hqC : CComplex.ofRat q * ((q.den : Int) : CComplex) = (q.num : CComplex) := by
    change CComplex.ofRat q * CComplex.ofRat ((q.den : Int) : Rat) = CComplex.ofRat (q.num : Rat)
    rw [Rat.intCast_natCast, ← CComplex.ofRat_mul_grind, hq]
  have hdC_ne : ((q.den : Int) : CComplex) ≠ 0 := by
    intro h0
    have h1 := congrArg Prod.fst h0
    change CReal.ofRat ((q.den : Int) : Rat) = CReal.ofRat 0 at h1
    rw [Rat.intCast_natCast, CReal.ofRat_inj] at h1
    exact hd_ne h1
  constructor
  · change CComplex.ofRat ((-q.num : Int) : Rat) +
      CComplex.ofRat q * (CComplex.ofRat ((q.den : Int) : Rat) + CComplex.ofRat q * 0) = 0
    rw [cc_mul_zero, cc_add_zero, Rat.intCast_neg, CComplex.ofRat_neg]
    change -(q.num : CComplex) + CComplex.ofRat q * ((q.den : Int) : CComplex) = 0
    rw [hqC, cc_neg_add_cancel]
  · intro w hw
    change CComplex.ofRat ((-q.num : Int) : Rat) +
      w * (CComplex.ofRat ((q.den : Int) : Rat) + w * 0) = 0 at hw
    rw [cc_mul_zero, cc_add_zero, Rat.intCast_neg, CComplex.ofRat_neg] at hw
    change -(q.num : CComplex) + w * ((q.den : Int) : CComplex) = 0 at hw
    have hmul : ((q.den : Int) : CComplex) * (w - CComplex.ofRat q) = 0 := by
      rw [cc_mul_sub, cc_mul_comm _ w, cc_mul_comm _ (CComplex.ofRat q), hqC,
        cc_sub_eq_add_neg, cc_add_comm]; exact hw
    rcases CComplex.cMul_eq_zero_iff.mp hmul with h0 | h0
    · exact absurd h0 hdC_ne
    · exact cc_sub_eq_zero h0

/-- Evaluation of `x^q - 1` (`zPolyXnMinusOne q`) at `z : CComplex`. -/
public theorem evalZPolyComplex_xnMinusOne {q : Nat} (hq : 1 ≤ q) (z : CComplex) :
    evalZPolyComplex (zPolyXnMinusOne q) z = z ^ q - 1 := by
  cases q with
  | zero => exact absurd hq (by decide)
  | succ k =>
    simp only [zPolyXnMinusOne]
    have hrep : ∀ n : Nat, evalZPolyComplex (List.replicate n 0 ++ [1]) z = z ^ n := by
      intro n
      induction n with
      | zero => change (1 : CComplex) + z * 0 = 1; rw [cc_mul_zero, cc_add_zero]
      | succ j ih =>
        simp only [List.replicate_succ, List.cons_append]
        change (0 : CComplex) + z * evalZPolyComplex (List.replicate j 0 ++ [1]) z = z * z ^ j
        rw [ih, cc_zero_add]
    change CComplex.ofRat ((-1 : Int) : Rat) +
        z * evalZPolyComplex (List.replicate k 0 ++ [1]) z = z * z ^ k - 1
    rw [hrep k, Rat.intCast_neg, Rat.intCast_one, CComplex.ofRat_neg]
    change -(1 : CComplex) + z * z ^ k = z * z ^ k - 1
    rw [cc_sub_eq_add_neg, cc_add_comm]

/-- Primitive `q`-th root of unity predicate in `CComplex`: `q ≥ 1`, `z^q = 1`, and `z^d ≠ 1`
for all `1 ≤ d < q`. -/
@[expose] public def IsPrimitiveRootOfUnity (q : Nat) (z : CComplex) : Prop :=
  1 ≤ q ∧ z ^ q = 1 ∧ ∀ d : Nat, 1 ≤ d → d < q → z ^ d ≠ 1

private theorem evalZPolyComplex_divisorProdAux (phi : Nat → FmpzPoly) (n k : Nat) (z : CComplex) :
    (∀ d, 1 ≤ d → d ≤ k → n % d = 0 → evalZPolyComplex (phi d) z ≠ 0) →
    evalZPolyComplex (zPolyDivisorProdAux phi n k) z ≠ 0 := by
  induction k with
  | zero =>
    intro _
    simp only [zPolyDivisorProdAux, zPolyOne]
    have : evalZPolyComplex [1] z = 1 := by
      change (1 : CComplex) + z * 0 = 1; rw [cc_mul_zero, cc_add_zero]
    rw [this]; exact CComplex.zero_ne_one.symm
  | succ j ih =>
    intro hall
    simp only [zPolyDivisorProdAux]
    split
    · rename_i hdvd
      rw [evalZPolyComplex_mul]
      intro h0
      rcases CComplex.cMul_eq_zero_iff.mp h0 with h1 | h2
      · exact hall (j + 1) (Nat.succ_pos j) (Nat.le_refl _) hdvd h1
      · exact ih (fun d h1 h2 h3 => hall d h1 (Nat.le_succ_of_le h2) h3) h2
    · exact ih (fun d h1 h2 h3 => hall d h1 (Nat.le_succ_of_le h2) h3)

private theorem evalZPolyComplex_divisorProd_dvd_ne_zero (phi : Nat → FmpzPoly) {n d : Nat}
    (hd1 : 1 ≤ d) (hdn : d ≤ n) (hdvd : n % d = 0) (z : CComplex)
    (hprod : evalZPolyComplex (zPolyDivisorProdAux phi n n) z ≠ 0) :
    evalZPolyComplex (phi d) z ≠ 0 := by
  suffices ∀ k : Nat, d ≤ k →
      evalZPolyComplex (zPolyDivisorProdAux phi n k) z ≠ 0 →
      evalZPolyComplex (phi d) z ≠ 0 from this n hdn hprod
  intro k
  induction k with
  | zero => intro h; exact absurd (Nat.le_trans hd1 h) (by decide)
  | succ j ih =>
    intro hdk hne
    simp only [zPolyDivisorProdAux] at hne
    by_cases heq : d = j + 1
    · subst heq
      simp only [hdvd, ↓reduceIte] at hne
      rw [evalZPolyComplex_mul] at hne
      intro h0; rw [h0] at hne; exact hne (cc_zero_mul _)
    · have hdj : d ≤ j := Nat.le_of_lt_succ (Nat.lt_of_le_of_ne hdk heq)
      split at hne
      · rw [evalZPolyComplex_mul] at hne
        exact ih hdj (fun h0 => hne (by rw [h0]; exact cc_mul_zero _))
      · exact ih hdj hne

/-- **Cyclotomic Root-of-Unity Soundness (`qqbar_cyclotomic_root_of_primitive`):**
every primitive `q`-th root of unity `z ∈ ℂ` is a root of the `q`-th cyclotomic polynomial `Φ_q`. -/
public theorem qqbar_cyclotomic_root_of_primitive {q : Nat} {phi_q : FmpzPoly} {z : CComplex}
    (hcyc : IsCyclotomic q phi_q) (hprim : IsPrimitiveRootOfUnity q z) :
    evalZPolyComplex phi_q z = (0, 0) := by
  obtain ⟨phi, hfam, rfl⟩ := hcyc
  obtain ⟨hq1, hzq, hlt⟩ := hprim
  have hprod0 : evalZPolyComplex (zPolyDivisorProd phi q) z = 0 := by
    rw [hfam.2.2 q hq1, evalZPolyComplex_xnMinusOne hq1, hzq, cc_sub_self]
  cases q with
  | zero => exact absurd hq1 (by decide)
  | succ m =>
    unfold zPolyDivisorProd zPolyDivisorProdAux at hprod0
    have hself : (m + 1) % (m + 1) = 0 := Nat.mod_self _
    simp only [hself, ↓reduceIte] at hprod0
    rw [evalZPolyComplex_mul] at hprod0
    have hrest_ne : evalZPolyComplex (zPolyDivisorProdAux phi (m + 1) m) z ≠ 0 := by
      apply evalZPolyComplex_divisorProdAux
      intro d hd1 hdm _
      have hd_ne : evalZPolyComplex (zPolyDivisorProd phi d) z ≠ 0 := by
        rw [hfam.2.2 d hd1, evalZPolyComplex_xnMinusOne hd1]
        intro h0; exact hlt d hd1 (Nat.lt_succ_of_le hdm) (cc_sub_eq_zero h0)
      exact evalZPolyComplex_divisorProd_dvd_ne_zero phi hd1 (Nat.le_refl d)
        (Nat.mod_self d) z hd_ne
    rcases CComplex.cMul_eq_zero_iff.mp hprod0 with h1 | h2
    · exact h1
    · exact absurd h2 hrest_ne

/-- Factorization form of root-of-unity soundness: `x^q - 1 = Φ_q * Q`, `z^q = 1`, `Q(z) ≠ 0`
implies `Φ_q(z) = 0`. -/
public theorem qqbar_cyclotomic_factor_sound {q : Nat} {phi_q Q : FmpzPoly} {z : CComplex}
    (hq : 1 ≤ q) (hfac : zPolyNormalise (zPolyXnMinusOne q) = zPolyMul phi_q Q)
    (hzq : z ^ q = 1) (hQ : evalZPolyComplex Q z ≠ (0, 0)) :
    evalZPolyComplex phi_q z = (0, 0) := by
  have h0 : evalZPolyComplex phi_q z * evalZPolyComplex Q z = (0, 0) := by
    rw [← evalZPolyComplex_mul, ← hfac, evalZPolyComplex_normalise,
      evalZPolyComplex_xnMinusOne hq, hzq]
    exact cc_sub_self 1
  rcases CComplex.cMul_eq_zero_iff.mp h0 with h1 | h2
  · exact h1
  · exact absurd h2 hQ


/-! ## 4. `#assert_std3` Verification Guards -/

#assert_std3 qqbar_ne_of_disjoint
#assert_std3 evalZPolyComplex_sub_eq_mul_divDiff
#assert_std3 acbEvalPolyDeriv_contains_divDiff
#assert_std3 qqbar_unique_root_of_deriv_nonzero
#assert_std3 any_deriv_encl_contains_divDiff
#assert_std3 qqbar_unique_root_of_any_deriv_encl
#assert_std3 qqbar_equal_of_common_poly_hull
#assert_std3 qqbar_equal_of_gcd_hull
#assert_std3 qqbar_neg_poly
#assert_std3 qqbar_conj_poly
#assert_std3 qqbar_inv_poly
#assert_std3 qqbar_sqrt_poly
#assert_std3 qqbar_rat_poly
#assert_std3 qqbar_simplify_factor_sound
#assert_std3 qqbar_cyclotomic_root_of_primitive
#assert_std3 qqbar_cyclotomic_factor_sound

end LeanQbe.T.Examples.Flint.Proofs
