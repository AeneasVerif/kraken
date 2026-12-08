/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Init.Grind.Ring.Field
public import Init.Grind.Ordered.Ring
public import Init.Grind.Ordered.Field
public import Init.Grind.Ordered.Rat
public import Init.GrindInstances.Ring.Rat
public import Init.Data.Rat.Basic
import Init.Data.Rat.Lemmas
import Init.Omega

/-!
# Abstract Ordered Real Field with Floor & `Rat` Instance (`SmtLib2/RealField.lean`)

Pure L0 specification of the `Real` sort domain for SMT-LIB 2.6 (`Reals` and
`Reals_Ints`), following Ruling 5 of `final_cpc_phased_plan_fable.md`:

- `RealField R` extends Lean core's `Lean.Grind.Field R`, `Std.IsLinearOrder R`,
  `Std.LawfulOrderLT R`, and `Lean.Grind.OrderedRing R` (which automatically
  provides characteristic `0` via `Lean.Grind.IsCharP R 0`), adding a floor
  operation `floor : R → Int` with its two SMT-LIB 2.6 `to_int` axioms:
  `ofInt (floor x) ≤ x` and `x < ofInt (floor x + 1)`.
- `Unsat` quantifies universally over every `(R : Type)` with `[RealField R]`,
  so theorems hold for the true mathematical reals `ℝ` as well as `Rat` without
  conflating `Real` with `ℚ` (closing `smtlib-cpc` defect #2).
- Shipped concrete instance: `Rat` (`instRealFieldRat`), together with the
  canonical rational embedding `RealField.ofRat : Rat → R` and its full
  ordered-field homomorphism + floor theorems.
- Zero LeanQbe compiler imports; zero Mathlib dependency.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Cpc.SmtLib2

open Lean.Grind

/-- Abstract carrier of the SMT-LIB 2.6 `Real` sort: a linearly ordered field
(automatically of characteristic `0`) equipped with a floor operator (`to_int`)
satisfying the two SMT-LIB 2.6 `Reals_Ints` floor axioms. -/
public class RealField (R : Type) extends
    Lean.Grind.Field R,
    LE R,
    LT R,
    Std.LawfulOrderLT R,
    Std.IsLinearOrder R,
    Lean.Grind.OrderedRing R where
  /-- Floor function corresponding to SMT-LIB 2.6 `to_int`. -/
  floor : R → Int
  /-- Lower bound: `(floor x : R) ≤ x`. -/
  floor_le : ∀ x : R, @IntCast.intCast R Lean.Grind.Ring.intCast (floor x) ≤ x
  /-- Upper bound: `x < ((floor x + 1 : Int) : R)`. -/
  lt_floor_add_one : ∀ x : R, x < @IntCast.intCast R Lean.Grind.Ring.intCast (floor x + 1)

namespace RealField

/-- Canonical embedding of `Nat` into any `RealField R`. -/
@[expose] public def fromNat {R : Type} [RealField R] (n : Nat) : R :=
  @NatCast.natCast R Lean.Grind.Semiring.natCast n

/-- Canonical embedding of `Int` into any `RealField R` (SMT-LIB 2.6 `to_real`). -/
@[expose] public def ofInt {R : Type} [RealField R] (n : Int) : R :=
  @IntCast.intCast R Lean.Grind.Ring.intCast n

/-- Canonical embedding of a rational numeral `Rat` into any `RealField R`. -/
@[expose] public def ofRat {R : Type} [RealField R] (q : Rat) : R :=
  RealField.ofInt q.num / RealField.fromNat q.den

/-- SMT-LIB 2.6 `is_int` predicate on an abstract `RealField R`. -/
@[expose] public def isInt {R : Type} [RealField R] (x : R) : Prop :=
  RealField.ofInt (RealField.floor x) = x

section Generic

variable {R : Type} [RealField R]

attribute [local instance] Semiring.natCast Ring.intCast

/-- Every `RealField R` has characteristic `0`. -/
public theorem isCharZero : IsCharP R 0 := inferInstance

/-! ### `fromNat` and `ofInt` homomorphism & order-embedding laws -/

public theorem fromNat_zero : fromNat (R := R) 0 = 0 :=
  Semiring.natCast_zero

public theorem fromNat_one : fromNat (R := R) 1 = 1 :=
  Semiring.natCast_one

public theorem fromNat_succ (n : Nat) : fromNat (R := R) (n + 1) = fromNat n + 1 :=
  Semiring.natCast_succ n

public theorem fromNat_add (a b : Nat) : fromNat (R := R) (a + b) = fromNat a + fromNat b :=
  Semiring.natCast_add a b

public theorem fromNat_mul (a b : Nat) : fromNat (R := R) (a * b) = fromNat a * fromNat b :=
  Semiring.natCast_mul a b

public theorem fromNat_nonneg (n : Nat) : (0 : R) ≤ fromNat n :=
  OrderedRing.natCast_nonneg

public theorem fromNat_pos {n : Nat} (h : 0 < n) : (0 : R) < fromNat n :=
  OrderedRing.pos_natCast_of_pos n h

public theorem fromNat_ne_zero {n : Nat} (h : n ≠ 0) : fromNat (R := R) n ≠ 0 :=
  Field.natCast_ne_zero h

public theorem fromNat_le_iff {a b : Nat} : fromNat (R := R) a ≤ fromNat b ↔ a ≤ b :=
  ⟨OrderedRing.le_of_natCast_le_natCast a b, OrderedRing.natCast_le_natCast_of_le a b⟩

public theorem fromNat_lt_iff {a b : Nat} : fromNat (R := R) a < fromNat b ↔ a < b :=
  ⟨OrderedRing.lt_of_natCast_lt_natCast a b, OrderedRing.natCast_lt_natCast_of_lt a b⟩

public theorem fromNat_inj {a b : Nat} : fromNat (R := R) a = fromNat b ↔ a = b := by
  constructor
  · intro h
    have h1 : a ≤ b := fromNat_le_iff (R := R).mp (h ▸ Std.le_refl _)
    have h2 : b ≤ a := fromNat_le_iff (R := R).mp (h.symm ▸ Std.le_refl _)
    omega
  · intro h; subst h; rfl

public theorem ofInt_zero : ofInt (R := R) 0 = 0 :=
  Ring.intCast_zero

public theorem ofInt_one : ofInt (R := R) 1 = 1 :=
  Ring.intCast_one

public theorem ofInt_natCast (n : Nat) : ofInt (R := R) (n : Int) = fromNat n :=
  Ring.intCast_natCast n

public theorem ofInt_neg (n : Int) : ofInt (R := R) (-n) = -ofInt n :=
  Ring.intCast_neg n

public theorem ofInt_add (a b : Int) : ofInt (R := R) (a + b) = ofInt a + ofInt b :=
  Ring.intCast_add a b

public theorem ofInt_sub (a b : Int) : ofInt (R := R) (a - b) = ofInt a - ofInt b :=
  Ring.intCast_sub a b

public theorem ofInt_mul (a b : Int) : ofInt (R := R) (a * b) = ofInt a * ofInt b :=
  Ring.intCast_mul a b

public theorem ofInt_le_iff {a b : Int} : ofInt (R := R) a ≤ ofInt b ↔ a ≤ b := by
  constructor
  · exact OrderedRing.le_of_intCast_le_intCast a b
  · intro h
    have hsub : 0 ≤ b - a := by omega
    have h0 := OrderedRing.nonneg_intCast_of_nonneg (R := R) (b - a) hsub
    rw [Ring.intCast_sub] at h0
    exact OrderedAdd.sub_nonneg_iff.mp h0

public theorem ofInt_lt_iff {a b : Int} : ofInt (R := R) a < ofInt b ↔ a < b := by
  constructor
  · exact OrderedRing.lt_of_intCast_lt_intCast a b
  · intro h
    have hsub : 0 < b - a := by omega
    have h0 := OrderedRing.pos_intCast_of_pos (R := R) (b - a) hsub
    rw [Ring.intCast_sub] at h0
    exact OrderedAdd.sub_pos_iff.mp h0

public theorem ofInt_inj {a b : Int} : ofInt (R := R) a = ofInt b ↔ a = b := by
  constructor
  · intro h
    have h1 : a ≤ b := ofInt_le_iff (R := R).mp (h ▸ Std.le_refl _)
    have h2 : b ≤ a := ofInt_le_iff (R := R).mp (h.symm ▸ Std.le_refl _)
    omega
  · intro h; subst h; rfl

public theorem ofInt_ne_zero_iff {a : Int} : ofInt (R := R) a ≠ 0 ↔ a ≠ 0 := by
  rw [← ofInt_zero (R := R), ne_eq, ofInt_inj]

/-! ### Floor (`to_int`) and integrality (`is_int`) laws -/

public theorem floor_le_self (x : R) : ofInt (floor x) ≤ x :=
  RealField.floor_le x

public theorem lt_floor_add_one_self (x : R) : x < ofInt (floor x + 1) :=
  RealField.lt_floor_add_one x

public theorem lt_floor_self_add_one (x : R) : x < ofInt (floor x) + 1 := by
  simpa [ofInt_add, ofInt_one] using lt_floor_add_one_self x

public theorem le_floor_iff {n : Int} {x : R} : n ≤ floor x ↔ ofInt n ≤ x := by
  constructor
  · intro h
    exact Std.le_trans (ofInt_le_iff.mpr h) (floor_le_self x)
  · intro h
    have hlt : ofInt n < ofInt (floor x + 1) := Preorder.lt_of_le_of_lt h (lt_floor_add_one_self x)
    have hlt' : n < floor x + 1 := ofInt_lt_iff.mp hlt
    omega

public theorem floor_lt_iff {x : R} {n : Int} : floor x < n ↔ x < ofInt n := by
  constructor
  · intro h
    have hle : floor x + 1 ≤ n := by omega
    exact Preorder.lt_of_lt_of_le (lt_floor_add_one_self x) (ofInt_le_iff.mpr hle)
  · intro h
    have hlt : ofInt (floor x) < ofInt n := Preorder.lt_of_le_of_lt (floor_le_self x) h
    exact ofInt_lt_iff.mp hlt

public theorem floor_mono {x y : R} (h : x ≤ y) : floor x ≤ floor y :=
  le_floor_iff.mpr (Std.le_trans (floor_le_self x) h)

public theorem floor_unique {x : R} {n : Int}
    (h1 : ofInt n ≤ x) (h2 : x < ofInt (n + 1)) : floor x = n := by
  have hge : n ≤ floor x := le_floor_iff.mpr h1
  have hlt : floor x < n + 1 := floor_lt_iff.mpr h2
  omega

public theorem floor_ofInt (n : Int) : floor (ofInt (R := R) n) = n := by
  apply floor_unique (Std.le_refl _)
  exact ofInt_lt_iff.mpr (by omega)

public theorem floor_zero : floor (0 : R) = 0 := by
  rw [← ofInt_zero (R := R), floor_ofInt]

public theorem floor_one : floor (1 : R) = 1 := by
  rw [← ofInt_one (R := R), floor_ofInt]

public theorem floor_add_ofInt (x : R) (n : Int) : floor (x + ofInt n) = floor x + n := by
  apply floor_unique
  · rw [ofInt_add]
    exact OrderedAdd.add_le_left (floor_le_self x) (ofInt n)
  · have hstep : floor x + n + 1 = (floor x + 1) + n := by omega
    rw [hstep, ofInt_add]
    exact OrderedAdd.add_lt_left (lt_floor_add_one_self x) (ofInt n)

public theorem isInt_iff_exists (x : R) : isInt x ↔ ∃ n : Int, ofInt n = x := by
  constructor
  · intro h; exact ⟨floor x, h⟩
  · rintro ⟨n, rfl⟩
    unfold isInt
    rw [floor_ofInt]

public theorem isInt_ofInt (n : Int) : isInt (ofInt (R := R) n) :=
  (isInt_iff_exists _).mpr ⟨n, rfl⟩

public theorem isInt_zero : isInt (0 : R) := by
  rw [← ofInt_zero (R := R)]; exact isInt_ofInt 0

public theorem isInt_one : isInt (1 : R) := by
  rw [← ofInt_one (R := R)]; exact isInt_ofInt 1

public theorem isInt_neg {x : R} (hx : isInt x) : isInt (-x) := by
  rcases (isInt_iff_exists x).mp hx with ⟨n, rfl⟩
  rw [← ofInt_neg]
  exact isInt_ofInt (-n)

public theorem isInt_add {x y : R} (hx : isInt x) (hy : isInt y) : isInt (x + y) := by
  rcases (isInt_iff_exists x).mp hx with ⟨m, rfl⟩
  rcases (isInt_iff_exists y).mp hy with ⟨n, rfl⟩
  rw [← ofInt_add]
  exact isInt_ofInt (m + n)

public theorem isInt_sub {x y : R} (hx : isInt x) (hy : isInt y) : isInt (x - y) := by
  rcases (isInt_iff_exists x).mp hx with ⟨m, rfl⟩
  rcases (isInt_iff_exists y).mp hy with ⟨n, rfl⟩
  rw [← ofInt_sub]
  exact isInt_ofInt (m - n)

public theorem isInt_mul {x y : R} (hx : isInt x) (hy : isInt y) : isInt (x * y) := by
  rcases (isInt_iff_exists x).mp hx with ⟨m, rfl⟩
  rcases (isInt_iff_exists y).mp hy with ⟨n, rfl⟩
  rw [← ofInt_mul]
  exact isInt_ofInt (m * n)

/-! ### Rational embedding `ofRat : Rat → R` homomorphism laws -/

public theorem ofRat_mul_den (q : Rat) : ofRat (R := R) q * fromNat q.den = ofInt q.num := by
  unfold ofRat
  exact Field.div_mul_cancel (fromNat_ne_zero q.den_nz)

private theorem div_eq_div_iff {a b c d : R} (hb : b ≠ 0) (hd : d ≠ 0) :
    a / b = c / d ↔ a * d = c * b := by
  constructor
  · intro h
    have h1 := congrArg (· * (b * d)) h
    rw [Field.div_eq_mul_inv, Field.div_eq_mul_inv] at h1
    have lhs : a * b⁻¹ * (b * d) = a * d := by
      rw [← Semiring.mul_assoc, Semiring.mul_assoc a, Field.inv_mul_cancel hb, Semiring.mul_one]
    have rhs : c * d⁻¹ * (b * d) = c * b := by
      rw [CommSemiring.mul_comm b d, ← Semiring.mul_assoc, Semiring.mul_assoc c,
          Field.inv_mul_cancel hd, Semiring.mul_one]
    rw [lhs, rhs] at h1
    exact h1
  · intro h
    have h1 := congrArg (· * (b⁻¹ * d⁻¹)) h
    have lhs : a * d * (b⁻¹ * d⁻¹) = a / b := by
      rw [CommSemiring.mul_comm b⁻¹ d⁻¹, ← Semiring.mul_assoc, Semiring.mul_assoc a,
          Field.mul_inv_cancel hd, Semiring.mul_one, ← Field.div_eq_mul_inv]
    have rhs : c * b * (b⁻¹ * d⁻¹) = c / d := by
      rw [← Semiring.mul_assoc, Semiring.mul_assoc c, Field.mul_inv_cancel hb, Semiring.mul_one,
          ← Field.div_eq_mul_inv]
    rw [lhs, rhs] at h1
    exact h1

public theorem ofRat_mkRat (n : Int) {d : Nat} (hd : d ≠ 0) :
    ofRat (R := R) (mkRat n d) = ofInt n / fromNat d := by
  generalize hq : mkRat n d = q
  rcases Rat.mkRat_num_den hd hq with ⟨m, _, hn, hdd⟩
  unfold ofRat
  rw [div_eq_div_iff (fromNat_ne_zero q.den_nz) (fromNat_ne_zero hd)]
  rw [hn, hdd, ofInt_mul, ofInt_natCast, fromNat_mul]
  rw [← Semiring.mul_assoc, Semiring.mul_assoc (ofInt q.num) (fromNat q.den) (fromNat m)]
  rw [Semiring.mul_assoc (ofInt q.num) (fromNat m) (fromNat q.den)]
  rw [CommSemiring.mul_comm (fromNat m) (fromNat q.den)]

public theorem ofRat_zero : ofRat (R := R) 0 = 0 := by
  unfold ofRat
  rw [Rat.zero_num, Rat.zero_den, ofInt_zero, fromNat_one, Field.div_eq_mul_inv, Semiring.zero_mul]

public theorem ofRat_one : ofRat (R := R) 1 = 1 := by
  unfold ofRat
  rw [Rat.one_num, Rat.one_den, ofInt_one, fromNat_one, Field.div_eq_mul_inv, Field.inv_one,
      Semiring.mul_one]

public theorem ofRat_ofInt (n : Int) : ofRat (R := R) (n : Rat) = ofInt n := by
  unfold ofRat
  rw [Rat.num_intCast, Rat.den_intCast, fromNat_one, Field.div_eq_mul_inv, Field.inv_one,
      Semiring.mul_one]

public theorem ofRat_ofNat (n : Nat) : ofRat (R := R) (n : Rat) = fromNat n := by
  unfold ofRat
  rw [Rat.num_natCast, Rat.den_natCast, ofInt_natCast, fromNat_one, Field.div_eq_mul_inv,
      Field.inv_one, Semiring.mul_one]

public theorem ofRat_neg (q : Rat) : ofRat (R := R) (-q) = -ofRat q := by
  unfold ofRat
  rw [Rat.neg_num, Rat.neg_den, ofInt_neg, Field.div_eq_mul_inv, Field.div_eq_mul_inv,
      Ring.neg_mul]

public theorem ofRat_add (p q : Rat) : ofRat (R := R) (p + q) = ofRat p + ofRat q := by
  rw [Rat.add_def', ofRat_mkRat _ (Nat.mul_ne_zero p.den_nz q.den_nz)]
  unfold ofRat
  have hp : fromNat (R := R) p.den ≠ 0 := fromNat_ne_zero p.den_nz
  have hq : fromNat (R := R) q.den ≠ 0 := fromNat_ne_zero q.den_nz
  have hpq : fromNat (R := R) (p.den * q.den) ≠ 0 :=
    fromNat_ne_zero (Nat.mul_ne_zero p.den_nz q.den_nz)
  have hmul : (ofInt (R := R) p.num / fromNat p.den + ofInt q.num / fromNat q.den) *
      fromNat (p.den * q.den) = ofInt (p.num * q.den + q.num * p.den) := by
    rw [fromNat_mul, Semiring.right_distrib]
    have t1 : ofInt (R := R) p.num / fromNat p.den * (fromNat p.den * fromNat q.den) =
        ofInt p.num * fromNat q.den := by
      rw [← Semiring.mul_assoc, Field.div_mul_cancel hp]
    have t2 : ofInt (R := R) q.num / fromNat q.den * (fromNat p.den * fromNat q.den) =
        ofInt q.num * fromNat p.den := by
      rw [CommSemiring.mul_comm (fromNat p.den) (fromNat q.den), ← Semiring.mul_assoc,
          Field.div_mul_cancel hq]
    rw [t1, t2, ofInt_add, ofInt_mul, ofInt_mul, ofInt_natCast, ofInt_natCast]
  have hgoal := congrArg (· / fromNat (R := R) (p.den * q.den)) hmul
  rw [Field.div_eq_mul_inv, Semiring.mul_assoc, Field.mul_inv_cancel hpq, Semiring.mul_one] at hgoal
  exact hgoal.symm

public theorem ofRat_sub (p q : Rat) : ofRat (R := R) (p - q) = ofRat p - ofRat q := by
  rw [Rat.sub_eq_add_neg, ofRat_add, ofRat_neg, Ring.sub_eq_add_neg]

public theorem ofRat_mul (p q : Rat) : ofRat (R := R) (p * q) = ofRat p * ofRat q := by
  rw [Rat.mul_def, Rat.normalize_eq_mkRat, ofRat_mkRat _ (Nat.mul_ne_zero p.den_nz q.den_nz)]
  unfold ofRat
  rw [ofInt_mul, fromNat_mul, Field.div_eq_mul_inv, Field.div_eq_mul_inv, Field.div_eq_mul_inv,
      Field.inv_mul]
  rw [Semiring.mul_assoc (ofInt p.num), ← Semiring.mul_assoc (ofInt q.num),
      CommSemiring.mul_comm (ofInt q.num) (fromNat p.den)⁻¹, Semiring.mul_assoc,
      ← Semiring.mul_assoc]

public theorem ofRat_inv (q : Rat) : ofRat (R := R) q⁻¹ = (ofRat q)⁻¹ := by
  by_cases hq : q = 0
  · subst hq; rw [Rat.inv_zero, ofRat_zero, Field.inv_zero]
  · have hmul : ofRat (R := R) q⁻¹ * ofRat q = 1 := by
      rw [← ofRat_mul, Rat.inv_mul_cancel _ hq, ofRat_one]
    exact Field.eq_inv_of_mul_eq_one hmul

public theorem ofRat_div (p q : Rat) : ofRat (R := R) (p / q) = ofRat p / ofRat q := by
  rw [Rat.div_def, ofRat_mul, ofRat_inv, Field.div_eq_mul_inv]

public theorem ofRat_le_iff {p q : Rat} : ofRat (R := R) p ≤ ofRat q ↔ p ≤ q := by
  have hp : (0 : R) < fromNat p.den := fromNat_pos p.den_pos
  have hq : (0 : R) < fromNat q.den := fromNat_pos q.den_pos
  have hpq : (0 : R) < fromNat p.den * fromNat q.den := OrderedRing.mul_pos hp hq
  rw [← Field.IsOrdered.mul_le_mul_iff_of_pos_right hpq]
  have lhs : ofRat (R := R) p * (fromNat p.den * fromNat q.den) = ofInt (p.num * q.den) := by
    rw [← Semiring.mul_assoc, ofRat_mul_den, ofInt_mul, ofInt_natCast]
  have rhs : ofRat (R := R) q * (fromNat p.den * fromNat q.den) = ofInt (q.num * p.den) := by
    rw [CommSemiring.mul_comm (fromNat p.den) (fromNat q.den), ← Semiring.mul_assoc, ofRat_mul_den,
        ofInt_mul, ofInt_natCast]
  rw [lhs, rhs, ofInt_le_iff, Rat.le_iff]

public theorem ofRat_lt_iff {p q : Rat} : ofRat (R := R) p < ofRat q ↔ p < q := by
  rw [Std.LawfulOrderLT.lt_iff, Std.LawfulOrderLT.lt_iff, ofRat_le_iff, ofRat_le_iff]

public theorem ofRat_inj {p q : Rat} : ofRat (R := R) p = ofRat q ↔ p = q := by
  constructor
  · intro h
    have h1 : p ≤ q := ofRat_le_iff (R := R).mp (h ▸ Std.le_refl _)
    have h2 : q ≤ p := ofRat_le_iff (R := R).mp (h.symm ▸ Std.le_refl _)
    exact Rat.le_antisymm h1 h2
  · intro h; subst h; rfl

public theorem floor_ofRat (q : Rat) : floor (ofRat (R := R) q) = q.floor := by
  apply floor_unique
  · rw [← ofRat_ofInt]
    exact ofRat_le_iff.mpr (Rat.floor_le q)
  · rw [← ofRat_ofInt]
    exact ofRat_lt_iff.mpr (Rat.lt_floor_add_one q)

public theorem isInt_ofRat_iff (q : Rat) : isInt (ofRat (R := R) q) ↔ q.isInt = true := by
  unfold isInt
  rw [floor_ofRat, ← ofRat_ofInt, ofRat_inj]
  constructor
  · intro h
    have hden := congrArg Rat.den h
    simpa [Rat.isInt, Rat.den_intCast] using hden.symm
  · intro h
    have hden : q.den = 1 := by simpa [Rat.isInt] using h
    have hf : q.floor = q.num := by simp [Rat.floor, hden]
    rw [hf]
    exact Rat.ext rfl hden.symm

end Generic

end RealField

/-! ## Concrete `RealField Rat` Instance -/

/-- Canonical `RealField` instance for `Rat`, reusing Lean core's `Lean.Grind.Field Rat`,
`Lean.Grind.OrderedRing Rat`, `Std.IsLinearOrder Rat`, and `Rat.floor` without diamonds. -/
public instance instRealFieldRat : RealField Rat :=
  { (inferInstance : Lean.Grind.Field Rat),
    (inferInstance : LE Rat),
    (inferInstance : LT Rat),
    (inferInstance : Std.LawfulOrderLT Rat),
    (inferInstance : Std.IsLinearOrder Rat),
    (inferInstance : Lean.Grind.OrderedRing Rat) with
    floor := Rat.floor
    floor_le := Rat.floor_le
    lt_floor_add_one := Rat.lt_floor_add_one }

namespace RealField

public theorem rat_ofInt_eq (n : Int) : RealField.ofInt (R := Rat) n = (n : Rat) := rfl

public theorem rat_fromNat_eq (n : Nat) : RealField.fromNat (R := Rat) n = (n : Rat) := rfl

public theorem rat_floor_eq (q : Rat) : RealField.floor (R := Rat) q = q.floor := rfl

public theorem rat_ofRat_eq (q : Rat) : RealField.ofRat (R := Rat) q = q := by
  have h1 : RealField.ofRat (R := Rat) q * (q.den : Rat) = (q.num : Rat) :=
    ofRat_mul_den (R := Rat) q
  have h2 : q * (q.den : Rat) = (q.num : Rat) := by
    rw [Rat.mul_def, Rat.normalize_eq_mkRat, Rat.num_natCast, Rat.den_natCast, Nat.mul_one]
    have hmul := Rat.mkRat_mul_right (n := q.num) (d := 1) q.den_nz
    rw [Nat.one_mul] at hmul
    rw [hmul, ← Rat.normalize_eq_mkRat Nat.one_ne_zero,
        Rat.normalize_eq_mk' q.num 1 Nat.one_ne_zero (Nat.coprime_one_right _)]
    rfl
  have hden : (q.den : Rat) ≠ 0 := fromNat_ne_zero (R := Rat) q.den_nz
  have heq : RealField.ofRat (R := Rat) q * (q.den : Rat) = q * (q.den : Rat) := h1.trans h2.symm
  have hmul := congrArg (· * (q.den : Rat)⁻¹) heq
  simpa [Rat.mul_assoc, Rat.mul_inv_cancel _ hden, Rat.mul_one] using hmul

public theorem rat_isInt_iff (q : Rat) : RealField.isInt (R := Rat) q ↔ q.isInt = true := by
  simpa [rat_ofRat_eq] using isInt_ofRat_iff (R := Rat) q

public theorem rat_isInt_iff_den_eq_one (q : Rat) : RealField.isInt (R := Rat) q ↔ q.den = 1 := by
  rw [rat_isInt_iff]
  simp [Rat.isInt]

/-- Explicit `RealField` axiom check on `Rat`: field multiplicative inverse. -/
public theorem rat_mul_inv_cancel {q : Rat} (hq : q ≠ 0) : q * q⁻¹ = 1 :=
  Lean.Grind.Field.mul_inv_cancel hq

/-- Explicit `RealField` axiom check on `Rat`: strict order `0 < 1`. -/
public theorem rat_zero_lt_one : (0 : Rat) < 1 :=
  Lean.Grind.OrderedRing.zero_lt_one

/-- Explicit `RealField` axiom check on `Rat`: linear order totality. -/
public theorem rat_le_total (p q : Rat) : p ≤ q ∨ q ≤ p :=
  Std.le_total

/-- Explicit `RealField` axiom check on `Rat`: floor lower and upper bounds. -/
public theorem rat_floor_spec (q : Rat) :
    (RealField.floor q : Rat) ≤ q ∧ q < ((RealField.floor q + 1 : Int) : Rat) :=
  ⟨RealField.floor_le q, RealField.lt_floor_add_one q⟩

end RealField

end LeanQbe.T.Examples.Cpc.SmtLib2
