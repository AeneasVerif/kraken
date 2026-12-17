/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.NumOpt.Spec.Wire
import Init.Data.Rat.Lemmas
meta import LeanQbe.T.Native.Std3Guard

/-!
# `NumOpt.Spec.ArchimedeanField`: `Init`-Only Ordered Field & Archimedean Rational Density

Pure Tier-0 (`Init`-only, `0` Mathlib, `<= std3`) algebraic and density foundation for lifting
verified rational optimization theorems (`ℚ^p`) to **any** Archimedean ordered field `R`
(e.g. Mathlib `ℝ`, constructive Cauchy reals `CReal`, or `Rat` itself):

1. **`class ArchimedeanField (R : Type u)`** & non-vacuity `instance : ArchimedeanField Rat`.
2. **Ordered-Field Toolkit**: `sqR`, `absR`, `posPartR`, `negPartR`, `minR`, `maxR`, `finSumR`,
   `normSqR`, `dotR`, `rangeSumR`, `cauchy_schwarz_sqR`, `rangeSumR_cauchy_schwarz`,
   `finSumR_rangeSumR_partition`, `sqR_convex_comb`, and `asym_l1_decomp`.
3. **Archimedean Rational Density**:
   - `exists_nat_inv_lt`: `∀ ε > 0, ∃ n > 0, ofRat (1 / n) < ε`
   - `exists_rat_between`: `∀ a < b, ∃ q : Rat, a < ofRat q ∧ ofRat q < b`
   - `exists_rat_approx_in_box` & `exists_rat_approx_in_box_opt` (finite and extended `Option Rat`)
   - `exists_rat_approx_in_box_min_effect` (simultaneously preserves box bounds `[lo, hi]`,
     exact support `q = 0 ↔ x = 0`, AND `MinEffectFeas` `q = 0 ∨ δ ≤ q.abs`).

Optimization objective lifts (`BwenProblem`, `UnifiedProb`, `L0BwenProb`, cardinality,
`MinEffectFeas`, Top-`M` Rashomon) and sharp strong-convexity primal-distance theorems live in
`LeanQbe.T.Examples.NumOpt.Spec.ArchimedeanLifts`.
-/

set_option autoImplicit false

universe u

namespace LeanQbe.T.Examples.NumOpt.Spec

/-! ## 1. `ArchimedeanField` Typeclass, `Rat` Instance, & Ordered-Field Definitions -/

/-- Minimal ordered field with an order-preserving rational embedding `ofRat : Rat → R` and the
Archimedean property (`∀ x, ∃ n : Nat, x < ofRat n`). Instantiated in ~20 lines by `Rat`,
Mathlib `ℝ`, or constructive Cauchy reals `CReal`. -/
public class ArchimedeanField (R : Type u) extends
    Add R, Sub R, Neg R, Mul R, Div R, LE R, LT R, OfNat R 0 where
  ofRat : Rat → R
  add_assoc : ∀ a b c : R, (a + b) + c = a + (b + c)
  add_comm : ∀ a b : R, a + b = b + a
  zero_add : ∀ a : R, 0 + a = a
  add_neg_cancel : ∀ a : R, a + (-a) = 0
  sub_eq_add_neg : ∀ a b : R, a - b = a + (-b)
  mul_assoc : ∀ a b c : R, (a * b) * c = a * (b * c)
  mul_comm : ∀ a b : R, a * b = b * a
  one_mul : ∀ a : R, ofRat 1 * a = a
  left_distrib : ∀ a b c : R, a * (b + c) = a * b + a * c
  mul_div_cancel : ∀ a b : R, b ≠ 0 → (a / b) * b = a
  le_refl : ∀ a : R, a ≤ a
  le_trans : ∀ {a b c : R}, a ≤ b → b ≤ c → a ≤ c
  le_antisymm : ∀ {a b : R}, a ≤ b → b ≤ a → a = b
  le_total : ∀ a b : R, a ≤ b ∨ b ≤ a
  lt_iff_le_not_le : ∀ {a b : R}, a < b ↔ a ≤ b ∧ ¬(b ≤ a)
  add_le_add_left : ∀ {a b : R}, a ≤ b → ∀ c : R, c + a ≤ c + b
  mul_nonneg : ∀ {a b : R}, 0 ≤ a → 0 ≤ b → 0 ≤ a * b
  ofRat_zero : ofRat 0 = 0
  ofRat_add : ∀ p q : Rat, ofRat (p + q) = ofRat p + ofRat q
  ofRat_mul : ∀ p q : Rat, ofRat (p * q) = ofRat p * ofRat q
  ofRat_le : ∀ {p q : Rat}, p ≤ q → ofRat p ≤ ofRat q
  zero_lt_one : (0 : R) < ofRat 1
  archimedean : ∀ x : R, ∃ n : Nat, x < ofRat (n : Rat)

export ArchimedeanField (ofRat)

/-- Non-vacuity witness: `Rat` itself is an `ArchimedeanField`. -/
public instance : ArchimedeanField Rat where
  ofRat := id
  add_assoc := Rat.add_assoc
  add_comm := Rat.add_comm
  zero_add := Rat.zero_add
  add_neg_cancel := Rat.add_neg_cancel
  sub_eq_add_neg := Rat.sub_eq_add_neg
  mul_assoc := Rat.mul_assoc
  mul_comm := Rat.mul_comm
  one_mul := Rat.one_mul
  left_distrib := Rat.mul_add
  mul_div_cancel a b hb := by
    rw [Rat.div_def, Rat.mul_assoc, Rat.inv_mul_cancel b hb, Rat.mul_one]
  le_refl _ := Rat.le_refl
  le_trans h1 h2 := Rat.le_trans h1 h2
  le_antisymm h1 h2 := Rat.le_antisymm h1 h2
  le_total _ _ := Rat.le_total
  lt_iff_le_not_le :=
    ⟨fun h => ⟨Rat.le_of_lt h, Rat.not_le.mpr h⟩, fun h => Rat.not_le.mp h.2⟩
  add_le_add_left h _ := Rat.add_le_add_left.mpr h
  mul_nonneg h1 h2 := Rat.mul_nonneg h1 h2
  ofRat_zero := rfl
  ofRat_add _ _ := rfl
  ofRat_mul _ _ := rfl
  ofRat_le h := h
  zero_lt_one := by decide
  archimedean x := by
    refine ⟨x.num.natAbs + 1, ?_⟩
    show x < ((x.num.natAbs + 1 : Nat) : Rat)
    have hle : x ≤ (x.num.natAbs : Rat) := by
      rw [Rat.le_iff]; simp only [Rat.num_natCast, Rat.den_natCast]
      have hd : (1 : Int) ≤ x.den := Int.ofNat_le.mpr x.den_pos
      have h1 := Int.mul_le_mul_of_nonneg_left hd (Int.natCast_nonneg x.num.natAbs)
      rw [Int.ofNat_one]; rw [Int.mul_one] at h1 ⊢
      exact Int.le_trans Int.le_natAbs h1
    have hsucc : ((x.num.natAbs + 1 : Nat) : Rat) = (x.num.natAbs : Rat) + 1 := by
      rw [Rat.natCast_add]; rfl
    rw [hsucc]
    refine Rat.not_le.mp fun hge => (by decide : ¬((1 : Rat) ≤ 0)) ?_
    have h1 : -(x.num.natAbs : Rat) + ((x.num.natAbs : Rat) + 1) ≤
        -(x.num.natAbs : Rat) + (x.num.natAbs : Rat) :=
      Rat.add_le_add_left.mpr (Rat.le_trans hge hle)
    rwa [← Rat.add_assoc, Rat.neg_add_cancel, Rat.zero_add] at h1

@[expose] public def sqR {R : Type u} [ArchimedeanField R] (x : R) : R := x * x

@[expose] public noncomputable def absR {R : Type u} [ArchimedeanField R] (x : R) : R :=
  open Classical in if 0 ≤ x then x else -x

@[expose] public noncomputable def posPartR {R : Type u} [ArchimedeanField R] (x : R) : R :=
  open Classical in if 0 ≤ x then x else 0

@[expose] public noncomputable def negPartR {R : Type u} [ArchimedeanField R] (x : R) : R :=
  open Classical in if x ≤ 0 then -x else 0

@[expose] public noncomputable def minR {R : Type u} [ArchimedeanField R] (a b : R) : R :=
  open Classical in if a ≤ b then a else b

@[expose] public noncomputable def maxR {R : Type u} [ArchimedeanField R] (a b : R) : R :=
  open Classical in if a ≤ b then b else a

@[expose] public def finSumR {R : Type u} [ArchimedeanField R] {n : Nat} (f : Fin n → R) : R :=
  (List.finRange n).foldl (fun acc i => acc + f i) 0

@[expose] public def normSqR {R : Type u} [ArchimedeanField R] {n : Nat} (u : Fin n → R) : R :=
  finSumR (fun i => sqR (u i))

@[expose] public def dotR {R : Type u} [ArchimedeanField R] {n : Nat} (u v : Fin n → R) : R :=
  finSumR (fun i => u i * v i)

@[expose] public def rangeSumR {R : Type u} [ArchimedeanField R] {p : Nat} (g0 g1 : Nat)
    (f : Fin p → R) : R :=
  finSumR fun j : Fin p => if g0 ≤ j.val ∧ j.val < g1 then f j else 0

@[expose] public def loSatR {R : Type u} [ArchimedeanField R] (lo : Option Rat) (x : R) : Prop :=
  match lo with | none => True | some l => ofRat (R := R) l ≤ x

@[expose] public def hiSatR {R : Type u} [ArchimedeanField R] (hi : Option Rat) (x : R) : Prop :=
  match hi with | none => True | some h => x ≤ ofRat (R := R) h

/-! ## 2. Ordered-Field Algebra, `finSumR`/`rangeSumR`, & Cauchy–Schwarz -/

namespace ArchimedeanField

section CoreAlgebra

variable {R : Type u} [ArchimedeanField R]

public theorem add_zero (a : R) : a + 0 = a := by rw [add_comm, zero_add]
public theorem neg_add_cancel (a : R) : (-a) + a = 0 := by rw [add_comm, add_neg_cancel]
public theorem add_left_cancel {a b c : R} (h : c + a = c + b) : a = b := by
  have h1 := congrArg ((-c) + ·) h
  rwa [← add_assoc, ← add_assoc, neg_add_cancel, zero_add, zero_add] at h1
public theorem mul_one (a : R) : a * ofRat 1 = a := by rw [mul_comm, one_mul]
public theorem right_distrib (a b c : R) : (a + b) * c = a * c + b * c := by
  rw [mul_comm, left_distrib, mul_comm c a, mul_comm c b]
public theorem mul_zero (a : R) : a * 0 = 0 :=
  add_left_cancel (c := a * 0) (by rw [← left_distrib, zero_add, add_zero])
public theorem zero_mul (a : R) : 0 * a = 0 := by rw [mul_comm, mul_zero]
public theorem mul_neg (a b : R) : a * (-b) = -(a * b) :=
  add_left_cancel (c := a * b) (by rw [← left_distrib, add_neg_cancel, mul_zero, add_neg_cancel])
public theorem neg_mul (a b : R) : (-a) * b = -(a * b) := by rw [mul_comm, mul_neg, mul_comm]
public theorem mul_right_cancel {a b c : R} (hc : c ≠ 0) (h : a * c = b * c) : a = b := by
  have h1 := congrArg (· * (ofRat 1 / c)) h
  rwa [mul_assoc, mul_assoc, mul_comm c (ofRat 1 / c), mul_div_cancel _ c hc,
    mul_one, mul_one] at h1
public theorem mul_eq_zero_iff {a b : R} : a * b = 0 ↔ a = 0 ∨ b = 0 := by
  constructor
  · intro h; by_cases hb : b = 0
    · exact Or.inr hb
    · exact Or.inl (mul_right_cancel hb (by rw [h, zero_mul]))
  · rintro (rfl | rfl)
    · exact zero_mul b
    · exact mul_zero a
public theorem ofRat_neg (q : Rat) : ofRat (R := R) (-q) = -ofRat q :=
  add_left_cancel (c := ofRat q) (by
    rw [← ofRat_add, Rat.add_neg_cancel, ofRat_zero, add_neg_cancel])
public theorem ofRat_sub (p q : Rat) : ofRat (R := R) (p - q) = ofRat p - ofRat q := by
  rw [Rat.sub_eq_add_neg, ofRat_add, ofRat_neg, ← sub_eq_add_neg]
public theorem add_le_add_right {a b : R} (h : a ≤ b) (c : R) : a + c ≤ b + c := by
  rw [add_comm a c, add_comm b c]; exact add_le_add_left h c
public theorem le_of_add_le_add_right {a b c : R} (h : a + c ≤ b + c) : a ≤ b := by
  have h1 := add_le_add_right h (-c)
  rwa [add_assoc, add_assoc, add_neg_cancel, add_zero, add_zero] at h1
public theorem mul_le_mul_of_nonneg_left {a b c : R} (hab : a ≤ b) (hc : 0 ≤ c) :
    c * a ≤ c * b := by
  have hba : 0 ≤ b - a := by
    have h1 := add_le_add_right hab (-a); rwa [add_neg_cancel, ← sub_eq_add_neg] at h1
  have hm := mul_nonneg hc hba
  rw [sub_eq_add_neg, left_distrib, mul_neg] at hm
  have h2 := add_le_add_right hm (c * a)
  rwa [zero_add, add_assoc, neg_add_cancel, add_zero] at h2
public theorem mul_le_mul_of_nonneg_right {a b c : R} (hab : a ≤ b) (hc : 0 ≤ c) :
    a * c ≤ b * c := by rw [mul_comm a c, mul_comm b c]; exact mul_le_mul_of_nonneg_left hab hc
public theorem mul_lt_mul_of_pos_left {a b c : R} (hab : a < b) (hc : 0 < c) : c * a < c * b := by
  rw [lt_iff_le_not_le] at hab hc ⊢
  refine ⟨mul_le_mul_of_nonneg_left hab.1 hc.1, fun hle => hab.2 ?_⟩
  have heq : c * a = c * b := le_antisymm (mul_le_mul_of_nonneg_left hab.1 hc.1) hle
  have hcne : c ≠ 0 := fun h0 => hc.2 (h0 ▸ le_refl (0 : R))
  have hab_eq : a = b := mul_right_cancel hcne (by rw [mul_comm a c, mul_comm b c]; exact heq)
  rw [hab_eq]; exact le_refl b
public theorem mul_lt_mul_of_pos_right {a b c : R} (hab : a < b) (hc : 0 < c) :
    a * c < b * c := by rw [mul_comm a c, mul_comm b c]; exact mul_lt_mul_of_pos_left hab hc

end CoreAlgebra

/-! ### Scoped `Lean.Grind` Ordered-Ring Instances (`ArchimedeanGrind`) -/

end ArchimedeanField

namespace ArchimedeanGrind

open ArchimedeanField

@[expose] public def powR {R : Type u} [ArchimedeanField R] (a : R) (n : Nat) : R :=
  Nat.rec (ofRat 1) (fun _ acc => acc * a) n

@[expose, instance_reducible] public def ofNatR {R : Type u} [ArchimedeanField R]
    (n : Nat) : OfNat R n :=
  Nat.rec (motive := fun k => OfNat R k) inferInstance
    (fun k _ => ⟨ofRat ((k + 1 : Nat) : Rat)⟩) n

public theorem archOfNat_eq {R : Type u} [ArchimedeanField R] (n : Nat) :
    @OfNat.ofNat R n (ofNatR n) = ofRat (n : Rat) := by
  cases n with
  | zero => exact ofRat_zero.symm
  | succ _ => rfl

public scoped instance (priority := low) instGrindCommRing {R : Type u}
    [ArchimedeanField R] : Lean.Grind.CommRing R where
  ofNat := ofNatR
  natCast := ⟨fun n => ofRat (n : Rat)⟩
  intCast := ⟨fun z => ofRat (z : Rat)⟩
  npow := ⟨powR⟩
  nsmul := ⟨fun n a => ofRat (n : Rat) * a⟩
  zsmul := ⟨fun z a => ofRat (z : Rat) * a⟩
  add_assoc := add_assoc; add_comm := add_comm; add_zero := add_zero
  neg_add_cancel := neg_add_cancel; sub_eq_add_neg := sub_eq_add_neg
  mul_assoc := mul_assoc; mul_comm := mul_comm; mul_one := mul_one; one_mul := one_mul
  left_distrib := left_distrib; right_distrib := right_distrib
  zero_mul := zero_mul; mul_zero := mul_zero; pow_zero _ := rfl; pow_succ _ _ := rfl
  ofNat_succ n := by
    change ofRat ((n + 1 : Nat) : Rat) = @OfNat.ofNat R n (ofNatR n) + ofRat ((1 : Nat) : Rat)
    rw [archOfNat_eq n, Rat.natCast_add, ofRat_add]
  ofNat_eq_natCast n := archOfNat_eq n
  intCast_neg i := by
    change ofRat ((-i : Int) : Rat) = -ofRat (i : Rat); rw [Rat.intCast_neg, ofRat_neg]
  neg_zsmul i a := by
    change ofRat ((-i : Int) : Rat) * a = -(ofRat (i : Rat) * a)
    rw [Rat.intCast_neg, ofRat_neg, neg_mul]
  intCast_ofNat n := by
    rw [archOfNat_eq n]
    change ofRat ((n : Int) : Rat) = ofRat (n : Rat); rw [Rat.intCast_natCast]

public scoped instance (priority := low) instStdLinearOrder {R : Type u}
    [ArchimedeanField R] : Std.IsLinearOrder R where
  le_refl := le_refl; le_trans _ _ _ := le_trans; le_antisymm _ _ := le_antisymm
  le_total := le_total

public scoped instance (priority := low) instStdLawfulLT {R : Type u}
    [ArchimedeanField R] : Std.LawfulOrderLT R where
  lt_iff _ _ := lt_iff_le_not_le

public scoped instance (priority := low) instGrindOrderedAdd {R : Type u}
    [ArchimedeanField R] : Lean.Grind.OrderedAdd R where
  add_le_left_iff c := ⟨fun h => add_le_add_right h c, le_of_add_le_add_right⟩

public scoped instance (priority := low) instGrindOrderedRing {R : Type u}
    [ArchimedeanField R] : Lean.Grind.OrderedRing R where
  add_le_left_iff c := ⟨fun h => add_le_add_right h c, le_of_add_le_add_right⟩
  zero_lt_one := zero_lt_one
  mul_lt_mul_of_pos_left h hc := mul_lt_mul_of_pos_left h hc
  mul_lt_mul_of_pos_right h hc := mul_lt_mul_of_pos_right h hc

@[scoped grind =] public theorem ofRat_zero_gr {R : Type u} [ArchimedeanField R] :
    ofRat (R := R) 0 = (0 : R) := ofRat_zero
@[scoped grind =] public theorem ofRat_one_mul_gr {R : Type u} [ArchimedeanField R] (x : R) :
    ofRat (R := R) 1 * x = x := one_mul x
@[scoped grind =] public theorem mul_ofRat_one_gr {R : Type u} [ArchimedeanField R] (x : R) :
    x * ofRat (R := R) 1 = x := mul_one x
@[scoped grind =] public theorem ofRat_two_mul_gr {R : Type u} [ArchimedeanField R] (x : R) :
    ofRat (R := R) 2 * x = x + x := by
  have h2q : (2 : Rat) = 1 + 1 := by
    change ((2 : Nat) : Rat) = ((1 : Nat) : Rat) + ((1 : Nat) : Rat); rw [← Rat.natCast_add]
  have h2 : ofRat (R := R) 2 = ofRat 1 + ofRat 1 := by rw [← ofRat_add, h2q]
  rw [h2, right_distrib, one_mul]
@[scoped grind =] public theorem mul_ofRat_two_gr {R : Type u} [ArchimedeanField R] (x : R) :
    x * ofRat (R := R) 2 = x + x := by rw [mul_comm, ofRat_two_mul_gr]

end ArchimedeanGrind

open ArchimedeanField

namespace ArchimedeanField

private local instance {R : Type u} [ArchimedeanField R] :
    Std.Associative (α := R) (· + ·) := ⟨add_assoc⟩
private local instance {R : Type u} [ArchimedeanField R] :
    Std.Commutative (α := R) (· + ·) := ⟨add_comm⟩
private local instance {R : Type u} [ArchimedeanField R] :
    Std.Associative (α := R) (· * ·) := ⟨mul_assoc⟩
private local instance {R : Type u} [ArchimedeanField R] :
    Std.Commutative (α := R) (· * ·) := ⟨mul_comm⟩

section PrivateMicroKit

variable {R : Type u} [ArchimedeanField R]

private theorem r_neg_zero : -(0 : R) = 0 :=
  add_left_cancel (c := (0 : R)) (by rw [add_neg_cancel, add_zero])
private theorem r_neg_neg (a : R) : -(-a) = a :=
  add_left_cancel (c := -a) (by rw [add_neg_cancel, neg_add_cancel])
private theorem r_neg_add (a b : R) : -(a + b) = -a + -b :=
  add_left_cancel (c := a + b) (by
    rw [add_neg_cancel, show a + b + (-a + -b) = (a + -a) + (b + -b) by ac_rfl,
      add_neg_cancel, add_neg_cancel, add_zero])
private theorem r_sub_self (a : R) : a - a = 0 := by rw [sub_eq_add_neg, add_neg_cancel]
private theorem r_sub_zero (a : R) : a - 0 = a := by rw [sub_eq_add_neg, r_neg_zero, add_zero]
private theorem r_zero_sub (a : R) : 0 - a = -a := by rw [sub_eq_add_neg, zero_add]
private theorem r_neg_sub (a b : R) : -(a - b) = b - a := by
  rw [sub_eq_add_neg, r_neg_add, r_neg_neg, add_comm, ← sub_eq_add_neg]
private theorem r_sub_add_cancel (a b : R) : a - b + b = a := by
  rw [sub_eq_add_neg, add_assoc, neg_add_cancel, add_zero]
private theorem r_add_sub_cancel (a b : R) : a + b - b = a := by
  rw [sub_eq_add_neg, add_assoc, add_neg_cancel, add_zero]
private theorem r_neg_mul_neg (a b : R) : (-a) * (-b) = a * b := by
  rw [neg_mul, mul_neg, r_neg_neg]
private theorem r_sub_mul (a b c : R) : (a - b) * c = a * c - b * c := by
  rw [sub_eq_add_neg, right_distrib, neg_mul, ← sub_eq_add_neg]
private theorem r_mul_sub (a b c : R) : a * (b - c) = a * b - a * c := by
  rw [sub_eq_add_neg, left_distrib, mul_neg, ← sub_eq_add_neg]
private theorem r_two_mul (a : R) : ofRat 2 * a = a + a :=
  ArchimedeanGrind.ofRat_two_mul_gr a
private theorem r_mul_two (a : R) : a * ofRat 2 = a + a :=
  ArchimedeanGrind.mul_ofRat_two_gr a

private theorem r_le_of_lt {a b : R} (h : a < b) : a ≤ b := (lt_iff_le_not_le.mp h).1
private theorem r_not_le_of_lt {a b : R} (h : a < b) : ¬(b ≤ a) := (lt_iff_le_not_le.mp h).2
private theorem r_lt_of_not_le {a b : R} (h : ¬(b ≤ a)) : a < b :=
  lt_iff_le_not_le.mpr ⟨(le_total a b).resolve_right h, h⟩
private theorem r_le_of_not_lt {a b : R} (h : ¬(a < b)) : b ≤ a := by
  by_cases hba : b ≤ a
  · exact hba
  · exact False.elim (h (r_lt_of_not_le hba))
private theorem r_ne_of_lt {a b : R} (h : a < b) : a ≠ b :=
  fun he => r_not_le_of_lt h (he ▸ le_refl a)
private theorem r_ne_of_gt {a b : R} (h : b < a) : a ≠ b := (r_ne_of_lt h).symm
private theorem r_lt_of_le_of_ne {a b : R} (h1 : a ≤ b) (h2 : a ≠ b) : a < b :=
  lt_iff_le_not_le.mpr ⟨h1, fun hba => h2 (le_antisymm h1 hba)⟩
private theorem r_lt_of_le_of_lt {a b c : R} (h1 : a ≤ b) (h2 : b < c) : a < c :=
  lt_iff_le_not_le.mpr ⟨le_trans h1 (r_le_of_lt h2),
    fun hca => r_not_le_of_lt h2 (le_trans hca h1)⟩
private theorem r_lt_of_lt_of_le {a b c : R} (h1 : a < b) (h2 : b ≤ c) : a < c :=
  lt_iff_le_not_le.mpr ⟨le_trans (r_le_of_lt h1) h2,
    fun hca => r_not_le_of_lt h1 (le_trans h2 hca)⟩
private theorem r_lt_trans {a b c : R} (h1 : a < b) (h2 : b < c) : a < c :=
  r_lt_of_lt_of_le h1 (r_le_of_lt h2)
private theorem r_add_le_add {a b c d : R} (h1 : a ≤ b) (h2 : c ≤ d) : a + c ≤ b + d :=
  le_trans (add_le_add_right h1 c) (add_le_add_left h2 b)
private theorem r_add_lt_add_left {a b : R} (h : a < b) (c : R) : c + a < c + b :=
  lt_iff_le_not_le.mpr ⟨add_le_add_left (r_le_of_lt h) c, fun hle =>
    r_not_le_of_lt h (le_of_add_le_add_right (by rwa [add_comm c b, add_comm c a] at hle))⟩
private theorem r_add_lt_add_right {a b : R} (h : a < b) (c : R) : a + c < b + c := by
  rw [add_comm a c, add_comm b c]; exact r_add_lt_add_left h c
private theorem r_neg_le_neg {a b : R} (h : a ≤ b) : -b ≤ -a := by
  have h1 := add_le_add_left (add_le_add_right h (-b)) (-a)
  rwa [add_neg_cancel, add_zero, ← add_assoc, neg_add_cancel, zero_add] at h1
private theorem r_neg_lt_neg {a b : R} (h : a < b) : -b < -a :=
  lt_iff_le_not_le.mpr ⟨r_neg_le_neg (r_le_of_lt h), fun hle =>
    r_not_le_of_lt h (by have h1 := r_neg_le_neg hle; rwa [r_neg_neg, r_neg_neg] at h1)⟩
private theorem r_neg_nn {a : R} (h : a ≤ 0) : 0 ≤ -a := by
  have h1 := r_neg_le_neg h; rwa [r_neg_zero] at h1
private theorem r_neg_np {a : R} (h : 0 ≤ a) : -a ≤ 0 := by
  have h1 := r_neg_le_neg h; rwa [r_neg_zero] at h1
private theorem r_neg_pos {a : R} (h : a < 0) : 0 < -a := by
  have h1 := r_neg_lt_neg h; rwa [r_neg_zero] at h1
private theorem r_neg_neg_lt {a : R} (h : 0 < a) : -a < 0 := by
  have h1 := r_neg_lt_neg h; rwa [r_neg_zero] at h1
private theorem r_neg_le_iff {a b : R} : -a ≤ b ↔ -b ≤ a :=
  ⟨fun h => by have h1 := r_neg_le_neg h; rwa [r_neg_neg] at h1,
   fun h => by have h1 := r_neg_le_neg h; rwa [r_neg_neg] at h1⟩
private theorem r_neg_lt_iff {a b : R} : -a < b ↔ -b < a :=
  ⟨fun h => by have h1 := r_neg_lt_neg h; rwa [r_neg_neg] at h1,
   fun h => by have h1 := r_neg_lt_neg h; rwa [r_neg_neg] at h1⟩
private theorem r_sub_pos {a b : R} (h : a < b) : 0 < b - a := by
  have h1 := r_add_lt_add_right h (-a); rwa [add_neg_cancel, ← sub_eq_add_neg] at h1
private theorem r_le_of_sub_nn {a b : R} (h : 0 ≤ b - a) : a ≤ b := by
  have h1 := add_le_add_right h a; rwa [zero_add, r_sub_add_cancel] at h1
private theorem r_lt_of_sub_pos {a b : R} (h : 0 < b - a) : a < b := by
  have h1 := r_add_lt_add_right h a; rwa [zero_add, r_sub_add_cancel] at h1
private theorem r_sub_le_iff {a b c : R} : a - b ≤ c ↔ a ≤ c + b :=
  ⟨fun h => by have h1 := add_le_add_right h b; rwa [r_sub_add_cancel] at h1,
   fun h => by
     have h1 := add_le_add_right h (-b)
     rwa [add_assoc, add_neg_cancel, add_zero, ← sub_eq_add_neg] at h1⟩
private theorem r_le_sub_iff {a b c : R} : a ≤ b - c ↔ a + c ≤ b :=
  ⟨fun h => by have h1 := add_le_add_right h c; rwa [r_sub_add_cancel] at h1,
   fun h => by
     have h1 := add_le_add_right h (-c)
     rwa [add_assoc, add_neg_cancel, add_zero, ← sub_eq_add_neg] at h1⟩
private theorem r_sub_lt_iff {a b c : R} : a - b < c ↔ a < c + b :=
  ⟨fun h => by have h1 := r_add_lt_add_right h b; rwa [r_sub_add_cancel] at h1,
   fun h => by
     have h1 := r_add_lt_add_right h (-b)
     rwa [add_assoc, add_neg_cancel, add_zero, ← sub_eq_add_neg] at h1⟩
private theorem r_lt_sub_iff {a b c : R} : a < b - c ↔ a + c < b :=
  ⟨fun h => by have h1 := r_add_lt_add_right h c; rwa [r_sub_add_cancel] at h1,
   fun h => by
     have h1 := r_add_lt_add_right h (-c)
     rwa [add_assoc, add_neg_cancel, add_zero, ← sub_eq_add_neg] at h1⟩
private theorem r_lt_add_pos {a b : R} (hb : 0 < b) : a < a + b := by
  have h := r_add_lt_add_left hb a; rwa [add_zero] at h
private theorem r_sq_sub_sq (a b : R) : sqR a - sqR b = (a - b) * (a + b) := by
  unfold sqR
  rw [r_sub_mul, left_distrib, left_distrib, mul_comm b a]
  simp only [sub_eq_add_neg, r_neg_add]
  rw [show a * a + a * b + (-(a * b) + -(b * b)) = a * a + (a * b + -(a * b)) + -(b * b) by ac_rfl,
    add_neg_cancel, add_zero]
private theorem r_sq_sub (a b : R) : sqR (a - b) = sqR a - ofRat 2 * a * b + sqR b := by
  unfold sqR
  rw [r_sub_mul, r_mul_sub, r_mul_sub, mul_comm b a]
  simp only [sub_eq_add_neg, r_neg_add, r_neg_neg]
  rw [show a * a + -(a * b) + (-(a * b) + b * b) = a * a + (-(a * b) + -(a * b)) + b * b by ac_rfl,
    ← r_neg_add, ← r_two_mul (a * b), ← mul_assoc]
private theorem r_sq_add (a b : R) : sqR (a + b) = sqR a + ofRat 2 * a * b + sqR b := by
  have h := r_sq_sub a (-b)
  rw [sub_eq_add_neg, r_neg_neg, mul_neg, sub_eq_add_neg, r_neg_neg,
    show sqR (-b) = sqR b by unfold sqR; exact r_neg_mul_neg b b] at h
  exact h
private theorem r_negPart_eq_posPart_neg (x : R) : negPartR x = posPartR (-x) := by
  unfold negPartR posPartR
  by_cases h : x ≤ 0
  · simp [h, r_neg_nn h]
  · have h2 : ¬((0 : R) ≤ -x) := fun hn =>
      h (by have h1 := r_neg_le_neg hn; rwa [r_neg_neg, r_neg_zero] at h1)
    simp [h, h2]

end PrivateMicroKit

public section

variable {R : Type u} [ArchimedeanField R]

public theorem div_mul_cancel {a b : R} (hb : b ≠ 0) : (a / b) * b = a := mul_div_cancel a b hb

public theorem div_le_iff {a b c : R} (hb : 0 < b) : a / b ≤ c ↔ a ≤ c * b := by
  constructor
  · intro h; have hm := mul_le_mul_of_nonneg_right h (r_le_of_lt hb)
    rwa [div_mul_cancel (r_ne_of_gt hb)] at hm
  · intro h; by_cases hle : a / b ≤ c
    · exact hle
    · exfalso; have hm := mul_lt_mul_of_pos_right (r_lt_of_not_le hle) hb
      rw [div_mul_cancel (r_ne_of_gt hb)] at hm; exact r_not_le_of_lt hm h

public theorem le_div_iff {a b c : R} (hb : 0 < b) : c ≤ a / b ↔ c * b ≤ a := by
  constructor
  · intro h; have hm := mul_le_mul_of_nonneg_right h (r_le_of_lt hb)
    rwa [div_mul_cancel (r_ne_of_gt hb)] at hm
  · intro h; by_cases hle : c ≤ a / b
    · exact hle
    · exfalso; have hm := mul_lt_mul_of_pos_right (r_lt_of_not_le hle) hb
      rw [div_mul_cancel (r_ne_of_gt hb)] at hm; exact r_not_le_of_lt hm h

public theorem div_lt_iff {a b c : R} (hb : 0 < b) : a / b < c ↔ a < c * b := by
  rw [lt_iff_le_not_le, lt_iff_le_not_le, div_le_iff hb, le_div_iff hb]

public theorem lt_div_iff {a b c : R} (hb : 0 < b) : c < a / b ↔ c * b < a := by
  rw [lt_iff_le_not_le, lt_iff_le_not_le, le_div_iff hb, div_le_iff hb]

public theorem div_pos {a b : R} (ha : 0 < a) (hb : 0 < b) : 0 < a / b :=
  (lt_div_iff hb).mpr (by rw [zero_mul]; exact ha)

public theorem div_nonneg {a b : R} (ha : 0 ≤ a) (hb : 0 < b) : 0 ≤ a / b :=
  (le_div_iff hb).mpr (by rw [zero_mul]; exact ha)

public theorem mul_pos {a b : R} (ha : 0 < a) (hb : 0 < b) : 0 < a * b := by
  have h := mul_lt_mul_of_pos_right ha hb; rwa [zero_mul] at h

public theorem le_of_lt {a b : R} (h : a < b) : a ≤ b := (lt_iff_le_not_le.mp h).1

public theorem ofRat_lt {p q : Rat} (h : p < q) : ofRat (R := R) p < ofRat q := by
  have hle : ofRat (R := R) p ≤ ofRat q := ofRat_le (Rat.le_of_lt h)
  have hne : ofRat (R := R) p ≠ ofRat q := fun heq => by
    have hqp : q - p ≠ 0 := fun h0 => by
      have hpq : q = p := by
        have h1 := congrArg (· + p) h0
        rwa [Rat.sub_eq_add_neg, Rat.add_assoc, Rat.neg_add_cancel,
          Rat.add_zero, Rat.zero_add] at h1
      exact Rat.not_le.mpr h (hpq ▸ Rat.le_refl)
    have hinv : (q - p) * (1 / (q - p)) = 1 := by
      rw [Rat.div_def, Rat.one_mul, Rat.mul_inv_cancel (q - p) hqp]
    have h2 := congrArg (ofRat (R := R)) hinv
    rw [ofRat_mul, ofRat_sub, heq, r_sub_self, zero_mul] at h2
    exact r_ne_of_lt (zero_lt_one (R := R)) h2
  exact r_lt_of_le_of_ne hle hne

public theorem ofRat_le_iff {p q : Rat} : ofRat (R := R) p ≤ ofRat q ↔ p ≤ q := by
  constructor
  · intro h; by_cases hpq : p ≤ q
    · exact hpq
    · exfalso; exact r_not_le_of_lt (ofRat_lt (R := R) (Rat.not_le.mp hpq)) h
  · exact ofRat_le

public theorem ofRat_lt_iff {p q : Rat} : ofRat (R := R) p < ofRat q ↔ p < q := by
  rw [lt_iff_le_not_le, ofRat_le_iff, ofRat_le_iff]
  exact ⟨fun h => Rat.not_le.mp h.2, fun h => ⟨Rat.le_of_lt h, Rat.not_le.mpr h⟩⟩

public theorem ofRat_inj {p q : Rat} (h : ofRat (R := R) p = ofRat q) : p = q := by
  have h1 : p ≤ q := (ofRat_le_iff (R := R)).mp (by rw [h]; exact le_refl _)
  have h2 : q ≤ p := (ofRat_le_iff (R := R)).mp (by rw [h]; exact le_refl _)
  exact Rat.le_antisymm h1 h2

public theorem ofRat_eq_zero_iff {q : Rat} : ofRat (R := R) q = 0 ↔ q = 0 := by
  rw [← ofRat_zero (R := R)]; exact ⟨ofRat_inj, fun h => h ▸ rfl⟩

public theorem ofRat_nonneg {q : Rat} (hq : 0 ≤ q) : (0 : R) ≤ ofRat q := by
  rw [← ofRat_zero (R := R)]; exact ofRat_le hq

public theorem ofRat_pos {q : Rat} (hq : 0 < q) : (0 : R) < ofRat q := by
  rw [← ofRat_zero (R := R)]; exact ofRat_lt hq

public theorem ofRat_div (p q : Rat) (hq : q ≠ 0) :
    ofRat (R := R) (p / q) = ofRat p / ofRat q := by
  have hqR : ofRat (R := R) q ≠ 0 := fun h => hq (ofRat_eq_zero_iff.mp h)
  apply mul_right_cancel hqR
  rw [div_mul_cancel hqR, ← ofRat_mul, Rat.div_def, Rat.mul_assoc, Rat.inv_mul_cancel q hq,
    Rat.mul_one]

public theorem ofRat_two_pos : (0 : R) < ofRat 2 := ofRat_pos (by decide)
public theorem ofRat_half_pos : (0 : R) < ofRat (1 / 2) := by
  rw [ofRat_div 1 2 (by decide)]; exact div_pos zero_lt_one ofRat_two_pos

public theorem sq_nonneg (x : R) : 0 ≤ sqR x := by
  unfold sqR; rcases le_total (0 : R) x with hx | hx
  · exact mul_nonneg hx hx
  · have h := mul_nonneg (r_neg_nn hx) (r_neg_nn hx); rwa [r_neg_mul_neg] at h

public theorem sqR_nonneg (x : R) : 0 ≤ sqR x := sq_nonneg x

public theorem sqR_eq_zero_iff {x : R} : sqR x = 0 ↔ x = 0 := by
  unfold sqR; rw [mul_eq_zero_iff]; exact ⟨fun h => h.elim id id, Or.inl⟩

public theorem absR_of_nonneg {x : R} (hx : 0 ≤ x) : absR x = x := by unfold absR; simp [hx]
public theorem absR_of_nonpos {x : R} (hx : x ≤ 0) : absR x = -x := by
  unfold absR; by_cases h0 : 0 ≤ x
  · have hx0 : x = 0 := le_antisymm hx h0
    subst hx0; simp [r_neg_zero]
  · simp [h0]
public theorem absR_zero : absR (0 : R) = 0 := absR_of_nonneg (le_refl 0)
public theorem absR_nonneg (x : R) : 0 ≤ absR x := by
  rcases le_total (0 : R) x with hx | hx
  · rw [absR_of_nonneg hx]; exact hx
  · rw [absR_of_nonpos hx]; exact r_neg_nn hx
public theorem le_absR (x : R) : x ≤ absR x := by
  rcases le_total (0 : R) x with hx | hx
  · rw [absR_of_nonneg hx]; exact le_refl x
  · rw [absR_of_nonpos hx]; exact le_trans hx (r_neg_nn hx)
public theorem neg_le_absR (x : R) : -x ≤ absR x := by
  rcases le_total (0 : R) x with hx | hx
  · rw [absR_of_nonneg hx]; exact le_trans (r_neg_np hx) hx
  · rw [absR_of_nonpos hx]; exact le_refl (-x)
public theorem absR_neg (x : R) : absR (-x) = absR x := by
  rcases le_total (0 : R) x with hx | hx
  · rw [absR_of_nonneg hx, absR_of_nonpos (r_neg_np hx), r_neg_neg]
  · rw [absR_of_nonpos hx, absR_of_nonneg (r_neg_nn hx)]
public theorem absR_sub (x y : R) : absR (x - y) = absR (y - x) := by
  rw [← r_neg_sub x y, absR_neg]
public theorem absR_le_iff {x b : R} : absR x ≤ b ↔ -b ≤ x ∧ x ≤ b := by
  rcases le_total (0 : R) x with hx | hx
  · rw [absR_of_nonneg hx]
    exact ⟨fun h => ⟨le_trans (r_neg_np (le_trans hx h)) hx, h⟩, fun h => h.2⟩
  · rw [absR_of_nonpos hx]
    exact ⟨fun h => ⟨r_neg_le_iff.mp h, le_trans hx (le_trans (r_neg_nn hx) h)⟩,
      fun h => r_neg_le_iff.mpr h.1⟩
public theorem absR_lt_iff {x b : R} : absR x < b ↔ -b < x ∧ x < b := by
  rcases le_total (0 : R) x with hx | hx
  · rw [absR_of_nonneg hx]
    exact ⟨fun h => ⟨r_lt_of_lt_of_le (r_neg_neg_lt (r_lt_of_le_of_lt hx h)) hx, h⟩, fun h => h.2⟩
  · rw [absR_of_nonpos hx]
    exact ⟨fun h => ⟨r_neg_lt_iff.mp h, r_lt_of_le_of_lt hx (r_lt_of_le_of_lt (r_neg_nn hx) h)⟩,
      fun h => r_neg_lt_iff.mpr h.1⟩
public theorem absR_triangle (x y : R) : absR (x + y) ≤ absR x + absR y := by
  rw [absR_le_iff]
  refine ⟨?_, r_add_le_add (le_absR x) (le_absR y)⟩
  rw [r_neg_add]
  exact r_add_le_add (r_neg_le_iff.mp (neg_le_absR x)) (r_neg_le_iff.mp (neg_le_absR y))
public theorem absR_add_sub_le (a1 a2 b1 b2 : R) :
    absR ((a1 + a2) - (b1 + b2)) ≤ absR (a1 - b1) + absR (a2 - b2) := by
  rw [show (a1 + a2) - (b1 + b2) = (a1 - b1) + (a2 - b2) by
    simp only [sub_eq_add_neg, r_neg_add]; ac_rfl]
  exact absR_triangle (a1 - b1) (a2 - b2)
public theorem absR_sub_absR_le (x y : R) : absR (absR x - absR y) ≤ absR (x - y) := by
  rw [absR_le_iff]
  have h1 := absR_triangle (x - y) y; rw [r_sub_add_cancel] at h1
  have h2 := absR_triangle (y - x) x; rw [r_sub_add_cancel, absR_sub y x] at h2
  refine ⟨r_le_sub_iff.mpr ?_, r_sub_le_iff.mpr h1⟩
  have h3 := add_le_add_left h2 (-absR (x - y))
  rwa [← add_assoc, neg_add_cancel, zero_add] at h3
public theorem absR_mul (x y : R) : absR (x * y) = absR x * absR y := by
  rcases le_total (0 : R) x with hx | hx <;> rcases le_total (0 : R) y with hy | hy
  · rw [absR_of_nonneg hx, absR_of_nonneg hy, absR_of_nonneg (mul_nonneg hx hy)]
  · have hxy : x * y ≤ 0 := by
      have h := r_neg_le_neg (mul_nonneg hx (r_neg_nn hy))
      rwa [mul_neg, r_neg_neg, r_neg_zero] at h
    rw [absR_of_nonneg hx, absR_of_nonpos hy, absR_of_nonpos hxy, mul_neg]
  · have hxy : x * y ≤ 0 := by
      have h := r_neg_le_neg (mul_nonneg (r_neg_nn hx) hy)
      rwa [neg_mul, r_neg_neg, r_neg_zero] at h
    rw [absR_of_nonpos hx, absR_of_nonneg hy, absR_of_nonpos hxy, neg_mul]
  · have hxy : 0 ≤ x * y := by
      have h := mul_nonneg (r_neg_nn hx) (r_neg_nn hy); rwa [r_neg_mul_neg] at h
    rw [absR_of_nonpos hx, absR_of_nonpos hy, absR_of_nonneg hxy, r_neg_mul_neg]
public theorem absR_sq (x : R) : sqR (absR x) = sqR x := by
  unfold sqR; rw [← absR_mul]; exact absR_of_nonneg (sq_nonneg x)
public theorem sqR_le_sqR_of_absR_le {a b : R} (h : absR a ≤ absR b) : sqR a ≤ sqR b := by
  rw [← absR_sq a, ← absR_sq b]; unfold sqR
  exact le_trans (mul_le_mul_of_nonneg_left h (absR_nonneg a))
    (mul_le_mul_of_nonneg_right h (absR_nonneg b))
public theorem le_of_sqR_le {a b : R} (hb : 0 ≤ b) (hsq : sqR a ≤ sqR b) : a ≤ b := by
  by_cases hle : a ≤ b
  · exact hle
  · exfalso
    have hba : b < a := r_lt_of_not_le hle
    have ha : 0 < a := r_lt_of_le_of_lt hb hba
    have hab : 0 < a + b := r_lt_of_lt_of_le (by rwa [add_zero] : (0 : R) < a + 0)
      (add_le_add_left hb a)
    have hm := mul_pos (r_sub_pos hba) hab
    rw [← r_sq_sub_sq a b] at hm
    exact r_not_le_of_lt (r_lt_of_sub_pos hm) hsq
public theorem sqR_sub_absR_le (x y : R) :
    absR (sqR y - sqR x) ≤ (ofRat 2 * absR x + absR (y - x)) * absR (y - x) := by
  rw [r_sq_sub_sq y x, absR_mul]
  have hyx : absR (y + x) ≤ ofRat 2 * absR x + absR (y - x) := by
    rw [show y + x = ofRat 2 * x + (y - x) by
      rw [r_two_mul, sub_eq_add_neg,
        show x + x + (y + -x) = y + x + (x + -x) by ac_rfl, add_neg_cancel, add_zero]]
    have ht := absR_triangle (ofRat 2 * x) (y - x)
    rwa [absR_mul, absR_of_nonneg (le_of_lt ofRat_two_pos)] at ht
  rw [mul_comm (absR (y - x)) (absR (y + x))]
  exact mul_le_mul_of_nonneg_right hyx (absR_nonneg (y - x))

public theorem ofRat_abs (q : Rat) : ofRat (R := R) q.abs = absR (ofRat q) := by
  rw [rat_abs_eq]; by_cases h : (0 : Rat) ≤ q
  · simp only [h, ↓reduceIte]; rw [absR_of_nonneg (ofRat_nonneg h)]
  · simp only [h, ↓reduceIte]
    have hnp : ofRat (R := R) q ≤ 0 := by
      rw [← ofRat_zero (R := R)]; exact ofRat_le (Rat.le_of_lt (Rat.not_le.mp h))
    rw [absR_of_nonpos hnp, ofRat_neg]
public theorem ofRat_sq (q : Rat) : ofRat (R := R) (ratSq q) = sqR (ofRat q) := ofRat_mul q q
public theorem ofRat_posPart (q : Rat) : ofRat (R := R) (ratPosPart q) = posPartR (ofRat q) := by
  unfold ratPosPart posPartR; by_cases h : (0 : Rat) ≤ q
  · simp [h, ofRat_nonneg (R := R) h]
  · have hR : ¬((0 : R) ≤ ofRat q) := fun hr =>
      h ((ofRat_le_iff (R := R)).mp (by rwa [ofRat_zero]))
    simp [h, hR, ofRat_zero]
public theorem ofRat_negPart (q : Rat) : ofRat (R := R) (ratNegPart q) = negPartR (ofRat q) := by
  unfold ratNegPart negPartR; by_cases h : q ≤ 0
  · have hR : ofRat (R := R) q ≤ 0 := by rw [← ofRat_zero (R := R)]; exact ofRat_le h
    simp [h, hR, ofRat_neg]
  · have hR : ¬(ofRat (R := R) q ≤ 0) := fun hr =>
      h ((ofRat_le_iff (R := R)).mp (by rwa [ofRat_zero]))
    simp [h, hR, ofRat_zero]
public theorem posPartR_sub_negPartR (x : R) : posPartR x - negPartR x = x := by
  unfold posPartR negPartR
  by_cases h1 : (0 : R) ≤ x <;> by_cases h2 : x ≤ 0
  · have hx0 : x = 0 := le_antisymm h2 h1
    subst hx0; simp [r_neg_zero, r_sub_zero]
  · simp [h1, h2, r_sub_zero]
  · simp [h1, h2, r_zero_sub, r_neg_neg]
  · exact False.elim ((le_total (0 : R) x).elim h1 h2)
public theorem posPartR_add_negPartR (x : R) : posPartR x + negPartR x = absR x := by
  unfold posPartR negPartR absR
  by_cases h1 : (0 : R) ≤ x <;> by_cases h2 : x ≤ 0
  · have hx0 : x = 0 := le_antisymm h2 h1
    subst hx0; simp [r_neg_zero, add_zero]
  · simp [h1, h2, add_zero]
  · simp [h1, h2, zero_add]
  · exact False.elim ((le_total (0 : R) x).elim h1 h2)
public theorem posPartR_sub_absR_le (x y : R) : absR (posPartR y - posPartR x) ≤ absR (y - x) := by
  unfold posPartR; rw [absR_le_iff]
  by_cases hy : (0 : R) ≤ y <;> by_cases hx : (0 : R) ≤ x <;> simp only [hy, hx, ↓reduceIte]
  · exact ⟨r_neg_le_iff.mp (neg_le_absR (y - x)), le_absR (y - x)⟩
  · rw [r_sub_zero]
    have hxle : x ≤ 0 := le_of_lt (r_lt_of_not_le hx)
    have hyle : y ≤ y - x := r_le_sub_iff.mpr (by
      have h := add_le_add_left hxle y; rwa [add_zero] at h)
    exact ⟨le_trans (r_neg_np (absR_nonneg (y - x))) hy, le_trans hyle (le_absR (y - x))⟩
  · rw [r_zero_sub]
    have hyle : y ≤ 0 := le_of_lt (r_lt_of_not_le hy)
    have hxle : x ≤ -(y - x) := by
      rw [r_neg_sub]; exact r_le_sub_iff.mpr (by
        have h := add_le_add_left hyle x; rwa [add_zero] at h)
    exact ⟨r_neg_le_neg (le_trans hxle (neg_le_absR (y - x))),
      le_trans (r_neg_np hx) (absR_nonneg (y - x))⟩
  · rw [r_sub_self]
    exact ⟨r_neg_np (absR_nonneg (y - x)), absR_nonneg (y - x)⟩
public theorem negPartR_sub_absR_le (x y : R) : absR (negPartR y - negPartR x) ≤ absR (y - x) := by
  rw [r_negPart_eq_posPart_neg, r_negPart_eq_posPart_neg]
  have h := posPartR_sub_absR_le (-x) (-y)
  rwa [show -y - -x = -(y - x) by
    rw [sub_eq_add_neg, r_neg_neg, sub_eq_add_neg, r_neg_add, r_neg_neg, add_comm],
    absR_neg] at h
public theorem asym_l1_decomp (lp ln z : R) :
    lp * posPartR z + ln * negPartR z =
      ((lp + ln) / ofRat 2) * absR z + ((lp - ln) / ofRat 2) * z := by
  have h2ne : ofRat (R := R) 2 ≠ 0 := r_ne_of_gt (ofRat_two_pos (R := R))
  apply mul_right_cancel h2ne
  have hA : ((lp + ln) / ofRat 2) * absR z * ofRat 2 = (lp + ln) * absR z := by
    rw [show ((lp + ln) / ofRat 2) * absR z * ofRat 2 =
      (((lp + ln) / ofRat 2) * ofRat 2) * absR z by ac_rfl, div_mul_cancel h2ne]
  have hB : ((lp - ln) / ofRat 2) * z * ofRat 2 = (lp - ln) * z := by
    rw [show ((lp - ln) / ofRat 2) * z * ofRat 2 =
      (((lp - ln) / ofRat 2) * ofRat 2) * z by ac_rfl, div_mul_cancel h2ne]
  have hA_eq : (lp + ln) * absR z = (lp + ln) * (posPartR z + negPartR z) :=
    congrArg ((lp + ln) * ·) (posPartR_add_negPartR z).symm
  have hB_eq : (lp - ln) * z = (lp - ln) * (posPartR z - negPartR z) :=
    congrArg ((lp - ln) * ·) (posPartR_sub_negPartR z).symm
  rw [right_distrib, right_distrib, hA, hB, hA_eq, hB_eq, r_mul_two, r_mul_two,
    right_distrib, left_distrib, left_distrib, r_sub_mul, r_mul_sub, r_mul_sub]
  simp only [sub_eq_add_neg, r_neg_add, r_neg_neg]
  generalize posPartR z = p; generalize negPartR z = n
  rw [show lp * p + lp * n + (ln * p + ln * n) + (lp * p + -(lp * n) + (-(ln * p) + ln * n)) =
      (lp * p + lp * p + (ln * n + ln * n)) + ((lp * n + -(lp * n)) + (ln * p + -(ln * p))) by
        ac_rfl,
    add_neg_cancel, add_neg_cancel, add_zero, add_zero]

public theorem minR_le_left (a b : R) : minR a b ≤ a := by
  unfold minR; split
  · exact le_refl a
  · exact le_of_lt (r_lt_of_not_le ‹_›)
public theorem minR_le_right (a b : R) : minR a b ≤ b := by
  unfold minR; split
  · assumption
  · exact le_refl b
public theorem lt_minR {a b c : R} (ha : c < a) (hb : c < b) : c < minR a b := by
  unfold minR; split <;> assumption
public theorem le_maxR_left (a b : R) : a ≤ maxR a b := by
  unfold maxR; split
  · assumption
  · exact le_refl a
public theorem le_maxR_right (a b : R) : b ≤ maxR a b := by
  unfold maxR; split
  · exact le_refl b
  · exact le_of_lt (r_lt_of_not_le ‹_›)
public theorem maxR_lt {a b c : R} (ha : a < c) (hb : b < c) : maxR a b < c := by
  unfold maxR; split <;> assumption
public theorem le_of_forall_pos_lt {a b : R} (h : ∀ ε : R, 0 < ε → a < b + ε) : a ≤ b := by
  by_cases hle : a ≤ b
  · exact hle
  · exfalso
    have hlt := h (a - b) (r_sub_pos (r_lt_of_not_le hle))
    rw [add_comm, r_sub_add_cancel] at hlt
    exact r_not_le_of_lt hlt (le_refl a)
public theorem sqR_convex_comb (t a b : R) :
    sqR ((ofRat 1 - t) * a + t * b) =
      (ofRat 1 - t) * sqR a + t * sqR b - t * (ofRat 1 - t) * sqR (b - a) := by
  generalize hs : ofRat (R := R) 1 - t = s
  have hst : s + t = ofRat 1 := by rw [← hs, r_sub_add_cancel]
  have hs2 : sqR s = s - t * s := by
    unfold sqR
    rw [show s * s = s * (ofRat 1 - t) by rw [hs], r_mul_sub, mul_one, mul_comm s t]
  have ht2 : sqR t = t - t * s := by
    unfold sqR
    rw [show t * t = t * (ofRat 1 - s) by rw [← hst, add_comm, r_add_sub_cancel],
      r_mul_sub, mul_one]
  rw [r_sq_add, r_sq_sub]
  have h1 : sqR (s * a) = sqR s * sqR a := by unfold sqR; ac_rfl
  have h2 : sqR (t * b) = sqR t * sqR b := by unfold sqR; ac_rfl
  rw [h1, h2, hs2, ht2, r_sub_mul, r_sub_mul, left_distrib, r_mul_sub,
    show t * s * (ofRat 2 * b * a) = ofRat 2 * (s * a) * (t * b) by ac_rfl]
  simp only [sub_eq_add_neg, r_neg_add, r_neg_neg]
  ac_rfl

/-! ### `finSumR`, `rangeSumR`, Partition, & Cauchy–Schwarz in `R` -/

private theorem foldlR_add_shift {α : Type} (l : List α) (f : α → R) (init : R) :
    l.foldl (fun acc x => acc + f x) init = init + l.foldl (fun acc x => acc + f x) 0 := by
  induction l generalizing init with
  | nil => simp [add_zero]
  | cons a t ih =>
    simp only [List.foldl_cons]; rw [ih (init + f a), ih (0 + f a), zero_add, add_assoc]

private theorem foldlR_add_congr {α : Type} (l : List α) (f g : α → R) (h : ∀ x ∈ l, f x = g x) :
    l.foldl (fun acc x => acc + f x) 0 = l.foldl (fun acc x => acc + g x) 0 := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    simp only [List.foldl_cons]
    rw [foldlR_add_shift t f, foldlR_add_shift t g, h a List.mem_cons_self,
      ih (fun x hx => h x (List.mem_cons_of_mem a hx))]

private theorem foldlR_add_le {α : Type} (l : List α) (f g : α → R) (h : ∀ x ∈ l, f x ≤ g x) :
    l.foldl (fun acc x => acc + f x) 0 ≤ l.foldl (fun acc x => acc + g x) 0 := by
  induction l with
  | nil => exact le_refl 0
  | cons a t ih =>
    simp only [List.foldl_cons]; rw [foldlR_add_shift t f, foldlR_add_shift t g, zero_add, zero_add]
    exact r_add_le_add (h a List.mem_cons_self) (ih (fun x hx => h x (List.mem_cons_of_mem a hx)))

private theorem foldlR_add_add {α : Type} (l : List α) (f g : α → R) :
    l.foldl (fun acc x => acc + (f x + g x)) 0 =
      l.foldl (fun acc x => acc + f x) 0 + l.foldl (fun acc x => acc + g x) 0 := by
  induction l with
  | nil => simp [add_zero]
  | cons a t ih =>
    simp only [List.foldl_cons]
    rw [foldlR_add_shift t (fun x => f x + g x), foldlR_add_shift t f, foldlR_add_shift t g, ih,
      zero_add, zero_add, zero_add]
    ac_rfl

private theorem foldlR_add_mul_left {α : Type} (l : List α) (c : R) (f : α → R) :
    l.foldl (fun acc x => acc + c * f x) 0 = c * l.foldl (fun acc x => acc + f x) 0 := by
  induction l with
  | nil => simp [mul_zero]
  | cons a t ih =>
    simp only [List.foldl_cons]
    rw [foldlR_add_shift t (fun x => c * f x), foldlR_add_shift t f, ih, zero_add, zero_add,
      left_distrib]

private theorem foldlR_add_const {α : Type} (l : List α) (c : R) :
    l.foldl (fun acc (_ : α) => acc + c) 0 = ofRat (l.length : Rat) * c := by
  induction l with
  | nil =>
    simp only [List.foldl_nil, List.length_nil]
    rw [show ((0 : Nat) : Rat) = 0 from rfl, ofRat_zero, zero_mul]
  | cons _ t ih =>
    simp only [List.foldl_cons, List.length_cons]
    rw [foldlR_add_shift, ih, Rat.natCast_add, ofRat_add, zero_add,
      show ((1 : Nat) : Rat) = 1 from rfl, right_distrib, one_mul, add_comm]

private theorem foldlR_add_ite_eq {α : Type} [DecidableEq α] (l : List α) (j : α)
    (hnodup : l.Nodup) (v : R) :
    l.foldl (fun acc x => acc + if x = j then v else 0) 0 = if j ∈ l then v else 0 := by
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [List.foldl_cons, List.mem_cons]; rw [foldlR_add_shift]
    have hcons := List.nodup_cons.mp hnodup; rw [ih hcons.2]
    by_cases haj : a = j
    · subst haj; simp only [↓reduceIte, hcons.1, or_false, zero_add, add_zero]
    · have hne : j ≠ a := fun h => haj h.symm
      simp only [haj, hne, ↓reduceIte, false_or, zero_add]

private theorem foldlR_ofRat {α : Type} (l : List α) (f : α → Rat) :
    l.foldl (fun acc x => acc + ofRat (R := R) (f x)) 0 =
      ofRat (R := R) (l.foldl (fun acc x => acc + f x) 0) := by
  induction l with
  | nil => simp [ofRat_zero]
  | cons a t ih =>
    simp only [List.foldl_cons]; rw [foldlR_add_shift t (fun x => ofRat (f x)), ih]
    have hRat : ∀ (l' : List α) (init : Rat),
        l'.foldl (fun acc x => acc + f x) init = init + l'.foldl (fun acc x => acc + f x) 0 := by
      intro l'; induction l' with
      | nil => intro init; simp only [List.foldl_nil, Rat.add_zero]
      | cons b ts iht =>
        intro init; simp only [List.foldl_cons]
        rw [iht (init + f b), iht (0 + f b), Rat.zero_add, Rat.add_assoc]
    rw [hRat t (0 + f a), Rat.zero_add, ofRat_add, zero_add]

public theorem finSumR_congr {n : Nat} {f g : Fin n → R} (h : ∀ i, f i = g i) :
    finSumR f = finSumR g := foldlR_add_congr (List.finRange n) f g (fun x _ => h x)
public theorem finSumR_le {n : Nat} {f g : Fin n → R} (h : ∀ i, f i ≤ g i) :
    finSumR f ≤ finSumR g := foldlR_add_le (List.finRange n) f g (fun x _ => h x)
public theorem finSumR_add {n : Nat} (f g : Fin n → R) :
    finSumR (fun i => f i + g i) = finSumR f + finSumR g := foldlR_add_add (List.finRange n) f g
public theorem finSumR_mul_left {n : Nat} (c : R) (f : Fin n → R) :
    finSumR (fun i => c * f i) = c * finSumR f := foldlR_add_mul_left (List.finRange n) c f
public theorem finSumR_const {n : Nat} (c : R) :
    finSumR (fun (_ : Fin n) => c) = ofRat (n : Rat) * c := by
  unfold finSumR; rw [foldlR_add_const, List.length_finRange]
public theorem finSumR_zero {n : Nat} : finSumR (fun (_ : Fin n) => (0 : R)) = 0 := by
  rw [finSumR_const, mul_zero]
public theorem finSumR_nonneg {n : Nat} {f : Fin n → R} (h : ∀ i, 0 ≤ f i) : 0 ≤ finSumR f := by
  rw [← finSumR_zero (R := R) (n := n)]; exact finSumR_le h
public theorem finSumR_sub {n : Nat} (f g : Fin n → R) :
    finSumR (fun i => f i - g i) = finSumR f - finSumR g := by
  rw [finSumR_congr (g := fun i => f i + (-ofRat 1) * g i)
      (fun i => by rw [neg_mul, one_mul, sub_eq_add_neg]),
    finSumR_add, finSumR_mul_left, neg_mul, one_mul, sub_eq_add_neg]
public theorem finSumR_ite_eq {n : Nat} (j : Fin n) (v : R) :
    finSumR (fun i => if i = j then v else 0) = v := by
  unfold finSumR; rw [foldlR_add_ite_eq (List.finRange n) j (List.nodup_finRange n) v]
  simp [List.mem_finRange]
public theorem finSumR_swap {m n : Nat} (f : Fin m → Fin n → R) :
    finSumR (fun i => finSumR (fun j => f i j)) = finSumR (fun j => finSumR (fun i => f i j)) := by
  have aux : ∀ (l : List (Fin m)),
      l.foldl (fun acc i => acc + finSumR (fun j => f i j)) 0 =
        finSumR (fun j => l.foldl (fun acc i => acc + f i j) 0) := by
    intro l; induction l with
    | nil => simp only [List.foldl_nil]; exact finSumR_zero.symm
    | cons a t ih =>
      simp only [List.foldl_cons]; rw [foldlR_add_shift, ih]
      have h2 : finSumR (fun j => t.foldl (fun acc i => acc + f i j) (0 + f a j)) =
          finSumR (fun j => f a j + t.foldl (fun acc i => acc + f i j) 0) :=
        finSumR_congr fun j => by rw [foldlR_add_shift, zero_add]
      rw [h2, finSumR_add, zero_add]
  exact aux (List.finRange m)
public theorem finSumR_le_of_nonneg_single {n : Nat} {f : Fin n → R} (h : ∀ i, 0 ≤ f i)
    (j : Fin n) : f j ≤ finSumR f := by
  rw [← finSumR_ite_eq j (f j)]
  refine finSumR_le fun i => ?_
  by_cases hij : i = j
  · subst hij; simp [le_refl]
  · simp [hij, h i]
public theorem finSumR_absR_le {n : Nat} (f : Fin n → R) :
    absR (finSumR f) ≤ finSumR (fun i => absR (f i)) := by
  rw [absR_le_iff]; refine ⟨?_, finSumR_le fun i => le_absR (f i)⟩
  have hneg : -finSumR (fun i => absR (f i)) = finSumR (fun i => -absR (f i)) := by
    have h1 := finSumR_mul_left (-ofRat (R := R) 1) (fun i => absR (f i))
    rw [neg_mul, one_mul] at h1
    rw [← h1]; exact finSumR_congr fun i => by rw [neg_mul, one_mul]
  rw [hneg]; exact finSumR_le fun i => r_neg_le_iff.mp (neg_le_absR (f i))
public theorem ofRat_finSum {n : Nat} (f : Fin n → Rat) :
    ofRat (R := R) (finSum f) = finSumR (fun i => ofRat (f i)) :=
  (foldlR_ofRat (List.finRange n) f).symm
public theorem ofRat_normSq {n : Nat} (u : RVec n) :
    ofRat (R := R) (normSq u) = normSqR (fun i => ofRat (u i)) := by
  unfold normSq normSqR; rw [ofRat_finSum]; exact finSumR_congr fun i => ofRat_sq (u i)
public theorem ofRat_rangeSum {p : Nat} (g0 g1 : Nat) (f : Fin p → Rat) :
    ofRat (R := R) (rangeSum g0 g1 f) = rangeSumR g0 g1 (fun i => ofRat (f i)) := by
  unfold rangeSum rangeSumR; rw [ofRat_finSum]
  refine finSumR_congr fun j => ?_; split <;> simp [ofRat_zero]
public theorem rangeSumR_congr {p g0 g1 : Nat} {f h : Fin p → R}
    (heq : ∀ j : Fin p, g0 ≤ j.val → j.val < g1 → f j = h j) :
    rangeSumR g0 g1 f = rangeSumR g0 g1 h :=
  finSumR_congr fun j => by by_cases hr : g0 ≤ j.val ∧ j.val < g1 <;> simp [hr, heq]
public theorem rangeSumR_le {p g0 g1 : Nat} {f h : Fin p → R}
    (hle : ∀ j : Fin p, g0 ≤ j.val → j.val < g1 → f j ≤ h j) :
    rangeSumR g0 g1 f ≤ rangeSumR g0 g1 h :=
  finSumR_le fun j => by
    by_cases hr : g0 ≤ j.val ∧ j.val < g1
    · simp only [hr]; exact hle j hr.1 hr.2
    · simp [hr, le_refl]
public theorem rangeSumR_nonneg {p g0 g1 : Nat} {f : Fin p → R}
    (hnn : ∀ j : Fin p, g0 ≤ j.val → j.val < g1 → 0 ≤ f j) : 0 ≤ rangeSumR g0 g1 f :=
  finSumR_nonneg fun j => by
    by_cases hr : g0 ≤ j.val ∧ j.val < g1
    · simp only [hr]; exact hnn j hr.1 hr.2
    · simp [hr, le_refl]
public theorem rangeSumR_add {p g0 g1 : Nat} (f h : Fin p → R) :
    rangeSumR g0 g1 (fun j => f j + h j) = rangeSumR g0 g1 f + rangeSumR g0 g1 h := by
  unfold rangeSumR; rw [← finSumR_add]; exact finSumR_congr fun j => by split <;> simp [add_zero]
public theorem rangeSumR_sub {p g0 g1 : Nat} (f h : Fin p → R) :
    rangeSumR g0 g1 (fun j => f j - h j) = rangeSumR g0 g1 f - rangeSumR g0 g1 h := by
  unfold rangeSumR; rw [← finSumR_sub]; exact finSumR_congr fun j => by split <;> simp [r_sub_zero]
public theorem rangeSumR_mul_left {p g0 g1 : Nat} (c : R) (f : Fin p → R) :
    rangeSumR g0 g1 (fun j => c * f j) = c * rangeSumR g0 g1 f := by
  unfold rangeSumR; rw [← finSumR_mul_left]
  exact finSumR_congr fun j => by split <;> simp [mul_zero]
public theorem rangeSumR_le_of_nonneg_single {p g0 g1 : Nat} {f : Fin p → R}
    (hnn : ∀ j : Fin p, g0 ≤ j.val → j.val < g1 → 0 ≤ f j)
    {j : Fin p} (hj1 : g0 ≤ j.val) (hj2 : j.val < g1) : f j ≤ rangeSumR g0 g1 f := by
  unfold rangeSumR
  have h1 := finSumR_le_of_nonneg_single
    (f := fun k : Fin p => if g0 ≤ k.val ∧ k.val < g1 then f k else 0)
    (fun k => by
      by_cases hr : g0 ≤ k.val ∧ k.val < g1
      · simp only [hr]; exact hnn k hr.1 hr.2
      · simp [hr, le_refl]) j
  simpa [hj1, hj2] using h1
public theorem normSqR_nonneg {n : Nat} (u : Fin n → R) : 0 ≤ normSqR u :=
  finSumR_nonneg fun i => sq_nonneg (u i)

public theorem partition_unique_blockR :
    ∀ (m : Nat) (ptr : Fin (m + 1) → Nat),
      (∀ g : Fin m, ptr g.castSucc < ptr g.succ) →
      ∀ x : Nat, ptr ⟨0, Nat.zero_lt_succ m⟩ ≤ x → x < ptr ⟨m, Nat.lt_succ_self m⟩ →
        ∃ g : Fin m, ptr g.castSucc ≤ x ∧ x < ptr g.succ ∧
          ∀ g' : Fin m, (ptr g'.castSucc ≤ x ∧ x < ptr g'.succ) → g' = g
  | 0, _, _, _, h0, h1 => False.elim (Nat.not_lt.mpr h0 h1)
  | m + 1, ptr, hmono, x, h0, h1 => by
    have hle_chain : ∀ a b : Fin (m + 2), a.val ≤ b.val → ptr a ≤ ptr b :=
      fun _ _ hab => fin_mono_of_adj ptr (fun g => Nat.le_of_lt (hmono g)) hab
    have hm2 : m < m + 2 := Nat.lt_succ_of_lt (Nat.lt_succ_self m)
    by_cases hlast : ptr ⟨m, hm2⟩ ≤ x
    · refine ⟨⟨m, Nat.lt_succ_self m⟩, hlast, h1, fun g' hg' => Fin.ext ?_⟩
      dsimp only; by_cases heq : g'.val = m
      · exact heq
      · exfalso
        have hlt : g'.val < m := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp g'.isLt) heq
        have hp := hle_chain g'.succ ⟨m, hm2⟩ (Nat.succ_le_of_lt hlt)
        exact Nat.not_lt.mpr (Nat.le_trans hp hlast) hg'.2
    · rcases partition_unique_blockR m (fun i => ptr i.castSucc) (fun g => hmono g.castSucc) x h0
        (Nat.lt_of_not_ge hlast) with ⟨g, hg1, hg2, huniq⟩
      refine ⟨g.castSucc, hg1, hg2, fun g' hg' => ?_⟩
      by_cases hgm : g'.val < m
      · exact Fin.ext (by simpa using congrArg Fin.val (huniq ⟨g'.val, hgm⟩ hg'))
      · have heq : g' = ⟨m, Nat.lt_succ_self m⟩ :=
          Fin.ext (Nat.le_antisymm (Nat.lt_succ_iff.mp g'.isLt) (Nat.le_of_not_lt hgm))
        subst heq; exact False.elim (hlast hg'.1)

public theorem finSumR_rangeSumR_partition {p m : Nat} (ptr : Fin (m + 1) → Nat)
    (h0 : ptr ⟨0, Nat.zero_lt_succ m⟩ = 0) (hp : ptr ⟨m, Nat.lt_succ_self m⟩ = p)
    (hmono : ∀ g : Fin m, ptr g.castSucc < ptr g.succ) (f : Fin p → R) :
    finSumR (fun g : Fin m => rangeSumR (ptr g.castSucc) (ptr g.succ) f) = finSumR f := by
  unfold rangeSumR; rw [finSumR_swap]; refine finSumR_congr fun j => ?_
  have ⟨g0, hg1, hg2, huniq⟩ := partition_unique_blockR m ptr hmono j.val
    (by rw [h0]; exact Nat.zero_le _) (by rw [hp]; exact j.isLt)
  refine (finSumR_congr fun g => ?_).trans (finSumR_ite_eq g0 (f j))
  by_cases hg : g = g0
  · rw [hg, ite_eq_left ⟨hg1, hg2⟩, ite_eq_left rfl]
  · rw [ite_eq_right (fun h => hg (huniq g h)), ite_eq_right hg]

/-- Cauchy–Schwarz inequality in any `ArchimedeanField R`: `(⟨u, v⟩)² ≤ ‖u‖₂² · ‖v‖₂²`. -/
public theorem cauchy_schwarz_sqR {n : Nat} (u v : Fin n → R) :
    sqR (dotR u v) ≤ normSqR u * normSqR v := by
  by_cases hu : normSqR u = 0
  · have hzero : ∀ i : Fin n, u i = 0 := fun i => sqR_eq_zero_iff.mp (by
      unfold normSqR at hu
      have h1 := finSumR_le_of_nonneg_single (fun k => sq_nonneg (u k)) i
      rw [hu] at h1; exact le_antisymm h1 (sq_nonneg (u i)))
    have hdot : dotR u v = 0 := by
      unfold dotR
      rw [finSumR_congr (g := fun _ => (0 : R)) (fun i => by rw [hzero i, zero_mul]), finSumR_zero]
    rw [hdot, hu]; unfold sqR; rw [mul_zero, zero_mul]; exact le_refl 0
  · let t : R := dotR u v / normSqR u
    have hnn : 0 ≤ normSqR (fun i => v i - t * u i) := normSqR_nonneg _
    have hexp : normSqR (fun i => v i - t * u i) =
        normSqR v - ofRat 2 * t * dotR u v + sqR t * normSqR u := by
      unfold normSqR dotR
      rw [finSumR_congr (g := fun i => sqR (v i) + ((-(ofRat 2 * t)) * (u i * v i) +
        sqR t * sqR (u i))) (fun i => by
          rw [r_sq_sub]
          have h1 : sqR (t * u i) = sqR t * sqR (u i) := by unfold sqR; ac_rfl
          have h2 : ofRat 2 * v i * (t * u i) = ofRat 2 * t * (u i * v i) := by ac_rfl
          rw [h1, h2, sub_eq_add_neg, neg_mul, add_assoc]),
        finSumR_add, finSumR_add, finSumR_mul_left, finSumR_mul_left,
        neg_mul, ← add_assoc, ← sub_eq_add_neg]
    rw [hexp] at hnn
    have hmul := mul_le_mul_of_nonneg_right hnn (normSqR_nonneg u)
    have ht : t * normSqR u = dotR u v := div_mul_cancel hu
    unfold sqR at hmul ⊢
    have hsq : t * t * normSqR u * normSqR u = dotR u v * dotR u v := by
      rw [show t * t * normSqR u * normSqR u = (t * normSqR u) * (t * normSqR u) by ac_rfl, ht]
    have hlin : ofRat 2 * t * dotR u v * normSqR u = ofRat 2 * (dotR u v * dotR u v) := by
      rw [show ofRat 2 * t * dotR u v * normSqR u = ofRat 2 * (t * normSqR u) * dotR u v by ac_rfl,
        ht, mul_assoc]
    rw [zero_mul, right_distrib, r_sub_mul, hlin, hsq, r_two_mul,
      show normSqR v * normSqR u - (dotR u v * dotR u v + dotR u v * dotR u v) +
        dotR u v * dotR u v = normSqR u * normSqR v - dotR u v * dotR u v by
          rw [sub_eq_add_neg, r_neg_add, mul_comm (normSqR v) (normSqR u),
            show normSqR u * normSqR v + (-(dotR u v * dotR u v) + -(dotR u v * dotR u v)) +
              dotR u v * dotR u v = normSqR u * normSqR v + -(dotR u v * dotR u v) +
              (-(dotR u v * dotR u v) + dotR u v * dotR u v) by ac_rfl,
            neg_add_cancel, add_zero, ← sub_eq_add_neg]] at hmul
    exact r_le_of_sub_nn hmul

public theorem rangeSumR_cauchy_schwarz {p : Nat} (g0 g1 : Nat) (u v : Fin p → R) :
    sqR (rangeSumR g0 g1 (fun j => u j * v j)) ≤
      rangeSumR g0 g1 (fun j => sqR (u j)) * rangeSumR g0 g1 (fun j => sqR (v j)) := by
  let u' : Fin p → R := fun j => if g0 ≤ j.val ∧ j.val < g1 then u j else 0
  let v' : Fin p → R := fun j => if g0 ≤ j.val ∧ j.val < g1 then v j else 0
  have hcs := cauchy_schwarz_sqR u' v'
  have hd : dotR u' v' = rangeSumR g0 g1 (fun j => u j * v j) :=
    finSumR_congr fun j => by dsimp only [u', v']; split <;> simp [mul_zero]
  have hu : normSqR u' = rangeSumR g0 g1 (fun j => sqR (u j)) :=
    finSumR_congr fun j => by dsimp only [u']; unfold sqR; split <;> simp [mul_zero]
  have hv : normSqR v' = rangeSumR g0 g1 (fun j => sqR (v j)) :=
    finSumR_congr fun j => by dsimp only [v']; unfold sqR; split <;> simp [mul_zero]
  rwa [hd, hu, hv] at hcs

/-! ## 3. Archimedean Rational Density (`exists_rat_between`, Box & `MinEffectFeas`) -/

/-- For any `ε > 0` in `R`, there exists `n > 0` with `ofRat (1 / n) < ε`. -/
public theorem exists_nat_inv_lt {ε : R} (hε : 0 < ε) :
    ∃ n : Nat, 0 < n ∧ ofRat (R := R) (1 / (n : Rat)) < ε := by
  rcases archimedean (ofRat (R := R) 1 / ε) with ⟨N, hN⟩
  have hinv_pos : (0 : R) < ofRat 1 / ε := div_pos zero_lt_one hε
  have hN_posR : (0 : R) < ofRat (N : Rat) := r_lt_trans hinv_pos hN
  have hN_pos : 0 < N := by
    by_cases h0 : N = 0
    · subst h0; rw [show ((0 : Nat) : Rat) = 0 from rfl, ofRat_zero] at hN_posR
      exact False.elim (r_not_le_of_lt hN_posR (le_refl 0))
    · exact Nat.pos_of_ne_zero h0
  refine ⟨N, hN_pos, ?_⟩
  have hNq : (N : Rat) ≠ 0 := Rat.ne_of_gt (Rat.natCast_pos.mpr hN_pos)
  rw [ofRat_div 1 (N : Rat) hNq, div_lt_iff hN_posR]
  have h1 := (div_lt_iff hε).mp hN; rwa [mul_comm] at h1

private theorem exists_int_bracket (x : R) :
    ∃ k : Int, ofRat (R := R) ((k - 1 : Int) : Rat) ≤ x ∧ x < ofRat (R := R) (k : Rat) := by
  rcases archimedean x with ⟨M1, hM1⟩
  rcases archimedean (-x) with ⟨M2, hM2⟩
  let M := M1 + M2
  have hlo : ofRat (R := R) ((-(M : Int) : Int) : Rat) < x := by
    rw [Rat.intCast_neg, Rat.intCast_natCast, ofRat_neg]
    have hle := ofRat_le (R := R) (Rat.natCast_le_natCast.mpr (Nat.le_add_left M2 M1))
    have h := r_neg_lt_neg (r_lt_of_lt_of_le hM2 hle)
    rwa [r_neg_neg] at h
  have hhi : x < ofRat (R := R) ((M : Int) : Rat) := by
    rw [Rat.intCast_natCast]
    exact r_lt_of_lt_of_le hM1
      (ofRat_le (R := R) (Rat.natCast_le_natCast.mpr (Nat.le_add_right M1 M2)))
  have step_aux : ∀ (d : Nat) (a : Int),
      ofRat (R := R) (a : Rat) ≤ x → x < ofRat (R := R) ((a + (d : Int) : Int) : Rat) →
      ∃ k : Int, ofRat (R := R) ((k - 1 : Int) : Rat) ≤ x ∧ x < ofRat (R := R) (k : Rat) := by
    intro d; induction d with
    | zero =>
      intro a ha hb
      rw [Int.ofNat_zero, Int.add_zero] at hb
      exact False.elim (r_not_le_of_lt hb ha)
    | succ d ih =>
      intro a ha hb
      by_cases hmid : x < ofRat (R := R) ((a + 1 : Int) : Rat)
      · exact ⟨a + 1, by rwa [Int.add_sub_cancel], hmid⟩
      · exact ih (a + 1) (r_le_of_not_lt hmid)
          (by rwa [show (a + 1) + (d : Int) = a + ((d + 1 : Nat) : Int) by
            rw [Int.natCast_add, Int.natCast_one, Int.add_assoc, Int.add_comm (1 : Int)]])
  have h2M : ((2 * M : Nat) : Int) = (M : Int) + (M : Int) := by
    rw [Nat.two_mul, Int.natCast_add]
  exact step_aux (2 * M) (-(M : Int)) (le_of_lt hlo)
    (by rwa [show (-(M : Int)) + ((2 * M : Nat) : Int) = (M : Int) by
      rw [h2M, ← Int.add_assoc, Int.add_left_neg, Int.zero_add]])

/-- **Archimedean Rational Density (`ℚ` dense in `R`):** -/
public theorem exists_rat_between {a b : R} (h : a < b) :
    ∃ q : Rat, a < ofRat (R := R) q ∧ ofRat (R := R) q < b := by
  rcases exists_nat_inv_lt (R := R) (r_sub_pos h) with ⟨N, hNpos, hNlt⟩
  have hNq_pos : (0 : Rat) < (N : Rat) := Rat.natCast_pos.mpr hNpos
  have hNq_ne : (N : Rat) ≠ 0 := Rat.ne_of_gt hNq_pos
  have hNR_pos : (0 : R) < ofRat (N : Rat) := ofRat_pos hNq_pos
  rcases exists_int_bracket (ofRat (R := R) (N : Rat) * a) with ⟨k, hklo, hkhi⟩
  refine ⟨(k : Rat) / (N : Rat), ?_, ?_⟩
  · rw [ofRat_div (k : Rat) (N : Rat) hNq_ne, lt_div_iff hNR_pos, mul_comm]; exact hkhi
  · rw [ofRat_div (k : Rat) (N : Rat) hNq_ne, div_lt_iff hNR_pos]
    have hk_eq : ofRat (R := R) (k : Rat) = ofRat ((k - 1 : Int) : Rat) + ofRat 1 := by
      rw [← ofRat_add, Rat.intCast_sub]
      exact congrArg ofRat (by
        rw [show ((1 : Int) : Rat) = 1 from rfl, Rat.sub_eq_add_neg, Rat.add_assoc,
          Rat.neg_add_cancel, Rat.add_zero])
    have hinv_eq : ofRat (R := R) (1 / (N : Rat)) * ofRat (N : Rat) = ofRat 1 := by
      rw [← ofRat_mul, Rat.div_def, Rat.one_mul, Rat.inv_mul_cancel _ hNq_ne]
    have hmul := mul_lt_mul_of_pos_right hNlt hNR_pos
    rw [hinv_eq, r_sub_mul] at hmul
    rw [hk_eq]
    have hlo' : ofRat (R := R) ((k - 1 : Int) : Rat) + ofRat 1 ≤
        ofRat 1 + a * ofRat (N : Rat) := by
      rw [add_comm (ofRat (R := R) 1), mul_comm a]
      exact add_le_add_right hklo (ofRat 1)
    exact r_lt_of_le_of_lt hlo' (r_lt_sub_iff.mp hmul)

/-- **Box-Preserving Rational Approximation (`lo ≤ q ≤ hi`, `|ofRat q - x| < ε`):** -/
public theorem exists_rat_approx_in_box (lo hi : Rat) (x : R)
    (hlo : ofRat (R := R) lo ≤ x) (hhi : x ≤ ofRat (R := R) hi) {ε : R} (hε : 0 < ε) :
    ∃ q : Rat, lo ≤ q ∧ q ≤ hi ∧ absR (ofRat (R := R) q - x) < ε := by
  by_cases h1 : x = ofRat lo
  · refine ⟨lo, Rat.le_refl, (ofRat_le_iff (R := R)).mp (h1 ▸ hhi), ?_⟩
    rw [h1, r_sub_self, absR_zero]; exact hε
  · by_cases h2 : x = ofRat hi
    · refine ⟨hi, (ofRat_le_iff (R := R)).mp (h2 ▸ hlo), Rat.le_refl, ?_⟩
      rw [h2, r_sub_self, absR_zero]; exact hε
    · let a := maxR (ofRat (R := R) lo) (x - ε)
      let b := minR (ofRat (R := R) hi) (x + ε)
      have ha : a < x := maxR_lt (r_lt_of_le_of_ne hlo (Ne.symm h1))
        (r_sub_lt_iff.mpr (r_lt_add_pos hε))
      have hb : x < b := lt_minR (r_lt_of_le_of_ne hhi h2) (r_lt_add_pos hε)
      rcases exists_rat_between (R := R) (r_lt_trans ha hb) with ⟨q, hqa, hqb⟩
      have hlo_a := le_maxR_left (ofRat (R := R) lo) (x - ε)
      have hb_hi := minR_le_left (ofRat (R := R) hi) (x + ε)
      have hxe_a := le_maxR_right (ofRat (R := R) lo) (x - ε)
      have hb_xe := minR_le_right (ofRat (R := R) hi) (x + ε)
      refine ⟨q, Rat.le_of_lt ((ofRat_lt_iff (R := R)).mp (r_lt_of_le_of_lt hlo_a hqa)),
        Rat.le_of_lt ((ofRat_lt_iff (R := R)).mp (r_lt_of_lt_of_le hqb hb_hi)), ?_⟩
      rw [absR_lt_iff]
      refine ⟨r_lt_sub_iff.mpr ?_, r_sub_lt_iff.mpr ?_⟩
      · have h3 := r_lt_of_le_of_lt hxe_a hqa
        rwa [sub_eq_add_neg, add_comm] at h3
      · rw [add_comm]; exact r_lt_of_lt_of_le hqb hb_xe

/-- Extended-box (`Option Rat`) rational approximation for `UnifiedProb`. -/
public theorem exists_rat_approx_in_box_opt (lo hi : Option Rat) (x : R)
    (hlo : loSatR lo x) (hhi : hiSatR hi x) {ε : R} (hε : 0 < ε) :
    ∃ q : Rat, loSat lo q ∧ hiSat hi q ∧ absR (ofRat (R := R) q - x) < ε := by
  rcases archimedean x with ⟨M1, hM1⟩
  rcases archimedean (-x) with ⟨M2, hM2⟩
  let lo' : Rat := match lo with | some l => l | none => -((M2 : Rat) + 1)
  let hi' : Rat := match hi with | some h => h | none => (M1 : Rat) + 1
  have hlo' : ofRat (R := R) lo' ≤ x := by
    cases lo with
    | some l => exact hlo
    | none =>
      dsimp only [lo']; rw [ofRat_neg, ofRat_add]
      exact le_of_lt (r_neg_lt_iff.mpr (r_lt_trans hM2 (r_lt_add_pos (zero_lt_one (R := R)))))
  have hhi' : x ≤ ofRat (R := R) hi' := by
    cases hi with
    | some h => exact hhi
    | none =>
      dsimp only [hi']; rw [ofRat_add]
      exact le_of_lt (r_lt_trans hM1 (r_lt_add_pos (zero_lt_one (R := R))))
  rcases exists_rat_approx_in_box lo' hi' x hlo' hhi' hε with ⟨q, hql, hqh, hdist⟩
  refine ⟨q, ?_, ?_, hdist⟩
  · cases lo with
    | none => trivial
    | some _ => exact hql
  · cases hi with
    | none => trivial
    | some _ => exact hqh

private theorem exists_rat_approx_in_box_pos_min_effect (lo hi δ : Rat) (x : R)
    (hlo : ofRat (R := R) lo ≤ x) (hhi : x ≤ ofRat (R := R) hi)
    (hxpos : 0 < x) (hge : ofRat (R := R) δ ≤ x) {ε : R} (hε : 0 < ε) :
    ∃ q : Rat, lo ≤ q ∧ q ≤ hi ∧ 0 < q ∧ δ ≤ q ∧ absR (ofRat (R := R) q - x) < ε := by
  by_cases htop : x = ofRat hi
  · have hhi_pos : (0 : Rat) < hi :=
      (ofRat_lt_iff (R := R)).mp (by rw [ofRat_zero, ← htop]; exact hxpos)
    refine ⟨hi, (ofRat_le_iff (R := R)).mp (htop ▸ hlo), Rat.le_refl, hhi_pos,
      (ofRat_le_iff (R := R)).mp (htop ▸ hge), ?_⟩
    rw [htop, r_sub_self, absR_zero]; exact hε
  · let b := minR (ofRat (R := R) hi) (x + ε)
    rcases exists_rat_between (R := R)
        (lt_minR (r_lt_of_le_of_ne hhi htop) (r_lt_add_pos hε) : x < b) with
      ⟨q, hxq, hqb⟩
    have hb_hi := minR_le_left (ofRat (R := R) hi) (x + ε)
    have hb_xe := minR_le_right (ofRat (R := R) hi) (x + ε)
    refine ⟨q, (ofRat_le_iff (R := R)).mp (le_trans hlo (le_of_lt hxq)),
      Rat.le_of_lt ((ofRat_lt_iff (R := R)).mp (r_lt_of_lt_of_le hqb hb_hi)),
      (ofRat_lt_iff (R := R)).mp (by rw [ofRat_zero]; exact r_lt_trans hxpos hxq),
      (ofRat_le_iff (R := R)).mp (le_trans hge (le_of_lt hxq)), ?_⟩
    rw [absR_lt_iff]
    exact ⟨r_lt_trans (r_neg_neg_lt hε) (r_sub_pos hxq),
      r_sub_lt_iff.mpr (by rw [add_comm]; exact r_lt_of_lt_of_le hqb hb_xe)⟩

/-- **Support- & `MinEffectFeas`-Preserving Box Rational Approximation:**
Simultaneously preserves box bounds `[lo, hi]`, exact support (`q = 0 ↔ x = 0`), and minimum
effect size (`q = 0 ∨ δ ≤ q.abs`), while approximating `x` within `ε`. -/
public theorem exists_rat_approx_in_box_min_effect (lo hi δ : Rat) (_hδ : 0 ≤ δ) (x : R)
    (hlo : ofRat (R := R) lo ≤ x) (hhi : x ≤ ofRat (R := R) hi)
    (hme : x = 0 ∨ ofRat (R := R) δ ≤ absR x) {ε : R} (hε : 0 < ε) :
    ∃ q : Rat, lo ≤ q ∧ q ≤ hi ∧ (q = 0 ↔ x = 0) ∧ (q = 0 ∨ δ ≤ q.abs) ∧
      absR (ofRat (R := R) q - x) < ε := by
  by_cases hx0 : x = 0
  · subst hx0
    refine ⟨0, (ofRat_le_iff (R := R)).mp (by rw [ofRat_zero]; exact hlo),
      (ofRat_le_iff (R := R)).mp (by rw [ofRat_zero]; exact hhi),
      ⟨fun _ => rfl, fun _ => rfl⟩, Or.inl rfl, ?_⟩
    rw [ofRat_zero, r_sub_self, absR_zero]; exact hε
  · have hge : ofRat (R := R) δ ≤ absR x := hme.elim (fun h => absurd h hx0) id
    rcases le_total (0 : R) x with hxpos | hxneg
    · rw [absR_of_nonneg hxpos] at hge
      rcases exists_rat_approx_in_box_pos_min_effect lo hi δ x hlo hhi
          (r_lt_of_le_of_ne hxpos (Ne.symm hx0)) hge hε with
        ⟨q, h1, h2, hpos, h3, h4⟩
      have habs : q.abs = q := by rw [rat_abs_eq]; simp [Rat.le_of_lt hpos]
      exact ⟨q, h1, h2, ⟨fun h => absurd h (Rat.ne_of_gt hpos), fun h => absurd h hx0⟩,
        Or.inr (by rw [habs]; exact h3), h4⟩
    · rw [absR_of_nonpos hxneg] at hge
      have hlo' : ofRat (R := R) (-hi) ≤ -x := by rw [ofRat_neg]; exact r_neg_le_neg hhi
      have hhi' : -x ≤ ofRat (R := R) (-lo) := by rw [ofRat_neg]; exact r_neg_le_neg hlo
      rcases exists_rat_approx_in_box_pos_min_effect (-hi) (-lo) δ (-x) hlo' hhi'
          (r_neg_pos (r_lt_of_le_of_ne hxneg hx0)) hge hε
        with ⟨q, h1, h2, hpos, h3, h4⟩
      have habs : (-q).abs = q := by rw [rat_abs_neg, rat_abs_eq]; simp [Rat.le_of_lt hpos]
      have hlo_nq : lo ≤ -q := by have h := Rat.neg_le_neg h2; rwa [Rat.neg_neg] at h
      have hhi_nq : -q ≤ hi := by have h := Rat.neg_le_neg h1; rwa [Rat.neg_neg] at h
      have hnq_ne : -q ≠ 0 := fun h => Rat.ne_of_gt hpos (by
        have h0 := congrArg Neg.neg h; rwa [Rat.neg_neg, Rat.neg_zero] at h0)
      refine ⟨-q, hlo_nq, hhi_nq, ⟨fun h => absurd h hnq_ne, fun h => absurd h hx0⟩,
        Or.inr (by rw [habs]; exact h3), ?_⟩
      rw [ofRat_neg, show -ofRat (R := R) q - x = -(ofRat q - -x) by
        rw [sub_eq_add_neg, sub_eq_add_neg, r_neg_neg, r_neg_add], absR_neg]
      exact h4

end
end ArchimedeanField

/-! ## 4. `<= std3` Compile-Time Axiom Guards -/

#assert_std3 ArchimedeanField.asym_l1_decomp
#assert_std3 ArchimedeanField.sqR_convex_comb
#assert_std3 ArchimedeanField.cauchy_schwarz_sqR
#assert_std3 ArchimedeanField.rangeSumR_cauchy_schwarz
#assert_std3 ArchimedeanField.finSumR_rangeSumR_partition
#assert_std3 ArchimedeanField.exists_nat_inv_lt
#assert_std3 ArchimedeanField.exists_rat_between
#assert_std3 ArchimedeanField.exists_rat_approx_in_box
#assert_std3 ArchimedeanField.exists_rat_approx_in_box_opt
#assert_std3 ArchimedeanField.exists_rat_approx_in_box_min_effect

end LeanQbe.T.Examples.NumOpt.Spec
