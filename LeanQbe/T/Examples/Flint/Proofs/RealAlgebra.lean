/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Flint.Ref.Real
public import LeanQbe.T.Examples.Flint.Ref.Poly
import Init.Data.Rat.Lemmas
import Init.Grind.Ordered.Rat
import Init.Omega
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Native.Std3Guard

/-!
# Zero-Mathlib Real & Complex Algebraic Soundness Library (`Flint/Proofs/RealAlgebra.lean`)

Pure `<= std3`, `0`-`sorry` algebraic and analytic foundation over `Flint.Ref.Real` (`CReal`,
`CComplex`, `RatBall`, `RatBox`, `cSqrt`) and `Flint.Ref.Poly` (`FmpzPoly`, `FmpqPoly`,
`FmpzMpoly`, `FmpzMpolyQ`), underpinning Milestones 3 (`Poly`), 4 (`Qqbar`), and 5 (`Calcium`):

1. **Field, Integral Domain, Radical, & Enclosure Lemmas**:
   - `CReal.mul_eq_zero_iff`, `CComplex.cMul_eq_zero_iff`, `cSqrt_mul`
   - `CReal.inBall_not_zero`, `CComplex.inBox_not_zero`
2. **Polynomial & Multivariate Evaluation into `CReal` / `CComplex` + Ideal Soundness**:
   - `evalZPolyReal`, `evalZPolyComplex`, `evalQPolyReal`, `evalQPolyComplex`, `evalMpolyComplex`
   - Ring homomorphism lemmas (`normalise`, `add`, `sub`, `neg`, `scale`, `mul`, `ofRat`)
   - Univariate (`qPolyDivrem_eval_eq`) & multivariate (`mpolyDivremIdeal_eval_eq`) ideal
     reduction soundness, plus rational-function field soundness (`mpolyQEquiv_eval_eq`)
3. **Polynomial Lipschitz Continuity & Constructive Bisection IVT**:
   - `evalQPolyReal_lipschitz`, `poly_ivt_exists_root`, `poly_ivt_exists_root_rev`
4. **Synthetic Division, Root-Count Bound, Complete Factorization, & Vieta Theorem**:
   - `ruffiniReal` / `ruffiniComplex`, `evalRealPoly_factor_of_root`, `evalRealPoly_roots_card_le`
   - `evalQPolyReal_eq_linearProd` (degree-`n` complete factorization)
   - `vieta_elemSym`, `vieta_trace`, `vieta_det`, and `evalMpolyComplex_vietaIdealPoly`
     (Calcium `CA_OPT_VIETA_LIMIT` ideal-validity certificate).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Flint.Proofs

open LeanQbe.T.Examples.Flint.Ref

/-! ## 1. Auxiliary `Rat` & `twoPowInv` Helpers -/

private theorem twoPowInv_pos_loc (n : Nat) : (0 : Rat) < twoPowInv n := by
  unfold twoPowInv; rw [Rat.div_def, Rat.one_mul]
  exact Rat.inv_pos.mpr (Rat.pow_pos (by decide))

private theorem twoPowInv_nonneg_loc (n : Nat) : (0 : Rat) ≤ twoPowInv n :=
  Rat.le_of_lt (twoPowInv_pos_loc n)

private theorem twoPowInv_zero_loc : twoPowInv 0 = 1 := by
  unfold twoPowInv; rw [Rat.pow_zero, Rat.div_def, Rat.mul_inv_cancel 1 (by decide)]

private theorem twoPowInv_succ_loc (n : Nat) : twoPowInv (n + 1) = twoPowInv n / 2 := by
  unfold twoPowInv; rw [Rat.pow_succ, Rat.div_def, Rat.div_def, Rat.div_def, Rat.inv_mul_rev]
  grind

private theorem twoPowInv_anti_loc {m n : Nat} (h : m ≤ n) : twoPowInv n ≤ twoPowInv m := by
  induction h with
  | refl => exact Rat.le_refl
  | @step k _ ih =>
    rw [twoPowInv_succ_loc]
    have hnn := twoPowInv_nonneg_loc k
    have h2 : twoPowInv k / 2 ≤ twoPowInv k := by
      have : (2 : Rat)⁻¹ = (1 : Rat) / 2 := by rw [Rat.div_def, Rat.one_mul]
      rw [Rat.div_def]; grind
    exact Rat.le_trans h2 ih

private theorem twoPowInv_mul_pow_loc (k n : Nat) :
    (2 : Rat) ^ k * twoPowInv (n + k) = twoPowInv n := by
  induction k with
  | zero => simp
  | succ j ih =>
    rw [show n + (j + 1) = (n + j) + 1 by omega, twoPowInv_succ_loc, Rat.pow_succ, Rat.div_def]
    have h2 : (2 : Rat) * (2 : Rat)⁻¹ = 1 := Rat.mul_inv_cancel 2 (by decide)
    calc
      (2 : Rat) ^ j * 2 * (twoPowInv (n + j) * 2⁻¹)
        = (2 : Rat) ^ j * twoPowInv (n + j) * (2 * 2⁻¹) := by grind
      _ = twoPowInv n := by rw [ih, h2, Rat.mul_one]

private theorem nat_lt_two_pow_loc (n : Nat) : n < 2 ^ n := by
  induction n with
  | zero => decide
  | succ k ih => have := @Nat.one_le_two_pow k; rw [Nat.pow_succ]; omega

private theorem rat_abs_le_iff_loc {a b : Rat} : a.abs ≤ b ↔ -b ≤ a ∧ a ≤ b := by
  unfold Rat.abs; split <;> grind

private theorem rat_le_two_pow_of_nonneg (r : Rat) (hr : 0 ≤ r) :
    ∃ s : Nat, r ≤ (2 : Rat) ^ s := by
  refine ⟨r.num.natAbs + 1, ?_⟩
  have h1 : r ≤ (r.num.natAbs : Rat) := by
    have hnum : r.num ≤ (r.num.natAbs : Int) := by omega
    have hden : (1 : Rat) ≤ (r.den : Rat) := Rat.natCast_le_natCast.mpr r.den_pos
    have hmul : r * (r.den : Rat) = (r.num : Rat) := by
      have hne : (r.den : Rat) ≠ 0 := Rat.ne_of_gt (Rat.natCast_pos.mpr r.den_pos)
      conv => lhs; arg 1; rw [← Rat.mkRat_self r, Rat.mkRat_eq_div]
      exact Rat.div_mul_cancel hne
    have hle1 : r ≤ r * (r.den : Rat) := by
      have := Rat.mul_le_mul_of_nonneg_left hden hr; rwa [Rat.mul_one] at this
    have hle2 : (r.num : Rat) ≤ (r.num.natAbs : Rat) := by
      rw [← Rat.intCast_natCast]; exact Rat.intCast_le_intCast.mpr hnum
    grind
  have h2 : (r.num.natAbs : Rat) ≤ (2 : Rat) ^ (r.num.natAbs + 1) := by
    have hlt := nat_lt_two_pow_loc (r.num.natAbs + 1)
    have hle := Rat.natCast_le_natCast.mpr (show r.num.natAbs ≤ 2 ^ (r.num.natAbs + 1) by omega)
    rwa [Rat.natCast_pow] at hle
  exact Rat.le_trans h1 h2

private theorem exists_twoPowInv_lt {C ε : Rat} (hC : 0 ≤ C) (hε : 0 < ε) :
    ∃ n : Nat, C * twoPowInv n < ε := by
  have hnn : 0 ≤ C / ε := by
    rw [Rat.div_def]; exact Rat.mul_nonneg hC (Rat.le_of_lt (Rat.inv_pos.mpr hε))
  obtain ⟨s, hs⟩ := rat_le_two_pow_of_nonneg (C / ε) hnn
  refine ⟨s + 1, ?_⟩
  have hs1 : C / ε < (2 : Rat) ^ (s + 1) := by
    rw [Rat.pow_succ]; have hp : (0 : Rat) < (2 : Rat) ^ s := Rat.pow_pos (by decide); grind
  have hmul : C < (2 : Rat) ^ (s + 1) * ε := by
    have h1 := Rat.mul_lt_mul_of_pos_right hs1 hε
    rwa [Rat.div_mul_cancel (Rat.ne_of_gt hε)] at h1
  have hinv := Rat.mul_lt_mul_of_pos_right hmul (twoPowInv_pos_loc (s + 1))
  have hcan : (2 : Rat) ^ (s + 1) * ε * twoPowInv (s + 1) = ε := by
    have h0 := twoPowInv_mul_pow_loc (s + 1) 0
    rw [Nat.zero_add, twoPowInv_zero_loc] at h0
    calc
      (2 : Rat) ^ (s + 1) * ε * twoPowInv (s + 1)
        = ((2 : Rat) ^ (s + 1) * twoPowInv (s + 1)) * ε := by grind
      _ = ε := by rw [h0, Rat.one_mul]
  rwa [hcan] at hinv

/-! ## 2. Ring, Field, Order, Radical, & Ball Lemmas on `CReal` & `CComplex` -/

@[expose] public section

/-- Natural-number power `x ^ n` on `CReal`. -/
def CReal.pow (x : CReal) : Nat → CReal
  | 0 => 1
  | n + 1 => x * CReal.pow x n

/-- Zero complex number `(0, 0)`. -/
def CComplex.zero : CComplex := (0, 0)

/-- Unit complex number `(1, 0)`. -/
def CComplex.one : CComplex := (1, 0)

/-- Real embedding `x ↦ (x, 0)`. -/
def CComplex.ofReal (x : CReal) : CComplex := (x, 0)

/-- Rational embedding `q ↦ (CReal.ofRat q, 0)`. -/
def CComplex.ofRat (q : Rat) : CComplex := (CReal.ofRat q, 0)

/-- Complex negation `-(a + bi) = -a - bi`. -/
def CComplex.cNeg (z : CComplex) : CComplex := (-z.1, -z.2)

/-- Natural-number power `z ^ n` on `CComplex`. -/
def CComplex.cPow (z : CComplex) : Nat → CComplex
  | 0 => CComplex.one
  | n + 1 => CComplex.cMul z (CComplex.cPow z n)

/-- Squared Euclidean norm `|z|^2 = re(z)^2 + im(z)^2`. -/
def CComplex.normSq (z : CComplex) : CReal := z.1 * z.1 + z.2 * z.2

/-- Multiplicative inverse on `CComplex` (`0` at `(0, 0)`). -/
noncomputable def CComplex.cInv (z : CComplex) : CComplex :=
  let n := CComplex.normSq z
  (z.1 * n⁻¹, -z.2 * n⁻¹)

/-- Exact complex division `z / w = z * w⁻¹`. -/
noncomputable def CComplex.cDiv (z w : CComplex) : CComplex :=
  CComplex.cMul z (CComplex.cInv w)

end

public section

theorem CReal.ofRat_zero : CReal.ofRat 0 = 0 := rfl

theorem CReal.ofRat_one : CReal.ofRat 1 = 1 := rfl

theorem CReal.ofRat_inj {p q : Rat} : CReal.ofRat p = CReal.ofRat q ↔ p = q := by
  constructor
  · intro h
    have h1 : p ≤ q := (CReal.ofRat_le_iff p q).mp (h ▸ CReal.le_refl _)
    have h2 : q ≤ p := (CReal.ofRat_le_iff q p).mp (h ▸ CReal.le_refl _)
    exact Rat.le_antisymm h1 h2
  · intro h; rw [h]

theorem CReal.one_ne_zero : (1 : CReal) ≠ 0 := fun h => by
  have := CReal.ofRat_inj.mp h; exact absurd this (by decide)

theorem CReal.mul_zero (x : CReal) : x * 0 = 0 := by
  have hz : x * 0 + x * 0 = x * 0 := by rw [← CReal.mul_add, CReal.add_zero]
  simpa [CReal.add_assoc, CReal.add_neg_cancel, CReal.add_zero] using congrArg (· + -(x * 0)) hz

theorem CReal.zero_mul (x : CReal) : 0 * x = 0 := by
  rw [CReal.mul_comm, CReal.mul_zero]

theorem CReal.neg_zero : -(0 : CReal) = 0 := by
  have := CReal.add_neg_cancel (0 : CReal); rwa [CReal.zero_add] at this

theorem CReal.neg_neg (x : CReal) : -(-x) = x := by
  have h : -(-x) + -x = x + -x := by rw [CReal.neg_add_cancel, CReal.add_neg_cancel]
  have h1 := congrArg (· + x) h
  rw [CReal.add_assoc, CReal.neg_add_cancel, CReal.add_zero,
    CReal.add_assoc, CReal.neg_add_cancel, CReal.add_zero] at h1
  exact h1

theorem CReal.mul_neg (x y : CReal) : x * -y = -(x * y) := by
  have hs : x * -y + x * y = 0 := by rw [← CReal.mul_add, CReal.neg_add_cancel, CReal.mul_zero]
  simpa [CReal.add_assoc, CReal.add_neg_cancel, CReal.add_zero, CReal.zero_add] using
    congrArg (· + -(x * y)) hs

theorem CReal.neg_mul (x y : CReal) : -x * y = -(x * y) := by
  rw [CReal.mul_comm, CReal.mul_neg, CReal.mul_comm]

theorem CReal.neg_add (x y : CReal) : -(x + y) = -x + -y := by
  have hs : (-x + -y) + (x + y) = 0 := by
    calc
      (-x + -y) + (x + y) = (-x + x) + (-y + y) := by
        rw [CReal.add_assoc, ← CReal.add_assoc (-y) x y, CReal.add_comm (-y) x,
          CReal.add_assoc x (-y) y, ← CReal.add_assoc]
      _ = 0 := by rw [CReal.neg_add_cancel, CReal.neg_add_cancel, CReal.add_zero]
  have h := congrArg (· + -(x + y)) hs
  simpa [CReal.add_assoc, CReal.add_neg_cancel, CReal.add_zero, CReal.zero_add] using h.symm

theorem CReal.sub_self (x : CReal) : x - x = 0 := by
  rw [CReal.sub_eq_add_neg, CReal.add_neg_cancel]

theorem CReal.sub_zero (x : CReal) : x - 0 = x := by
  rw [CReal.sub_eq_add_neg, CReal.neg_zero, CReal.add_zero]

theorem CReal.zero_sub (x : CReal) : 0 - x = -x := by
  rw [CReal.sub_eq_add_neg, CReal.zero_add]

theorem CReal.mul_sub (x y z : CReal) : x * (y - z) = x * y - x * z := by
  rw [CReal.sub_eq_add_neg, CReal.mul_add, CReal.mul_neg, ← CReal.sub_eq_add_neg]

theorem CReal.sub_mul (x y z : CReal) : (x - y) * z = x * z - y * z := by
  rw [CReal.mul_comm, CReal.mul_sub, CReal.mul_comm z, CReal.mul_comm z]

theorem CReal.sub_eq_zero_iff {x y : CReal} : x - y = 0 ↔ x = y := by
  constructor
  · intro h
    have := congrArg (· + y) h
    rw [CReal.sub_eq_add_neg, CReal.add_assoc, CReal.neg_add_cancel,
      CReal.add_zero, CReal.zero_add] at this
    exact this
  · intro h; rw [h, CReal.sub_self]

theorem CReal.inv_mul_cancel {x : CReal} (hx : x ≠ 0) : x⁻¹ * x = 1 := by
  rw [CReal.mul_comm]; exact CReal.mul_inv_cancel hx

theorem CReal.mul_eq_zero_iff {x y : CReal} : x * y = 0 ↔ x = 0 ∨ y = 0 := by
  constructor
  · intro h
    by_cases hx : x = 0
    · exact .inl hx
    · right
      have h1 := congrArg (x⁻¹ * ·) h
      rw [← CReal.mul_assoc, CReal.inv_mul_cancel hx, CReal.one_mul, CReal.mul_zero] at h1
      exact h1
  · rintro (rfl | rfl)
    · exact CReal.zero_mul y
    · exact CReal.mul_zero x

theorem CReal.pow_add (x : CReal) (m n : Nat) :
    CReal.pow x (m + n) = CReal.pow x m * CReal.pow x n := by
  induction m with
  | zero => simp [CReal.pow, CReal.one_mul]
  | succ k ih => rw [Nat.succ_add, CReal.pow, CReal.pow, ih, CReal.mul_assoc]

theorem CReal.ofRat_pow (q : Rat) (n : Nat) :
    CReal.ofRat (q ^ n) = CReal.pow (CReal.ofRat q) n := by
  induction n with
  | zero => rw [Rat.pow_zero]; exact CReal.ofRat_one
  | succ k ih =>
    rw [Rat.pow_succ, Rat.mul_comm, CReal.ofRat_mul, ih, CReal.pow]

theorem CReal.add_nonneg {x y : CReal} (hx : 0 ≤ x) (hy : 0 ≤ y) : 0 ≤ x + y := by
  have := CReal.add_le_add_left x hy; rw [CReal.add_zero] at this
  exact CReal.le_trans hx this

theorem CReal.sub_nonneg_iff {x y : CReal} : 0 ≤ y - x ↔ x ≤ y := by
  constructor
  · intro h
    have := CReal.add_le_add_right x h
    rwa [CReal.zero_add, CReal.sub_eq_add_neg, CReal.add_assoc,
      CReal.neg_add_cancel, CReal.add_zero] at this
  · intro h
    have := CReal.add_le_add_right (-x) h
    rwa [CReal.add_neg_cancel, ← CReal.sub_eq_add_neg] at this

theorem CReal.sq_nonneg (x : CReal) : 0 ≤ x * x := by
  cases CReal.le_total 0 x with
  | inl h => exact CReal.mul_nonneg h h
  | inr h =>
    have hneg : 0 ≤ -x := by have := CReal.neg_le_neg h; rwa [CReal.neg_zero] at this
    have hmul := CReal.mul_nonneg hneg hneg
    rwa [CReal.neg_mul, CReal.mul_neg, CReal.neg_neg] at hmul

theorem CReal.sq_add_sq_eq_zero {x y : CReal} (h : x * x + y * y = 0) : x = 0 ∧ y = 0 := by
  have hx0 := CReal.sq_nonneg x
  have hy0 := CReal.sq_nonneg y
  have hle_x : x * x ≤ 0 := by
    have := CReal.add_le_add_left (x * x) hy0; rwa [CReal.add_zero, h] at this
  have hle_y : y * y ≤ 0 := by
    have := CReal.add_le_add_right (y * y) hx0; rwa [CReal.zero_add, h] at this
  have hxsq : x * x = 0 := CReal.le_antisymm hle_x hx0
  have hysq : y * y = 0 := CReal.le_antisymm hle_y hy0
  exact ⟨(CReal.mul_eq_zero_iff.mp hxsq).elim id id, (CReal.mul_eq_zero_iff.mp hysq).elim id id⟩

theorem CReal.eq_of_sq_eq {a b : CReal} (ha : 0 ≤ a) (hb : 0 ≤ b) (h : a * a = b * b) :
    a = b := by
  have hprod : (a - b) * (a + b) = 0 := by
    rw [CReal.sub_mul, CReal.mul_add, CReal.mul_add, CReal.mul_comm b a]
    rw [CReal.sub_eq_add_neg, CReal.neg_add, h]
    calc
      (b * b + a * b) + (-(a * b) + -(b * b))
        = b * b + ((a * b + -(a * b)) + -(b * b)) := by rw [CReal.add_assoc, CReal.add_assoc]
      _ = 0 := by rw [CReal.add_neg_cancel, CReal.zero_add, CReal.add_neg_cancel]
  cases CReal.mul_eq_zero_iff.mp hprod with
  | inl hsub => exact CReal.sub_eq_zero_iff.mp hsub
  | inr hadd =>
    have ha0 : a ≤ 0 := by
      have := CReal.add_le_add_left a hb; rwa [CReal.add_zero, hadd] at this
    have hb0 : b ≤ 0 := by
      have := CReal.add_le_add_right b ha; rwa [CReal.zero_add, hadd] at this
    rw [CReal.le_antisymm ha0 ha, CReal.le_antisymm hb0 hb]

/-- Radical denesting identity on nonnegative `CReal`: `√x * √y = √(x * y)`. -/
theorem cSqrt_mul {x y : CReal} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    cSqrt x * cSqrt y = cSqrt (x * y) := by
  apply CReal.eq_of_sq_eq (CReal.mul_nonneg (cSqrt_nonneg x) (cSqrt_nonneg y)) (cSqrt_nonneg _)
  rw [cSqrt_mul_self (CReal.mul_nonneg hx hy)]
  calc
    (cSqrt x * cSqrt y) * (cSqrt x * cSqrt y)
      = (cSqrt x * cSqrt x) * (cSqrt y * cSqrt y) := by
        rw [CReal.mul_assoc, ← CReal.mul_assoc (cSqrt y), CReal.mul_comm (cSqrt y) (cSqrt x),
          CReal.mul_assoc (cSqrt x), ← CReal.mul_assoc]
    _ = x * y := by rw [cSqrt_mul_self hx, cSqrt_mul_self hy]

/-- Ball separation lemma: if `x ∈ b` and `0 ∉ b`, then `x ≠ 0`. -/
theorem CReal.inBall_not_zero {x : CReal} {b : RatBall}
    (hx : CReal.inBall x b) (h0 : ¬ Ref.inBall 0 b) : x ≠ 0 := by
  intro heq; subst heq
  exact h0 (CReal.inBall_ofRat.mp hx)

/-- Box separation lemma: if `z ∈ b` and `0 ∉ b.re ∨ 0 ∉ b.im`, then `z ≠ (0, 0)`. -/
theorem CComplex.inBox_not_zero {z : CComplex} {b : RatBox}
    (hz : CComplex.inBox z b) (h0 : ¬ Ref.inBall 0 b.re ∨ ¬ Ref.inBall 0 b.im) :
    z ≠ (0, 0) := by
  intro heq
  have h1 : z.1 = 0 := congrArg Prod.fst heq
  have h2 : z.2 = 0 := congrArg Prod.snd heq
  cases h0 with
  | inl hre => exact CReal.inBall_not_zero hz.1 hre h1
  | inr him => exact CReal.inBall_not_zero hz.2 him h2

theorem CReal.le_of_forall_add_twoPowInv {x y : CReal} {C : Rat} (hC : 0 ≤ C)
    (h : ∀ n : Nat, x ≤ y + CReal.ofRat (C * twoPowInv n)) : x ≤ y := by
  apply Classical.byContradiction; intro hnot
  have hyx : y ≤ x := (CReal.le_total x y).resolve_left hnot
  have hne : x ≠ y := fun heq => hnot (heq ▸ CReal.le_refl x)
  have hd0 : 0 ≤ x - y := CReal.sub_nonneg_iff.mpr hyx
  have hdne : x - y ≠ 0 := fun h0 => hne (CReal.sub_eq_zero_iff.mp h0)
  obtain ⟨u, hu⟩ := Quotient.exists_rep (x - y)⁻¹
  have huball : CReal.inBall (x - y)⁻¹ ⟨u.approx 0, twoPowInv 0, twoPowInv_nonneg_loc 0⟩ := by
    rw [← hu]
    exact CReal.inBall_of_approx u ⟨u.approx 0, twoPowInv 0, twoPowInv_nonneg_loc 0⟩
      fun n => by rw [Rat.add_comm]; exact u.regular n 0
  let K : Rat := max 1 (u.approx 0 + twoPowInv 0)
  have hKpos : 0 < K := by grind
  have hKge : u.approx 0 + twoPowInv 0 ≤ K := by grind
  have huK : (x - y)⁻¹ ≤ CReal.ofRat K :=
    CReal.le_trans huball.2 ((CReal.ofRat_le_iff _ _).mpr hKge)
  have hmul1 : 1 ≤ (x - y) * CReal.ofRat K := by
    have := CReal.mul_le_mul_of_nonneg_left huK hd0
    rwa [CReal.mul_inv_cancel hdne] at this
  have hKinv_pos : 0 < K⁻¹ := Rat.inv_pos.mpr hKpos
  have hKinv_nn : (0 : CReal) ≤ CReal.ofRat K⁻¹ :=
    (CReal.ofRat_le_iff 0 K⁻¹).mpr (Rat.le_of_lt hKinv_pos)
  have hmul2 : CReal.ofRat K⁻¹ ≤ x - y := by
    have := CReal.mul_le_mul_of_nonneg_right hmul1 hKinv_nn
    rw [CReal.one_mul, CReal.mul_assoc, ← CReal.ofRat_mul,
      Rat.mul_inv_cancel K (Rat.ne_of_gt hKpos), CReal.ofRat_one, CReal.mul_one] at this
    exact this
  obtain ⟨n, hn⟩ := exists_twoPowInv_lt hC hKinv_pos
  have hstep : x - y ≤ CReal.ofRat (C * twoPowInv n) := by
    have := CReal.add_le_add_right (-y) (h n)
    rw [← CReal.sub_eq_add_neg, CReal.add_comm y (CReal.ofRat _), CReal.add_assoc,
      CReal.add_neg_cancel, CReal.add_zero] at this
    exact this
  have hcontr := (CReal.ofRat_le_iff K⁻¹ (C * twoPowInv n)).mp (CReal.le_trans hmul2 hstep)
  grind

/-! ### `CComplex` Ring & Field Laws -/

theorem CComplex.ext {z w : CComplex} (h1 : z.1 = w.1) (h2 : z.2 = w.2) : z = w :=
  Prod.ext h1 h2

theorem CComplex.cAdd_comm (z w : CComplex) : CComplex.cAdd z w = CComplex.cAdd w z :=
  Prod.ext (CReal.add_comm _ _) (CReal.add_comm _ _)

theorem CComplex.cAdd_assoc (a b c : CComplex) :
    CComplex.cAdd (CComplex.cAdd a b) c = CComplex.cAdd a (CComplex.cAdd b c) :=
  Prod.ext (CReal.add_assoc _ _ _) (CReal.add_assoc _ _ _)

theorem CComplex.zero_cAdd (z : CComplex) : CComplex.cAdd CComplex.zero z = z :=
  Prod.ext (CReal.zero_add _) (CReal.zero_add _)

theorem CComplex.cAdd_zero (z : CComplex) : CComplex.cAdd z CComplex.zero = z :=
  Prod.ext (CReal.add_zero _) (CReal.add_zero _)

theorem CComplex.cAdd_cNeg (z : CComplex) : CComplex.cAdd z (CComplex.cNeg z) = CComplex.zero :=
  Prod.ext (CReal.add_neg_cancel _) (CReal.add_neg_cancel _)

theorem CComplex.cSub_eq_cAdd_cNeg (z w : CComplex) :
    CComplex.cSub z w = CComplex.cAdd z (CComplex.cNeg w) :=
  Prod.ext (CReal.sub_eq_add_neg _ _) (CReal.sub_eq_add_neg _ _)

theorem CComplex.cMul_comm (z w : CComplex) : CComplex.cMul z w = CComplex.cMul w z := by
  apply Prod.ext
  · dsimp [CComplex.cMul]; rw [CReal.mul_comm z.1 w.1, CReal.mul_comm z.2 w.2]
  · dsimp [CComplex.cMul]; rw [CReal.mul_comm z.1 w.2, CReal.mul_comm z.2 w.1, CReal.add_comm]

theorem CComplex.one_cMul (z : CComplex) : CComplex.cMul CComplex.one z = z := by
  apply Prod.ext <;>
    simp [CComplex.cMul, CComplex.one, CReal.one_mul, CReal.zero_mul,
      CReal.sub_zero, CReal.add_zero]

theorem CComplex.cMul_one (z : CComplex) : CComplex.cMul z CComplex.one = z := by
  rw [CComplex.cMul_comm, CComplex.one_cMul]

theorem CComplex.zero_cMul (z : CComplex) : CComplex.cMul CComplex.zero z = CComplex.zero := by
  apply Prod.ext <;>
    simp [CComplex.cMul, CComplex.zero, CReal.zero_mul, CReal.sub_self, CReal.add_zero]

theorem CComplex.cMul_zero (z : CComplex) : CComplex.cMul z CComplex.zero = CComplex.zero := by
  rw [CComplex.cMul_comm, CComplex.zero_cMul]

theorem CComplex.cMul_cAdd (a b c : CComplex) :
    CComplex.cMul a (CComplex.cAdd b c) =
      CComplex.cAdd (CComplex.cMul a b) (CComplex.cMul a c) := by
  apply Prod.ext <;> dsimp [CComplex.cMul, CComplex.cAdd]
  · rw [CReal.mul_add, CReal.mul_add, CReal.sub_eq_add_neg, CReal.sub_eq_add_neg,
      CReal.sub_eq_add_neg, CReal.neg_add]
    rw [CReal.add_assoc, ← CReal.add_assoc (a.1 * c.1), CReal.add_comm (a.1 * c.1) (-(a.2 * b.2)),
      CReal.add_assoc (-(a.2 * b.2)), ← CReal.add_assoc]
  · rw [CReal.mul_add, CReal.mul_add]
    rw [CReal.add_assoc, ← CReal.add_assoc (a.1 * c.2), CReal.add_comm (a.1 * c.2) (a.2 * b.1),
      CReal.add_assoc (a.2 * b.1), ← CReal.add_assoc]

theorem CComplex.cAdd_cMul (a b c : CComplex) :
    CComplex.cMul (CComplex.cAdd a b) c =
      CComplex.cAdd (CComplex.cMul a c) (CComplex.cMul b c) := by
  rw [CComplex.cMul_comm, CComplex.cMul_cAdd, CComplex.cMul_comm c, CComplex.cMul_comm c]

theorem CComplex.cMul_cNeg (z w : CComplex) :
    CComplex.cMul z (CComplex.cNeg w) = CComplex.cNeg (CComplex.cMul z w) := by
  apply Prod.ext <;> dsimp [CComplex.cMul, CComplex.cNeg]
  · rw [CReal.mul_neg, CReal.mul_neg, CReal.sub_eq_add_neg, CReal.sub_eq_add_neg,
      CReal.neg_add, CReal.neg_neg]
  · rw [CReal.mul_neg, CReal.mul_neg, CReal.neg_add]

theorem CComplex.cNeg_cMul (z w : CComplex) :
    CComplex.cMul (CComplex.cNeg z) w = CComplex.cNeg (CComplex.cMul z w) := by
  rw [CComplex.cMul_comm, CComplex.cMul_cNeg, CComplex.cMul_comm]

theorem CComplex.cMul_cSub (a b c : CComplex) :
    CComplex.cMul a (CComplex.cSub b c) =
      CComplex.cSub (CComplex.cMul a b) (CComplex.cMul a c) := by
  rw [CComplex.cSub_eq_cAdd_cNeg, CComplex.cMul_cAdd, CComplex.cMul_cNeg,
    ← CComplex.cSub_eq_cAdd_cNeg]

theorem CComplex.cSub_cMul (a b c : CComplex) :
    CComplex.cMul (CComplex.cSub a b) c =
      CComplex.cSub (CComplex.cMul a c) (CComplex.cMul b c) := by
  rw [CComplex.cMul_comm, CComplex.cMul_cSub, CComplex.cMul_comm c, CComplex.cMul_comm c]

private theorem creal_add4_rearr (a b c d : CReal) :
    (a + b) + (c + d) = (a + c) + (b + d) := by
  rw [CReal.add_assoc, ← CReal.add_assoc b c d, CReal.add_comm b c,
    CReal.add_assoc c b d, ← CReal.add_assoc]

theorem CComplex.cMul_assoc (a b c : CComplex) :
    CComplex.cMul (CComplex.cMul a b) c = CComplex.cMul a (CComplex.cMul b c) := by
  apply Prod.ext <;> dsimp [CComplex.cMul]
  · rw [CReal.sub_mul, CReal.add_mul, CReal.mul_sub, CReal.mul_add]
    simp only [CReal.sub_eq_add_neg, CReal.neg_add, CReal.mul_assoc]
    rw [creal_add4_rearr, CReal.add_comm (-(a.2 * (b.1 * c.2))) (-(a.2 * (b.2 * c.1)))]
  · rw [CReal.sub_mul, CReal.add_mul, CReal.mul_add, CReal.mul_sub]
    simp only [CReal.sub_eq_add_neg, CReal.mul_assoc]
    rw [creal_add4_rearr, CReal.add_comm (a.2 * (b.1 * c.1)) (-(a.2 * (b.2 * c.2)))]

theorem CComplex.cPow_add (z : CComplex) (m n : Nat) :
    CComplex.cPow z (m + n) = CComplex.cMul (CComplex.cPow z m) (CComplex.cPow z n) := by
  induction m with
  | zero => simp [CComplex.cPow, CComplex.one_cMul]
  | succ k ih => rw [Nat.succ_add, CComplex.cPow, CComplex.cPow, ih, CComplex.cMul_assoc]

theorem CComplex.ofReal_add (x y : CReal) :
    CComplex.ofReal (x + y) = CComplex.cAdd (CComplex.ofReal x) (CComplex.ofReal y) := by
  apply Prod.ext <;> simp [CComplex.ofReal, CComplex.cAdd, CReal.add_zero]

theorem CComplex.ofReal_neg (x : CReal) :
    CComplex.ofReal (-x) = CComplex.cNeg (CComplex.ofReal x) := by
  apply Prod.ext <;> simp [CComplex.ofReal, CComplex.cNeg, CReal.neg_zero]

theorem CComplex.ofReal_mul (x y : CReal) :
    CComplex.ofReal (x * y) = CComplex.cMul (CComplex.ofReal x) (CComplex.ofReal y) := by
  apply Prod.ext <;>
    simp [CComplex.ofReal, CComplex.cMul, CReal.zero_mul, CReal.mul_zero,
      CReal.sub_zero, CReal.add_zero]

theorem CComplex.ofRat_add (p q : Rat) :
    CComplex.ofRat (p + q) = CComplex.cAdd (CComplex.ofRat p) (CComplex.ofRat q) := by
  change CComplex.ofReal (CReal.ofRat (p + q)) =
    CComplex.cAdd (CComplex.ofReal (CReal.ofRat p)) (CComplex.ofReal (CReal.ofRat q))
  rw [CReal.ofRat_add, CComplex.ofReal_add]

theorem CComplex.ofRat_neg (p : Rat) :
    CComplex.ofRat (-p) = CComplex.cNeg (CComplex.ofRat p) := by
  change CComplex.ofReal (CReal.ofRat (-p)) = CComplex.cNeg (CComplex.ofReal (CReal.ofRat p))
  rw [CReal.ofRat_neg, CComplex.ofReal_neg]

theorem CComplex.ofRat_mul (p q : Rat) :
    CComplex.ofRat (p * q) = CComplex.cMul (CComplex.ofRat p) (CComplex.ofRat q) := by
  change CComplex.ofReal (CReal.ofRat (p * q)) =
    CComplex.cMul (CComplex.ofReal (CReal.ofRat p)) (CComplex.ofReal (CReal.ofRat q))
  rw [CReal.ofRat_mul, CComplex.ofReal_mul]

theorem CComplex.normSq_eq_zero_iff {z : CComplex} :
    CComplex.normSq z = 0 ↔ z = (0, 0) := by
  constructor
  · intro h
    obtain ⟨h1, h2⟩ := CReal.sq_add_sq_eq_zero h
    exact Prod.ext h1 h2
  · intro h; rw [h]; simp [CComplex.normSq, CReal.zero_mul, CReal.add_zero]

theorem CComplex.normSq_cMul (z w : CComplex) :
    CComplex.normSq (CComplex.cMul z w) = CComplex.normSq z * CComplex.normSq w := by
  dsimp [CComplex.normSq, CComplex.cMul]
  have h1 : (z.1 * w.1 - z.2 * w.2) * (z.1 * w.1 - z.2 * w.2) =
      (z.1 * z.1) * (w.1 * w.1) + (z.2 * z.2) * (w.2 * w.2) +
      -((z.1 * w.1) * (z.2 * w.2) + (z.1 * w.1) * (z.2 * w.2)) := by
    rw [CReal.sub_mul, CReal.mul_sub, CReal.mul_sub]
    simp only [CReal.sub_eq_add_neg, CReal.neg_add, CReal.neg_neg]
    have e1 : (z.1 * w.1) * (z.1 * w.1) = (z.1 * z.1) * (w.1 * w.1) := by
      rw [CReal.mul_assoc, ← CReal.mul_assoc w.1, CReal.mul_comm w.1 z.1,
        CReal.mul_assoc z.1, ← CReal.mul_assoc]
    have e2 : (z.2 * w.2) * (z.2 * w.2) = (z.2 * z.2) * (w.2 * w.2) := by
      rw [CReal.mul_assoc, ← CReal.mul_assoc w.2, CReal.mul_comm w.2 z.2,
        CReal.mul_assoc z.2, ← CReal.mul_assoc]
    have e3 : (z.2 * w.2) * (z.1 * w.1) = (z.1 * w.1) * (z.2 * w.2) := CReal.mul_comm _ _
    rw [e1, e2, e3, creal_add4_rearr]
    rw [CReal.add_comm (-(z.1 * w.1 * (z.2 * w.2))) (z.2 * z.2 * (w.2 * w.2)),
      creal_add4_rearr]
  have h2 : (z.1 * w.2 + z.2 * w.1) * (z.1 * w.2 + z.2 * w.1) =
      (z.1 * z.1) * (w.2 * w.2) + (z.2 * z.2) * (w.1 * w.1) +
      ((z.1 * w.1) * (z.2 * w.2) + (z.1 * w.1) * (z.2 * w.2)) := by
    rw [CReal.add_mul, CReal.mul_add, CReal.mul_add]
    have e1 : (z.1 * w.2) * (z.1 * w.2) = (z.1 * z.1) * (w.2 * w.2) := by
      rw [CReal.mul_assoc, ← CReal.mul_assoc w.2, CReal.mul_comm w.2 z.1,
        CReal.mul_assoc z.1, ← CReal.mul_assoc]
    have e2 : (z.2 * w.1) * (z.2 * w.1) = (z.2 * z.2) * (w.1 * w.1) := by
      rw [CReal.mul_assoc, ← CReal.mul_assoc w.1, CReal.mul_comm w.1 z.2,
        CReal.mul_assoc z.2, ← CReal.mul_assoc]
    have e3 : (z.1 * w.2) * (z.2 * w.1) = (z.1 * w.1) * (z.2 * w.2) := by
      rw [CReal.mul_assoc, ← CReal.mul_assoc w.2, CReal.mul_comm w.2 z.2,
        CReal.mul_assoc z.2, CReal.mul_comm w.2 w.1, ← CReal.mul_assoc z.2,
        CReal.mul_comm z.2 w.1, CReal.mul_assoc w.1, ← CReal.mul_assoc]
    have e4 : (z.2 * w.1) * (z.1 * w.2) = (z.1 * w.1) * (z.2 * w.2) := by
      rw [CReal.mul_comm, e3]
    rw [e1, e2, e3, e4, creal_add4_rearr]
    rw [CReal.add_comm ((z.1 * w.1) * (z.2 * w.2)) ((z.2 * z.2) * (w.1 * w.1)),
      creal_add4_rearr]
  rw [h1, h2, creal_add4_rearr, CReal.neg_add_cancel, CReal.add_zero]
  rw [CReal.add_mul, CReal.mul_add, CReal.mul_add, creal_add4_rearr,
    CReal.add_comm ((z.2 * z.2) * (w.2 * w.2)) ((z.2 * z.2) * (w.1 * w.1))]

/-- Integral domain law on `CComplex`: `z * w = 0 ↔ z = 0 ∨ w = 0`. -/
theorem CComplex.cMul_eq_zero_iff {z w : CComplex} :
    CComplex.cMul z w = (0, 0) ↔ z = (0, 0) ∨ w = (0, 0) := by
  rw [← CComplex.normSq_eq_zero_iff, CComplex.normSq_cMul, CReal.mul_eq_zero_iff,
    CComplex.normSq_eq_zero_iff, CComplex.normSq_eq_zero_iff]

theorem CComplex.cMul_cInv_cancel {z : CComplex} (hz : z ≠ (0, 0)) :
    CComplex.cMul z (CComplex.cInv z) = CComplex.one := by
  have hn : CComplex.normSq z ≠ 0 := fun h => hz (CComplex.normSq_eq_zero_iff.mp h)
  apply Prod.ext <;> dsimp [CComplex.cMul, CComplex.cInv, CComplex.one]
  · rw [← CReal.mul_assoc, ← CReal.mul_assoc, CReal.mul_neg, CReal.sub_eq_add_neg,
      CReal.neg_mul, CReal.neg_neg, ← CReal.add_mul]
    exact CReal.mul_inv_cancel hn
  · rw [← CReal.mul_assoc, ← CReal.mul_assoc, CReal.mul_neg, CReal.neg_mul,
      CReal.mul_comm z.2 z.1, CReal.neg_add_cancel]

theorem CComplex.cInv_cMul_cancel {z : CComplex} (hz : z ≠ (0, 0)) :
    CComplex.cMul (CComplex.cInv z) z = CComplex.one := by
  rw [CComplex.cMul_comm]; exact CComplex.cMul_cInv_cancel hz

end

/-! ## 3. Polynomial & Multivariate Evaluation into `CReal` / `CComplex` + Ideal Soundness -/

@[expose] public section

/-- Horner evaluation of a real-coefficient polynomial `List CReal` at `x : CReal`. -/
def evalRealPoly : List CReal → CReal → CReal
  | [], _ => 0
  | c :: cs, x => c + x * evalRealPoly cs x

/-- Horner evaluation of a complex-coefficient polynomial `List CComplex` at `z : CComplex`. -/
def evalComplexPoly : List CComplex → CComplex → CComplex
  | [], _ => CComplex.zero
  | c :: cs, z => CComplex.cAdd c (CComplex.cMul z (evalComplexPoly cs z))

/-- Evaluate `p : FmpzPoly` in `CReal`. -/
def evalZPolyReal (p : FmpzPoly) (x : CReal) : CReal :=
  evalRealPoly (p.map fun (c : Int) => CReal.ofRat (c : Rat)) x

/-- Evaluate `p : FmpzPoly` in `CComplex`. -/
def evalZPolyComplex (p : FmpzPoly) (z : CComplex) : CComplex :=
  evalComplexPoly (p.map fun (c : Int) => CComplex.ofRat (c : Rat)) z

/-- Evaluate `p : FmpqPoly` in `CReal`. -/
def evalQPolyReal (p : FmpqPoly) (x : CReal) : CReal :=
  evalRealPoly (p.map CReal.ofRat) x

/-- Evaluate `p : FmpqPoly` in `CComplex`. -/
def evalQPolyComplex (p : FmpqPoly) (z : CComplex) : CComplex :=
  evalComplexPoly (p.map CComplex.ofRat) z

/-- Evaluate a monomial `x^e` starting at variable index `idx` in `CComplex`. -/
def evalMonomialComplexAux (idx : Nat) : MpolyExp → (Nat → CComplex) → CComplex
  | [], _ => CComplex.one
  | e :: es, v => CComplex.cMul (CComplex.cPow (v idx) e) (evalMonomialComplexAux (idx + 1) es v)

/-- Evaluate a monomial `x^e` at assignment `v : Nat → CComplex`. -/
def evalMonomialComplex (e : MpolyExp) (v : Nat → CComplex) : CComplex :=
  evalMonomialComplexAux 0 e v

/-- Evaluate a list of sparse multivariate terms in `CComplex`. -/
def evalMpolyTermsComplex : List MpolyTerm → (Nat → CComplex) → CComplex
  | [], _ => CComplex.zero
  | t :: ts, v =>
    CComplex.cAdd (CComplex.cMul (CComplex.ofRat (t.coeff : Rat)) (evalMonomialComplex t.exp v))
      (evalMpolyTermsComplex ts v)

/-- Evaluate `p : FmpzMpoly` at assignment `v : Nat → CComplex`. -/
def evalMpolyComplex (p : FmpzMpoly) (v : Nat → CComplex) : CComplex :=
  evalMpolyTermsComplex p.terms v

/-- Evaluate rational function `q : FmpzMpolyQ` at `v : Nat → CComplex`. -/
noncomputable def evalMpolyQComplex (q : FmpzMpolyQ) (v : Nat → CComplex) : CComplex :=
  CComplex.cDiv (evalMpolyComplex q.num v) (evalMpolyComplex q.den v)

end

public section

/-! ### Univariate Ring Homomorphism Lemmas (`evalQPolyReal`, `evalQPolyComplex`, `evalZPoly*`) -/

theorem evalQPolyReal_ofRat (p : FmpqPoly) (q : Rat) :
    evalQPolyReal p (CReal.ofRat q) = CReal.ofRat (evalQPoly p q) := by
  induction p with
  | nil => rfl
  | cons c cs ih =>
    simp only [evalQPolyReal, evalRealPoly, List.map_cons, evalQPoly] at ih ⊢
    rw [ih, ← CReal.ofRat_mul, ← CReal.ofRat_add]

theorem evalZPolyReal_ofRat (p : FmpzPoly) (q : Rat) :
    evalZPolyReal p (CReal.ofRat q) = CReal.ofRat (evalZPoly p q) := by
  induction p with
  | nil => rfl
  | cons c cs ih =>
    simp only [evalZPolyReal, evalRealPoly, List.map_cons, evalZPoly] at ih ⊢
    rw [ih, ← CReal.ofRat_mul, ← CReal.ofRat_add]

theorem evalQPolyComplex_ofReal (p : FmpqPoly) (x : CReal) :
    evalQPolyComplex p (CComplex.ofReal x) = CComplex.ofReal (evalQPolyReal p x) := by
  induction p with
  | nil => rfl
  | cons c cs ih =>
    simp only [evalQPolyComplex, evalQPolyReal, evalComplexPoly, evalRealPoly, List.map_cons]
      at ih ⊢
    rw [ih, ← CComplex.ofReal_mul]
    exact (CComplex.ofReal_add (CReal.ofRat c) _).symm

theorem evalZPolyComplex_ofReal (p : FmpzPoly) (x : CReal) :
    evalZPolyComplex p (CComplex.ofReal x) = CComplex.ofReal (evalZPolyReal p x) := by
  induction p with
  | nil => rfl
  | cons c cs ih =>
    simp only [evalZPolyComplex, evalZPolyReal, evalComplexPoly, evalRealPoly, List.map_cons]
      at ih ⊢
    rw [ih, ← CComplex.ofReal_mul]
    exact (CComplex.ofReal_add (CReal.ofRat (c : Rat)) _).symm

theorem evalQPolyReal_normalise (p : FmpqPoly) (x : CReal) :
    evalQPolyReal (qPolyNormalise p) x = evalQPolyReal p x := by
  induction p with
  | nil => rfl
  | cons c cs ih =>
    simp only [qPolyNormalise]
    cases hcs : qPolyNormalise cs with
    | nil =>
      rw [hcs] at ih
      have h0 : evalQPolyReal cs x = 0 := ih.symm
      by_cases hc : c = 0
      · subst hc
        simp only [ite_true, evalQPolyReal, evalRealPoly, List.map_cons, List.map_nil] at h0 ⊢
        rw [h0, CReal.mul_zero, CReal.add_zero]; rfl
      · simp only [hc, ite_false, evalQPolyReal, evalRealPoly, List.map_cons, List.map_nil]
          at h0 ⊢
        rw [h0, CReal.mul_zero]
    | cons d ds =>
      rw [hcs] at ih
      simp only [evalQPolyReal, evalRealPoly, List.map_cons] at ih ⊢
      rw [ih]

theorem evalQPolyComplex_normalise (p : FmpqPoly) (z : CComplex) :
    evalQPolyComplex (qPolyNormalise p) z = evalQPolyComplex p z := by
  induction p with
  | nil => rfl
  | cons c cs ih =>
    simp only [qPolyNormalise]
    cases hcs : qPolyNormalise cs with
    | nil =>
      rw [hcs] at ih
      have h0 : evalQPolyComplex cs z = CComplex.zero := ih.symm
      by_cases hc : c = 0
      · subst hc
        simp only [ite_true, evalQPolyComplex, evalComplexPoly, List.map_cons, List.map_nil]
          at h0 ⊢
        rw [h0, CComplex.cMul_zero, CComplex.cAdd_zero]; rfl
      · simp only [hc, ite_false, evalQPolyComplex, evalComplexPoly, List.map_cons, List.map_nil]
          at h0 ⊢
        rw [h0, CComplex.cMul_zero]
    | cons d ds =>
      rw [hcs] at ih
      simp only [evalQPolyComplex, evalComplexPoly, List.map_cons] at ih ⊢
      rw [ih]

theorem evalZPolyReal_normalise (p : FmpzPoly) (x : CReal) :
    evalZPolyReal (zPolyNormalise p) x = evalZPolyReal p x := by
  induction p with
  | nil => rfl
  | cons c cs ih =>
    simp only [zPolyNormalise]
    cases hcs : zPolyNormalise cs with
    | nil =>
      rw [hcs] at ih
      have h0 : evalZPolyReal cs x = 0 := ih.symm
      by_cases hc : c = 0
      · subst hc
        simp only [ite_true, evalZPolyReal, evalRealPoly, List.map_cons, List.map_nil] at h0 ⊢
        rw [h0, CReal.mul_zero, CReal.add_zero]; rfl
      · simp only [hc, ite_false, evalZPolyReal, evalRealPoly, List.map_cons, List.map_nil]
          at h0 ⊢
        rw [h0, CReal.mul_zero]
    | cons d ds =>
      rw [hcs] at ih
      simp only [evalZPolyReal, evalRealPoly, List.map_cons] at ih ⊢
      rw [ih]

theorem evalZPolyComplex_normalise (p : FmpzPoly) (z : CComplex) :
    evalZPolyComplex (zPolyNormalise p) z = evalZPolyComplex p z := by
  induction p with
  | nil => rfl
  | cons c cs ih =>
    simp only [zPolyNormalise]
    cases hcs : zPolyNormalise cs with
    | nil =>
      rw [hcs] at ih
      have h0 : evalZPolyComplex cs z = CComplex.zero := ih.symm
      by_cases hc : c = 0
      · subst hc
        simp only [ite_true, evalZPolyComplex, evalComplexPoly, List.map_cons, List.map_nil]
          at h0 ⊢
        rw [h0, CComplex.cMul_zero, CComplex.cAdd_zero]; rfl
      · simp only [hc, ite_false, evalZPolyComplex, evalComplexPoly, List.map_cons, List.map_nil]
          at h0 ⊢
        rw [h0, CComplex.cMul_zero]
    | cons d ds =>
      rw [hcs] at ih
      simp only [evalZPolyComplex, evalComplexPoly, List.map_cons] at ih ⊢
      rw [ih]

private theorem evalQPolyReal_addRaw (a b : FmpqPoly) (x : CReal) :
    evalQPolyReal (qPolyAddRaw a b) x = evalQPolyReal a x + evalQPolyReal b x := by
  induction a generalizing b with
  | nil => simp [qPolyAddRaw, evalQPolyReal, evalRealPoly, CReal.zero_add]
  | cons a as ih =>
    cases b with
    | nil => simp [qPolyAddRaw, evalQPolyReal, evalRealPoly, CReal.add_zero]
    | cons b bs =>
      simp only [qPolyAddRaw, evalQPolyReal, evalRealPoly, List.map_cons] at ih ⊢
      rw [ih bs, CReal.ofRat_add, CReal.mul_add, creal_add4_rearr]

private theorem evalQPolyComplex_addRaw (a b : FmpqPoly) (z : CComplex) :
    evalQPolyComplex (qPolyAddRaw a b) z =
      CComplex.cAdd (evalQPolyComplex a z) (evalQPolyComplex b z) := by
  induction a generalizing b with
  | nil => simp [qPolyAddRaw, evalQPolyComplex, evalComplexPoly, CComplex.zero_cAdd]
  | cons a as ih =>
    cases b with
    | nil => simp [qPolyAddRaw, evalQPolyComplex, evalComplexPoly, CComplex.cAdd_zero]
    | cons b bs =>
      simp only [qPolyAddRaw, evalQPolyComplex, evalComplexPoly, List.map_cons] at ih ⊢
      rw [ih bs, CComplex.ofRat_add, CComplex.cMul_cAdd]
      rw [CComplex.cAdd_assoc, ← CComplex.cAdd_assoc (CComplex.ofRat b),
        CComplex.cAdd_comm (CComplex.ofRat b), CComplex.cAdd_assoc (CComplex.cMul z _),
        ← CComplex.cAdd_assoc]

theorem evalQPolyReal_add (a b : FmpqPoly) (x : CReal) :
    evalQPolyReal (qPolyAdd a b) x = evalQPolyReal a x + evalQPolyReal b x := by
  rw [qPolyAdd, evalQPolyReal_normalise, evalQPolyReal_addRaw]

theorem evalQPolyComplex_add (a b : FmpqPoly) (z : CComplex) :
    evalQPolyComplex (qPolyAdd a b) z =
      CComplex.cAdd (evalQPolyComplex a z) (evalQPolyComplex b z) := by
  rw [qPolyAdd, evalQPolyComplex_normalise, evalQPolyComplex_addRaw]

private theorem evalQPolyReal_map_scale (c : Rat) (p : FmpqPoly) (x : CReal) :
    evalQPolyReal (p.map fun y => c * y) x = CReal.ofRat c * evalQPolyReal p x := by
  induction p with
  | nil => simp [evalQPolyReal, evalRealPoly, CReal.mul_zero]
  | cons a as ih =>
    simp only [evalQPolyReal, evalRealPoly, List.map_cons] at ih ⊢
    rw [ih, CReal.ofRat_mul, CReal.mul_add, ← CReal.mul_assoc, CReal.mul_comm x (CReal.ofRat c),
      CReal.mul_assoc]

private theorem evalQPolyComplex_map_scale (c : Rat) (p : FmpqPoly) (z : CComplex) :
    evalQPolyComplex (p.map fun y => c * y) z =
      CComplex.cMul (CComplex.ofRat c) (evalQPolyComplex p z) := by
  induction p with
  | nil => simp [evalQPolyComplex, evalComplexPoly, CComplex.cMul_zero]
  | cons a as ih =>
    simp only [evalQPolyComplex, evalComplexPoly, List.map_cons] at ih ⊢
    rw [ih, CComplex.ofRat_mul, CComplex.cMul_cAdd, ← CComplex.cMul_assoc,
      CComplex.cMul_comm z (CComplex.ofRat c), CComplex.cMul_assoc]

theorem evalQPolyReal_scale (c : Rat) (p : FmpqPoly) (x : CReal) :
    evalQPolyReal (qPolyScale c p) x = CReal.ofRat c * evalQPolyReal p x := by
  rw [qPolyScale, evalQPolyReal_normalise, evalQPolyReal_map_scale]

theorem evalQPolyComplex_scale (c : Rat) (p : FmpqPoly) (z : CComplex) :
    evalQPolyComplex (qPolyScale c p) z =
      CComplex.cMul (CComplex.ofRat c) (evalQPolyComplex p z) := by
  rw [qPolyScale, evalQPolyComplex_normalise, evalQPolyComplex_map_scale]

theorem evalQPolyReal_neg (p : FmpqPoly) (x : CReal) :
    evalQPolyReal (qPolyNeg p) x = -evalQPolyReal p x := by
  rw [qPolyNeg, evalQPolyReal_normalise]
  induction p with
  | nil => simp [evalQPolyReal, evalRealPoly, CReal.neg_zero]
  | cons a as ih =>
    simp only [evalQPolyReal, evalRealPoly, List.map_cons] at ih ⊢
    rw [ih, CReal.ofRat_neg, CReal.mul_neg, CReal.neg_add]

theorem evalQPolyComplex_neg (p : FmpqPoly) (z : CComplex) :
    evalQPolyComplex (qPolyNeg p) z = CComplex.cNeg (evalQPolyComplex p z) := by
  rw [qPolyNeg, evalQPolyComplex_normalise]
  induction p with
  | nil =>
    apply Prod.ext <;> simp [evalQPolyComplex, evalComplexPoly, CComplex.cNeg, CComplex.zero,
      CReal.neg_zero]
  | cons a as ih =>
    simp only [evalQPolyComplex, evalComplexPoly, List.map_cons] at ih ⊢
    rw [ih, CComplex.ofRat_neg, CComplex.cMul_cNeg]
    apply Prod.ext <;> simp [CComplex.cAdd, CComplex.cNeg, CReal.neg_add]

theorem evalQPolyReal_sub (a b : FmpqPoly) (x : CReal) :
    evalQPolyReal (qPolySub a b) x = evalQPolyReal a x - evalQPolyReal b x := by
  rw [qPolySub, evalQPolyReal_add, evalQPolyReal_neg, CReal.sub_eq_add_neg]

theorem evalQPolyComplex_sub (a b : FmpqPoly) (z : CComplex) :
    evalQPolyComplex (qPolySub a b) z =
      CComplex.cSub (evalQPolyComplex a z) (evalQPolyComplex b z) := by
  rw [qPolySub, evalQPolyComplex_add, evalQPolyComplex_neg, CComplex.cSub_eq_cAdd_cNeg]

theorem evalQPolyReal_mul (a b : FmpqPoly) (x : CReal) :
    evalQPolyReal (qPolyMul a b) x = evalQPolyReal a x * evalQPolyReal b x := by
  rw [qPolyMul, evalQPolyReal_normalise]
  induction a with
  | nil => simp [qPolyMulRaw, evalQPolyReal, evalRealPoly, CReal.zero_mul]
  | cons c cs ih =>
    simp only [qPolyMulRaw]
    rw [evalQPolyReal_addRaw, evalQPolyReal_map_scale]
    have hshift : evalQPolyReal (0 :: qPolyMulRaw cs b) x =
        x * evalQPolyReal (qPolyMulRaw cs b) x := by
      simp [evalQPolyReal, evalRealPoly, CReal.ofRat_zero, CReal.zero_add]
    rw [hshift, ih]
    simp only [evalQPolyReal, evalRealPoly, List.map_cons]
    rw [CReal.add_mul, CReal.mul_assoc]

theorem evalQPolyComplex_mul (a b : FmpqPoly) (z : CComplex) :
    evalQPolyComplex (qPolyMul a b) z =
      CComplex.cMul (evalQPolyComplex a z) (evalQPolyComplex b z) := by
  rw [qPolyMul, evalQPolyComplex_normalise]
  induction a with
  | nil => simp [qPolyMulRaw, evalQPolyComplex, evalComplexPoly, CComplex.zero_cMul]
  | cons c cs ih =>
    simp only [qPolyMulRaw]
    rw [evalQPolyComplex_addRaw, evalQPolyComplex_map_scale]
    have hshift : evalQPolyComplex (0 :: qPolyMulRaw cs b) z =
        CComplex.cMul z (evalQPolyComplex (qPolyMulRaw cs b) z) := by
      simp [evalQPolyComplex, evalComplexPoly, CComplex.ofRat, CReal.ofRat_zero]
      exact CComplex.zero_cAdd _
    rw [hshift, ih]
    simp only [evalQPolyComplex, evalComplexPoly, List.map_cons]
    rw [CComplex.cAdd_cMul, CComplex.cMul_assoc]

private theorem evalZPolyReal_addRaw (a b : FmpzPoly) (x : CReal) :
    evalZPolyReal (zPolyAddRaw a b) x = evalZPolyReal a x + evalZPolyReal b x := by
  induction a generalizing b with
  | nil => simp [zPolyAddRaw, evalZPolyReal, evalRealPoly, CReal.zero_add]
  | cons a as ih =>
    cases b with
    | nil => simp [zPolyAddRaw, evalZPolyReal, evalRealPoly, CReal.add_zero]
    | cons b bs =>
      simp only [zPolyAddRaw, evalZPolyReal, evalRealPoly, List.map_cons] at ih ⊢
      rw [ih bs, Rat.intCast_add, CReal.ofRat_add, CReal.mul_add, creal_add4_rearr]

theorem evalZPolyReal_add (a b : FmpzPoly) (x : CReal) :
    evalZPolyReal (zPolyAdd a b) x = evalZPolyReal a x + evalZPolyReal b x := by
  rw [zPolyAdd, evalZPolyReal_normalise, evalZPolyReal_addRaw]

theorem evalZPolyReal_neg (p : FmpzPoly) (x : CReal) :
    evalZPolyReal (zPolyNeg p) x = -evalZPolyReal p x := by
  rw [zPolyNeg, evalZPolyReal_normalise]
  induction p with
  | nil => simp [evalZPolyReal, evalRealPoly, CReal.neg_zero]
  | cons a as ih =>
    simp only [evalZPolyReal, evalRealPoly, List.map_cons] at ih ⊢
    rw [ih, Rat.intCast_neg, CReal.ofRat_neg, CReal.mul_neg, CReal.neg_add]

theorem evalZPolyReal_sub (a b : FmpzPoly) (x : CReal) :
    evalZPolyReal (zPolySub a b) x = evalZPolyReal a x - evalZPolyReal b x := by
  rw [zPolySub, evalZPolyReal_add, evalZPolyReal_neg, CReal.sub_eq_add_neg]

private theorem evalZPolyReal_map_scale (c : Int) (p : FmpzPoly) (x : CReal) :
    evalZPolyReal (p.map fun y => c * y) x = CReal.ofRat (c : Rat) * evalZPolyReal p x := by
  induction p with
  | nil => simp [evalZPolyReal, evalRealPoly, CReal.mul_zero]
  | cons a as ih =>
    simp only [evalZPolyReal, evalRealPoly, List.map_cons] at ih ⊢
    rw [ih, Rat.intCast_mul, CReal.ofRat_mul, CReal.mul_add, ← CReal.mul_assoc,
      CReal.mul_comm x (CReal.ofRat (c : Rat)), CReal.mul_assoc]

theorem evalZPolyReal_scale (c : Int) (p : FmpzPoly) (x : CReal) :
    evalZPolyReal (zPolyScale c p) x = CReal.ofRat (c : Rat) * evalZPolyReal p x := by
  rw [zPolyScale, evalZPolyReal_normalise, evalZPolyReal_map_scale]

theorem evalZPolyReal_mul (a b : FmpzPoly) (x : CReal) :
    evalZPolyReal (zPolyMul a b) x = evalZPolyReal a x * evalZPolyReal b x := by
  rw [zPolyMul, evalZPolyReal_normalise]
  induction a with
  | nil => simp [zPolyMulRaw, evalZPolyReal, evalRealPoly, CReal.zero_mul]
  | cons c cs ih =>
    simp only [zPolyMulRaw]
    rw [evalZPolyReal_addRaw, evalZPolyReal_map_scale]
    have hshift : evalZPolyReal (0 :: zPolyMulRaw cs b) x =
        x * evalZPolyReal (zPolyMulRaw cs b) x := by
      simp [evalZPolyReal, evalRealPoly, CReal.ofRat_zero, CReal.zero_add]
    rw [hshift, ih]
    simp only [evalZPolyReal, evalRealPoly, List.map_cons]
    rw [CReal.add_mul, CReal.mul_assoc]

/-- Univariate ideal-reduction soundness over `CComplex`: if `a = q * b + r` and `b(z) = 0`,
then `a(z) = r(z)`. -/
theorem qPolyDivrem_eval_eq {q r a b : FmpqPoly} {z : CComplex}
    (hdiv : qPolyDivremSpec q r a b) (hb : evalQPolyComplex b z = CComplex.zero) :
    evalQPolyComplex a z = evalQPolyComplex r z := by
  have heq := hdiv.2.2.2.2
  rw [← evalQPolyComplex_normalise a z, heq, evalQPolyComplex_add, evalQPolyComplex_mul,
    evalQPolyComplex_normalise, hb, CComplex.cMul_zero, CComplex.zero_cAdd]

/-- Univariate ideal-reduction soundness over `CReal`. -/
theorem qPolyDivrem_evalReal_eq {q r a b : FmpqPoly} {x : CReal}
    (hdiv : qPolyDivremSpec q r a b) (hb : evalQPolyReal b x = 0) :
    evalQPolyReal a x = evalQPolyReal r x := by
  have heq := hdiv.2.2.2.2
  rw [← evalQPolyReal_normalise a x, heq, evalQPolyReal_add, evalQPolyReal_mul,
    evalQPolyReal_normalise, hb, CReal.mul_zero, CReal.zero_add]

/-! ### Multivariate Ring Homomorphism & Ideal-Reduction Soundness -/

private theorem evalMpolyTermsComplex_append (xs ys : List MpolyTerm) (v : Nat → CComplex) :
    evalMpolyTermsComplex (xs ++ ys) v =
      CComplex.cAdd (evalMpolyTermsComplex xs v) (evalMpolyTermsComplex ys v) := by
  induction xs with
  | nil => simp [evalMpolyTermsComplex, CComplex.zero_cAdd]
  | cons t ts ih =>
    simp only [List.cons_append, evalMpolyTermsComplex, ih, CComplex.cAdd_assoc]

private theorem evalMpolyTermsComplex_insertTerm (t : MpolyTerm) (ts : List MpolyTerm)
    (v : Nat → CComplex) :
    evalMpolyTermsComplex (mpolyInsertTerm t ts) v =
      CComplex.cAdd
        (CComplex.cMul (CComplex.ofRat (t.coeff : Rat)) (evalMonomialComplex t.exp v))
        (evalMpolyTermsComplex ts v) := by
  induction ts with
  | nil =>
    dsimp [mpolyInsertTerm]
    by_cases h0 : t.coeff = 0
    · simp only [h0, ite_true, evalMpolyTermsComplex, Rat.intCast_zero]
      change CComplex.zero = CComplex.cAdd (CComplex.cMul CComplex.zero _) CComplex.zero
      rw [CComplex.zero_cMul, CComplex.zero_cAdd]
    · simp [h0, evalMpolyTermsComplex]
  | cons h hs ih =>
    dsimp [mpolyInsertTerm]
    by_cases h0 : t.coeff = 0
    · simp only [h0, ite_true, Rat.intCast_zero]
      change evalMpolyTermsComplex (h :: hs) v =
        CComplex.cAdd (CComplex.cMul CComplex.zero _) (evalMpolyTermsComplex (h :: hs) v)
      rw [CComplex.zero_cMul, CComplex.zero_cAdd]
    · simp only [h0, ite_false]
      cases hcmp : mpolyExpCmp t.exp h.exp with
      | gt => simp [evalMpolyTermsComplex]
      | lt =>
        simp only [evalMpolyTermsComplex, ih]
        rw [← CComplex.cAdd_assoc,
          CComplex.cAdd_comm (CComplex.cMul _ (evalMonomialComplex h.exp v)),
          CComplex.cAdd_assoc]
      | eq =>
        have hexp : t.exp = h.exp := by
          clear ih h0
          generalize t.exp = e1, h.exp = e2 at hcmp
          induction e1 generalizing e2 with
          | nil => cases e2 <;> simp [mpolyExpCmp] at hcmp ⊢
          | cons x xs ihx =>
            cases e2 with
            | nil => simp [mpolyExpCmp] at hcmp
            | cons y ys =>
              simp only [mpolyExpCmp] at hcmp
              split at hcmp
              · contradiction
              · split at hcmp
                · contradiction
                · have hxy : x = y := by omega
                  rw [hxy, ihx ys hcmp]
        rw [hexp]
        have hcomb : CComplex.cAdd
            (CComplex.cMul (CComplex.ofRat (t.coeff : Rat)) (evalMonomialComplex h.exp v))
            (CComplex.cMul (CComplex.ofRat (h.coeff : Rat)) (evalMonomialComplex h.exp v)) =
            CComplex.cMul (CComplex.ofRat ((t.coeff + h.coeff : Int) : Rat))
              (evalMonomialComplex h.exp v) := by
          rw [Rat.intCast_add, CComplex.ofRat_add, CComplex.cAdd_cMul]
        by_cases hsum : t.coeff + h.coeff = 0
        · simp only [hsum, ite_true]
          rw [evalMpolyTermsComplex, ← CComplex.cAdd_assoc, hcomb, hsum, Rat.intCast_zero]
          change evalMpolyTermsComplex hs v =
            CComplex.cAdd (CComplex.cMul CComplex.zero _) (evalMpolyTermsComplex hs v)
          rw [CComplex.zero_cMul, CComplex.zero_cAdd]
        · simp only [hsum, ite_false, evalMpolyTermsComplex]
          rw [← CComplex.cAdd_assoc, hcomb]

private theorem evalMpolyTermsComplex_foldl_insert (acc ts : List MpolyTerm)
    (v : Nat → CComplex) :
    evalMpolyTermsComplex (ts.foldl (fun a t => mpolyInsertTerm t a) acc) v =
      CComplex.cAdd (evalMpolyTermsComplex acc v) (evalMpolyTermsComplex ts v) := by
  induction ts generalizing acc with
  | nil => simp [evalMpolyTermsComplex, CComplex.cAdd_zero]
  | cons t ts ih =>
    simp only [List.foldl_cons, evalMpolyTermsComplex]
    rw [ih, evalMpolyTermsComplex_insertTerm]
    rw [CComplex.cAdd_comm (CComplex.cMul _ _) (evalMpolyTermsComplex acc v), CComplex.cAdd_assoc]

theorem evalMpolyComplex_canon (p : FmpzMpoly) (v : Nat → CComplex) :
    evalMpolyComplex (mpolyCanon p) v = evalMpolyComplex p v := by
  unfold evalMpolyComplex mpolyCanon
  rw [evalMpolyTermsComplex_foldl_insert]
  simp [evalMpolyTermsComplex, CComplex.zero_cAdd]

theorem evalMpolyComplex_add (a b : FmpzMpoly) (v : Nat → CComplex) :
    evalMpolyComplex (mpolyAdd a b) v =
      CComplex.cAdd (evalMpolyComplex a v) (evalMpolyComplex b v) := by
  unfold mpolyAdd
  rw [evalMpolyComplex_canon]
  exact evalMpolyTermsComplex_append a.terms b.terms v

theorem evalMpolyComplex_neg (p : FmpzMpoly) (v : Nat → CComplex) :
    evalMpolyComplex (mpolyNeg p) v = CComplex.cNeg (evalMpolyComplex p v) := by
  unfold mpolyNeg
  rw [evalMpolyComplex_canon]
  unfold evalMpolyComplex
  induction p.terms with
  | nil =>
    apply Prod.ext <;> simp [evalMpolyTermsComplex, CComplex.cNeg, CComplex.zero, CReal.neg_zero]
  | cons t ts ih =>
    simp only [List.map_cons, evalMpolyTermsComplex] at ih ⊢
    rw [ih, Rat.intCast_neg, CComplex.ofRat_neg, CComplex.cNeg_cMul]
    apply Prod.ext <;> simp [CComplex.cAdd, CComplex.cNeg, CReal.neg_add]

theorem evalMpolyComplex_sub (a b : FmpzMpoly) (v : Nat → CComplex) :
    evalMpolyComplex (mpolySub a b) v =
      CComplex.cSub (evalMpolyComplex a v) (evalMpolyComplex b v) := by
  rw [mpolySub, evalMpolyComplex_add, evalMpolyComplex_neg, CComplex.cSub_eq_cAdd_cNeg]

private theorem evalMonomialComplexAux_add (idx : Nat) (e1 e2 : MpolyExp)
    (h : e1.length = e2.length) (v : Nat → CComplex) :
    evalMonomialComplexAux idx (mpolyExpAdd e1 e2) v =
      CComplex.cMul (evalMonomialComplexAux idx e1 v) (evalMonomialComplexAux idx e2 v) := by
  induction e1 generalizing e2 idx with
  | nil =>
    cases e2 with
    | nil => simp [mpolyExpAdd, evalMonomialComplexAux, CComplex.one_cMul]
    | cons _ _ => simp at h
  | cons a as ih =>
    cases e2 with
    | nil => simp at h
    | cons b bs =>
      simp only [List.length_cons, Nat.succ.injEq] at h
      simp only [mpolyExpAdd, evalMonomialComplexAux, CComplex.cPow_add, ih (idx + 1) bs h]
      rw [CComplex.cMul_assoc, ← CComplex.cMul_assoc (CComplex.cPow (v idx) b),
        CComplex.cMul_comm (CComplex.cPow (v idx) b),
        CComplex.cMul_assoc (evalMonomialComplexAux (idx + 1) as v), ← CComplex.cMul_assoc]

theorem evalMpolyComplex_mul {a b : FmpzMpoly}
    (ha : ∀ t ∈ a.terms, t.exp.length = a.nvars)
    (hb : ∀ t ∈ b.terms, t.exp.length = a.nvars) (v : Nat → CComplex) :
    evalMpolyComplex (mpolyMul a b) v =
      CComplex.cMul (evalMpolyComplex a v) (evalMpolyComplex b v) := by
  unfold mpolyMul
  rw [evalMpolyComplex_canon]
  unfold evalMpolyComplex
  suffices hgen : ∀ (as bs : List MpolyTerm),
      (∀ t ∈ as, t.exp.length = a.nvars) →
      (∀ t ∈ bs, t.exp.length = a.nvars) →
      evalMpolyTermsComplex
        (as.flatMap fun ta => bs.map fun tb => ⟨ta.coeff * tb.coeff, mpolyExpAdd ta.exp tb.exp⟩)
        v = CComplex.cMul (evalMpolyTermsComplex as v) (evalMpolyTermsComplex bs v) from
    hgen a.terms b.terms ha hb
  intro as bs
  induction as with
  | nil => intro _ _; simp [evalMpolyTermsComplex, CComplex.zero_cMul]
  | cons ta tas ih =>
    intro hta_all hbs_all
    have hta : ta.exp.length = a.nvars := hta_all ta (by simp)
    have htas : ∀ t ∈ tas, t.exp.length = a.nvars := fun t ht => hta_all t (by simp [ht])
    simp only [List.flatMap_cons, evalMpolyTermsComplex_append, evalMpolyTermsComplex,
      CComplex.cAdd_cMul, ih htas hbs_all]
    congr 1
    clear ih htas hta_all
    induction bs with
    | nil => simp [evalMpolyTermsComplex, CComplex.cMul_zero]
    | cons tb tbs ihb =>
      have htb : tb.exp.length = a.nvars := hbs_all tb (by simp)
      have htbs : ∀ t ∈ tbs, t.exp.length = a.nvars := fun t ht => hbs_all t (by simp [ht])
      simp only [List.map_cons, evalMpolyTermsComplex, CComplex.cMul_cAdd, ihb htbs]
      congr 1
      rw [Rat.intCast_mul, CComplex.ofRat_mul, evalMonomialComplex,
        evalMonomialComplexAux_add 0 ta.exp tb.exp (by rw [hta, htb])]
      unfold evalMonomialComplex
      rw [CComplex.cMul_assoc, ← CComplex.cMul_assoc (CComplex.ofRat (tb.coeff : Rat)),
        CComplex.cMul_comm (CComplex.ofRat (tb.coeff : Rat)),
        CComplex.cMul_assoc (evalMonomialComplexAux 0 ta.exp v), ← CComplex.cMul_assoc]

/-- Multivariate ideal-reduction soundness: if `f = ∑ q_k * g_k + r` (`mpolyDivremIdealSpec`) and
every generator `g ∈ gens` vanishes at `v`, then `f(v) = r(v)`. -/
theorem mpolyDivremIdeal_eval_eq {qs : List FmpzMpoly} {r f : FmpzMpoly} {gens : List FmpzMpoly}
    {v : Nat → CComplex}
    (hspec : mpolyDivremIdealSpec qs r f gens)
    (hgens_nv : ∀ g ∈ gens, g.nvars = f.nvars ∧ ∀ t ∈ g.terms, t.exp.length = g.nvars)
    (hvan : ∀ g ∈ gens, evalMpolyComplex g v = CComplex.zero) :
    evalMpolyComplex f v = evalMpolyComplex r v := by
  obtain ⟨_, _, _, hqs, _, hfold⟩ := hspec
  rw [← evalMpolyComplex_canon f v, hfold]
  have hzip_mem : ∀ p ∈ qs.zip gens,
      (p.1.nvars = f.nvars ∧ ∀ t ∈ p.1.terms, t.exp.length = p.1.nvars) ∧
      (p.2.nvars = f.nvars ∧ ∀ t ∈ p.2.terms, t.exp.length = p.2.nvars) ∧
      evalMpolyComplex p.2 v = CComplex.zero := by
    intro p hp
    have hp1 : p.1 ∈ qs := List.of_mem_zip hp |>.1
    have hp2 : p.2 ∈ gens := List.of_mem_zip hp |>.2
    obtain ⟨hqnv, hqcan⟩ := hqs p.1 hp1
    exact ⟨⟨hqnv, fun t ht => (hqcan.1 t ht).2⟩, hgens_nv p.2 hp2, hvan p.2 hp2⟩
  suffices hgen : ∀ (pairs : List (FmpzMpoly × FmpzMpoly)) (acc : FmpzMpoly),
      (∀ p ∈ pairs,
        (p.1.nvars = f.nvars ∧ ∀ t ∈ p.1.terms, t.exp.length = p.1.nvars) ∧
        (p.2.nvars = f.nvars ∧ ∀ t ∈ p.2.terms, t.exp.length = p.2.nvars) ∧
        evalMpolyComplex p.2 v = CComplex.zero) →
      evalMpolyComplex (pairs.foldl (fun a p => mpolyAdd a (mpolyMul p.1 p.2)) acc) v =
        evalMpolyComplex acc v from
    hgen (qs.zip gens) r hzip_mem
  intro pairs
  induction pairs with
  | nil => intro acc _; rfl
  | cons p ps ih =>
    intro acc hmem
    simp only [List.foldl_cons]
    rw [ih _ (fun q hq => hmem q (by simp [hq]))]
    obtain ⟨⟨h1nv, h1t⟩, ⟨h2nv, h2t⟩, h2z⟩ := hmem p (by simp)
    rw [evalMpolyComplex_add, evalMpolyComplex_mul h1t (by rw [h1nv, ← h2nv]; exact h2t),
      h2z, CComplex.cMul_zero, CComplex.cAdd_zero]

/-- Fraction-field soundness: `mpolyQEquiv a b` implies equal evaluation at any `v` where both
denominators evaluate nonzero. -/
theorem mpolyQEquiv_eval_eq {a b : FmpzMpolyQ} {v : Nat → CComplex}
    (heq : mpolyQEquiv a b)
    (ha_can : mpolyIsCanonical a.num ∧ mpolyIsCanonical a.den ∧ a.num.nvars = a.den.nvars)
    (hb_can : mpolyIsCanonical b.num ∧ mpolyIsCanonical b.den ∧ b.num.nvars = b.den.nvars)
    (hda : evalMpolyComplex a.den v ≠ CComplex.zero)
    (hdb : evalMpolyComplex b.den v ≠ CComplex.zero) :
    evalMpolyQComplex a v = evalMpolyQComplex b v := by
  have hnv : a.num.nvars = b.num.nvars := heq.1
  have hmul : evalMpolyComplex (mpolyMul a.num b.den) v =
      evalMpolyComplex (mpolyMul b.num a.den) v := congrArg (fun p => evalMpolyComplex p v) heq.2
  rw [evalMpolyComplex_mul (fun t ht => (ha_can.1.1 t ht).2)
        (fun t ht => by rw [hnv, hb_can.2.2]; exact (hb_can.2.1.1 t ht).2),
      evalMpolyComplex_mul (fun t ht => (hb_can.1.1 t ht).2)
        (fun t ht => by rw [← hnv, ha_can.2.2]; exact (ha_can.2.1.1 t ht).2)] at hmul
  unfold evalMpolyQComplex CComplex.cDiv
  have h1 := congrArg (fun x => CComplex.cMul x
      (CComplex.cMul (CComplex.cInv (evalMpolyComplex a.den v))
                     (CComplex.cInv (evalMpolyComplex b.den v)))) hmul
  have hlhs : CComplex.cMul (CComplex.cMul (evalMpolyComplex a.num v) (evalMpolyComplex b.den v))
      (CComplex.cMul (CComplex.cInv (evalMpolyComplex a.den v))
                     (CComplex.cInv (evalMpolyComplex b.den v))) =
      CComplex.cMul (evalMpolyComplex a.num v) (CComplex.cInv (evalMpolyComplex a.den v)) := by
    rw [CComplex.cMul_assoc,
      CComplex.cMul_comm (CComplex.cInv (evalMpolyComplex a.den v))
        (CComplex.cInv (evalMpolyComplex b.den v)),
      ← CComplex.cMul_assoc (evalMpolyComplex b.den v),
      CComplex.cMul_cInv_cancel hdb, CComplex.one_cMul]
  have hrhs : CComplex.cMul (CComplex.cMul (evalMpolyComplex b.num v) (evalMpolyComplex a.den v))
      (CComplex.cMul (CComplex.cInv (evalMpolyComplex a.den v))
                     (CComplex.cInv (evalMpolyComplex b.den v))) =
      CComplex.cMul (evalMpolyComplex b.num v) (CComplex.cInv (evalMpolyComplex b.den v)) := by
    rw [CComplex.cMul_assoc, ← CComplex.cMul_assoc (evalMpolyComplex a.den v),
      CComplex.cMul_cInv_cancel hda, CComplex.one_cMul]
  rw [hlhs, hrhs] at h1
  exact h1

end

/-! ## 4. Polynomial Lipschitz Continuity & Constructive Bisection IVT -/

@[expose] public section

/-- Uniform bound on `|evalQPoly p x|` for `|x| ≤ M` (`M ≥ 0`). -/
def qPolyAbsBound : FmpqPoly → Rat → Rat
  | [], _ => 0
  | c :: cs, M => c.abs + M * qPolyAbsBound cs M

/-- Uniform Lipschitz constant for `evalQPoly p` on `[-M, M]` (`M ≥ 0`). -/
def qPolyLip : FmpqPoly → Rat → Rat
  | [], _ => 0
  | _ :: cs, M => qPolyAbsBound cs M + M * qPolyLip cs M

/-- Single bisection step preserving `p(lo) ≤ 0 ≤ p(hi)`. -/
def bisectStep (p : FmpqPoly) (iv : Rat × Rat) : Rat × Rat :=
  let mid := (iv.1 + iv.2) / 2
  if evalQPoly p mid ≤ 0 then (mid, iv.2) else (iv.1, mid)

/-- `n`-th bisection interval `(lo_n, hi_n)` starting from `(a, b)`. -/
def bisectIter (p : FmpqPoly) (a b : Rat) : Nat → Rat × Rat
  | 0 => (a, b)
  | n + 1 => bisectStep p (bisectIter p a b n)

end

private theorem qPolyAbsBound_nonneg (p : FmpqPoly) {M : Rat} (hM : 0 ≤ M) :
    0 ≤ qPolyAbsBound p M := by
  induction p with
  | nil => exact Rat.le_refl
  | cons c cs ih =>
    dsimp [qPolyAbsBound]
    have h1 : 0 ≤ c.abs := Rat.abs_nonneg
    have h2 : 0 ≤ M * qPolyAbsBound cs M := Rat.mul_nonneg hM ih
    grind

private theorem qPolyLip_nonneg (p : FmpqPoly) {M : Rat} (hM : 0 ≤ M) :
    0 ≤ qPolyLip p M := by
  induction p with
  | nil => exact Rat.le_refl
  | cons _ cs ih =>
    dsimp [qPolyLip]
    have h1 := qPolyAbsBound_nonneg cs hM
    have h2 : 0 ≤ M * qPolyLip cs M := Rat.mul_nonneg hM ih
    grind

private theorem creal_abs_bound_mul {x y : CReal} {A B : Rat} (_hA : 0 ≤ A) (hB : 0 ≤ B)
    (hx : CReal.ofRat (-A) ≤ x ∧ x ≤ CReal.ofRat A)
    (hy : CReal.ofRat (-B) ≤ y ∧ y ≤ CReal.ofRat B) :
    CReal.ofRat (-(A * B)) ≤ x * y ∧ x * y ≤ CReal.ofRat (A * B) := by
  have hB0 : (0 : CReal) ≤ CReal.ofRat B := (CReal.ofRat_le_iff 0 B).mpr hB
  cases CReal.le_total 0 x with
  | inl hx0 =>
    have hlo : CReal.ofRat (-(A * B)) ≤ x * y := by
      have h1 := CReal.mul_le_mul_of_nonneg_left hy.1 hx0
      have h2 := CReal.mul_le_mul_of_nonneg_right hx.2 hB0
      have h3 := CReal.neg_le_neg h2
      rw [← CReal.mul_neg, ← CReal.mul_neg, ← CReal.ofRat_neg B,
        ← CReal.ofRat_mul, show A * -B = -(A * B) by grind] at h3
      exact CReal.le_trans h3 h1
    have hhi : x * y ≤ CReal.ofRat (A * B) := by
      have h1 := CReal.mul_le_mul_of_nonneg_left hy.2 hx0
      have h2 := CReal.mul_le_mul_of_nonneg_right hx.2 hB0
      rw [← CReal.ofRat_mul] at h2
      exact CReal.le_trans h1 h2
    exact ⟨hlo, hhi⟩
  | inr hx0 =>
    have hnx0 : 0 ≤ -x := by have := CReal.neg_le_neg hx0; rwa [CReal.neg_zero] at this
    have hnxA : -x ≤ CReal.ofRat A := by
      have := CReal.neg_le_neg hx.1; rwa [← CReal.ofRat_neg, Rat.neg_neg] at this
    have hlo : CReal.ofRat (-(A * B)) ≤ x * y := by
      have h1 := CReal.mul_le_mul_of_nonneg_left hy.2 hnx0
      have h2 := CReal.mul_le_mul_of_nonneg_right hnxA hB0
      have h3 := CReal.neg_le_neg (CReal.le_trans h1 h2)
      rwa [CReal.neg_mul, CReal.neg_neg, ← CReal.ofRat_mul, ← CReal.ofRat_neg] at h3
    have hhi : x * y ≤ CReal.ofRat (A * B) := by
      have hny : -y ≤ CReal.ofRat B := by
        have := CReal.neg_le_neg hy.1; rwa [← CReal.ofRat_neg, Rat.neg_neg] at this
      have h1 := CReal.mul_le_mul_of_nonneg_left hny hnx0
      have h2 := CReal.mul_le_mul_of_nonneg_right hnxA hB0
      have h3 := CReal.le_trans h1 h2
      rwa [CReal.neg_mul, CReal.mul_neg, CReal.neg_neg, ← CReal.ofRat_mul] at h3
    exact ⟨hlo, hhi⟩

private theorem creal_abs_bound_add {x y : CReal} {A B : Rat}
    (hx : CReal.ofRat (-A) ≤ x ∧ x ≤ CReal.ofRat A)
    (hy : CReal.ofRat (-B) ≤ y ∧ y ≤ CReal.ofRat B) :
    CReal.ofRat (-(A + B)) ≤ x + y ∧ x + y ≤ CReal.ofRat (A + B) := by
  constructor
  · have h1 := CReal.add_le_add_right y hx.1
    have h2 := CReal.add_le_add_left (CReal.ofRat (-A)) hy.1
    have h3 := CReal.le_trans h2 h1
    rw [← CReal.ofRat_add] at h3
    rwa [show -(A + B) = -A + -B by grind]
  · have h1 := CReal.add_le_add_right y hx.2
    have h2 := CReal.add_le_add_left (CReal.ofRat A) hy.2
    have h3 := CReal.le_trans h1 h2
    rwa [← CReal.ofRat_add] at h3

private theorem evalQPolyReal_abs_bound (p : FmpqPoly) {x : CReal} {M : Rat} (hM : 0 ≤ M)
    (hx : CReal.ofRat (-M) ≤ x ∧ x ≤ CReal.ofRat M) :
    CReal.ofRat (-(qPolyAbsBound p M)) ≤ evalQPolyReal p x ∧
    evalQPolyReal p x ≤ CReal.ofRat (qPolyAbsBound p M) := by
  induction p with
  | nil =>
    simp only [qPolyAbsBound, Rat.neg_zero, evalQPolyReal, evalRealPoly, List.map_nil]
    exact ⟨CReal.le_refl _, CReal.le_refl _⟩
  | cons c cs ih =>
    simp only [qPolyAbsBound, evalQPolyReal, evalRealPoly, List.map_cons] at ih ⊢
    have hc : CReal.ofRat (-c.abs) ≤ CReal.ofRat c ∧ CReal.ofRat c ≤ CReal.ofRat c.abs := by
      have hab := rat_abs_le_iff_loc.mp (Rat.le_refl (a := c.abs))
      exact ⟨(CReal.ofRat_le_iff _ _).mpr hab.1, (CReal.ofRat_le_iff _ _).mpr hab.2⟩
    have hm := creal_abs_bound_mul hM (qPolyAbsBound_nonneg cs hM) hx ih
    exact creal_abs_bound_add hc hm

public theorem evalQPolyReal_lipschitz (p : FmpqPoly) {x y : CReal} {M δ : Rat}
    (hM : 0 ≤ M) (hδ : 0 ≤ δ)
    (hx : CReal.ofRat (-M) ≤ x ∧ x ≤ CReal.ofRat M)
    (hy : CReal.ofRat (-M) ≤ y ∧ y ≤ CReal.ofRat M)
    (hd : CReal.ofRat (-δ) ≤ x - y ∧ x - y ≤ CReal.ofRat δ) :
    CReal.ofRat (-(qPolyLip p M * δ)) ≤ evalQPolyReal p x - evalQPolyReal p y ∧
    evalQPolyReal p x - evalQPolyReal p y ≤ CReal.ofRat (qPolyLip p M * δ) := by
  induction p with
  | nil =>
    simp only [qPolyLip, Rat.zero_mul, Rat.neg_zero, evalQPolyReal, evalRealPoly, List.map_nil,
      CReal.sub_self]
    exact ⟨CReal.le_refl _, CReal.le_refl _⟩
  | cons c cs ih =>
    simp only [qPolyLip, evalQPolyReal, evalRealPoly, List.map_cons] at ih ⊢
    have hsplit : (CReal.ofRat c + x * evalRealPoly (cs.map CReal.ofRat) x) -
        (CReal.ofRat c + y * evalRealPoly (cs.map CReal.ofRat) y) =
        (x - y) * evalRealPoly (cs.map CReal.ofRat) x +
        y * (evalRealPoly (cs.map CReal.ofRat) x - evalRealPoly (cs.map CReal.ofRat) y) := by
      rw [CReal.sub_mul, CReal.mul_sub]
      simp only [CReal.sub_eq_add_neg, CReal.neg_add]
      calc
        (CReal.ofRat c + x * evalRealPoly (cs.map CReal.ofRat) x) +
            (-CReal.ofRat c + -(y * evalRealPoly (cs.map CReal.ofRat) y))
          = (CReal.ofRat c + -CReal.ofRat c) +
            (x * evalRealPoly (cs.map CReal.ofRat) x +
              -(y * evalRealPoly (cs.map CReal.ofRat) y)) :=
            creal_add4_rearr _ _ _ _
        _ = x * evalRealPoly (cs.map CReal.ofRat) x +
            (-(y * evalRealPoly (cs.map CReal.ofRat) x) +
             (y * evalRealPoly (cs.map CReal.ofRat) x +
              -(y * evalRealPoly (cs.map CReal.ofRat) y))) := by
            rw [CReal.add_neg_cancel, CReal.zero_add,
              ← CReal.add_assoc (-(y * evalRealPoly (cs.map CReal.ofRat) x)),
              CReal.neg_add_cancel, CReal.zero_add]
        _ = _ := by rw [← CReal.add_assoc]
    rw [hsplit]
    have h1 := creal_abs_bound_mul hδ (qPolyAbsBound_nonneg cs hM) hd
      (evalQPolyReal_abs_bound cs hM hx)
    have h2 := creal_abs_bound_mul hM (Rat.mul_nonneg (qPolyLip_nonneg cs hM) hδ) hy ih
    have hsum := creal_abs_bound_add h1 h2
    have heq : (qPolyAbsBound cs M + M * qPolyLip cs M) * δ =
        δ * qPolyAbsBound cs M + M * (qPolyLip cs M * δ) := by grind
    rw [heq]; exact hsum

private theorem bisectIter_width (p : FmpqPoly) (a b : Rat) (n : Nat) :
    (bisectIter p a b n).2 - (bisectIter p a b n).1 = (b - a) * twoPowInv n := by
  induction n with
  | zero => simp [bisectIter, twoPowInv_zero_loc]
  | succ k ih =>
    simp only [bisectIter, bisectStep]
    split <;> rw [twoPowInv_succ_loc]
    · have : (bisectIter p a b k).2 - ((bisectIter p a b k).1 + (bisectIter p a b k).2) / 2 =
          ((bisectIter p a b k).2 - (bisectIter p a b k).1) / 2 := by grind
      rw [this, ih, Rat.div_def, Rat.div_def]; grind
    · have : ((bisectIter p a b k).1 + (bisectIter p a b k).2) / 2 - (bisectIter p a b k).1 =
          ((bisectIter p a b k).2 - (bisectIter p a b k).1) / 2 := by grind
      rw [this, ih, Rat.div_def, Rat.div_def]; grind

private theorem bisectIter_inv (p : FmpqPoly) {a b : Rat} (hab : a ≤ b)
    (ha : evalQPoly p a ≤ 0) (hb : 0 ≤ evalQPoly p b) (n : Nat) :
    (bisectIter p a b n).1 ≤ (bisectIter p a b n).2 ∧
    evalQPoly p (bisectIter p a b n).1 ≤ 0 ∧
    0 ≤ evalQPoly p (bisectIter p a b n).2 := by
  induction n with
  | zero => exact ⟨hab, ha, hb⟩
  | succ k ih =>
    obtain ⟨hle, hlo, hhi⟩ := ih
    simp only [bisectIter, bisectStep]
    split
    · rename_i hmid; exact ⟨by grind, hmid, hhi⟩
    · rename_i hmid; exact ⟨by grind, hlo, Rat.le_of_lt (Rat.not_le.mp hmid)⟩

private theorem bisectIter_nested (p : FmpqPoly) {a b : Rat} (hab : a ≤ b)
    {m n : Nat} (hmn : m ≤ n) :
    (bisectIter p a b m).1 ≤ (bisectIter p a b n).1 ∧
    (bisectIter p a b n).2 ≤ (bisectIter p a b m).2 := by
  induction hmn with
  | refl => exact ⟨Rat.le_refl, Rat.le_refl⟩
  | @step k hmk ih =>
    have hw : 0 ≤ (bisectIter p a b k).2 - (bisectIter p a b k).1 := by
      rw [bisectIter_width]; exact Rat.mul_nonneg (by grind) (twoPowInv_nonneg_loc k)
    simp only [bisectIter, bisectStep]
    split
    · exact ⟨by grind, ih.2⟩
    · exact ⟨ih.1, by grind⟩

/-- Constructive Intermediate Value Theorem for `FmpqPoly` over `CReal` (sign change `-` to `+`). -/
public theorem poly_ivt_exists_root (p : FmpqPoly) {a b : Rat} (hab : a < b)
    (ha : evalQPoly p a ≤ 0) (hb : 0 ≤ evalQPoly p b) :
    ∃ r : CReal, CReal.ofRat a ≤ r ∧ r ≤ CReal.ofRat b ∧ evalQPolyReal p r = 0 := by
  have hab_le : a ≤ b := Rat.le_of_lt hab
  obtain ⟨s, hs⟩ := rat_le_two_pow_of_nonneg (b - a) (by grind)
  let seq : RegSeq := {
    approx := fun n => (bisectIter p a b (n + s)).1
    regular := fun m n => by
      have hpair : ∀ i j : Nat, i ≤ j →
          ((bisectIter p a b (i + s)).1 - (bisectIter p a b (j + s)).1).abs ≤
            twoPowInv i + twoPowInv j := by
        intro i j hij
        have hnest := bisectIter_nested p hab_le (show i + s ≤ j + s by omega)
        have hinv_j := bisectIter_inv p hab_le ha hb (j + s)
        have hle_diff : (bisectIter p a b (j + s)).1 - (bisectIter p a b (i + s)).1 ≤
            (b - a) * twoPowInv (i + s) := by
          have hw := bisectIter_width p a b (i + s)
          grind
        have hbd : (b - a) * twoPowInv (i + s) ≤ twoPowInv i := by
          have h1 := Rat.mul_le_mul_of_nonneg_right hs (twoPowInv_nonneg_loc (i + s))
          rwa [twoPowInv_mul_pow_loc] at h1
        have habs : ((bisectIter p a b (i + s)).1 - (bisectIter p a b (j + s)).1).abs =
            (bisectIter p a b (j + s)).1 - (bisectIter p a b (i + s)).1 := by
          rw [Rat.abs_sub_comm, Rat.abs_of_nonneg (by grind)]
        have hj0 := twoPowInv_nonneg_loc j
        rw [habs]; grind
      cases Nat.le_total m n with
      | inl h => exact hpair m n h
      | inr h => rw [Rat.abs_sub_comm, Rat.add_comm]; exact hpair n m h
  }
  let r : CReal := Quotient.mk RegSeq.setoid seq
  have hbounds : ∀ k : Nat,
      CReal.ofRat (bisectIter p a b k).1 ≤ r ∧ r ≤ CReal.ofRat (bisectIter p a b k).2 := by
    intro k
    let lo := (bisectIter p a b k).1
    let hi := (bisectIter p a b k).2
    have hinvk := bisectIter_inv p hab_le ha hb k
    let bk : RatBall := ⟨(lo + hi) / 2, (hi - lo) / 2, by grind⟩
    have hball : CReal.inBall r bk := by
      apply CReal.inBall_of_approx seq bk
      intro n
      dsimp only [bk, seq]
      have hnn := twoPowInv_nonneg_loc n
      cases Nat.le_total k (n + s) with
      | inl hle =>
        have hnest := bisectIter_nested p hab_le hle
        have hinvn := bisectIter_inv p hab_le ha hb (n + s)
        have h1 : lo ≤ (bisectIter p a b (n + s)).1 := hnest.1
        have h2 : (bisectIter p a b (n + s)).1 ≤ hi := Rat.le_trans hinvn.1 hnest.2
        rw [rat_abs_le_iff_loc]; grind
      | inr hle =>
        have hnest := bisectIter_nested p hab_le hle
        have hinvn := bisectIter_inv p hab_le ha hb (n + s)
        have hw := bisectIter_width p a b (n + s)
        have hbd : (b - a) * twoPowInv (n + s) ≤ twoPowInv n := by
          have := Rat.mul_le_mul_of_nonneg_right hs (twoPowInv_nonneg_loc (n + s))
          rwa [twoPowInv_mul_pow_loc] at this
        rw [rat_abs_le_iff_loc]; grind
    have hlo_eq : bk.mid - bk.rad = lo := by dsimp [bk]; grind
    have hhi_eq : bk.mid + bk.rad = hi := by dsimp [bk]; grind
    have hb1 := hball.1; rw [hlo_eq] at hb1
    have hb2 := hball.2; rw [hhi_eq] at hb2
    exact ⟨hb1, hb2⟩
  have hlo_le : ∀ k : Nat, CReal.ofRat (bisectIter p a b k).1 ≤ r := fun k => (hbounds k).1
  have hle_hi : ∀ k : Nat, r ≤ CReal.ofRat (bisectIter p a b k).2 := fun k => (hbounds k).2
  have hra : CReal.ofRat a ≤ r := hlo_le 0
  have hrb : r ≤ CReal.ofRat b := hle_hi 0
  refine ⟨r, hra, hrb, ?_⟩
  let M : Rat := max a.abs b.abs
  have hM : 0 ≤ M := by have := Rat.abs_nonneg (x := a); grind
  have hM_in : ∀ q : Rat, a ≤ q → q ≤ b →
      CReal.ofRat (-M) ≤ CReal.ofRat q ∧ CReal.ofRat q ≤ CReal.ofRat M := by
    intro q hqa hqb
    have ha' := rat_abs_le_iff_loc.mp (Rat.le_refl (a := a.abs))
    have hb' := rat_abs_le_iff_loc.mp (Rat.le_refl (a := b.abs))
    exact ⟨(CReal.ofRat_le_iff _ _).mpr (by grind), (CReal.ofRat_le_iff _ _).mpr (by grind)⟩
  have hrM : CReal.ofRat (-M) ≤ r ∧ r ≤ CReal.ofRat M :=
    ⟨CReal.le_trans (hM_in a Rat.le_refl hab_le).1 hra,
     CReal.le_trans hrb (hM_in b hab_le Rat.le_refl).2⟩
  let L := qPolyLip p M * (b - a)
  have hL : 0 ≤ L := Rat.mul_nonneg (qPolyLip_nonneg p hM) (by grind)
  have hle0 : evalQPolyReal p r ≤ 0 := by
    apply CReal.le_of_forall_add_twoPowInv hL
    intro n
    let iv := bisectIter p a b n
    have hnest := bisectIter_nested p hab_le (Nat.zero_le n)
    have hinv := bisectIter_inv p hab_le ha hb n
    have hloM := hM_in iv.1 hnest.1 (Rat.le_trans hinv.1 hnest.2)
    let δ := (b - a) * twoPowInv n
    have hδ : 0 ≤ δ := Rat.mul_nonneg (by grind) (twoPowInv_nonneg_loc n)
    have hd : CReal.ofRat (-δ) ≤ r - CReal.ofRat iv.1 ∧ r - CReal.ofRat iv.1 ≤ CReal.ofRat δ := by
      have h1 : 0 ≤ r - CReal.ofRat iv.1 := CReal.sub_nonneg_iff.mpr (hlo_le n)
      have h2 : r - CReal.ofRat iv.1 ≤ CReal.ofRat iv.2 - CReal.ofRat iv.1 := by
        rw [CReal.sub_eq_add_neg, CReal.sub_eq_add_neg]
        exact CReal.add_le_add_right (-CReal.ofRat iv.1) (hle_hi n)
      rw [← CReal.ofRat_sub, bisectIter_width] at h2
      exact ⟨CReal.le_trans ((CReal.ofRat_le_iff (-δ) 0).mpr (by grind)) h1, h2⟩
    have hlip := (evalQPolyReal_lipschitz p hM hδ hrM hloM hd).2
    have h_ev : evalQPolyReal p (CReal.ofRat iv.1) ≤ 0 := by
      rw [evalQPolyReal_ofRat]; exact (CReal.ofRat_le_iff _ 0).mpr hinv.2.1
    have hadd := CReal.add_le_add_right (evalQPolyReal p (CReal.ofRat iv.1)) hlip
    rw [CReal.sub_eq_add_neg, CReal.add_assoc, CReal.neg_add_cancel, CReal.add_zero] at hadd
    have hmul_eq : qPolyLip p M * δ = L * twoPowInv n := by dsimp [L, δ]; grind
    rw [hmul_eq] at hadd
    have hstep := CReal.add_le_add_left (CReal.ofRat (L * twoPowInv n)) h_ev
    rw [CReal.add_zero] at hstep
    rw [CReal.zero_add]
    exact CReal.le_trans hadd hstep
  have hge0 : 0 ≤ evalQPolyReal p r := by
    apply CReal.le_of_forall_add_twoPowInv hL
    intro n
    let iv := bisectIter p a b n
    have hnest := bisectIter_nested p hab_le (Nat.zero_le n)
    have hinv := bisectIter_inv p hab_le ha hb n
    have hhiM := hM_in iv.2 (Rat.le_trans hnest.1 hinv.1) hnest.2
    let δ := (b - a) * twoPowInv n
    have hδ : 0 ≤ δ := Rat.mul_nonneg (by grind) (twoPowInv_nonneg_loc n)
    have hd : CReal.ofRat (-δ) ≤ CReal.ofRat iv.2 - r ∧ CReal.ofRat iv.2 - r ≤ CReal.ofRat δ := by
      have h1 : 0 ≤ CReal.ofRat iv.2 - r := CReal.sub_nonneg_iff.mpr (hle_hi n)
      have h2 : CReal.ofRat iv.2 - r ≤ CReal.ofRat iv.2 - CReal.ofRat iv.1 := by
        rw [CReal.sub_eq_add_neg, CReal.sub_eq_add_neg]
        exact CReal.add_le_add_left _ (CReal.neg_le_neg (hlo_le n))
      rw [← CReal.ofRat_sub, bisectIter_width] at h2
      exact ⟨CReal.le_trans ((CReal.ofRat_le_iff (-δ) 0).mpr (by grind)) h1, h2⟩
    have hlip := (evalQPolyReal_lipschitz p hM hδ hhiM hrM hd).2
    have h_ev : 0 ≤ evalQPolyReal p (CReal.ofRat iv.2) := by
      rw [evalQPolyReal_ofRat]; exact (CReal.ofRat_le_iff 0 _).mpr hinv.2.2
    have hmul_eq : qPolyLip p M * δ = L * twoPowInv n := by dsimp [L, δ]; grind
    rw [hmul_eq] at hlip
    have hadd := CReal.add_le_add_right (evalQPolyReal p r) hlip
    rw [CReal.sub_eq_add_neg, CReal.add_assoc, CReal.neg_add_cancel, CReal.add_zero] at hadd
    rw [CReal.add_comm (evalQPolyReal p r)]
    exact CReal.le_trans h_ev hadd
  exact CReal.le_antisymm hle0 hge0

/-- Symmetric IVT for sign change `+` to `-` on `[a, b]`. -/
public theorem poly_ivt_exists_root_rev (p : FmpqPoly) {a b : Rat} (hab : a < b)
    (ha : 0 ≤ evalQPoly p a) (hb : evalQPoly p b ≤ 0) :
    ∃ r : CReal, CReal.ofRat a ≤ r ∧ r ≤ CReal.ofRat b ∧ evalQPolyReal p r = 0 := by
  have ha' : evalQPoly (qPolyNeg p) a ≤ 0 := by
    have := evalQPolyReal_neg p (CReal.ofRat a)
    rw [evalQPolyReal_ofRat, evalQPolyReal_ofRat, ← CReal.ofRat_neg] at this
    rw [CReal.ofRat_inj.mp this]; grind
  have hb' : 0 ≤ evalQPoly (qPolyNeg p) b := by
    have := evalQPolyReal_neg p (CReal.ofRat b)
    rw [evalQPolyReal_ofRat, evalQPolyReal_ofRat, ← CReal.ofRat_neg] at this
    rw [CReal.ofRat_inj.mp this]; grind
  obtain ⟨r, hra, hrb, hroot⟩ := poly_ivt_exists_root (qPolyNeg p) hab ha' hb'
  rw [evalQPolyReal_neg] at hroot
  have hz : evalQPolyReal p r = 0 := by
    have := congrArg (- ·) hroot; rwa [CReal.neg_neg, CReal.neg_zero] at this
  exact ⟨r, hra, hrb, hz⟩

/-! ## 5. Synthetic Division, Factor Theorem, Complete Factorization, & Vieta Theorem -/

@[expose] public section

/-- Synthetic division (Ruffini's rule) of `p : List CReal` by `(x - r)`:
returns `(q, p(r))` such that `p(x) = (x - r) * q(x) + p(r)`. -/
def ruffiniReal : List CReal → CReal → List CReal × CReal
  | [], _ => ([], 0)
  | [c], _ => ([], c)
  | c :: cs, r =>
    let res := ruffiniReal cs r
    (res.2 :: res.1, c + r * res.2)

/-- Synthetic division of `p : List CComplex` by `(z - r)`. -/
def ruffiniComplex : List CComplex → CComplex → List CComplex × CComplex
  | [], _ => ([], CComplex.zero)
  | [c], _ => ([], c)
  | c :: cs, r =>
    let res := ruffiniComplex cs r
    (res.2 :: res.1, CComplex.cAdd c (CComplex.cMul r res.2))

/-- Monic linear product `∏_{r ∈ rs} (x - r)` over `CReal`. -/
def linearProdReal : List CReal → CReal → CReal
  | [], _ => 1
  | r :: rs, x => (x - r) * linearProdReal rs x

/-- Real polynomial addition (preserving `max` length). -/
def realPolyAdd : List CReal → List CReal → List CReal
  | [], bs => bs
  | as, [] => as
  | a :: as, b :: bs => (a + b) :: realPolyAdd as bs

/-- Multiply `p : List CReal` by `(x - r)` (increases length by `1`). -/
def polyMulLinearReal (p : List CReal) (r : CReal) : List CReal :=
  realPolyAdd (p.map fun c => -r * c) (0 :: p)

/-- Coefficient list of `∏_{r ∈ rs} (x - r)` (`length = rs.length + 1`, monic). -/
def linearProdPolyReal : List CReal → List CReal
  | [] => [1]
  | r :: rs => polyMulLinearReal (linearProdPolyReal rs) r

/-- `k`-th elementary symmetric polynomial `e_k(r_1, ..., r_n)` over `CReal`. -/
def elemSymReal : Nat → List CReal → CReal
  | 0, _ => 1
  | _ + 1, [] => 0
  | k + 1, r :: rs => r * elemSymReal k rs + elemSymReal (k + 1) rs

/-- Sum of a list of `CReal` values (`e_1`). -/
def listSumReal : List CReal → CReal
  | [] => 0
  | r :: rs => r + listSumReal rs

/-- Product of a list of `CReal` values (`e_n`). -/
def listProdReal : List CReal → CReal
  | [] => 1
  | r :: rs => r * listProdReal rs

/-- All `0/1` exponent vectors of length `n` with Hamming weight `k` (lex-descending). -/
def elemSymExps : Nat → Nat → List MpolyExp
  | n, 0 => [List.replicate n 0]
  | 0, _ + 1 => []
  | n + 1, k + 1 =>
    (elemSymExps n k).map (1 :: ·) ++ (elemSymExps n (k + 1)).map (0 :: ·)

/-- Elementary symmetric polynomial `e_k(x_0, ..., x_{n-1}) ∈ Z[x_0, ..., x_{n-1}]`. -/
def elemSymMpoly (n k : Nat) : FmpzMpoly :=
  ⟨n, (elemSymExps n k).map fun e => ⟨1, e⟩⟩

/-- Cleared-denominator Vieta ideal polynomial
`den * e_k(x_0, ..., x_{n-1}) - (-1)^k * c ∈ Z[x_0, ..., x_{n-1}]`
matching Calcium's `CA_OPT_VIETA_LIMIT` relation `e_k(r_1, ..., r_n) = (-1)^k * (c / den)`. -/
def vietaIdealPoly (n k : Nat) (c den : Int) : FmpzMpoly :=
  let scaled : FmpzMpoly := ⟨n, (elemSymExps n k).map fun e => ⟨den, e⟩⟩
  let rhs : FmpzMpoly := ⟨n, [⟨polyIntPow (-1) k * c, List.replicate n 0⟩]⟩
  mpolySub scaled rhs

end

public section

theorem ruffiniReal_rem (p : List CReal) (r : CReal) :
    (ruffiniReal p r).2 = evalRealPoly p r := by
  induction p with
  | nil => rfl
  | cons c cs ih =>
    cases cs with
    | nil => simp [ruffiniReal, evalRealPoly, CReal.mul_zero, CReal.add_zero]
    | cons d ds =>
      change c + r * (ruffiniReal (d :: ds) r).2 = c + r * evalRealPoly (d :: ds) r
      rw [ih]

theorem ruffiniReal_eval (p : List CReal) (r x : CReal) :
    evalRealPoly p x = (x - r) * evalRealPoly (ruffiniReal p r).1 x + (ruffiniReal p r).2 := by
  induction p with
  | nil => simp [ruffiniReal, evalRealPoly, CReal.mul_zero, CReal.add_zero]
  | cons c cs ih =>
    cases cs with
    | nil => simp [ruffiniReal, evalRealPoly, CReal.mul_zero, CReal.add_zero, CReal.zero_add]
    | cons d ds =>
      change c + x * evalRealPoly (d :: ds) x =
        (x - r) * ((ruffiniReal (d :: ds) r).2 + x * evalRealPoly (ruffiniReal (d :: ds) r).1 x) +
        (c + r * (ruffiniReal (d :: ds) r).2)
      rw [ih]
      generalize evalRealPoly (ruffiniReal (d :: ds) r).1 x = qx
      generalize (ruffiniReal (d :: ds) r).2 = rem
      have hcomm : (x - r) * (x * qx) = x * ((x - r) * qx) := by
        rw [← CReal.mul_assoc, CReal.mul_comm (x - r) x, CReal.mul_assoc]
      rw [CReal.mul_add, CReal.mul_add, hcomm, CReal.sub_mul x r rem,
        CReal.sub_eq_add_neg (x * rem)]
      calc
        c + (x * ((x - r) * qx) + x * rem)
          = c + (x * rem + x * ((x - r) * qx)) := by rw [CReal.add_comm (x * rem)]
        _ = c + (((x * rem + -(r * rem)) + r * rem) + x * ((x - r) * qx)) := by
            rw [CReal.add_assoc (x * rem), CReal.neg_add_cancel, CReal.add_zero]
        _ = ((x * rem + -(r * rem)) + x * ((x - r) * qx)) + (c + r * rem) := by
            rw [CReal.add_assoc (x * rem + -(r * rem)),
              CReal.add_comm (r * rem) (x * ((x - r) * qx)),
              ← CReal.add_assoc (x * rem + -(r * rem)),
              CReal.add_comm c, CReal.add_assoc _ (r * rem), CReal.add_comm (r * rem) c]

theorem ruffiniReal_length {p : List CReal} (hp : p ≠ []) (r : CReal) :
    (ruffiniReal p r).1.length + 1 = p.length := by
  induction p with
  | nil => exact absurd rfl hp
  | cons c cs ih =>
    cases cs with
    | nil => rfl
    | cons d ds =>
      have h := ih (by simp)
      change ((ruffiniReal (d :: ds) r).2 :: (ruffiniReal (d :: ds) r).1).length + 1 =
        (c :: d :: ds).length
      simp only [List.length_cons] at h ⊢
      omega

theorem ruffiniReal_lead {p : List CReal} (hp : 2 ≤ p.length) (r : CReal) :
    polyLastD (ruffiniReal p r).1 0 = polyLastD p 0 := by
  induction p with
  | nil => simp at hp
  | cons c cs ih =>
    cases cs with
    | nil => simp at hp
    | cons d ds =>
      cases ds with
      | nil => simp [ruffiniReal, polyLastD]
      | cons e es =>
        have hlen : 2 ≤ (d :: e :: es).length := by simp
        have hqne : (ruffiniReal (d :: e :: es) r).1 ≠ [] := by
          intro h0
          have := ruffiniReal_length (p := d :: e :: es) (by simp) r
          rw [h0] at this; simp at this
        have hstep : polyLastD ((ruffiniReal (d :: e :: es) r).2 ::
            (ruffiniReal (d :: e :: es) r).1) 0 =
            polyLastD (ruffiniReal (d :: e :: es) r).1 0 := by
          cases hq : (ruffiniReal (d :: e :: es) r).1 with
          | nil => exact absurd hq hqne
          | cons _ _ => rfl
        change polyLastD ((ruffiniReal (d :: e :: es) r).2 ::
          (ruffiniReal (d :: e :: es) r).1) 0 = polyLastD (c :: d :: e :: es) 0
        rw [hstep, ih hlen]; rfl

theorem ruffiniComplex_eval (p : List CComplex) (r z : CComplex) :
    evalComplexPoly p z =
      CComplex.cAdd (CComplex.cMul (CComplex.cSub z r) (evalComplexPoly (ruffiniComplex p r).1 z))
        (ruffiniComplex p r).2 := by
  induction p with
  | nil => simp [ruffiniComplex, evalComplexPoly, CComplex.cMul_zero, CComplex.cAdd_zero]
  | cons c cs ih =>
    cases cs with
    | nil =>
      simp [ruffiniComplex, evalComplexPoly, CComplex.cMul_zero, CComplex.cAdd_zero,
        CComplex.zero_cAdd]
    | cons d ds =>
      change CComplex.cAdd c (CComplex.cMul z (evalComplexPoly (d :: ds) z)) =
        CComplex.cAdd
          (CComplex.cMul (CComplex.cSub z r)
            (CComplex.cAdd (ruffiniComplex (d :: ds) r).2
              (CComplex.cMul z (evalComplexPoly (ruffiniComplex (d :: ds) r).1 z))))
          (CComplex.cAdd c (CComplex.cMul r (ruffiniComplex (d :: ds) r).2))
      rw [ih]
      generalize evalComplexPoly (ruffiniComplex (d :: ds) r).1 z = qz
      generalize (ruffiniComplex (d :: ds) r).2 = rem
      have hcomm : CComplex.cMul (CComplex.cSub z r) (CComplex.cMul z qz) =
          CComplex.cMul z (CComplex.cMul (CComplex.cSub z r) qz) := by
        rw [← CComplex.cMul_assoc, CComplex.cMul_comm (CComplex.cSub z r) z, CComplex.cMul_assoc]
      rw [CComplex.cMul_cAdd, CComplex.cMul_cAdd, hcomm, CComplex.cSub_cMul z r rem,
        CComplex.cSub_eq_cAdd_cNeg (CComplex.cMul z rem)]
      calc
        CComplex.cAdd c (CComplex.cAdd (CComplex.cMul z (CComplex.cMul (CComplex.cSub z r) qz))
            (CComplex.cMul z rem))
          = CComplex.cAdd c (CComplex.cAdd (CComplex.cMul z rem)
              (CComplex.cMul z (CComplex.cMul (CComplex.cSub z r) qz))) := by
            rw [CComplex.cAdd_comm (CComplex.cMul z rem)]
        _ = CComplex.cAdd c (CComplex.cAdd
              (CComplex.cAdd (CComplex.cAdd (CComplex.cMul z rem)
                (CComplex.cNeg (CComplex.cMul r rem))) (CComplex.cMul r rem))
              (CComplex.cMul z (CComplex.cMul (CComplex.cSub z r) qz))) := by
            rw [CComplex.cAdd_assoc (CComplex.cMul z rem),
              CComplex.cAdd_comm (CComplex.cNeg (CComplex.cMul r rem)),
              CComplex.cAdd_cNeg, CComplex.cAdd_zero]
        _ = CComplex.cAdd
              (CComplex.cAdd (CComplex.cAdd (CComplex.cMul z rem)
                (CComplex.cNeg (CComplex.cMul r rem)))
                (CComplex.cMul z (CComplex.cMul (CComplex.cSub z r) qz)))
              (CComplex.cAdd c (CComplex.cMul r rem)) := by
            rw [CComplex.cAdd_assoc (CComplex.cAdd (CComplex.cMul z rem) _),
              CComplex.cAdd_comm (CComplex.cMul r rem)
                (CComplex.cMul z (CComplex.cMul (CComplex.cSub z r) qz)),
              ← CComplex.cAdd_assoc (CComplex.cAdd (CComplex.cMul z rem) _),
              CComplex.cAdd_comm c, CComplex.cAdd_assoc _ (CComplex.cMul r rem),
              CComplex.cAdd_comm (CComplex.cMul r rem) c]

theorem ruffiniComplex_rem (p : List CComplex) (r : CComplex) :
    (ruffiniComplex p r).2 = evalComplexPoly p r := by
  induction p with
  | nil => rfl
  | cons c cs ih =>
    cases cs with
    | nil => simp [ruffiniComplex, evalComplexPoly, CComplex.cMul_zero, CComplex.cAdd_zero]
    | cons d ds =>
      change CComplex.cAdd c (CComplex.cMul r (ruffiniComplex (d :: ds) r).2) =
        CComplex.cAdd c (CComplex.cMul r (evalComplexPoly (d :: ds) r))
      rw [ih]

/-- Factor Theorem over `CReal`: if `p(r) = 0`, then `p(x) = (x - r) * q(x)` with
`q.length + 1 = p.length`. -/
theorem evalRealPoly_factor_of_root {p : List CReal} {r : CReal} (hp : p ≠ [])
    (hroot : evalRealPoly p r = 0) :
    ∃ q : List CReal, q.length + 1 = p.length ∧
      (2 ≤ p.length → polyLastD q 0 = polyLastD p 0) ∧
      ∀ x : CReal, evalRealPoly p x = (x - r) * evalRealPoly q x := by
  refine ⟨(ruffiniReal p r).1, ruffiniReal_length hp r, fun h => ruffiniReal_lead h r, fun x => ?_⟩
  have h := ruffiniReal_eval p r x
  rw [ruffiniReal_rem, hroot, CReal.add_zero] at h
  exact h

/-- Factor Theorem over `CComplex`. -/
theorem evalComplexPoly_factor_of_root {p : List CComplex} {r : CComplex}
    (hroot : evalComplexPoly p r = CComplex.zero) :
    ∃ q : List CComplex, ∀ z : CComplex,
      evalComplexPoly p z = CComplex.cMul (CComplex.cSub z r) (evalComplexPoly q z) := by
  refine ⟨(ruffiniComplex p r).1, fun z => ?_⟩
  have h := ruffiniComplex_eval p r z
  rw [ruffiniComplex_rem, hroot, CComplex.cAdd_zero] at h
  exact h

/-- Helper linking `foldl (· * ·) 1` on `rs.map (x - ·)` to `linearProdReal rs x`. -/
theorem foldl_linearProdReal (rs : List CReal) (x : CReal) :
    (rs.map fun r => x - r).foldl (· * ·) 1 = linearProdReal rs x := by
  suffices h : ∀ (init : CReal) (xs : List CReal),
      (xs.map fun r => x - r).foldl (· * ·) init = init * linearProdReal xs x by
    simpa [CReal.one_mul] using h 1 rs
  intro init xs
  induction xs generalizing init with
  | nil => simp [linearProdReal, CReal.mul_one]
  | cons r rs ih =>
    simp only [List.map_cons, List.foldl_cons, linearProdReal]
    rw [ih, CReal.mul_assoc]

/-- Pairwise distinctness of a list `xs`. -/
@[expose] def PairwiseNe {α : Type} : List α → Prop
  | [] => True
  | x :: xs => (∀ y ∈ xs, x ≠ y) ∧ PairwiseNe xs

private theorem pairwiseNe_of_idx {α : Type} {xs : List α}
    (h : ∀ i j : Nat, (hi : i < xs.length) → (hj : j < xs.length) → i < j → xs[i] ≠ xs[j]) :
    PairwiseNe xs := by
  induction xs with
  | nil => trivial
  | cons x xs ih =>
    refine ⟨?_, ih fun i j hi hj hij =>
      h (i + 1) (j + 1) (by simp; omega) (by simp; omega) (by omega)⟩
    intro y hy
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hy
    exact h 0 (j + 1) (by simp) (by simp; omega) (by omega)

/-- Degree-`n` Complete Factorization Theorem over `CReal` (general `List CReal`). -/
theorem evalRealPoly_eq_linearProd (p : List CReal) (rs : List CReal)
    (hnd : PairwiseNe rs) (hlen : rs.length + 1 = p.length) (hmonic : polyLastD p 0 = 1)
    (hroots : ∀ r ∈ rs, evalRealPoly p r = 0) :
    ∀ x : CReal, evalRealPoly p x = linearProdReal rs x := by
  induction rs generalizing p with
  | nil =>
    cases p with
    | nil => simp at hlen
    | cons c cs =>
      cases cs with
      | nil =>
        simp only [polyLastD] at hmonic; subst hmonic
        intro x; simp [evalRealPoly, linearProdReal, CReal.mul_zero, CReal.add_zero]
      | cons _ _ => simp at hlen
  | cons r rs ih =>
    have hpne : p ≠ [] := by intro h0; subst h0; simp at hlen
    have hp2 : 2 ≤ p.length := by simp at hlen; omega
    obtain ⟨q, hqlen, hqlead, hqeval⟩ :=
      evalRealPoly_factor_of_root hpne (hroots r (by simp))
    have hq_roots : ∀ r' ∈ rs, evalRealPoly q r' = 0 := by
      intro r' hr'
      have h0 := hroots r' (by simp [hr'])
      rw [hqeval r'] at h0
      cases CReal.mul_eq_zero_iff.mp h0 with
      | inl hsub => exact absurd (CReal.sub_eq_zero_iff.mp hsub).symm (hnd.1 r' hr')
      | inr hq0 => exact hq0
    have hq_eq := ih q hnd.2 (by simp at hlen; omega) (by rw [hqlead hp2, hmonic]) hq_roots
    intro x; rw [hqeval x, hq_eq x]; rfl

/-- Degree-`n` Complete Factorization Theorem for monic `p : FmpqPoly` with `n` distinct roots. -/
theorem evalQPolyReal_eq_linearProd (p : FmpqPoly) (rs : List CReal)
    (hnd : ∀ i j : Nat, (hi : i < rs.length) → (hj : j < rs.length) → i < j → rs[i] ≠ rs[j])
    (hlen : p.length = rs.length + 1) (hlead : polyLastD p 0 = 1)
    (hroots : ∀ r ∈ rs, evalQPolyReal p r = 0) :
    ∀ x : CReal, evalQPolyReal p x = (rs.map fun r => x - r).foldl (· * ·) 1 := by
  have hlast : polyLastD (p.map CReal.ofRat) 0 = 1 := by
    have : ∀ (xs : FmpqPoly), xs ≠ [] →
        polyLastD (xs.map CReal.ofRat) 0 = CReal.ofRat (polyLastD xs 0) := by
      intro xs
      induction xs with
      | nil => intro h; exact absurd rfl h
      | cons a as ih =>
        cases as with
        | nil => intro _; rfl
        | cons b bs => intro _; exact ih (by simp)
    rw [this p (by intro h0; subst h0; simp at hlen), hlead]; rfl
  intro x
  rw [foldl_linearProdReal]
  exact evalRealPoly_eq_linearProd (p.map CReal.ofRat) rs (pairwiseNe_of_idx hnd)
    (by simp [hlen]) hlast hroots x

private theorem pairwiseNe_natRange (n : Nat) :
    PairwiseNe (polyMapRange n fun k => CReal.ofRat ((k + 1 : Nat) : Rat)) := by
  apply pairwiseNe_of_idx
  intro i j hi hj hij
  have hlen : (polyMapRange n fun k => CReal.ofRat ((k + 1 : Nat) : Rat)).length = n := by
    have haux : ∀ (s m : Nat) (f : Nat → CReal), (polyMapRangeAux f s m).length = m := by
      intro s m f
      induction m generalizing s with
      | zero => rfl
      | succ k ih => simp [polyMapRangeAux, ih]
    exact haux 0 n _
  have hget : ∀ (s m idx : Nat) (f : Nat → CReal) (h : idx < (polyMapRangeAux f s m).length),
      (polyMapRangeAux f s m)[idx] = f (s + idx) := by
    intro s m
    induction m generalizing s with
    | zero => intro idx _ h; simp [polyMapRangeAux] at h
    | succ k ih =>
      intro idx f h
      cases idx with
      | zero => simp [polyMapRangeAux]
      | succ j' =>
        simp only [polyMapRangeAux, List.getElem_cons_succ]
        rw [ih (s + 1) j' f (by simp [polyMapRangeAux] at h; exact h)]
        congr 1; omega
  change (polyMapRangeAux (fun k => CReal.ofRat ((k + 1 : Nat) : Rat)) 0 n)[i] ≠
    (polyMapRangeAux (fun k => CReal.ofRat ((k + 1 : Nat) : Rat)) 0 n)[j]
  rw [hget 0 n i _ hi, hget 0 n j _ hj]
  intro heq
  have hrat := CReal.ofRat_inj.mp heq
  have hnat := Rat.natCast_inj.mp hrat
  omega

private theorem mem_polyMapRange {α : Type} (n : Nat) (f : Nat → α) {y : α}
    (hy : y ∈ polyMapRange n f) : ∃ k : Nat, k < n ∧ y = f k := by
  have haux : ∀ (s m : Nat) (y : α), y ∈ polyMapRangeAux f s m →
      ∃ k : Nat, s ≤ k ∧ k < s + m ∧ y = f k := by
    intro s m
    induction m generalizing s with
    | zero => intro _ h; simp [polyMapRangeAux] at h
    | succ j ih =>
      intro y hy
      simp only [polyMapRangeAux, List.mem_cons] at hy
      cases hy with
      | inl h => exact ⟨s, Nat.le_refl _, by omega, h⟩
      | inr h =>
        obtain ⟨k, h1, h2, h3⟩ := ih (s + 1) y h
        exact ⟨k, by omega, by omega, h3⟩
  obtain ⟨k, _, h2, h3⟩ := haux 0 n y hy
  exact ⟨k, by omega, h3⟩

private theorem polyMapRange_length {α : Type} (n : Nat) (f : Nat → α) :
    (polyMapRange n f).length = n := by
  have haux : ∀ (s m : Nat), (polyMapRangeAux f s m).length = m := by
    intro s m
    induction m generalizing s with
    | zero => rfl
    | succ k ih => simp [polyMapRangeAux, ih]
  exact haux 0 n

private theorem evalRealPoly_eq_zero_of_all_zero {p : List CReal}
    (h : ∀ c ∈ p, c = 0) (x : CReal) : evalRealPoly p x = 0 := by
  induction p with
  | nil => rfl
  | cons a as ih =>
    simp only [evalRealPoly, h a (by simp), ih (fun c hc => h c (by simp [hc])),
      CReal.mul_zero, CReal.add_zero]

/-- Root-count bound: if `p : List CReal` vanishes at `rs.length ≥ p.length` pairwise distinct
points, then every coefficient of `p` is `0`. -/
theorem evalRealPoly_eq_zero_of_too_many_roots (p : List CReal) (rs : List CReal)
    (hnd : PairwiseNe rs) (hlen : p.length ≤ rs.length)
    (hroots : ∀ r ∈ rs, evalRealPoly p r = 0) :
    ∀ c ∈ p, c = 0 := by
  suffices hmain : ∀ (n : Nat) (p rs : List CReal), p.length ≤ n → PairwiseNe rs →
      p.length ≤ rs.length → (∀ r ∈ rs, evalRealPoly p r = 0) → ∀ c ∈ p, c = 0 from
    hmain p.length p rs (Nat.le_refl _) hnd hlen hroots
  intro n
  induction n with
  | zero =>
    intro p _ hpn _ _ _ c hc
    cases p with
    | nil => simp at hc
    | cons _ _ => simp at hpn
  | succ k ih =>
    intro p rs hpn hnd hlen hroots
    cases p with
    | nil => intro _ hc; simp at hc
    | cons a as =>
      cases rs with
      | nil => simp at hlen
      | cons r rs' =>
        obtain ⟨q, hqlen, _, hqeval⟩ :=
          evalRealPoly_factor_of_root (p := a :: as) (by simp) (hroots r (by simp))
        have hq_roots : ∀ r' ∈ rs', evalRealPoly q r' = 0 := by
          intro r' hr'
          have h0 := hroots r' (by simp [hr'])
          rw [hqeval r'] at h0
          cases CReal.mul_eq_zero_iff.mp h0 with
          | inl hsub => exact absurd (CReal.sub_eq_zero_iff.mp hsub).symm (hnd.1 r' hr')
          | inr hq0 => exact hq0
        have hq0 : ∀ c ∈ q, c = 0 :=
          ih q rs' (by simp at hpn hqlen; omega) hnd.2 (by simp at hlen hqlen; omega) hq_roots
        have hpeval0 : ∀ x : CReal, evalRealPoly (a :: as) x = 0 := fun x => by
          rw [hqeval x, evalRealPoly_eq_zero_of_all_zero hq0 x, CReal.mul_zero]
        have ha0 : a = 0 := by
          have := hpeval0 0
          simp [evalRealPoly, CReal.zero_mul, CReal.add_zero] at this
          exact this
        let pts := polyMapRange as.length fun j => CReal.ofRat ((j + 1 : Nat) : Rat)
        have has_roots : ∀ y ∈ pts, evalRealPoly as y = 0 := by
          intro y hy
          obtain ⟨j, _, rfl⟩ := mem_polyMapRange as.length _ hy
          have h := hpeval0 (CReal.ofRat ((j + 1 : Nat) : Rat))
          simp only [evalRealPoly, ha0, CReal.zero_add] at h
          have hne : CReal.ofRat ((j + 1 : Nat) : Rat) ≠ 0 := fun h0 => by
            have := CReal.ofRat_inj.mp h0
            have hpos : (0 : Rat) < ((j + 1 : Nat) : Rat) := Rat.natCast_pos.mpr (Nat.succ_pos j)
            exact absurd this (Rat.ne_of_gt hpos)
          exact (CReal.mul_eq_zero_iff.mp h).resolve_left hne
        have has0 : ∀ c ∈ as, c = 0 :=
          ih as pts (by simp at hpn; omega) (pairwiseNe_natRange as.length)
            (by rw [polyMapRange_length]; exact Nat.le_refl _) has_roots
        intro c hc
        simp only [List.mem_cons] at hc
        cases hc with
        | inl hca => rw [hca, ha0]
        | inr hcas => exact has0 c hcas

private def realPolySub : List CReal → List CReal → List CReal
  | [], bs => bs.map (- ·)
  | as, [] => as
  | a :: as, b :: bs => (a - b) :: realPolySub as bs

private theorem realPolySub_length {a b : List CReal} (h : a.length = b.length) :
    (realPolySub a b).length = a.length := by
  induction a generalizing b with
  | nil => cases b with | nil => rfl | cons _ _ => simp at h
  | cons x xs ih =>
    cases b with
    | nil => simp at h
    | cons y ys =>
      simp only [List.length_cons, Nat.succ.injEq] at h
      simp only [realPolySub, List.length_cons, ih h]

private theorem evalRealPoly_sub (a b : List CReal) (x : CReal) :
    evalRealPoly (realPolySub a b) x = evalRealPoly a x - evalRealPoly b x := by
  induction a generalizing b with
  | nil =>
    simp only [realPolySub, evalRealPoly, CReal.zero_sub]
    induction b with
    | nil => simp [evalRealPoly, CReal.neg_zero]
    | cons y ys ihy =>
      simp only [List.map_cons, evalRealPoly, ihy, CReal.mul_neg, CReal.neg_add]
  | cons u us ih =>
    cases b with
    | nil => simp [realPolySub, evalRealPoly, CReal.sub_zero]
    | cons v vs =>
      simp only [realPolySub, evalRealPoly] at ih ⊢
      rw [ih vs, CReal.mul_sub]
      simp only [CReal.sub_eq_add_neg, CReal.neg_add]
      exact creal_add4_rearr _ _ _ _

/-- Two equal-length real polynomials with identical evaluations have identical coefficients. -/
theorem evalRealPoly_eq_iff_coeffs_eq {p q : List CReal} (hlen : p.length = q.length)
    (heval : ∀ x : CReal, evalRealPoly p x = evalRealPoly q x) : p = q := by
  let d := realPolySub p q
  have hdlen : d.length = p.length := realPolySub_length hlen
  let pts := polyMapRange d.length fun j => CReal.ofRat ((j + 1 : Nat) : Rat)
  have hd0 : ∀ c ∈ d, c = 0 :=
    evalRealPoly_eq_zero_of_too_many_roots d pts (pairwiseNe_natRange d.length)
      (by rw [polyMapRange_length]; exact Nat.le_refl _)
      (fun r _ => by rw [evalRealPoly_sub, heval r, CReal.sub_self])
  clear pts heval
  induction p generalizing q with
  | nil => cases q with | nil => rfl | cons _ _ => simp at hlen
  | cons a as ih =>
    cases q with
    | nil => simp at hlen
    | cons b bs =>
      simp only [List.length_cons, Nat.succ.injEq] at hlen
      have hab : a - b = 0 := hd0 (a - b) (by simp [d, realPolySub])
      have htail : ∀ c ∈ realPolySub as bs, c = 0 := fun c hc =>
        hd0 c (by simp [d, realPolySub, hc])
      rw [CReal.sub_eq_zero_iff.mp hab, ih hlen (realPolySub_length hlen) htail]

private theorem realPolyAdd_length (a b : List CReal) :
    (realPolyAdd a b).length = max a.length b.length := by
  induction a generalizing b with
  | nil => simp [realPolyAdd]
  | cons x xs ih =>
    cases b with
    | nil => simp [realPolyAdd]
    | cons y ys => simp [realPolyAdd, ih, Nat.succ_max_succ]

private theorem realPolyAdd_getD (a b : List CReal) (i : Nat) :
    (realPolyAdd a b).getD i 0 = a.getD i 0 + b.getD i 0 := by
  induction a generalizing b i with
  | nil => simp [realPolyAdd, CReal.zero_add]
  | cons x xs ih =>
    cases b with
    | nil => simp [realPolyAdd, CReal.add_zero]
    | cons y ys =>
      cases i with
      | zero => rfl
      | succ j => exact ih ys j

private theorem evalRealPoly_add (a b : List CReal) (x : CReal) :
    evalRealPoly (realPolyAdd a b) x = evalRealPoly a x + evalRealPoly b x := by
  induction a generalizing b with
  | nil => simp [realPolyAdd, evalRealPoly, CReal.zero_add]
  | cons u us ih =>
    cases b with
    | nil => simp [realPolyAdd, evalRealPoly, CReal.add_zero]
    | cons v vs =>
      simp only [realPolyAdd, evalRealPoly, ih vs, CReal.mul_add]
      exact creal_add4_rearr _ _ _ _

private theorem evalRealPoly_map_scale (c : CReal) (p : List CReal) (x : CReal) :
    evalRealPoly (p.map fun a => c * a) x = c * evalRealPoly p x := by
  induction p with
  | nil => simp [evalRealPoly, CReal.mul_zero]
  | cons a as ih =>
    simp only [List.map_cons, evalRealPoly]
    rw [ih, CReal.mul_add, ← CReal.mul_assoc, CReal.mul_comm x c, CReal.mul_assoc]

private theorem map_scale_getD (c : CReal) (p : List CReal) (i : Nat) :
    (p.map fun a => c * a).getD i 0 = c * p.getD i 0 := by
  induction p generalizing i with
  | nil => simp [CReal.mul_zero]
  | cons a as ih =>
    cases i with
    | zero => rfl
    | succ j => exact ih j

theorem linearProdPolyReal_length (rs : List CReal) :
    (linearProdPolyReal rs).length = rs.length + 1 := by
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    simp only [linearProdPolyReal, polyMulLinearReal, realPolyAdd_length, List.length_map,
      List.length_cons, ih]
    omega

theorem evalRealPoly_linearProdPolyReal (rs : List CReal) (x : CReal) :
    evalRealPoly (linearProdPolyReal rs) x = linearProdReal rs x := by
  induction rs with
  | nil => simp [linearProdPolyReal, evalRealPoly, linearProdReal, CReal.mul_zero, CReal.add_zero]
  | cons r rs ih =>
    simp only [linearProdPolyReal, polyMulLinearReal, linearProdReal]
    rw [evalRealPoly_add, evalRealPoly_map_scale]
    have hshift : evalRealPoly (0 :: linearProdPolyReal rs) x =
        x * evalRealPoly (linearProdPolyReal rs) x := by
      simp [evalRealPoly, CReal.zero_add]
    rw [hshift, ih, CReal.add_comm, CReal.neg_mul, ← CReal.sub_eq_add_neg, ← CReal.sub_mul]

private theorem elemSymReal_gt_length {k : Nat} {rs : List CReal} (h : rs.length < k) :
    elemSymReal k rs = 0 := by
  induction rs generalizing k with
  | nil =>
    cases k with
    | zero => simp at h
    | succ j => rfl
  | cons r rs ih =>
    cases k with
    | zero => simp at h
    | succ j =>
      simp only [List.length_cons] at h
      simp only [elemSymReal]
      rw [ih (k := j) (by omega), ih (k := j + 1) (by omega), CReal.mul_zero, CReal.add_zero]

private theorem list_getD_ge_length {α : Type} (xs : List α) (d : α) {i : Nat}
    (hi : xs.length ≤ i) : xs.getD i d = d := by
  induction xs generalizing i with
  | nil => rfl
  | cons x xs ih =>
    cases i with
    | zero => simp at hi
    | succ j => exact ih (by simp at hi; omega)

/-- Exact coefficient formula for `∏ (x - r_i)`: coefficient of `x^j` is
`(-1)^(n - j) * e_{n - j}(rs)`. -/
theorem linearProdPolyReal_getD (rs : List CReal) {j : Nat} (hj : j ≤ rs.length) :
    (linearProdPolyReal rs).getD j 0 =
      CReal.pow (-1) (rs.length - j) * elemSymReal (rs.length - j) rs := by
  induction rs generalizing j with
  | nil =>
    have hj0 : j = 0 := by simp at hj; omega
    subst hj0
    simp [linearProdPolyReal, CReal.pow, elemSymReal, CReal.one_mul]
  | cons r rs ih =>
    simp only [List.length_cons] at hj ⊢
    simp only [linearProdPolyReal, polyMulLinearReal, realPolyAdd_getD, map_scale_getD]
    cases j with
    | zero =>
      simp only [Nat.sub_zero, List.getD_cons_zero, CReal.add_zero]
      rw [ih (Nat.zero_le _), Nat.sub_zero]
      simp only [elemSymReal, elemSymReal_gt_length (show rs.length < rs.length + 1 by omega),
        CReal.add_zero, CReal.pow]
      rw [CReal.neg_mul, CReal.neg_mul, CReal.one_mul, CReal.neg_mul,
        ← CReal.mul_assoc, CReal.mul_comm r (CReal.pow (-1) rs.length), CReal.mul_assoc]
    | succ j' =>
      simp only [Nat.succ_sub_succ_eq_sub, List.getD_cons_succ]
      by_cases htop : j' = rs.length
      · subst htop
        have hhi : (linearProdPolyReal rs).getD (rs.length + 1) 0 = 0 :=
          list_getD_ge_length _ 0 (by rw [linearProdPolyReal_length]; exact Nat.le_refl _)
        rw [hhi, CReal.mul_zero, CReal.zero_add, ih (Nat.le_refl _), Nat.sub_self]
        simp [CReal.pow, elemSymReal, CReal.one_mul]
      · have hj'lt : j' < rs.length := by omega
        have hj'1 : j' + 1 ≤ rs.length := by omega
        rw [ih hj'1, ih (Nat.le_of_lt hj'lt)]
        have hsub : rs.length - j' = (rs.length - (j' + 1)) + 1 := by omega
        rw [hsub]
        simp only [elemSymReal, CReal.pow]
        rw [CReal.mul_add]
        congr 1
        rw [CReal.neg_mul, CReal.neg_mul, CReal.one_mul, CReal.neg_mul,
          ← CReal.mul_assoc, CReal.mul_comm r (CReal.pow (-1) _), CReal.mul_assoc]

private theorem negOne_pow_sq (k : Nat) : CReal.pow (-1) k * CReal.pow (-1) k = 1 := by
  induction k with
  | zero => simp [CReal.pow, CReal.one_mul]
  | succ j ih =>
    simp only [CReal.pow]
    calc
      ((-1 : CReal) * CReal.pow (-1) j) * ((-1 : CReal) * CReal.pow (-1) j)
        = ((-1 : CReal) * (-1 : CReal)) * (CReal.pow (-1) j * CReal.pow (-1) j) := by
          rw [CReal.mul_assoc, ← CReal.mul_assoc (CReal.pow (-1) j),
            CReal.mul_comm (CReal.pow (-1) j) (-1 : CReal), CReal.mul_assoc (-1 : CReal),
            ← CReal.mul_assoc]
      _ = 1 := by rw [CReal.neg_mul, CReal.mul_neg, CReal.neg_neg, CReal.one_mul, ih, CReal.one_mul]

/-- Full Vieta Theorem: for monic `p : FmpqPoly` of degree `n` with `n` pairwise distinct real
roots `rs`, the `k`-th elementary symmetric polynomial equals `(-1)^k * p[n - k]`. -/
theorem vieta_elemSym (p : FmpqPoly) (rs : List CReal)
    (hnd : ∀ i j : Nat, (hi : i < rs.length) → (hj : j < rs.length) → i < j → rs[i] ≠ rs[j])
    (hlen : p.length = rs.length + 1) (hlead : polyLastD p 0 = 1)
    (hroots : ∀ r ∈ rs, evalQPolyReal p r = 0)
    {k : Nat} (hk : k ≤ rs.length) :
    elemSymReal k rs = CReal.pow (-1) k * CReal.ofRat (p.getD (rs.length - k) 0) := by
  have hfac := evalQPolyReal_eq_linearProd p rs hnd hlen hlead hroots
  have hpeq : p.map CReal.ofRat = linearProdPolyReal rs := by
    apply evalRealPoly_eq_iff_coeffs_eq
    · rw [List.length_map, linearProdPolyReal_length, hlen]
    · intro x
      rw [evalRealPoly_linearProdPolyReal, ← foldl_linearProdReal]
      exact hfac x
  have hget : (p.map CReal.ofRat).getD (rs.length - k) 0 =
      (linearProdPolyReal rs).getD (rs.length - k) 0 :=
    congrArg (fun l => l.getD (rs.length - k) 0) hpeq
  have hmap_get : (p.map CReal.ofRat).getD (rs.length - k) 0 =
      CReal.ofRat (p.getD (rs.length - k) 0) := by
    clear hget hpeq hfac hlen hlead hroots hnd
    generalize rs.length - k = idx
    induction p generalizing idx with
    | nil => rfl
    | cons a as ih => cases idx with | zero => rfl | succ j => exact ih j
  rw [hmap_get, linearProdPolyReal_getD rs (Nat.sub_le _ _),
    show rs.length - (rs.length - k) = k by omega] at hget
  have hmul := congrArg (CReal.pow (-1) k * ·) hget.symm
  rw [← CReal.mul_assoc, negOne_pow_sq, CReal.one_mul] at hmul
  exact hmul

theorem elemSymReal_one (rs : List CReal) : elemSymReal 1 rs = listSumReal rs := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp [elemSymReal, listSumReal, CReal.mul_one, ih]

theorem elemSymReal_length (rs : List CReal) : elemSymReal rs.length rs = listProdReal rs := by
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    simp only [List.length_cons, elemSymReal, listProdReal, ih,
      elemSymReal_gt_length (show rs.length < rs.length + 1 by omega), CReal.add_zero]

/-- Vieta Trace Corollary: sum of all `n` distinct roots equals `-c_{n-1}`. -/
theorem vieta_trace (p : FmpqPoly) (rs : List CReal)
    (hnd : ∀ i j : Nat, (hi : i < rs.length) → (hj : j < rs.length) → i < j → rs[i] ≠ rs[j])
    (hpos : 1 ≤ rs.length) (hlen : p.length = rs.length + 1) (hlead : polyLastD p 0 = 1)
    (hroots : ∀ r ∈ rs, evalQPolyReal p r = 0) :
    listSumReal rs = -CReal.ofRat (p.getD (rs.length - 1) 0) := by
  rw [← elemSymReal_one, vieta_elemSym p rs hnd hlen hlead hroots hpos]
  simp [CReal.pow, CReal.mul_one, CReal.neg_mul, CReal.one_mul]

/-- Vieta Determinant Corollary: product of all `n` distinct roots equals `(-1)^n * c_0`. -/
theorem vieta_det (p : FmpqPoly) (rs : List CReal)
    (hnd : ∀ i j : Nat, (hi : i < rs.length) → (hj : j < rs.length) → i < j → rs[i] ≠ rs[j])
    (hlen : p.length = rs.length + 1) (hlead : polyLastD p 0 = 1)
    (hroots : ∀ r ∈ rs, evalQPolyReal p r = 0) :
    listProdReal rs = CReal.pow (-1) rs.length * CReal.ofRat (p.getD 0 0) := by
  rw [← elemSymReal_length]
  simpa [Nat.sub_self] using vieta_elemSym p rs hnd hlen hlead hroots (Nat.le_refl _)

/-! ### Vieta Ideal Validity (`hilbert_matrix.c` / Calcium `CA_OPT_VIETA_LIMIT`) -/

private theorem evalMonomialComplexAux_shift (idx : Nat) (e : MpolyExp) (v : Nat → CComplex) :
    evalMonomialComplexAux (idx + 1) e v = evalMonomialComplexAux idx e (fun i => v (i + 1)) := by
  induction e generalizing idx with
  | nil => rfl
  | cons a as ih => simp only [evalMonomialComplexAux, ih (idx + 1)]

private theorem evalMonomialComplex_replicate_zero (n : Nat) (v : Nat → CComplex) :
    evalMonomialComplex (List.replicate n 0) v = CComplex.one := by
  unfold evalMonomialComplex
  suffices h : ∀ (idx m : Nat),
      evalMonomialComplexAux idx (List.replicate m 0) v = CComplex.one from h 0 n
  intro idx m
  induction m generalizing idx with
  | zero => rfl
  | succ k ih =>
    simp only [List.replicate_succ, evalMonomialComplexAux, CComplex.cPow, ih (idx + 1),
      CComplex.one_cMul]

private theorem evalMpolyTermsComplex_map_exp (c : Int) (headExp : Nat) (es : List MpolyExp)
    (v : Nat → CComplex) :
    evalMpolyTermsComplex ((es.map (headExp :: ·)).map fun e => ⟨c, e⟩) v =
      CComplex.cMul (CComplex.cPow (v 0) headExp)
        (evalMpolyTermsComplex (es.map fun e => ⟨c, e⟩) (fun i => v (i + 1))) := by
  induction es with
  | nil => simp [evalMpolyTermsComplex, CComplex.cMul_zero]
  | cons e es ih =>
    simp only [List.map_cons, evalMpolyTermsComplex, ih, CComplex.cMul_cAdd]
    congr 1
    unfold evalMonomialComplex
    simp only [evalMonomialComplexAux, evalMonomialComplexAux_shift]
    rw [← CComplex.cMul_assoc,
      CComplex.cMul_comm (CComplex.ofRat (c : Rat)) (CComplex.cPow (v 0) headExp),
      CComplex.cMul_assoc]

private theorem evalMpolyTermsComplex_elemSymExps (c : Int) (n k : Nat) (rs : List CReal)
    (hlen : rs.length = n) :
    evalMpolyTermsComplex ((elemSymExps n k).map fun e => ⟨c, e⟩)
      (fun i => CComplex.ofReal (rs.getD i 0)) =
      CComplex.ofReal (CReal.ofRat (c : Rat) * elemSymReal k rs) := by
  induction n generalizing k rs with
  | zero =>
    cases rs with
    | nil =>
      cases k with
      | zero =>
        simp only [elemSymExps, List.replicate_zero, List.map_cons, List.map_nil,
          evalMpolyTermsComplex, elemSymReal, CReal.mul_one, CComplex.cAdd_zero]
        exact CComplex.cMul_one _
      | succ j =>
        simp [elemSymExps, evalMpolyTermsComplex, elemSymReal, CReal.mul_zero,
          CComplex.ofReal, CComplex.zero]
    | cons _ _ => simp at hlen
  | succ m ih =>
    cases rs with
    | nil => simp at hlen
    | cons r rs' =>
      simp only [List.length_cons, Nat.succ.injEq] at hlen
      cases k with
      | zero =>
        simp [elemSymExps, evalMpolyTermsComplex, evalMonomialComplex_replicate_zero,
          elemSymReal, CComplex.cMul_one, CComplex.cAdd_zero, CReal.mul_one,
          CComplex.ofRat, CComplex.ofReal]
      | succ j =>
        simp only [elemSymExps, List.map_append, evalMpolyTermsComplex_append]
        rw [evalMpolyTermsComplex_map_exp, evalMpolyTermsComplex_map_exp]
        have hshift : (fun i => CComplex.ofReal ((r :: rs').getD (i + 1) 0)) =
            (fun i => CComplex.ofReal (rs'.getD i 0)) := rfl
        rw [hshift, ih j rs' hlen, ih (j + 1) rs' hlen]
        simp only [List.getD_cons_zero, CComplex.cPow, CComplex.cMul_one, CComplex.one_cMul,
          elemSymReal]
        rw [← CComplex.ofReal_mul, ← CComplex.ofReal_add]
        congr 1
        rw [CReal.mul_add, ← CReal.mul_assoc, CReal.mul_comm r (CReal.ofRat (c : Rat)),
          CReal.mul_assoc]

/-- Exact evaluation of `elemSymMpoly n k` at real roots `rs`. -/
theorem evalMpolyComplex_elemSymMpoly (n k : Nat) (rs : List CReal) (hlen : rs.length = n) :
    evalMpolyComplex (elemSymMpoly n k) (fun i => CComplex.ofReal (rs.getD i 0)) =
      CComplex.ofReal (elemSymReal k rs) := by
  unfold evalMpolyComplex elemSymMpoly
  rw [evalMpolyTermsComplex_elemSymExps 1 n k rs hlen]
  simp [CReal.ofRat_one, CReal.one_mul]

private theorem ofRat_polyIntPow_negOne (k : Nat) :
    CReal.ofRat ((polyIntPow (-1) k : Int) : Rat) = CReal.pow (-1) k := by
  induction k with
  | zero => exact CReal.ofRat_one
  | succ j ih =>
    simp only [polyIntPow, Rat.intCast_mul, CReal.ofRat_mul, ih, CReal.pow]
    rw [Rat.intCast_neg, Rat.intCast_one, CReal.ofRat_neg, CReal.ofRat_one]

/-- Ideal Validity Certificate for Calcium's `CA_OPT_VIETA_LIMIT`: every cleared-denominator Vieta
polynomial `den * e_k(x_0, ..., x_{n-1}) - (-1)^k * c` vanishes identically at the `n` distinct
roots `rs` of a monic degree-`n` rational polynomial `p` with `p[n - k] = c / den`. -/
theorem evalMpolyComplex_vietaIdealPoly (p : FmpqPoly) (rs : List CReal)
    (hnd : ∀ i j : Nat, (hi : i < rs.length) → (hj : j < rs.length) → i < j → rs[i] ≠ rs[j])
    (hlen : p.length = rs.length + 1) (hlead : polyLastD p 0 = 1)
    (hroots : ∀ r ∈ rs, evalQPolyReal p r = 0)
    {k : Nat} (hk : k ≤ rs.length) {c den : Int} (hden : den ≠ 0)
    (hcoeff : p.getD (rs.length - k) 0 = (c : Rat) / (den : Rat)) :
    evalMpolyComplex (vietaIdealPoly rs.length k c den)
      (fun i => CComplex.ofReal (rs.getD i 0)) = CComplex.zero := by
  unfold vietaIdealPoly
  rw [evalMpolyComplex_sub]
  unfold evalMpolyComplex
  rw [evalMpolyTermsComplex_elemSymExps den rs.length k rs rfl]
  simp only [evalMpolyTermsComplex, evalMonomialComplex_replicate_zero,
    CComplex.cMul_one, CComplex.cAdd_zero]
  rw [vieta_elemSym p rs hnd hlen hlead hroots hk, hcoeff]
  have hden_rat : (den : Rat) ≠ 0 := fun h0 =>
    hden (Rat.intCast_inj.mp (by simpa using h0))
  have hdiv_cancel : (den : Rat) * ((c : Rat) / (den : Rat)) = (c : Rat) := by
    rw [Rat.div_def, ← Rat.mul_assoc, Rat.mul_comm (den : Rat) (c : Rat),
      Rat.mul_assoc, Rat.mul_inv_cancel _ hden_rat, Rat.mul_one]
  have hcancel : CReal.ofRat (den : Rat) *
      (CReal.pow (-1) k * CReal.ofRat ((c : Rat) / (den : Rat))) =
      CReal.ofRat ((polyIntPow (-1) k * c : Int) : Rat) := by
    rw [← CReal.mul_assoc, CReal.mul_comm (CReal.ofRat (den : Rat)) (CReal.pow (-1) k),
      CReal.mul_assoc, ← CReal.ofRat_mul, hdiv_cancel,
      Rat.intCast_mul, CReal.ofRat_mul, ofRat_polyIntPow_negOne]
  rw [hcancel]
  apply Prod.ext <;> simp [CComplex.cSub, CComplex.ofReal, CComplex.ofRat, CComplex.zero,
    CReal.sub_self]

#assert_std3 CReal.mul_eq_zero_iff
#assert_std3 CComplex.cMul_eq_zero_iff
#assert_std3 cSqrt_mul
#assert_std3 CReal.inBall_not_zero
#assert_std3 CComplex.inBox_not_zero
#assert_std3 qPolyDivrem_eval_eq
#assert_std3 mpolyDivremIdeal_eval_eq
#assert_std3 mpolyQEquiv_eval_eq
#assert_std3 evalQPolyReal_lipschitz
#assert_std3 poly_ivt_exists_root
#assert_std3 poly_ivt_exists_root_rev
#assert_std3 evalRealPoly_factor_of_root
#assert_std3 evalQPolyReal_eq_linearProd
#assert_std3 vieta_elemSym
#assert_std3 vieta_trace
#assert_std3 vieta_det
#assert_std3 evalMpolyComplex_vietaIdealPoly

end

end LeanQbe.T.Examples.Flint.Proofs
