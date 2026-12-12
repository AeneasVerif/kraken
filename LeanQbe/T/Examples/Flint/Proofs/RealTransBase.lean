/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Flint.Ref.Real
public import LeanQbe.T.Examples.Flint.Proofs.RealAlgebra
public import LeanQbe.T.Examples.Flint.Proofs.RealGrind
import Init.Data.Rat.Lemmas
import Init.Grind.Ordered.Rat
import Init.Omega
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Native.Std3Guard

/-!
# Zero-Mathlib Elementary Analysis Infrastructure (`Flint/Proofs/RealTransBase.lean`)

Pure-`Init` (`<= std3`, `0` `sorry`, zero Mathlib) foundation shared by `RealTransExp`,
`RealTransLog`, `RealTransTrig`, and `RealTransAtan`:
1. `RealRefSpec`: the exact 17-theorem characterization interface exported by `Ref/Real.lean`.
2. Rational series helpers (`ratSum`, `twoPowInv`, `natFact`, `pow_div_fact_le`, geometric sum).
3. Series-limit transfer (`rt_inBall_of_ratSum_tail`, `rt_le_of_ratSum_le`, `rt_ge_of_ratSum_ge`).
4. Leibniz alternating-series tail & zero-index bounds (`rt_leibniz_ratSum_rem`,
   `rt_leibniz_ratSum_zero_bounds`).
5. Rational density & Lipschitz continuity transfer on `CReal` (1D and 2D).
6. Euler quadratic-increment constancy (`rt_const_of_quad_inc`) and local-derivative Lipschitz
   (`rt_lip_of_local_deriv`).
7. General Cauchy-product tail bound (`rt_cauchy_prod_bound`) & factorial binomial theorem
   (`rt_binom_fact`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Flint.Proofs

open LeanQbe.T.Examples.Flint.Ref

@[expose] public section

/-- Exact 17-theorem series-approximation, Lipschitz, and unfolding interface from
`Ref/Real.lean`. Discharged unconditionally in `RealTrans.lean`. -/
structure RealRefSpec : Prop where
  cLog2_approx : ∀ n : Nat,
    CReal.ofRat (ratSum (fun k => (1 : Rat) / (((k + 1 : Nat) : Rat) * (2 : Rat) ^ (k + 1))) n -
      twoPowInv n) ≤ cLog2 ∧
    cLog2 ≤ CReal.ofRat
      (ratSum (fun k => (1 : Rat) / (((k + 1 : Nat) : Rat) * (2 : Rat) ^ (k + 1))) n +
        twoPowInv n)
  cAtanHalf_ofRat_approx : ∀ {q : Rat}, q.abs ≤ 1 / 2 → ∀ N : Nat,
    let term : Nat → Rat := fun k =>
      (if k % 2 = 1 then (-1 : Rat) else 1) * q ^ (2 * k + 1) / ((2 * k + 1 : Nat) : Rat)
    CReal.ofRat (ratSum term N - 2 * twoPowInv N) ≤ cAtanHalf (CReal.ofRat q) ∧
    cAtanHalf (CReal.ofRat q) ≤ CReal.ofRat (ratSum term N + 2 * twoPowInv N)
  cAtanHalf_lip : ∀ {x y : CReal} {δ : Rat}, 0 ≤ δ →
    CReal.ofRat (-δ) ≤ x - y ∧ x - y ≤ CReal.ofRat δ →
    CReal.ofRat (-(2 * δ)) ≤ cAtanHalf x - cAtanHalf y ∧
    cAtanHalf x - cAtanHalf y ≤ CReal.ofRat (2 * δ)
  cAtanhHalf_ofRat_approx : ∀ {q : Rat}, q.abs ≤ 1 / 2 → ∀ N : Nat,
    let term : Nat → Rat := fun k => q ^ (2 * k + 1) / ((2 * k + 1 : Nat) : Rat)
    CReal.ofRat (ratSum term N - 2 * twoPowInv N) ≤ cAtanhHalf (CReal.ofRat q) ∧
    cAtanhHalf (CReal.ofRat q) ≤ CReal.ofRat (ratSum term N + 2 * twoPowInv N)
  cAtanhHalf_lip : ∀ {x y : CReal} {δ : Rat}, 0 ≤ δ →
    CReal.ofRat (-δ) ≤ x - y ∧ x - y ≤ CReal.ofRat δ →
    CReal.ofRat (-(2 * δ)) ≤ cAtanhHalf x - cAtanhHalf y ∧
    cAtanhHalf x - cAtanhHalf y ≤ CReal.ofRat (2 * δ)
  cExp_ofRat_approx : ∀ {q : Rat} {B : Nat}, 1 ≤ B → q.abs ≤ (B : Rat) → ∀ N : Nat,
    let term : Nat → Rat := fun k => q ^ k / (natFact k : Rat)
    let M : Rat := ((4 * (2 * B) ^ (2 * B) : Nat) : Rat)
    CReal.ofRat (ratSum term N - M * twoPowInv N) ≤ cExp (CReal.ofRat q) ∧
    cExp (CReal.ofRat q) ≤ CReal.ofRat (ratSum term N + M * twoPowInv N)
  cExp_lip : ∀ (B : Nat), 1 ≤ B → ∀ {x y : CReal} {δ : Rat}, 0 ≤ δ →
    CReal.ofRat (-(B : Rat)) ≤ x ∧ x ≤ CReal.ofRat (B : Rat) →
    CReal.ofRat (-(B : Rat)) ≤ y ∧ y ≤ CReal.ofRat (B : Rat) →
    CReal.ofRat (-δ) ≤ x - y ∧ x - y ≤ CReal.ofRat δ →
    let M : Rat := ((4 * (2 * B) ^ (2 * B) : Nat) : Rat)
    CReal.ofRat (-(M * δ)) ≤ cExp x - cExp y ∧ cExp x - cExp y ≤ CReal.ofRat (M * δ)
  cSin_ofRat_approx : ∀ {q : Rat} {B : Nat}, 1 ≤ B → q.abs ≤ (B : Rat) → ∀ N : Nat,
    let term : Nat → Rat := fun k =>
      (if k % 2 = 1 then (-1 : Rat) else 1) * q ^ (2 * k + 1) / (natFact (2 * k + 1) : Rat)
    let M : Rat := ((4 * (2 * B) ^ (2 * B) : Nat) : Rat)
    CReal.ofRat (ratSum term N - M * twoPowInv N) ≤ cSin (CReal.ofRat q) ∧
    cSin (CReal.ofRat q) ≤ CReal.ofRat (ratSum term N + M * twoPowInv N)
  cSin_lip : ∀ (B : Nat), 1 ≤ B → ∀ {x y : CReal} {δ : Rat}, 0 ≤ δ →
    CReal.ofRat (-(B : Rat)) ≤ x ∧ x ≤ CReal.ofRat (B : Rat) →
    CReal.ofRat (-(B : Rat)) ≤ y ∧ y ≤ CReal.ofRat (B : Rat) →
    CReal.ofRat (-δ) ≤ x - y ∧ x - y ≤ CReal.ofRat δ →
    let M : Rat := ((4 * (2 * B) ^ (2 * B) : Nat) : Rat)
    CReal.ofRat (-(M * δ)) ≤ cSin x - cSin y ∧ cSin x - cSin y ≤ CReal.ofRat (M * δ)
  cCos_ofRat_approx : ∀ {q : Rat} {B : Nat}, 1 ≤ B → q.abs ≤ (B : Rat) → ∀ N : Nat,
    let term : Nat → Rat := fun k =>
      (if k % 2 = 1 then (-1 : Rat) else 1) * q ^ (2 * k) / (natFact (2 * k) : Rat)
    let M : Rat := ((4 * (2 * B) ^ (2 * B) : Nat) : Rat)
    CReal.ofRat (ratSum term N - M * twoPowInv N) ≤ cCos (CReal.ofRat q) ∧
    cCos (CReal.ofRat q) ≤ CReal.ofRat (ratSum term N + M * twoPowInv N)
  cCos_lip : ∀ (B : Nat), 1 ≤ B → ∀ {x y : CReal} {δ : Rat}, 0 ≤ δ →
    CReal.ofRat (-(B : Rat)) ≤ x ∧ x ≤ CReal.ofRat (B : Rat) →
    CReal.ofRat (-(B : Rat)) ≤ y ∧ y ≤ CReal.ofRat (B : Rat) →
    CReal.ofRat (-δ) ≤ x - y ∧ x - y ≤ CReal.ofRat δ →
    let M : Rat := ((4 * (2 * B) ^ (2 * B) : Nat) : Rat)
    CReal.ofRat (-(M * δ)) ≤ cCos x - cCos y ∧ cCos x - cCos y ≤ CReal.ofRat (M * δ)
  cPi_def_eq :
    cPi = CReal.ofRat 16 * cAtanHalf (CReal.ofRat (1 / 5)) -
      CReal.ofRat 4 * cAtanHalf (CReal.ofRat (1 / 239))
  cAtan_def_eq : ∀ x : CReal,
    let h := fun u : CReal => u / (1 + cSqrt (1 + u * u))
    cAtan x = CReal.ofRat 4 * cAtanHalf (h (h x))
  cLog_spec : ∀ {x : CReal}, (0 : CReal) < x →
    ∃ k : Int,
      CReal.ofRat (1 / 2) ≤ x * CReal.ofRat ((2 : Rat) ^ (-k)) ∧
      x * CReal.ofRat ((2 : Rat) ^ (-k)) ≤ CReal.ofRat 2 ∧
      cLog x =
        CReal.ofRat 2 * cAtanhHalf
          ((x * CReal.ofRat ((2 : Rat) ^ (-k)) - 1) /
           (x * CReal.ofRat ((2 : Rat) ^ (-k)) + 1)) +
        CReal.ofRat (k : Rat) * cLog2
  cLog_of_nonpos : ∀ {x : CReal}, ¬ (0 : CReal) < x → cLog x = 0
  cAtanh_of_mem : ∀ {x : CReal}, -(1 : CReal) < x → x < 1 →
    cAtanh x = CReal.ofRat (1 / 2) * cLog ((1 + x) / (1 - x))
  cAtanh_of_not_mem : ∀ {x : CReal}, ¬ (-(1 : CReal) < x ∧ x < 1) → cAtanh x = 0

/-- Half-angle reduction `x / (1 + √(1 + x^2))`, definitionally equal to `atanHalveRef`. -/
noncomputable abbrev rtAtanHalve (x : CReal) : CReal :=
  x / (1 + cSqrt (1 + x * x))

/-- Partial sum of `atan(m)` Taylor series, definitionally equal to `atanPartialSum`. -/
abbrev rtAtanSum (m : Rat) (k : Nat) : Rat :=
  ratSum (fun j => (if j % 2 = 1 then (-1 : Rat) else 1) * m ^ (2 * j + 1) /
    ((2 * j + 1 : Nat) : Rat)) k

/-- Partial sum of `atanh(m)` Taylor series, definitionally equal to `atanhPartialSum`. -/
abbrev rtAtanhSum (m : Rat) (k : Nat) : Rat :=
  ratSum (fun j => m ^ (2 * j + 1) / ((2 * j + 1 : Nat) : Rat)) k

/-- Partial sum of `exp(u)` Taylor series, definitionally equal to `expPartialSum`. -/
abbrev rtExpSum (u : Rat) (j : Nat) : Rat :=
  ratSum (fun i => u ^ i / (natFact i : Rat)) j

/-- Partial sum of `sin(u)` Taylor series, definitionally equal to `sinPartialSum`. -/
abbrev rtSinSum (u : Rat) (j : Nat) : Rat :=
  ratSum (fun i => (if i % 2 = 1 then (-1 : Rat) else 1) * u ^ (2 * i + 1) /
    (natFact (2 * i + 1) : Rat)) j

/-- Partial sum of `cos(u)` Taylor series, definitionally equal to `cosPartialSum`. -/
abbrev rtCosSum (u : Rat) (j : Nat) : Rat :=
  ratSum (fun i => (if i % 2 = 1 then (-1 : Rat) else 1) * u ^ (2 * i) /
    (natFact (2 * i) : Rat)) j

/-- Triangular Cauchy product partial sum `∑_{n < N} ∑_{i ≤ n} a i * b (n - i)`. -/
def rtCauchyTri (a b : Nat → Rat) (N : Nat) : Rat :=
  ratSum (fun n => ratSum (fun i => a i * b (n - i)) (n + 1)) N

end

/-! ## 1. Basic `Rat`, `twoPowInv`, `natFact`, & `ratSum` Helpers -/

public theorem rt_twoPowInv_pos (n : Nat) : (0 : Rat) < twoPowInv n := by
  unfold twoPowInv; rw [Rat.div_def, Rat.one_mul]
  exact Rat.inv_pos.mpr (Rat.pow_pos (by decide))

public theorem rt_twoPowInv_nonneg (n : Nat) : (0 : Rat) ≤ twoPowInv n :=
  Rat.le_of_lt (rt_twoPowInv_pos n)

public theorem rt_twoPowInv_zero : twoPowInv 0 = 1 := by
  unfold twoPowInv; rw [Rat.pow_zero]; grind

public theorem rt_twoPowInv_succ (n : Nat) : twoPowInv (n + 1) = twoPowInv n / 2 := by
  unfold twoPowInv; rw [Rat.pow_succ, Rat.div_def, Rat.div_def, Rat.div_def, Rat.inv_mul_rev]
  grind

public theorem rt_twoPowInv_add_self (n : Nat) :
    twoPowInv (n + 1) + twoPowInv (n + 1) = twoPowInv n := by
  rw [rt_twoPowInv_succ]; grind

public theorem rt_twoPowInv_add (m n : Nat) :
    twoPowInv (m + n) = twoPowInv m * twoPowInv n := by
  induction n with
  | zero => rw [Nat.add_zero, rt_twoPowInv_zero, Rat.mul_one]
  | succ k ih =>
    rw [Nat.add_succ, rt_twoPowInv_succ, rt_twoPowInv_succ, ih]; grind

public theorem rt_twoPowInv_anti {m n : Nat} (h : m ≤ n) : twoPowInv n ≤ twoPowInv m := by
  induction h with
  | refl => exact Rat.le_refl
  | @step k _ ih =>
    have h1 := rt_twoPowInv_add_self k
    have h2 := rt_twoPowInv_nonneg (k + 1)
    grind

public theorem rt_twoPowInv_mul_pow (k n : Nat) :
    (2 : Rat) ^ k * twoPowInv (n + k) = twoPowInv n := by
  induction k with
  | zero => simp
  | succ j ih =>
    rw [show n + (j + 1) = (n + j) + 1 by omega, rt_twoPowInv_succ, Rat.pow_succ, Rat.div_def]
    have h2 : (2 : Rat) * (2 : Rat)⁻¹ = 1 := Rat.mul_inv_cancel 2 (by decide)
    calc
      (2 : Rat) ^ j * 2 * (twoPowInv (n + j) * 2⁻¹)
        = (2 : Rat) ^ j * twoPowInv (n + j) * (2 * 2⁻¹) := by grind
      _ = twoPowInv n := by rw [ih, h2, Rat.mul_one]

public theorem rt_half_pow_eq (n : Nat) : (1 / 2 : Rat) ^ n = twoPowInv n := by
  induction n with
  | zero => rw [Rat.pow_zero, rt_twoPowInv_zero]
  | succ j ih => rw [Rat.pow_succ, ih, rt_twoPowInv_succ]; grind

public theorem rt_nat_lt_two_pow (n : Nat) : n < 2 ^ n := by
  induction n with
  | zero => decide
  | succ k ih => have := @Nat.one_le_two_pow k; rw [Nat.pow_succ]; omega

public theorem rt_natFact_pos (n : Nat) : 0 < natFact n := by
  induction n with
  | zero => decide
  | succ k ih => exact Nat.mul_pos (Nat.succ_pos k) ih

public theorem rt_natFact_rat_pos (n : Nat) : (0 : Rat) < (natFact n : Rat) :=
  Rat.natCast_pos.mpr (rt_natFact_pos n)

public theorem rt_two_pow_le_natFact_succ (k : Nat) : 2 ^ k ≤ natFact (k + 1) := by
  induction k with
  | zero => decide
  | succ j ih =>
    rw [Nat.pow_succ, natFact, Nat.mul_comm (2 ^ j) 2]
    exact Nat.mul_le_mul (by omega) ih

public theorem rt_rat_abs_le_iff {x r : Rat} : x.abs ≤ r ↔ -r ≤ x ∧ x ≤ r := by
  unfold Rat.abs; split <;> grind

public theorem rt_rat_abs_add_le (a b : Rat) : (a + b).abs ≤ a.abs + b.abs := by
  unfold Rat.abs; split <;> split <;> split <;> grind

public theorem rt_rat_abs_sub_le (a b c : Rat) : (a - c).abs ≤ (a - b).abs + (b - c).abs := by
  have : a - c = (a - b) + (b - c) := by grind
  rw [this]; exact rt_rat_abs_add_le _ _

public theorem rt_rat_abs_mul (a b : Rat) : (a * b).abs = a.abs * b.abs := by
  by_cases ha : 0 ≤ a <;> by_cases hb : 0 ≤ b
  · rw [Rat.abs_of_nonneg ha, Rat.abs_of_nonneg hb, Rat.abs_of_nonneg (Rat.mul_nonneg ha hb)]
  · have hle : a * b ≤ 0 := by have := Rat.mul_nonneg ha (show 0 ≤ -b by grind); grind
    rw [Rat.abs_of_nonpos hle, Rat.abs_of_nonneg ha, Rat.abs_of_nonpos (show b ≤ 0 by grind)]
    grind
  · have hle : a * b ≤ 0 := by have := Rat.mul_nonneg (show 0 ≤ -a by grind) hb; grind
    rw [Rat.abs_of_nonpos hle, Rat.abs_of_nonpos (show a ≤ 0 by grind), Rat.abs_of_nonneg hb]
    grind
  · have hnn : 0 ≤ a * b := by
      have := Rat.mul_nonneg (show 0 ≤ -a by grind) (show 0 ≤ -b by grind); grind
    rw [Rat.abs_of_nonneg hnn, Rat.abs_of_nonpos (show a ≤ 0 by grind),
      Rat.abs_of_nonpos (show b ≤ 0 by grind)]
    grind

public theorem rt_rat_abs_pow (a : Rat) (n : Nat) : (a ^ n).abs = a.abs ^ n := by
  induction n with
  | zero => simp [Rat.abs_of_nonneg (by decide : (0 : Rat) ≤ 1)]
  | succ k ih => rw [Rat.pow_succ, Rat.pow_succ, rt_rat_abs_mul, ih]

public theorem rt_rat_abs_div_pos {a b : Rat} (hb : 0 < b) : (a / b).abs = a.abs / b := by
  rw [Rat.div_def, Rat.div_def, rt_rat_abs_mul,
    Rat.abs_of_nonneg (Rat.le_of_lt (Rat.inv_pos.mpr hb))]

public theorem rt_rat_abs_le_natAbs_num (q : Rat) : q.abs ≤ (q.num.natAbs : Rat) := by
  rw [rt_rat_abs_le_iff, Rat.le_iff, Rat.le_iff]
  have hd : (1 : Int) ≤ q.den := by have := q.den_pos; omega
  have h1 := Int.mul_le_mul_of_nonneg_left hd (show (0 : Int) ≤ q.num.natAbs by omega)
  simp only [Rat.neg_num, Rat.neg_den, Rat.num_natCast, Rat.den_natCast]
  have hn1 : -(q.num.natAbs : Int) * (q.den : Int) = -((q.num.natAbs : Int) * (q.den : Int)) :=
    Int.neg_mul ..
  omega

public theorem rt_rat_pow_add (a : Rat) (m n : Nat) : a ^ (m + n) = a ^ m * a ^ n := by
  induction n with
  | zero => simp
  | succ k ih => rw [Nat.add_succ, Rat.pow_succ, Rat.pow_succ, ih]; grind

public theorem rt_rat_pow_le_pow {a b : Rat} (ha : 0 ≤ a) (hab : a ≤ b) (n : Nat) :
    a ^ n ≤ b ^ n := by
  induction n with
  | zero => rw [Rat.pow_zero, Rat.pow_zero]; exact Rat.le_refl
  | succ k ih =>
    rw [Rat.pow_succ, Rat.pow_succ]
    exact Rat.le_trans (Rat.mul_le_mul_of_nonneg_right ih ha)
      (Rat.mul_le_mul_of_nonneg_left hab (Rat.pow_nonneg (by grind)))

public theorem rt_rat_pow_mono {a : Rat} (ha : 1 ≤ a) {m n : Nat} (h : m ≤ n) :
    a ^ m ≤ a ^ n := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [rt_rat_pow_add]
  have h1p : (1 : Rat) ^ k = 1 := by
    clear h; induction k with | zero => rfl | succ j ih => rw [Rat.pow_succ, ih, Rat.mul_one]
  have h1 : (1 : Rat) ≤ a ^ k := by
    have := rt_rat_pow_le_pow (by decide : (0 : Rat) ≤ 1) ha k
    rwa [h1p] at this
  have h0 : (0 : Rat) ≤ a ^ m := Rat.pow_nonneg (by grind)
  have := Rat.mul_le_mul_of_nonneg_left h1 h0; rwa [Rat.mul_one] at this

public theorem rt_rat_div_le_div_right {a b c : Rat} (h : a ≤ b) (hc : 0 ≤ c) :
    a / c ≤ b / c := by
  rw [Rat.div_def, Rat.div_def]
  by_cases h0 : c = 0
  · subst h0; simp
  · exact Rat.mul_le_mul_of_nonneg_right h
      (Rat.le_of_lt (Rat.inv_pos.mpr (Rat.lt_of_le_of_ne hc (Ne.symm h0))))

public theorem rt_rat_div_le_div_left {a b c : Rat} (ha : 0 ≤ a) (hb : 0 < b) (hbc : b ≤ c) :
    a / c ≤ a / b := by
  have hc : 0 < c := by grind
  rw [Rat.div_def, Rat.div_def]
  apply Rat.mul_le_mul_of_nonneg_left _ ha
  have h1 := Rat.mul_le_mul_of_nonneg_left hbc (Rat.le_of_lt (Rat.inv_pos.mpr hb))
  rw [Rat.inv_mul_cancel _ (Rat.ne_of_gt hb)] at h1
  have h2 := Rat.mul_le_mul_of_nonneg_right h1 (Rat.le_of_lt (Rat.inv_pos.mpr hc))
  rw [Rat.one_mul, Rat.mul_assoc, Rat.mul_inv_cancel _ (Rat.ne_of_gt hc), Rat.mul_one] at h2
  exact h2

public theorem rt_pow_div_fact_le (B : Nat) (hB : 1 ≤ B) (k : Nat) :
    (B : Rat) ^ k / (natFact k : Rat) ≤ (((2 * B) ^ (2 * B) : Nat) : Rat) * twoPowInv k := by
  induction k with
  | zero =>
    simp only [Rat.pow_zero, natFact, Rat.natCast_ofNat, rt_twoPowInv_zero, Rat.mul_one]
    have h1 := Rat.natCast_le_natCast.mpr (Nat.one_le_pow (2 * B) (2 * B) (by omega))
    have hdiv : (1 : Rat) / (1 : Rat) = 1 := by grind
    simpa [hdiv] using h1
  | succ n ih =>
    by_cases hle : n + 1 ≤ 2 * B
    · have h1 : (B : Rat) ^ (n + 1) / (natFact (n + 1) : Rat) ≤ (B : Rat) ^ (n + 1) := by
        have := rt_rat_div_le_div_left (a := (B : Rat) ^ (n + 1))
          (Rat.pow_nonneg Rat.natCast_nonneg)
          (by decide : (0 : Rat) < 1) (Rat.natCast_le_natCast.mpr (rt_natFact_pos (n + 1)))
        have hdiv : (B : Rat) ^ (n + 1) / (1 : Rat) = (B : Rat) ^ (n + 1) := by grind
        rwa [hdiv] at this
      have h2 : (B : Rat) ^ (n + 1) ≤ (B : Rat) ^ (2 * B) :=
        rt_rat_pow_mono (Rat.natCast_le_natCast.mpr hB) hle
      have h3 : (B : Rat) ^ (2 * B) ≤ (((2 * B) ^ (2 * B) : Nat) : Rat) * twoPowInv (n + 1) := by
        have hnat : B ^ (2 * B) * 2 ^ (n + 1) ≤ (2 * B) ^ (2 * B) := by
          rw [Nat.mul_pow, Nat.mul_comm (2 ^ (2 * B))]
          exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) hle)
        have hrat : (B : Rat) ^ (2 * B) * (2 : Rat) ^ (n + 1) ≤
            (((2 * B) ^ (2 * B) : Nat) : Rat) := by
          simpa [Rat.natCast_mul, Rat.natCast_pow] using Rat.natCast_le_natCast.mpr hnat
        have hmul := Rat.mul_le_mul_of_nonneg_right hrat (rt_twoPowInv_nonneg (n + 1))
        have hcan : (2 : Rat) ^ (n + 1) * twoPowInv (n + 1) = 1 := by
          simpa [Nat.zero_add, rt_twoPowInv_zero] using rt_twoPowInv_mul_pow (n + 1) 0
        rw [Rat.mul_assoc, hcan, Rat.mul_one] at hmul; exact hmul
      exact Rat.le_trans (Rat.le_trans h1 h2) h3
    · have hstep : (B : Rat) ^ (n + 1) / (natFact (n + 1) : Rat) =
          ((B : Rat) ^ n / (natFact n : Rat)) * ((B : Rat) / ((n + 1 : Nat) : Rat)) := by
        rw [Rat.pow_succ, natFact, Rat.natCast_mul, Rat.div_def, Rat.div_def, Rat.div_def,
          Rat.inv_mul_rev]; grind
      have hratio : (B : Rat) / ((n + 1 : Nat) : Rat) ≤ twoPowInv 1 := by
        have hpos : (0 : Rat) < ((n + 1 : Nat) : Rat) := Rat.natCast_pos.mpr (Nat.succ_pos n)
        have hnat : (B : Rat) * 2 ≤ ((n + 1 : Nat) : Rat) := by
          simpa [Rat.natCast_mul] using Rat.natCast_le_natCast.mpr (show B * 2 ≤ n + 1 by omega)
        have hmul := Rat.mul_le_mul_of_nonneg_right hnat (Rat.le_of_lt (Rat.inv_pos.mpr hpos))
        rw [Rat.mul_inv_cancel _ (Rat.ne_of_gt hpos)] at hmul
        unfold twoPowInv; rw [Rat.pow_one, Rat.div_def, Rat.div_def, Rat.one_mul]
        have h2p : (0 : Rat) < (2 : Rat)⁻¹ := Rat.inv_pos.mpr (by decide)
        have h3 := Rat.mul_le_mul_of_nonneg_right hmul (Rat.le_of_lt h2p)
        have h2c : (2 : Rat) * (2 : Rat)⁻¹ = 1 := Rat.mul_inv_cancel 2 (by decide)
        grind
      rw [hstep]
      have hdivnn : (0 : Rat) ≤ (B : Rat) / ((n + 1 : Nat) : Rat) := by
        rw [Rat.div_def]
        exact Rat.mul_nonneg Rat.natCast_nonneg
          (Rat.le_of_lt (Rat.inv_pos.mpr (Rat.natCast_pos.mpr (Nat.succ_pos n))))
      have hmul := Rat.le_trans
        (Rat.mul_le_mul_of_nonneg_right ih hdivnn)
        (Rat.mul_le_mul_of_nonneg_left hratio
          (Rat.mul_nonneg Rat.natCast_nonneg (rt_twoPowInv_nonneg n)))
      rwa [Rat.mul_assoc, ← rt_twoPowInv_add] at hmul

public theorem rt_ratSum_congr {f g : Nat → Rat} {n : Nat} (h : ∀ k < n, f k = g k) :
    ratSum f n = ratSum g n := by
  induction n with
  | zero => rfl
  | succ j ih =>
    rw [ratSum, ratSum, ih (fun k hk => h k (by omega)), h j (by omega)]

public theorem rt_ratSum_add (f g : Nat → Rat) (n : Nat) :
    ratSum (fun k => f k + g k) n = ratSum f n + ratSum g n := by
  induction n with
  | zero => simp [ratSum]; grind
  | succ k ih => rw [ratSum, ratSum, ratSum, ih]; grind

public theorem rt_ratSum_sub (f g : Nat → Rat) (n : Nat) :
    ratSum (fun k => f k - g k) n = ratSum f n - ratSum g n := by
  induction n with
  | zero => simp [ratSum]; grind
  | succ k ih => rw [ratSum, ratSum, ratSum, ih]; grind

public theorem rt_ratSum_scale (c : Rat) (f : Nat → Rat) (n : Nat) :
    ratSum (fun k => c * f k) n = c * ratSum f n := by
  induction n with
  | zero => simp [ratSum]
  | succ k ih => rw [ratSum, ratSum, ih]; grind

public theorem rt_ratSum_neg (f : Nat → Rat) (n : Nat) :
    ratSum (fun k => -f k) n = -ratSum f n := by
  induction n with
  | zero => simp [ratSum]
  | succ k ih => rw [ratSum, ratSum, ih]; grind

public theorem rt_ratSum_nonneg {f : Nat → Rat} {n : Nat} (h : ∀ k < n, 0 ≤ f k) :
    0 ≤ ratSum f n := by
  induction n with
  | zero => exact Rat.le_refl
  | succ k ih =>
    rw [ratSum]; exact Rat.add_nonneg (ih fun j hj => h j (by omega)) (h k (by omega))

public theorem rt_ratSum_le_ratSum {f g : Nat → Rat} {n : Nat} (h : ∀ k < n, f k ≤ g k) :
    ratSum f n ≤ ratSum g n := by
  induction n with
  | zero => exact Rat.le_refl
  | succ k ih =>
    rw [ratSum, ratSum]
    have h1 := ih (fun j hj => h j (by omega)); have h2 := h k (by omega); grind

public theorem rt_ratSum_mono_index {f : Nat → Rat} (hf : ∀ k, 0 ≤ f k) {m n : Nat}
    (hmn : m ≤ n) : ratSum f m ≤ ratSum f n := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hmn
  induction d with
  | zero => exact Rat.le_refl
  | succ k ih =>
    rw [Nat.add_succ, ratSum]; have := hf (m + k); grind

public theorem rt_ratSum_sub_abs_le (f g : Nat → Rat) (hfg : ∀ k, (f k).abs ≤ g k)
    {m n : Nat} (hmn : m ≤ n) :
    (ratSum f n - ratSum f m).abs ≤ ratSum g n - ratSum g m := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hmn
  induction d with
  | zero => simp [Rat.sub_self]
  | succ k ih =>
    rw [Nat.add_succ, ratSum, ratSum]
    have hl : (ratSum f (m + k) + f (m + k)) - ratSum f m =
        (ratSum f (m + k) - ratSum f m) + f (m + k) := by grind
    rw [hl]; have := rt_rat_abs_add_le (ratSum f (m + k) - ratSum f m) (f (m + k))
    have := hfg (m + k); grind

public theorem rt_ratSum_abs_le (f g : Nat → Rat) (n : Nat) (hfg : ∀ k < n, (f k).abs ≤ g k) :
    (ratSum f n).abs ≤ ratSum g n := by
  induction n with
  | zero => simp [ratSum]
  | succ k ih =>
    rw [ratSum, ratSum]
    have h1 := rt_rat_abs_add_le (ratSum f k) (f k)
    have h2 := ih (fun j hj => hfg j (by omega))
    have h3 := hfg k (by omega); grind

public theorem rt_ratSum_twoPowInv_succ (n : Nat) :
    ratSum (fun k => twoPowInv (k + 1)) n = 1 - twoPowInv n := by
  induction n with
  | zero => simp [ratSum, rt_twoPowInv_zero]; grind
  | succ k ih => rw [ratSum, ih]; have := rt_twoPowInv_add_self k; grind

public theorem rt_ratSum_twoPowInv (n : Nat) :
    ratSum (fun k => twoPowInv k) n ≤ 2 := by
  have h1 : ratSum (fun k => twoPowInv k) n = 2 * ratSum (fun k => twoPowInv (k + 1)) n := by
    rw [← rt_ratSum_scale]
    apply rt_ratSum_congr; intro k _
    have := rt_twoPowInv_add_self k; grind
  rw [h1, rt_ratSum_twoPowInv_succ]
  have := rt_twoPowInv_nonneg n; grind

public theorem rt_ratSum_twoPowInv_tail {m n : Nat} (_hmn : m ≤ n) :
    ratSum (fun k => twoPowInv (k + 1)) n - ratSum (fun k => twoPowInv (k + 1)) m ≤
      twoPowInv m := by
  rw [rt_ratSum_twoPowInv_succ, rt_ratSum_twoPowInv_succ]; have := rt_twoPowInv_nonneg n; grind

public theorem rt_ratSum_geom (r : Rat) (n : Nat) :
    (1 - r) * ratSum (fun k => r ^ k) n = 1 - r ^ n := by
  induction n with
  | zero => simp [ratSum]; grind
  | succ k ih => rw [ratSum, Rat.mul_add, ih, Rat.pow_succ]; grind

/-! ## 2. Series-Limit Transfer & Leibniz Alternating-Series Bounds -/

public theorem rt_inBall_of_ratSum_tail {x : CReal} {f : Nat → Rat} {C : Rat} (hC : 0 ≤ C)
    (happrox : ∀ M : Nat,
      CReal.ofRat (ratSum f M - C * twoPowInv M) ≤ x ∧
      x ≤ CReal.ofRat (ratSum f M + C * twoPowInv M))
    {N : Nat} {mid r : Rat}
    (htail : ∀ M : Nat, N ≤ M → (ratSum f M - mid).abs ≤ r) :
    CReal.ofRat (mid - r) ≤ x ∧ x ≤ CReal.ofRat (mid + r) := by
  constructor
  · apply CReal.le_of_forall_add_twoPowInv hC; intro k
    have hM := (happrox (N + k)).1
    have ht := (rt_rat_abs_le_iff.mp (htail (N + k) (by omega))).1
    have hanti := rt_twoPowInv_anti (show k ≤ N + k by omega)
    have hmul := Rat.mul_le_mul_of_nonneg_left hanti hC
    have hrat : mid - r ≤ (ratSum f (N + k) - C * twoPowInv (N + k)) + C * twoPowInv k := by
      grind
    have hcr := (CReal.ofRat_le_iff _ _).mpr hrat
    grind
  · apply CReal.le_of_forall_add_twoPowInv hC; intro k
    have hM := (happrox (N + k)).2
    have ht := (rt_rat_abs_le_iff.mp (htail (N + k) (by omega))).2
    have hanti := rt_twoPowInv_anti (show k ≤ N + k by omega)
    have hmul := Rat.mul_le_mul_of_nonneg_left hanti hC
    have hrat : ratSum f (N + k) + C * twoPowInv (N + k) ≤ mid + r + C * twoPowInv k := by
      grind
    have hcr := (CReal.ofRat_le_iff _ _).mpr hrat
    grind

public theorem rt_le_of_ratSum_le {x : CReal} {f : Nat → Rat} {C : Rat} (hC : 0 ≤ C)
    (happrox : ∀ M : Nat,
      CReal.ofRat (ratSum f M - C * twoPowInv M) ≤ x ∧
      x ≤ CReal.ofRat (ratSum f M + C * twoPowInv M))
    {N : Nat} {U : Rat} (hU : ∀ M : Nat, N ≤ M → ratSum f M ≤ U) :
    x ≤ CReal.ofRat U := by
  apply CReal.le_of_forall_add_twoPowInv hC; intro k
  have hM := (happrox (N + k)).2
  have hb := hU (N + k) (by omega)
  have hanti := rt_twoPowInv_anti (show k ≤ N + k by omega)
  have hmul := Rat.mul_le_mul_of_nonneg_left hanti hC
  have hcr := (CReal.ofRat_le_iff _ _).mpr (show ratSum f (N + k) + C * twoPowInv (N + k) ≤
    U + C * twoPowInv k by grind)
  grind

public theorem rt_ge_of_ratSum_ge {x : CReal} {f : Nat → Rat} {C : Rat} (hC : 0 ≤ C)
    (happrox : ∀ M : Nat,
      CReal.ofRat (ratSum f M - C * twoPowInv M) ≤ x ∧
      x ≤ CReal.ofRat (ratSum f M + C * twoPowInv M))
    {N : Nat} {L : Rat} (hL : ∀ M : Nat, N ≤ M → L ≤ ratSum f M) :
    CReal.ofRat L ≤ x := by
  apply CReal.le_of_forall_add_twoPowInv hC; intro k
  have hM := (happrox (N + k)).1
  have hb := hL (N + k) (by omega)
  have hanti := rt_twoPowInv_anti (show k ≤ N + k by omega)
  have hmul := Rat.mul_le_mul_of_nonneg_left hanti hC
  have hcr := (CReal.ofRat_le_iff _ _).mpr (show L ≤
    (ratSum f (N + k) - C * twoPowInv (N + k)) + C * twoPowInv k by grind)
  grind

public theorem rt_ratSum_pair_nonneg (a : Nat → Rat) (hanti : ∀ j, a (j + 1) ≤ a j)
    (hnn : ∀ j, 0 ≤ a j) : ∀ m k : Nat,
    0 ≤ ratSum (fun i => (if i % 2 = 0 then (1 : Rat) else -1) * a (k + i)) m ∧
    ratSum (fun i => (if i % 2 = 0 then (1 : Rat) else -1) * a (k + i)) m ≤ a k := by
  intro m
  induction m with
  | zero => intro k; simp [ratSum]; exact hnn k
  | succ n ih =>
    intro k
    have hstep : ratSum (fun i => (if i % 2 = 0 then (1 : Rat) else -1) * a (k + i)) (n + 1) =
        a k - ratSum (fun i => (if i % 2 = 0 then (1 : Rat) else -1) * a ((k + 1) + i)) n := by
      clear ih
      induction n with
      | zero => simp [ratSum]; grind
      | succ r ihr =>
        conv => lhs; rw [ratSum]
        conv => rhs; arg 2; rw [ratSum]
        rw [ihr]
        have hpar : ((r + 1) % 2 = 0) ↔ ¬ (r % 2 = 0) := by omega
        have hidx : k + (r + 1) = k + 1 + r := by omega
        rw [hidx]
        by_cases hr : r % 2 = 0
        · simp only [hr, hpar, not_true_eq_false, ↓reduceIte]; grind
        · simp only [hr, hpar, not_false_eq_true, ↓reduceIte]; grind
    rw [hstep]
    obtain ⟨h1, h2⟩ := ih (k + 1)
    have hle := hanti k; grind

public theorem rt_leibniz_ratSum_rem (a : Nat → Rat) (hanti : ∀ j, a (j + 1) ≤ a j)
    (hnn : ∀ j, 0 ≤ a j) {k N : Nat} (hkN : k ≤ N) :
    (ratSum (fun j => (if j % 2 = 1 then (-1 : Rat) else 1) * a j) N -
      ratSum (fun j => (if j % 2 = 1 then (-1 : Rat) else 1) * a j) k).abs ≤ a k := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hkN
  have hshift :
      ratSum (fun j => (if j % 2 = 1 then (-1 : Rat) else 1) * a j) (k + m) -
        ratSum (fun j => (if j % 2 = 1 then (-1 : Rat) else 1) * a j) k =
      (if k % 2 = 1 then (-1 : Rat) else 1) *
        ratSum (fun i => (if i % 2 = 0 then (1 : Rat) else -1) * a (k + i)) m := by
    clear hkN
    induction m with
    | zero => simp [ratSum]; grind
    | succ r ih =>
      rw [Nat.add_succ, ratSum, ratSum, Rat.mul_add, ← ih]
      have hsign : (if (k + r) % 2 = 1 then (-1 : Rat) else 1) =
          (if k % 2 = 1 then (-1 : Rat) else 1) * (if r % 2 = 0 then (1 : Rat) else -1) := by
        by_cases hk : k % 2 = 1 <;> by_cases hr : r % 2 = 0
        · have : (k + r) % 2 = 1 := by omega
          simp [hk, hr, this]
        · have : ¬ (k + r) % 2 = 1 := by omega
          simp [hk, hr, this]; grind
        · have : ¬ (k + r) % 2 = 1 := by omega
          simp [hk, hr, this]
        · have : (k + r) % 2 = 1 := by omega
          simp [hk, hr, this]
      rw [hsign]; grind
  rw [hshift]
  obtain ⟨h0, hle⟩ := rt_ratSum_pair_nonneg a hanti hnn m k
  by_cases hk : k % 2 = 1
  · simp only [hk, ↓reduceIte]
    have hneg : (-1 : Rat) *
        ratSum (fun i => (if i % 2 = 0 then (1 : Rat) else -1) * a (k + i)) m =
        -(ratSum (fun i => (if i % 2 = 0 then (1 : Rat) else -1) * a (k + i)) m) := by grind
    rw [hneg, Rat.abs_neg, Rat.abs_of_nonneg h0]; exact hle
  · simp only [hk, ↓reduceIte, Rat.one_mul, Rat.abs_of_nonneg h0]; exact hle

public theorem rt_leibniz_ratSum_even_ge (a : Nat → Rat) (hanti : ∀ j, a (j + 1) ≤ a j)
    (hnn : ∀ j, 0 ≤ a j) {k N : Nat} (hk : k % 2 = 0) (hkN : k ≤ N) :
    ratSum (fun j => (if j % 2 = 1 then (-1 : Rat) else 1) * a j) k ≤
      ratSum (fun j => (if j % 2 = 1 then (-1 : Rat) else 1) * a j) N := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hkN
  have hshift :
      ratSum (fun j => (if j % 2 = 1 then (-1 : Rat) else 1) * a j) (k + m) -
        ratSum (fun j => (if j % 2 = 1 then (-1 : Rat) else 1) * a j) k =
      ratSum (fun i => (if i % 2 = 0 then (1 : Rat) else -1) * a (k + i)) m := by
    clear hkN
    induction m with
    | zero => simp [ratSum]; grind
    | succ r ih =>
      rw [Nat.add_succ, ratSum, ratSum, ← ih]
      have hsign : (if (k + r) % 2 = 1 then (-1 : Rat) else 1) =
          (if r % 2 = 0 then (1 : Rat) else -1) := by
        by_cases hr : r % 2 = 0
        · have : ¬ (k + r) % 2 = 1 := by omega
          simp [hr, this]
        · have : (k + r) % 2 = 1 := by omega
          simp [hr, this]
      rw [hsign]; grind
  have h0 := (rt_ratSum_pair_nonneg a hanti hnn m k).1
  grind

public theorem rt_leibniz_ratSum_zero_bounds (a : Nat → Rat) (hanti : ∀ j, a (j + 1) ≤ a j)
    (hnn : ∀ j, 0 ≤ a j) (N : Nat) :
    0 ≤ ratSum (fun j => (if j % 2 = 1 then (-1 : Rat) else 1) * a j) N ∧
    ratSum (fun j => (if j % 2 = 1 then (-1 : Rat) else 1) * a j) N ≤ a 0 := by
  have heq : ratSum (fun j => (if j % 2 = 1 then (-1 : Rat) else 1) * a j) N =
      ratSum (fun i => (if i % 2 = 0 then (1 : Rat) else -1) * a (0 + i)) N := by
    apply rt_ratSum_congr; intro i _
    rw [Nat.zero_add]
    by_cases hi : i % 2 = 0
    · simp [hi]
    · have : i % 2 = 1 := by omega
      simp [this]
  rw [heq]; exact rt_ratSum_pair_nonneg a hanti hnn N 0

/-! ## 3. Rational Density, Continuity Transfer, & Elementary `CReal` Helpers -/

public theorem rt_creal_approx_rat (x : CReal) (n : Nat) :
    ∃ q : Rat, CReal.ofRat (-twoPowInv n) ≤ x - CReal.ofRat q ∧
      x - CReal.ofRat q ≤ CReal.ofRat (twoPowInv n) := by
  obtain ⟨u, hu⟩ := Quotient.exists_rep x
  refine ⟨u.approx n, ?_⟩
  have hb : CReal.inBall x ⟨u.approx n, twoPowInv n, rt_twoPowInv_nonneg n⟩ := by
    rw [← hu]
    exact CReal.inBall_of_approx u _ fun m => by rw [Rat.add_comm]; exact u.regular m n
  exact ⟨by have := hb.1; grind, by have := hb.2; grind⟩

public theorem rt_creal_approx_rat_in {x : CReal} {lo hi : Rat}
    (hlo : CReal.ofRat lo ≤ x) (hhi : x ≤ CReal.ofRat hi) (n : Nat) :
    ∃ q : Rat, lo ≤ q ∧ q ≤ hi ∧
      CReal.ofRat (-twoPowInv n) ≤ x - CReal.ofRat q ∧
      x - CReal.ofRat q ≤ CReal.ofRat (twoPowInv n) := by
  have hlohi : lo ≤ hi := (CReal.ofRat_le_iff lo hi).mp (CReal.le_trans hlo hhi)
  obtain ⟨q0, h1, h2⟩ := rt_creal_approx_rat x n
  let q := clampRat lo hi q0
  refine ⟨q, ?_, ?_, ?_, ?_⟩
  · dsimp only [q, clampRat]; grind
  · dsimp only [q, clampRat]; grind
  · dsimp only [q, clampRat]
    by_cases hA : hi ≤ q0
    · have hm : min hi q0 = hi := by grind
      have hM : max lo hi = hi := by grind
      rw [hm, hM]
      have : (0 : Rat) ≤ twoPowInv n := rt_twoPowInv_nonneg n
      have hcr : (0 : CReal) ≤ CReal.ofRat (twoPowInv n) := (CReal.ofRat_le_iff 0 _).mpr this
      have hcr2 : CReal.ofRat hi ≤ CReal.ofRat q0 := (CReal.ofRat_le_iff _ _).mpr hA
      grind
    · have hm : min hi q0 = q0 := by grind
      rw [hm]
      by_cases hB : lo ≤ q0
      · have hM : max lo q0 = q0 := by grind
        rw [hM]; exact h1
      · have hM : max lo q0 = lo := by grind
        rw [hM]
        have : (0 : Rat) ≤ twoPowInv n := rt_twoPowInv_nonneg n
        have hcr : (0 : CReal) ≤ CReal.ofRat (twoPowInv n) := (CReal.ofRat_le_iff 0 _).mpr this
        grind
  · dsimp only [q, clampRat]
    by_cases hA : hi ≤ q0
    · have hm : min hi q0 = hi := by grind
      have hM : max lo hi = hi := by grind
      rw [hm, hM]
      have : (0 : Rat) ≤ twoPowInv n := rt_twoPowInv_nonneg n
      have hcr : (0 : CReal) ≤ CReal.ofRat (twoPowInv n) := (CReal.ofRat_le_iff 0 _).mpr this
      grind
    · have hm : min hi q0 = q0 := by grind
      rw [hm]
      by_cases hB : lo ≤ q0
      · have hM : max lo q0 = q0 := by grind
        rw [hM]; exact h2
      · have hM : max lo q0 = lo := by grind
        rw [hM]
        have hcr2 : CReal.ofRat q0 ≤ CReal.ofRat lo := (CReal.ofRat_le_iff _ _).mpr (by grind)
        grind

public theorem rt_creal_exists_nat_bound (x : CReal) :
    ∃ B : Nat, 1 ≤ B ∧ CReal.ofRat (-(B : Rat)) ≤ x ∧ x ≤ CReal.ofRat (B : Rat) := by
  obtain ⟨q, h1, h2⟩ := rt_creal_approx_rat x 0
  rw [rt_twoPowInv_zero] at h1 h2
  let B : Nat := q.num.natAbs + 2
  refine ⟨B, by omega, ?_, ?_⟩
  · have hq := (rt_rat_abs_le_iff.mp (rt_rat_abs_le_natAbs_num q)).1
    have hB : (B : Rat) = (q.num.natAbs : Rat) + 2 := by
      dsimp only [B]; rw [Rat.natCast_add]; rfl
    have hcr := (CReal.ofRat_le_iff (-(B : Rat)) (q - 1)).mpr (by grind)
    grind
  · have hq := (rt_rat_abs_le_iff.mp (rt_rat_abs_le_natAbs_num q)).2
    have hB : (B : Rat) = (q.num.natAbs : Rat) + 2 := by
      dsimp only [B]; rw [Rat.natCast_add]; rfl
    have hcr := (CReal.ofRat_le_iff (q + 1) (B : Rat)).mpr (by grind)
    grind

public theorem rt_creal_le_of_rat_le_box {f g : CReal → CReal} {lo hi Lf Lg : Rat}
    (hLf : 0 ≤ Lf) (hLg : 0 ≤ Lg)
    (hf : ∀ x y : CReal, ∀ δ : Rat, 0 ≤ δ →
      CReal.ofRat lo ≤ x → x ≤ CReal.ofRat hi →
      CReal.ofRat lo ≤ y → y ≤ CReal.ofRat hi →
      CReal.ofRat (-δ) ≤ x - y ∧ x - y ≤ CReal.ofRat δ →
      CReal.ofRat (-(Lf * δ)) ≤ f x - f y ∧ f x - f y ≤ CReal.ofRat (Lf * δ))
    (hg : ∀ x y : CReal, ∀ δ : Rat, 0 ≤ δ →
      CReal.ofRat lo ≤ x → x ≤ CReal.ofRat hi →
      CReal.ofRat lo ≤ y → y ≤ CReal.ofRat hi →
      CReal.ofRat (-δ) ≤ x - y ∧ x - y ≤ CReal.ofRat δ →
      CReal.ofRat (-(Lg * δ)) ≤ g x - g y ∧ g x - g y ≤ CReal.ofRat (Lg * δ))
    (hrat : ∀ q : Rat, lo ≤ q → q ≤ hi → f (CReal.ofRat q) ≤ g (CReal.ofRat q))
    {x : CReal} (hxlo : CReal.ofRat lo ≤ x) (hxhi : x ≤ CReal.ofRat hi) :
    f x ≤ g x := by
  apply CReal.le_of_forall_add_twoPowInv (C := Lf + Lg) (Rat.add_nonneg hLf hLg)
  intro n
  obtain ⟨q, hqlo, hqhi, h1, h2⟩ := rt_creal_approx_rat_in hxlo hxhi n
  have hql : CReal.ofRat lo ≤ CReal.ofRat q := (CReal.ofRat_le_iff _ _).mpr hqlo
  have hqh : CReal.ofRat q ≤ CReal.ofRat hi := (CReal.ofRat_le_iff _ _).mpr hqhi
  have hfn := (hf x (CReal.ofRat q) (twoPowInv n) (rt_twoPowInv_nonneg n)
    hxlo hxhi hql hqh ⟨h1, h2⟩).2
  have hgn := (hg x (CReal.ofRat q) (twoPowInv n) (rt_twoPowInv_nonneg n)
    hxlo hxhi hql hqh ⟨h1, h2⟩).1
  have hrq := hrat q hqlo hqhi
  have hsum : (Lf + Lg) * twoPowInv n = Lf * twoPowInv n + Lg * twoPowInv n := by grind
  rw [hsum, CReal.ofRat_add]
  have hgx : g (CReal.ofRat q) ≤ g x + CReal.ofRat (Lg * twoPowInv n) := by
    have hneg : -CReal.ofRat (Lg * twoPowInv n) ≤ g x - g (CReal.ofRat q) := by
      rwa [← CReal.ofRat_neg]
    have h1' := CReal.add_le_add_right (g (CReal.ofRat q) + CReal.ofRat (Lg * twoPowInv n)) hneg
    grind
  have hfx : f x ≤ f (CReal.ofRat q) + CReal.ofRat (Lf * twoPowInv n) := by
    have h1' := CReal.add_le_add_right (f (CReal.ofRat q)) hfn
    grind
  have hmid : f (CReal.ofRat q) + CReal.ofRat (Lf * twoPowInv n) ≤
      (g x + CReal.ofRat (Lg * twoPowInv n)) + CReal.ofRat (Lf * twoPowInv n) :=
    CReal.add_le_add_right _ (CReal.le_trans hrq hgx)
  have hfin := CReal.le_trans hfx hmid
  have hrearr : (g x + CReal.ofRat (Lg * twoPowInv n)) + CReal.ofRat (Lf * twoPowInv n) =
      g x + (CReal.ofRat (Lf * twoPowInv n) + CReal.ofRat (Lg * twoPowInv n)) := by
    rw [CReal.add_assoc, CReal.add_comm (CReal.ofRat (Lg * twoPowInv n))]
  rwa [hrearr] at hfin

public theorem rt_creal_eq_of_rat_eq_box {f g : CReal → CReal} {lo hi Lf Lg : Rat}
    (hLf : 0 ≤ Lf) (hLg : 0 ≤ Lg)
    (hf : ∀ x y : CReal, ∀ δ : Rat, 0 ≤ δ →
      CReal.ofRat lo ≤ x → x ≤ CReal.ofRat hi →
      CReal.ofRat lo ≤ y → y ≤ CReal.ofRat hi →
      CReal.ofRat (-δ) ≤ x - y ∧ x - y ≤ CReal.ofRat δ →
      CReal.ofRat (-(Lf * δ)) ≤ f x - f y ∧ f x - f y ≤ CReal.ofRat (Lf * δ))
    (hg : ∀ x y : CReal, ∀ δ : Rat, 0 ≤ δ →
      CReal.ofRat lo ≤ x → x ≤ CReal.ofRat hi →
      CReal.ofRat lo ≤ y → y ≤ CReal.ofRat hi →
      CReal.ofRat (-δ) ≤ x - y ∧ x - y ≤ CReal.ofRat δ →
      CReal.ofRat (-(Lg * δ)) ≤ g x - g y ∧ g x - g y ≤ CReal.ofRat (Lg * δ))
    (hrat : ∀ q : Rat, lo ≤ q → q ≤ hi → f (CReal.ofRat q) = g (CReal.ofRat q))
    {x : CReal} (hxlo : CReal.ofRat lo ≤ x) (hxhi : x ≤ CReal.ofRat hi) :
    f x = g x :=
  CReal.le_antisymm
    (rt_creal_le_of_rat_le_box hLf hLg hf hg (fun q h1 h2 => (hrat q h1 h2) ▸ CReal.le_refl _)
      hxlo hxhi)
    (rt_creal_le_of_rat_le_box hLg hLf hg hf (fun q h1 h2 => (hrat q h1 h2) ▸ CReal.le_refl _)
      hxlo hxhi)

public theorem rt_creal_inv_pos {x : CReal} (hx : (0 : CReal) < x) : (0 : CReal) < x⁻¹ := by
  cases CReal.le_total 0 x⁻¹ with
  | inl h =>
    refine ⟨h, fun h0 => ?_⟩
    have hc := CReal.mul_inv_cancel hx.2.symm
    rw [← h0, CReal.mul_zero] at hc
    exact CReal.one_ne_zero hc.symm
  | inr h =>
    have hm := CReal.mul_le_mul_of_nonneg_left h hx.1
    rw [CReal.mul_inv_cancel hx.2.symm, CReal.mul_zero] at hm
    exact absurd hm (fun hle =>
      CReal.one_ne_zero (CReal.le_antisymm hle CReal.zero_lt_one.1))

public theorem rt_creal_div_pos {a b : CReal} (ha : (0 : CReal) < a) (hb : (0 : CReal) < b) :
    (0 : CReal) < a / b := by
  rw [CReal.div_eq_mul_inv]
  have h := CReal.mul_lt_mul_of_pos_right ha (rt_creal_inv_pos hb)
  rwa [CReal.zero_mul] at h

public theorem rt_creal_mul_abs_bound {u v : CReal} {Bu Bv : CReal}
    (hu : -Bu ≤ u ∧ u ≤ Bu) (hv : -Bv ≤ v ∧ v ≤ Bv) :
    -(Bu * Bv) ≤ u * v ∧ u * v ≤ Bu * Bv := by
  have p1 := CReal.mul_nonneg (show 0 ≤ u + Bu by grind) (show 0 ≤ v + Bv by grind)
  have p2 := CReal.mul_nonneg (show 0 ≤ Bu - u by grind) (show 0 ≤ Bv - v by grind)
  have p3 := CReal.mul_nonneg (show 0 ≤ u + Bu by grind) (show 0 ≤ Bv - v by grind)
  have p4 := CReal.mul_nonneg (show 0 ≤ Bu - u by grind) (show 0 ≤ v + Bv by grind)
  exact ⟨by grind, by grind⟩

public theorem rt_creal_mul_sub_lip {a1 a2 b1 b2 A B : CReal}
    (ha : -A ≤ a1 ∧ a1 ≤ A) (hb : -B ≤ b2 ∧ b2 ≤ B)
    {da db : CReal}
    (hda : -da ≤ a1 - a2 ∧ a1 - a2 ≤ da) (hdb : -db ≤ b1 - b2 ∧ b1 - b2 ≤ db) :
    -(A * db + B * da) ≤ a1 * b1 - a2 * b2 ∧ a1 * b1 - a2 * b2 ≤ A * db + B * da := by
  have hsplit : a1 * b1 - a2 * b2 = a1 * (b1 - b2) + (a1 - a2) * b2 := by grind
  rw [hsplit]
  have m1 := rt_creal_mul_abs_bound ha hdb
  have m2 := rt_creal_mul_abs_bound hda hb
  exact ⟨by grind, by grind⟩

public theorem rt_cSqrt_zero : cSqrt 0 = 0 := by
  apply CReal.eq_of_sq_eq (cSqrt_nonneg 0) (CReal.le_refl 0)
  rw [cSqrt_mul_self (CReal.le_refl 0)]; grind

public theorem rt_cSqrt_one : cSqrt 1 = 1 := by
  apply CReal.eq_of_sq_eq (cSqrt_nonneg 1) CReal.zero_lt_one.1
  rw [cSqrt_mul_self CReal.zero_lt_one.1, CReal.mul_one]

public theorem rt_cSqrt_pos {x : CReal} (hx : (0 : CReal) < x) : (0 : CReal) < cSqrt x := by
  refine ⟨cSqrt_nonneg x, fun h0 => ?_⟩
  have hsq := cSqrt_mul_self hx.1
  rw [← h0, CReal.zero_mul] at hsq
  exact hx.2 hsq

public theorem rt_cSqrt_ge_one {x : CReal} (hx : 1 ≤ x) : 1 ≤ cSqrt x := by
  rcases CReal.le_total 1 (cSqrt x) with h | h
  · exact h
  · have hnn := cSqrt_nonneg x
    have hmul := CReal.mul_le_mul_of_nonneg_left h hnn
    have hmul2 := CReal.mul_le_mul_of_nonneg_right h CReal.zero_lt_one.1
    rw [cSqrt_mul_self (by grind), CReal.mul_one] at hmul
    rw [CReal.mul_one, CReal.mul_one] at hmul2
    have hx1 : x = 1 := CReal.le_antisymm (CReal.le_trans hmul hmul2) hx
    rw [hx1, rt_cSqrt_one]; exact CReal.le_refl 1

public theorem rt_cSqrt_mono {x y : CReal} (hx : 0 ≤ x) (hxy : x ≤ y) : cSqrt x ≤ cSqrt y := by
  rcases CReal.le_total (cSqrt x) (cSqrt y) with h | h
  · exact h
  · have hy : 0 ≤ y := CReal.le_trans hx hxy
    have h1 := CReal.mul_le_mul_of_nonneg_left h (cSqrt_nonneg y)
    have h2 := CReal.mul_le_mul_of_nonneg_right h (cSqrt_nonneg x)
    rw [cSqrt_mul_self hy] at h1; rw [cSqrt_mul_self hx] at h2
    have heq : x = y := CReal.le_antisymm hxy (CReal.le_trans h1 h2)
    rw [heq]; exact CReal.le_refl _

public theorem rt_bernoulli_creal {d : CReal} (hd : 0 ≤ d) (n : Nat) :
    1 + (n : CReal) * d ≤ (1 + d) ^ n := by
  induction n with
  | zero =>
    change 1 + CReal.ofRat 0 * d ≤ 1
    rw [CReal.ofRat_zero, CReal.zero_mul, CReal.add_zero]; exact CReal.le_refl 1
  | succ k ih =>
    have hpow : (1 + d) ^ (k + 1) = (1 + d) * (1 + d) ^ k := rfl
    have hcast : ((k + 1 : Nat) : CReal) = (k : CReal) + 1 := by
      change CReal.ofRat ((k + 1 : Nat) : Rat) = CReal.ofRat (k : Rat) + CReal.ofRat 1
      rw [Rat.natCast_add, CReal.ofRat_add]; rfl
    rw [hpow, hcast]
    have h1 := CReal.mul_le_mul_of_nonneg_left ih (show 0 ≤ 1 + d by grind)
    have h2 : 0 ≤ (k : CReal) * (d * d) :=
      CReal.mul_nonneg ((CReal.ofRat_le_iff 0 _).mpr Rat.natCast_nonneg) (CReal.sq_nonneg d)
    grind

/-! ## 4. Euler Quadratic-Increment Constancy & Local-Derivative Lipschitz -/

public theorem rt_const_of_quad_inc {F : CReal → CReal} {lo hi C : Rat} (hC : 0 ≤ C)
    (hstep : ∀ a b : Rat, lo ≤ a → a ≤ b → b ≤ hi →
      CReal.ofRat (-(C * (b - a) * (b - a))) ≤ F (CReal.ofRat b) - F (CReal.ofRat a) ∧
      F (CReal.ofRat b) - F (CReal.ofRat a) ≤ CReal.ofRat (C * (b - a) * (b - a)))
    {x : Rat} (hx1 : lo ≤ x) (hx2 : x ≤ hi) :
    F (CReal.ofRat x) = F (CReal.ofRat lo) := by
  have hdx : 0 ≤ x - lo := by grind
  have h2inv : ∀ n : Nat, (2 : Rat) ^ n * twoPowInv n = 1 := fun n => by
    simpa [Nat.zero_add, rt_twoPowInv_zero] using rt_twoPowInv_mul_pow n 0
  have hpowN : ∀ n : Nat, ∀ k : Nat, k ≤ 2 ^ n →
      let h := (x - lo) * twoPowInv n
      CReal.ofRat (-((k : Rat) * (C * h * h))) ≤
        F (CReal.ofRat (lo + (k : Rat) * h)) - F (CReal.ofRat lo) ∧
      F (CReal.ofRat (lo + (k : Rat) * h)) - F (CReal.ofRat lo) ≤
        CReal.ofRat ((k : Rat) * (C * h * h)) := by
    intro n k hk
    induction k with
    | zero =>
      have h0 : ((0 : Nat) : Rat) = 0 := rfl
      have h1 : lo + ((0 : Nat) : Rat) * ((x - lo) * twoPowInv n) = lo := by rw [h0]; grind
      have h2 : ((0 : Nat) : Rat) *
          (C * ((x - lo) * twoPowInv n) * ((x - lo) * twoPowInv n)) = 0 := by
        rw [h0]; grind
      dsimp only; rw [h1, h2, Rat.neg_zero, CReal.sub_self, CReal.ofRat_zero]
      exact ⟨CReal.le_refl _, CReal.le_refl _⟩
    | succ j ih =>
      obtain ⟨ihLo, ihHi⟩ := ih (by omega)
      dsimp only at ihLo ihHi ⊢
      let h := (x - lo) * twoPowInv n
      have hhNn : 0 ≤ h := Rat.mul_nonneg hdx (rt_twoPowInv_nonneg n)
      have hsucc : ((j + 1 : Nat) : Rat) = (j : Rat) + 1 := by rw [Rat.natCast_add]; rfl
      have haLo : lo ≤ lo + (j : Rat) * h := by
        have := Rat.mul_nonneg (Rat.natCast_nonneg (a := j)) hhNn; grind
      have hab : lo + (j : Rat) * h ≤ lo + ((j + 1 : Nat) : Rat) * h := by
        rw [hsucc, Rat.add_mul, Rat.one_mul]; grind
      have hbHi : lo + ((j + 1 : Nat) : Rat) * h ≤ hi := by
        have hle1 : ((j + 1 : Nat) : Rat) * twoPowInv n ≤ 1 := by
          have h1 : ((j + 1 : Nat) : Rat) ≤ (2 : Rat) ^ n := by
            have := Rat.natCast_le_natCast.mpr hk; rwa [Rat.natCast_pow] at this
          have h2 := Rat.mul_le_mul_of_nonneg_right h1 (rt_twoPowInv_nonneg n)
          rwa [h2inv n] at h2
        have hmul := Rat.mul_le_mul_of_nonneg_left hle1 hdx
        have heq : ((j + 1 : Nat) : Rat) * h =
            (x - lo) * (((j + 1 : Nat) : Rat) * twoPowInv n) := by dsimp only [h]; grind
        rw [heq]; grind
      have hdiff : (lo + ((j + 1 : Nat) : Rat) * h) - (lo + (j : Rat) * h) = h := by
        rw [hsucc, Rat.add_mul, Rat.one_mul]; grind
      obtain ⟨hsLo, hsHi⟩ := hstep _ _ haLo hab hbHi
      rw [hdiff] at hsLo hsHi
      have hcast : ((j + 1 : Nat) : Rat) * (C * h * h) =
          (j : Rat) * (C * h * h) + (C * h * h) := by rw [hsucc]; grind
      rw [hcast]; grind
  have hfin : ∀ n : Nat,
      CReal.ofRat (-(C * (x - lo) * (x - lo) * twoPowInv n)) ≤
        F (CReal.ofRat x) - F (CReal.ofRat lo) ∧
      F (CReal.ofRat x) - F (CReal.ofRat lo) ≤
        CReal.ofRat (C * (x - lo) * (x - lo) * twoPowInv n) := fun n => by
    have h0 := hpowN n (2 ^ n) (Nat.le_refl _)
    dsimp only at h0
    have h2cast : ((2 ^ n : Nat) : Rat) = (2 : Rat) ^ n := by rw [Rat.natCast_pow]; rfl
    have hxEq : lo + ((2 ^ n : Nat) : Rat) * ((x - lo) * twoPowInv n) = x := by
      rw [h2cast]
      have : (2 : Rat) ^ n * ((x - lo) * twoPowInv n) =
          (x - lo) * ((2 : Rat) ^ n * twoPowInv n) := by grind
      rw [this, h2inv n]; grind
    have hbdEq : ((2 ^ n : Nat) : Rat) *
        (C * ((x - lo) * twoPowInv n) * ((x - lo) * twoPowInv n)) =
        C * (x - lo) * (x - lo) * twoPowInv n := by
      rw [h2cast]
      have : (2 : Rat) ^ n * (C * ((x - lo) * twoPowInv n) * ((x - lo) * twoPowInv n)) =
          ((2 : Rat) ^ n * twoPowInv n) * (C * (x - lo) * (x - lo) * twoPowInv n) := by grind
      rw [this, h2inv n, Rat.one_mul]
    rw [hxEq, hbdEq] at h0; exact h0
  exact CReal.le_antisymm
    (CReal.le_of_forall_add_twoPowInv (C := C * (x - lo) * (x - lo))
      (Rat.mul_nonneg (Rat.mul_nonneg hC hdx) hdx) fun n => by have := (hfin n).2; grind)
    (CReal.le_of_forall_add_twoPowInv (C := C * (x - lo) * (x - lo))
      (Rat.mul_nonneg (Rat.mul_nonneg hC hdx) hdx) fun n => by have := (hfin n).1; grind)

public theorem rt_lip_of_local_deriv {F : CReal → CReal} {lo hi L C : Rat} (hC : 0 ≤ C)
    (hstep : ∀ a b : Rat, lo ≤ a → a ≤ b → b ≤ hi →
      CReal.ofRat (-(L * (b - a) + C * (b - a) * (b - a))) ≤
        F (CReal.ofRat b) - F (CReal.ofRat a) ∧
      F (CReal.ofRat b) - F (CReal.ofRat a) ≤
        CReal.ofRat (L * (b - a) + C * (b - a) * (b - a)))
    {a b : Rat} (ha : lo ≤ a) (hab : a ≤ b) (hb : b ≤ hi) :
    CReal.ofRat (-(L * (b - a))) ≤ F (CReal.ofRat b) - F (CReal.ofRat a) ∧
    F (CReal.ofRat b) - F (CReal.ofRat a) ≤ CReal.ofRat (L * (b - a)) := by
  have hdx : 0 ≤ b - a := by grind
  have h2inv : ∀ n : Nat, (2 : Rat) ^ n * twoPowInv n = 1 := fun n => by
    simpa [Nat.zero_add, rt_twoPowInv_zero] using rt_twoPowInv_mul_pow n 0
  have hpowN : ∀ n : Nat, ∀ k : Nat, k ≤ 2 ^ n →
      let h := (b - a) * twoPowInv n
      CReal.ofRat (-((k : Rat) * (L * h + C * h * h))) ≤
        F (CReal.ofRat (a + (k : Rat) * h)) - F (CReal.ofRat a) ∧
      F (CReal.ofRat (a + (k : Rat) * h)) - F (CReal.ofRat a) ≤
        CReal.ofRat ((k : Rat) * (L * h + C * h * h)) := by
    intro n k hk
    induction k with
    | zero =>
      have h0 : ((0 : Nat) : Rat) = 0 := rfl
      have h1 : a + ((0 : Nat) : Rat) * ((b - a) * twoPowInv n) = a := by rw [h0]; grind
      have h2 : ((0 : Nat) : Rat) *
          (L * ((b - a) * twoPowInv n) +
            C * ((b - a) * twoPowInv n) * ((b - a) * twoPowInv n)) = 0 := by rw [h0]; grind
      dsimp only; rw [h1, h2, Rat.neg_zero, CReal.sub_self, CReal.ofRat_zero]
      exact ⟨CReal.le_refl _, CReal.le_refl _⟩
    | succ j ih =>
      obtain ⟨ihLo, ihHi⟩ := ih (by omega)
      dsimp only at ihLo ihHi ⊢
      let h := (b - a) * twoPowInv n
      have hhNn : 0 ≤ h := Rat.mul_nonneg hdx (rt_twoPowInv_nonneg n)
      have hsucc : ((j + 1 : Nat) : Rat) = (j : Rat) + 1 := by rw [Rat.natCast_add]; rfl
      have haLo : lo ≤ a + (j : Rat) * h := by
        have := Rat.mul_nonneg (Rat.natCast_nonneg (a := j)) hhNn; grind
      have hjab : a + (j : Rat) * h ≤ a + ((j + 1 : Nat) : Rat) * h := by
        rw [hsucc, Rat.add_mul, Rat.one_mul]; grind
      have hbHi : a + ((j + 1 : Nat) : Rat) * h ≤ hi := by
        have hle1 : ((j + 1 : Nat) : Rat) * twoPowInv n ≤ 1 := by
          have h1 : ((j + 1 : Nat) : Rat) ≤ (2 : Rat) ^ n := by
            have := Rat.natCast_le_natCast.mpr hk; rwa [Rat.natCast_pow] at this
          have h2 := Rat.mul_le_mul_of_nonneg_right h1 (rt_twoPowInv_nonneg n)
          rwa [h2inv n] at h2
        have hmul := Rat.mul_le_mul_of_nonneg_left hle1 hdx
        have heq : ((j + 1 : Nat) : Rat) * h =
            (b - a) * (((j + 1 : Nat) : Rat) * twoPowInv n) := by dsimp only [h]; grind
        rw [heq]; grind
      have hdiff : (a + ((j + 1 : Nat) : Rat) * h) - (a + (j : Rat) * h) = h := by
        rw [hsucc, Rat.add_mul, Rat.one_mul]; grind
      obtain ⟨hsLo, hsHi⟩ := hstep _ _ haLo hjab hbHi
      rw [hdiff] at hsLo hsHi
      have hcast : ((j + 1 : Nat) : Rat) * (L * h + C * h * h) =
          (j : Rat) * (L * h + C * h * h) + (L * h + C * h * h) := by rw [hsucc]; grind
      rw [hcast]
      have hsumLo : CReal.ofRat (-((j : Rat) * (L * h + C * h * h) + (L * h + C * h * h))) =
          CReal.ofRat (-((j : Rat) * (L * h + C * h * h))) +
            CReal.ofRat (-(L * h + C * h * h)) := by
        rw [← CReal.ofRat_add]; congr 1; grind
      have hsumHi : CReal.ofRat ((j : Rat) * (L * h + C * h * h) + (L * h + C * h * h)) =
          CReal.ofRat ((j : Rat) * (L * h + C * h * h)) + CReal.ofRat (L * h + C * h * h) :=
        CReal.ofRat_add _ _
      have htel : F (CReal.ofRat (a + ((j + 1 : Nat) : Rat) * h)) - F (CReal.ofRat a) =
          (F (CReal.ofRat (a + (j : Rat) * h)) - F (CReal.ofRat a)) +
          (F (CReal.ofRat (a + ((j + 1 : Nat) : Rat) * h)) -
            F (CReal.ofRat (a + (j : Rat) * h))) := by grind
      rw [hsumLo, hsumHi, htel]
      exact ⟨CReal.le_trans (CReal.add_le_add_right _ ihLo) (CReal.add_le_add_left _ hsLo),
             CReal.le_trans (CReal.add_le_add_right _ ihHi) (CReal.add_le_add_left _ hsHi)⟩
  have hfin : ∀ n : Nat,
      CReal.ofRat (-(L * (b - a) + C * (b - a) * (b - a) * twoPowInv n)) ≤
        F (CReal.ofRat b) - F (CReal.ofRat a) ∧
      F (CReal.ofRat b) - F (CReal.ofRat a) ≤
        CReal.ofRat (L * (b - a) + C * (b - a) * (b - a) * twoPowInv n) := fun n => by
    have h0 := hpowN n (2 ^ n) (Nat.le_refl _)
    dsimp only at h0
    have h2cast : ((2 ^ n : Nat) : Rat) = (2 : Rat) ^ n := by rw [Rat.natCast_pow]; rfl
    have hbEq : a + ((2 ^ n : Nat) : Rat) * ((b - a) * twoPowInv n) = b := by
      rw [h2cast]
      have : (2 : Rat) ^ n * ((b - a) * twoPowInv n) =
          (b - a) * ((2 : Rat) ^ n * twoPowInv n) := by grind
      rw [this, h2inv n]; grind
    have hbdEq : ((2 ^ n : Nat) : Rat) *
        (L * ((b - a) * twoPowInv n) +
          C * ((b - a) * twoPowInv n) * ((b - a) * twoPowInv n)) =
        L * (b - a) + C * (b - a) * (b - a) * twoPowInv n := by
      rw [h2cast]
      have h1 : (2 : Rat) ^ n * (L * ((b - a) * twoPowInv n)) =
          L * (b - a) * ((2 : Rat) ^ n * twoPowInv n) := by grind
      have h2 : (2 : Rat) ^ n * (C * ((b - a) * twoPowInv n) * ((b - a) * twoPowInv n)) =
          ((2 : Rat) ^ n * twoPowInv n) * (C * (b - a) * (b - a) * twoPowInv n) := by grind
      rw [Rat.mul_add, h1, h2, h2inv n, Rat.mul_one, Rat.one_mul]
    rw [hbEq, hbdEq] at h0; exact h0
  constructor
  · apply CReal.le_of_forall_add_twoPowInv (C := C * (b - a) * (b - a))
      (Rat.mul_nonneg (Rat.mul_nonneg hC hdx) hdx)
    intro n; have := (hfin n).1; grind
  · apply CReal.le_of_forall_add_twoPowInv (C := C * (b - a) * (b - a))
      (Rat.mul_nonneg (Rat.mul_nonneg hC hdx) hdx)
    intro n; have := (hfin n).2; grind

/-! ## 5. General Cauchy-Product Tail Bound & Factorial Binomial Theorem -/

public theorem rtCauchyTri_eq_iter (a b : Nat → Rat) (N : Nat) :
    rtCauchyTri a b N = ratSum (fun i => a i * ratSum b (N - i)) N := by
  induction N with
  | zero => rfl
  | succ k ih =>
    unfold rtCauchyTri at ih ⊢
    rw [ratSum, ih]
    have hsplit : ratSum (fun i => a i * ratSum b (k + 1 - i)) (k + 1) =
        ratSum (fun i => a i * ratSum b (k - i)) k +
        (ratSum (fun i => a i * b (k - i)) k + a k * b 0) := by
      rw [ratSum, show k + 1 - k = 1 by omega]
      have h1 : ratSum b 1 = b 0 := by simp [ratSum]; grind
      rw [h1]
      have h2 : ratSum (fun i => a i * ratSum b (k + 1 - i)) k =
          ratSum (fun i => a i * ratSum b (k - i) + a i * b (k - i)) k := by
        apply rt_ratSum_congr; intro i hi
        have hsub : k + 1 - i = (k - i) + 1 := by omega
        rw [hsub, ratSum, Rat.mul_add]
      rw [h2, rt_ratSum_add]; grind
    rw [hsplit, ratSum, show k - k = 0 by omega]

public theorem rt_cauchy_prod_bound {a b A B : Nat → Rat}
    (ha : ∀ i, (a i).abs ≤ A i) (hb : ∀ j, (b j).abs ≤ B j) (N : Nat) :
    (ratSum a N * ratSum b N - rtCauchyTri a b N).abs ≤
      rtCauchyTri A B (2 * N) - rtCauchyTri A B N := by
  have hA : ∀ i, 0 ≤ A i := fun i => Rat.le_trans Rat.abs_nonneg (ha i)
  have hB : ∀ j, 0 ≤ B j := fun j => Rat.le_trans Rat.abs_nonneg (hb j)
  have hprod : ∀ f g : Nat → Rat, ratSum f N * ratSum g N =
      ratSum (fun i => f i * ratSum g N) N := fun f g => by
    rw [Rat.mul_comm, ← rt_ratSum_scale]
    apply rt_ratSum_congr; intro i _; exact Rat.mul_comm _ _
  have hdiff : ratSum a N * ratSum b N - rtCauchyTri a b N =
      ratSum (fun i => a i * (ratSum b N - ratSum b (N - i))) N := by
    rw [hprod a b, rtCauchyTri_eq_iter, ← rt_ratSum_sub]
    apply rt_ratSum_congr; intro i _; grind
  rw [hdiff]
  have hstep1 : (ratSum (fun i => a i * (ratSum b N - ratSum b (N - i))) N).abs ≤
      ratSum (fun i => A i * (ratSum B N - ratSum B (N - i))) N := by
    apply rt_ratSum_abs_le; intro i _
    rw [rt_rat_abs_mul]
    have htail := rt_ratSum_sub_abs_le b B hb (show N - i ≤ N by omega)
    exact Rat.le_trans (Rat.mul_le_mul_of_nonneg_right (ha i) Rat.abs_nonneg)
      (Rat.mul_le_mul_of_nonneg_left htail (hA i))
  have hstep2 : ratSum (fun i => A i * (ratSum B N - ratSum B (N - i))) N =
      ratSum (fun i => A i * ratSum B N) N - rtCauchyTri A B N := by
    rw [rtCauchyTri_eq_iter, ← rt_ratSum_sub]
    apply rt_ratSum_congr; intro i _; grind
  have hstep3 : ratSum (fun i => A i * ratSum B N) N ≤ rtCauchyTri A B (2 * N) := by
    rw [rtCauchyTri_eq_iter]
    have hle1 : ratSum (fun i => A i * ratSum B N) N ≤
        ratSum (fun i => A i * ratSum B (2 * N - i)) N := by
      apply rt_ratSum_le_ratSum; intro i hi
      exact Rat.mul_le_mul_of_nonneg_left
        (rt_ratSum_mono_index hB (by omega)) (hA i)
    have hle2 : ratSum (fun i => A i * ratSum B (2 * N - i)) N ≤
        ratSum (fun i => A i * ratSum B (2 * N - i)) (2 * N) :=
      rt_ratSum_mono_index (fun i => Rat.mul_nonneg (hA i) (rt_ratSum_nonneg fun _ _ => hB _))
        (by omega)
    exact Rat.le_trans hle1 hle2
  grind

public theorem rt_binom_fact (p q : Rat) (n : Nat) :
    (p + q) ^ n / (natFact n : Rat) =
      ratSum (fun i => (p ^ i / (natFact i : Rat)) *
        (q ^ (n - i) / (natFact (n - i) : Rat))) (n + 1) := by
  induction n with
  | zero =>
    simp only [Rat.pow_zero, natFact, Nat.sub_zero, ratSum, Rat.zero_add]
    have h1 : ((1 : Nat) : Rat) = 1 := rfl
    rw [h1]; grind
  | succ k ih =>
    have hne_k1 : ((k + 1 : Nat) : Rat) ≠ 0 := Rat.ne_of_gt (Rat.natCast_pos.mpr (Nat.succ_pos k))
    have hlhs : (p + q) ^ (k + 1) / (natFact (k + 1) : Rat) =
        ((p + q) / ((k + 1 : Nat) : Rat)) * ((p + q) ^ k / (natFact k : Rat)) := by
      rw [Rat.pow_succ, natFact, Rat.natCast_mul, Rat.div_def, Rat.div_def, Rat.div_def,
        Rat.inv_mul_rev]; grind
    rw [hlhs, ih]
    -- Multiply both sides by `(k + 1)` via `Rat.mul_left_cancel` or direct algebraic identity
    have hmul_eq : ((k + 1 : Nat) : Rat) *
        ratSum (fun i => (p ^ i / (natFact i : Rat)) *
          (q ^ (k + 1 - i) / (natFact (k + 1 - i) : Rat))) (k + 2) =
        (p + q) * ratSum (fun i => (p ^ i / (natFact i : Rat)) *
          (q ^ (k - i) / (natFact (k - i) : Rat))) (k + 1) := by
      have hterm : ∀ i ≤ k + 1,
          ((k + 1 : Nat) : Rat) * ((p ^ i / (natFact i : Rat)) *
            (q ^ (k + 1 - i) / (natFact (k + 1 - i) : Rat))) =
          (if i = 0 then 0 else p * (p ^ (i - 1) / (natFact (i - 1) : Rat)) *
            (q ^ (k + 1 - i) / (natFact (k + 1 - i) : Rat))) +
          (if i = k + 1 then 0 else q * (p ^ i / (natFact i : Rat)) *
            (q ^ (k - i) / (natFact (k - i) : Rat))) := by
        intro i hi
        have hk1 : ((k + 1 : Nat) : Rat) = (i : Rat) + ((k + 1 - i : Nat) : Rat) := by
          rw [← Rat.natCast_add]; congr 1; omega
        rw [hk1, Rat.add_mul]
        congr 1
        · cases i with
          | zero => simp
          | succ j =>
            simp only [Nat.add_eq_zero_iff, Nat.one_ne_zero, and_false, ↓reduceIte,
              Nat.add_sub_cancel]
            have hjne : ((j + 1 : Nat) : Rat) ≠ 0 :=
              Rat.ne_of_gt (Rat.natCast_pos.mpr (Nat.succ_pos j))
            have h1 : ((j + 1 : Nat) : Rat) * (p ^ (j + 1) / (natFact (j + 1) : Rat)) =
                p * (p ^ j / (natFact j : Rat)) := by
              rw [Rat.pow_succ, natFact, Rat.natCast_mul, Rat.div_def, Rat.div_def, Rat.inv_mul_rev]
              have := Rat.mul_inv_cancel ((j + 1 : Nat) : Rat) hjne; grind
            rw [← Rat.mul_assoc, h1]
        · by_cases hik : i = k + 1
          · subst hik; simp
          · simp only [hik, ↓reduceIte]
            have hm : k + 1 - i = (k - i) + 1 := by omega
            rw [hm]
            have hmne : (((k - i) + 1 : Nat) : Rat) ≠ 0 :=
              Rat.ne_of_gt (Rat.natCast_pos.mpr (Nat.succ_pos _))
            have h1 : (((k - i) + 1 : Nat) : Rat) *
                (q ^ ((k - i) + 1) / (natFact ((k - i) + 1) : Rat)) =
                q * (q ^ (k - i) / (natFact (k - i) : Rat)) := by
              rw [Rat.pow_succ, natFact, Rat.natCast_mul, Rat.div_def, Rat.div_def, Rat.inv_mul_rev]
              have := Rat.mul_inv_cancel (((k - i) + 1 : Nat) : Rat) hmne; grind
            grind
      rw [← rt_ratSum_scale]
      have h1 := rt_ratSum_congr (n := k + 2) (fun i hi => hterm i (by omega))
      rw [h1, rt_ratSum_add]
      have hS1 : ratSum (fun i => if i = 0 then 0 else
            p * (p ^ (i - 1) / (natFact (i - 1) : Rat)) *
              (q ^ (k + 1 - i) / (natFact (k + 1 - i) : Rat))) (k + 2) =
          p * ratSum (fun j => (p ^ j / (natFact j : Rat)) *
            (q ^ (k - j) / (natFact (k - j) : Rat))) (k + 1) := by
        rw [← rt_ratSum_scale]
        have hshift : ∀ (f : Nat → Rat) (m : Nat),
            ratSum (fun i => if i = 0 then 0 else f (i - 1)) (m + 1) = ratSum f m := by
          intro f m; induction m with
          | zero => simp [ratSum]; grind
          | succ r ihr => rw [ratSum, ihr, ratSum]; simp
        have hrew : ratSum (fun i => if i = 0 then 0 else
              p * (p ^ (i - 1) / (natFact (i - 1) : Rat)) *
                (q ^ (k + 1 - i) / (natFact (k + 1 - i) : Rat))) (k + 2) =
            ratSum (fun i => if i = 0 then 0 else
              p * (p ^ (i - 1) / (natFact (i - 1) : Rat)) *
                (q ^ (k - (i - 1)) / (natFact (k - (i - 1)) : Rat))) (k + 2) := by
          apply rt_ratSum_congr; intro i _
          by_cases hi : i = 0
          · simp [hi]
          · simp only [hi, ↓reduceIte, show k + 1 - i = k - (i - 1) by omega]
        rw [hrew, hshift (fun j => p * (p ^ j / (natFact j : Rat)) *
          (q ^ (k - j) / (natFact (k - j) : Rat))) (k + 1)]
        apply rt_ratSum_congr; intro j _; grind
      have hS2 : ratSum (fun i => if i = k + 1 then 0 else
            q * (p ^ i / (natFact i : Rat)) *
              (q ^ (k - i) / (natFact (k - i) : Rat))) (k + 2) =
          q * ratSum (fun i => (p ^ i / (natFact i : Rat)) *
            (q ^ (k - i) / (natFact (k - i) : Rat))) (k + 1) := by
        rw [ratSum]; simp only [↓reduceIte, Rat.add_zero, ← rt_ratSum_scale]
        apply rt_ratSum_congr; intro i hi
        have hne : i ≠ k + 1 := by omega
        simp only [hne, ↓reduceIte]; grind
      rw [hS1, hS2]; grind
    have h2 := congrArg ((((k + 1 : Nat) : Rat)⁻¹) * ·) hmul_eq
    have hc := Rat.inv_mul_cancel ((k + 1 : Nat) : Rat) hne_k1
    rw [Rat.div_def]; grind

#assert_std3 rt_inBall_of_ratSum_tail
#assert_std3 rt_leibniz_ratSum_rem
#assert_std3 rt_creal_eq_of_rat_eq_box
#assert_std3 rt_const_of_quad_inc
#assert_std3 rt_lip_of_local_deriv
#assert_std3 rt_cauchy_prod_bound
#assert_std3 rt_binom_fact

end LeanQbe.T.Examples.Flint.Proofs
