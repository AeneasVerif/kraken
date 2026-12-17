/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Flint.Ref.Real
public import LeanQbe.T.Examples.Flint.Proofs.RealAlgebra
public import LeanQbe.T.Examples.Flint.Proofs.RealGrind
import Init.Data.Rat.Lemmas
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

private theorem r_lt_of_lt_of_le {a b c : Rat} (h1 : a < b) (h2 : b ≤ c) : a < c :=
  Rat.lt_of_le_of_ne (Rat.le_trans (Rat.le_of_lt h1) h2) fun heq => Rat.not_le.mpr h1 (heq ▸ h2)
private theorem r_add_le {a b c d : Rat} (h1 : a ≤ b) (h2 : c ≤ d) : a + c ≤ b + d :=
  Rat.le_trans (Rat.add_le_add_right.mpr h1) (Rat.add_le_add_left.mpr h2)
private theorem r_neg_nonneg {a : Rat} (h : a ≤ 0) : 0 ≤ -a := Rat.neg_zero ▸ Rat.neg_le_neg h
private theorem r_neg_le_of_nonneg {a b : Rat} (ha : 0 ≤ a) (hb : 0 ≤ b) : -b ≤ a :=
  Rat.le_trans (Rat.neg_zero ▸ Rat.neg_le_neg hb) ha
private theorem r_sub_zero (a : Rat) : a - 0 = a := by
  rw [Rat.sub_eq_add_neg, Rat.neg_zero, Rat.add_zero]
private theorem r_zero_sub (a : Rat) : 0 - a = -a := by rw [Rat.sub_eq_add_neg, Rat.zero_add]
private theorem r_neg_sub (a b : Rat) : -(a - b) = b - a := by
  rw [Rat.sub_eq_add_neg, Rat.neg_add, Rat.neg_neg, Rat.add_comm, ← Rat.sub_eq_add_neg]
private theorem r_sub_mul (a b c : Rat) : (a - b) * c = a * c - b * c := by
  rw [Rat.sub_eq_add_neg, Rat.add_mul, Rat.neg_mul, ← Rat.sub_eq_add_neg]
private theorem r_mul_sub (a b c : Rat) : a * (b - c) = a * b - a * c := by
  rw [Rat.sub_eq_add_neg, Rat.mul_add, Rat.mul_neg, ← Rat.sub_eq_add_neg]
private theorem r_sub_nonneg {a b : Rat} (h : a ≤ b) : 0 ≤ b - a := by
  have h1 := Rat.add_le_add_right (c := -a).mpr h
  rwa [Rat.add_neg_cancel, ← Rat.sub_eq_add_neg] at h1
private theorem r_le_of_sub_nonneg {a b : Rat} (h : 0 ≤ b - a) : a ≤ b := by
  have h1 := Rat.add_le_add_right (c := a).mpr h
  rwa [Rat.zero_add, Rat.sub_eq_add_neg, Rat.add_assoc, Rat.neg_add_cancel, Rat.add_zero] at h1
private theorem r_sub_le_sub {a b c d : Rat} (h1 : a ≤ b) (h2 : c ≤ d) : a - d ≤ b - c := by
  rw [Rat.sub_eq_add_neg, Rat.sub_eq_add_neg]; exact r_add_le h1 (Rat.neg_le_neg h2)
private theorem r_self_le_add {a b : Rat} (hb : 0 ≤ b) : a ≤ a + b := by
  have h := Rat.add_le_add_left (a := 0) (b := b) (c := a) |>.mpr hb; rwa [Rat.add_zero] at h
private theorem r_sub_le_self {a b : Rat} (hb : 0 ≤ b) : a - b ≤ a := by
  have h := r_sub_le_sub (Rat.le_refl (a := a)) hb; rwa [r_sub_zero] at h
private theorem r_le_add_of_sub_le {a b c : Rat} (h : a - b ≤ c) : a ≤ b + c := by
  have h1 := Rat.add_le_add_left (c := b).mpr h
  rwa [Rat.sub_eq_add_neg, show b + (a + -b) = a + (b + -b) by ac_rfl,
    Rat.add_neg_cancel, Rat.add_zero] at h1
private theorem r_sub_add_cancel (a b : Rat) : a - b + b = a := by
  rw [Rat.sub_eq_add_neg, Rat.add_assoc, Rat.neg_add_cancel, Rat.add_zero]
private theorem r_add_sub_cancel (a b : Rat) : a + (b - a) = b := by
  rw [Rat.add_comm, r_sub_add_cancel]
private theorem r_sub_add_sub (a b c : Rat) : (a - b) + (b - c) = a - c := by
  rw [Rat.sub_eq_add_neg, Rat.sub_eq_add_neg, Rat.sub_eq_add_neg,
    show a + -b + (b + -c) = a + (-b + b) + -c by ac_rfl, Rat.neg_add_cancel, Rat.add_zero]
private theorem r_add_sub_add (a b c d : Rat) : (a + b) - (c + d) = (a - c) + (b - d) := by
  rw [Rat.sub_eq_add_neg, Rat.neg_add, Rat.sub_eq_add_neg, Rat.sub_eq_add_neg]; ac_rfl
private theorem r_sub_add_eq (a b c : Rat) : (a + b) - c = (a - c) + b := by
  rw [Rat.sub_eq_add_neg, Rat.sub_eq_add_neg]; ac_rfl
private theorem r_inv_one : (1 : Rat)⁻¹ = 1 := by
  have h := Rat.mul_inv_cancel (1 : Rat) (by decide); rwa [Rat.one_mul] at h
private theorem r_div_one (a : Rat) : a / 1 = a := by rw [Rat.div_def, r_inv_one, Rat.mul_one]
private theorem r_nadd (a b c : Nat) (h : (a + b == c) = true) :
    OfNat.ofNat (α := Rat) a + OfNat.ofNat b = OfNat.ofNat c := by
  change (a : Rat) + (b : Rat) = (c : Rat); rw [← Rat.natCast_add, beq_iff_eq.mp h]
private theorem r_two_mul (x : Rat) : 2 * x = x + x := by
  rw [← r_nadd 1 1 2 rfl, Rat.add_mul, Rat.one_mul]
private theorem r_le_max_left (a b : Rat) : a ≤ max a b := by
  change a ≤ if a ≤ b then b else a; split; assumption; exact Rat.le_refl
private theorem r_max_le {a b c : Rat} (ha : a ≤ c) (hb : b ≤ c) : max a b ≤ c := by
  change (if a ≤ b then b else a) ≤ c; split <;> assumption
private theorem r_min_le_left (a b : Rat) : min a b ≤ a := by
  change (if a ≤ b then a else b) ≤ a; split; exact Rat.le_refl
  rename_i h; exact Rat.le_of_lt (Rat.not_le.mp h)
private theorem cr_add_le {a b c d : CReal} (h1 : a ≤ b) (h2 : c ≤ d) : a + c ≤ b + d :=
  CReal.le_trans (CReal.add_le_add_right c h1) (CReal.add_le_add_left b h2)
private theorem cr_sub_le_sub {a b c d : CReal} (h1 : a ≤ b) (h2 : c ≤ d) : a - d ≤ b - c := by
  rw [CReal.sub_eq_add_neg, CReal.sub_eq_add_neg]; exact cr_add_le h1 (CReal.neg_le_neg h2)
private theorem cr_self_le_add {a b : CReal} (hb : 0 ≤ b) : a ≤ a + b := by
  have h := CReal.add_le_add_left a hb; rwa [CReal.add_zero] at h
private theorem cr_sub_le_self {a b : CReal} (hb : 0 ≤ b) : a - b ≤ a := by
  have h := cr_sub_le_sub (CReal.le_refl a) hb; rwa [CReal.sub_zero] at h
private theorem cr_le_add_of_sub_le {a b c : CReal} (h : a - b ≤ c) : a ≤ b + c := by
  have h1 := CReal.add_le_add_left b h
  rwa [CReal.sub_eq_add_neg, show b + (a + -b) = a + (b + -b) by ac_rfl,
    CReal.add_neg_cancel, CReal.add_zero] at h1
private theorem cr_le_add_of_neg_le_sub {a b c : CReal} (h : -c ≤ a - b) : b ≤ a + c := by
  have h1 := CReal.neg_le_neg h
  rw [CReal.neg_neg, CReal.sub_eq_add_neg, CReal.neg_add, CReal.neg_neg, CReal.add_comm,
    ← CReal.sub_eq_add_neg] at h1
  exact cr_le_add_of_sub_le h1
private theorem cr_sub_le_of_le_add {a b c : CReal} (h : a ≤ b + c) : a - b ≤ c := by
  have h1 := CReal.add_le_add_right (-b) h
  rwa [← CReal.sub_eq_add_neg, show b + c + -b = c + (b + -b) by ac_rfl,
    CReal.add_neg_cancel, CReal.add_zero] at h1
private theorem cr_sub_add_sub (a b c : CReal) : (a - b) + (b - c) = a - c := by
  rw [CReal.sub_eq_add_neg, CReal.sub_eq_add_neg, CReal.sub_eq_add_neg,
    show a + -b + (b + -c) = a + (-b + b) + -c by ac_rfl, CReal.neg_add_cancel, CReal.add_zero]
private theorem cr_neg_le_of_nonneg {a b : CReal} (ha : 0 ≤ a) (hb : 0 ≤ b) : -b ≤ a :=
  CReal.le_trans (CReal.neg_zero ▸ CReal.neg_le_neg hb) ha
private theorem nat_mod2_cases (n : Nat) : n % 2 = 0 ∨ n % 2 = 1 := by
  have hlt := Nat.mod_lt n (by decide : 0 < 2)
  cases hm : n % 2 with
  | zero => exact .inl rfl
  | succ k =>
    cases k with
    | zero => exact .inr rfl
    | succ j => exact absurd (hm ▸ hlt) (Nat.not_lt_of_ge (Nat.le_add_left 2 j))
private theorem nat_mod2_succ_zero (r : Nat) : ((r + 1) % 2 = 0) ↔ ¬ (r % 2 = 0) := by
  rw [Nat.add_mod]; rcases nat_mod2_cases r with h | h <;> rw [h] <;> decide
private theorem nat_mod2_eq_one_of_ne_zero {i : Nat} (h : i % 2 ≠ 0) : i % 2 = 1 :=
  (nat_mod2_cases i).resolve_left h

public theorem rt_twoPowInv_pos (n : Nat) : (0 : Rat) < twoPowInv n := by
  unfold twoPowInv; rw [Rat.div_def, Rat.one_mul]
  exact Rat.inv_pos.mpr (Rat.pow_pos (by decide))

public theorem rt_twoPowInv_nonneg (n : Nat) : (0 : Rat) ≤ twoPowInv n :=
  Rat.le_of_lt (rt_twoPowInv_pos n)

public theorem rt_twoPowInv_zero : twoPowInv 0 = 1 := by
  unfold twoPowInv; rw [Rat.pow_zero, r_div_one]

public theorem rt_twoPowInv_succ (n : Nat) : twoPowInv (n + 1) = twoPowInv n / 2 := by
  unfold twoPowInv; rw [Rat.pow_succ, Rat.div_def, Rat.div_def, Rat.div_def, Rat.one_mul,
    Rat.one_mul, Rat.inv_mul_rev, Rat.mul_comm]

public theorem rt_twoPowInv_add_self (n : Nat) :
    twoPowInv (n + 1) + twoPowInv (n + 1) = twoPowInv n := by
  rw [rt_twoPowInv_succ, ← r_two_mul, Rat.div_def,
    show 2 * (twoPowInv n * 2⁻¹) = twoPowInv n * (2 * 2⁻¹) by ac_rfl,
    Rat.mul_inv_cancel (2 : Rat) (by decide), Rat.mul_one]

public theorem rt_twoPowInv_add (m n : Nat) :
    twoPowInv (m + n) = twoPowInv m * twoPowInv n := by
  induction n with
  | zero => rw [Nat.add_zero, rt_twoPowInv_zero, Rat.mul_one]
  | succ k ih =>
    rw [Nat.add_succ, rt_twoPowInv_succ, rt_twoPowInv_succ, ih, Rat.div_def, Rat.div_def,
      Rat.mul_assoc]

public theorem rt_twoPowInv_anti {m n : Nat} (h : m ≤ n) : twoPowInv n ≤ twoPowInv m := by
  induction h with
  | refl => exact Rat.le_refl
  | @step k _ ih =>
    exact Rat.le_trans (rt_twoPowInv_add_self k ▸ r_self_le_add (rt_twoPowInv_nonneg (k + 1))) ih

public theorem rt_twoPowInv_mul_pow (k n : Nat) :
    (2 : Rat) ^ k * twoPowInv (n + k) = twoPowInv n := by
  induction k with
  | zero => simp
  | succ j ih =>
    rw [← Nat.add_assoc, rt_twoPowInv_succ, Rat.pow_succ, Rat.div_def]
    have h2 : (2 : Rat) * (2 : Rat)⁻¹ = 1 := Rat.mul_inv_cancel 2 (by decide)
    calc
      (2 : Rat) ^ j * 2 * (twoPowInv (n + j) * 2⁻¹)
        = (2 : Rat) ^ j * twoPowInv (n + j) * (2 * 2⁻¹) := by ac_rfl
      _ = twoPowInv n := by rw [ih, h2, Rat.mul_one]

public theorem rt_half_pow_eq (n : Nat) : (1 / 2 : Rat) ^ n = twoPowInv n := by
  induction n with
  | zero => rw [Rat.pow_zero, rt_twoPowInv_zero]
  | succ j ih => rw [Rat.pow_succ, ih, rt_twoPowInv_succ, Rat.div_def, Rat.div_def, Rat.one_mul]

public theorem rt_nat_lt_two_pow (n : Nat) : n < 2 ^ n := by
  induction n with
  | zero => decide
  | succ k ih =>
    rw [Nat.pow_succ, Nat.mul_two]; exact Nat.add_lt_add_of_lt_of_le ih Nat.one_le_two_pow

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
    exact Nat.mul_le_mul (Nat.le_add_left 2 j) ih

public theorem rt_rat_abs_le_iff {x r : Rat} : x.abs ≤ r ↔ -r ≤ x ∧ x ≤ r := by
  unfold Rat.abs; split
  · rename_i h
    exact ⟨fun hr => ⟨r_neg_le_of_nonneg h (Rat.le_trans h hr), hr⟩, fun ⟨_, hr⟩ => hr⟩
  · rename_i h; have hx : x ≤ 0 := Rat.le_of_lt (Rat.not_le.mp h)
    exact ⟨fun hr => ⟨by have := Rat.neg_le_neg hr; rwa [Rat.neg_neg] at this,
        Rat.le_trans hx (Rat.le_trans (r_neg_nonneg hx) hr)⟩,
      fun ⟨hl, _⟩ => by have := Rat.neg_le_neg hl; rwa [Rat.neg_neg] at this⟩

public theorem rt_rat_abs_add_le (a b : Rat) : (a + b).abs ≤ a.abs + b.abs := by
  have ha := rt_rat_abs_le_iff.mp (Rat.le_refl (a := a.abs))
  have hb := rt_rat_abs_le_iff.mp (Rat.le_refl (a := b.abs))
  exact rt_rat_abs_le_iff.mpr ⟨by rw [Rat.neg_add]; exact r_add_le ha.1 hb.1, r_add_le ha.2 hb.2⟩

public theorem rt_rat_abs_sub_le (a b c : Rat) : (a - c).abs ≤ (a - b).abs + (b - c).abs := by
  rw [← r_sub_add_sub a b c]; exact rt_rat_abs_add_le _ _

public theorem rt_rat_abs_mul (a b : Rat) : (a * b).abs = a.abs * b.abs := by
  have hnp : ∀ u v : Rat, 0 ≤ u → v ≤ 0 → (u * v).abs = u.abs * v.abs := fun u v hu hv => by
    have hle : u * v ≤ 0 := by
      have h1 := Rat.mul_nonneg hu (r_neg_nonneg hv)
      rw [Rat.mul_neg] at h1; have h2 := Rat.neg_le_neg h1; rwa [Rat.neg_neg, Rat.neg_zero] at h2
    rw [Rat.abs_of_nonpos hle, Rat.abs_of_nonneg hu, Rat.abs_of_nonpos hv, Rat.mul_neg]
  by_cases ha : 0 ≤ a <;> by_cases hb : 0 ≤ b
  · rw [Rat.abs_of_nonneg ha, Rat.abs_of_nonneg hb, Rat.abs_of_nonneg (Rat.mul_nonneg ha hb)]
  · exact hnp a b ha (Rat.le_of_lt (Rat.not_le.mp hb))
  · rw [Rat.mul_comm, Rat.mul_comm a.abs]; exact hnp b a hb (Rat.le_of_lt (Rat.not_le.mp ha))
  · have ha0 := Rat.le_of_lt (Rat.not_le.mp ha); have hb0 := Rat.le_of_lt (Rat.not_le.mp hb)
    have hnn : 0 ≤ a * b := by
      have h1 := Rat.mul_nonneg (r_neg_nonneg ha0) (r_neg_nonneg hb0)
      rwa [Rat.neg_mul, Rat.mul_neg, Rat.neg_neg] at h1
    rw [Rat.abs_of_nonneg hnn, Rat.abs_of_nonpos ha0, Rat.abs_of_nonpos hb0,
      Rat.neg_mul, Rat.mul_neg, Rat.neg_neg]

public theorem rt_rat_abs_pow (a : Rat) (n : Nat) : (a ^ n).abs = a.abs ^ n := by
  induction n with
  | zero => simp [Rat.abs_of_nonneg (by decide : (0 : Rat) ≤ 1)]
  | succ k ih => rw [Rat.pow_succ, Rat.pow_succ, rt_rat_abs_mul, ih]

public theorem rt_rat_abs_div_pos {a b : Rat} (hb : 0 < b) : (a / b).abs = a.abs / b := by
  rw [Rat.div_def, Rat.div_def, rt_rat_abs_mul,
    Rat.abs_of_nonneg (Rat.le_of_lt (Rat.inv_pos.mpr hb))]

public theorem rt_rat_abs_le_natAbs_num (q : Rat) : q.abs ≤ (q.num.natAbs : Rat) := by
  rw [rt_rat_abs_le_iff, Rat.le_iff, Rat.le_iff]
  have hd : (1 : Int) ≤ q.den := Int.ofNat_le.mpr q.den_pos
  have h1 := Int.mul_le_mul_of_nonneg_left hd (Int.natCast_nonneg q.num.natAbs)
  rw [Int.mul_one] at h1
  simp only [Rat.neg_num, Rat.neg_den, Rat.num_natCast, Rat.den_natCast]
  have hn1 : -(q.num.natAbs : Int) * (q.den : Int) = -((q.num.natAbs : Int) * (q.den : Int)) :=
    Int.neg_mul ..
  rw [hn1, Int.ofNat_one, Int.mul_one]
  have hge : -(q.num.natAbs : Int) ≤ q.num := by
    have h := Int.neg_le_neg (Int.le_natAbs (a := -q.num))
    rwa [Int.natAbs_neg, Int.neg_neg] at h
  exact ⟨Int.le_trans (Int.neg_le_neg h1) hge, Int.le_trans Int.le_natAbs h1⟩

public theorem rt_rat_pow_add (a : Rat) (m n : Nat) : a ^ (m + n) = a ^ m * a ^ n := by
  induction n with
  | zero => simp
  | succ k ih => rw [Nat.add_succ, Rat.pow_succ, Rat.pow_succ, ih, Rat.mul_assoc]

public theorem rt_rat_pow_le_pow {a b : Rat} (ha : 0 ≤ a) (hab : a ≤ b) (n : Nat) :
    a ^ n ≤ b ^ n := by
  induction n with
  | zero => rw [Rat.pow_zero, Rat.pow_zero]; exact Rat.le_refl
  | succ k ih =>
    rw [Rat.pow_succ, Rat.pow_succ]
    exact Rat.le_trans (Rat.mul_le_mul_of_nonneg_right ih ha)
      (Rat.mul_le_mul_of_nonneg_left hab (Rat.pow_nonneg (Rat.le_trans ha hab)))

public theorem rt_rat_pow_mono {a : Rat} (ha : 1 ≤ a) {m n : Nat} (h : m ≤ n) :
    a ^ m ≤ a ^ n := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [rt_rat_pow_add]
  have h1p : (1 : Rat) ^ k = 1 := by
    clear h; induction k with | zero => rfl | succ j ih => rw [Rat.pow_succ, ih, Rat.mul_one]
  have h1 : (1 : Rat) ≤ a ^ k := by
    have := rt_rat_pow_le_pow (by decide : (0 : Rat) ≤ 1) ha k; rwa [h1p] at this
  have h0 : (0 : Rat) ≤ a ^ m := Rat.pow_nonneg (Rat.le_trans (by decide) ha)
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
  have hc : 0 < c := r_lt_of_lt_of_le hb hbc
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
    have h1 := Rat.natCast_le_natCast.mpr
      (Nat.one_le_pow (2 * B) (2 * B) (Nat.mul_pos (by decide) hB))
    simpa [r_div_one] using h1
  | succ n ih =>
    by_cases hle : n + 1 ≤ 2 * B
    · have h1 : (B : Rat) ^ (n + 1) / (natFact (n + 1) : Rat) ≤ (B : Rat) ^ (n + 1) := by
        have := rt_rat_div_le_div_left (a := (B : Rat) ^ (n + 1))
          (Rat.pow_nonneg Rat.natCast_nonneg)
          (by decide : (0 : Rat) < 1) (Rat.natCast_le_natCast.mpr (rt_natFact_pos (n + 1)))
        rwa [r_div_one] at this
      have h2 : (B : Rat) ^ (n + 1) ≤ (B : Rat) ^ (2 * B) :=
        rt_rat_pow_mono (Rat.natCast_le_natCast.mpr hB) hle
      have h3 : (B : Rat) ^ (2 * B) ≤ (((2 * B) ^ (2 * B) : Nat) : Rat) * twoPowInv (n + 1) := by
        have hnat : B ^ (2 * B) * 2 ^ (n + 1) ≤ (2 * B) ^ (2 * B) := by
          rw [Nat.mul_pow, Nat.mul_comm (2 ^ (2 * B))]
          exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) hle)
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
          Rat.inv_mul_rev]; ac_rfl
      have hratio : (B : Rat) / ((n + 1 : Nat) : Rat) ≤ twoPowInv 1 := by
        have hpos : (0 : Rat) < ((n + 1 : Nat) : Rat) := Rat.natCast_pos.mpr (Nat.succ_pos n)
        have h2B : B * 2 ≤ n + 1 := Nat.mul_comm 2 B ▸ Nat.le_of_lt (Nat.lt_of_not_ge hle)
        have hnat : (B : Rat) * 2 ≤ ((n + 1 : Nat) : Rat) := by
          simpa [Rat.natCast_mul] using Rat.natCast_le_natCast.mpr h2B
        have hmul := Rat.mul_le_mul_of_nonneg_right hnat (Rat.le_of_lt (Rat.inv_pos.mpr hpos))
        rw [Rat.mul_inv_cancel _ (Rat.ne_of_gt hpos)] at hmul
        unfold twoPowInv; rw [Rat.pow_one, Rat.div_def, Rat.div_def, Rat.one_mul]
        have h2p : (0 : Rat) < (2 : Rat)⁻¹ := Rat.inv_pos.mpr (by decide)
        have h3 := Rat.mul_le_mul_of_nonneg_right hmul (Rat.le_of_lt h2p)
        rwa [Rat.one_mul, show (B : Rat) * 2 * ((n + 1 : Nat) : Rat)⁻¹ * 2⁻¹ =
          (B : Rat) * ((n + 1 : Nat) : Rat)⁻¹ * (2 * 2⁻¹) by ac_rfl,
          Rat.mul_inv_cancel 2 (by decide), Rat.mul_one] at h3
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
    rw [ratSum, ratSum, ih (fun k hk => h k (Nat.lt_succ_of_lt hk)), h j (Nat.lt_succ_self j)]

public theorem rt_ratSum_add (f g : Nat → Rat) (n : Nat) :
    ratSum (fun k => f k + g k) n = ratSum f n + ratSum g n := by
  induction n with
  | zero => rw [ratSum, ratSum, ratSum, Rat.add_zero]
  | succ k ih => rw [ratSum, ratSum, ratSum, ih]; ac_rfl

public theorem rt_ratSum_sub (f g : Nat → Rat) (n : Nat) :
    ratSum (fun k => f k - g k) n = ratSum f n - ratSum g n := by
  induction n with
  | zero => rw [ratSum, ratSum, ratSum, Rat.sub_self]
  | succ k ih => rw [ratSum, ratSum, ratSum, ih, r_add_sub_add]

public theorem rt_ratSum_scale (c : Rat) (f : Nat → Rat) (n : Nat) :
    ratSum (fun k => c * f k) n = c * ratSum f n := by
  induction n with
  | zero => simp [ratSum]
  | succ k ih => rw [ratSum, ratSum, ih, Rat.mul_add]

public theorem rt_ratSum_neg (f : Nat → Rat) (n : Nat) :
    ratSum (fun k => -f k) n = -ratSum f n := by
  induction n with
  | zero => simp [ratSum]
  | succ k ih => rw [ratSum, ratSum, ih, Rat.neg_add]

public theorem rt_ratSum_nonneg {f : Nat → Rat} {n : Nat} (h : ∀ k < n, 0 ≤ f k) :
    0 ≤ ratSum f n := by
  induction n with
  | zero => exact Rat.le_refl
  | succ k ih =>
    rw [ratSum]
    exact Rat.add_nonneg (ih fun j hj => h j (Nat.lt_succ_of_lt hj)) (h k (Nat.lt_succ_self k))

public theorem rt_ratSum_le_ratSum {f g : Nat → Rat} {n : Nat} (h : ∀ k < n, f k ≤ g k) :
    ratSum f n ≤ ratSum g n := by
  induction n with
  | zero => exact Rat.le_refl
  | succ k ih =>
    rw [ratSum, ratSum]
    exact r_add_le (ih fun j hj => h j (Nat.lt_succ_of_lt hj)) (h k (Nat.lt_succ_self k))

public theorem rt_ratSum_mono_index {f : Nat → Rat} (hf : ∀ k, 0 ≤ f k) {m n : Nat}
    (hmn : m ≤ n) : ratSum f m ≤ ratSum f n := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hmn; clear hmn
  induction d with
  | zero => exact Rat.le_refl
  | succ k ih => rw [Nat.add_succ, ratSum]; exact Rat.le_trans ih (r_self_le_add (hf (m + k)))

public theorem rt_ratSum_sub_abs_le (f g : Nat → Rat) (hfg : ∀ k, (f k).abs ≤ g k)
    {m n : Nat} (hmn : m ≤ n) :
    (ratSum f n - ratSum f m).abs ≤ ratSum g n - ratSum g m := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hmn; clear hmn
  induction d with
  | zero => simp [Rat.sub_self]
  | succ k ih =>
    rw [Nat.add_succ, ratSum, ratSum, r_sub_add_eq, r_sub_add_eq]
    exact Rat.le_trans (rt_rat_abs_add_le _ _) (r_add_le ih (hfg (m + k)))

public theorem rt_ratSum_abs_le (f g : Nat → Rat) (n : Nat) (hfg : ∀ k < n, (f k).abs ≤ g k) :
    (ratSum f n).abs ≤ ratSum g n := by
  induction n with
  | zero => simp [ratSum]
  | succ k ih =>
    rw [ratSum, ratSum]
    exact Rat.le_trans (rt_rat_abs_add_le _ _)
      (r_add_le (ih fun j hj => hfg j (Nat.lt_succ_of_lt hj)) (hfg k (Nat.lt_succ_self k)))

public theorem rt_ratSum_twoPowInv_succ (n : Nat) :
    ratSum (fun k => twoPowInv (k + 1)) n = 1 - twoPowInv n := by
  induction n with
  | zero => rw [ratSum, rt_twoPowInv_zero, Rat.sub_self]
  | succ k ih =>
    rw [ratSum, ih, ← rt_twoPowInv_add_self k, Rat.sub_eq_add_neg, Rat.neg_add,
      show 1 + (-twoPowInv (k + 1) + -twoPowInv (k + 1)) + twoPowInv (k + 1) =
        1 + -twoPowInv (k + 1) + (-twoPowInv (k + 1) + twoPowInv (k + 1)) by ac_rfl,
      Rat.neg_add_cancel, Rat.add_zero, ← Rat.sub_eq_add_neg]

public theorem rt_ratSum_twoPowInv (n : Nat) :
    ratSum (fun k => twoPowInv k) n ≤ 2 := by
  have h1 : ratSum (fun k => twoPowInv k) n = 2 * ratSum (fun k => twoPowInv (k + 1)) n := by
    rw [← rt_ratSum_scale]
    exact rt_ratSum_congr fun k _ => by rw [r_two_mul, rt_twoPowInv_add_self]
  rw [h1, rt_ratSum_twoPowInv_succ]
  have h2 := Rat.mul_le_mul_of_nonneg_left (r_sub_le_self (a := 1) (rt_twoPowInv_nonneg n))
    (by decide : (0 : Rat) ≤ 2)
  rwa [Rat.mul_one] at h2

public theorem rt_ratSum_twoPowInv_tail {m n : Nat} (_hmn : m ≤ n) :
    ratSum (fun k => twoPowInv (k + 1)) n - ratSum (fun k => twoPowInv (k + 1)) m ≤
      twoPowInv m := by
  rw [rt_ratSum_twoPowInv_succ, rt_ratSum_twoPowInv_succ, Rat.sub_eq_add_neg, Rat.sub_eq_add_neg,
    Rat.sub_eq_add_neg, Rat.neg_add, Rat.neg_neg,
    show 1 + -twoPowInv n + (-1 + twoPowInv m) = (1 + -1) + (twoPowInv m + -twoPowInv n) by ac_rfl,
    Rat.add_neg_cancel, Rat.zero_add, ← Rat.sub_eq_add_neg]
  exact r_sub_le_self (rt_twoPowInv_nonneg n)

public theorem rt_ratSum_geom (r : Rat) (n : Nat) :
    (1 - r) * ratSum (fun k => r ^ k) n = 1 - r ^ n := by
  induction n with
  | zero => rw [ratSum, Rat.mul_zero, Rat.pow_zero, Rat.sub_self]
  | succ k ih =>
    rw [ratSum, Rat.mul_add, ih, Rat.pow_succ, r_sub_mul, Rat.one_mul, Rat.mul_comm r (r ^ k),
      r_sub_add_sub]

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
    have ht := (rt_rat_abs_le_iff.mp (htail (N + k) (Nat.le_add_right N k))).1
    have hmul := Rat.mul_le_mul_of_nonneg_left (rt_twoPowInv_anti (Nat.le_add_left k N)) hC
    have hrat : mid - r ≤ (ratSum f (N + k) - C * twoPowInv (N + k)) + C * twoPowInv k := by
      have h1 : mid - r ≤ ratSum f (N + k) := by
        have h := Rat.add_le_add_left (c := mid).mpr ht
        rwa [← Rat.sub_eq_add_neg, r_add_sub_cancel] at h
      have h2 := r_sub_nonneg hmul
      have h3 := r_add_le h1 h2
      rwa [Rat.add_zero, show ratSum f (N + k) + (C * twoPowInv k - C * twoPowInv (N + k)) =
        ratSum f (N + k) - C * twoPowInv (N + k) + C * twoPowInv k by
        rw [Rat.sub_eq_add_neg, Rat.sub_eq_add_neg]; ac_rfl] at h3
    exact CReal.le_trans ((CReal.ofRat_le_iff _ _).mpr hrat)
      (by rw [CReal.ofRat_add]; exact CReal.add_le_add_right _ hM)
  · apply CReal.le_of_forall_add_twoPowInv hC; intro k
    have hM := (happrox (N + k)).2
    have ht := r_le_add_of_sub_le (rt_rat_abs_le_iff.mp (htail (N + k) (Nat.le_add_right N k))).2
    have hmul := Rat.mul_le_mul_of_nonneg_left (rt_twoPowInv_anti (Nat.le_add_left k N)) hC
    have hrat : ratSum f (N + k) + C * twoPowInv (N + k) ≤ mid + r + C * twoPowInv k :=
      r_add_le ht hmul
    exact CReal.le_trans hM (by rw [← CReal.ofRat_add]; exact (CReal.ofRat_le_iff _ _).mpr hrat)

public theorem rt_le_of_ratSum_le {x : CReal} {f : Nat → Rat} {C : Rat} (hC : 0 ≤ C)
    (happrox : ∀ M : Nat,
      CReal.ofRat (ratSum f M - C * twoPowInv M) ≤ x ∧
      x ≤ CReal.ofRat (ratSum f M + C * twoPowInv M))
    {N : Nat} {U : Rat} (hU : ∀ M : Nat, N ≤ M → ratSum f M ≤ U) :
    x ≤ CReal.ofRat U := by
  apply CReal.le_of_forall_add_twoPowInv hC; intro k
  have hmul := Rat.mul_le_mul_of_nonneg_left (rt_twoPowInv_anti (Nat.le_add_left k N)) hC
  exact CReal.le_trans (happrox (N + k)).2 (by
    rw [← CReal.ofRat_add]
    exact (CReal.ofRat_le_iff _ _).mpr (r_add_le (hU (N + k) (Nat.le_add_right N k)) hmul))

public theorem rt_ge_of_ratSum_ge {x : CReal} {f : Nat → Rat} {C : Rat} (hC : 0 ≤ C)
    (happrox : ∀ M : Nat,
      CReal.ofRat (ratSum f M - C * twoPowInv M) ≤ x ∧
      x ≤ CReal.ofRat (ratSum f M + C * twoPowInv M))
    {N : Nat} {L : Rat} (hL : ∀ M : Nat, N ≤ M → L ≤ ratSum f M) :
    CReal.ofRat L ≤ x := by
  apply CReal.le_of_forall_add_twoPowInv hC; intro k
  have hmul := Rat.mul_le_mul_of_nonneg_left (rt_twoPowInv_anti (Nat.le_add_left k N)) hC
  have hrat : L ≤ (ratSum f (N + k) - C * twoPowInv (N + k)) + C * twoPowInv k := by
    have h3 := r_add_le (hL (N + k) (Nat.le_add_right N k)) (r_sub_nonneg hmul)
    rwa [Rat.add_zero, show ratSum f (N + k) + (C * twoPowInv k - C * twoPowInv (N + k)) =
      ratSum f (N + k) - C * twoPowInv (N + k) + C * twoPowInv k by
      rw [Rat.sub_eq_add_neg, Rat.sub_eq_add_neg]; ac_rfl] at h3
  exact CReal.le_trans ((CReal.ofRat_le_iff _ _).mpr hrat)
    (by rw [CReal.ofRat_add]; exact CReal.add_le_add_right _ (happrox (N + k)).1)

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
      | zero => simp [ratSum, r_sub_zero, Rat.zero_add]
      | succ r ihr =>
        conv => lhs; rw [ratSum]
        conv => rhs; arg 2; rw [ratSum]
        rw [ihr, show k + (r + 1) = k + 1 + r by ac_rfl]
        have hpar := nat_mod2_succ_zero r
        by_cases hr : r % 2 = 0
        · simp only [hr, hpar, not_true_eq_false, ↓reduceIte, Rat.one_mul, Rat.neg_mul]
          rw [Rat.sub_eq_add_neg, Rat.sub_eq_add_neg, Rat.neg_add]; ac_rfl
        · simp only [hr, hpar, not_false_eq_true, ↓reduceIte, Rat.one_mul, Rat.neg_mul]
          rw [Rat.sub_eq_add_neg, Rat.sub_eq_add_neg, Rat.neg_add, Rat.neg_neg]; ac_rfl
    rw [hstep]
    obtain ⟨h1, h2⟩ := ih (k + 1)
    exact ⟨r_sub_nonneg (Rat.le_trans h2 (hanti k)), r_sub_le_self h1⟩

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
    | zero => rw [Nat.add_zero, Rat.sub_self, ratSum, Rat.mul_zero]
    | succ r ih =>
      rw [Nat.add_succ, ratSum, ratSum, Rat.mul_add, r_sub_add_eq, ih]
      have hsign : (if (k + r) % 2 = 1 then (-1 : Rat) else 1) =
          (if k % 2 = 1 then (-1 : Rat) else 1) * (if r % 2 = 0 then (1 : Rat) else -1) := by
        rw [Nat.add_mod]
        rcases nat_mod2_cases k with hk | hk <;> rcases nat_mod2_cases r with hr | hr <;>
          rw [hk, hr]
        · simp
        · simp [Rat.one_mul]
        · simp [Rat.mul_one]
        · simp [Rat.mul_neg, Rat.neg_neg]
      rw [hsign, Rat.mul_assoc]
  rw [hshift]
  obtain ⟨h0, hle⟩ := rt_ratSum_pair_nonneg a hanti hnn m k
  by_cases hk : k % 2 = 1
  · simp only [hk, ↓reduceIte, Rat.neg_mul, Rat.one_mul, Rat.abs_neg, Rat.abs_of_nonneg h0]
    exact hle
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
    | zero => rw [Nat.add_zero, Rat.sub_self, ratSum]
    | succ r ih =>
      rw [Nat.add_succ, ratSum, ratSum, r_sub_add_eq, ih]
      have hsign : (if (k + r) % 2 = 1 then (-1 : Rat) else 1) =
          (if r % 2 = 0 then (1 : Rat) else -1) := by
        rw [Nat.add_mod, hk, Nat.zero_add, Nat.mod_mod]
        rcases nat_mod2_cases r with hr | hr <;> rw [hr] <;> simp
      rw [hsign]
  exact r_le_of_sub_nonneg (hshift.symm ▸ (rt_ratSum_pair_nonneg a hanti hnn m k).1)

public theorem rt_leibniz_ratSum_zero_bounds (a : Nat → Rat) (hanti : ∀ j, a (j + 1) ≤ a j)
    (hnn : ∀ j, 0 ≤ a j) (N : Nat) :
    0 ≤ ratSum (fun j => (if j % 2 = 1 then (-1 : Rat) else 1) * a j) N ∧
    ratSum (fun j => (if j % 2 = 1 then (-1 : Rat) else 1) * a j) N ≤ a 0 := by
  have heq : ratSum (fun j => (if j % 2 = 1 then (-1 : Rat) else 1) * a j) N =
      ratSum (fun i => (if i % 2 = 0 then (1 : Rat) else -1) * a (0 + i)) N := by
    apply rt_ratSum_congr; intro i _; rw [Nat.zero_add]
    by_cases hi : i % 2 = 0
    · simp [hi]
    · simp [nat_mod2_eq_one_of_ne_zero hi]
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
  have h1 := hb.1; have h2 := hb.2; dsimp only at h1 h2
  rw [CReal.ofRat_sub] at h1; rw [CReal.ofRat_add] at h2
  refine ⟨?_, cr_sub_le_of_le_add h2⟩
  rw [CReal.ofRat_neg]
  have h' := CReal.add_le_add_right (-CReal.ofRat (u.approx n)) h1
  rwa [← CReal.sub_eq_add_neg x, CReal.sub_eq_add_neg (CReal.ofRat (u.approx n)),
    CReal.add_comm (CReal.ofRat (u.approx n)), CReal.add_assoc, CReal.add_neg_cancel,
    CReal.add_zero] at h'

public theorem rt_creal_approx_rat_in {x : CReal} {lo hi : Rat}
    (hlo : CReal.ofRat lo ≤ x) (hhi : x ≤ CReal.ofRat hi) (n : Nat) :
    ∃ q : Rat, lo ≤ q ∧ q ≤ hi ∧
      CReal.ofRat (-twoPowInv n) ≤ x - CReal.ofRat q ∧
      x - CReal.ofRat q ≤ CReal.ofRat (twoPowInv n) := by
  have hlohi : lo ≤ hi := (CReal.ofRat_le_iff lo hi).mp (CReal.le_trans hlo hhi)
  obtain ⟨q0, h1, h2⟩ := rt_creal_approx_rat x n
  let q := clampRat lo hi q0
  have hcr : (0 : CReal) ≤ CReal.ofRat (twoPowInv n) :=
    (CReal.ofRat_le_iff 0 _).mpr (rt_twoPowInv_nonneg n)
  refine ⟨q, r_le_max_left _ _, r_max_le hlohi (r_min_le_left _ _), ?_, ?_⟩
  · dsimp only [q, clampRat]
    by_cases hA : hi ≤ q0
    · have hm : min hi q0 = hi := by change (if hi ≤ q0 then hi else q0) = hi; simp [hA]
      have hM : max lo hi = hi := by change (if lo ≤ hi then hi else lo) = hi; simp [hlohi]
      rw [hm, hM]
      have hcr2 : CReal.ofRat hi ≤ CReal.ofRat q0 := (CReal.ofRat_le_iff _ _).mpr hA
      exact CReal.le_trans h1 (cr_sub_le_sub (CReal.le_refl x) hcr2)
    · have hm : min hi q0 = q0 := by change (if hi ≤ q0 then hi else q0) = q0; simp [hA]
      rw [hm]
      by_cases hB : lo ≤ q0
      · have hM : max lo q0 = q0 := by change (if lo ≤ q0 then q0 else lo) = q0; simp [hB]
        rw [hM]; exact h1
      · have hM : max lo q0 = lo := by change (if lo ≤ q0 then q0 else lo) = lo; simp [hB]
        rw [hM, CReal.ofRat_neg]
        exact cr_neg_le_of_nonneg (CReal.sub_nonneg_iff.mpr hlo) hcr
  · dsimp only [q, clampRat]
    by_cases hA : hi ≤ q0
    · have hm : min hi q0 = hi := by change (if hi ≤ q0 then hi else q0) = hi; simp [hA]
      have hM : max lo hi = hi := by change (if lo ≤ hi then hi else lo) = hi; simp [hlohi]
      rw [hm, hM]
      exact CReal.le_trans (by
        have h := CReal.add_le_add_right (-CReal.ofRat hi) hhi
        rwa [← CReal.sub_eq_add_neg, CReal.add_neg_cancel] at h) hcr
    · have hm : min hi q0 = q0 := by change (if hi ≤ q0 then hi else q0) = q0; simp [hA]
      rw [hm]
      by_cases hB : lo ≤ q0
      · have hM : max lo q0 = q0 := by change (if lo ≤ q0 then q0 else lo) = q0; simp [hB]
        rw [hM]; exact h2
      · have hM : max lo q0 = lo := by change (if lo ≤ q0 then q0 else lo) = lo; simp [hB]
        rw [hM]
        have hcr2 : CReal.ofRat q0 ≤ CReal.ofRat lo :=
          (CReal.ofRat_le_iff _ _).mpr (Rat.le_of_lt (Rat.not_le.mp hB))
        exact CReal.le_trans (cr_sub_le_sub (CReal.le_refl x) hcr2) h2

public theorem rt_creal_exists_nat_bound (x : CReal) :
    ∃ B : Nat, 1 ≤ B ∧ CReal.ofRat (-(B : Rat)) ≤ x ∧ x ≤ CReal.ofRat (B : Rat) := by
  obtain ⟨q, h1, h2⟩ := rt_creal_approx_rat x 0
  rw [rt_twoPowInv_zero] at h1 h2
  let B : Nat := q.num.natAbs + 2
  have hB : (B : Rat) = (q.num.natAbs : Rat) + 2 := by
    dsimp only [B]; rw [Rat.natCast_add]; rfl
  refine ⟨B, Nat.le_trans (by decide : 1 ≤ 2) (Nat.le_add_left 2 _), ?_, ?_⟩
  · have hq := (rt_rat_abs_le_iff.mp (rt_rat_abs_le_natAbs_num q)).1
    have hcr := (CReal.ofRat_le_iff (-(B : Rat)) (q - 1)).mpr (by
      rw [hB, Rat.neg_add, ← r_nadd 1 1 2 rfl, Rat.neg_add, Rat.sub_eq_add_neg, ← Rat.add_assoc,
        ← Rat.sub_eq_add_neg (-(q.num.natAbs : Rat))]
      exact r_add_le (Rat.le_trans (r_sub_le_self (by decide : (0 : Rat) ≤ 1)) hq) Rat.le_refl)
    rw [CReal.ofRat_neg] at h1
    have h3 := CReal.add_le_add_right (CReal.ofRat q) h1
    rw [CReal.sub_eq_add_neg, CReal.add_assoc, CReal.neg_add_cancel, CReal.add_zero,
      CReal.add_comm, ← CReal.sub_eq_add_neg, ← CReal.ofRat_sub] at h3
    exact CReal.le_trans hcr h3
  · have hq := (rt_rat_abs_le_iff.mp (rt_rat_abs_le_natAbs_num q)).2
    have hcr := (CReal.ofRat_le_iff (q + 1) (B : Rat)).mpr (by
      rw [hB, ← r_nadd 1 1 2 rfl, ← Rat.add_assoc]
      exact r_add_le (Rat.le_trans hq (r_self_le_add (by decide : (0 : Rat) ≤ 1))) Rat.le_refl)
    exact CReal.le_trans (CReal.ofRat_add q 1 ▸ cr_le_add_of_sub_le h2) hcr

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
  rw [Rat.add_mul, CReal.ofRat_add]
  have hgx : g (CReal.ofRat q) ≤ g x + CReal.ofRat (Lg * twoPowInv n) :=
    cr_le_add_of_neg_le_sub (CReal.ofRat_neg _ ▸ hgn)
  have hfx : f x ≤ f (CReal.ofRat q) + CReal.ofRat (Lf * twoPowInv n) :=
    cr_le_add_of_sub_le hfn
  have hmid : f (CReal.ofRat q) + CReal.ofRat (Lf * twoPowInv n) ≤
      (g x + CReal.ofRat (Lg * twoPowInv n)) + CReal.ofRat (Lf * twoPowInv n) :=
    CReal.add_le_add_right _ (CReal.le_trans hrq hgx)
  have hfin := CReal.le_trans hfx hmid
  have hrearr : (g x + CReal.ofRat (Lg * twoPowInv n)) + CReal.ofRat (Lf * twoPowInv n) =
      g x + (CReal.ofRat (Lf * twoPowInv n) + CReal.ofRat (Lg * twoPowInv n)) := by ac_rfl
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
  have hu1 : 0 ≤ u + Bu := by
    have h := CReal.add_le_add_right Bu hu.1; rwa [CReal.neg_add_cancel] at h
  have hu2 : 0 ≤ Bu - u := CReal.sub_nonneg_iff.mpr hu.2
  have hv1 : 0 ≤ v + Bv := by
    have h := CReal.add_le_add_right Bv hv.1; rwa [CReal.neg_add_cancel] at h
  have hv2 : 0 ≤ Bv - v := CReal.sub_nonneg_iff.mpr hv.2
  have h2u : ∀ t : CReal, 0 ≤ t + t → 0 ≤ t := fun t ht => by
    rcases CReal.le_total 0 t with h | h
    · exact h
    · have h0 := cr_add_le h h; rw [CReal.add_zero] at h0
      have heq := CReal.le_antisymm h0 ht
      have h' := CReal.add_le_add_left t h; rw [CReal.add_zero, heq] at h'
      exact CReal.le_antisymm h h' ▸ CReal.le_refl 0
  constructor
  · have hsum := CReal.add_nonneg (CReal.mul_nonneg hu1 hv1) (CReal.mul_nonneg hu2 hv2)
    have hrew : (u + Bu) * (v + Bv) + (Bu - u) * (Bv - v) =
        (u * v + Bu * Bv) + (u * v + Bu * Bv) := by
      rw [CReal.add_mul, CReal.mul_add, CReal.mul_add, CReal.sub_mul, CReal.mul_sub, CReal.mul_sub,
        CReal.sub_eq_add_neg, CReal.sub_eq_add_neg, CReal.sub_eq_add_neg, CReal.neg_add,
        CReal.neg_neg, show (u * v + u * Bv) + (Bu * v + Bu * Bv) +
          (Bu * Bv + -(Bu * v) + (-(u * Bv) + u * v)) =
          (u * v + Bu * Bv) + (u * v + Bu * Bv) +
          ((u * Bv + -(u * Bv)) + (Bu * v + -(Bu * v))) by ac_rfl,
        CReal.add_neg_cancel, CReal.add_neg_cancel, CReal.add_zero, CReal.add_zero]
    rw [hrew] at hsum
    have h0 := h2u _ hsum
    have h1 := CReal.add_le_add_right (-(Bu * Bv)) h0
    rwa [CReal.zero_add, CReal.add_assoc, CReal.add_neg_cancel, CReal.add_zero] at h1
  · have hsum := CReal.add_nonneg (CReal.mul_nonneg hu1 hv2) (CReal.mul_nonneg hu2 hv1)
    have hrew : (u + Bu) * (Bv - v) + (Bu - u) * (v + Bv) =
        (Bu * Bv - u * v) + (Bu * Bv - u * v) := by
      rw [CReal.add_mul, CReal.mul_sub, CReal.mul_sub, CReal.sub_mul, CReal.mul_add, CReal.mul_add,
        CReal.sub_eq_add_neg, CReal.sub_eq_add_neg, CReal.sub_eq_add_neg, CReal.sub_eq_add_neg,
        CReal.neg_add, show (u * Bv + -(u * v)) + (Bu * Bv + -(Bu * v)) +
          (Bu * v + Bu * Bv + (-(u * v) + -(u * Bv))) =
          (Bu * Bv + -(u * v)) + (Bu * Bv + -(u * v)) +
          ((u * Bv + -(u * Bv)) + (-(Bu * v) + Bu * v)) by ac_rfl,
        CReal.add_neg_cancel, CReal.neg_add_cancel, CReal.add_zero, CReal.add_zero]
    rw [hrew] at hsum
    exact CReal.sub_nonneg_iff.mp (h2u _ hsum)

public theorem rt_creal_mul_sub_lip {a1 a2 b1 b2 A B : CReal}
    (ha : -A ≤ a1 ∧ a1 ≤ A) (hb : -B ≤ b2 ∧ b2 ≤ B)
    {da db : CReal}
    (hda : -da ≤ a1 - a2 ∧ a1 - a2 ≤ da) (hdb : -db ≤ b1 - b2 ∧ b1 - b2 ≤ db) :
    -(A * db + B * da) ≤ a1 * b1 - a2 * b2 ∧ a1 * b1 - a2 * b2 ≤ A * db + B * da := by
  have hsplit : a1 * b1 - a2 * b2 = a1 * (b1 - b2) + (a1 - a2) * b2 := by
    rw [CReal.mul_sub, CReal.sub_mul, cr_sub_add_sub]
  rw [hsplit]
  have m1 := rt_creal_mul_abs_bound ha hdb
  have m2 := rt_creal_mul_abs_bound hda hb
  rw [CReal.mul_comm da B] at m2
  exact ⟨by rw [CReal.neg_add]; exact cr_add_le m1.1 m2.1, cr_add_le m1.2 m2.2⟩

public theorem rt_cSqrt_zero : cSqrt 0 = 0 := by
  apply CReal.eq_of_sq_eq (cSqrt_nonneg 0) (CReal.le_refl 0)
  rw [cSqrt_mul_self (CReal.le_refl 0), CReal.zero_mul]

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
    rw [cSqrt_mul_self (CReal.le_trans CReal.zero_lt_one.1 hx), CReal.mul_one] at hmul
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
    have h1 := CReal.mul_le_mul_of_nonneg_left ih (CReal.add_nonneg CReal.zero_lt_one.1 hd)
    have h2 : 0 ≤ (k : CReal) * (d * d) :=
      CReal.mul_nonneg ((CReal.ofRat_le_iff 0 _).mpr Rat.natCast_nonneg) (CReal.sq_nonneg d)
    have h3 : (1 + d) * (1 + (k : CReal) * d) =
        (1 + ((k : CReal) + 1) * d) + (k : CReal) * (d * d) := by
      rw [CReal.add_mul, CReal.mul_add, CReal.mul_add, CReal.one_mul, CReal.mul_one,
        CReal.add_mul, CReal.one_mul, CReal.one_mul]; ac_rfl
    rw [h3] at h1
    exact CReal.le_trans (cr_self_le_add h2) h1

/-! ## 4. Euler Quadratic-Increment Constancy & Local-Derivative Lipschitz -/

public theorem rt_const_of_quad_inc {F : CReal → CReal} {lo hi C : Rat} (hC : 0 ≤ C)
    (hstep : ∀ a b : Rat, lo ≤ a → a ≤ b → b ≤ hi →
      CReal.ofRat (-(C * (b - a) * (b - a))) ≤ F (CReal.ofRat b) - F (CReal.ofRat a) ∧
      F (CReal.ofRat b) - F (CReal.ofRat a) ≤ CReal.ofRat (C * (b - a) * (b - a)))
    {x : Rat} (hx1 : lo ≤ x) (hx2 : x ≤ hi) :
    F (CReal.ofRat x) = F (CReal.ofRat lo) := by
  have hdx : 0 ≤ x - lo := r_sub_nonneg hx1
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
      dsimp only
      rw [h0, Rat.zero_mul, Rat.zero_mul, Rat.add_zero, Rat.neg_zero,
        CReal.sub_self, CReal.ofRat_zero]
      exact ⟨CReal.le_refl _, CReal.le_refl _⟩
    | succ j ih =>
      obtain ⟨ihLo, ihHi⟩ := ih (Nat.le_of_succ_le hk)
      dsimp only at ihLo ihHi ⊢
      let h := (x - lo) * twoPowInv n
      have hhNn : 0 ≤ h := Rat.mul_nonneg hdx (rt_twoPowInv_nonneg n)
      have hsucc : ((j + 1 : Nat) : Rat) = (j : Rat) + 1 := by rw [Rat.natCast_add]; rfl
      have haLo : lo ≤ lo + (j : Rat) * h :=
        r_self_le_add (Rat.mul_nonneg (Rat.natCast_nonneg (a := j)) hhNn)
      have hab : lo + (j : Rat) * h ≤ lo + ((j + 1 : Nat) : Rat) * h := by
        rw [hsucc, Rat.add_mul, Rat.one_mul, ← Rat.add_assoc]; exact r_self_le_add hhNn
      have hbHi : lo + ((j + 1 : Nat) : Rat) * h ≤ hi := by
        have hle1 : ((j + 1 : Nat) : Rat) * twoPowInv n ≤ 1 := by
          have h1 : ((j + 1 : Nat) : Rat) ≤ (2 : Rat) ^ n := by
            have := Rat.natCast_le_natCast.mpr hk; rwa [Rat.natCast_pow] at this
          have h2 := Rat.mul_le_mul_of_nonneg_right h1 (rt_twoPowInv_nonneg n)
          rwa [h2inv n] at h2
        have hmul := Rat.mul_le_mul_of_nonneg_left hle1 hdx; rw [Rat.mul_one] at hmul
        have heq : ((j + 1 : Nat) : Rat) * h =
            (x - lo) * (((j + 1 : Nat) : Rat) * twoPowInv n) := by dsimp only [h]; ac_rfl
        have hle' := Rat.add_le_add_left (c := lo).mpr hmul; rw [r_add_sub_cancel] at hle'
        rw [heq]; exact Rat.le_trans hle' hx2
      have hdiff : (lo + ((j + 1 : Nat) : Rat) * h) - (lo + (j : Rat) * h) = h := by
        rw [hsucc, Rat.add_mul, Rat.one_mul, ← Rat.add_assoc, r_sub_add_eq, Rat.sub_self,
          Rat.zero_add]
      obtain ⟨hsLo, hsHi⟩ := hstep _ _ haLo hab hbHi
      rw [hdiff] at hsLo hsHi
      have hcast : ((j + 1 : Nat) : Rat) * (C * h * h) =
          (j : Rat) * (C * h * h) + (C * h * h) := by rw [hsucc, Rat.add_mul, Rat.one_mul]
      have htel : F (CReal.ofRat (lo + ((j + 1 : Nat) : Rat) * h)) - F (CReal.ofRat lo) =
          (F (CReal.ofRat (lo + (j : Rat) * h)) - F (CReal.ofRat lo)) +
          (F (CReal.ofRat (lo + ((j + 1 : Nat) : Rat) * h)) -
            F (CReal.ofRat (lo + (j : Rat) * h))) := by
        rw [CReal.add_comm, cr_sub_add_sub]
      rw [hcast, Rat.neg_add, CReal.ofRat_add (-((j : Rat) * (C * h * h))),
        CReal.ofRat_add ((j : Rat) * (C * h * h)), htel]
      exact ⟨cr_add_le ihLo hsLo, cr_add_le ihHi hsHi⟩
  have hfin : ∀ n : Nat,
      CReal.ofRat (-(C * (x - lo) * (x - lo) * twoPowInv n)) ≤
        F (CReal.ofRat x) - F (CReal.ofRat lo) ∧
      F (CReal.ofRat x) - F (CReal.ofRat lo) ≤
        CReal.ofRat (C * (x - lo) * (x - lo) * twoPowInv n) := fun n => by
    have h0 := hpowN n (2 ^ n) (Nat.le_refl _)
    dsimp only at h0
    have h2cast : ((2 ^ n : Nat) : Rat) = (2 : Rat) ^ n := by rw [Rat.natCast_pow]; rfl
    have hxEq : lo + ((2 ^ n : Nat) : Rat) * ((x - lo) * twoPowInv n) = x := by
      rw [h2cast, show (2 : Rat) ^ n * ((x - lo) * twoPowInv n) =
        (x - lo) * ((2 : Rat) ^ n * twoPowInv n) by ac_rfl, h2inv n, Rat.mul_one, r_add_sub_cancel]
    have hbdEq : ((2 ^ n : Nat) : Rat) *
        (C * ((x - lo) * twoPowInv n) * ((x - lo) * twoPowInv n)) =
        C * (x - lo) * (x - lo) * twoPowInv n := by
      rw [h2cast, show (2 : Rat) ^ n * (C * ((x - lo) * twoPowInv n) * ((x - lo) * twoPowInv n)) =
          ((2 : Rat) ^ n * twoPowInv n) * (C * (x - lo) * (x - lo) * twoPowInv n) by ac_rfl,
        h2inv n, Rat.one_mul]
    rw [hxEq, hbdEq] at h0; exact h0
  exact CReal.le_antisymm
    (CReal.le_of_forall_add_twoPowInv (C := C * (x - lo) * (x - lo))
      (Rat.mul_nonneg (Rat.mul_nonneg hC hdx) hdx) fun n => cr_le_add_of_sub_le (hfin n).2)
    (CReal.le_of_forall_add_twoPowInv (C := C * (x - lo) * (x - lo))
      (Rat.mul_nonneg (Rat.mul_nonneg hC hdx) hdx) fun n =>
      cr_le_add_of_neg_le_sub (CReal.ofRat_neg _ ▸ (hfin n).1))

public theorem rt_lip_of_local_deriv {F : CReal → CReal} {lo hi L C : Rat} (hC : 0 ≤ C)
    (hstep : ∀ a b : Rat, lo ≤ a → a ≤ b → b ≤ hi →
      CReal.ofRat (-(L * (b - a) + C * (b - a) * (b - a))) ≤
        F (CReal.ofRat b) - F (CReal.ofRat a) ∧
      F (CReal.ofRat b) - F (CReal.ofRat a) ≤
        CReal.ofRat (L * (b - a) + C * (b - a) * (b - a)))
    {a b : Rat} (ha : lo ≤ a) (hab : a ≤ b) (hb : b ≤ hi) :
    CReal.ofRat (-(L * (b - a))) ≤ F (CReal.ofRat b) - F (CReal.ofRat a) ∧
    F (CReal.ofRat b) - F (CReal.ofRat a) ≤ CReal.ofRat (L * (b - a)) := by
  have hdx : 0 ≤ b - a := r_sub_nonneg hab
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
      dsimp only
      rw [h0, Rat.zero_mul, Rat.zero_mul, Rat.add_zero, Rat.neg_zero,
        CReal.sub_self, CReal.ofRat_zero]
      exact ⟨CReal.le_refl _, CReal.le_refl _⟩
    | succ j ih =>
      obtain ⟨ihLo, ihHi⟩ := ih (Nat.le_of_succ_le hk)
      dsimp only at ihLo ihHi ⊢
      let h := (b - a) * twoPowInv n
      have hhNn : 0 ≤ h := Rat.mul_nonneg hdx (rt_twoPowInv_nonneg n)
      have hsucc : ((j + 1 : Nat) : Rat) = (j : Rat) + 1 := by rw [Rat.natCast_add]; rfl
      have haLo : lo ≤ a + (j : Rat) * h :=
        Rat.le_trans ha (r_self_le_add (Rat.mul_nonneg (Rat.natCast_nonneg (a := j)) hhNn))
      have hjab : a + (j : Rat) * h ≤ a + ((j + 1 : Nat) : Rat) * h := by
        rw [hsucc, Rat.add_mul, Rat.one_mul, ← Rat.add_assoc]; exact r_self_le_add hhNn
      have hbHi : a + ((j + 1 : Nat) : Rat) * h ≤ hi := by
        have hle1 : ((j + 1 : Nat) : Rat) * twoPowInv n ≤ 1 := by
          have h1 : ((j + 1 : Nat) : Rat) ≤ (2 : Rat) ^ n := by
            have := Rat.natCast_le_natCast.mpr hk; rwa [Rat.natCast_pow] at this
          have h2 := Rat.mul_le_mul_of_nonneg_right h1 (rt_twoPowInv_nonneg n)
          rwa [h2inv n] at h2
        have hmul := Rat.mul_le_mul_of_nonneg_left hle1 hdx; rw [Rat.mul_one] at hmul
        have heq : ((j + 1 : Nat) : Rat) * h =
            (b - a) * (((j + 1 : Nat) : Rat) * twoPowInv n) := by dsimp only [h]; ac_rfl
        have hle' := Rat.add_le_add_left (c := a).mpr hmul; rw [r_add_sub_cancel] at hle'
        rw [heq]; exact Rat.le_trans hle' hb
      have hdiff : (a + ((j + 1 : Nat) : Rat) * h) - (a + (j : Rat) * h) = h := by
        rw [hsucc, Rat.add_mul, Rat.one_mul, ← Rat.add_assoc, r_sub_add_eq, Rat.sub_self,
          Rat.zero_add]
      obtain ⟨hsLo, hsHi⟩ := hstep _ _ haLo hjab hbHi
      rw [hdiff] at hsLo hsHi
      have hcast : ((j + 1 : Nat) : Rat) * (L * h + C * h * h) =
          (j : Rat) * (L * h + C * h * h) + (L * h + C * h * h) := by
        rw [hsucc, Rat.add_mul, Rat.one_mul]
      have htel : F (CReal.ofRat (a + ((j + 1 : Nat) : Rat) * h)) - F (CReal.ofRat a) =
          (F (CReal.ofRat (a + (j : Rat) * h)) - F (CReal.ofRat a)) +
          (F (CReal.ofRat (a + ((j + 1 : Nat) : Rat) * h)) -
            F (CReal.ofRat (a + (j : Rat) * h))) := by
        rw [CReal.add_comm, cr_sub_add_sub]
      rw [hcast, Rat.neg_add, CReal.ofRat_add (-((j : Rat) * (L * h + C * h * h))),
        CReal.ofRat_add ((j : Rat) * (L * h + C * h * h)), htel]
      exact ⟨cr_add_le ihLo hsLo, cr_add_le ihHi hsHi⟩
  have hfin : ∀ n : Nat,
      CReal.ofRat (-(L * (b - a) + C * (b - a) * (b - a) * twoPowInv n)) ≤
        F (CReal.ofRat b) - F (CReal.ofRat a) ∧
      F (CReal.ofRat b) - F (CReal.ofRat a) ≤
        CReal.ofRat (L * (b - a) + C * (b - a) * (b - a) * twoPowInv n) := fun n => by
    have h0 := hpowN n (2 ^ n) (Nat.le_refl _)
    dsimp only at h0
    have h2cast : ((2 ^ n : Nat) : Rat) = (2 : Rat) ^ n := by rw [Rat.natCast_pow]; rfl
    have hbEq : a + ((2 ^ n : Nat) : Rat) * ((b - a) * twoPowInv n) = b := by
      rw [h2cast, show (2 : Rat) ^ n * ((b - a) * twoPowInv n) =
        (b - a) * ((2 : Rat) ^ n * twoPowInv n) by ac_rfl, h2inv n, Rat.mul_one, r_add_sub_cancel]
    have hbdEq : ((2 ^ n : Nat) : Rat) *
        (L * ((b - a) * twoPowInv n) +
          C * ((b - a) * twoPowInv n) * ((b - a) * twoPowInv n)) =
        L * (b - a) + C * (b - a) * (b - a) * twoPowInv n := by
      rw [h2cast, Rat.mul_add,
        show (2 : Rat) ^ n * (L * ((b - a) * twoPowInv n)) =
          L * (b - a) * ((2 : Rat) ^ n * twoPowInv n) by ac_rfl,
        show (2 : Rat) ^ n * (C * ((b - a) * twoPowInv n) * ((b - a) * twoPowInv n)) =
          ((2 : Rat) ^ n * twoPowInv n) * (C * (b - a) * (b - a) * twoPowInv n) by ac_rfl,
        h2inv n, Rat.mul_one, Rat.one_mul]
    rw [hbEq, hbdEq] at h0; exact h0
  constructor
  · apply CReal.le_of_forall_add_twoPowInv (C := C * (b - a) * (b - a))
      (Rat.mul_nonneg (Rat.mul_nonneg hC hdx) hdx)
    intro n
    have h1 := (hfin n).1
    rw [Rat.neg_add, CReal.ofRat_add, CReal.ofRat_neg (C * (b - a) * (b - a) * twoPowInv n)] at h1
    have h2 := CReal.add_le_add_right (CReal.ofRat (C * (b - a) * (b - a) * twoPowInv n)) h1
    rwa [CReal.add_assoc, CReal.neg_add_cancel, CReal.add_zero] at h2
  · apply CReal.le_of_forall_add_twoPowInv (C := C * (b - a) * (b - a))
      (Rat.mul_nonneg (Rat.mul_nonneg hC hdx) hdx)
    intro n; exact CReal.ofRat_add _ _ ▸ (hfin n).2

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
      rw [ratSum, Nat.add_sub_cancel_left]
      have h1 : ratSum b 1 = b 0 := by rw [ratSum, ratSum, Rat.zero_add]
      rw [h1]
      have h2 : ratSum (fun i => a i * ratSum b (k + 1 - i)) k =
          ratSum (fun i => a i * ratSum b (k - i) + a i * b (k - i)) k := by
        apply rt_ratSum_congr; intro i hi
        have hsub : k + 1 - i = (k - i) + 1 := Nat.sub_add_comm (Nat.le_of_lt hi)
        rw [hsub, ratSum, Rat.mul_add]
      rw [h2, rt_ratSum_add, Rat.add_assoc]
    rw [hsplit, ratSum, Nat.sub_self]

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
    exact rt_ratSum_congr fun i _ => (r_mul_sub _ _ _).symm
  rw [hdiff]
  have hstep1 : (ratSum (fun i => a i * (ratSum b N - ratSum b (N - i))) N).abs ≤
      ratSum (fun i => A i * (ratSum B N - ratSum B (N - i))) N := by
    apply rt_ratSum_abs_le; intro i _
    rw [rt_rat_abs_mul]
    have htail := rt_ratSum_sub_abs_le b B hb (Nat.sub_le N i)
    exact Rat.le_trans (Rat.mul_le_mul_of_nonneg_right (ha i) Rat.abs_nonneg)
      (Rat.mul_le_mul_of_nonneg_left htail (hA i))
  have hstep2 : ratSum (fun i => A i * (ratSum B N - ratSum B (N - i))) N =
      ratSum (fun i => A i * ratSum B N) N - rtCauchyTri A B N := by
    rw [rtCauchyTri_eq_iter, ← rt_ratSum_sub]
    exact rt_ratSum_congr fun i _ => r_mul_sub _ _ _
  have hstep3 : ratSum (fun i => A i * ratSum B N) N ≤ rtCauchyTri A B (2 * N) := by
    rw [rtCauchyTri_eq_iter]
    have hle1 : ratSum (fun i => A i * ratSum B N) N ≤
        ratSum (fun i => A i * ratSum B (2 * N - i)) N := by
      apply rt_ratSum_le_ratSum; intro i hi
      have hNle : N ≤ 2 * N - i := by
        rw [Nat.two_mul, Nat.add_sub_assoc (Nat.le_of_lt hi)]; exact Nat.le_add_right N _
      exact Rat.mul_le_mul_of_nonneg_left (rt_ratSum_mono_index hB hNle) (hA i)
    have hle2 : ratSum (fun i => A i * ratSum B (2 * N - i)) N ≤
        ratSum (fun i => A i * ratSum B (2 * N - i)) (2 * N) :=
      rt_ratSum_mono_index (fun i => Rat.mul_nonneg (hA i) (rt_ratSum_nonneg fun _ _ => hB _))
        (Nat.le_mul_of_pos_left N (by decide : 0 < 2))
    exact Rat.le_trans hle1 hle2
  exact Rat.le_trans hstep1 (hstep2 ▸ r_sub_le_sub hstep3 Rat.le_refl)

public theorem rt_binom_fact (p q : Rat) (n : Nat) :
    (p + q) ^ n / (natFact n : Rat) =
      ratSum (fun i => (p ^ i / (natFact i : Rat)) *
        (q ^ (n - i) / (natFact (n - i) : Rat))) (n + 1) := by
  induction n with
  | zero =>
    simp only [Rat.pow_zero, natFact, Nat.sub_zero, ratSum, Rat.zero_add]
    have h1 : ((1 : Nat) : Rat) = 1 := rfl
    rw [h1, r_div_one, Rat.mul_one]
  | succ k ih =>
    have hne_k1 : ((k + 1 : Nat) : Rat) ≠ 0 := Rat.ne_of_gt (Rat.natCast_pos.mpr (Nat.succ_pos k))
    have hlhs : (p + q) ^ (k + 1) / (natFact (k + 1) : Rat) =
        ((p + q) / ((k + 1 : Nat) : Rat)) * ((p + q) ^ k / (natFact k : Rat)) := by
      rw [Rat.pow_succ, natFact, Rat.natCast_mul, Rat.div_def, Rat.div_def, Rat.div_def,
        Rat.inv_mul_rev]; ac_rfl
    rw [hlhs, ih]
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
          rw [← Rat.natCast_add, Nat.add_sub_of_le hi]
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
              rw [Rat.pow_succ, natFact, Rat.natCast_mul, Rat.div_def, Rat.div_def, Rat.inv_mul_rev,
                show ((j + 1 : Nat) : Rat) * (p ^ j * p * ((natFact j : Rat)⁻¹ *
                  ((j + 1 : Nat) : Rat)⁻¹)) =
                  p * (p ^ j * (natFact j : Rat)⁻¹) *
                    (((j + 1 : Nat) : Rat) * ((j + 1 : Nat) : Rat)⁻¹) by ac_rfl,
                Rat.mul_inv_cancel _ hjne, Rat.mul_one]
            rw [← Rat.mul_assoc, h1]
        · by_cases hik : i = k + 1
          · subst hik; simp
          · simp only [hik, ↓reduceIte]
            have hm : k + 1 - i = (k - i) + 1 :=
              Nat.sub_add_comm (Nat.le_of_lt_succ (Nat.lt_of_le_of_ne hi hik))
            rw [hm]
            have hmne : (((k - i) + 1 : Nat) : Rat) ≠ 0 :=
              Rat.ne_of_gt (Rat.natCast_pos.mpr (Nat.succ_pos _))
            have h1 : (((k - i) + 1 : Nat) : Rat) *
                (q ^ ((k - i) + 1) / (natFact ((k - i) + 1) : Rat)) =
                q * (q ^ (k - i) / (natFact (k - i) : Rat)) := by
              rw [Rat.pow_succ, natFact, Rat.natCast_mul, Rat.div_def, Rat.div_def, Rat.inv_mul_rev,
                show (((k - i) + 1 : Nat) : Rat) * (q ^ (k - i) * q * ((natFact (k - i) : Rat)⁻¹ *
                  (((k - i) + 1 : Nat) : Rat)⁻¹)) =
                  q * (q ^ (k - i) * (natFact (k - i) : Rat)⁻¹) *
                    ((((k - i) + 1 : Nat) : Rat) * (((k - i) + 1 : Nat) : Rat)⁻¹) by ac_rfl,
                Rat.mul_inv_cancel _ hmne, Rat.mul_one]
            rw [show (((k - i) + 1 : Nat) : Rat) * ((p ^ i / (natFact i : Rat)) *
                (q ^ ((k - i) + 1) / (natFact ((k - i) + 1) : Rat))) =
              (p ^ i / (natFact i : Rat)) * ((((k - i) + 1 : Nat) : Rat) *
                (q ^ ((k - i) + 1) / (natFact ((k - i) + 1) : Rat))) by ac_rfl, h1]; ac_rfl
      rw [← rt_ratSum_scale]
      have h1 := rt_ratSum_congr (n := k + 2) (fun i hi => hterm i (Nat.le_of_lt_succ hi))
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
          | zero => rw [ratSum, ratSum, ratSum]; simp [Rat.add_zero]
          | succ r ihr => rw [ratSum, ihr, ratSum]; simp
        have hrew : ratSum (fun i => if i = 0 then 0 else
              p * (p ^ (i - 1) / (natFact (i - 1) : Rat)) *
                (q ^ (k + 1 - i) / (natFact (k + 1 - i) : Rat))) (k + 2) =
            ratSum (fun i => if i = 0 then 0 else
              p * (p ^ (i - 1) / (natFact (i - 1) : Rat)) *
                (q ^ (k - (i - 1)) / (natFact (k - (i - 1)) : Rat))) (k + 2) := by
          apply rt_ratSum_congr; intro i _
          cases i with
          | zero => simp
          | succ j => simp only [Nat.add_eq_zero_iff, Nat.one_ne_zero, and_false, ↓reduceIte,
              Nat.succ_sub_succ, Nat.sub_zero]
        rw [hrew, hshift (fun j => p * (p ^ j / (natFact j : Rat)) *
          (q ^ (k - j) / (natFact (k - j) : Rat))) (k + 1)]
        exact rt_ratSum_congr fun j _ => Rat.mul_assoc _ _ _
      have hS2 : ratSum (fun i => if i = k + 1 then 0 else
            q * (p ^ i / (natFact i : Rat)) *
              (q ^ (k - i) / (natFact (k - i) : Rat))) (k + 2) =
          q * ratSum (fun i => (p ^ i / (natFact i : Rat)) *
            (q ^ (k - i) / (natFact (k - i) : Rat))) (k + 1) := by
        rw [ratSum]; simp only [↓reduceIte, Rat.add_zero, ← rt_ratSum_scale]
        apply rt_ratSum_congr; intro i hi
        have hne : i ≠ k + 1 := Nat.ne_of_lt hi
        simp only [hne, ↓reduceIte, Rat.mul_assoc]
      rw [hS1, hS2, ← Rat.add_mul]
    have h2 := congrArg ((((k + 1 : Nat) : Rat)⁻¹) * ·) hmul_eq
    rw [← Rat.mul_assoc, Rat.inv_mul_cancel ((k + 1 : Nat) : Rat) hne_k1, Rat.one_mul,
      ← Rat.mul_assoc, Rat.mul_comm _ (p + q), ← Rat.div_def] at h2
    exact h2.symm

#assert_std3 rt_inBall_of_ratSum_tail
#assert_std3 rt_leibniz_ratSum_rem
#assert_std3 rt_creal_eq_of_rat_eq_box
#assert_std3 rt_const_of_quad_inc
#assert_std3 rt_lip_of_local_deriv
#assert_std3 rt_cauchy_prod_bound
#assert_std3 rt_binom_fact

end LeanQbe.T.Examples.Flint.Proofs
