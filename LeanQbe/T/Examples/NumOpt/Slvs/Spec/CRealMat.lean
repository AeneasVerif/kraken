/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Flint.Ref.Real
import LeanQbe.T.Examples.Flint.Proofs.RealAlgebra
import Init.Data.Rat.Lemmas
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Native.Std3Guard

/-!
# `CReal` Cauchy Completeness, Matrix `ℓ_∞` Norms, Neumann Invertibility, & Banach Contraction
  (`NumOpt/Slvs/Spec/CRealMat.lean`)

Zero-Mathlib (`<= std3`, `0` `sorry`, zero Brouwer topology) analysis and linear algebra
foundation over `Flint.Ref.CReal`:

1. **`CReal` Abs, Max, Finite Sums, Powers, & Constructive Cauchy Completeness**:
   - `cAbs`, `cMax`, `cPow`, `finSumC`, `finSumRat`, `finMaxC`, `CRealTendsto`
   - `cReal_cauchy_limit` (Bishop `RegSeq` diagonalization with sharp error bound),
     `cReal_geom_cauchy_limit`, uniqueness, closed-interval stability, and arithmetic continuity.
2. **Vectors, Matrices, `ℓ_∞` Norms, & Submultiplicativity**:
   - `VecC`, `MatC`, `vecInfNorm`, `matInfNorm`, `matVecMul`, `matMul`, `matId`, `matPow`
   - `vecInfNorm_matVecMul_le`, `matInfNorm_matMul_le`, `vec_geom_cauchy_limit`,
     `mat_geom_cauchy_limit`.
3. **Neumann-Series Invertibility & Exact DOF (`= n - m`)**:
   - `neumann_invertible`, `mat_left_inv_imp_right_inv` (pure algebraic Schur-complement induction),
     `neumann_factor_invertible`, and `full_row_rank_and_dof` (surjectivity + explicit linear
     isomorphism `VecC (n - m) ≃ ker(J_full)`).
4. **Constructive Banach Contraction Theorem on Closed Boxes**:
   - `InBox`, `banach_contraction_box`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.NumOpt.Slvs.Spec

open LeanQbe.T.Examples.Flint.Ref
open LeanQbe.T.Examples.Flint.Proofs

/-! ## 1. `CReal` Abs, Max, Finite Sums, Powers, & Cauchy Completeness -/

@[expose] public section

/-- Absolute value on `CReal`. -/
noncomputable def cAbs (x : CReal) : CReal :=
  open Classical in if (0 : CReal) ≤ x then x else -x

/-- Maximum of two `CReal` values. -/
noncomputable def cMax (a b : CReal) : CReal :=
  open Classical in if a ≤ b then b else a

/-- Natural-number power `x^n` on `CReal`. -/
def cPow (x : CReal) : Nat → CReal
  | 0 => 1
  | n + 1 => x * cPow x n

/-- Finite sum `∑_{i : Fin n} f i` over `CReal`. -/
def finSumC {n : Nat} (f : Fin n → CReal) : CReal :=
  (List.finRange n).foldl (fun acc i => acc + f i) 0

/-- Finite sum `∑_{i : Fin n} f i` over `Rat`. -/
def finSumRat {n : Nat} (f : Fin n → Rat) : Rat :=
  (List.finRange n).foldl (fun acc i => acc + f i) 0

/-- Nonnegative finite maximum `max (0, max_{i : Fin n} f i)` over `CReal`. -/
noncomputable def finMaxC {n : Nat} (f : Fin n → CReal) : CReal :=
  (List.finRange n).foldl (fun acc i => cMax acc (f i)) 0

/-- Convergence of a `CReal` sequence `x` to limit `L`. -/
def CRealTendsto (x : Nat → CReal) (L : CReal) : Prop :=
  ∀ ε : CReal, (0 : CReal) < ε → ∃ N : Nat, ∀ n : Nat, N ≤ n → cAbs (x n - L) ≤ ε

end

/-! ### `Rat`, `CReal`, & `twoPowInv` Private Helpers -/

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

private theorem r_two_eq : (2 : Rat) = 1 + 1 := by
  change ((2 : Nat) : Rat) = (1 : Nat) + (1 : Nat); rw [← Rat.natCast_add]
private theorem r_two_mul (x : Rat) : 2 * x = x + x := by
  rw [r_two_eq, Rat.add_mul, Rat.one_mul]
private theorem r_lt_of_le_of_lt {a b c : Rat} (h1 : a ≤ b) (h2 : b < c) : a < c :=
  Rat.lt_of_le_of_ne (Rat.le_trans h1 (Rat.le_of_lt h2)) fun h => Rat.not_le.mpr h2 (h ▸ h1)
private theorem r_self_le_add {a b : Rat} (hb : 0 ≤ b) : a ≤ a + b := by
  have h := Rat.add_le_add_left (a := 0) (b := b) (c := a) |>.mpr hb; rwa [Rat.add_zero] at h
private theorem r_lt_add_one (a : Rat) : a < a + 1 := by
  have h := Rat.add_lt_add_left (a := 0) (b := 1) (c := a) |>.mpr (by decide)
  rwa [Rat.add_zero] at h

private theorem c_zero_le_one : (0 : CReal) ≤ 1 := (CReal.ofRat_le_iff 0 1).mpr (by decide)
private theorem c_zero_lt_one : (0 : CReal) < 1 := ⟨c_zero_le_one, CReal.one_ne_zero.symm⟩
private theorem c_lt_iff {a b : CReal} : a < b ↔ a ≤ b ∧ ¬ b ≤ a :=
  ⟨fun ⟨h, hne⟩ => ⟨h, fun hba => hne (CReal.le_antisymm h hba)⟩,
   fun ⟨h, hn⟩ => ⟨h, fun heq => hn (heq ▸ CReal.le_refl a)⟩⟩
private theorem c_ofRat_lt_iff (p q : Rat) : CReal.ofRat p < CReal.ofRat q ↔ p < q := by
  rw [c_lt_iff, CReal.ofRat_le_iff, CReal.ofRat_le_iff]
  exact ⟨fun ⟨_, hn⟩ => Rat.not_le.mp hn, fun h => ⟨Rat.le_of_lt h, Rat.not_le.mpr h⟩⟩
private theorem c_two_pos : (0 : CReal) < 2 := (c_ofRat_lt_iff 0 2).mpr (by decide)
private theorem c_lt_of_le_of_lt {a b c : CReal} (h1 : a ≤ b) (h2 : b < c) : a < c :=
  ⟨CReal.le_trans h1 h2.1, fun h => h2.2 (CReal.le_antisymm h2.1 (h ▸ h1))⟩
private theorem c_lt_of_lt_of_le {a b c : CReal} (h1 : a < b) (h2 : b ≤ c) : a < c :=
  ⟨CReal.le_trans h1.1 h2, fun h => h1.2 (CReal.le_antisymm h1.1 (h ▸ h2))⟩
private theorem c_lt_trans {a b c : CReal} (h1 : a < b) (h2 : b < c) : a < c :=
  c_lt_of_lt_of_le h1 h2.1
private theorem c_add_le {a b c d : CReal} (h1 : a ≤ b) (h2 : c ≤ d) : a + c ≤ b + d :=
  CReal.le_trans (CReal.add_le_add_right c h1) (CReal.add_le_add_left b h2)
private theorem c_self_le_add {a b : CReal} (hb : (0 : CReal) ≤ b) : a ≤ a + b := by
  have h := CReal.add_le_add_left a hb; rwa [CReal.add_zero] at h
private theorem c_sub_le_self {a b : CReal} (hb : (0 : CReal) ≤ b) : a - b ≤ a := by
  rw [CReal.sub_eq_add_neg]; have h := CReal.add_le_add_left a (CReal.neg_le_neg hb)
  rwa [CReal.neg_zero, CReal.add_zero] at h
private theorem c_pos_add_one {x : CReal} (hx : (0 : CReal) ≤ x) : (0 : CReal) < x + 1 :=
  c_lt_of_lt_of_le c_zero_lt_one (CReal.add_comm 1 x ▸ c_self_le_add hx)
private theorem c_neg_nonneg {x : CReal} (h : x ≤ 0) : (0 : CReal) ≤ -x :=
  CReal.neg_zero ▸ CReal.neg_le_neg h
private theorem c_neg_nonpos {x : CReal} (h : (0 : CReal) ≤ x) : -x ≤ 0 :=
  CReal.neg_zero ▸ CReal.neg_le_neg h
private theorem c_nonpos_of_neg_nonneg {x : CReal} (h : (0 : CReal) ≤ -x) : x ≤ 0 := by
  have := CReal.neg_le_neg h; rwa [CReal.neg_neg, CReal.neg_zero] at this
private theorem c_le_of_neg_le_neg {a b : CReal} (h : -b ≤ -a) : a ≤ b := by
  have := CReal.neg_le_neg h; rwa [CReal.neg_neg, CReal.neg_neg] at this
private theorem c_sub_pos {a b : CReal} (h : a < b) : (0 : CReal) < b - a :=
  ⟨CReal.sub_nonneg_iff.mpr h.1, fun h0 => h.2 (CReal.sub_eq_zero_iff.mp h0.symm).symm⟩
private theorem c_le_add_of_sub_le {a b c : CReal} (h : a - b ≤ c) : a ≤ b + c := by
  have h1 := CReal.add_le_add_left b h
  rwa [CReal.sub_eq_add_neg, show b + (a + -b) = a + (b + -b) by ac_rfl,
    CReal.add_neg_cancel, CReal.add_zero] at h1
private theorem c_sub_le_of_le_add {a b c : CReal} (h : a ≤ b + c) : a - b ≤ c := by
  have h1 := CReal.add_le_add_right (-b) h
  rwa [← CReal.sub_eq_add_neg, show b + c + -b = c + (b + -b) by ac_rfl,
    CReal.add_neg_cancel, CReal.add_zero] at h1
private theorem c_neg_le_sub_of_sub_le {a b c : CReal} (h : b - c ≤ a) : -c ≤ a - b := by
  have h1 := CReal.add_le_add_right (-b) h
  rwa [CReal.sub_eq_add_neg, show b + -c + -b = -c + (b + -b) by ac_rfl,
    CReal.add_neg_cancel, CReal.add_zero, ← CReal.sub_eq_add_neg] at h1
private theorem c_sub_le_of_neg_le_sub {a b c : CReal} (h : -c ≤ a - b) : b - c ≤ a := by
  have h1 := CReal.add_le_add_left b h
  rwa [← CReal.sub_eq_add_neg, CReal.sub_eq_add_neg a b,
    show b + (a + -b) = a + (b + -b) by ac_rfl, CReal.add_neg_cancel, CReal.add_zero] at h1
private theorem c_le_add_of_neg_le_sub {a b c : CReal} (h : -c ≤ a - b) : b ≤ a + c := by
  have h1 := CReal.add_le_add_right c (c_sub_le_of_neg_le_sub h)
  rwa [CReal.sub_eq_add_neg, CReal.add_assoc, CReal.neg_add_cancel, CReal.add_zero] at h1
private theorem c_mul_lt_mul_of_pos_left {a b c : CReal} (h : a < b) (hc : (0 : CReal) < c) :
    c * a < c * b := by
  refine ⟨CReal.mul_le_mul_of_nonneg_left h.1 hc.1, fun heq => ?_⟩
  have hprod : c * (b - a) = 0 := by rw [CReal.mul_sub, heq, CReal.sub_self]
  rcases CReal.mul_eq_zero_iff.mp hprod with hc0 | hba0
  · exact hc.2 hc0.symm
  · exact h.2 (CReal.sub_eq_zero_iff.mp hba0).symm
private theorem c_mul_lt_mul_of_pos_right {a b c : CReal} (h : a < b) (hc : (0 : CReal) < c) :
    a * c < b * c := by
  rw [CReal.mul_comm a c, CReal.mul_comm b c]; exact c_mul_lt_mul_of_pos_left h hc
private theorem c_mul_pos {a b : CReal} (ha : (0 : CReal) < a) (hb : (0 : CReal) < b) :
    (0 : CReal) < a * b := by
  have h := c_mul_lt_mul_of_pos_right ha hb; rwa [CReal.zero_mul] at h
private theorem c_inv_pos {a : CReal} (ha : (0 : CReal) < a) : (0 : CReal) < a⁻¹ := by
  rcases CReal.le_total 0 a⁻¹ with h | h
  · refine ⟨h, fun h0 => CReal.one_ne_zero ?_⟩
    rw [← CReal.mul_inv_cancel ha.2.symm, ← h0, CReal.mul_zero]
  · have h1 := CReal.mul_nonneg ha.1 (c_neg_nonneg h)
    rw [CReal.mul_neg, CReal.mul_inv_cancel ha.2.symm] at h1
    exact absurd (c_nonpos_of_neg_nonneg h1) (c_lt_iff.mp c_zero_lt_one).2
private theorem c_div_pos {a b : CReal} (ha : (0 : CReal) < a) (hb : (0 : CReal) < b) :
    (0 : CReal) < a / b := by
  rw [CReal.div_eq_mul_inv]; exact c_mul_pos ha (c_inv_pos hb)
private theorem c_two_mul (x : CReal) : 2 * x = x + x := by
  have h2 : (2 : CReal) = 1 + 1 := by
    rw [← CReal.ofRat_one, ← CReal.ofRat_add, ← r_two_eq]; rfl
  rw [h2, CReal.add_mul, CReal.one_mul]
private theorem c_mul_div_cancel_left {a b : CReal} (ha : a ≠ 0) : a * (b / a) = b := by
  rw [CReal.div_eq_mul_inv, show a * (b * a⁻¹) = (a * a⁻¹) * b by ac_rfl,
    CReal.mul_inv_cancel ha, CReal.one_mul]
private theorem c_div_mul_cancel {a b : CReal} (hb : b ≠ 0) : (a / b) * b = a := by
  rw [CReal.mul_comm, c_mul_div_cancel_left hb]
private theorem c_half_add_half (x : CReal) : x / 2 + x / 2 = x := by
  rw [← c_two_mul, c_mul_div_cancel_left c_two_pos.2.symm]
private theorem c_neg_sub (a b : CReal) : -(a - b) = b - a := by
  rw [CReal.sub_eq_add_neg, CReal.neg_add, CReal.neg_neg, CReal.add_comm, ← CReal.sub_eq_add_neg]
private theorem c_neg_sub_neg (a b : CReal) : -a - -b = -(a - b) := by
  rw [CReal.sub_eq_add_neg, CReal.neg_neg, CReal.add_comm, ← CReal.sub_eq_add_neg, ← c_neg_sub]
private theorem c_sub_add_cancel (a b : CReal) : a - b + b = a := by
  rw [CReal.sub_eq_add_neg, CReal.add_assoc, CReal.neg_add_cancel, CReal.add_zero]
private theorem c_add_sub_cancel_right (a b : CReal) : a + b - b = a := by
  rw [CReal.sub_eq_add_neg, CReal.add_assoc, CReal.add_neg_cancel, CReal.add_zero]
private theorem c_sub_sub_cancel (a b : CReal) : a - (a - b) = b := by
  rw [CReal.sub_eq_add_neg, c_neg_sub, CReal.sub_eq_add_neg,
    show a + (b + -a) = b + (a + -a) by ac_rfl, CReal.add_neg_cancel, CReal.add_zero]
private theorem c_sub_add_sub (a b c : CReal) : (a - b) + (b - c) = a - c := by
  rw [CReal.sub_eq_add_neg, CReal.sub_eq_add_neg, CReal.sub_eq_add_neg,
    show a + -b + (b + -c) = a + (-b + b) + -c by ac_rfl, CReal.neg_add_cancel, CReal.add_zero]
private theorem c_add_sub_add (a b c d : CReal) : (a + b) - (c + d) = (a - c) + (b - d) := by
  rw [CReal.sub_eq_add_neg, CReal.neg_add, CReal.sub_eq_add_neg, CReal.sub_eq_add_neg]; ac_rfl
private theorem c_neg_one_mul (x : CReal) : (-1 : CReal) * x = -x := by
  rw [CReal.neg_mul, CReal.one_mul]
private theorem c_mul_diff (a b c d : CReal) : a * b - c * d = a * (b - d) + (a - c) * d := by
  rw [CReal.mul_sub, CReal.sub_mul, c_sub_add_sub]
private theorem c_eq_neg_of_add_eq_zero {a b : CReal} (h : a + b = 0) : a = -b := by
  have h1 := congrArg (· + -b) h
  rwa [CReal.add_assoc, CReal.add_neg_cancel, CReal.add_zero, CReal.zero_add] at h1

private theorem twoPowInv_pos_k (n : Nat) : (0 : Rat) < twoPowInv n := by
  unfold twoPowInv; rw [Rat.div_def, Rat.one_mul]
  exact Rat.inv_pos.mpr (Rat.pow_pos (by decide))

private theorem twoPowInv_nonneg_k (n : Nat) : (0 : Rat) ≤ twoPowInv n :=
  Rat.le_of_lt (twoPowInv_pos_k n)

private theorem twoPowInv_zero_k : twoPowInv 0 = 1 := by
  unfold twoPowInv; rw [Rat.pow_zero, Rat.div_def, Rat.mul_inv_cancel 1 (by decide)]

private theorem twoPowInv_add_self_k (n : Nat) :
    twoPowInv (n + 1) + twoPowInv (n + 1) = twoPowInv n := by
  unfold twoPowInv
  rw [Rat.pow_succ, Rat.div_def, Rat.div_def, Rat.one_mul, Rat.one_mul, Rat.inv_mul_rev,
    ← r_two_mul, ← Rat.mul_assoc, Rat.mul_inv_cancel (2 : Rat) (by decide), Rat.one_mul]

private theorem twoPowInv_anti_k {m n : Nat} (h : m ≤ n) : twoPowInv n ≤ twoPowInv m := by
  induction h with
  | refl => exact Rat.le_refl
  | @step k _ ih =>
    exact Rat.le_trans (twoPowInv_add_self_k k ▸ r_self_le_add (twoPowInv_nonneg_k (k + 1))) ih

private theorem nat_lt_two_pow_k (n : Nat) : n < 2 ^ n := by
  induction n with
  | zero => decide
  | succ k ih =>
    rw [Nat.pow_succ, Nat.mul_two]; exact Nat.add_lt_add_of_lt_of_le ih Nat.one_le_two_pow

private theorem rat_le_natAbs_k (q : Rat) : q ≤ (q.num.natAbs : Rat) := by
  rw [Rat.le_iff]; simp only [Rat.num_natCast, Rat.den_natCast]
  have hd : (1 : Int) ≤ q.den := Int.ofNat_le.mpr q.den_pos
  have h1 := Int.mul_le_mul_of_nonneg_left hd (Int.natCast_nonneg q.num.natAbs)
  rw [Int.mul_one] at h1; rw [Int.ofNat_one, Int.mul_one]
  exact Int.le_trans Int.le_natAbs h1

private theorem rat_exists_twoPowInv_lt {ε : Rat} (hε : 0 < ε) :
    ∃ k : Nat, twoPowInv k < ε := by
  let q := ε⁻¹
  have hq : 0 < q := Rat.inv_pos.mpr hε
  let k := q.num.natAbs + 1
  refine ⟨k, ?_⟩
  have h1 : q < (2 : Rat) ^ k := by
    have ha := rat_le_natAbs_k q
    have hb : (q.num.natAbs : Rat) < ((2 ^ k : Nat) : Rat) :=
      Rat.natCast_lt_natCast.mpr (Nat.lt_of_lt_of_le (Nat.lt_succ_self _)
        (Nat.le_of_lt (nat_lt_two_pow_k k)))
    rw [Rat.natCast_pow] at hb; exact r_lt_of_le_of_lt ha hb
  have hpos : (0 : Rat) < (2 : Rat) ^ k := Rat.pow_pos (by decide)
  have hmul := Rat.mul_lt_mul_of_pos_right h1 hε
  have hcan : q * ε = 1 := Rat.inv_mul_cancel ε (Rat.ne_of_gt hε)
  rw [hcan] at hmul
  have h2 := Rat.mul_lt_mul_of_pos_left hmul (twoPowInv_pos_k k)
  unfold twoPowInv at h2 ⊢
  have hc : (1 : Rat) / (2 : Rat) ^ k * ((2 : Rat) ^ k * ε) = ε := by
    rw [Rat.div_def, Rat.one_mul, ← Rat.mul_assoc,
      Rat.inv_mul_cancel ((2 : Rat) ^ k) (Rat.ne_of_gt hpos), Rat.one_mul]
  rw [Rat.mul_one, hc] at h2; exact h2

private noncomputable def repOf (x : CReal) : RegSeq :=
  Classical.choose (Quotient.exists_rep x)

private theorem mk_repOf (x : CReal) : Quotient.mk RegSeq.setoid (repOf x) = x :=
  Classical.choose_spec (Quotient.exists_rep x)

/-! ### `cAbs`, `cMax`, `cPow`, `finSumC`, `finMaxC` Lemmas -/


theorem cAbs_of_nonneg {x : CReal} (hx : (0 : CReal) ≤ x) : cAbs x = x := by
  unfold cAbs; simp [hx]

theorem cAbs_of_nonpos {x : CReal} (hx : x ≤ (0 : CReal)) : cAbs x = -x := by
  unfold cAbs
  by_cases h0 : (0 : CReal) ≤ x
  · have : x = 0 := CReal.le_antisymm hx h0
    subst this; simp [CReal.neg_zero]
  · simp [h0]

public theorem cAbs_zero : cAbs (0 : CReal) = 0 := cAbs_of_nonneg (CReal.le_refl 0)

public theorem cAbs_nonneg (x : CReal) : (0 : CReal) ≤ cAbs x := by
  rcases CReal.le_total 0 x with h | h
  · rw [cAbs_of_nonneg h]; exact h
  · rw [cAbs_of_nonpos h]; exact c_neg_nonneg h

theorem le_cAbs (x : CReal) : x ≤ cAbs x := by
  rcases CReal.le_total 0 x with h | h
  · rw [cAbs_of_nonneg h]; exact CReal.le_refl x
  · rw [cAbs_of_nonpos h]; exact CReal.le_trans h (c_neg_nonneg h)

theorem neg_le_cAbs (x : CReal) : -x ≤ cAbs x := by
  rcases CReal.le_total 0 x with h | h
  · rw [cAbs_of_nonneg h]; exact CReal.le_trans (c_neg_nonpos h) h
  · rw [cAbs_of_nonpos h]; exact CReal.le_refl (-x)

theorem cAbs_neg (x : CReal) : cAbs (-x) = cAbs x := by
  rcases CReal.le_total 0 x with h | h
  · rw [cAbs_of_nonneg h, cAbs_of_nonpos (c_neg_nonpos h), CReal.neg_neg]
  · rw [cAbs_of_nonpos h, cAbs_of_nonneg (c_neg_nonneg h)]

theorem cAbs_sub_comm (x y : CReal) : cAbs (x - y) = cAbs (y - x) := by
  rw [← c_neg_sub x y, cAbs_neg]

public theorem cAbs_le_iff {x b : CReal} : cAbs x ≤ b ↔ -b ≤ x ∧ x ≤ b := by
  rcases CReal.le_total 0 x with h | h
  · rw [cAbs_of_nonneg h]
    exact ⟨fun hb => ⟨CReal.le_trans (c_neg_nonpos (CReal.le_trans h hb)) h, hb⟩, fun ⟨_, hb⟩ => hb⟩
  · rw [cAbs_of_nonpos h]
    exact ⟨fun hb => ⟨c_le_of_neg_le_neg (by rwa [CReal.neg_neg]),
        CReal.le_trans h (CReal.le_trans (c_neg_nonneg h) hb)⟩,
      fun ⟨hl, _⟩ => by have := CReal.neg_le_neg hl; rwa [CReal.neg_neg] at this⟩

private theorem neg_cAbs_le (x : CReal) : -cAbs x ≤ x := (cAbs_le_iff.mp (CReal.le_refl _)).1

theorem cAbs_eq_zero_iff {x : CReal} : cAbs x = 0 ↔ x = 0 := by
  constructor
  · intro h
    have hle : cAbs x ≤ 0 := by rw [h]; exact CReal.le_refl 0
    have ⟨h1, h2⟩ := cAbs_le_iff.mp hle
    rw [CReal.neg_zero] at h1; exact CReal.le_antisymm h2 h1
  · intro h; rw [h, cAbs_zero]

theorem cAbs_add_le (x y : CReal) : cAbs (x + y) ≤ cAbs x + cAbs y := by
  rw [cAbs_le_iff]
  exact ⟨by rw [CReal.neg_add]; exact c_add_le (neg_cAbs_le x) (neg_cAbs_le y),
    c_add_le (le_cAbs x) (le_cAbs y)⟩

theorem cAbs_sub_le (x y z : CReal) : cAbs (x - z) ≤ cAbs (x - y) + cAbs (y - z) := by
  rw [← c_sub_add_sub x y z]; exact cAbs_add_le _ _

public theorem cAbs_mul (x y : CReal) : cAbs (x * y) = cAbs x * cAbs y := by
  rcases CReal.le_total 0 x with hx | hx <;> rcases CReal.le_total 0 y with hy | hy
  · rw [cAbs_of_nonneg hx, cAbs_of_nonneg hy, cAbs_of_nonneg (CReal.mul_nonneg hx hy)]
  · have hxy : x * y ≤ 0 :=
      c_nonpos_of_neg_nonneg (CReal.mul_neg x y ▸ CReal.mul_nonneg hx (c_neg_nonneg hy))
    rw [cAbs_of_nonneg hx, cAbs_of_nonpos hy, cAbs_of_nonpos hxy, CReal.mul_neg]
  · have hxy : x * y ≤ 0 :=
      c_nonpos_of_neg_nonneg (CReal.neg_mul x y ▸ CReal.mul_nonneg (c_neg_nonneg hx) hy)
    rw [cAbs_of_nonpos hx, cAbs_of_nonneg hy, cAbs_of_nonpos hxy, CReal.neg_mul]
  · have hxy : 0 ≤ x * y := by
      have h := CReal.mul_nonneg (c_neg_nonneg hx) (c_neg_nonneg hy)
      rwa [CReal.neg_mul, CReal.mul_neg, CReal.neg_neg] at h
    rw [cAbs_of_nonpos hx, cAbs_of_nonpos hy, cAbs_of_nonneg hxy,
      CReal.neg_mul, CReal.mul_neg, CReal.neg_neg]

theorem cAbs_ofRat (q : Rat) : cAbs (CReal.ofRat q) = CReal.ofRat q.abs := by
  unfold Rat.abs; split
  · rename_i hge
    have hq : (0 : CReal) ≤ CReal.ofRat q := (CReal.ofRat_le_iff 0 q).mpr hge
    rw [cAbs_of_nonneg hq]
  · rename_i hlt
    have hq : CReal.ofRat q ≤ (0 : CReal) :=
      (CReal.ofRat_le_iff q 0).mpr (Rat.le_of_lt (Rat.not_le.mp hlt))
    rw [cAbs_of_nonpos hq, CReal.ofRat_neg]

theorem le_cMax_left (a b : CReal) : a ≤ cMax a b := by
  unfold cMax; split; assumption; exact CReal.le_refl a
theorem le_cMax_right (a b : CReal) : b ≤ cMax a b := by
  unfold cMax; split; exact CReal.le_refl b
  rename_i h; exact (CReal.le_total a b).resolve_left h
theorem cMax_le_iff {a b c : CReal} : cMax a b ≤ c ↔ a ≤ c ∧ b ≤ c := by
  unfold cMax; split
  · rename_i h; exact ⟨fun hbc => ⟨CReal.le_trans h hbc, hbc⟩, fun ⟨_, hbc⟩ => hbc⟩
  · rename_i h; have hba := (CReal.le_total a b).resolve_left h
    exact ⟨fun hac => ⟨hac, CReal.le_trans hba hac⟩, fun ⟨hac, _⟩ => hac⟩

theorem cPow_nonneg {x : CReal} (hx : (0 : CReal) ≤ x) (n : Nat) : (0 : CReal) ≤ cPow x n := by
  induction n with
  | zero => exact c_zero_le_one
  | succ k ih => exact CReal.mul_nonneg hx ih

theorem cPow_add (x : CReal) (m n : Nat) : cPow x (m + n) = cPow x m * cPow x n := by
  induction m with
  | zero => simp [cPow, CReal.one_mul]
  | succ k ih => rw [Nat.succ_add, cPow, cPow, ih, CReal.mul_assoc]

theorem cPow_mono {x y : CReal} (hx : (0 : CReal) ≤ x) (hxy : x ≤ y) (n : Nat) :
    cPow x n ≤ cPow y n := by
  induction n with
  | zero => exact CReal.le_refl 1
  | succ k ih =>
    simp only [cPow]
    have hy : (0 : CReal) ≤ y := CReal.le_trans hx hxy
    exact CReal.le_trans (CReal.mul_le_mul_of_nonneg_left ih hx)
      (CReal.mul_le_mul_of_nonneg_right hxy (cPow_nonneg hy k))

theorem cPow_bernoulli {d : CReal} (hd : (0 : CReal) ≤ d) (n : Nat) :
    (1 : CReal) + CReal.ofRat (n : Rat) * d ≤ cPow (1 + d) n := by
  induction n with
  | zero =>
    simp only [cPow]
    rw [show ((0 : Nat) : Rat) = 0 from rfl, CReal.ofRat_zero, CReal.zero_mul, CReal.add_zero]
    exact CReal.le_refl 1
  | succ k ih =>
    simp only [cPow]
    have h1 : (1 + d) * (1 + CReal.ofRat (k : Rat) * d) ≤ (1 + d) * cPow (1 + d) k :=
      CReal.mul_le_mul_of_nonneg_left ih (CReal.add_nonneg c_zero_le_one hd)
    have hdd : (0 : CReal) ≤ CReal.ofRat (k : Rat) * (d * d) :=
      CReal.mul_nonneg ((CReal.ofRat_le_iff 0 _).mpr Rat.natCast_nonneg) (CReal.mul_nonneg hd hd)
    have hcast : CReal.ofRat ((k + 1 : Nat) : Rat) = CReal.ofRat (k : Rat) + 1 := by
      rw [Rat.natCast_add, CReal.ofRat_add]; rfl
    have hexp : (1 + d) * (1 + CReal.ofRat (k : Rat) * d) =
        (1 + (CReal.ofRat (k : Rat) + 1) * d) + CReal.ofRat (k : Rat) * (d * d) := by
      rw [CReal.add_mul, CReal.mul_add, CReal.mul_add, CReal.add_mul, CReal.one_mul,
        CReal.one_mul, CReal.mul_one, CReal.one_mul,
        show d * (CReal.ofRat (k : Rat) * d) = CReal.ofRat (k : Rat) * (d * d) by ac_rfl]
      ac_rfl
    rw [hcast]
    exact CReal.le_trans (hexp ▸ c_self_le_add hdd) h1

theorem cReal_archimedean_k (x : CReal) : ∃ n : Nat, x < CReal.ofRat (n : Rat) := by
  obtain ⟨u, hu⟩ := Quotient.exists_rep x
  have hball : CReal.inBall x ⟨u.approx 0, twoPowInv 0, twoPowInv_nonneg_k 0⟩ := by
    rw [← hu]
    exact CReal.inBall_of_approx u _ fun n => by rw [Rat.add_comm]; exact u.regular n 0
  have hle : x ≤ CReal.ofRat (u.approx 0 + 1) := by simpa [twoPowInv_zero_k] using hball.2
  let q := u.approx 0 + 1
  refine ⟨q.num.natAbs + 1, ?_⟩
  have hq : q < ((q.num.natAbs + 1 : Nat) : Rat) := by
    have hcast : ((q.num.natAbs + 1 : Nat) : Rat) = (q.num.natAbs : Rat) + 1 := by
      rw [Rat.natCast_add]; rfl
    rw [hcast]; exact r_lt_of_le_of_lt (rat_le_natAbs_k q) (r_lt_add_one _)
  exact c_lt_of_le_of_lt hle ((c_ofRat_lt_iff q _).mpr hq)

theorem cReal_exists_twoPowInv_lt {ε : CReal} (hε : (0 : CReal) < ε) :
    ∃ k : Nat, CReal.ofRat (twoPowInv k) < ε := by
  obtain ⟨N, hN⟩ := cReal_archimedean_k ((1 : CReal) / ε)
  have hNpos : (0 : Rat) < ((N + 1 : Nat) : Rat) := Rat.natCast_pos.mpr (Nat.succ_pos N)
  obtain ⟨k, hk⟩ := rat_exists_twoPowInv_lt (Rat.inv_pos.mpr hNpos)
  refine ⟨k, ?_⟩
  have h1 : (1 : CReal) / ε < CReal.ofRat ((N + 1 : Nat) : Rat) :=
    c_lt_trans hN ((c_ofRat_lt_iff _ _).mpr (Rat.natCast_lt_natCast.mpr (Nat.lt_succ_self N)))
  have h2 : (1 : CReal) < CReal.ofRat ((N + 1 : Nat) : Rat) * ε := by
    have hm := c_mul_lt_mul_of_pos_right h1 hε
    rwa [c_div_mul_cancel hε.2.symm] at hm
  have hinv_pos : (0 : CReal) < CReal.ofRat (((N + 1 : Nat) : Rat)⁻¹) :=
    (c_ofRat_lt_iff 0 _).mpr (Rat.inv_pos.mpr hNpos)
  have h3 : CReal.ofRat (((N + 1 : Nat) : Rat)⁻¹) < ε := by
    have hm := c_mul_lt_mul_of_pos_left h2 hinv_pos
    rw [CReal.mul_one, ← CReal.mul_assoc, ← CReal.ofRat_mul,
      Rat.inv_mul_cancel _ (Rat.ne_of_gt hNpos), CReal.ofRat_one, CReal.one_mul] at hm
    exact hm
  exact c_lt_trans ((c_ofRat_lt_iff _ _).mpr hk) h3

theorem cPow_tendsto_zero {κ : CReal} (hκ0 : (0 : CReal) ≤ κ) (hκ1 : κ < 1) :
    ∀ ε : CReal, (0 : CReal) < ε → ∃ N : Nat, ∀ n : Nat, N ≤ n → cPow κ n ≤ ε := by
  intro ε hε
  by_cases hz : κ = 0
  · refine ⟨1, fun n hn => ?_⟩
    cases n with
    | zero => exact absurd hn (Nat.not_succ_le_zero 0)
    | succ j => rw [cPow, hz, CReal.zero_mul]; exact hε.1
  · have hκpos : (0 : CReal) < κ := ⟨hκ0, fun h => hz h.symm⟩
    let d : CReal := (1 : CReal) / κ - 1
    have hκinv : (1 : CReal) < (1 : CReal) / κ := by
      have hm := c_mul_lt_mul_of_pos_right hκ1 (c_inv_pos hκpos)
      rw [CReal.mul_inv_cancel hz, CReal.one_mul] at hm
      rwa [CReal.div_eq_mul_inv, CReal.one_mul]
    have hdpos : (0 : CReal) < d := c_sub_pos hκinv
    have h1d : 1 + d = (1 : CReal) / κ := by
      dsimp only [d]; rw [CReal.add_comm, c_sub_add_cancel]
    have hprod : ∀ n : Nat, cPow (1 + d) n * cPow κ n = 1 := by
      intro n; induction n with
      | zero => simp [cPow, CReal.one_mul]
      | succ j ih =>
        simp only [cPow]
        have hstep : (1 + d) * κ = 1 := by rw [h1d, c_div_mul_cancel hz]
        calc
          (1 + d) * cPow (1 + d) j * (κ * cPow κ j)
              = ((1 + d) * κ) * (cPow (1 + d) j * cPow κ j) := by ac_rfl
          _ = 1 := by rw [hstep, ih, CReal.one_mul]
    obtain ⟨N, hN⟩ := cReal_archimedean_k ((1 : CReal) / (ε * d))
    refine ⟨N, fun n hn => ?_⟩
    have hbern := cPow_bernoulli hdpos.1 n
    have hNle : CReal.ofRat (N : Rat) ≤ CReal.ofRat (n : Rat) :=
      (CReal.ofRat_le_iff _ _).mpr (Rat.natCast_le_natCast.mpr hn)
    have hεd : (0 : CReal) < ε * d := c_mul_pos hε hdpos
    have h1lt : (1 : CReal) < CReal.ofRat (N : Rat) * (ε * d) := by
      have hm := c_mul_lt_mul_of_pos_right hN hεd
      rwa [c_div_mul_cancel hεd.2.symm] at hm
    have hε_mul : (1 : CReal) ≤ cPow (1 + d) n * ε := by
      have hle1 : CReal.ofRat (N : Rat) * (ε * d) ≤ CReal.ofRat (n : Rat) * (ε * d) :=
        CReal.mul_le_mul_of_nonneg_right hNle hεd.1
      have hle2 : (1 + CReal.ofRat (n : Rat) * d) * ε ≤ cPow (1 + d) n * ε :=
        CReal.mul_le_mul_of_nonneg_right hbern hε.1
      have hnd : CReal.ofRat (n : Rat) * (ε * d) ≤ (1 + CReal.ofRat (n : Rat) * d) * ε := by
        rw [CReal.add_mul, CReal.one_mul,
          show CReal.ofRat (n : Rat) * d * ε = CReal.ofRat (n : Rat) * (ε * d) by ac_rfl,
          CReal.add_comm]
        exact c_self_le_add hε.1
      exact CReal.le_trans h1lt.1 (CReal.le_trans hle1 (CReal.le_trans hnd hle2))
    have hκn_nn := cPow_nonneg hκ0 n
    have hm := CReal.mul_le_mul_of_nonneg_right hε_mul hκn_nn
    rw [CReal.one_mul] at hm
    have hrearr : cPow (1 + d) n * ε * cPow κ n = (cPow (1 + d) n * cPow κ n) * ε := by ac_rfl
    rw [hrearr, hprod n, CReal.one_mul] at hm
    exact hm


/-! ### `finSumC`, `finSumRat`, & `finMaxC` Lemmas -/

private theorem foldlC_add_shift {α : Type} (l : List α) (f : α → CReal) (init : CReal) :
    l.foldl (fun acc x => acc + f x) init = init + l.foldl (fun acc x => acc + f x) 0 := by
  induction l generalizing init with
  | nil => simp [CReal.add_zero]
  | cons a t ih =>
    simp only [List.foldl_cons]; rw [ih (init + f a), ih (0 + f a), CReal.zero_add, CReal.add_assoc]

private theorem foldlRat_add_shift {α : Type} (l : List α) (f : α → Rat) (init : Rat) :
    l.foldl (fun acc x => acc + f x) init = init + l.foldl (fun acc x => acc + f x) 0 := by
  induction l generalizing init with
  | nil => simp [Rat.add_zero]
  | cons a t ih =>
    simp only [List.foldl_cons]; rw [ih (init + f a), ih (0 + f a), Rat.zero_add, Rat.add_assoc]


public theorem finSumC_congr {n : Nat} {f g : Fin n → CReal} (h : ∀ i, f i = g i) :
    finSumC f = finSumC g := by
  unfold finSumC
  have aux : ∀ (l : List (Fin n)),
      l.foldl (fun acc i => acc + f i) 0 = l.foldl (fun acc i => acc + g i) 0 := by
    intro l; induction l with
    | nil => rfl
    | cons a t ih =>
      simp only [List.foldl_cons]
      rw [foldlC_add_shift t f, foldlC_add_shift t g, h a, ih]
  exact aux (List.finRange n)

public theorem finSumC_le {n : Nat} {f g : Fin n → CReal} (h : ∀ i, f i ≤ g i) :
    finSumC f ≤ finSumC g := by
  unfold finSumC
  have aux : ∀ (l : List (Fin n)),
      l.foldl (fun acc i => acc + f i) 0 ≤ l.foldl (fun acc i => acc + g i) 0 := by
    intro l; induction l with
    | nil => exact CReal.le_refl 0
    | cons a t ih =>
      simp only [List.foldl_cons]
      rw [foldlC_add_shift t f, foldlC_add_shift t g, CReal.zero_add, CReal.zero_add]
      exact c_add_le (h a) ih
  exact aux (List.finRange n)

public theorem finSumC_add {n : Nat} (f g : Fin n → CReal) :
    finSumC (fun i => f i + g i) = finSumC f + finSumC g := by
  unfold finSumC
  have aux : ∀ (l : List (Fin n)),
      l.foldl (fun acc i => acc + (f i + g i)) 0 =
        l.foldl (fun acc i => acc + f i) 0 + l.foldl (fun acc i => acc + g i) 0 := by
    intro l; induction l with
    | nil => simp [CReal.add_zero]
    | cons a t ih =>
      simp only [List.foldl_cons]
      rw [foldlC_add_shift t (fun i => f i + g i), foldlC_add_shift t f, foldlC_add_shift t g, ih,
        CReal.zero_add, CReal.zero_add, CReal.zero_add]
      ac_rfl
  exact aux (List.finRange n)

public theorem finSumC_mul_left {n : Nat} (c : CReal) (f : Fin n → CReal) :
    finSumC (fun i => c * f i) = c * finSumC f := by
  unfold finSumC
  have aux : ∀ (l : List (Fin n)),
      l.foldl (fun acc i => acc + c * f i) 0 = c * l.foldl (fun acc i => acc + f i) 0 := by
    intro l; induction l with
    | nil => simp [CReal.mul_zero]
    | cons a t ih =>
      simp only [List.foldl_cons]
      rw [foldlC_add_shift t (fun i => c * f i), foldlC_add_shift t f, ih,
        CReal.zero_add, CReal.zero_add, CReal.mul_add]
  exact aux (List.finRange n)

public theorem finSumC_mul_right {n : Nat} (f : Fin n → CReal) (c : CReal) :
    finSumC (fun i => f i * c) = finSumC f * c := by
  rw [finSumC_congr (fun i => CReal.mul_comm (f i) c), finSumC_mul_left, CReal.mul_comm]

public theorem finSumC_neg {n : Nat} (f : Fin n → CReal) :
    finSumC (fun i => -f i) = -finSumC f := by
  rw [finSumC_congr (fun i => (c_neg_one_mul (f i)).symm), finSumC_mul_left, c_neg_one_mul]

public theorem finSumC_sub {n : Nat} (f g : Fin n → CReal) :
    finSumC (fun i => f i - g i) = finSumC f - finSumC g := by
  rw [finSumC_congr (fun i => CReal.sub_eq_add_neg (f i) (g i)), finSumC_add, finSumC_neg,
    ← CReal.sub_eq_add_neg]

public theorem finSumC_zero {n : Nat} : finSumC (fun (_ : Fin n) => (0 : CReal)) = 0 := by
  unfold finSumC
  have aux : ∀ (l : List (Fin n)), l.foldl (fun acc _ => acc + (0 : CReal)) 0 = 0 := by
    intro l; induction l with
    | nil => rfl
    | cons a t ih => simp only [List.foldl_cons]; rw [CReal.add_zero]; exact ih
  exact aux (List.finRange n)

theorem finSumC_nonneg {n : Nat} {f : Fin n → CReal} (h : ∀ i, (0 : CReal) ≤ f i) :
    (0 : CReal) ≤ finSumC f := by
  rw [← finSumC_zero (n := n)]; exact finSumC_le h

public theorem finSumC_ite_eq {n : Nat} (j : Fin n) (v : CReal) :
    finSumC (fun i => if i = j then v else 0) = v := by
  unfold finSumC
  have aux : ∀ (l : List (Fin n)), l.Nodup →
      l.foldl (fun acc i => acc + if i = j then v else 0) 0 = if j ∈ l then v else 0 := by
    intro l; induction l with
    | nil => intro _; simp
    | cons a t ih =>
      intro hnd; simp only [List.foldl_cons, List.mem_cons]
      rw [foldlC_add_shift]; have hcons := List.nodup_cons.mp hnd; rw [ih hcons.2]
      by_cases haj : a = j
      · subst haj; simp only [↓reduceIte, hcons.1, or_false, CReal.zero_add, CReal.add_zero]
      · have hne : j ≠ a := fun h => haj h.symm
        simp only [haj, hne, ↓reduceIte, false_or, CReal.zero_add]
  rw [aux (List.finRange n) (List.nodup_finRange n)]; simp [List.mem_finRange]

theorem finSumC_ite_eq_right {n : Nat} (j : Fin n) (v : CReal) :
    finSumC (fun i => if j = i then v else 0) = v := by
  rw [finSumC_congr (g := fun i => if i = j then v else 0)
    (fun i => by
      by_cases h : i = j
      · subst h; simp
      · simp [h, Ne.symm h])]
  exact finSumC_ite_eq j v

theorem finSumC_swap {m n : Nat} (f : Fin m → Fin n → CReal) :
    finSumC (fun i => finSumC (fun j => f i j)) =
      finSumC (fun j => finSumC (fun i => f i j)) := by
  have aux : ∀ (l : List (Fin m)),
      l.foldl (fun acc i => acc + finSumC (fun j => f i j)) 0 =
        finSumC (fun j => l.foldl (fun acc i => acc + f i j) 0) := by
    intro l; induction l with
    | nil => simp only [List.foldl_nil]; exact finSumC_zero.symm
    | cons a t ih =>
      simp only [List.foldl_cons]; rw [foldlC_add_shift, ih]
      have h2 : finSumC (fun j => t.foldl (fun acc i => acc + f i j) (0 + f a j)) =
          finSumC (fun j => f a j + t.foldl (fun acc i => acc + f i j) 0) :=
        finSumC_congr fun j => by rw [foldlC_add_shift, CReal.zero_add]
      rw [h2, finSumC_add, CReal.zero_add]
  exact aux (List.finRange m)

public theorem cAbs_finSumC_le {n : Nat} (f : Fin n → CReal) :
    cAbs (finSumC f) ≤ finSumC (fun i => cAbs (f i)) := by
  rw [cAbs_le_iff]
  refine ⟨?_, finSumC_le fun i => le_cAbs (f i)⟩
  rw [← finSumC_neg]
  exact finSumC_le fun i => neg_cAbs_le (f i)

public theorem finSumC_ofRat {n : Nat} (f : Fin n → Rat) :
    finSumC (fun i => CReal.ofRat (f i)) = CReal.ofRat (finSumRat f) := by
  unfold finSumC finSumRat
  have aux : ∀ (l : List (Fin n)),
      l.foldl (fun acc i => acc + CReal.ofRat (f i)) 0 =
        CReal.ofRat (l.foldl (fun acc i => acc + f i) 0) := by
    intro l; induction l with
    | nil => rfl
    | cons a t ih =>
      simp only [List.foldl_cons]
      rw [foldlC_add_shift t (fun i => CReal.ofRat (f i)), ih, CReal.zero_add,
        ← CReal.ofRat_add, foldlRat_add_shift t f (0 + f a), Rat.zero_add]
  exact aux (List.finRange n)

theorem finSumC_succ {n : Nat} (f : Fin (n + 1) → CReal) :
    finSumC f = f 0 + finSumC (fun i : Fin n => f i.succ) := by
  unfold finSumC
  rw [List.finRange_succ, List.foldl_cons, foldlC_add_shift]
  have hmap : ∀ (l : List (Fin n)),
      (l.map Fin.succ).foldl (fun acc i => acc + f i) 0 =
        l.foldl (fun acc i => acc + f i.succ) 0 := by
    intro l; induction l with
    | nil => rfl
    | cons a t ih =>
      simp only [List.map_cons, List.foldl_cons]
      rw [foldlC_add_shift (t.map Fin.succ) f, foldlC_add_shift t (fun i => f i.succ), ih]
  rw [hmap, CReal.zero_add]

theorem finSumRat_nonneg {n : Nat} {f : Fin n → Rat} (h : ∀ i, (0 : Rat) ≤ f i) :
    (0 : Rat) ≤ finSumRat f := by
  have hC : (0 : CReal) ≤ CReal.ofRat (finSumRat f) := by
    rw [← finSumC_ofRat]
    exact finSumC_nonneg fun i => (CReal.ofRat_le_iff 0 _).mpr (h i)
  exact (CReal.ofRat_le_iff 0 _).mp hC

theorem finMaxC_nonneg {n : Nat} (f : Fin n → CReal) : (0 : CReal) ≤ finMaxC f := by
  unfold finMaxC
  have aux : ∀ (l : List (Fin n)) (init : CReal), (0 : CReal) ≤ init →
      (0 : CReal) ≤ l.foldl (fun acc i => cMax acc (f i)) init := by
    intro l; induction l with
    | nil => intro init hi; exact hi
    | cons a t ih =>
      intro init hi; simp only [List.foldl_cons]
      exact ih (cMax init (f a)) (CReal.le_trans hi (le_cMax_left init (f a)))
  exact aux (List.finRange n) 0 (CReal.le_refl 0)

theorem le_finMaxC {n : Nat} (f : Fin n → CReal) (j : Fin n) : f j ≤ finMaxC f := by
  unfold finMaxC
  have aux : ∀ (l : List (Fin n)) (init : CReal), j ∈ l →
      f j ≤ l.foldl (fun acc i => cMax acc (f i)) init := by
    intro l; induction l with
    | nil => intro _ hj; exact absurd hj List.not_mem_nil
    | cons a t ih =>
      intro init hj; simp only [List.foldl_cons]
      rcases List.mem_cons.mp hj with rfl | ht
      · have h1 : f j ≤ cMax init (f j) := le_cMax_right init (f j)
        have hmono : ∀ (l' : List (Fin n)) (u v : CReal), u ≤ v →
            u ≤ l'.foldl (fun acc i => cMax acc (f i)) v := by
          intro l'; induction l' with
          | nil => intro u v huv; exact huv
          | cons b tb iht =>
            intro u v huv; simp only [List.foldl_cons]
            exact iht u (cMax v (f b)) (CReal.le_trans huv (le_cMax_left v (f b)))
        exact hmono t (f j) (cMax init (f j)) h1
      · exact ih (cMax init (f a)) ht
  exact aux (List.finRange n) 0 (List.mem_finRange j)

theorem finMaxC_le {n : Nat} {f : Fin n → CReal} {B : CReal}
    (hB : (0 : CReal) ≤ B) (h : ∀ i, f i ≤ B) : finMaxC f ≤ B := by
  unfold finMaxC
  have aux : ∀ (l : List (Fin n)) (init : CReal), init ≤ B →
      l.foldl (fun acc i => cMax acc (f i)) init ≤ B := by
    intro l; induction l with
    | nil => intro init hi; exact hi
    | cons a t ih =>
      intro init hi; simp only [List.foldl_cons]
      exact ih (cMax init (f a)) (cMax_le_iff.mpr ⟨hi, h a⟩)
  exact aux (List.finRange n) 0 hB


/-! ### Constructive Cauchy Completeness of `CReal` -/

private theorem cReal_approx_dist (u : RegSeq) (k : Nat) :
    cAbs (Quotient.mk RegSeq.setoid u - CReal.ofRat (u.approx k)) ≤
      CReal.ofRat (twoPowInv k) := by
  have hball : CReal.inBall (Quotient.mk RegSeq.setoid u)
      ⟨u.approx k, twoPowInv k, twoPowInv_nonneg_k k⟩ :=
    CReal.inBall_of_approx u _ fun n => by rw [Rat.add_comm]; exact u.regular n k
  rw [cAbs_le_iff]
  have h1 := hball.1; have h2 := hball.2
  rw [CReal.ofRat_sub] at h1; rw [CReal.ofRat_add] at h2
  exact ⟨c_neg_le_sub_of_sub_le h1, c_sub_le_of_le_add h2⟩


/-- **Constructive Cauchy Completeness of `CReal`**: given a sequence `x : Nat → CReal`
with Cauchy modulus `N : Nat → Nat`, construct its exact limit `L : CReal` via Bishop
`RegSeq` diagonalization with the sharp error bound `|x n - L| ≤ 2^{-k}` for `n ≥ N k`. -/
public theorem cReal_cauchy_limit (x : Nat → CReal) (N : Nat → Nat)
    (hC : ∀ k m n : Nat, N k ≤ m → N k ≤ n →
      cAbs (x m - x n) ≤ CReal.ofRat (twoPowInv k)) :
    ∃ L : CReal, CRealTendsto x L ∧
      ∀ k n : Nat, N k ≤ n → cAbs (x n - L) ≤ CReal.ofRat (twoPowInv k) := by
  let approxFn : Nat → Rat := fun k => (repOf (x (N (k + 2)))).approx (k + 2)
  have hApprox : ∀ k : Nat,
      cAbs (x (N (k + 2)) - CReal.ofRat (approxFn k)) ≤ CReal.ofRat (twoPowInv (k + 2)) := by
    intro k
    have h := cReal_approx_dist (repOf (x (N (k + 2)))) (k + 2)
    rwa [mk_repOf] at h
  let Lseq : RegSeq := {
    approx := approxFn
    regular := fun m n => by
      let M := max (N (m + 2)) (N (n + 2))
      have hm1 := hApprox m
      have hn1 := hApprox n
      have hcm := hC (m + 2) (N (m + 2)) M (Nat.le_refl _) (Nat.le_max_left _ _)
      have hcn := hC (n + 2) M (N (n + 2)) (Nat.le_max_right _ _) (Nat.le_refl _)
      have htri1 := cAbs_sub_le (CReal.ofRat (approxFn m)) (x (N (m + 2)))
        (CReal.ofRat (approxFn n))
      have htri2 := cAbs_sub_le (x (N (m + 2))) (x M) (CReal.ofRat (approxFn n))
      have htri3 := cAbs_sub_le (x M) (x (N (n + 2))) (CReal.ofRat (approxFn n))
      rw [cAbs_sub_comm (CReal.ofRat (approxFn m)) (x (N (m + 2)))] at htri1
      have h2m := twoPowInv_add_self_k (m + 1)
      have h2n := twoPowInv_add_self_k (n + 1)
      have ham := twoPowInv_anti_k (Nat.le_succ m)
      have han := twoPowInv_anti_k (Nat.le_succ n)
      have hC_le : cAbs (CReal.ofRat (approxFn m) - CReal.ofRat (approxFn n)) ≤
          CReal.ofRat (twoPowInv m + twoPowInv n) := by
        have hmC : CReal.ofRat (twoPowInv (m + 2)) + CReal.ofRat (twoPowInv (m + 2)) ≤
            CReal.ofRat (twoPowInv m) := by
          rw [← CReal.ofRat_add, h2m]; exact (CReal.ofRat_le_iff _ _).mpr ham
        have hnC : CReal.ofRat (twoPowInv (n + 2)) + CReal.ofRat (twoPowInv (n + 2)) ≤
            CReal.ofRat (twoPowInv n) := by
          rw [← CReal.ofRat_add, h2n]; exact (CReal.ofRat_le_iff _ _).mpr han
        rw [CReal.ofRat_add]
        have hs1 := CReal.le_trans htri3 (c_add_le hcn hn1)
        have hs2 := CReal.le_trans htri1 (c_add_le hm1 (CReal.le_trans htri2 (c_add_le hcm hs1)))
        rw [← CReal.add_assoc] at hs2
        exact CReal.le_trans hs2 (c_add_le hmC hnC)
      rw [← CReal.ofRat_sub, cAbs_ofRat] at hC_le
      exact (CReal.ofRat_le_iff _ _).mp hC_le
  }
  let L : CReal := Quotient.mk RegSeq.setoid Lseq
  have hErr : ∀ k n : Nat, N k ≤ n → cAbs (x n - L) ≤ CReal.ofRat (twoPowInv k) := by
    intro k n hkn
    apply CReal.le_of_forall_add_twoPowInv (C := 2) (by decide)
    intro j
    let M := max n (N (j + 2))
    have h1 := hC k n M hkn (Nat.le_trans hkn (Nat.le_max_left _ _))
    have h2 := hC (j + 2) M (N (j + 2)) (Nat.le_max_right _ _) (Nat.le_refl _)
    have h3 := hApprox j
    have h4 : cAbs (CReal.ofRat (approxFn j) - L) ≤ CReal.ofRat (twoPowInv j) := by
      rw [cAbs_sub_comm]; exact cReal_approx_dist Lseq j
    have ht1 := cAbs_sub_le (x n) (x M) L
    have ht2 := cAbs_sub_le (x M) (x (N (j + 2))) L
    have ht3 := cAbs_sub_le (x (N (j + 2))) (CReal.ofRat (approxFn j)) L
    have h2j := twoPowInv_add_self_k (j + 1)
    have haj := twoPowInv_anti_k (Nat.le_succ j)
    have hsum : CReal.ofRat (twoPowInv (j + 2)) + CReal.ofRat (twoPowInv (j + 2)) +
        CReal.ofRat (twoPowInv j) ≤ CReal.ofRat (2 * twoPowInv j) := by
      rw [← CReal.ofRat_add, ← CReal.ofRat_add]
      exact (CReal.ofRat_le_iff _ _).mpr
        (by rw [h2j, r_two_mul]; exact Rat.add_le_add_right.mpr haj)
    have hs1 := CReal.le_trans ht3 (c_add_le h3 h4)
    have hs2 := CReal.le_trans ht2 (c_add_le h2 hs1)
    rw [← CReal.add_assoc] at hs2
    exact CReal.le_trans ht1 (c_add_le h1 (CReal.le_trans hs2 hsum))
  refine ⟨L, fun ε hε => ?_, hErr⟩
  obtain ⟨k, hk⟩ := cReal_exists_twoPowInv_lt hε
  exact ⟨N k, fun n hn => CReal.le_trans (hErr k n hn) hk.1⟩

/-- Uniqueness of limits in `CReal`. -/
public theorem cRealTendsto_unique {x : Nat → CReal} {L1 L2 : CReal}
    (h1 : CRealTendsto x L1) (h2 : CRealTendsto x L2) : L1 = L2 := by
  have hle : cAbs (L1 - L2) ≤ 0 := by
    apply CReal.le_of_forall_add_twoPowInv (C := 2) (by decide)
    intro k
    have hpos : (0 : CReal) < CReal.ofRat (twoPowInv k) :=
      (c_ofRat_lt_iff 0 _).mpr (twoPowInv_pos_k k)
    obtain ⟨N1, hN1⟩ := h1 (CReal.ofRat (twoPowInv k)) hpos
    obtain ⟨N2, hN2⟩ := h2 (CReal.ofRat (twoPowInv k)) hpos
    let n := max N1 N2
    have ha := hN1 n (Nat.le_max_left _ _)
    have hb := hN2 n (Nat.le_max_right _ _)
    have ht := cAbs_sub_le L1 (x n) L2
    rw [cAbs_sub_comm L1 (x n)] at ht
    have h2r : CReal.ofRat (2 * twoPowInv k) =
        CReal.ofRat (twoPowInv k) + CReal.ofRat (twoPowInv k) := by
      rw [← CReal.ofRat_add, r_two_mul]
    rw [CReal.zero_add, h2r]
    exact CReal.le_trans ht (c_add_le ha hb)
  have h0 : cAbs (L1 - L2) = 0 := CReal.le_antisymm hle (cAbs_nonneg _)
  exact CReal.sub_eq_zero_iff.mp (cAbs_eq_zero_iff.mp h0)

theorem cRealTendsto_const (c : CReal) : CRealTendsto (fun _ => c) c :=
  fun _ hε => ⟨0, fun _ _ => by rw [CReal.sub_self, cAbs_zero]; exact hε.1⟩

theorem cRealTendsto_le {x y : Nat → CReal} {L1 L2 : CReal}
    (hxy : ∀ n, x n ≤ y n) (hx : CRealTendsto x L1) (hy : CRealTendsto y L2) : L1 ≤ L2 := by
  apply CReal.le_of_forall_add_twoPowInv (C := 2) (by decide)
  intro k
  have hpos : (0 : CReal) < CReal.ofRat (twoPowInv k) :=
    (c_ofRat_lt_iff 0 _).mpr (twoPowInv_pos_k k)
  obtain ⟨N1, hN1⟩ := hx (CReal.ofRat (twoPowInv k)) hpos
  obtain ⟨N2, hN2⟩ := hy (CReal.ofRat (twoPowInv k)) hpos
  let n := max N1 N2
  have ha := cAbs_le_iff.mp (hN1 n (Nat.le_max_left _ _))
  have hb := cAbs_le_iff.mp (hN2 n (Nat.le_max_right _ _))
  have hle := hxy n
  have h2r : CReal.ofRat (2 * twoPowInv k) =
      CReal.ofRat (twoPowInv k) + CReal.ofRat (twoPowInv k) := by
    rw [← CReal.ofRat_add, r_two_mul]
  rw [h2r, ← CReal.add_assoc]
  exact CReal.le_trans (c_le_add_of_neg_le_sub ha.1)
    (CReal.add_le_add_right _ (CReal.le_trans hle (c_le_add_of_sub_le hb.2)))

public theorem cRealTendsto_in_interval {x : Nat → CReal} {a b L : CReal}
    (hin : ∀ n, a ≤ x n ∧ x n ≤ b) (hx : CRealTendsto x L) : a ≤ L ∧ L ≤ b :=
  ⟨cRealTendsto_le (fun n => (hin n).1) (cRealTendsto_const a) hx,
   cRealTendsto_le (fun n => (hin n).2) hx (cRealTendsto_const b)⟩

theorem cRealTendsto_neg {x : Nat → CReal} {L : CReal} (hx : CRealTendsto x L) :
    CRealTendsto (fun n => -x n) (-L) := by
  intro ε hε
  obtain ⟨N, hN⟩ := hx ε hε
  refine ⟨N, fun n hn => ?_⟩
  rw [c_neg_sub_neg, cAbs_neg]
  exact hN n hn

theorem cRealTendsto_add {x y : Nat → CReal} {Lx Ly : CReal}
    (hx : CRealTendsto x Lx) (hy : CRealTendsto y Ly) :
    CRealTendsto (fun n => x n + y n) (Lx + Ly) := by
  intro ε hε
  have h2 : (0 : CReal) < ε / 2 := c_div_pos hε c_two_pos
  obtain ⟨N1, hN1⟩ := hx (ε / 2) h2
  obtain ⟨N2, hN2⟩ := hy (ε / 2) h2
  refine ⟨max N1 N2, fun n hn => ?_⟩
  have h1 := hN1 n (Nat.le_trans (Nat.le_max_left _ _) hn)
  have h2' := hN2 n (Nat.le_trans (Nat.le_max_right _ _) hn)
  rw [c_add_sub_add]
  exact CReal.le_trans (cAbs_add_le _ _) (c_half_add_half ε ▸ c_add_le h1 h2')

theorem cRealTendsto_sub {x y : Nat → CReal} {Lx Ly : CReal}
    (hx : CRealTendsto x Lx) (hy : CRealTendsto y Ly) :
    CRealTendsto (fun n => x n - y n) (Lx - Ly) := by
  have h := cRealTendsto_add hx (cRealTendsto_neg hy)
  simpa [CReal.sub_eq_add_neg] using h

theorem cRealTendsto_mul_const {x : Nat → CReal} {L : CReal} (c : CReal)
    (hx : CRealTendsto x L) : CRealTendsto (fun n => c * x n) (c * L) := by
  intro ε hε
  let M : CReal := cAbs c + 1
  have hMpos : (0 : CReal) < M := c_pos_add_one (cAbs_nonneg c)
  have hδ : (0 : CReal) < ε / M := c_div_pos hε hMpos
  obtain ⟨N, hN⟩ := hx (ε / M) hδ
  refine ⟨N, fun n hn => ?_⟩
  rw [← CReal.mul_sub, cAbs_mul]
  have h1 : cAbs c * cAbs (x n - L) ≤ M * (ε / M) :=
    CReal.le_trans (CReal.mul_le_mul_of_nonneg_left (hN n hn) (cAbs_nonneg c))
      (CReal.mul_le_mul_of_nonneg_right (c_self_le_add c_zero_le_one) hδ.1)
  rwa [c_mul_div_cancel_left hMpos.2.symm] at h1

public theorem cRealTendsto_mul {x y : Nat → CReal} {Lx Ly : CReal}
    (hx : CRealTendsto x Lx) (hy : CRealTendsto y Ly) :
    CRealTendsto (fun n => x n * y n) (Lx * Ly) := by
  intro ε hε
  obtain ⟨N0, hN0⟩ := hx 1 c_zero_lt_one
  let Bx : CReal := cAbs Lx + 1
  let By : CReal := cAbs Ly + 1
  have hBx : (0 : CReal) < Bx := c_pos_add_one (cAbs_nonneg Lx)
  have hBy : (0 : CReal) < By := c_pos_add_one (cAbs_nonneg Ly)
  have hε2 : (0 : CReal) < ε / 2 := c_div_pos hε c_two_pos
  have hδx : (0 : CReal) < (ε / 2) / By := c_div_pos hε2 hBy
  have hδy : (0 : CReal) < (ε / 2) / Bx := c_div_pos hε2 hBx
  obtain ⟨N1, hN1⟩ := hx ((ε / 2) / By) hδx
  obtain ⟨N2, hN2⟩ := hy ((ε / 2) / Bx) hδy
  refine ⟨max N0 (max N1 N2), fun n hn => ?_⟩
  have hn0 : N0 ≤ n := Nat.le_trans (Nat.le_max_left _ _) hn
  have hn1 : N1 ≤ n := Nat.le_trans (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)) hn
  have hn2 : N2 ≤ n := Nat.le_trans (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)) hn
  have hxn_bd : cAbs (x n) ≤ Bx := by
    have htri := cAbs_add_le (x n - Lx) Lx
    rw [c_sub_add_cancel] at htri
    have h1 := CReal.add_le_add_right (cAbs Lx) (hN0 n hn0)
    rw [CReal.add_comm 1 (cAbs Lx)] at h1
    exact CReal.le_trans htri h1
  rw [c_mul_diff]
  have ht := cAbs_add_le (x n * (y n - Ly)) ((x n - Lx) * Ly)
  rw [cAbs_mul, cAbs_mul] at ht
  have ht1 : cAbs (x n) * cAbs (y n - Ly) ≤ ε / 2 := by
    have h1 := CReal.mul_le_mul_of_nonneg_left (hN2 n hn2) (cAbs_nonneg (x n))
    have h2 := CReal.mul_le_mul_of_nonneg_right hxn_bd hδy.1
    rw [c_mul_div_cancel_left hBx.2.symm] at h2; exact CReal.le_trans h1 h2
  have ht2 : cAbs (x n - Lx) * cAbs Ly ≤ ε / 2 := by
    have h1 := CReal.mul_le_mul_of_nonneg_right (hN1 n hn1) (cAbs_nonneg Ly)
    have h2 := CReal.mul_le_mul_of_nonneg_left (c_self_le_add (a := cAbs Ly) c_zero_le_one) hδx.1
    rw [c_div_mul_cancel hBy.2.symm] at h2; exact CReal.le_trans h1 h2
  exact CReal.le_trans ht (c_half_add_half ε ▸ c_add_le ht1 ht2)

public theorem cRealTendsto_finSumC {m : Nat} {f : Fin m → Nat → CReal} {L : Fin m → CReal}
    (hf : ∀ i : Fin m, CRealTendsto (f i) (L i)) :
    CRealTendsto (fun n => finSumC (fun i => f i n)) (finSumC L) := by
  unfold finSumC
  have aux : ∀ (l : List (Fin m)),
      CRealTendsto (fun n => l.foldl (fun acc i => acc + f i n) 0)
        (l.foldl (fun acc i => acc + L i) 0) := by
    intro l; induction l with
    | nil => exact cRealTendsto_const 0
    | cons a t ih =>
      have h1 : (fun n => (a :: t).foldl (fun acc i => acc + f i n) 0) =
          (fun n => f a n + t.foldl (fun acc i => acc + f i n) 0) := by
        funext n; simp only [List.foldl_cons]; rw [foldlC_add_shift, CReal.zero_add]
      have h2 : (a :: t).foldl (fun acc i => acc + L i) 0 =
          L a + t.foldl (fun acc i => acc + L i) 0 := by
        simp only [List.foldl_cons]; rw [foldlC_add_shift, CReal.zero_add]
      rw [h1, h2]
      exact cRealTendsto_add (hf a) ih
  exact aux (List.finRange m)

/-- Geometric Cauchy bound: if `|x (k+1) - x k| ≤ C * κ^k` with `0 ≤ κ < 1`, then
`|x n - x m| ≤ C * κ^m / (1 - κ)` for `m ≤ n`. -/
theorem cReal_geom_tail_le {x : Nat → CReal} {C κ : CReal}
    (hC : (0 : CReal) ≤ C) (hκ0 : (0 : CReal) ≤ κ) (hκ1 : κ < 1)
    (hStep : ∀ k : Nat, cAbs (x (k + 1) - x k) ≤ C * cPow κ k)
    {m n : Nat} (hmn : m ≤ n) :
    cAbs (x n - x m) ≤ C * cPow κ m / (1 - κ) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hmn
  have h1κ : (0 : CReal) < 1 - κ := c_sub_pos hκ1
  have hinv_pos : (0 : CReal) < (1 - κ)⁻¹ := c_inv_pos h1κ
  have hAux : ∀ r : Nat, cAbs (x (m + r) - x m) * (1 - κ) ≤ C * (cPow κ m - cPow κ (m + r)) := by
    intro r; induction r with
    | zero =>
      simp [CReal.sub_self, cAbs_zero, CReal.zero_mul, CReal.mul_zero]; exact CReal.le_refl 0
    | succ j ih =>
      have htri := cAbs_sub_le (x (m + j + 1)) (x (m + j)) (x m)
      have hmul := CReal.mul_le_mul_of_nonneg_right htri h1κ.1
      have hs := CReal.mul_le_mul_of_nonneg_right (hStep (m + j)) h1κ.1
      have hpow : cPow κ (m + (j + 1)) = κ * cPow κ (m + j) := by
        rw [← Nat.add_assoc, cPow]
      rw [hpow]
      have hid : C * cPow κ (m + j) * (1 - κ) + C * (cPow κ m - cPow κ (m + j)) =
          C * (cPow κ m - κ * cPow κ (m + j)) := by
        rw [CReal.mul_assoc, ← CReal.mul_add]; congr 1
        rw [CReal.mul_sub, CReal.mul_one, CReal.mul_comm (cPow κ (m + j)) κ,
          CReal.sub_eq_add_neg, CReal.sub_eq_add_neg, CReal.sub_eq_add_neg,
          show cPow κ (m + j) + -(κ * cPow κ (m + j)) + (cPow κ m + -cPow κ (m + j)) =
            cPow κ m + -(κ * cPow κ (m + j)) + (cPow κ (m + j) + -cPow κ (m + j)) by ac_rfl,
          CReal.add_neg_cancel, CReal.add_zero]
      rw [← Nat.add_assoc]; rw [CReal.add_mul] at hmul
      exact CReal.le_trans hmul (hid ▸ c_add_le hs ih)
  have hbd := hAux d
  have hsub : C * (cPow κ m - cPow κ (m + d)) ≤ C * cPow κ m := by
    rw [CReal.mul_sub]; exact c_sub_le_self (CReal.mul_nonneg hC (cPow_nonneg hκ0 (m + d)))
  have hmul := CReal.mul_le_mul_of_nonneg_right (CReal.le_trans hbd hsub) hinv_pos.1
  rw [CReal.mul_assoc, CReal.mul_inv_cancel h1κ.2.symm, CReal.mul_one,
    ← CReal.div_eq_mul_inv] at hmul
  exact hmul

/-- Geometric Cauchy completeness on `CReal`. -/
public theorem cReal_geom_cauchy_limit {x : Nat → CReal} {C κ : CReal}
    (hC : (0 : CReal) ≤ C) (hκ0 : (0 : CReal) ≤ κ) (hκ1 : κ < 1)
    (hStep : ∀ k : Nat, cAbs (x (k + 1) - x k) ≤ C * cPow κ k) :
    ∃ L : CReal, CRealTendsto x L ∧
      ∀ n : Nat, cAbs (x n - L) ≤ C * cPow κ n / (1 - κ) := by
  have h1κ : (0 : CReal) < 1 - κ := c_sub_pos hκ1
  have hMod : ∀ k : Nat, ∃ N : Nat,
      ∀ m n : Nat, N ≤ m → N ≤ n → cAbs (x m - x n) ≤ CReal.ofRat (twoPowInv k) := by
    intro k
    let M : CReal := (C + 1) / (1 - κ)
    have hMpos : (0 : CReal) < M := c_div_pos (c_pos_add_one hC) h1κ
    have hε : (0 : CReal) < CReal.ofRat (twoPowInv k) / M :=
      c_div_pos ((c_ofRat_lt_iff 0 _).mpr (twoPowInv_pos_k k)) hMpos
    obtain ⟨N, hN⟩ := cPow_tendsto_zero hκ0 hκ1 (CReal.ofRat (twoPowInv k) / M) hε
    refine ⟨N, fun m n hm hn => ?_⟩
    have hbd : ∀ a b : Nat, N ≤ a → a ≤ b → cAbs (x b - x a) ≤ CReal.ofRat (twoPowInv k) := by
      intro a b ha hab
      have ht := cReal_geom_tail_le hC hκ0 hκ1 hStep hab
      have hka := hN a ha
      have hle1 : C * cPow κ a / (1 - κ) ≤ M * cPow κ a := by
        dsimp only [M]
        rw [CReal.div_eq_mul_inv, CReal.div_eq_mul_inv]
        have hinv := (c_inv_pos h1κ).1
        have hpa := cPow_nonneg hκ0 a
        have hm1 := CReal.mul_le_mul_of_nonneg_right (c_self_le_add (a := C) c_zero_le_one) hpa
        have hm2 := CReal.mul_le_mul_of_nonneg_right hm1 hinv
        rwa [show (C + 1) * cPow κ a * (1 - κ)⁻¹ = (C + 1) * (1 - κ)⁻¹ * cPow κ a by ac_rfl] at hm2
      have hle2 : M * cPow κ a ≤ M * (CReal.ofRat (twoPowInv k) / M) :=
        CReal.mul_le_mul_of_nonneg_left hka hMpos.1
      rw [c_mul_div_cancel_left hMpos.2.symm] at hle2
      exact CReal.le_trans ht (CReal.le_trans hle1 hle2)
    by_cases hmn : m ≤ n
    · rw [cAbs_sub_comm]; exact hbd m n hm hmn
    · exact hbd n m hn (Nat.le_of_not_ge hmn)
  let Nfn : Nat → Nat := fun k => Classical.choose (hMod k)
  have hNfn : ∀ k m n, Nfn k ≤ m → Nfn k ≤ n →
      cAbs (x m - x n) ≤ CReal.ofRat (twoPowInv k) :=
    fun k => Classical.choose_spec (hMod k)
  obtain ⟨L, hLim, _⟩ := cReal_cauchy_limit x Nfn hNfn
  refine ⟨L, hLim, fun n => ?_⟩
  have hle_tail : ∀ j : Nat,
      x n - CReal.ofRat 0 ≤ x (n + j) + C * cPow κ n / (1 - κ) ∧
      x (n + j) - C * cPow κ n / (1 - κ) ≤ x n := by
    intro j
    have h := cAbs_le_iff.mp (cReal_geom_tail_le hC hκ0 hκ1 hStep (Nat.le_add_right n j))
    exact ⟨by rw [CReal.ofRat_zero, CReal.sub_zero]; exact c_le_add_of_neg_le_sub h.1,
      c_sub_le_of_le_add (CReal.add_comm _ _ ▸ c_le_add_of_sub_le h.2)⟩
  have hshift : CRealTendsto (fun j => x (n + j)) L := by
    intro ε hε; obtain ⟨M, hM⟩ := hLim ε hε
    exact ⟨M, fun j hj => hM (n + j) (Nat.le_trans hj (Nat.le_add_left j n))⟩
  have hlo := cRealTendsto_le (fun j => (hle_tail j).2)
    (cRealTendsto_sub hshift (cRealTendsto_const _)) (cRealTendsto_const (x n))
  have hhi := cRealTendsto_le (fun j => (hle_tail j).1)
    (cRealTendsto_const _) (cRealTendsto_add hshift (cRealTendsto_const _))
  rw [CReal.ofRat_zero, CReal.sub_zero] at hhi
  exact cAbs_le_iff.mpr ⟨c_neg_le_sub_of_sub_le hlo, c_sub_le_of_le_add hhi⟩


/-! ## 2. Vectors, Matrices, `ℓ_∞` Norms, & Submultiplicativity -/

@[expose] public section

/-- Real vector in `CReal^m`. -/
abbrev VecC (m : Nat) : Type := Fin m → CReal

/-- Real matrix in `CReal^{m × n}`. -/
abbrev MatC (m n : Nat) : Type := Fin m → Fin n → CReal

def vecZero (m : Nat) : VecC m := fun _ => 0
def vecAdd {m : Nat} (u v : VecC m) : VecC m := fun i => u i + v i
def vecSub {m : Nat} (u v : VecC m) : VecC m := fun i => u i - v i
def vecNeg {m : Nat} (u : VecC m) : VecC m := fun i => -u i
def vecSmul {m : Nat} (c : CReal) (u : VecC m) : VecC m := fun i => c * u i

/-- Vector `ℓ_∞` norm `max_i |v i|`. -/
noncomputable def vecInfNorm {m : Nat} (v : VecC m) : CReal :=
  finMaxC (fun i => cAbs (v i))

def matZero (m n : Nat) : MatC m n := fun _ _ => 0
def matId (m : Nat) : MatC m m := fun i j => if i = j then 1 else 0
def matAdd {m n : Nat} (A B : MatC m n) : MatC m n := fun i j => A i j + B i j
def matSub {m n : Nat} (A B : MatC m n) : MatC m n := fun i j => A i j - B i j
def matNeg {m n : Nat} (A : MatC m n) : MatC m n := fun i j => -A i j

def matVecMul {m n : Nat} (A : MatC m n) (v : VecC n) : VecC m :=
  fun i => finSumC (fun j => A i j * v j)

def matMul {m k n : Nat} (A : MatC m k) (B : MatC k n) : MatC m n :=
  fun i j => finSumC (fun r => A i r * B r j)

def matPow {m : Nat} (A : MatC m m) : Nat → MatC m m
  | 0 => matId m
  | k + 1 => matMul A (matPow A k)

/-- Induced `ℓ_∞` matrix norm `max_i ∑_j |A i j|`. -/
noncomputable def matInfNorm {m n : Nat} (A : MatC m n) : CReal :=
  finMaxC (fun i => finSumC (fun j => cAbs (A i j)))

/-- Entrywise convergence of a vector sequence. -/
def VecTendsto {m : Nat} (v : Nat → VecC m) (L : VecC m) : Prop :=
  ∀ i : Fin m, CRealTendsto (fun k => v k i) (L i)

/-- Entrywise convergence of a matrix sequence. -/
def MatTendsto {m n : Nat} (A : Nat → MatC m n) (L : MatC m n) : Prop :=
  ∀ (i : Fin m) (j : Fin n), CRealTendsto (fun k => A k i j) (L i j)

end


public theorem vecInfNorm_nonneg {m : Nat} (v : VecC m) : (0 : CReal) ≤ vecInfNorm v :=
  finMaxC_nonneg _

public theorem cAbs_le_vecInfNorm {m : Nat} (v : VecC m) (i : Fin m) : cAbs (v i) ≤ vecInfNorm v :=
  le_finMaxC (fun k => cAbs (v k)) i

public theorem vecInfNorm_le {m : Nat} {v : VecC m} {B : CReal}
    (hB : (0 : CReal) ≤ B) (h : ∀ i, cAbs (v i) ≤ B) : vecInfNorm v ≤ B :=
  finMaxC_le hB h

theorem vecInfNorm_eq_zero_iff {m : Nat} {v : VecC m} :
    vecInfNorm v = 0 ↔ v = vecZero m := by
  constructor
  · intro h; funext i
    have h1 := cAbs_le_vecInfNorm v i
    have h0 := cAbs_nonneg (v i)
    exact cAbs_eq_zero_iff.mp (CReal.le_antisymm (h ▸ h1) h0)
  · intro h; subst h
    exact CReal.le_antisymm
      (vecInfNorm_le (CReal.le_refl 0) fun _ => by simp [vecZero, cAbs_zero, CReal.le_refl])
      (vecInfNorm_nonneg _)

theorem vecInfNorm_zero (m : Nat) : vecInfNorm (vecZero m) = 0 :=
  vecInfNorm_eq_zero_iff.mpr rfl

theorem vecInfNorm_neg {m : Nat} (u : VecC m) : vecInfNorm (vecNeg u) = vecInfNorm u := by
  unfold vecInfNorm vecNeg
  have heq : (fun i => cAbs (-u i)) = (fun i => cAbs (u i)) := funext fun i => cAbs_neg (u i)
  rw [heq]

public theorem vecInfNorm_add_le {m : Nat} (u v : VecC m) :
    vecInfNorm (vecAdd u v) ≤ vecInfNorm u + vecInfNorm v := by
  apply vecInfNorm_le (CReal.add_nonneg (vecInfNorm_nonneg u) (vecInfNorm_nonneg v))
  intro i
  have h1 := cAbs_add_le (u i) (v i)
  have h2 := cAbs_le_vecInfNorm u i
  have h3 := cAbs_le_vecInfNorm v i
  unfold vecAdd; exact CReal.le_trans h1 (c_add_le h2 h3)

public theorem vecInfNorm_sub_comm {m : Nat} (u v : VecC m) :
    vecInfNorm (vecSub u v) = vecInfNorm (vecSub v u) := by
  unfold vecInfNorm vecSub
  have heq : (fun i => cAbs (u i - v i)) = (fun i => cAbs (v i - u i)) :=
    funext fun i => cAbs_sub_comm (u i) (v i)
  rw [heq]

theorem vecInfNorm_sub_le {m : Nat} (u v w : VecC m) :
    vecInfNorm (vecSub u w) ≤ vecInfNorm (vecSub u v) + vecInfNorm (vecSub v w) := by
  apply vecInfNorm_le (CReal.add_nonneg (vecInfNorm_nonneg _) (vecInfNorm_nonneg _))
  intro i
  have h1 := cAbs_sub_le (u i) (v i) (w i)
  have h2 := cAbs_le_vecInfNorm (vecSub u v) i
  have h3 := cAbs_le_vecInfNorm (vecSub v w) i
  unfold vecSub at h2 h3 ⊢; exact CReal.le_trans h1 (c_add_le h2 h3)

theorem vecSub_eq_zero_iff {m : Nat} {u v : VecC m} : vecSub u v = vecZero m ↔ u = v := by
  constructor
  · intro h; funext i; exact CReal.sub_eq_zero_iff.mp (congrFun h i)
  · intro h; subst h; funext i; exact CReal.sub_self (u i)

theorem matVecMul_add {m n : Nat} (A : MatC m n) (u v : VecC n) :
    matVecMul A (vecAdd u v) = vecAdd (matVecMul A u) (matVecMul A v) := by
  funext i; unfold matVecMul vecAdd
  rw [finSumC_congr (fun j => CReal.mul_add (A i j) (u j) (v j)), finSumC_add]

public theorem matVecMul_sub {m n : Nat} (A : MatC m n) (u v : VecC n) :
    matVecMul A (vecSub u v) = vecSub (matVecMul A u) (matVecMul A v) := by
  funext i; unfold matVecMul vecSub
  rw [finSumC_congr (fun j => CReal.mul_sub (A i j) (u j) (v j)), finSumC_sub]

theorem matVecMul_smul {m n : Nat} (A : MatC m n) (c : CReal) (v : VecC n) :
    matVecMul A (vecSmul c v) = vecSmul c (matVecMul A v) := by
  funext i; unfold matVecMul vecSmul
  rw [finSumC_congr (fun j => show A i j * (c * v j) = c * (A i j * v j) by ac_rfl),
    finSumC_mul_left]

public theorem matVecMul_zero {m n : Nat} (A : MatC m n) :
    matVecMul A (vecZero n) = vecZero m := by
  funext i; unfold matVecMul vecZero
  rw [finSumC_congr (fun j => CReal.mul_zero (A i j)), finSumC_zero]

public theorem matSub_vecMul {m n : Nat} (A B : MatC m n) (v : VecC n) :
    matVecMul (matSub A B) v = vecSub (matVecMul A v) (matVecMul B v) := by
  funext i; unfold matVecMul matSub vecSub
  rw [finSumC_congr (fun j => CReal.sub_mul (A i j) (B i j) (v j)), finSumC_sub]

public theorem matId_vecMul {m : Nat} (v : VecC m) : matVecMul (matId m) v = v := by
  funext i; unfold matVecMul matId
  rw [finSumC_congr (fun j => show (if i = j then (1 : CReal) else 0) * v j =
      if i = j then v i else 0 by by_cases h : i = j <;> simp [h, CReal.one_mul, CReal.zero_mul])]
  exact finSumC_ite_eq_right i (v i)

public theorem matMul_vecMul {m k n : Nat} (A : MatC m k) (B : MatC k n) (v : VecC n) :
    matVecMul (matMul A B) v = matVecMul A (matVecMul B v) := by
  funext i; unfold matVecMul matMul
  rw [finSumC_congr (fun j => (finSumC_mul_right (fun r => A i r * B r j) (v j)).symm),
    finSumC_swap]
  refine finSumC_congr fun r => ?_
  rw [← finSumC_mul_left]
  exact finSumC_congr fun j => CReal.mul_assoc (A i r) (B r j) (v j)

theorem matMul_assoc {m k l n : Nat} (A : MatC m k) (B : MatC k l) (C : MatC l n) :
    matMul (matMul A B) C = matMul A (matMul B C) := by
  funext i j; unfold matMul
  rw [finSumC_congr (fun s => (finSumC_mul_right (fun r => A i r * B r s) (C s j)).symm),
    finSumC_swap]
  refine finSumC_congr fun r => ?_
  rw [← finSumC_mul_left]
  exact finSumC_congr fun s => CReal.mul_assoc (A i r) (B r s) (C s j)

theorem matId_mul {m n : Nat} (A : MatC m n) : matMul (matId m) A = A := by
  funext i j; unfold matMul matId
  rw [finSumC_congr (fun r => show (if i = r then (1 : CReal) else 0) * A r j =
      if i = r then A i j else 0 by by_cases h : i = r <;> simp [h, CReal.one_mul, CReal.zero_mul])]
  exact finSumC_ite_eq_right i (A i j)

theorem matMul_id {m n : Nat} (A : MatC m n) : matMul A (matId n) = A := by
  funext i j; unfold matMul matId
  rw [finSumC_congr (fun r => show A i r * (if r = j then (1 : CReal) else 0) =
      if r = j then A i j else 0 by by_cases h : r = j <;> simp [h, CReal.mul_one, CReal.mul_zero])]
  exact finSumC_ite_eq j (A i j)

theorem matMul_add {m k n : Nat} (A : MatC m k) (B C : MatC k n) :
    matMul A (matAdd B C) = matAdd (matMul A B) (matMul A C) := by
  funext i j; unfold matMul matAdd
  rw [finSumC_congr (fun r => CReal.mul_add (A i r) (B r j) (C r j)), finSumC_add]

theorem matAdd_mul {m k n : Nat} (A B : MatC m k) (C : MatC k n) :
    matMul (matAdd A B) C = matAdd (matMul A C) (matMul B C) := by
  funext i j; unfold matMul matAdd
  rw [finSumC_congr (fun r => CReal.add_mul (A i r) (B i r) (C r j)), finSumC_add]

theorem matMul_sub {m k n : Nat} (A : MatC m k) (B C : MatC k n) :
    matMul A (matSub B C) = matSub (matMul A B) (matMul A C) := by
  funext i j; unfold matMul matSub
  rw [finSumC_congr (fun r => CReal.mul_sub (A i r) (B r j) (C r j)), finSumC_sub]

theorem matSub_mul {m k n : Nat} (A B : MatC m k) (C : MatC k n) :
    matMul (matSub A B) C = matSub (matMul A C) (matMul B C) := by
  funext i j; unfold matMul matSub
  rw [finSumC_congr (fun r => CReal.sub_mul (A i r) (B i r) (C r j)), finSumC_sub]

theorem matMul_zero {m k n : Nat} (A : MatC m k) : matMul A (matZero k n) = matZero m n := by
  funext i j; unfold matMul matZero
  rw [finSumC_congr (fun r => CReal.mul_zero (A i r)), finSumC_zero]

theorem matZero_mul {m k n : Nat} (B : MatC k n) : matMul (matZero m k) B = matZero m n := by
  funext i j; unfold matMul matZero
  rw [finSumC_congr (fun r => CReal.zero_mul (B r j)), finSumC_zero]

theorem matPow_comm_self {m : Nat} (A : MatC m m) (k : Nat) :
    matMul A (matPow A k) = matMul (matPow A k) A := by
  induction k with
  | zero => rw [matPow, matMul_id, matId_mul]
  | succ j ih => rw [matPow, matMul_assoc, ih, ← matMul_assoc]

public theorem matInfNorm_nonneg {m n : Nat} (A : MatC m n) : (0 : CReal) ≤ matInfNorm A :=
  finMaxC_nonneg _

theorem row_sum_le_matInfNorm {m n : Nat} (A : MatC m n) (i : Fin m) :
    finSumC (fun j => cAbs (A i j)) ≤ matInfNorm A :=
  le_finMaxC (fun r => finSumC (fun j => cAbs (A r j))) i

public theorem matInfNorm_le {m n : Nat} {A : MatC m n} {B : CReal}
    (hB : (0 : CReal) ≤ B) (h : ∀ i, finSumC (fun j => cAbs (A i j)) ≤ B) :
    matInfNorm A ≤ B :=
  finMaxC_le hB h

theorem cAbs_entry_le_matInfNorm {m n : Nat} (A : MatC m n) (i : Fin m) (j : Fin n) :
    cAbs (A i j) ≤ matInfNorm A := by
  have h1 : cAbs (A i j) ≤ finSumC (fun k => cAbs (A i k)) := by
    rw [← finSumC_ite_eq j (cAbs (A i j))]
    refine finSumC_le fun k => ?_
    by_cases h : k = j
    · subst h; simp [CReal.le_refl]
    · simp [h, cAbs_nonneg]
  exact CReal.le_trans h1 (row_sum_le_matInfNorm A i)

/-- Submultiplicativity: `‖A * v‖_∞ ≤ ‖A‖_∞ * ‖v‖_∞`. -/
public theorem vecInfNorm_matVecMul_le {m n : Nat} (A : MatC m n) (v : VecC n) :
    vecInfNorm (matVecMul A v) ≤ matInfNorm A * vecInfNorm v := by
  apply vecInfNorm_le (CReal.mul_nonneg (matInfNorm_nonneg A) (vecInfNorm_nonneg v))
  intro i
  unfold matVecMul
  have h1 := cAbs_finSumC_le (fun j => A i j * v j)
  have h2 : finSumC (fun j => cAbs (A i j * v j)) ≤
      finSumC (fun j => cAbs (A i j) * vecInfNorm v) :=
    finSumC_le fun j => by
      rw [cAbs_mul]
      exact CReal.mul_le_mul_of_nonneg_left (cAbs_le_vecInfNorm v j) (cAbs_nonneg (A i j))
  rw [finSumC_mul_right] at h2
  have h3 := CReal.mul_le_mul_of_nonneg_right (row_sum_le_matInfNorm A i) (vecInfNorm_nonneg v)
  exact CReal.le_trans h1 (CReal.le_trans h2 h3)

/-- Submultiplicativity: `‖A * B‖_∞ ≤ ‖A‖_∞ * ‖B‖_∞`. -/
public theorem matInfNorm_matMul_le {m k n : Nat} (A : MatC m k) (B : MatC k n) :
    matInfNorm (matMul A B) ≤ matInfNorm A * matInfNorm B := by
  apply matInfNorm_le (CReal.mul_nonneg (matInfNorm_nonneg A) (matInfNorm_nonneg B))
  intro i
  unfold matMul
  have h1 : finSumC (fun j => cAbs (finSumC (fun r => A i r * B r j))) ≤
      finSumC (fun j => finSumC (fun r => cAbs (A i r) * cAbs (B r j))) :=
    finSumC_le fun j =>
      CReal.le_trans (cAbs_finSumC_le _)
        (finSumC_le fun r => by rw [cAbs_mul]; exact CReal.le_refl _)
  rw [finSumC_swap] at h1
  have h2 : finSumC (fun r => finSumC (fun j => cAbs (A i r) * cAbs (B r j))) ≤
      finSumC (fun r => cAbs (A i r) * matInfNorm B) :=
    finSumC_le fun r => by
      rw [finSumC_mul_left]
      exact CReal.mul_le_mul_of_nonneg_left (row_sum_le_matInfNorm B r) (cAbs_nonneg (A i r))
  rw [finSumC_mul_right] at h2
  have h3 := CReal.mul_le_mul_of_nonneg_right (row_sum_le_matInfNorm A i) (matInfNorm_nonneg B)
  exact CReal.le_trans h1 (CReal.le_trans h2 h3)

theorem matInfNorm_matId_le_one (m : Nat) : matInfNorm (matId m) ≤ 1 := by
  apply matInfNorm_le c_zero_le_one
  intro i; unfold matId
  rw [finSumC_congr (fun j => show cAbs (if i = j then (1 : CReal) else 0) =
      if i = j then 1 else 0 by
      by_cases h : i = j
      · simp [h, cAbs_of_nonneg c_zero_le_one]
      · simp [h, cAbs_zero])]
  rw [finSumC_ite_eq_right i 1]
  exact CReal.le_refl 1

theorem matInfNorm_matPow_le {m : Nat} (A : MatC m m) (k : Nat) :
    matInfNorm (matPow A k) ≤ cPow (matInfNorm A) k := by
  induction k with
  | zero => exact matInfNorm_matId_le_one m
  | succ j ih =>
    rw [matPow, cPow]
    exact CReal.le_trans (matInfNorm_matMul_le A (matPow A j))
      (CReal.mul_le_mul_of_nonneg_left ih (matInfNorm_nonneg A))

/-- Geometric Cauchy completeness on `VecC m`. -/
public theorem vec_geom_cauchy_limit {m : Nat} {v : Nat → VecC m} {C κ : CReal}
    (hC : (0 : CReal) ≤ C) (hκ0 : (0 : CReal) ≤ κ) (hκ1 : κ < 1)
    (hStep : ∀ k : Nat, vecInfNorm (vecSub (v (k + 1)) (v k)) ≤ C * cPow κ k) :
    ∃ L : VecC m, VecTendsto v L ∧
      ∀ n : Nat, vecInfNorm (vecSub (v n) L) ≤ C * cPow κ n / (1 - κ) := by
  have hCoord : ∀ i : Fin m, ∃ li : CReal,
      CRealTendsto (fun k => v k i) li ∧
      ∀ n : Nat, cAbs (v n i - li) ≤ C * cPow κ n / (1 - κ) := fun i =>
    cReal_geom_cauchy_limit hC hκ0 hκ1 fun k =>
      CReal.le_trans (cAbs_le_vecInfNorm (vecSub (v (k + 1)) (v k)) i) (hStep k)
  let L : VecC m := fun i => Classical.choose (hCoord i)
  have hL : ∀ i, CRealTendsto (fun k => v k i) (L i) ∧
      ∀ n, cAbs (v n i - L i) ≤ C * cPow κ n / (1 - κ) :=
    fun i => Classical.choose_spec (hCoord i)
  refine ⟨L, fun i => (hL i).1, fun n => ?_⟩
  have h1κ : (0 : CReal) < 1 - κ := c_sub_pos hκ1
  have hnn : (0 : CReal) ≤ C * cPow κ n / (1 - κ) := by
    rw [CReal.div_eq_mul_inv]
    exact CReal.mul_nonneg (CReal.mul_nonneg hC (cPow_nonneg hκ0 n)) (c_inv_pos h1κ).1
  exact vecInfNorm_le hnn fun i => (hL i).2 n

/-- Geometric Cauchy completeness on `MatC m n`. -/
public theorem mat_geom_cauchy_limit {m n : Nat} {A : Nat → MatC m n} {C κ : CReal}
    (hC : (0 : CReal) ≤ C) (hκ0 : (0 : CReal) ≤ κ) (hκ1 : κ < 1)
    (hStep : ∀ k : Nat, matInfNorm (matSub (A (k + 1)) (A k)) ≤ C * cPow κ k) :
    ∃ L : MatC m n, MatTendsto A L := by
  have hEntry : ∀ (i : Fin m) (j : Fin n), ∃ lij : CReal,
      CRealTendsto (fun k => A k i j) lij := fun i j => by
    obtain ⟨lij, hlim, _⟩ := cReal_geom_cauchy_limit (x := fun k => A k i j) hC hκ0 hκ1 fun k =>
      CReal.le_trans (cAbs_entry_le_matInfNorm (matSub (A (k + 1)) (A k)) i j) (hStep k)
    exact ⟨lij, hlim⟩
  exact ⟨fun i j => Classical.choose (hEntry i j), fun i j => Classical.choose_spec (hEntry i j)⟩

theorem vecTendsto_matVecMul {m n : Nat} {A : Nat → MatC m n} {LA : MatC m n}
    {v : Nat → VecC n} {Lv : VecC n} (hA : MatTendsto A LA) (hv : VecTendsto v Lv) :
    VecTendsto (fun k => matVecMul (A k) (v k)) (matVecMul LA Lv) := fun i =>
  cRealTendsto_finSumC fun j => cRealTendsto_mul (hA i j) (hv j)

theorem matTendsto_matMul_left {m k n : Nat} (A : MatC m k) {B : Nat → MatC k n} {LB : MatC k n}
    (hB : MatTendsto B LB) : MatTendsto (fun t => matMul A (B t)) (matMul A LB) := fun i j =>
  cRealTendsto_finSumC fun r => cRealTendsto_mul_const (A i r) (hB r j)

theorem matTendsto_matMul_right {m k n : Nat} {A : Nat → MatC m k} {LA : MatC m k} (B : MatC k n)
    (hA : MatTendsto A LA) : MatTendsto (fun t => matMul (A t) B) (matMul LA B) := fun i j => by
  have heq : (fun t => matMul (A t) B i j) =
      (fun t => finSumC (fun r => B r j * A t i r)) := by
    funext t; unfold matMul; exact finSumC_congr fun r => CReal.mul_comm _ _
  have heqL : matMul LA B i j = finSumC (fun r => B r j * LA i r) := by
    unfold matMul; exact finSumC_congr fun r => CReal.mul_comm _ _
  rw [heq, heqL]
  exact cRealTendsto_finSumC fun r => cRealTendsto_mul_const (B r j) (hA i r)

theorem matTendsto_unique {m n : Nat} {A : Nat → MatC m n} {L1 L2 : MatC m n}
    (h1 : MatTendsto A L1) (h2 : MatTendsto A L2) : L1 = L2 := by
  funext i j; exact cRealTendsto_unique (h1 i j) (h2 i j)


/-! ## 3. Neumann-Series Invertibility & Exact DOF (`= n - m`) -/

/-- Partial Neumann sums `S_N = ∑_{k=0}^{N-1} E^k`. -/
private def neumannSum {m : Nat} (E : MatC m m) : Nat → MatC m m
  | 0 => matZero m m
  | k + 1 => matAdd (neumannSum E k) (matPow E k)

private theorem neumannSum_mul_left {m : Nat} (M : MatC m m) (k : Nat) :
    let E := matSub (matId m) M
    matMul M (neumannSum E k) = matSub (matId m) (matPow E k) := by
  intro E; induction k with
  | zero =>
    rw [neumannSum, matPow, matMul_zero]
    funext i j; exact (CReal.sub_self _).symm
  | succ j ih =>
    rw [neumannSum, matMul_add, ih]
    have hME : M = matSub (matId m) E := by
      funext i r; exact (c_sub_sub_cancel _ _).symm
    conv => lhs; arg 2; rw [hME]
    have hsucc : matMul E (matPow E j) = matPow E (j + 1) := rfl
    rw [matSub_mul, matId_mul, hsucc]
    funext i r; exact c_sub_add_sub _ _ _

private theorem neumannSum_mul_right {m : Nat} (M : MatC m m) (k : Nat) :
    let E := matSub (matId m) M
    matMul (neumannSum E k) M = matSub (matId m) (matPow E k) := by
  intro E; induction k with
  | zero =>
    rw [neumannSum, matPow, matZero_mul]
    funext i r; exact (CReal.sub_self _).symm
  | succ j ih =>
    rw [neumannSum, matAdd_mul, ih]
    have hME : M = matSub (matId m) E := by
      funext i r; exact (c_sub_sub_cancel _ _).symm
    conv => lhs; arg 2; rw [hME]
    have hsucc : matMul E (matPow E j) = matPow E (j + 1) := rfl
    rw [matMul_sub, matMul_id, ← matPow_comm_self E j, hsucc]
    funext i r; exact c_sub_add_sub _ _ _

/-- **Neumann-Series Invertibility**: if `‖I - M‖_∞ ≤ κ < 1`, then `M` is two-sided invertible. -/
public theorem neumann_invertible {m : Nat} {M : MatC m m} {κ : CReal}
    (hκ0 : (0 : CReal) ≤ κ) (hκ1 : κ < 1)
    (hNorm : matInfNorm (matSub (matId m) M) ≤ κ) :
    ∃ S : MatC m m, matMul M S = matId m ∧ matMul S M = matId m := by
  let E := matSub (matId m) M
  have hStep : ∀ k : Nat,
      matInfNorm (matSub (neumannSum E (k + 1)) (neumannSum E k)) ≤ 1 * cPow κ k := by
    intro k
    have hdiff : matSub (neumannSum E (k + 1)) (neumannSum E k) = matPow E k := by
      funext i j
      change neumannSum E k i j + matPow E k i j - neumannSum E k i j = matPow E k i j
      rw [CReal.add_comm]; exact c_add_sub_cancel_right _ _
    rw [hdiff, CReal.one_mul]
    exact CReal.le_trans (matInfNorm_matPow_le E k)
      (cPow_mono (matInfNorm_nonneg E) hNorm k)
  obtain ⟨S, hSLim⟩ := mat_geom_cauchy_limit c_zero_le_one hκ0 hκ1 hStep
  have hPow0 : MatTendsto (fun k => matPow E k) (matZero m m) := fun i j ε hε => by
    obtain ⟨N, hN⟩ := cPow_tendsto_zero hκ0 hκ1 ε hε
    refine ⟨N, fun k hk => ?_⟩
    rw [show matPow E k i j - matZero m m i j = matPow E k i j from CReal.sub_zero _]
    exact CReal.le_trans (cAbs_entry_le_matInfNorm (matPow E k) i j)
      (CReal.le_trans (matInfNorm_matPow_le E k)
        (CReal.le_trans (cPow_mono (matInfNorm_nonneg E) hNorm k) (hN k hk)))
  have hSubId : MatTendsto (fun k => matSub (matId m) (matPow E k)) (matId m) := fun i j => by
    have h := cRealTendsto_sub (cRealTendsto_const (matId m i j)) (hPow0 i j)
    simpa [matSub, matZero, CReal.sub_zero] using h
  have hML : MatTendsto (fun k => matMul M (neumannSum E k)) (matMul M S) :=
    matTendsto_matMul_left M hSLim
  have hMR : MatTendsto (fun k => matMul (neumannSum E k) M) (matMul S M) :=
    matTendsto_matMul_right M hSLim
  have hL : matMul M S = matId m := by
    have heq : (fun k => matMul M (neumannSum E k)) =
        (fun k => matSub (matId m) (matPow E k)) := funext (neumannSum_mul_left M)
    rw [heq] at hML
    exact matTendsto_unique hML hSubId
  have hR : matMul S M = matId m := by
    have heq : (fun k => matMul (neumannSum E k) M) =
        (fun k => matSub (matId m) (matPow E k)) := funext (neumannSum_mul_right M)
    rw [heq] at hMR
    exact matTendsto_unique hMR hSubId
  exact ⟨S, hL, hR⟩

/-! ### Pure Algebraic `A * B = I → B * A = I` via Schur Complement -/

/-- Involution swapping `0` and `p` in `Fin (m + 1)`. -/
private def swap0 {m : Nat} (p : Fin (m + 1)) (i : Fin (m + 1)) : Fin (m + 1) :=
  if i = 0 then p else if i = p then 0 else i

private theorem swap0_invol {m : Nat} (p i : Fin (m + 1)) : swap0 p (swap0 p i) = i := by
  unfold swap0
  by_cases h0 : i = 0
  · subst h0; by_cases hp : p = 0 <;> simp [hp]
  · by_cases hp : i = p
    · subst hp; simp [h0]
    · simp [h0, hp]

/-- Finite-dimensional rank-nullity core: an injective square `m × m` matrix over `CReal`
is surjective (pure algebraic induction via pivot swap + Schur complement). -/
private theorem square_inj_imp_surj :
    ∀ {m : Nat} (B : MatC m m),
      (∀ v : VecC m, matVecMul B v = vecZero m → v = vecZero m) →
      ∀ w : VecC m, ∃ v : VecC m, matVecMul B v = w
  | 0, _, _, _ => ⟨vecZero 0, funext fun i => Fin.elim0 i⟩
  | m + 1, B, hInj, w => by
    let e0 : VecC (m + 1) := fun j => if j = 0 then 1 else 0
    have he0_ne : e0 ≠ vecZero (m + 1) := fun h =>
      CReal.one_ne_zero (by have := congrFun h 0; simpa [e0, vecZero] using this)
    have hBe0_ne : matVecMul B e0 ≠ vecZero (m + 1) := fun h => he0_ne (hInj e0 h)
    have hexP : ∃ p : Fin (m + 1), B p 0 ≠ 0 := by
      apply Classical.byContradiction; intro hno
      apply hBe0_ne; funext i; unfold matVecMul vecZero
      have hBi0 : B i 0 = 0 := Classical.byContradiction fun hne => hno ⟨i, hne⟩
      rw [finSumC_congr (fun j => show B i j * e0 j = 0 by
        dsimp only [e0]; by_cases hj : j = 0
        · subst hj; simp [hBi0, CReal.zero_mul]
        · simp [hj, CReal.mul_zero]), finSumC_zero]
    obtain ⟨p, hp⟩ := hexP
    let B1 : MatC (m + 1) (m + 1) := fun i j => B (swap0 p i) j
    have hB1_00 : B1 0 0 ≠ 0 := by
      change B (swap0 p 0) 0 ≠ 0; simp [swap0, hp]
    have hB1_inj : ∀ v : VecC (m + 1), matVecMul B1 v = vecZero (m + 1) → v = vecZero (m + 1) := by
      intro v hv; apply hInj v; funext i
      have := congrFun hv (swap0 p i)
      simpa [B1, matVecMul, swap0_invol, vecZero] using this
    let B' : MatC m m := fun i j =>
      B1 i.succ j.succ - (B1 i.succ 0 / B1 0 0) * B1 0 j.succ
    have hB'_inj : ∀ u : VecC m, matVecMul B' u = vecZero m → u = vecZero m := by
      intro u hu
      let v : VecC (m + 1) := Fin.cases
        (-(finSumC (fun j : Fin m => B1 0 j.succ * u j)) / B1 0 0) u
      have hv0 : matVecMul B1 v = vecZero (m + 1) := by
        funext i
        refine Fin.cases ?_ (fun r => ?_) i
        · unfold matVecMul vecZero; rw [finSumC_succ]
          simp only [v, Fin.cases_zero, Fin.cases_succ]
          rw [c_mul_div_cancel_left hB1_00, CReal.neg_add_cancel]
        · unfold matVecMul vecZero; rw [finSumC_succ]
          simp only [v, Fin.cases_zero, Fin.cases_succ]
          have hru := congrFun hu r; unfold matVecMul B' vecZero at hru
          rw [finSumC_congr (fun j => CReal.sub_mul ..), finSumC_sub,
            finSumC_congr (fun j => CReal.mul_assoc ..), finSumC_mul_left] at hru
          have hcan : B1 r.succ 0 * (-(finSumC (fun j : Fin m => B1 0 j.succ * u j)) / B1 0 0) =
              -((B1 r.succ 0 / B1 0 0) * finSumC (fun j : Fin m => B1 0 j.succ * u j)) := by
            rw [CReal.div_eq_mul_inv, CReal.div_eq_mul_inv, CReal.neg_mul, CReal.mul_neg]
            congr 1; ac_rfl
          rw [hcan, CReal.add_comm, ← CReal.sub_eq_add_neg]; exact hru
      have hvz := hB1_inj v hv0
      funext j
      have := congrFun hvz j.succ; simpa [v, vecZero] using this
    let w1 : VecC (m + 1) := fun i => w (swap0 p i)
    let w' : VecC m := fun r => w1 r.succ - (B1 r.succ 0 / B1 0 0) * w1 0
    obtain ⟨u, hu⟩ := square_inj_imp_surj B' hB'_inj w'
    let v : VecC (m + 1) := Fin.cases
      ((w1 0 - finSumC (fun j : Fin m => B1 0 j.succ * u j)) / B1 0 0) u
    refine ⟨v, funext fun i => ?_⟩
    have hB1v : ∀ k : Fin (m + 1), matVecMul B1 v k = w1 k := by
      intro k; refine Fin.cases ?_ (fun r => ?_) k
      · unfold matVecMul; rw [finSumC_succ]
        simp only [v, Fin.cases_zero, Fin.cases_succ]
        rw [c_mul_div_cancel_left hB1_00, c_sub_add_cancel]
      · unfold matVecMul; rw [finSumC_succ]
        simp only [v, Fin.cases_zero, Fin.cases_succ]
        have hru := congrFun hu r; unfold matVecMul B' w' at hru
        rw [finSumC_congr (fun j => CReal.sub_mul ..), finSumC_sub,
          finSumC_congr (fun j => CReal.mul_assoc ..), finSumC_mul_left] at hru
        have hcan : B1 r.succ 0 * ((w1 0 - finSumC (fun j : Fin m => B1 0 j.succ * u j)) / B1 0 0) =
            (B1 r.succ 0 / B1 0 0) * w1 0 -
              (B1 r.succ 0 / B1 0 0) * finSumC (fun j : Fin m => B1 0 j.succ * u j) := by
          rw [CReal.div_eq_mul_inv, CReal.div_eq_mul_inv, CReal.sub_mul, CReal.mul_sub]
          congr 1 <;> ac_rfl
        rw [hcan, CReal.sub_eq_add_neg, CReal.add_assoc, CReal.add_comm (-(_ * _)),
          ← CReal.sub_eq_add_neg, hru, CReal.add_comm, c_sub_add_cancel]
    have h := hB1v (swap0 p i)
    simpa [B1, w1, matVecMul, swap0_invol] using h

/-- Pure algebraic square-matrix inverse symmetry over `CReal`: `A * B = I → B * A = I`. -/
public theorem mat_left_inv_imp_right_inv {m : Nat} {A B : MatC m m}
    (h : matMul A B = matId m) : matMul B A = matId m := by
  have hB_inj : ∀ v : VecC m, matVecMul B v = vecZero m → v = vecZero m := by
    intro v hv
    have := congrArg (matVecMul A) hv
    rw [← matMul_vecMul, h, matId_vecMul, matVecMul_zero] at this
    exact this
  funext i j
  let ej : VecC m := fun k => if k = j then 1 else 0
  obtain ⟨v, hv⟩ := square_inj_imp_surj B hB_inj ej
  have hBAej : matVecMul (matMul B A) ej = ej := by
    calc
      matVecMul (matMul B A) ej = matVecMul B (matVecMul A (matVecMul B v)) := by
        rw [matMul_vecMul, hv]
      _ = matVecMul B (matVecMul (matMul A B) v) := by rw [matMul_vecMul]
      _ = matVecMul B v := by rw [h, matId_vecMul]
      _ = ej := hv
  have hcol : matVecMul (matMul B A) ej i = matMul B A i j := by
    unfold matVecMul; dsimp only [ej]
    rw [finSumC_congr (fun k => show matMul B A i k * (if k = j then (1 : CReal) else 0) =
        if k = j then matMul B A i j else 0 by
        by_cases hk : k = j <;> simp [hk, CReal.mul_one, CReal.mul_zero])]
    exact finSumC_ite_eq j _
  have := congrFun hBAej i
  rw [hcol] at this
  exact this

/-- **Neumann Factor Invertibility**: if `‖I - R * J‖_∞ ≤ κ < 1`, then BOTH `R` and `J`
are two-sided invertible over `CReal`. -/
public theorem neumann_factor_invertible {m : Nat} {R J : MatC m m} {κ : CReal}
    (hκ0 : (0 : CReal) ≤ κ) (hκ1 : κ < 1)
    (hNorm : matInfNorm (matSub (matId m) (matMul R J)) ≤ κ) :
    (∃ J_inv : MatC m m, matMul J J_inv = matId m ∧ matMul J_inv J = matId m) ∧
    (∃ R_inv : MatC m m, matMul R R_inv = matId m ∧ matMul R_inv R = matId m) := by
  obtain ⟨S, hRS, hSR⟩ := neumann_invertible hκ0 hκ1 hNorm
  have hJ_left : matMul (matMul S R) J = matId m := by rw [matMul_assoc]; exact hSR
  have hJ_right : matMul J (matMul S R) = matId m := mat_left_inv_imp_right_inv hJ_left
  have hR_right : matMul R (matMul J S) = matId m := by rw [← matMul_assoc]; exact hRS
  have hR_left : matMul (matMul J S) R = matId m := mat_left_inv_imp_right_inv hR_right
  exact ⟨⟨matMul S R, hJ_right, hJ_left⟩, ⟨matMul J S, hR_right, hR_left⟩⟩

/-! ### Exact Full Row Rank & `DOF = n - m` Linear Isomorphism -/

private theorem list_filter_count_eq {α : Type} [DecidableEq α] (l : List α) (p : α → Bool) :
    (l.filter p).length + (l.filter (fun x => !p x)).length = l.length := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    simp only [List.filter_cons, List.length_cons]
    cases p a
    · simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_false, List.length_cons]
      rw [← Nat.add_assoc, ih]
    · simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true, List.length_cons]
      rw [← ih]; ac_rfl

private theorem list_nodup_map {α β : Type} {f : α → β} (hf : Function.Injective f) :
    ∀ {l : List α}, l.Nodup → (l.map f).Nodup
  | [], _ => List.nodup_nil
  | a :: t, hnd => by
    have ⟨ha, ht⟩ := List.nodup_cons.mp hnd
    rw [List.map_cons, List.nodup_cons]
    refine ⟨fun hmem => ?_, list_nodup_map hf ht⟩
    obtain ⟨x, hx, hfx⟩ := List.mem_map.mp hmem
    exact ha (hf hfx ▸ hx)

private theorem list_nodup_filter {α : Type} (p : α → Bool) :
    ∀ {l : List α}, l.Nodup → (l.filter p).Nodup
  | [], _ => List.nodup_nil
  | a :: t, hnd => by
    have ⟨ha, ht⟩ := List.nodup_cons.mp hnd
    simp only [List.filter_cons]
    cases p a
    · simp only [Bool.false_eq_true, ↓reduceIte]; exact list_nodup_filter p ht
    · simp only [↓reduceIte, List.nodup_cons]
      exact ⟨fun hmem => ha (List.mem_filter.mp hmem).1, list_nodup_filter p ht⟩

private theorem list_nodup_getElem_inj {α : Type} :
    ∀ {l : List α}, l.Nodup →
      ∀ {i j : Nat} (hi : i < l.length) (hj : j < l.length), l[i]'hi = l[j]'hj → i = j
  | [], _, i, _, hi, _, _ => absurd hi (Nat.not_lt_zero i)
  | a :: t, hnd, i, j, hi, hj, heq => by
    have ⟨ha, ht⟩ := List.nodup_cons.mp hnd
    cases i with
    | zero =>
      cases j with
      | zero => rfl
      | succ j' =>
        simp only [List.getElem_cons_zero, List.getElem_cons_succ] at heq
        exact absurd (heq ▸ List.getElem_mem _) ha
    | succ i' =>
      cases j with
      | zero =>
        simp only [List.getElem_cons_zero, List.getElem_cons_succ] at heq
        exact absurd (heq.symm ▸ List.getElem_mem _) ha
      | succ j' =>
        simp only [List.getElem_cons_succ] at heq
        exact congrArg Nat.succ (list_nodup_getElem_inj ht _ _ heq)

private theorem list_length_eq_of_nodup_perm {α : Type} [DecidableEq α] {l1 l2 : List α}
    (h1 : l1.Nodup) (h2 : l2.Nodup) (hiff : ∀ x, x ∈ l1 ↔ x ∈ l2) : l1.length = l2.length := by
  have hle : ∀ (a b : List α), a.Nodup → (∀ x, x ∈ a → x ∈ b) → a.length ≤ b.length := by
    intro a; induction a with
    | nil => intro _ _ _; exact Nat.zero_le _
    | cons x xs ih =>
      intro b hnd hsub
      have ⟨hx_not, hxs_nd⟩ := List.nodup_cons.mp hnd
      have hxb : x ∈ b := hsub x List.mem_cons_self
      let b' := b.erase x
      have hlen : b'.length = b.length - 1 := List.length_erase_of_mem hxb
      have hpos : 0 < b.length := List.length_pos_of_mem hxb
      have hsub' : ∀ y, y ∈ xs → y ∈ b' := fun y hy =>
        (List.mem_erase_of_ne (fun (heq : y = x) => hx_not (heq ▸ hy))).mpr
          (hsub y (List.mem_cons_of_mem x hy))
      have hih := ih b' hxs_nd hsub'; rw [hlen] at hih
      simp only [List.length_cons]
      exact Nat.sub_add_cancel hpos ▸ Nat.add_le_add_right hih 1
  exact Nat.le_antisymm (hle l1 l2 h1 fun x hx => (hiff x).mp hx)
    (hle l2 l1 h2 fun x hx => (hiff x).mpr hx)

/-- Decidable membership in the range of `freeIdx : Fin m → Fin n`. -/
@[expose] public def isFreeCoord {m n : Nat} (freeIdx : Fin m → Fin n) (k : Fin n) : Bool :=
  (List.finRange m).any (fun c => decide (freeIdx c = k))

theorem isFreeCoord_eq_true_iff {m n : Nat} (freeIdx : Fin m → Fin n) (k : Fin n) :
    isFreeCoord freeIdx k = true ↔ ∃ c : Fin m, freeIdx c = k := by
  unfold isFreeCoord
  simp [List.any_eq_true, List.mem_finRange]

/-- Ordered list of fixed coordinates (complement of `range(freeIdx)` in `Fin n`). -/
@[expose] public def fixedCoordsList {m n : Nat} (freeIdx : Fin m → Fin n) : List (Fin n) :=
  (List.finRange n).filter (fun k => !isFreeCoord freeIdx k)

public theorem fixedCoordsList_length {m n : Nat} (freeIdx : Fin m → Fin n)
    (hInj : Function.Injective freeIdx) :
    (fixedCoordsList freeIdx).length = n - m := by
  have hpart := list_filter_count_eq (List.finRange n) (isFreeCoord freeIdx)
  rw [List.length_finRange] at hpart
  let img := (List.finRange m).map freeIdx
  have himg_nd : img.Nodup :=
    list_nodup_map hInj (List.nodup_finRange m)
  have hfil_nd : ((List.finRange n).filter (isFreeCoord freeIdx)).Nodup :=
    list_nodup_filter _ (List.nodup_finRange n)
  have hiff : ∀ k : Fin n,
      k ∈ (List.finRange n).filter (isFreeCoord freeIdx) ↔ k ∈ img := by
    intro k
    simp only [List.mem_filter, List.mem_finRange, true_and, isFreeCoord_eq_true_iff,
      img, List.mem_map]
  have hlen := list_length_eq_of_nodup_perm hfil_nd himg_nd hiff
  have himg_len : img.length = m := by simp [img, List.length_map, List.length_finRange]
  unfold fixedCoordsList
  rw [hlen, himg_len] at hpart
  have hsub := congrArg (· - m) hpart
  rwa [Nat.add_sub_cancel_left] at hsub

/-- Canonical enumeration of the `n - m` fixed coordinates outside `range(freeIdx)`. -/
@[expose] public def fixedIdx {m n : Nat} (freeIdx : Fin m → Fin n)
    (hInj : Function.Injective freeIdx) (k : Fin (n - m)) : Fin n :=
  (fixedCoordsList freeIdx)[k.val]'(by rw [fixedCoordsList_length freeIdx hInj]; exact k.isLt)

public theorem fixedIdx_injective {m n : Nat} (freeIdx : Fin m → Fin n)
    (hInj : Function.Injective freeIdx) : Function.Injective (fixedIdx freeIdx hInj) := by
  intro a b hab
  have hnd : (fixedCoordsList freeIdx).Nodup :=
    list_nodup_filter _ (List.nodup_finRange n)
  have ha : a.val < (fixedCoordsList freeIdx).length := by
    rw [fixedCoordsList_length freeIdx hInj]; exact a.isLt
  have hb : b.val < (fixedCoordsList freeIdx).length := by
    rw [fixedCoordsList_length freeIdx hInj]; exact b.isLt
  exact Fin.ext (list_nodup_getElem_inj hnd ha hb hab)

public theorem fixedIdx_disjoint {m n : Nat} (freeIdx : Fin m → Fin n)
    (hInj : Function.Injective freeIdx) (c : Fin m) (k : Fin (n - m)) :
    freeIdx c ≠ fixedIdx freeIdx hInj k := by
  intro heq
  have hmem : fixedIdx freeIdx hInj k ∈ fixedCoordsList freeIdx := List.getElem_mem _
  unfold fixedCoordsList at hmem
  have hnf := (List.mem_filter.mp hmem).2
  have hf : isFreeCoord freeIdx (fixedIdx freeIdx hInj k) = true :=
    (isFreeCoord_eq_true_iff freeIdx _).mpr ⟨c, heq⟩
  simp [hf] at hnf

public theorem free_or_fixed {m n : Nat} (freeIdx : Fin m → Fin n)
    (hInj : Function.Injective freeIdx) (i : Fin n) :
    (∃ c : Fin m, freeIdx c = i) ∨ (∃ k : Fin (n - m), fixedIdx freeIdx hInj k = i) := by
  by_cases h : isFreeCoord freeIdx i = true
  · exact Or.inl ((isFreeCoord_eq_true_iff freeIdx i).mp h)
  · right
    have hmem : i ∈ fixedCoordsList freeIdx := by
      unfold fixedCoordsList
      rw [List.mem_filter]
      exact ⟨List.mem_finRange i, by cases hc : isFreeCoord freeIdx i <;> simp_all⟩
    obtain ⟨idx, hidx, hget⟩ := List.mem_iff_getElem.mp hmem
    refine ⟨⟨idx, by rw [fixedCoordsList_length freeIdx hInj] at hidx; exact hidx⟩, hget⟩

/-- Partition of a `finSumC` over `Fin n` into `freeIdx` and `fixedIdx` sums. -/
theorem finSumC_partition_free_fixed {m n : Nat} (freeIdx : Fin m → Fin n)
    (hInj : Function.Injective freeIdx) (f : Fin n → CReal) :
    finSumC f =
      finSumC (fun c : Fin m => f (freeIdx c)) +
      finSumC (fun k : Fin (n - m) => f (fixedIdx freeIdx hInj k)) := by
  have h1 : finSumC f = finSumC (fun i =>
      (finSumC (fun c : Fin m => if freeIdx c = i then f i else 0)) +
      (finSumC (fun k : Fin (n - m) => if fixedIdx freeIdx hInj k = i then f i else 0))) := by
    refine finSumC_congr fun i => ?_
    rcases free_or_fixed freeIdx hInj i with ⟨c0, hc0⟩ | ⟨k0, hk0⟩
    · have hA : finSumC (fun c : Fin m => if freeIdx c = i then f i else 0) = f i := by
        rw [finSumC_congr (fun c => show (if freeIdx c = i then f i else 0) =
            if c = c0 then f i else 0 by
            by_cases hc : c = c0
            · subst hc; simp [hc0]
            · have hne : freeIdx c ≠ i := fun heq => hc (hInj (heq.trans hc0.symm))
              simp [hc, hne]), finSumC_ite_eq]
      have hB : finSumC (fun k : Fin (n - m) =>
          if fixedIdx freeIdx hInj k = i then f i else 0) = 0 := by
        rw [finSumC_congr (fun k => show (if fixedIdx freeIdx hInj k = i then f i else 0) = 0 by
          have hne := fixedIdx_disjoint freeIdx hInj c0 k
          rw [hc0] at hne; simp [Ne.symm hne]), finSumC_zero]
      rw [hA, hB, CReal.add_zero]
    · have hA : finSumC (fun c : Fin m => if freeIdx c = i then f i else 0) = 0 := by
        rw [finSumC_congr (fun c => show (if freeIdx c = i then f i else 0) = 0 by
          have hne := fixedIdx_disjoint freeIdx hInj c k0
          rw [hk0] at hne; simp [hne]), finSumC_zero]
      have hB : finSumC (fun k : Fin (n - m) =>
          if fixedIdx freeIdx hInj k = i then f i else 0) = f i := by
        rw [finSumC_congr (fun k => show (if fixedIdx freeIdx hInj k = i then f i else 0) =
            if k = k0 then f i else 0 by
            by_cases hk : k = k0
            · subst hk; simp [hk0]
            · have hne : fixedIdx freeIdx hInj k ≠ i :=
                fun heq => hk (fixedIdx_injective freeIdx hInj (heq.trans hk0.symm))
              simp [hk, hne]), finSumC_ite_eq]
      rw [hA, hB, CReal.zero_add]
  rw [h1, finSumC_add]
  congr 1
  · rw [finSumC_swap]
    refine finSumC_congr fun c => ?_
    rw [finSumC_congr (fun i => show (if freeIdx c = i then f i else 0) =
        if freeIdx c = i then f (freeIdx c) else 0 by
        by_cases h : freeIdx c = i <;> simp [h]), finSumC_ite_eq_right]
  · rw [finSumC_swap]
    refine finSumC_congr fun k => ?_
    rw [finSumC_congr (fun i => show (if fixedIdx freeIdx hInj k = i then f i else 0) =
        if fixedIdx freeIdx hInj k = i then f (fixedIdx freeIdx hInj k) else 0 by
        by_cases h : fixedIdx freeIdx hInj k = i <;> simp [h]), finSumC_ite_eq_right]

/-- Combine active coordinates `dy : VecC m` and fixed coordinates `dz : VecC (n - m)` into
`VecC n`. -/
@[expose] public noncomputable def combineFreeFixed {m n : Nat}
    (freeIdx : Fin m → Fin n) (hInj : Function.Injective freeIdx)
    (dy : VecC m) (dz : VecC (n - m)) : VecC n :=
  fun i =>
    open Classical in
    if h : ∃ c : Fin m, freeIdx c = i then dy (Classical.choose h)
    else if hk : ∃ k : Fin (n - m), fixedIdx freeIdx hInj k = i then dz (Classical.choose hk)
    else 0

public theorem combineFreeFixed_free {m n : Nat} (freeIdx : Fin m → Fin n)
    (hInj : Function.Injective freeIdx) (dy : VecC m) (dz : VecC (n - m)) (c : Fin m) :
    combineFreeFixed freeIdx hInj dy dz (freeIdx c) = dy c := by
  unfold combineFreeFixed
  have hex : ∃ c' : Fin m, freeIdx c' = freeIdx c := ⟨c, rfl⟩
  simp only [hex, ↓reduceDIte]
  exact congrArg dy (hInj (Classical.choose_spec hex))

public theorem combineFreeFixed_fixed {m n : Nat} (freeIdx : Fin m → Fin n)
    (hInj : Function.Injective freeIdx) (dy : VecC m) (dz : VecC (n - m)) (k : Fin (n - m)) :
    combineFreeFixed freeIdx hInj dy dz (fixedIdx freeIdx hInj k) = dz k := by
  unfold combineFreeFixed
  have hnf : ¬ ∃ c : Fin m, freeIdx c = fixedIdx freeIdx hInj k := by
    rintro ⟨c, hc⟩; exact fixedIdx_disjoint freeIdx hInj c k hc
  have hex : ∃ k' : Fin (n - m), fixedIdx freeIdx hInj k' = fixedIdx freeIdx hInj k := ⟨k, rfl⟩
  simp only [hnf, ↓reduceDIte, hex]
  exact congrArg dz (fixedIdx_injective freeIdx hInj (Classical.choose_spec hex))

/-- **Full Row Rank & Exact `DOF = n - m`**: if the active `m × m` column submatrix `J_y` of
`J_full : MatC m n` is two-sided invertible, then:
1. `J_full` is surjective (`∀ b : VecC m, ∃ dx : VecC n, J_full * dx = b`);
2. There is an explicit linear bijection `kerMap : VecC (n - m) ≃ ker(J_full)` with
   inverse `kerInv dx k = dx (fixedIdx k)`. -/
public theorem full_row_rank_and_dof {m n : Nat} (J_full : MatC m n)
    (freeIdx : Fin m → Fin n) (hInj : Function.Injective freeIdx)
    {J_inv : MatC m m}
    (hR : matMul (fun r c => J_full r (freeIdx c)) J_inv = matId m)
    (hL : matMul J_inv (fun r c => J_full r (freeIdx c)) = matId m) :
    (∀ b : VecC m, ∃ dx : VecC n, matVecMul J_full dx = b) ∧
    (∃ kerMap : VecC (n - m) → VecC n,
      (∀ dz, matVecMul J_full (kerMap dz) = vecZero m) ∧
      (∀ dz, (fun k => kerMap dz (fixedIdx freeIdx hInj k)) = dz) ∧
      (∀ dx, matVecMul J_full dx = vecZero m →
        kerMap (fun k => dx (fixedIdx freeIdx hInj k)) = dx) ∧
      (∀ dz1 dz2, kerMap (vecAdd dz1 dz2) = vecAdd (kerMap dz1) (kerMap dz2)) ∧
      (∀ c dz, kerMap (vecSmul c dz) = vecSmul c (kerMap dz))) := by
  let J_y : MatC m m := fun r c => J_full r (freeIdx c)
  let J_z : MatC m (n - m) := fun r k => J_full r (fixedIdx freeIdx hInj k)
  have hSplit : ∀ dx : VecC n,
      matVecMul J_full dx = vecAdd (matVecMul J_y (fun c => dx (freeIdx c)))
        (matVecMul J_z (fun k => dx (fixedIdx freeIdx hInj k))) := fun dx => by
    funext r; unfold matVecMul vecAdd J_y J_z
    exact finSumC_partition_free_fixed freeIdx hInj (fun i => J_full r i * dx i)
  have hSurj : ∀ b : VecC m, ∃ dx : VecC n, matVecMul J_full dx = b := fun b => by
    refine ⟨combineFreeFixed freeIdx hInj (matVecMul J_inv b) (vecZero (n - m)), ?_⟩
    rw [hSplit]
    have h1 : (fun c => combineFreeFixed freeIdx hInj (matVecMul J_inv b)
        (vecZero (n - m)) (freeIdx c)) = matVecMul J_inv b :=
      funext (combineFreeFixed_free freeIdx hInj _ _)
    have h2 : (fun k => combineFreeFixed freeIdx hInj (matVecMul J_inv b)
        (vecZero (n - m)) (fixedIdx freeIdx hInj k)) = vecZero (n - m) :=
      funext (combineFreeFixed_fixed freeIdx hInj _ _)
    rw [h1, h2, ← matMul_vecMul, hR, matId_vecMul, matVecMul_zero]
    funext r; unfold vecAdd vecZero; exact CReal.add_zero (b r)
  let kerMap : VecC (n - m) → VecC n := fun dz =>
    combineFreeFixed freeIdx hInj (vecNeg (matVecMul J_inv (matVecMul J_z dz))) dz
  have hKerImg : ∀ dz, matVecMul J_full (kerMap dz) = vecZero m := fun dz => by
    rw [hSplit]
    have h1 : (fun c => kerMap dz (freeIdx c)) =
        vecNeg (matVecMul J_inv (matVecMul J_z dz)) :=
      funext (combineFreeFixed_free freeIdx hInj _ _)
    have h2 : (fun k => kerMap dz (fixedIdx freeIdx hInj k)) = dz :=
      funext (combineFreeFixed_fixed freeIdx hInj _ _)
    rw [h1, h2]
    have hneg : matVecMul J_y (vecNeg (matVecMul J_inv (matVecMul J_z dz))) =
        vecNeg (matVecMul J_z dz) := by
      have hs : vecNeg (matVecMul J_inv (matVecMul J_z dz)) =
          vecSmul (-1 : CReal) (matVecMul J_inv (matVecMul J_z dz)) := by
        funext c; exact (c_neg_one_mul _).symm
      rw [hs, matVecMul_smul, ← matMul_vecMul, hR, matId_vecMul]
      funext r; exact c_neg_one_mul _
    rw [hneg]; funext r; exact CReal.neg_add_cancel _
  have hLeftInv : ∀ dz, (fun k => kerMap dz (fixedIdx freeIdx hInj k)) = dz := fun dz =>
    funext (combineFreeFixed_fixed freeIdx hInj _ _)
  have hRightInv : ∀ dx, matVecMul J_full dx = vecZero m →
      kerMap (fun k => dx (fixedIdx freeIdx hInj k)) = dx := by
    intro dx hdx
    rw [hSplit] at hdx
    let dy : VecC m := fun c => dx (freeIdx c)
    let dz : VecC (n - m) := fun k => dx (fixedIdx freeIdx hInj k)
    have hEq : matVecMul J_y dy = vecNeg (matVecMul J_z dz) := by
      funext r; exact c_eq_neg_of_add_eq_zero (congrFun hdx r)
    have hdy : dy = vecNeg (matVecMul J_inv (matVecMul J_z dz)) := by
      have hm := congrArg (matVecMul J_inv) hEq
      rw [← matMul_vecMul, hL, matId_vecMul] at hm
      have hneg : matVecMul J_inv (vecNeg (matVecMul J_z dz)) =
          vecNeg (matVecMul J_inv (matVecMul J_z dz)) := by
        have hs : vecNeg (matVecMul J_z dz) = vecSmul (-1 : CReal) (matVecMul J_z dz) := by
          funext r; exact (c_neg_one_mul _).symm
        rw [hs, matVecMul_smul]; funext c; exact c_neg_one_mul _
      rwa [hneg] at hm
    funext i
    rcases free_or_fixed freeIdx hInj i with ⟨c, rfl⟩ | ⟨k, rfl⟩
    · dsimp only [kerMap]; rw [combineFreeFixed_free, ← hdy]
    · dsimp only [kerMap]; rw [combineFreeFixed_fixed]
  have hAdd : ∀ dz1 dz2, kerMap (vecAdd dz1 dz2) = vecAdd (kerMap dz1) (kerMap dz2) := by
    intro dz1 dz2; funext i
    rcases free_or_fixed freeIdx hInj i with ⟨c, rfl⟩ | ⟨k, rfl⟩
    · simp only [kerMap, vecAdd, combineFreeFixed_free]
      rw [matVecMul_add, matVecMul_add]; exact CReal.neg_add _ _
    · simp only [kerMap, vecAdd, combineFreeFixed_fixed]
  have hSmul : ∀ a dz, kerMap (vecSmul a dz) = vecSmul a (kerMap dz) := by
    intro a dz; funext i
    rcases free_or_fixed freeIdx hInj i with ⟨c, rfl⟩ | ⟨k, rfl⟩
    · simp only [kerMap, vecSmul, combineFreeFixed_free]
      rw [matVecMul_smul, matVecMul_smul]; exact (CReal.mul_neg a _).symm
    · simp only [kerMap, vecSmul, combineFreeFixed_fixed]
  exact ⟨hSurj, kerMap, hKerImg, hLeftInv, hRightInv, hAdd, hSmul⟩

/-! ## 4. Constructive Banach Contraction Theorem on Closed Boxes in `CReal^m` -/

@[expose] public section

/-- Closed coordinate box `{y ∈ CReal^m | ∀ i, |y i - yStar i| ≤ r i}`. -/
def InBox {m : Nat} (yStar r : VecC m) (y : VecC m) : Prop :=
  ∀ i : Fin m, cAbs (y i - yStar i) ≤ r i

/-- Iterate `T^k y0`. -/
def iterMap {α : Type} (T : α → α) (y0 : α) : Nat → α
  | 0 => y0
  | k + 1 => T (iterMap T y0 k)

end

/-- **Constructive Banach Contraction Theorem on Closed Boxes in `CReal^m`**:
if `T` maps `InBox yStar r` into itself and is a `κ`-contraction (`0 ≤ κ < 1`) in `‖·‖_∞`,
then `T` has a unique fixed point `y_exact` in `InBox yStar r`, constructed via Cauchy
iteration `T^k(yStar)`. -/
public theorem banach_contraction_box {m : Nat} {yStar r : VecC m}
    (hr : ∀ i : Fin m, (0 : CReal) ≤ r i)
    (T : VecC m → VecC m) {κ : CReal} (hκ0 : (0 : CReal) ≤ κ) (hκ1 : κ < 1)
    (hSelf : ∀ y : VecC m, InBox yStar r y → InBox yStar r (T y))
    (hLip : ∀ y1 y2 : VecC m, InBox yStar r y1 → InBox yStar r y2 →
      vecInfNorm (vecSub (T y1) (T y2)) ≤ κ * vecInfNorm (vecSub y1 y2)) :
    ∃ y_exact : VecC m, (InBox yStar r y_exact ∧ T y_exact = y_exact) ∧
      ∀ y' : VecC m, InBox yStar r y' → T y' = y' → y' = y_exact := by
  let seq : Nat → VecC m := iterMap T yStar
  have hIn : ∀ k : Nat, InBox yStar r (seq k) := by
    intro k; induction k with
    | zero => intro i; simp [seq, iterMap, CReal.sub_self, cAbs_zero, hr i]
    | succ j ih => exact hSelf (seq j) ih
  let C : CReal := vecInfNorm (vecSub (T yStar) yStar)
  have hC0 : (0 : CReal) ≤ C := vecInfNorm_nonneg _
  have hStep : ∀ k : Nat, vecInfNorm (vecSub (seq (k + 1)) (seq k)) ≤ C * cPow κ k := by
    intro k; induction k with
    | zero => simp [seq, iterMap, cPow, CReal.mul_one, C, CReal.le_refl]
    | succ j ih =>
      have h1 := hLip (seq (j + 1)) (seq j) (hIn (j + 1)) (hIn j)
      have h2 := CReal.mul_le_mul_of_nonneg_left ih hκ0
      have h3 : κ * (C * cPow κ j) = C * cPow κ (j + 1) := by rw [cPow]; ac_rfl
      rw [h3] at h2
      exact CReal.le_trans h1 h2
  obtain ⟨y_exact, hLim, hErr⟩ := vec_geom_cauchy_limit hC0 hκ0 hκ1 hStep
  have hBoxEx : InBox yStar r y_exact := by
    intro i
    have hIv := cRealTendsto_in_interval
      (a := yStar i - r i) (b := yStar i + r i)
      (fun k => by
        have h := cAbs_le_iff.mp (hIn k i)
        exact ⟨c_sub_le_of_neg_le_sub h.1, c_le_add_of_sub_le h.2⟩) (hLim i)
    exact cAbs_le_iff.mpr ⟨c_neg_le_sub_of_sub_le hIv.1, c_sub_le_of_le_add hIv.2⟩
  have hFix : T y_exact = y_exact := by
    have hnorm0 : vecInfNorm (vecSub (T y_exact) y_exact) ≤ 0 := by
      have h1κ : (0 : CReal) < 1 - κ := c_sub_pos hκ1
      have hinv := (c_inv_pos h1κ).1
      apply CReal.le_of_forall_add_twoPowInv (C := 1) (by decide)
      intro j
      have hpos : (0 : CReal) < CReal.ofRat (twoPowInv j) :=
        (c_ofRat_lt_iff 0 _).mpr (twoPowInv_pos_k j)
      let M : CReal := (2 * C + 1) / (1 - κ)
      have hMpos : (0 : CReal) < M :=
        c_div_pos (c_pos_add_one (CReal.mul_nonneg c_two_pos.1 hC0)) h1κ
      have hδ : (0 : CReal) < CReal.ofRat (twoPowInv j) / M := c_div_pos hpos hMpos
      obtain ⟨N, hN⟩ := cPow_tendsto_zero hκ0 hκ1 (CReal.ofRat (twoPowInv j) / M) hδ
      have htri := vecInfNorm_sub_le (T y_exact) (seq (N + 1)) y_exact
      have hlipN := hLip y_exact (seq N) hBoxEx (hIn N)
      rw [vecInfNorm_sub_comm y_exact (seq N)] at hlipN
      have heN := hErr N
      have heN1 := hErr (N + 1)
      have h1 : κ * vecInfNorm (vecSub (seq N) y_exact) ≤ C * cPow κ N / (1 - κ) := by
        have hm := CReal.mul_le_mul_of_nonneg_left heN hκ0
        have hle : κ * (C * cPow κ N / (1 - κ)) ≤ 1 * (C * cPow κ N / (1 - κ)) :=
          CReal.mul_le_mul_of_nonneg_right hκ1.1
            (by rw [CReal.div_eq_mul_inv]
                exact CReal.mul_nonneg (CReal.mul_nonneg hC0 (cPow_nonneg hκ0 N)) hinv)
        rw [CReal.one_mul] at hle; exact CReal.le_trans hm hle
      have h2 : C * cPow κ (N + 1) / (1 - κ) ≤ C * cPow κ N / (1 - κ) := by
        rw [cPow, CReal.div_eq_mul_inv, CReal.div_eq_mul_inv]
        have hκle : κ * cPow κ N ≤ 1 * cPow κ N :=
          CReal.mul_le_mul_of_nonneg_right hκ1.1 (cPow_nonneg hκ0 N)
        rw [CReal.one_mul] at hκle
        exact CReal.mul_le_mul_of_nonneg_right (CReal.mul_le_mul_of_nonneg_left hκle hC0) hinv
      have h3 : C * cPow κ N / (1 - κ) + C * cPow κ N / (1 - κ) ≤ M * cPow κ N := by
        dsimp only [M]; rw [CReal.div_eq_mul_inv, CReal.div_eq_mul_inv]
        have hm := CReal.mul_le_mul_of_nonneg_right
          (CReal.mul_le_mul_of_nonneg_right (c_self_le_add (a := 2 * C) c_zero_le_one)
            (cPow_nonneg hκ0 N)) hinv
        rw [← c_two_mul, ← CReal.mul_assoc, ← CReal.mul_assoc]
        rwa [show (2 * C + 1) * cPow κ N * (1 - κ)⁻¹ = (2 * C + 1) * (1 - κ)⁻¹ * cPow κ N by
          ac_rfl] at hm
      have h4 : M * cPow κ N ≤ CReal.ofRat (twoPowInv j) := by
        have hm := CReal.mul_le_mul_of_nonneg_left (hN N (Nat.le_refl N)) hMpos.1
        rwa [c_mul_div_cancel_left hMpos.2.symm] at hm
      have h1r : CReal.ofRat (1 * twoPowInv j) = CReal.ofRat (twoPowInv j) := by
        rw [Rat.one_mul]
      have hseq : seq (N + 1) = T (seq N) := rfl
      rw [hseq] at htri
      have hstep1 : vecInfNorm (vecSub (T y_exact) (T (seq N))) ≤ C * cPow κ N / (1 - κ) :=
        CReal.le_trans hlipN h1
      have hstep2 : vecInfNorm (vecSub (T (seq N)) y_exact) ≤ C * cPow κ N / (1 - κ) :=
        CReal.le_trans heN1 h2
      have hsum := CReal.le_trans htri
        (CReal.le_trans (CReal.add_le_add_right _ hstep1)
          (CReal.add_le_add_left _ hstep2))
      rw [h1r, CReal.zero_add]
      exact CReal.le_trans hsum (CReal.le_trans h3 h4)
    have h0 := CReal.le_antisymm hnorm0 (vecInfNorm_nonneg _)
    exact vecSub_eq_zero_iff.mp (vecInfNorm_eq_zero_iff.mp h0)
  refine ⟨y_exact, ⟨hBoxEx, hFix⟩, fun y' hy' hTy' => ?_⟩
  have hlip' := hLip y' y_exact hy' hBoxEx
  rw [hTy', hFix] at hlip'
  have h1κ : (0 : CReal) < 1 - κ := c_sub_pos hκ1
  have hnn := vecInfNorm_nonneg (vecSub y' y_exact)
  have hle0 : (1 - κ) * vecInfNorm (vecSub y' y_exact) ≤ 0 := by
    rw [CReal.sub_mul, CReal.one_mul]
    exact c_sub_le_of_le_add (by rwa [CReal.add_zero])
  have hinv := (c_inv_pos h1κ).1
  have hm := CReal.mul_le_mul_of_nonneg_left hle0 hinv
  rw [← CReal.mul_assoc, CReal.inv_mul_cancel h1κ.2.symm, CReal.one_mul, CReal.mul_zero] at hm
  exact vecSub_eq_zero_iff.mp (vecInfNorm_eq_zero_iff.mp (CReal.le_antisymm hm hnn))

/-! ## 5. `<= std3` Compile-Time Axiom Guards -/

#assert_std3 cAbs_zero
#assert_std3 cAbs_nonneg
#assert_std3 cAbs_le_iff
#assert_std3 cAbs_mul
#assert_std3 finSumC_congr
#assert_std3 finSumC_le
#assert_std3 finSumC_add
#assert_std3 finSumC_mul_left
#assert_std3 finSumC_mul_right
#assert_std3 finSumC_neg
#assert_std3 finSumC_sub
#assert_std3 finSumC_zero
#assert_std3 finSumC_ite_eq
#assert_std3 cAbs_finSumC_le
#assert_std3 finSumC_ofRat
#assert_std3 cReal_cauchy_limit
#assert_std3 cRealTendsto_unique
#assert_std3 cRealTendsto_in_interval
#assert_std3 cRealTendsto_mul
#assert_std3 cRealTendsto_finSumC
#assert_std3 cReal_geom_cauchy_limit
#assert_std3 vecInfNorm_nonneg
#assert_std3 cAbs_le_vecInfNorm
#assert_std3 vecInfNorm_le
#assert_std3 vecInfNorm_add_le
#assert_std3 vecInfNorm_sub_comm
#assert_std3 matVecMul_sub
#assert_std3 matVecMul_zero
#assert_std3 matSub_vecMul
#assert_std3 matId_vecMul
#assert_std3 matMul_vecMul
#assert_std3 matInfNorm_nonneg
#assert_std3 matInfNorm_le
#assert_std3 vecInfNorm_matVecMul_le
#assert_std3 matInfNorm_matMul_le
#assert_std3 vec_geom_cauchy_limit
#assert_std3 mat_geom_cauchy_limit
#assert_std3 neumann_invertible
#assert_std3 mat_left_inv_imp_right_inv
#assert_std3 neumann_factor_invertible
#assert_std3 fixedCoordsList_length
#assert_std3 fixedIdx_injective
#assert_std3 fixedIdx_disjoint
#assert_std3 free_or_fixed
#assert_std3 combineFreeFixed_free
#assert_std3 combineFreeFixed_fixed
#assert_std3 full_row_rank_and_dof
#assert_std3 banach_contraction_box

end LeanQbe.T.Examples.NumOpt.Slvs.Spec
