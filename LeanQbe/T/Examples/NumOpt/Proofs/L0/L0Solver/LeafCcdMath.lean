/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.NumOpt.Proofs.L0.L0VerifiedSolverSpecs
public import LeanQbe.T.Examples.NumOpt.Proofs.Convex.CheckerHelpers
import LeanQbe.T.Examples.NumOpt.Proofs.L0.L0Solver.LeafMath
meta import LeanQbe.T.Native.Std3Guard

/-!
# `NumOpt.Proofs.L0Solver.LeafCcdMath`: Pure RN-Even CCD & Contraction Math (`<= std3`)

Self-contained pure math & IEEE-754 RN-even rounding lemmas for functions 10 & 11 of
`bwen_l0_verified_solver.h`:
- `bwen_l0_vsolv_refresh_res` (exact non-FMA row residual refresh `≤ l0LeafDeltaR0 R`),
- `bwen_l0_vsolv_leaf_ccd` (non-FMA `x2`/`xr` dot loops, `curv`, `g`, scalar soft-threshold +
  clamp, non-FMA residual update `l0LeafDriftBound R j → l0LeafDriftBound R (j + 1)`, full-cycle
  geometric contraction `l0LeafECyc R`, and `K`-sweep suboptimality induction).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.NumOpt.Proofs.L0Solver.LeafCcdMath

open LeanQbe.T LeanQbe.T.FC FC.Head LeanQbe.T.Frontend.C0 Float.Model
open LeanQbe.T.Examples.NumOpt.Spec
open LeanQbe.T.Examples.NumOpt.Proofs
open LeanQbe.T.Examples.NumOpt.Proofs.CheckerHelpers
open LeanQbe.T.Examples.NumOpt.Proofs.L0VerifiedSolverSpecs
open LeanQbe.T.Examples.NumOpt.Proofs.L0Solver.LeafMath

/-! ## 0. Private Pure-Kernel `Rat` Micro-Kit -/

private local instance : Std.Associative (α := Rat) (· + ·) := ⟨Rat.add_assoc⟩
private local instance : Std.Commutative (α := Rat) (· + ·) := ⟨Rat.add_comm⟩
private local instance : Std.Associative (α := Rat) (· * ·) := ⟨Rat.mul_assoc⟩
private local instance : Std.Commutative (α := Rat) (· * ·) := ⟨Rat.mul_comm⟩

private theorem r_tr {a b c : Rat} (h1 : a ≤ b) (h2 : b ≤ c) : a ≤ c := Rat.le_trans h1 h2
private theorem r_al {a b c : Rat} (h : a ≤ b) : c + a ≤ c + b := Rat.add_le_add_left.mpr h
private theorem r_ar {a b c : Rat} (h : a ≤ b) : a + c ≤ b + c := Rat.add_le_add_right.mpr h
private theorem r_add_le {a b c d : Rat} (h1 : a ≤ b) (h2 : c ≤ d) : a + c ≤ b + d :=
  r_tr (r_ar h1) (r_al h2)
private theorem r_sub_le {a b c d : Rat} (h1 : a ≤ b) (h2 : d ≤ c) : a - c ≤ b - d := by
  rw [Rat.sub_eq_add_neg, Rat.sub_eq_add_neg]; exact r_add_le h1 (Rat.neg_le_neg h2)
private theorem r_an {a b : Rat} (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ a + b := Rat.add_nonneg ha hb
private theorem r_mn {a b : Rat} (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ a * b := Rat.mul_nonneg ha hb
private theorem r_ml {a b c : Rat} (h : a ≤ b) (hc : 0 ≤ c) : c * a ≤ c * b :=
  Rat.mul_le_mul_of_nonneg_left h hc
private theorem r_mr {a b c : Rat} (h : a ≤ b) (hc : 0 ≤ c) : a * c ≤ b * c :=
  Rat.mul_le_mul_of_nonneg_right h hc
private theorem r_le_add_l {a b : Rat} (ha : 0 ≤ a) : b ≤ a + b := by
  have h := r_ar (c := b) ha; rwa [Rat.zero_add] at h
private theorem r_le_add_r {a b : Rat} (hb : 0 ≤ b) : a ≤ a + b := by
  have h := r_al (c := a) hb; rwa [Rat.add_zero] at h
private theorem r_sub_le_self {a b : Rat} (hb : 0 ≤ b) : a - b ≤ a := by
  rw [Rat.sub_right_le_iff_le_add]; exact r_le_add_r hb
private theorem r_sub_nonneg {a b : Rat} (h : b ≤ a) : 0 ≤ a - b := by
  have h1 := r_sub_le h (Rat.le_refl (a := b)); rwa [Rat.sub_self] at h1
private theorem r_le_of_sub_nonneg {a b : Rat} (h : 0 ≤ a - b) : b ≤ a := by
  have h1 := r_ar (c := b) h; rwa [Rat.zero_add, Rat.sub_add_cancel] at h1
private theorem r_nat_add (a b c : Nat) (h : a + b = c) :
    OfNat.ofNat (α := Rat) a + OfNat.ofNat b = OfNat.ofNat c := by
  change (a : Rat) + (b : Rat) = (c : Rat); rw [← Rat.natCast_add, h]
private theorem r_nat_mul (a b c : Nat) (h : a * b = c) :
    OfNat.ofNat (α := Rat) a * OfNat.ofNat b = OfNat.ofNat c := by
  change (a : Rat) * (b : Rat) = (c : Rat); rw [← Rat.natCast_mul, h]
private theorem r_half_nn : (0 : Rat) ≤ 1 / 2 := rat_div_nonneg (by decide) (by decide)
private theorem r_half_le_one : (1 / 2 : Rat) ≤ 1 :=
  (rat_div_le_iff (by decide)).2 (by rw [Rat.one_mul]; decide)
private theorem r_quarter_le_one : (1 / 4 : Rat) ≤ 1 :=
  (rat_div_le_iff (by decide)).2 (by rw [Rat.one_mul]; decide)
private theorem r_one_le_pow2Z_zero : (1 : Rat) ≤ pow2Z 0 := pow2Z_zero.symm ▸ Rat.le_refl
private theorem r_u64_nn : (0 : Rat) ≤ u64 := Rat.le_of_lt u64_pos
private theorem r_eta_nn : (0 : Rat) ≤ eta64 := Rat.le_of_lt eta64_pos
private theorem r_one_le_1u : (1 : Rat) ≤ 1 + u64 := r_le_add_r r_u64_nn
private theorem r_1u_nn : (0 : Rat) ≤ 1 + u64 := r_an (by decide) r_u64_nn
private theorem r_1u_le_2 : 1 + u64 ≤ 2 := by
  rw [← r_nat_add 1 1 2 rfl]; exact r_al (r_tr u64_le_half r_half_le_one)
private theorem r_5u_le_quarter : 5 * u64 ≤ 1 / 4 :=
  r_tr (r_mr (by decide : (5 : Rat) ≤ 32) r_u64_nn) u64_mul_32_le_quarter
private theorem r_nn_of_1le {a : Rat} (h : 1 ≤ a) : 0 ≤ a := r_tr (by decide) h
private theorem r_sub_mul (a b c : Rat) : (a - b) * c = a * c - b * c := by
  rw [Rat.sub_eq_add_neg, Rat.add_mul, Rat.neg_mul, ← Rat.sub_eq_add_neg]
private theorem r_mul_sub (a b c : Rat) : a * (b - c) = a * b - a * c := by
  rw [Rat.sub_eq_add_neg, Rat.mul_add, Rat.mul_neg, ← Rat.sub_eq_add_neg]
private theorem r_neg_sub (a b : Rat) : -(a - b) = b - a := by
  rw [Rat.sub_eq_add_neg, Rat.neg_add, Rat.neg_neg, Rat.add_comm, ← Rat.sub_eq_add_neg]
private theorem r_two_mul (a : Rat) : 2 * a = a + a := by
  rw [← r_nat_add 1 1 2 rfl, Rat.add_mul, Rat.one_mul]
private theorem r_div_eq_mul_one_div (a b : Rat) : a / b = a * (1 / b) := by
  rw [Rat.div_def, Rat.div_def, Rat.one_mul]
private theorem r_div_add_div (a b c : Rat) : a / c + b / c = (a + b) / c := by
  rw [Rat.div_def, Rat.div_def, Rat.div_def, ← Rat.add_mul]
private theorem r_div_sub_div (a b c : Rat) : a / c - b / c = (a - b) / c := by
  rw [Rat.div_def, Rat.div_def, Rat.div_def, ← r_sub_mul]
private theorem r_div_mul_cancel {a b : Rat} (hb : b ≠ 0) : a / b * b = a := by
  rw [Rat.div_def, Rat.mul_assoc, Rat.inv_mul_cancel b hb, Rat.mul_one]
private theorem r_mul_div_cancel {a b : Rat} (hb : b ≠ 0) : a * b / b = a := by
  rw [Rat.div_def, Rat.mul_assoc, Rat.mul_inv_cancel b hb, Rat.mul_one]
private theorem r_div_self {a : Rat} (ha : a ≠ 0) : a / a = 1 := by
  rw [Rat.div_def, Rat.mul_inv_cancel a ha]
private theorem r_half_le_1subu : (1 / 2 : Rat) ≤ 1 - u64 := by
  have h12 : (1 : Rat) - 1 / 2 = 1 / 2 := by
    have h1 : (1 : Rat) = 1 / 2 + 1 / 2 := by
      rw [r_div_add_div, r_nat_add 1 1 2 rfl, r_div_self (by decide)]
    conv => lhs; lhs; rw [h1]
    exact Rat.add_sub_cancel
  rw [← h12]; exact r_sub_le Rat.le_refl u64_le_half
private theorem r_zero_div (a : Rat) : (0 : Rat) / a = 0 := by
  rw [Rat.div_def, Rat.zero_mul]
private theorem r_abs_zero : (0 : Rat).abs = 0 := by decide
private theorem r_abs_zero_sub (t : Rat) : (0 - t).abs = t.abs := by
  rw [Rat.sub_eq_add_neg, Rat.zero_add, rat_abs_neg]
private theorem r_abs_of_nonneg {x : Rat} (hx : 0 ≤ x) : x.abs = x := by
  rw [rat_abs_eq, ite_eq_left hx]
private theorem r_abs_sub_comm (a b : Rat) : (a - b).abs = (b - a).abs := by
  rw [← r_neg_sub b a, rat_abs_neg]
private theorem r_abs_le_of_sub_le {x y e : Rat} (h : (x - y).abs ≤ e) : x.abs ≤ e + y.abs := by
  have ht := rat_abs_add_le (x - y) y; rw [Rat.sub_add_cancel] at ht; exact r_tr ht (r_ar h)
private theorem r_abs_sub_le_tri {a b c e1 e2 : Rat}
    (h1 : (a - b).abs ≤ e1) (h2 : (b - c).abs ≤ e2) : (a - c).abs ≤ e1 + e2 := by
  have ht := rat_abs_add_le (a - b) (b - c)
  have heq : a - b + (b - c) = a - c := by
    rw [Rat.sub_eq_add_neg, Rat.sub_eq_add_neg, Rat.sub_eq_add_neg, ← Rat.add_assoc,
      Rat.add_assoc a (-b) b, Rat.neg_add_cancel, Rat.add_zero]
  rw [heq] at ht; exact r_tr ht (r_add_le h1 h2)
private theorem r_abs_add_sub_add {a b c d e1 e2 : Rat}
    (h1 : (a - c).abs ≤ e1) (h2 : (b - d).abs ≤ e2) : (a + b - (c + d)).abs ≤ e1 + e2 := by
  have ht := rat_abs_add_le (a - c) (b - d)
  have heq : a - c + (b - d) = a + b - (c + d) := by
    simp only [Rat.sub_eq_add_neg, Rat.neg_add]; ac_rfl
  rw [heq] at ht; exact r_tr ht (r_add_le h1 h2)
private theorem r_abs_sub_sub_sub {a b c d e1 e2 : Rat}
    (h1 : (a - c).abs ≤ e1) (h2 : (b - d).abs ≤ e2) : (a - b - (c - d)).abs ≤ e1 + e2 := by
  have ht := rat_abs_add_le (a - c) (-(b - d))
  have heq : a - c + -(b - d) = a - b - (c - d) := by
    simp only [Rat.sub_eq_add_neg, Rat.neg_add, Rat.neg_neg]; ac_rfl
  rw [heq, rat_abs_neg] at ht; exact r_tr ht (r_add_le h1 h2)
private theorem r_abs_sub_le {a b Ma Mb : Rat}
    (ha : a.abs ≤ Ma) (hb : b.abs ≤ Mb) : (a - b).abs ≤ Ma + Mb := by
  rw [Rat.sub_eq_add_neg]; exact r_tr (rat_abs_add_le a (-b)) (r_add_le ha (by rwa [rat_abs_neg]))
private theorem r_eq_of_abs_sub_le_zero {a b : Rat} (h : (a - b).abs ≤ 0) : a = b := by
  have ⟨h1, h2⟩ := rat_abs_le_iff.mp h
  rw [Rat.neg_zero] at h1
  have hz : a - b = 0 := Rat.le_antisymm h2 h1
  have h3 := congrArg (· + b) hz; rwa [Rat.sub_add_cancel, Rat.zero_add] at h3
private theorem r_nonneg_of_abs_sub_le {x t : Rat} (h : (x - t).abs ≤ t) : 0 ≤ x := by
  have h1 := r_ar (c := t) (rat_abs_le_iff.mp h).1
  rwa [Rat.neg_add_cancel, Rat.sub_add_cancel] at h1
private theorem r_rn_accum_step {s' mid exact A pA pE : Rat} {k : Nat}
    (hpE1 : 1 ≤ pE)
    (hadd : (s' - mid).abs ≤ u64 * mid.abs)
    (hmidErr : (mid - exact).abs ≤ (pA - 1) * A + ((k : Rat) * pE + 1) * eta64)
    (hmidAbs : mid.abs ≤ pA * A + ((k : Rat) * pE + 1) * eta64) :
    (s' - exact).abs ≤
      ((1 + u64) * pA - 1) * A + ((k + 1 : Nat) : Rat) * ((1 + u64) * pE) * eta64 := by
  have htri := r_abs_sub_le_tri (r_tr hadd (r_ml hmidAbs r_u64_nn)) hmidErr
  have hAeq : u64 * (pA * A) + (pA - 1) * A = ((1 + u64) * pA - 1) * A := by
    rw [r_sub_mul, r_sub_mul, Rat.add_mul (1 : Rat) u64 pA, Rat.one_mul, Rat.one_mul,
      Rat.add_mul pA (u64 * pA) A, Rat.sub_eq_add_neg, Rat.sub_eq_add_neg]; ac_rfl
  have hEeq : u64 * (((k : Rat) * pE + 1) * eta64) + ((k : Rat) * pE + 1) * eta64 =
      (1 + u64) * (((k : Rat) * pE + 1) * eta64) := by
    rw [Rat.add_mul (1 : Rat) u64, Rat.one_mul, Rat.add_comm]
  have h1le : (k : Rat) * pE + 1 ≤ ((k + 1 : Nat) : Rat) * pE := by
    rw [Rat.natCast_add, show ((1 : Nat) : Rat) = 1 from rfl, Rat.add_mul, Rat.one_mul]
    exact r_al hpE1
  have hEle : (1 + u64) * (((k : Rat) * pE + 1) * eta64) ≤
      ((k + 1 : Nat) : Rat) * ((1 + u64) * pE) * eta64 := by
    have hm := r_ml (r_mr h1le r_eta_nn) r_1u_nn
    rwa [show (1 + u64) * (((k + 1 : Nat) : Rat) * pE * eta64) =
      ((k + 1 : Nat) : Rat) * ((1 + u64) * pE) * eta64 by ac_rfl] at hm
  refine r_tr htri ?_
  rw [Rat.mul_add, show u64 * (pA * A) + u64 * (((k : Rat) * pE + 1) * eta64) +
      ((pA - 1) * A + ((k : Rat) * pE + 1) * eta64) =
      (u64 * (pA * A) + (pA - 1) * A) +
      (u64 * (((k : Rat) * pE + 1) * eta64) + ((k : Rat) * pE + 1) * eta64) by ac_rfl,
    hAeq, hEeq]
  exact r_al hEle
private theorem r_half_le_of_rel_err {c s L : Rat} (hL : 0 ≤ L) (hLs : L ≤ s)
    (hrel : (c - s).abs ≤ u64 * s) : (1 / 2) * L ≤ c := by
  have hlo : (1 - u64) * s ≤ c := by
    have h1 := r_ar (c := s) (rat_abs_le_iff.mp hrel).1
    rw [Rat.sub_add_cancel] at h1
    rwa [r_sub_mul, Rat.one_mul, Rat.sub_eq_add_neg, Rat.add_comm]
  exact r_tr (rat_mul_le_mul r_half_nn hL r_half_le_1subu hLs) hlo
private theorem r_div_sub_div_same_num {x c d : Rat} (hc : c ≠ 0) (hd : d ≠ 0) :
    x / c - x / d = x * (d - c) / (c * d) := by
  have h1 : x * d / (c * d) = x / c := by
    rw [Rat.div_def, Rat.div_def, Rat.inv_mul_rev,
      show x * d * (d⁻¹ * c⁻¹) = x * (d * d⁻¹) * c⁻¹ by ac_rfl,
      Rat.mul_inv_cancel d hd, Rat.mul_one]
  have h2 : x * c / (c * d) = x / d := by
    rw [Rat.div_def, Rat.div_def, Rat.inv_mul_rev,
      show x * c * (d⁻¹ * c⁻¹) = x * (c * c⁻¹) * d⁻¹ by ac_rfl,
      Rat.mul_inv_cancel c hc, Rat.mul_one]
  rw [r_mul_sub, ← r_div_sub_div, h1, h2]

/-! ## 1. Non-FMA RN-Even Dot Product & Residual Refresh (`<= std3`) -/

private theorem ratPow_one_add_u64_ge_one (k : Nat) : 1 ≤ ratPow (1 + u64) k := by
  have h := ratPow_mono_of_ge_one r_one_le_1u (Nat.zero_le k)
  rwa [ratPow_zero] at h

private theorem ratPow_one_add_u64_sub_one_ge_u64 {k : Nat} (hk : 1 ≤ k) :
    u64 ≤ ratPow (1 + u64) k - 1 := by
  have h := ratPow_mono_of_ge_one r_one_le_1u hk
  rw [ratPow_succ, ratPow_zero, Rat.mul_one] at h
  have h1 : 1 + u64 - 1 = u64 := by rw [Rat.add_comm (1 : Rat) u64, Rat.add_sub_cancel]
  have h2 := r_sub_le h (Rat.le_refl (a := (1 : Rat)))
  rwa [h1] at h2

private theorem rn_fadd_eq_rhs_of_val_zero {s b r : BitVec 64}
    (hsF : f64IsFinite s = true) (hs0 : f64ValRat s = 0)
    (hbF : f64IsFinite b = true) (hbLt : (f64ValRat b).abs < f64ValRat ivMaxFinP)
    (hrRel : floatResultRel .d (UnpackedFloat.add .binary64
      (unpackFloat .d s) (unpackFloat .d b)) r) :
    f64IsFinite r = true ∧ f64ValRat r = f64ValRat b := by
  have ⟨hn, hno⟩ := fadd_nearestOrOverflow hsF hbF
  have hrEq : r = f64Add s b := floatResultRel_eq_pack_of_res_not_nan hrRel hn
  rw [hrEq]
  have hfin : f64IsFinite (f64Add s b) = true :=
    f64IsFinite_of_nearestOrOverflow_lt hno (by rw [hs0, Rat.zero_add]; exact hbLt)
  have h0 := (fadd_isNearestF64 hsF hbF hfin).2 b hbF
  rw [hs0, Rat.zero_add, Rat.sub_self, r_abs_zero] at h0
  exact ⟨hfin, r_eq_of_abs_sub_le_zero h0⟩

public theorem rn_fmul_nonneg {a b p : BitVec 64}
    (haF : f64IsFinite a = true) (hbF : f64IsFinite b = true)
    (hab : 0 ≤ f64ValRat a * f64ValRat b) (hpF : f64IsFinite p = true)
    (hpRel : floatResultRel .d (UnpackedFloat.mul .binary64
      (unpackFloat .d a) (unpackFloat .d b)) p) :
    0 ≤ f64ValRat p := by
  have ⟨hn, _⟩ := fmul_nearestOrOverflow haF hbF
  have hpEq : p = f64Mul a b := floatResultRel_eq_pack_of_res_not_nan hpRel hn
  rw [hpEq] at hpF ⊢
  have h0 := (fmul_isNearestF64 haF hbF hpF).2 0#64 f64IsFinite_zero
  rw [f64ValRat_zero, r_abs_zero_sub, r_abs_of_nonneg hab] at h0
  exact r_nonneg_of_abs_sub_le h0

public theorem rn_fadd_nonneg {a b s : BitVec 64}
    (haF : f64IsFinite a = true) (hbF : f64IsFinite b = true)
    (ha : 0 ≤ f64ValRat a) (hb : 0 ≤ f64ValRat b) (hsF : f64IsFinite s = true)
    (hsRel : floatResultRel .d (UnpackedFloat.add .binary64
      (unpackFloat .d a) (unpackFloat .d b)) s) :
    0 ≤ f64ValRat s := by
  have ⟨hn, _⟩ := fadd_nearestOrOverflow haF hbF
  have hsEq : s = f64Add a b := floatResultRel_eq_pack_of_res_not_nan hsRel hn
  rw [hsEq] at hsF ⊢
  have h0 := (fadd_isNearestF64 haF hbF hsF).2 0#64 f64IsFinite_zero
  rw [f64ValRat_zero, r_abs_zero_sub, r_abs_of_nonneg (r_an ha hb)] at h0
  exact r_nonneg_of_abs_sub_le h0

private theorem rangeSum_abs_le {n : Nat} (k : Nat) (f : Fin n → Rat) :
    (rangeSum 0 k f).abs ≤ rangeSum 0 k (fun i => (f i).abs) := by
  unfold rangeSum
  have h1 := finSum_abs_le_l1 (fun i : Fin n => if 0 ≤ i.val ∧ i.val < k then f i else 0)
  refine r_tr h1 (finSum_le fun i => ?_)
  by_cases h : 0 ≤ i.val ∧ i.val < k
  · simp only [h.1, h.2, and_self, ↓reduceIte]; exact Rat.le_refl
  · dsimp only; rw [ite_eq_right h, ite_eq_right h, r_abs_zero]; exact Rat.le_refl

/-- Single non-FMA RN-even dot-product step `p = a * b; s' = s + p`.
Preserves finiteness, exact `((1+u)^k - 1) * A_k + k (1+u)^k η` rounding error, and
nonnegativity when all terms are nonnegative! -/
public theorem rn_dot_step {n k : Nat} {x y : RVec n} {M : Rat}
    (hk : k < n) (hnM : n ≤ bwenMaxDim) (_hMnn : 0 ≤ M) (hM650 : M ≤ pow2Z 650)
    (hA1Le : rangeSum 0 (k + 1) (fun i => (x i * y i).abs) ≤ M)
    {s aW bW p s' : BitVec 64}
    (hsF : f64IsFinite s = true) (hs0 : k = 0 → f64ValRat s = 0)
    (hsErr : (f64ValRat s - rangeSum 0 k (fun i => x i * y i)).abs ≤
      (ratPow (1 + u64) k - 1) * rangeSum 0 k (fun i => (x i * y i).abs) +
        (k : Rat) * ratPow (1 + u64) k * eta64)
    (haF : f64IsFinite aW = true) (haV : f64ValRat aW = x ⟨k, hk⟩)
    (hbF : f64IsFinite bW = true) (hbV : f64ValRat bW = y ⟨k, hk⟩)
    (hpRel : floatResultRel .d (UnpackedFloat.mul .binary64
      (unpackFloat .d aW) (unpackFloat .d bW)) p)
    (hsRel : floatResultRel .d (UnpackedFloat.add .binary64
      (unpackFloat .d s) (unpackFloat .d p)) s') :
    f64IsFinite p = true ∧ f64IsFinite s' = true ∧
    (f64ValRat s' - rangeSum 0 (k + 1) (fun i => x i * y i)).abs ≤
      (ratPow (1 + u64) (k + 1) - 1) * rangeSum 0 (k + 1) (fun i => (x i * y i).abs) +
        ((k + 1 : Nat) : Rat) * ratPow (1 + u64) (k + 1) * eta64 ∧
    (0 ≤ f64ValRat s → 0 ≤ x ⟨k, hk⟩ * y ⟨k, hk⟩ → 0 ≤ f64ValRat s') := by
  let S0 := rangeSum 0 k (fun i => x i * y i)
  let A0 := rangeSum 0 k (fun i => (x i * y i).abs)
  let S1 := rangeSum 0 (k + 1) (fun i => x i * y i)
  let A1 := rangeSum 0 (k + 1) (fun i => (x i * y i).abs)
  have hSstep : S1 = S0 + x ⟨k, hk⟩ * y ⟨k, hk⟩ := rangeSum_step (Nat.zero_le _) hk _
  have hAstep : A1 = A0 + (x ⟨k, hk⟩ * y ⟨k, hk⟩).abs := rangeSum_step (Nat.zero_le _) hk _
  have hA0nn : 0 ≤ A0 := finSum_nonneg fun i => by split; exact rat_abs_nonneg _; exact Rat.le_refl
  have hA1nn : 0 ≤ A1 := hAstep ▸ r_an hA0nn (rat_abs_nonneg _)
  have htermLeM : (x ⟨k, hk⟩ * y ⟨k, hk⟩).abs ≤ M := r_tr (r_le_add_l hA0nn) (hAstep ▸ hA1Le)
  have ⟨hpNN, hpNO⟩ := fmul_nearestOrOverflow haF hbF
  have hpEq : p = f64Mul aW bW := floatResultRel_eq_pack_of_res_not_nan hpRel hpNN
  have hpF : f64IsFinite p = true := by
    rw [hpEq]; refine f64IsFinite_of_nearestOrOverflow_lt hpNO ?_
    rw [haV, hbV]; exact pow2Z_le_lt_maxFinP (r_tr htermLeM hM650) (by decide)
  have hpMix : MixedRnErr u64 eta64 (x ⟨k, hk⟩ * y ⟨k, hk⟩) (f64ValRat p) := by
    rw [hpEq, ← haV, ← hbV]; exact fmul_mixedRnErr haF hbF (hpEq ▸ hpF)
  unfold MixedRnErr at hpMix
  have hkLeM : k ≤ bwenMaxDim := Nat.le_trans (Nat.le_of_lt hk) hnM
  have hkLe : k ≤ 2 ^ 21 := Nat.le_trans hkLeM (by decide)
  have hpowLe2 : ratPow (1 + u64) k ≤ 2 := ratPow_one_add_u64_le_two hkLe
  have hpowGe1 : 1 ≤ ratPow (1 + u64) k := ratPow_one_add_u64_ge_one k
  have hk20 : (k : Rat) ≤ pow2Z 20 := maxDim_le_pow2Z20 hkLeM
  have hkEta : ((k : Rat) * ratPow (1 + u64) k + 1) * eta64 ≤ pow2Z (-1050) := by
    have h1 : (k : Rat) * ratPow (1 + u64) k ≤ pow2Z 21 := by
      have hm := rat_mul_le_mul Rat.natCast_nonneg (r_nn_of_1le hpowGe1) hk20 hpowLe2
      rwa [Rat.mul_comm (pow2Z 20) 2, ← pow2Z_add_one] at hm
    have h2 : (k : Rat) * ratPow (1 + u64) k + 1 ≤ pow2Z 22 :=
      pow2Z_sum_le h1 r_one_le_pow2Z_zero (k := 21) (c := 22)
        (by decide) (by decide) (by decide)
    have hnn : 0 ≤ (k : Rat) * ratPow (1 + u64) k + 1 :=
      r_an (r_mn Rat.natCast_nonneg (r_nn_of_1le hpowGe1)) (by decide)
    exact pow2Z_mul_le hnn r_eta_nn h2 eta64_le_pow2Z (c := -1050) (by decide)
  by_cases hk0 : k = 0
  · subst hk0
    have hsVal0 : f64ValRat s = 0 := hs0 rfl
    have hpAbsLt : (f64ValRat p).abs < f64ValRat ivMaxFinP := by
      have h1 : (1 + u64) * (x ⟨0, hk⟩ * y ⟨0, hk⟩).abs ≤ pow2Z 651 := by
        have hm := rat_mul_le_mul r_1u_nn (rat_abs_nonneg _) r_1u_le_2 (r_tr htermLeM hM650)
        rwa [← pow2Z_add_one] at hm
      have hpAbsB : (f64ValRat p).abs ≤ (1 + u64) * (x ⟨0, hk⟩ * y ⟨0, hk⟩).abs + eta64 := by
        have ht := r_abs_le_of_sub_le hpMix
        rwa [show u64 * (x ⟨0, hk⟩ * y ⟨0, hk⟩).abs + eta64 + (x ⟨0, hk⟩ * y ⟨0, hk⟩).abs =
          (1 + u64) * (x ⟨0, hk⟩ * y ⟨0, hk⟩).abs + eta64 by
            rw [Rat.add_mul, Rat.one_mul]; ac_rfl] at ht
      exact pow2Z_le_lt_maxFinP (r_tr hpAbsB
        (pow2Z_sum_le h1 eta64_le_pow2Z (k := 651) (c := 652) (by decide) (by decide) (by decide)))
        (by decide)
    have ⟨hs'F, hs'V⟩ := rn_fadd_eq_rhs_of_val_zero hsF hsVal0 hpF hpAbsLt hsRel
    have hS0z : S0 = 0 := by
      dsimp only [S0]; unfold rangeSum
      rw [finSum_congr (g := fun _ => (0 : Rat)) (fun _ => by simp), finSum_zero]
    have hA0z : A0 = 0 := by
      dsimp only [A0]; unfold rangeSum
      rw [finSum_congr (g := fun _ => (0 : Rat)) (fun _ => by simp), finSum_zero]
    refine ⟨hpF, hs'F, ?_, fun _ hxy => ?_⟩
    · change (f64ValRat s' - S1).abs ≤ (ratPow (1 + u64) 1 - 1) * A1 +
        ((1 : Nat) : Rat) * ratPow (1 + u64) 1 * eta64
      rw [hs'V, hSstep, hS0z, hAstep, hA0z, ratPow_succ, ratPow_zero, Rat.zero_add, Rat.zero_add,
        Rat.mul_one, show ((1 : Nat) : Rat) = 1 from rfl, Rat.one_mul,
        Rat.add_comm (1 : Rat) u64, Rat.add_sub_cancel]
      exact r_tr hpMix (r_al (by
        rw [Rat.add_mul, Rat.one_mul]; exact r_le_add_l (r_mn r_u64_nn r_eta_nn)))
    · rw [hs'V]; exact rn_fmul_nonneg haF hbF (by rw [haV, hbV]; exact hxy) hpF hpRel
  · have huLe : u64 ≤ ratPow (1 + u64) k - 1 :=
      ratPow_one_add_u64_sub_one_ge_u64 (Nat.pos_of_ne_zero hk0)
    have hmidErr : (f64ValRat s + f64ValRat p - S1).abs ≤
        (ratPow (1 + u64) k - 1) * A1 + ((k : Rat) * ratPow (1 + u64) k + 1) * eta64 := by
      have htri := r_abs_add_sub_add hsErr hpMix
      have hmul := r_mr huLe (rat_abs_nonneg (x ⟨k, hk⟩ * y ⟨k, hk⟩))
      rw [hSstep, hAstep]
      refine r_tr htri ?_
      rw [Rat.mul_add, Rat.add_mul, Rat.one_mul]
      have hre : (ratPow (1 + u64) k - 1) * A0 + (k : Rat) * ratPow (1 + u64) k * eta64 +
          (u64 * (x ⟨k, hk⟩ * y ⟨k, hk⟩).abs + eta64) =
          ((ratPow (1 + u64) k - 1) * A0 + u64 * (x ⟨k, hk⟩ * y ⟨k, hk⟩).abs) +
          ((k : Rat) * ratPow (1 + u64) k * eta64 + eta64) := by ac_rfl
      rw [hre]; exact r_ar (r_al hmul)
    have hmidAbs : (f64ValRat s + f64ValRat p).abs ≤
        ratPow (1 + u64) k * A1 + ((k : Rat) * ratPow (1 + u64) k + 1) * eta64 := by
      have ht := r_abs_le_of_sub_le hmidErr
      have hS1abs : S1.abs ≤ A1 := rangeSum_abs_le (k + 1) (fun i => x i * y i)
      refine r_tr ht (r_tr (r_al hS1abs) ?_)
      rw [show (ratPow (1 + u64) k - 1) * A1 + ((k : Rat) * ratPow (1 + u64) k + 1) * eta64 + A1 =
        ((ratPow (1 + u64) k - 1) * A1 + A1) + ((k : Rat) * ratPow (1 + u64) k + 1) * eta64 by
          ac_rfl,
        show (ratPow (1 + u64) k - 1) * A1 + A1 = ratPow (1 + u64) k * A1 by
          rw [r_sub_mul, Rat.one_mul, Rat.sub_add_cancel]]
      exact Rat.le_refl
    have ⟨hs'NN, hs'NO⟩ := fadd_nearestOrOverflow hsF hpF
    have hs'Eq : s' = f64Add s p := floatResultRel_eq_pack_of_res_not_nan hsRel hs'NN
    have hs'F : f64IsFinite s' = true := by
      rw [hs'Eq]; refine f64IsFinite_of_nearestOrOverflow_lt hs'NO ?_
      have h1 : ratPow (1 + u64) k * A1 ≤ pow2Z 651 := by
        have hm := rat_mul_le_mul (r_nn_of_1le hpowGe1) hA1nn hpowLe2 (r_tr hA1Le hM650)
        rwa [← pow2Z_add_one] at hm
      exact pow2Z_le_lt_maxFinP (r_tr hmidAbs
        (pow2Z_sum_le h1 hkEta (k := 651) (c := 652) (by decide) (by decide) (by decide)))
        (by decide)
    have haddRel : (f64ValRat s' - (f64ValRat s + f64ValRat p)).abs ≤
        u64 * (f64ValRat s + f64ValRat p).abs := by
      rw [hs'Eq]; exact fadd_exact_subnormal_relErr hsF hpF (hs'Eq ▸ hs'F)
    refine ⟨hpF, hs'F, ?_, fun hsNN hxy => ?_⟩
    · change (f64ValRat s' - S1).abs ≤ (ratPow (1 + u64) (k + 1) - 1) * A1 +
        ((k + 1 : Nat) : Rat) * ratPow (1 + u64) (k + 1) * eta64
      rw [ratPow_succ]
      exact r_rn_accum_step hpowGe1 haddRel hmidErr hmidAbs
    · exact rn_fadd_nonneg hsF hpF hsNN
        (rn_fmul_nonneg haF hbF (by rw [haV, hbV]; exact hxy) hpF hpRel) hs'F hsRel

/-- Finalize non-FMA RN-even dot product at `k = n` into `2 n u64 |x|·|y| + 2 n η`. -/
public theorem rn_dot_finish {n : Nat} {x y : RVec n} {s : BitVec 64} (hnM : n ≤ bwenMaxDim)
    (hErr : (f64ValRat s - rangeSum 0 n (fun i => x i * y i)).abs ≤
      (ratPow (1 + u64) n - 1) * rangeSum 0 n (fun i => (x i * y i).abs) +
        (n : Rat) * ratPow (1 + u64) n * eta64) :
    (f64ValRat s - dot x y).abs ≤
      2 * (n : Rat) * u64 * finSum (fun i => (x i * y i).abs) + 2 * (n : Rat) * eta64 := by
  have hfullS : rangeSum 0 n (fun i => x i * y i) = dot x y := by
    unfold rangeSum dot; exact finSum_congr fun i => by simp [i.isLt]
  have hfullA : rangeSum 0 n (fun i => (x i * y i).abs) = finSum (fun i => (x i * y i).abs) := by
    unfold rangeSum; exact finSum_congr fun i => by simp [i.isLt]
  rw [hfullS, hfullA] at hErr
  have hn21 : n ≤ 2 ^ 21 := Nat.le_trans hnM (by decide)
  have hAnn : 0 ≤ finSum (fun i => (x i * y i).abs) := finSum_nonneg fun i => rat_abs_nonneg _
  have hm1 := r_mr (ratPow_one_add_u64_sub_one_le hn21) hAnn
  have hm2 := r_mr (r_ml (ratPow_one_add_u64_le_two hn21) (Rat.natCast_nonneg (a := n))) r_eta_nn
  rw [show (n : Rat) * 2 * eta64 = 2 * (n : Rat) * eta64 by ac_rfl] at hm2
  exact r_tr hErr (r_add_le hm1 hm2)

/-- Single non-FMA RN-even residual refresh step `s' = s - X[i,j] * β[j]` (when `β[j] ≠ 0`). -/
public theorem rn_refresh_step {p j : Nat} {yi Mr : Rat} {xRow β : RVec p}
    (hj : j < p) (hpM : p ≤ l0VsolvMaxP) (_hMrNN : 0 ≤ Mr) (hMr421 : Mr ≤ pow2Z 421)
    (hA1Le : yi.abs + rangeSum 0 (j + 1) (fun k => (xRow k * β k).abs) ≤ Mr)
    {s xW bW prod s' : BitVec 64}
    (hsF : f64IsFinite s = true)
    (hsErr : (f64ValRat s - (yi - rangeSum 0 j (fun k => xRow k * β k))).abs ≤
      (ratPow (1 + u64) (j + 1) - 1) * (yi.abs + rangeSum 0 j (fun k => (xRow k * β k).abs)) +
        (j : Rat) * ratPow (1 + u64) j * eta64)
    (hxF : f64IsFinite xW = true) (hxV : f64ValRat xW = xRow ⟨j, hj⟩)
    (hbF : f64IsFinite bW = true) (hbV : f64ValRat bW = β ⟨j, hj⟩)
    (hpRel : floatResultRel .d (UnpackedFloat.mul .binary64
      (unpackFloat .d xW) (unpackFloat .d bW)) prod)
    (hsRel : floatResultRel .d (UnpackedFloat.sub .binary64
      (unpackFloat .d s) (unpackFloat .d prod)) s') :
    f64IsFinite prod = true ∧ f64IsFinite s' = true ∧
    (f64ValRat s' - (yi - rangeSum 0 (j + 1) (fun k => xRow k * β k))).abs ≤
      (ratPow (1 + u64) (j + 2) - 1) *
        (yi.abs + rangeSum 0 (j + 1) (fun k => (xRow k * β k).abs)) +
        ((j + 1 : Nat) : Rat) * ratPow (1 + u64) (j + 1) * eta64 := by
  let S0 := rangeSum 0 j (fun k => xRow k * β k)
  let A0 := yi.abs + rangeSum 0 j (fun k => (xRow k * β k).abs)
  let S1 := rangeSum 0 (j + 1) (fun k => xRow k * β k)
  let A1 := yi.abs + rangeSum 0 (j + 1) (fun k => (xRow k * β k).abs)
  have hSstep : S1 = S0 + xRow ⟨j, hj⟩ * β ⟨j, hj⟩ := rangeSum_step (Nat.zero_le _) hj _
  have hAstep : A1 = A0 + (xRow ⟨j, hj⟩ * β ⟨j, hj⟩).abs := by
    dsimp only [A1, A0]; rw [rangeSum_step (Nat.zero_le _) hj, Rat.add_assoc]
  have hA0nn : 0 ≤ A0 := r_an (rat_abs_nonneg yi)
    (finSum_nonneg fun k : Fin p => by split; exact rat_abs_nonneg _; exact Rat.le_refl)
  have hA1nn : 0 ≤ A1 := hAstep ▸ r_an hA0nn (rat_abs_nonneg _)
  have htermLe : (xRow ⟨j, hj⟩ * β ⟨j, hj⟩).abs ≤ Mr := r_tr (r_le_add_l hA0nn) (hAstep ▸ hA1Le)
  have ⟨hpNN, hpNO⟩ := fmul_nearestOrOverflow hxF hbF
  have hpEq : prod = f64Mul xW bW := floatResultRel_eq_pack_of_res_not_nan hpRel hpNN
  have hpF : f64IsFinite prod = true := by
    rw [hpEq]; refine f64IsFinite_of_nearestOrOverflow_lt hpNO ?_
    rw [hxV, hbV]; exact pow2Z_le_lt_maxFinP (r_tr htermLe hMr421) (by decide)
  have hpMix : MixedRnErr u64 eta64 (xRow ⟨j, hj⟩ * β ⟨j, hj⟩) (f64ValRat prod) := by
    rw [hpEq, ← hxV, ← hbV]; exact fmul_mixedRnErr hxF hbF (hpEq ▸ hpF)
  unfold MixedRnErr at hpMix
  have hj1Le : j + 1 ≤ 2 ^ 21 := Nat.le_trans hj (Nat.le_trans hpM (by decide))
  have hpow1Le2 : ratPow (1 + u64) (j + 1) ≤ 2 := ratPow_one_add_u64_le_two hj1Le
  have hpowLe2 : ratPow (1 + u64) j ≤ 2 :=
    ratPow_one_add_u64_le_two (Nat.le_trans (Nat.le_succ j) hj1Le)
  have hpowGe1 : 1 ≤ ratPow (1 + u64) j := ratPow_one_add_u64_ge_one j
  have huLe : u64 ≤ ratPow (1 + u64) (j + 1) - 1 :=
    ratPow_one_add_u64_sub_one_ge_u64 (Nat.le_add_left 1 j)
  have hmidErr : (f64ValRat s - f64ValRat prod - (yi - S1)).abs ≤
      (ratPow (1 + u64) (j + 1) - 1) * A1 + ((j : Rat) * ratPow (1 + u64) j + 1) * eta64 := by
    have htri := r_abs_sub_sub_sub hsErr hpMix
    have hsubEq : yi - S0 - xRow ⟨j, hj⟩ * β ⟨j, hj⟩ = yi - S1 := by
      rw [hSstep, Rat.sub_eq_add_neg, Rat.sub_eq_add_neg, Rat.sub_eq_add_neg, Rat.neg_add,
        Rat.add_assoc]
    rw [hsubEq] at htri
    have hmul := r_mr huLe (rat_abs_nonneg (xRow ⟨j, hj⟩ * β ⟨j, hj⟩))
    rw [hAstep]
    refine r_tr htri ?_
    rw [Rat.mul_add (ratPow (1 + u64) (j + 1) - 1) A0, Rat.add_mul, Rat.one_mul]
    have hre : (ratPow (1 + u64) (j + 1) - 1) * A0 + (j : Rat) * ratPow (1 + u64) j * eta64 +
        (u64 * (xRow ⟨j, hj⟩ * β ⟨j, hj⟩).abs + eta64) =
        ((ratPow (1 + u64) (j + 1) - 1) * A0 + u64 * (xRow ⟨j, hj⟩ * β ⟨j, hj⟩).abs) +
        ((j : Rat) * ratPow (1 + u64) j * eta64 + eta64) := by ac_rfl
    change (ratPow (1 + u64) (j + 1) - 1) * A0 + (j : Rat) * ratPow (1 + u64) j * eta64 +
        (u64 * (xRow ⟨j, hj⟩ * β ⟨j, hj⟩).abs + eta64) ≤ _
    rw [hre]; exact r_ar (r_al hmul)
  have hmidAbs : (f64ValRat s - f64ValRat prod).abs ≤
      ratPow (1 + u64) (j + 1) * A1 + ((j : Rat) * ratPow (1 + u64) j + 1) * eta64 := by
    have ht := r_abs_le_of_sub_le hmidErr
    have hExAbs : (yi - S1).abs ≤ A1 :=
      r_abs_sub_le Rat.le_refl (rangeSum_abs_le (j + 1) (fun k => xRow k * β k))
    refine r_tr ht (r_tr (r_al hExAbs) ?_)
    rw [show (ratPow (1 + u64) (j + 1) - 1) * A1 +
        ((j : Rat) * ratPow (1 + u64) j + 1) * eta64 + A1 =
      ((ratPow (1 + u64) (j + 1) - 1) * A1 + A1) +
        ((j : Rat) * ratPow (1 + u64) j + 1) * eta64 by ac_rfl,
      show (ratPow (1 + u64) (j + 1) - 1) * A1 + A1 = ratPow (1 + u64) (j + 1) * A1 by
        rw [r_sub_mul, Rat.one_mul, Rat.sub_add_cancel]]
    exact Rat.le_refl
  have hj12 : (j : Rat) ≤ pow2Z 12 := maxP_le_pow2Z12 (Nat.le_trans (Nat.le_of_lt hj) hpM)
  have hjEta : ((j : Rat) * ratPow (1 + u64) j + 1) * eta64 ≤ pow2Z (-1060) := by
    have h1 : (j : Rat) * ratPow (1 + u64) j ≤ pow2Z 13 := by
      have hm := rat_mul_le_mul Rat.natCast_nonneg (r_nn_of_1le hpowGe1) hj12 hpowLe2
      rwa [Rat.mul_comm (pow2Z 12) 2, ← pow2Z_add_one] at hm
    have h2 : (j : Rat) * ratPow (1 + u64) j + 1 ≤ pow2Z 14 :=
      pow2Z_sum_le h1 r_one_le_pow2Z_zero (k := 13) (c := 14)
        (by decide) (by decide) (by decide)
    have hnn : 0 ≤ (j : Rat) * ratPow (1 + u64) j + 1 :=
      r_an (r_mn Rat.natCast_nonneg (r_nn_of_1le hpowGe1)) (by decide)
    exact pow2Z_mul_le hnn r_eta_nn h2 eta64_le_pow2Z (c := -1060) (by decide)
  have ⟨hs'NN, hs'NO⟩ := fsub_nearestOrOverflow hsF hpF
  have hs'Eq : s' = f64Sub s prod := floatResultRel_eq_pack_of_res_not_nan hsRel hs'NN
  have hs'F : f64IsFinite s' = true := by
    rw [hs'Eq]; refine f64IsFinite_of_nearestOrOverflow_lt hs'NO ?_
    have h1 : ratPow (1 + u64) (j + 1) * A1 ≤ pow2Z 422 := by
      have hm := rat_mul_le_mul (r_nn_of_1le (ratPow_one_add_u64_ge_one (j + 1))) hA1nn
        hpow1Le2 (r_tr hA1Le hMr421)
      rwa [← pow2Z_add_one] at hm
    exact pow2Z_le_lt_maxFinP (r_tr hmidAbs
      (pow2Z_sum_le h1 hjEta (k := 422) (c := 423) (by decide) (by decide) (by decide)))
      (by decide)
  have hsubRel : (f64ValRat s' - (f64ValRat s - f64ValRat prod)).abs ≤
      u64 * (f64ValRat s - f64ValRat prod).abs := by
    rw [hs'Eq]; exact fsub_exact_subnormal_relErr hsF hpF (hs'Eq ▸ hs'F)
  refine ⟨hpF, hs'F, ?_⟩
  change (f64ValRat s' - (yi - S1)).abs ≤ (ratPow (1 + u64) (j + 2) - 1) * A1 +
    ((j + 1 : Nat) : Rat) * ratPow (1 + u64) (j + 1) * eta64
  rw [ratPow_succ (1 + u64) (j + 1), ratPow_succ (1 + u64) j]
  exact r_rn_accum_step hpowGe1 hsubRel hmidErr hmidAbs

/-- Skip step of residual refresh when `β[j] = 0`. -/
public theorem rn_refresh_skip {p j : Nat} {yi : Rat} {xRow β : RVec p}
    (hj : j < p) (hβ0 : β ⟨j, hj⟩ = 0) {s : BitVec 64}
    (hsErr : (f64ValRat s - (yi - rangeSum 0 j (fun k => xRow k * β k))).abs ≤
      (ratPow (1 + u64) (j + 1) - 1) * (yi.abs + rangeSum 0 j (fun k => (xRow k * β k).abs)) +
        (j : Rat) * ratPow (1 + u64) j * eta64) :
    (f64ValRat s - (yi - rangeSum 0 (j + 1) (fun k => xRow k * β k))).abs ≤
      (ratPow (1 + u64) (j + 2) - 1) *
        (yi.abs + rangeSum 0 (j + 1) (fun k => (xRow k * β k).abs)) +
        ((j + 1 : Nat) : Rat) * ratPow (1 + u64) (j + 1) * eta64 := by
  have hSstep : rangeSum 0 (j + 1) (fun k => xRow k * β k) =
      rangeSum 0 j (fun k => xRow k * β k) := by
    rw [rangeSum_step (Nat.zero_le _) hj, hβ0, Rat.mul_zero, Rat.add_zero]
  have hAstep : rangeSum 0 (j + 1) (fun k => (xRow k * β k).abs) =
      rangeSum 0 j (fun k => (xRow k * β k).abs) := by
    rw [rangeSum_step (Nat.zero_le _) hj, hβ0, Rat.mul_zero, r_abs_zero, Rat.add_zero]
  rw [hSstep, hAstep]
  have hAnn : 0 ≤ yi.abs + rangeSum 0 j (fun k => (xRow k * β k).abs) := r_an (rat_abs_nonneg yi)
    (finSum_nonneg fun k : Fin p => by split; exact rat_abs_nonneg _; exact Rat.le_refl)
  have hp1 := ratPow_mono_of_ge_one r_one_le_1u (Nat.le_succ (j + 1))
  have hp2 := ratPow_mono_of_ge_one r_one_le_1u (Nat.le_succ j)
  have hm1 := r_mr (r_sub_le hp1 (Rat.le_refl (a := (1 : Rat)))) hAnn
  have hm2 := r_mr (rat_mul_le_mul Rat.natCast_nonneg
    (r_nn_of_1le (ratPow_one_add_u64_ge_one j)) (Rat.natCast_le_natCast.mpr (Nat.le_succ j)) hp2)
    r_eta_nn
  exact r_tr hsErr (r_add_le hm1 hm2)

/-- Finalize row residual refresh at `j = p` into `l0LeafDeltaR0 R`. -/
public theorem rn_refresh_finish {n p : Nat} {B : BwenProblem n p} (R : BwenBoxRegime B)
    (hpM : p ≤ l0VsolvMaxP) {β : RVec p} (hβBox : B.BoxFeas β) (i : Fin n) {s : BitVec 64}
    (hsErr : (f64ValRat s - (B.y i - rangeSum 0 p (fun k => B.X i k * β k))).abs ≤
      (ratPow (1 + u64) (p + 1) - 1) *
        ((B.y i).abs + rangeSum 0 p (fun k => (B.X i k * β k).abs)) +
        (p : Rat) * ratPow (1 + u64) p * eta64) :
    (f64ValRat s - B.res β i).abs ≤ l0LeafDeltaR0 R := by
  have hfullS : rangeSum 0 p (fun k => B.X i k * β k) = B.matVec β i := by
    unfold rangeSum BwenProblem.matVec; exact finSum_congr fun k => by simp [k.isLt]
  have hfullA : rangeSum 0 p (fun k => (B.X i k * β k).abs) =
      finSum (fun k => (B.X i k * β k).abs) := by
    unfold rangeSum; exact finSum_congr fun k => by simp [k.isLt]
  rw [hfullS, hfullA] at hsErr
  have hALeMr : (B.y i).abs + finSum (fun k => (B.X i k * β k).abs) ≤ R.M_r := by
    have hsum : finSum (fun k : Fin p => (B.X i k * β k).abs) ≤ (p : Rat) * R.M_X * R.M_β := by
      rw [Rat.mul_assoc (p : Rat) R.M_X R.M_β, ← finSum_const (n := p)]
      refine finSum_le fun k => ?_
      rw [rat_abs_mul]
      exact rat_mul_le_mul (rat_abs_nonneg _) (rat_abs_nonneg _) (R.hX i k)
        (R.boxFeas_abs_le hβBox k)
    unfold BwenBoxRegime.M_r; exact r_add_le (R.hy i) hsum
  have hp1 := R.hDims.2.2.1
  have hp21 : p + 1 ≤ 2 ^ 21 := Nat.le_trans (Nat.add_le_add_right hpM 1) (by decide)
  have hpowSub := ratPow_one_add_u64_sub_one_le hp21
  have hpowLe2 := ratPow_one_add_u64_le_two (Nat.le_trans (Nat.le_succ p) hp21)
  have h2p1 : 2 * ((p + 1 : Nat) : Rat) * u64 ≤ 4 * (p : Rat) * u64 := by
    have h1 : ((p + 1 : Nat) : Rat) ≤ 2 * (p : Rat) := by
      have hp2 : p + 1 ≤ 2 * p := by rw [Nat.two_mul]; exact Nat.add_le_add_left hp1 p
      have hcast := Rat.natCast_le_natCast.mpr hp2
      rwa [Rat.natCast_mul] at hcast
    have hm := r_mr (r_ml h1 (by decide : (0 : Rat) ≤ 2)) r_u64_nn
    rwa [show (2 : Rat) * (2 * (p : Rat)) * u64 = 4 * (p : Rat) * u64 by
      rw [← Rat.mul_assoc (2 : Rat) 2, r_nat_mul 2 2 4 rfl]] at hm
  have hAnn : 0 ≤ (B.y i).abs + finSum (fun k => (B.X i k * β k).abs) :=
    r_an (rat_abs_nonneg _) (finSum_nonneg fun k : Fin p => rat_abs_nonneg _)
  have hm1 := rat_mul_le_mul (r_sub_nonneg (ratPow_one_add_u64_ge_one (p + 1))) hAnn
    (r_tr hpowSub h2p1) hALeMr
  have hm2 : (p : Rat) * ratPow (1 + u64) p * eta64 ≤ 4 * (p : Rat) * eta64 := by
    have h24 := r_mr (r_ml (r_tr hpowLe2 (by decide : (2 : Rat) ≤ 4))
      (Rat.natCast_nonneg (a := p))) r_eta_nn
    rwa [show (p : Rat) * 4 * eta64 = 4 * (p : Rat) * eta64 by ac_rfl] at h24
  unfold l0LeafDeltaR0 BwenProblem.res vecSub
  exact r_tr hsErr (r_add_le hm1 hm2)

/-! ## 2. `l0LeafDriftBound` Monotonicity & Uniform Upper Bound (`<= std3`) -/

public theorem l0LeafDriftBound_zero {n p : Nat} {B : BwenProblem n p} (R : BwenBoxRegime B) :
    l0LeafDriftBound R 0 = l0LeafDeltaR0 R := by
  unfold l0LeafDriftBound
  rw [ratPow_zero, Rat.one_mul, show ((0 : Nat) : Rat) = 0 from rfl, Rat.zero_mul, Rat.add_zero]

public theorem l0LeafDriftBound_mono {n p : Nat} {B : BwenProblem n p} (R : BwenBoxRegime B)
    {j1 j2 : Nat} (hle : j1 ≤ j2) :
    l0LeafDriftBound R j1 ≤ l0LeafDriftBound R j2 := by
  unfold l0LeafDriftBound
  have h4p : (0 : Rat) ≤ 4 * (p : Rat) := r_mn (by decide) Rat.natCast_nonneg
  have hδ0NN : 0 ≤ l0LeafDeltaR0 R := by
    unfold l0LeafDeltaR0
    exact r_an (r_mn (r_mn h4p r_u64_nn) R.M_r_nonneg) (r_mn h4p r_eta_nn)
  have hstepNN : 0 ≤ 8 * u64 * R.M_r + 2 * eta64 :=
    r_an (r_mn (r_mn (by decide) r_u64_nn) R.M_r_nonneg) (r_mn (by decide) r_eta_nn)
  have hpow := ratPow_mono_of_ge_one r_one_le_1u hle
  have hlin := r_mr (Rat.natCast_le_natCast.mpr hle) hstepNN
  have htermNN : 0 ≤ l0LeafDeltaR0 R + (j1 : Rat) * (8 * u64 * R.M_r + 2 * eta64) :=
    r_an hδ0NN (r_mn Rat.natCast_nonneg hstepNN)
  exact rat_mul_le_mul (r_nn_of_1le (ratPow_one_add_u64_ge_one j1)) htermNN hpow (r_al hlin)

public theorem l0LeafDriftBound_le_max {n p : Nat} {B : BwenProblem n p} (R : BwenBoxRegime B)
    (hpM : p ≤ l0VsolvMaxP) {j : Nat} (hj : j ≤ p) :
    l0LeafDriftBound R j ≤ l0LeafDeltaRMax R := by
  refine r_tr (l0LeafDriftBound_mono R hj) ?_
  unfold l0LeafDriftBound l0LeafDeltaR0 l0LeafDeltaRMax
  have hpow2 : ratPow (1 + u64) p ≤ 2 :=
    ratPow_one_add_u64_le_two (Nat.le_trans hpM (by decide))
  have htermEq : 4 * (p : Rat) * u64 * R.M_r + 4 * (p : Rat) * eta64 +
      (p : Rat) * (8 * u64 * R.M_r + 2 * eta64) =
      12 * (p : Rat) * u64 * R.M_r + 6 * (p : Rat) * eta64 := by
    rw [Rat.mul_add,
      show 4 * (p : Rat) * u64 * R.M_r + 4 * (p : Rat) * eta64 +
        ((p : Rat) * (8 * u64 * R.M_r) + (p : Rat) * (2 * eta64)) =
        (4 + 8) * ((p : Rat) * u64 * R.M_r) + (4 + 2) * ((p : Rat) * eta64) by
          rw [Rat.add_mul, Rat.add_mul]; ac_rfl,
      r_nat_add 4 8 12 rfl, r_nat_add 4 2 6 rfl]
    ac_rfl
  rw [htermEq]
  have htermNN : 0 ≤ 12 * (p : Rat) * u64 * R.M_r + 6 * (p : Rat) * eta64 :=
    r_an (r_mn (r_mn (r_mn (by decide) Rat.natCast_nonneg) r_u64_nn) R.M_r_nonneg)
      (r_mn (r_mn (by decide) Rat.natCast_nonneg) r_eta_nn)
  have hm := r_mr hpow2 htermNN
  have h2eq : 2 * (12 * (p : Rat) * u64 * R.M_r + 6 * (p : Rat) * eta64) =
      24 * (p : Rat) * u64 * R.M_r + 12 * (p : Rat) * eta64 := by
    rw [Rat.mul_add, show 2 * (12 * (p : Rat) * u64 * R.M_r) =
        (2 * 12) * (p : Rat) * u64 * R.M_r by ac_rfl,
      show 2 * (6 * (p : Rat) * eta64) = (2 * 6) * (p : Rat) * eta64 by ac_rfl,
      r_nat_mul 2 12 24 rfl, r_nat_mul 2 6 12 rfl]
  rwa [h2eq] at hm

public theorem regime_res_abs_le_Mr {n p : Nat} {B : BwenProblem n p} (R : BwenBoxRegime B)
    {β : RVec p} (hβ : B.BoxFeas β) (i : Fin n) :
    (B.y i).abs + finSum (fun j : Fin p => (B.X i j * β j).abs) ≤ R.M_r ∧
    (B.res β i).abs ≤ R.M_r := by
  have hsum : finSum (fun j : Fin p => (B.X i j * β j).abs) ≤ (p : Rat) * R.M_X * R.M_β := by
    rw [Rat.mul_assoc (p : Rat) R.M_X R.M_β, ← finSum_const (n := p)]
    refine finSum_le fun j => ?_
    rw [rat_abs_mul]
    exact rat_mul_le_mul (rat_abs_nonneg _) (rat_abs_nonneg _) (R.hX i j) (R.boxFeas_abs_le hβ j)
  have h1 : (B.y i).abs + finSum (fun j : Fin p => (B.X i j * β j).abs) ≤ R.M_r := by
    unfold BwenBoxRegime.M_r; exact r_add_le (R.hy i) hsum
  refine ⟨h1, ?_⟩
  unfold BwenProblem.res vecSub BwenProblem.matVec
  exact r_tr (r_abs_sub_le Rat.le_refl (finSum_abs_le_l1 (fun j : Fin p => B.X i j * β j))) h1

/-! ## 3. Single-Coordinate Leaf CCD Step Discharge (`<= std3`) -/

private theorem ratSoftAsym_lipschitz {lp ln x y : Rat} (hlam : 0 ≤ lp + ln) :
    (ratSoftAsym lp ln x - ratSoftAsym lp ln y).abs ≤ (x - y).abs := by
  have hneg : -lp ≤ ln := by
    have h := r_ar (c := -lp) hlam
    rwa [Rat.zero_add, Rat.add_comm lp ln, Rat.add_assoc, Rat.add_neg_cancel, Rat.add_zero] at h
  have hmono : ∀ {a b : Rat}, a ≤ b → ratSoftAsym lp ln a ≤ ratSoftAsym lp ln b := by
    intro a b hab; unfold ratSoftAsym
    by_cases hb1 : lp < b
    · have hb0 : 0 ≤ b - lp := r_sub_nonneg (Rat.le_of_lt hb1)
      simp only [hb1, ↓reduceIte]
      by_cases ha1 : lp < a
      · simp only [ha1, ↓reduceIte]; exact r_sub_le hab Rat.le_refl
      · by_cases ha2 : a < -ln
        · simp only [ha1, ha2, ↓reduceIte]
          have ha0 : a + ln ≤ 0 := by
            have h := r_ar (c := ln) (Rat.le_of_lt ha2); rwa [Rat.neg_add_cancel] at h
          exact r_tr ha0 hb0
        · simp only [ha1, ha2, ↓reduceIte]; exact hb0
    · have ha1 : ¬(lp < a) := Rat.not_lt.mpr (r_tr hab (Rat.not_lt.mp hb1))
      by_cases hb2 : b < -ln
      · have ha2 : a < -ln := rat_lt_of_le_of_lt hab hb2
        simp only [hb1, hb2, ha1, ha2, ↓reduceIte]; exact r_ar hab
      · simp only [hb1, hb2, ha1, ↓reduceIte]
        by_cases ha2 : a < -ln
        · simp only [ha2, ↓reduceIte]
          have h := r_ar (c := ln) (Rat.le_of_lt ha2); rwa [Rat.neg_add_cancel] at h
        · simp only [ha2, ↓reduceIte]; exact Rat.le_refl
  have hsub : ∀ {a b : Rat}, a ≤ b → ratSoftAsym lp ln b - ratSoftAsym lp ln a ≤ b - a := by
    intro a b hab
    have hres : ratSoftAsym lp ln b - b ≤ ratSoftAsym lp ln a - a := by
      have hge : ∀ z : Rat, -lp ≤ ratSoftAsym lp ln z - z := fun z => by
        unfold ratSoftAsym
        by_cases h1 : lp < z
        · simp only [h1, ↓reduceIte]
          rw [Rat.sub_eq_add_neg, Rat.sub_eq_add_neg, Rat.add_comm z (-lp), Rat.add_assoc,
            Rat.add_neg_cancel, Rat.add_zero]
          exact Rat.le_refl
        · by_cases h2 : z < -ln
          · simp only [h1, h2, ↓reduceIte]
            rw [Rat.sub_eq_add_neg, Rat.add_comm z ln, Rat.add_assoc, Rat.add_neg_cancel,
              Rat.add_zero]
            exact hneg
          · simp only [h1, h2, ↓reduceIte, Rat.sub_eq_add_neg, Rat.zero_add]
            exact Rat.neg_le_neg (Rat.not_lt.mp h1)
      have hle : ∀ z : Rat, ¬(lp < z) → ratSoftAsym lp ln z - z ≤ ln := fun z h1 => by
        unfold ratSoftAsym
        by_cases h2 : z < -ln
        · simp only [h1, h2, ↓reduceIte]
          rw [Rat.sub_eq_add_neg, Rat.add_comm z ln, Rat.add_assoc,
            Rat.add_neg_cancel, Rat.add_zero]
          exact Rat.le_refl
        · simp only [h1, h2, ↓reduceIte, Rat.sub_eq_add_neg, Rat.zero_add]
          have h := Rat.neg_le_neg (Rat.not_lt.mp h2); rwa [Rat.neg_neg] at h
      by_cases hb1 : lp < b
      · have hgb : ratSoftAsym lp ln b - b = -lp := by
          unfold ratSoftAsym; simp only [hb1, ↓reduceIte]
          rw [Rat.sub_eq_add_neg, Rat.sub_eq_add_neg, Rat.add_comm b (-lp), Rat.add_assoc,
            Rat.add_neg_cancel, Rat.add_zero]
        rw [hgb]; exact hge a
      · have ha1 : ¬(lp < a) := Rat.not_lt.mpr (r_tr hab (Rat.not_lt.mp hb1))
        by_cases ha2 : a < -ln
        · have hga : ratSoftAsym lp ln a - a = ln := by
            unfold ratSoftAsym; simp only [ha1, ha2, ↓reduceIte]
            rw [Rat.sub_eq_add_neg, Rat.add_comm a ln, Rat.add_assoc, Rat.add_neg_cancel,
              Rat.add_zero]
          rw [hga]; exact hle b hb1
        · have hb2 : ¬(b < -ln) := Rat.not_lt.mpr (r_tr (Rat.not_lt.mp ha2) hab)
          unfold ratSoftAsym; simp only [hb1, hb2, ha1, ha2, ↓reduceIte, Rat.sub_eq_add_neg,
            Rat.zero_add]
          exact Rat.neg_le_neg hab
    have hadd := r_ar (c := b - ratSoftAsym lp ln a) hres
    have hL : ratSoftAsym lp ln b - b + (b - ratSoftAsym lp ln a) =
        ratSoftAsym lp ln b - ratSoftAsym lp ln a := by
      simp only [Rat.sub_eq_add_neg]
      rw [show ratSoftAsym lp ln b + -b + (b + -ratSoftAsym lp ln a) =
        ratSoftAsym lp ln b + -ratSoftAsym lp ln a + (-b + b) by ac_rfl,
        Rat.neg_add_cancel, Rat.add_zero]
    have hR : ratSoftAsym lp ln a - a + (b - ratSoftAsym lp ln a) = b - a := by
      simp only [Rat.sub_eq_add_neg]
      rw [show ratSoftAsym lp ln a + -a + (b + -ratSoftAsym lp ln a) =
        b + -a + (ratSoftAsym lp ln a + -ratSoftAsym lp ln a) by ac_rfl,
        Rat.add_neg_cancel, Rat.add_zero]
    rwa [hL, hR] at hadd
  rcases Rat.le_total (a := y) (b := x) with hyx | hxy
  · rw [r_abs_of_nonneg (r_sub_nonneg (hmono hyx)), r_abs_of_nonneg (r_sub_nonneg hyx)]
    exact hsub hyx
  · rw [r_abs_sub_comm, r_abs_sub_comm x y,
      r_abs_of_nonneg (r_sub_nonneg (hmono hxy)), r_abs_of_nonneg (r_sub_nonneg hxy)]
    exact hsub hxy

private theorem ratSoftAsym_abs_le {lp ln x : Rat} (hlp : 0 ≤ lp) (hln : 0 ≤ ln) :
    (ratSoftAsym lp ln x).abs ≤ x.abs := by
  unfold ratSoftAsym
  by_cases h1 : lp < x
  · simp only [h1, ↓reduceIte]
    have hxnn : 0 ≤ x := r_tr hlp (Rat.le_of_lt h1)
    rw [r_abs_of_nonneg (r_sub_nonneg (Rat.le_of_lt h1)), r_abs_of_nonneg hxnn]
    exact r_sub_le_self hlp
  · by_cases h2 : x < -ln
    · simp only [h1, h2, ↓reduceIte]
      have hne : -ln ≤ 0 := by have h := Rat.neg_le_neg hln; rwa [Rat.neg_zero] at h
      have hxneg : ¬(0 ≤ x) := Rat.not_le.mpr (rat_lt_of_lt_of_le h2 hne)
      have hxln : ¬(0 ≤ x + ln) := Rat.not_le.mpr (by
        have h := Rat.add_lt_add_right (c := ln).mpr h2; rwa [Rat.neg_add_cancel] at h)
      rw [rat_abs_eq (x + ln), ite_eq_right hxln, rat_abs_eq x, ite_eq_right hxneg, Rat.neg_add,
        ← Rat.sub_eq_add_neg]
      exact r_sub_le_self hln
    · simp only [h1, h2, ↓reduceIte, r_abs_zero]; exact rat_abs_nonneg x

private theorem rat_abs_div_of_pos {z c : Rat} (hc : 0 < c) : (z / c).abs = z.abs / c := by
  have hm := rat_abs_mul (z / c) c
  rw [r_abs_of_nonneg (Rat.le_of_lt hc), r_div_mul_cancel (Rat.ne_of_gt hc)] at hm
  have h2 := congrArg (· / c) hm
  rw [r_mul_div_cancel (Rat.ne_of_gt hc)] at h2
  exact h2.symm

private theorem rn_soft_div_err {numW curvW xuncW : BitVec 64} {sC : Rat}
    (hnumF : f64IsFinite numW = true) (hcurvF : f64IsFinite curvW = true)
    (hcurvPos : 0 < f64ValRat curvW) (hxuncF : f64IsFinite xuncW = true)
    (hqEq : xuncW = f64Div numW curvW)
    (hnumErr : (f64ValRat numW - sC).abs ≤ u64 * sC.abs) :
    (f64ValRat xuncW - sC / f64ValRat curvW).abs ≤
      (2 + u64) * u64 * sC.abs / f64ValRat curvW + eta64 := by
  have hcNe : f64ValRat curvW ≠ 0 := Rat.ne_of_gt hcurvPos
  have hdivMix := fdiv_mixedRnErr hnumF hcurvF hcNe (hqEq ▸ hxuncF)
  unfold MixedRnErr at hdivMix; rw [← hqEq, rat_abs_div_of_pos hcurvPos] at hdivMix
  have hnumAbs : (f64ValRat numW).abs ≤ (1 + u64) * sC.abs := by
    have ht := r_abs_le_of_sub_le hnumErr
    rwa [show u64 * sC.abs + sC.abs = (1 + u64) * sC.abs by
      rw [Rat.add_mul, Rat.one_mul, Rat.add_comm]] at ht
  have hd1 := r_ml (rat_div_le_div_of_nonneg_right hnumAbs hcurvPos) r_u64_nn
  have hd2 := rat_div_le_div_of_nonneg_right hnumErr hcurvPos
  have htri := r_abs_sub_le_tri (r_tr hdivMix (r_ar hd1))
    (by rwa [r_div_sub_div, rat_abs_div_of_pos hcurvPos])
  have heq : u64 * ((1 + u64) * sC.abs / f64ValRat curvW) + eta64 +
      u64 * sC.abs / f64ValRat curvW =
      (2 + u64) * u64 * sC.abs / f64ValRat curvW + eta64 := by
    have hmul : u64 * ((1 + u64) * sC.abs / f64ValRat curvW) =
        u64 * ((1 + u64) * sC.abs) / f64ValRat curvW := by
      rw [Rat.div_def, Rat.div_def]; ac_rfl
    rw [show u64 * ((1 + u64) * sC.abs / f64ValRat curvW) + eta64 +
        u64 * sC.abs / f64ValRat curvW =
      (u64 * ((1 + u64) * sC.abs / f64ValRat curvW) + u64 * sC.abs / f64ValRat curvW) + eta64 by
        ac_rfl,
      hmul, r_div_add_div,
      show u64 * ((1 + u64) * sC.abs) + u64 * sC.abs = (2 + u64) * u64 * sC.abs by
        rw [← r_nat_add 1 1 2 rfl, Rat.add_assoc, Rat.add_mul (1 : Rat) (1 + u64) u64,
          Rat.one_mul, Rat.add_mul u64 ((1 + u64) * u64) sC.abs]; ac_rfl]
  rwa [heq] at htri

/-- Scalar proximal rounding error bound for leaf CCD (`xunc` from soft-threshold + div, then
clamped to `[lo, hi]`). -/
public theorem leaf_scalar_prox_err
    {gW curvW lpW lnW loW hiW xuncW bnewW : BitVec 64} {gEx dEx δc δa : Rat}
    (hgF : f64IsFinite gW = true) (hcurvF : f64IsFinite curvW = true)
    (hlpF : f64IsFinite lpW = true) (hlnF : f64IsFinite lnW = true)
    (_hloF : f64IsFinite loW = true) (_hhiF : f64IsFinite hiW = true)
    (hlpNN : 0 ≤ f64ValRat lpW) (hlnNN : 0 ≤ f64ValRat lnW)
    (hbox : f64ValRat loW ≤ f64ValRat hiW)
    (hcurvPos : 0 < f64ValRat curvW) (hdPos : 0 < dEx)
    (hδc : (f64ValRat gW - gEx).abs ≤ δc) (hδa : (f64ValRat curvW - dEx).abs ≤ δa)
    (hxuncF : f64IsFinite xuncW = true)
    (hxuncSpec :
      (f64ValRat lpW < f64ValRat gW →
        f64IsFinite (f64Sub gW lpW) = true ∧ xuncW = f64Div (f64Sub gW lpW) curvW) ∧
      (¬(f64ValRat lpW < f64ValRat gW) → f64ValRat gW < -f64ValRat lnW →
        f64IsFinite (f64Add gW lnW) = true ∧ xuncW = f64Div (f64Add gW lnW) curvW) ∧
      (¬(f64ValRat lpW < f64ValRat gW) → ¬(f64ValRat gW < -f64ValRat lnW) →
        f64ValRat xuncW = 0))
    (hbnewEq : f64ValRat bnewW = ratClamp (f64ValRat loW) (f64ValRat hiW) (f64ValRat xuncW)) :
    let sC := ratSoftAsym (f64ValRat lpW) (f64ValRat lnW) (f64ValRat gW)
    let sEx := ratSoftAsym (f64ValRat lpW) (f64ValRat lnW) gEx
    (f64ValRat loW ≤ f64ValRat bnewW ∧ f64ValRat bnewW ≤ f64ValRat hiW) ∧
    (f64ValRat bnewW - ratClamp (f64ValRat loW) (f64ValRat hiW) (sEx / dEx)).abs ≤
      ((2 + u64) * u64 * sC.abs + δc) / f64ValRat curvW +
        sEx.abs * δa / (f64ValRat curvW * dEx) + eta64 := by
  intro sC sEx
  refine ⟨hbnewEq ▸ ratClamp_mem hbox, ?_⟩
  rw [hbnewEq]
  have hcl := ratClamp_nonexpansive (x := f64ValRat xuncW) (y := sEx / dEx) hbox
  have hcNe : f64ValRat curvW ≠ 0 := Rat.ne_of_gt hcurvPos
  have hxDiv : (f64ValRat xuncW - sC / f64ValRat curvW).abs ≤
      (2 + u64) * u64 * sC.abs / f64ValRat curvW + eta64 := by
    by_cases h1 : f64ValRat lpW < f64ValRat gW
    · have ⟨hnumF, hqEq⟩ := hxuncSpec.1 h1
      have hsCEq : sC = f64ValRat gW - f64ValRat lpW := by unfold sC ratSoftAsym; simp [h1]
      exact rn_soft_div_err hnumF hcurvF hcurvPos hxuncF hqEq
        (hsCEq ▸ fsub_exact_subnormal_relErr hgF hlpF hnumF)
    · by_cases h2 : f64ValRat gW < -f64ValRat lnW
      · have ⟨hnumF, hqEq⟩ := hxuncSpec.2.1 h1 h2
        have hsCEq : sC = f64ValRat gW + f64ValRat lnW := by unfold sC ratSoftAsym; simp [h1, h2]
        exact rn_soft_div_err hnumF hcurvF hcurvPos hxuncF hqEq
          (hsCEq ▸ fadd_exact_subnormal_relErr hgF hlnF hnumF)
      · have hx0 := hxuncSpec.2.2 h1 h2
        have hs0 : sC = 0 := by unfold sC ratSoftAsym; simp [h1, h2]
        rw [hx0, hs0, r_zero_div, Rat.sub_self, r_abs_zero, Rat.mul_zero, r_zero_div, Rat.zero_add]
        exact r_eta_nn
  have hlip := ratSoftAsym_lipschitz (lp := f64ValRat lpW) (ln := f64ValRat lnW)
    (x := f64ValRat gW) (y := gEx) (r_an hlpNN hlnNN)
  have hdiv3 : (sC / f64ValRat curvW - sEx / f64ValRat curvW).abs ≤ δc / f64ValRat curvW := by
    rw [r_div_sub_div, rat_abs_div_of_pos hcurvPos]
    exact rat_div_le_div_of_nonneg_right (r_tr hlip hδc) hcurvPos
  have hdiv4 : (sEx / f64ValRat curvW - sEx / dEx).abs ≤
      sEx.abs * δa / (f64ValRat curvW * dEx) := by
    have hpp := rat_mul_pos hcurvPos hdPos
    rw [r_div_sub_div_same_num hcNe (Rat.ne_of_gt hdPos), rat_abs_div_of_pos hpp, rat_abs_mul,
      r_abs_sub_comm dEx (f64ValRat curvW)]
    exact rat_div_le_div_of_nonneg_right (r_ml hδa (rat_abs_nonneg _)) hpp
  have htri := r_abs_sub_le_tri hxDiv (r_abs_sub_le_tri hdiv3 hdiv4)
  refine r_tr hcl (r_tr htri ?_)
  rw [show (2 + u64) * u64 * sC.abs / f64ValRat curvW + eta64 +
      (δc / f64ValRat curvW + sEx.abs * δa / (f64ValRat curvW * dEx)) =
      ((2 + u64) * u64 * sC.abs / f64ValRat curvW + δc / f64ValRat curvW) +
      sEx.abs * δa / (f64ValRat curvW * dEx) + eta64 by ac_rfl,
    r_div_add_div]
  exact Rat.le_refl

private theorem leaf_ccd_prox_err_of_curv_lo {n p : Nat} {B : BwenProblem n p}
    (R : BwenBoxRegime B) {β : RVec p} (j : Fin p) {gW curvW bnewW : BitVec 64}
    {cLo cHi : Rat} (hcLoPos : 0 < cLo) (hcHiPos : 0 < cHi)
    (hcurvPos : 0 < f64ValRat curvW) (hcurvLo : cLo ≤ f64ValRat curvW)
    (hcurvExLo : cHi ≤ B.curv j)
    (hgAbsLe : (f64ValRat gW).abs ≤ R.M_g + l0LeafDeltaC R)
    (hgExAbs : (B.colSq j * β j + B.corr β j).abs ≤ R.M_g)
    (hδcNN : 0 ≤ l0LeafDeltaC R)
    (h2 : (f64ValRat bnewW - B.coordTarget β j).abs ≤
      ((2 + u64) * u64 * (ratSoftAsym (B.lamPos j) (B.lamNeg j) (f64ValRat gW)).abs +
        l0LeafDeltaC R) / f64ValRat curvW +
      (ratSoftAsym (B.lamPos j) (B.lamNeg j) (B.colSq j * β j + B.corr β j)).abs * R.δ_a /
        (f64ValRat curvW * B.curv j) + eta64) :
    (f64ValRat bnewW - B.coordTarget β j).abs ≤
      ((2 + u64) * u64 * (R.M_g + l0LeafDeltaC R) + l0LeafDeltaC R) / cLo +
      (R.M_g * R.δ_a) / (cLo * cHi) + eta64 := by
  have hsCLe : (ratSoftAsym (B.lamPos j) (B.lamNeg j) (f64ValRat gW)).abs ≤
      R.M_g + l0LeafDeltaC R :=
    r_tr (ratSoftAsym_abs_le (R.hlamNN j).1 (R.hlamNN j).2) hgAbsLe
  have hsExLe : (ratSoftAsym (B.lamPos j) (B.lamNeg j) (B.colSq j * β j + B.corr β j)).abs ≤
      R.M_g :=
    r_tr (ratSoftAsym_abs_le (R.hlamNN j).1 (R.hlamNN j).2) hgExAbs
  have h2uNN : 0 ≤ (2 + u64) * u64 := r_mn (r_an (by decide) r_u64_nn) r_u64_nn
  have hinvC := rat_one_div_le_one_div hcLoPos hcurvLo
  have hnum1 : (2 + u64) * u64 * (ratSoftAsym (B.lamPos j) (B.lamNeg j) (f64ValRat gW)).abs +
      l0LeafDeltaC R ≤ (2 + u64) * u64 * (R.M_g + l0LeafDeltaC R) + l0LeafDeltaC R :=
    r_ar (r_ml hsCLe h2uNN)
  have ht1 : ((2 + u64) * u64 * (ratSoftAsym (B.lamPos j) (B.lamNeg j) (f64ValRat gW)).abs +
      l0LeafDeltaC R) / f64ValRat curvW ≤
      ((2 + u64) * u64 * (R.M_g + l0LeafDeltaC R) + l0LeafDeltaC R) / cLo := by
    have hnn := r_an (r_mn h2uNN
      (rat_abs_nonneg (ratSoftAsym (B.lamPos j) (B.lamNeg j) (f64ValRat gW)))) hδcNN
    have hm := rat_mul_le_mul hnn (rat_div_nonneg (by decide) hcurvPos) hnum1 hinvC
    rwa [← r_div_eq_mul_one_div, ← r_div_eq_mul_one_div] at hm
  have hdenProd : cLo * cHi ≤ f64ValRat curvW * B.curv j :=
    rat_mul_le_mul (Rat.le_of_lt hcLoPos) (Rat.le_of_lt hcHiPos) hcurvLo hcurvExLo
  have hinvCD := rat_one_div_le_one_div (rat_mul_pos hcLoPos hcHiPos) hdenProd
  have hnum2 := r_mr hsExLe R.δ_a_nonneg
  have ht2 : (ratSoftAsym (B.lamPos j) (B.lamNeg j) (B.colSq j * β j + B.corr β j)).abs * R.δ_a /
      (f64ValRat curvW * B.curv j) ≤ R.M_g * R.δ_a / (cLo * cHi) := by
    have hm := rat_mul_le_mul (r_mn (rat_abs_nonneg _) R.δ_a_nonneg)
      (rat_div_nonneg (by decide) (rat_mul_pos hcurvPos (B.curv_pos j))) hnum2 hinvCD
    rwa [← r_div_eq_mul_one_div, ← r_div_eq_mul_one_div] at hm
  exact r_tr h2 (r_ar (r_add_le ht1 ht2))

/-- Discharge `curv`, `g`, `xunc`, `bnew`, and `diff` for a `fixed1` coordinate in
`bwen_l0_vsolv_leaf_ccd`. -/
public theorem leaf_ccd_coord_curv_g_prox {n p : Nat} {B : BwenProblem n p} (R : BwenBoxRegime B)
    (hpM : p ≤ l0VsolvMaxP)
    {β : RVec p} {rVec : RVec n} (j : Fin p)
    (hβBox : B.BoxFeas β)
    (hrDrift : ∀ i : Fin n, (rVec i - B.res β i).abs ≤ l0LeafDriftBound R j.val)
    {x2W xrW rhoW boldW lpW lnW loW hiW curvW x2bW gW : BitVec 64}
    (hx2F : f64IsFinite x2W = true) (hx2NN : 0 ≤ f64ValRat x2W)
    (hx2Err : (f64ValRat x2W - B.colSq j).abs ≤
      2 * (n : Rat) * u64 * finSum (fun i => (B.X i j * B.X i j).abs) + 2 * (n : Rat) * eta64)
    (hxrF : f64IsFinite xrW = true)
    (hxrErr : (f64ValRat xrW - dot (B.col j) rVec).abs ≤
      2 * (n : Rat) * u64 * finSum (fun i => (B.X i j * rVec i).abs) + 2 * (n : Rat) * eta64)
    (hrhoF : f64IsFinite rhoW = true) (hrhoV : f64ValRat rhoW = B.rho j)
    (hboldF : f64IsFinite boldW = true) (hboldV : f64ValRat boldW = β j)
    (hlpF : f64IsFinite lpW = true) (hlpV : f64ValRat lpW = B.lamPos j)
    (hlnF : f64IsFinite lnW = true) (hlnV : f64ValRat lnW = B.lamNeg j)
    (hloF : f64IsFinite loW = true) (hloV : f64ValRat loW = B.lo j)
    (hhiF : f64IsFinite hiW = true) (hhiV : f64ValRat hiW = B.hi j)
    (hcurvRel : floatResultRel .d (UnpackedFloat.add .binary64
      (unpackFloat .d x2W) (unpackFloat .d rhoW)) curvW)
    (hx2bRel : floatResultRel .d (UnpackedFloat.mul .binary64
      (unpackFloat .d x2W) (unpackFloat .d boldW)) x2bW)
    (hgRel : floatResultRel .d (UnpackedFloat.add .binary64
      (unpackFloat .d xrW) (unpackFloat .d x2bW)) gW) :
    (f64IsFinite curvW = true ∧ R.cMin / 4 ≤ f64ValRat curvW ∧ 0 < f64ValRat curvW ∧
      (f64ValRat curvW - B.curv j).abs ≤ R.δ_a) ∧
    (f64IsFinite x2bW = true ∧ f64IsFinite gW = true ∧
      (f64ValRat gW - (B.colSq j * β j + B.corr β j)).abs ≤ l0LeafDeltaC R) ∧
    (∀ (xuncW bnewW diffW : BitVec 64),
      (f64ValRat lpW < f64ValRat gW →
        ∃ numW, floatResultRel .d (UnpackedFloat.sub .binary64
            (unpackFloat .d gW) (unpackFloat .d lpW)) numW ∧
          floatResultRel .d (UnpackedFloat.div .binary64
            (unpackFloat .d numW) (unpackFloat .d curvW)) xuncW) →
      (¬(f64ValRat lpW < f64ValRat gW) → f64ValRat gW < -f64ValRat lnW →
        ∃ numW, floatResultRel .d (UnpackedFloat.add .binary64
            (unpackFloat .d gW) (unpackFloat .d lnW)) numW ∧
          floatResultRel .d (UnpackedFloat.div .binary64
            (unpackFloat .d numW) (unpackFloat .d curvW)) xuncW) →
      (¬(f64ValRat lpW < f64ValRat gW) → ¬(f64ValRat gW < -f64ValRat lnW) →
        xuncW = 0#64) →
      (let b1 := if fcmpLeaf .lt .d xuncW loW then loW else xuncW
       bnewW = if fcmpLeaf .gt .d b1 hiW then hiW else b1) →
      floatResultRel .d (UnpackedFloat.sub .binary64
        (unpackFloat .d bnewW) (unpackFloat .d boldW)) diffW →
      f64IsFinite xuncW = true ∧ f64IsFinite bnewW = true ∧
      B.lo j ≤ f64ValRat bnewW ∧ f64ValRat bnewW ≤ B.hi j ∧
      (f64ValRat bnewW - B.coordTarget β j).abs ≤ l0LeafEpsCoordCMin R ∧
      (0 < R.ρMin → R.cMin = R.ρMin →
        (f64ValRat bnewW - B.coordTarget β j).abs ≤ l0LeafEpsCoord R) ∧
      f64IsFinite diffW = true ∧
      (f64ValRat diffW = 0 ↔ f64ValRat bnewW = β j)) := by
  have hBds := l0_regime_pow2_bounds R hpM
  have ⟨_, _, _, _, hnMX2_420, hcmax421, hδcol389, hMg634, _, _, hMgdc635⟩ := hBds
  have hcMin200 : pow2Z (-200) ≤ R.cMin := R.hNoOverflow.2.2.2.2.2.1
  -- 1. Column norm & `curvW`
  have hcolLe : B.colSq j ≤ (n : Rat) * ratSq R.M_X := by
    unfold BwenProblem.colSq normSq BwenProblem.col
    rw [← finSum_const (n := n)]
    refine finSum_le fun i => rat_sq_le_sq_of_abs_le ?_
    rw [r_abs_of_nonneg R.hMX]; exact R.hX i j
  have hcolAbsEq : finSum (fun i : Fin n => (B.X i j * B.X i j).abs) = B.colSq j := by
    unfold BwenProblem.colSq normSq BwenProblem.col
    refine finSum_congr fun i => ?_
    exact r_abs_of_nonneg (ratSq_nonneg (B.X i j))
  have hx2δcol : (f64ValRat x2W - B.colSq j).abs ≤ R.δ_col := by
    rw [hcolAbsEq] at hx2Err; unfold BwenBoxRegime.δ_col
    have hm := r_ml hcolLe
      (r_mn (r_mn (by decide : (0 : Rat) ≤ 2) (Rat.natCast_nonneg (a := n))) r_u64_nn)
    rw [show 2 * (n : Rat) * u64 * ((n : Rat) * ratSq R.M_X) =
      2 * (n : Rat) * (n : Rat) * u64 * ratSq R.M_X by ac_rfl] at hm
    exact r_tr hx2Err (r_ar hm)
  have hcurvLe : B.curv j ≤ R.c_max := by
    unfold BwenProblem.curv BwenBoxRegime.c_max; exact r_add_le hcolLe (R.hrhoHi j)
  have hcurvSumNN : 0 ≤ f64ValRat x2W + f64ValRat rhoW := r_an hx2NN (hrhoV ▸ B.hrho j)
  have hcurvSumLe : f64ValRat x2W + f64ValRat rhoW ≤ R.c_max + R.δ_col := by
    have hx2Up : f64ValRat x2W ≤ B.colSq j + R.δ_col := by
      have h := r_ar (c := B.colSq j) (rat_abs_le_iff.mp hx2δcol).2
      rwa [Rat.sub_add_cancel, Rat.add_comm] at h
    rw [hrhoV]; unfold BwenProblem.curv at hcurvLe
    have h1 := r_ar (c := B.rho j) hx2Up
    rw [show B.colSq j + R.δ_col + B.rho j = B.colSq j + B.rho j + R.δ_col by ac_rfl] at h1
    exact r_tr h1 (r_ar hcurvLe)
  have ⟨hcurvNN, hcurvNO⟩ := fadd_nearestOrOverflow hx2F hrhoF
  have hcurvEq : curvW = f64Add x2W rhoW := floatResultRel_eq_pack_of_res_not_nan hcurvRel hcurvNN
  have hcurvF : f64IsFinite curvW = true := by
    rw [hcurvEq]; refine f64IsFinite_of_nearestOrOverflow_lt hcurvNO ?_
    rw [r_abs_of_nonneg hcurvSumNN]
    exact pow2Z_le_lt_maxFinP (r_tr hcurvSumLe
      (pow2Z_sum_le hcmax421 hδcol389 (k := 421) (c := 422) (by decide) (by decide) (by decide)))
      (by decide)
  have hcurvRelErr := fadd_exact_subnormal_relErr hx2F hrhoF (hcurvEq ▸ hcurvF)
  rw [← hcurvEq, r_abs_of_nonneg hcurvSumNN] at hcurvRelErr
  have hcurvLo : R.cMin / 4 ≤ f64ValRat curvW := by
    have hsumGe : R.cMin / 2 ≤ f64ValRat x2W + f64ValRat rhoW := by
      have hcurvJ := R.hcurvLo j; have hδHalf := R.hNoOverflow.2.2.2.2.2.2
      unfold BwenProblem.curv at hcurvJ; unfold BwenBoxRegime.δ_col at hx2δcol
      have hlo : B.colSq j - (2 * (n : Rat) * (n : Rat) * u64 * ratSq R.M_X + 2 * (n : Rat) * eta64)
          ≤ f64ValRat x2W := by
        have h := r_ar (c := B.colSq j) (rat_abs_le_iff.mp hx2δcol).1
        rwa [Rat.sub_add_cancel, Rat.add_comm, ← Rat.sub_eq_add_neg] at h
      have hhalf : R.cMin / 2 = R.cMin - R.cMin / 2 := by
        have h2 : R.cMin / 2 + R.cMin / 2 = R.cMin := by
          rw [r_div_add_div, ← r_two_mul, Rat.mul_comm 2 R.cMin, r_mul_div_cancel (by decide)]
        have h3 := congrArg (· - R.cMin / 2) h2; rwa [Rat.add_sub_cancel] at h3
      rw [hhalf, hrhoV]
      have h1 := r_sub_le hcurvJ hδHalf
      have h2 := r_ar (c := B.rho j) hlo
      rw [show B.colSq j -
          (2 * (n : Rat) * (n : Rat) * u64 * ratSq R.M_X + 2 * (n : Rat) * eta64) + B.rho j =
        B.colSq j + B.rho j -
          (2 * (n : Rat) * (n : Rat) * u64 * ratSq R.M_X + 2 * (n : Rat) * eta64) by
          simp only [Rat.sub_eq_add_neg]; ac_rfl] at h2
      exact r_tr h1 h2
    have h1 := r_half_le_of_rel_err (rat_div_nonneg (Rat.le_of_lt R.hcMinPos) (by decide))
      hsumGe hcurvRelErr
    have heq : (1 / 2 : Rat) * (R.cMin / 2) = R.cMin / 4 := by
      rw [Rat.div_def, Rat.div_def, Rat.div_def, Rat.one_mul,
        show (2 : Rat)⁻¹ * (R.cMin * (2 : Rat)⁻¹) = R.cMin * ((2 : Rat)⁻¹ * (2 : Rat)⁻¹) by ac_rfl,
        ← Rat.inv_mul_rev, r_nat_mul 2 2 4 rfl]
    rwa [heq] at h1
  have hcurvLoRho : 0 < R.ρMin → R.cMin = R.ρMin → R.ρMin / 2 ≤ f64ValRat curvW := by
    intro hρPos _
    have hsumGe : R.ρMin ≤ f64ValRat x2W + f64ValRat rhoW :=
      r_tr (hrhoV ▸ R.hrhoLo j) (r_le_add_l hx2NN)
    have h1 := r_half_le_of_rel_err (Rat.le_of_lt hρPos) hsumGe hcurvRelErr
    rwa [Rat.mul_comm (1 / 2 : Rat), ← r_div_eq_mul_one_div] at h1
  have hcurvPos : 0 < f64ValRat curvW :=
    rat_lt_of_lt_of_le (rat_div_pos R.hcMinPos (by decide)) hcurvLo
  have hcurvErr : (f64ValRat curvW - B.curv j).abs ≤ R.δ_a := by
    have h2 : (f64ValRat x2W + f64ValRat rhoW - B.curv j).abs ≤ R.δ_col := by
      rw [show f64ValRat x2W + f64ValRat rhoW - B.curv j = f64ValRat x2W - B.colSq j by
        rw [hrhoV]; unfold BwenProblem.curv
        simp only [Rat.sub_eq_add_neg, Rat.neg_add]
        rw [show f64ValRat x2W + B.rho j + (-B.colSq j + -B.rho j) =
          f64ValRat x2W + -B.colSq j + (B.rho j + -B.rho j) by ac_rfl,
          Rat.add_neg_cancel, Rat.add_zero]]
      exact hx2δcol
    have htri := r_abs_sub_le_tri (r_tr hcurvRelErr (r_ml hcurvSumLe r_u64_nn)) h2
    unfold BwenBoxRegime.δ_a
    rwa [show u64 * (R.c_max + R.δ_col) + R.δ_col = (1 + u64) * R.δ_col + u64 * R.c_max by
      rw [Rat.mul_add, Rat.add_mul, Rat.one_mul]; ac_rfl] at htri
  -- 2. `x2bW = x2W * boldW` and `gW = xrW + x2bW`
  have hδjLe : l0LeafDriftBound R j.val ≤ l0LeafDeltaRMax R :=
    l0LeafDriftBound_le_max R hpM (Nat.le_of_lt j.isLt)
  have hrHat : ∀ i : Fin n, (rVec i).abs ≤ l0LeafMrHat R := fun i => by
    unfold l0LeafMrHat
    rw [Rat.add_comm]
    exact r_tr (r_abs_le_of_sub_le (hrDrift i))
      (r_add_le hδjLe (regime_res_abs_le_Mr R hβBox i).2)
  have hxrAbsSum : finSum (fun i : Fin n => (B.X i j * rVec i).abs) ≤
      (n : Rat) * R.M_X * l0LeafMrHat R := by
    rw [Rat.mul_assoc (n : Rat) R.M_X (l0LeafMrHat R), ← finSum_const (n := n)]
    refine finSum_le fun i => ?_
    rw [rat_abs_mul]
    exact rat_mul_le_mul (rat_abs_nonneg _) (rat_abs_nonneg _) (R.hX i j) (hrHat i)
  have hxrDotErr : (f64ValRat xrW - dot (B.col j) rVec).abs ≤ l0LeafDeltaDot R := by
    unfold l0LeafDeltaDot
    have hm := r_ml hxrAbsSum
      (r_mn (r_mn (by decide : (0 : Rat) ≤ 2) (Rat.natCast_nonneg (a := n))) r_u64_nn)
    rw [show 2 * (n : Rat) * u64 * ((n : Rat) * R.M_X * l0LeafMrHat R) =
      2 * (n : Rat) * (n : Rat) * u64 * R.M_X * l0LeafMrHat R by ac_rfl] at hm
    exact r_tr hxrErr (r_ar hm)
  have hxrDriftErr : (dot (B.col j) rVec - B.corr β j).abs ≤ l0LeafDeltaDrift R := by
    unfold BwenProblem.corr dot BwenProblem.col l0LeafDeltaDrift
    have heq : finSum (fun i => B.X i j * rVec i) - finSum (fun i => B.X i j * B.res β i) =
        finSum (fun i => B.X i j * (rVec i - B.res β i)) := by
      rw [← finSum_sub]; exact finSum_congr fun i => (r_mul_sub _ _ _).symm
    rw [heq]
    refine r_tr (finSum_abs_le_l1 _) ?_
    rw [Rat.mul_assoc (n : Rat) R.M_X (l0LeafDeltaRMax R), ← finSum_const (n := n)]
    refine finSum_le fun i => ?_
    rw [rat_abs_mul]
    exact rat_mul_le_mul (rat_abs_nonneg _) (rat_abs_nonneg _) (R.hX i j)
      (r_tr (hrDrift i) hδjLe)
  have hβjAbs : (β j).abs ≤ R.M_β := R.boxFeas_abs_le hβBox j
  have hx2Le : f64ValRat x2W ≤ (n : Rat) * ratSq R.M_X + R.δ_col := by
    have h := r_ar (c := B.colSq j) (rat_abs_le_iff.mp hx2δcol).2
    rw [Rat.sub_add_cancel, Rat.add_comm] at h
    exact r_tr h (r_ar hcolLe)
  have hx2bProdAbs : (f64ValRat x2W * f64ValRat boldW).abs ≤
      ((n : Rat) * ratSq R.M_X + R.δ_col) * R.M_β := by
    rw [rat_abs_mul, hboldV, r_abs_of_nonneg hx2NN]
    exact rat_mul_le_mul hx2NN (rat_abs_nonneg _) hx2Le hβjAbs
  have ⟨hx2bNN, hx2bNO⟩ := fmul_nearestOrOverflow hx2F hboldF
  have hx2bEq : x2bW = f64Mul x2W boldW := floatResultRel_eq_pack_of_res_not_nan hx2bRel hx2bNN
  have hx2bF : f64IsFinite x2bW = true := by
    rw [hx2bEq]; refine f64IsFinite_of_nearestOrOverflow_lt hx2bNO ?_
    have h1 := pow2Z_sum_le hnMX2_420 hδcol389 (k := 420) (c := 421)
      (by decide) (by decide) (by decide)
    have hnn : 0 ≤ (n : Rat) * ratSq R.M_X + R.δ_col :=
      r_an (r_mn Rat.natCast_nonneg (ratSq_nonneg R.M_X)) R.δ_col_nonneg
    have h2 := pow2Z_mul_le hnn R.hMβ h1 R.hNoOverflow.2.2.1 (c := 621) (by decide)
    exact pow2Z_le_lt_maxFinP (r_tr hx2bProdAbs h2) (by decide)
  have hx2bMix := fmul_mixedRnErr hx2F hboldF (hx2bEq ▸ hx2bF)
  unfold MixedRnErr at hx2bMix; rw [← hx2bEq] at hx2bMix
  have hx2bDiagErr : (f64ValRat x2bW - B.colSq j * β j).abs ≤ R.δ_diag := by
    have hdiff : (f64ValRat x2W * f64ValRat boldW - B.colSq j * β j).abs ≤ R.δ_col * R.M_β := by
      rw [hboldV, ← r_sub_mul, rat_abs_mul]
      exact rat_mul_le_mul (rat_abs_nonneg _) (rat_abs_nonneg _) hx2δcol hβjAbs
    have htri := r_abs_sub_le_tri (r_tr hx2bMix (r_ar (r_ml hx2bProdAbs r_u64_nn))) hdiff
    unfold BwenBoxRegime.δ_diag
    rwa [show u64 * (((n : Rat) * ratSq R.M_X + R.δ_col) * R.M_β) + eta64 + R.δ_col * R.M_β =
      (1 + u64) * R.δ_col * R.M_β + u64 * (n : Rat) * ratSq R.M_X * R.M_β + eta64 by
        rw [Rat.add_mul ((n : Rat) * ratSq R.M_X) R.δ_col R.M_β, Rat.mul_add u64,
          Rat.add_mul (1 : Rat) u64 R.δ_col, Rat.one_mul,
          Rat.add_mul R.δ_col (u64 * R.δ_col) R.M_β]; ac_rfl] at htri
  have hgExAbs : (B.colSq j * β j + B.corr β j).abs ≤ R.M_g := by
    have h1 : (B.colSq j * β j).abs ≤ (n : Rat) * ratSq R.M_X * R.M_β := by
      have hcsNN : 0 ≤ B.colSq j := normSq_nonneg _
      rw [rat_abs_mul, r_abs_of_nonneg hcsNN]
      exact rat_mul_le_mul hcsNN (rat_abs_nonneg _) hcolLe hβjAbs
    have h2 : (B.corr β j).abs ≤ (n : Rat) * R.M_X * R.M_r := by
      unfold BwenProblem.corr dot BwenProblem.col
      refine r_tr (finSum_abs_le_l1 _) ?_
      rw [Rat.mul_assoc (n : Rat) R.M_X R.M_r, ← finSum_const (n := n)]
      refine finSum_le fun i => ?_
      rw [rat_abs_mul]
      exact rat_mul_le_mul (rat_abs_nonneg _) (rat_abs_nonneg _) (R.hX i j)
        (regime_res_abs_le_Mr R hβBox i).2
    unfold BwenBoxRegime.M_g
    exact r_tr (rat_abs_add_le _ _) (r_add_le h1 h2)
  have hgSumErr : (f64ValRat xrW + f64ValRat x2bW - (B.colSq j * β j + B.corr β j)).abs ≤
      l0LeafDeltaDot R + l0LeafDeltaDrift R + R.δ_diag := by
    rw [Rat.add_comm (B.colSq j * β j) (B.corr β j)]
    exact r_abs_add_sub_add (r_abs_sub_le_tri hxrDotErr hxrDriftErr) hx2bDiagErr
  have hgSumAbs : (f64ValRat xrW + f64ValRat x2bW).abs ≤
      R.M_g + (l0LeafDeltaDot R + l0LeafDeltaDrift R + R.δ_diag) := by
    rw [Rat.add_comm R.M_g]
    exact r_tr (r_abs_le_of_sub_le hgSumErr) (r_al hgExAbs)
  have ⟨hgNN, hgNO⟩ := fadd_nearestOrOverflow hxrF hx2bF
  have hgEq : gW = f64Add xrW x2bW := floatResultRel_eq_pack_of_res_not_nan hgRel hgNN
  have hgF : f64IsFinite gW = true := by
    rw [hgEq]; refine f64IsFinite_of_nearestOrOverflow_lt hgNO ?_
    exact pow2Z_le_lt_maxFinP (r_tr hgSumAbs (pow2Z_sum_le hMg634
      hBds.2.2.2.2.2.2.2.2.1 (k := 634) (c := 635) (by decide) (by decide) (by decide)))
      (by decide)
  have hgRelErr := fadd_exact_subnormal_relErr hxrF hx2bF (hgEq ▸ hgF)
  rw [← hgEq] at hgRelErr
  have hgErr : (f64ValRat gW - (B.colSq j * β j + B.corr β j)).abs ≤ l0LeafDeltaC R := by
    have htri := r_abs_sub_le_tri (r_tr hgRelErr (r_ml hgSumAbs r_u64_nn)) hgSumErr
    unfold l0LeafDeltaC
    rwa [show u64 * (R.M_g + (l0LeafDeltaDot R + l0LeafDeltaDrift R + R.δ_diag)) +
        (l0LeafDeltaDot R + l0LeafDeltaDrift R + R.δ_diag) =
      (1 + u64) * (l0LeafDeltaDot R + l0LeafDeltaDrift R + R.δ_diag) + u64 * R.M_g by
        rw [Rat.mul_add, Rat.add_mul, Rat.one_mul]; ac_rfl] at htri
  have hgAbsLe : (f64ValRat gW).abs ≤ R.M_g + l0LeafDeltaC R := by
    rw [Rat.add_comm R.M_g]
    exact r_tr (r_abs_le_of_sub_le hgErr) (r_al hgExAbs)
  -- 3. Prox step + clamp + diff
  refine ⟨⟨hcurvF, hcurvLo, hcurvPos, hcurvErr⟩, ⟨hx2bF, hgF, hgErr⟩,
    fun xuncW bnewW diffW hBrPos hBrNeg hBrZero hbnewDef hdiffRel => ?_⟩
  have hcurv202 : pow2Z (-202) ≤ f64ValRat curvW := by
    have h2 : pow2Z (-200) = 4 * pow2Z (-202) := by
      rw [show (-200 : Int) = (-201) + 1 from rfl, pow2Z_add_one,
          show (-201 : Int) = (-202) + 1 from rfl, pow2Z_add_one,
          ← Rat.mul_assoc, r_nat_mul 2 2 4 rfl]
    have hdiv : pow2Z (-202) = pow2Z (-200) / 4 := by
      rw [h2, Rat.mul_comm 4, r_mul_div_cancel (by decide)]
    exact r_tr (hdiv ▸ rat_div_le_div_of_nonneg_right hcMin200 (by decide)) hcurvLo
  have hdivBranch : ∀ (numW numPack : BitVec 64) (numEx : Rat),
      numW = numPack →
      (numEx.abs < f64ValRat ivMaxFinP → f64IsFinite numPack = true) →
      numEx.abs ≤ R.M_g + l0LeafDeltaC R →
      (f64IsFinite numPack = true → (f64ValRat numPack - numEx).abs ≤ u64 * numEx.abs) →
      floatResultRel .d (UnpackedFloat.div .binary64
        (unpackFloat .d numW) (unpackFloat .d curvW)) xuncW →
      f64IsFinite xuncW = true ∧ f64IsFinite numPack = true ∧ xuncW = f64Div numPack curvW :=
    fun numW numPack numEx hnumEq hnumFinOf hnumExAbs hRelErrFn hdivRel => by
      have hnumF : f64IsFinite numPack = true :=
        hnumFinOf (pow2Z_le_lt_maxFinP (r_tr hnumExAbs hMgdc635) (by decide))
      have hnumRelErr := hRelErrFn hnumF
      have hnumAbs636 : (f64ValRat numPack).abs ≤ pow2Z 636 := by
        have ht := r_abs_le_of_sub_le hnumRelErr
        rw [show u64 * numEx.abs + numEx.abs = (1 + u64) * numEx.abs by
          rw [Rat.add_mul, Rat.one_mul, Rat.add_comm]] at ht
        have hm := rat_mul_le_mul r_1u_nn (rat_abs_nonneg _) r_1u_le_2 (r_tr hnumExAbs hMgdc635)
        rw [← pow2Z_add_one] at hm
        exact r_tr ht hm
      have ⟨hdNN, hdNO⟩ := fdiv_nearestOrOverflow hnumF hcurvF (Rat.ne_of_gt hcurvPos)
      rw [hnumEq] at hdivRel
      have hxEq : xuncW = f64Div numPack curvW :=
        floatResultRel_eq_pack_of_res_not_nan hdivRel hdNN
      have hxF : f64IsFinite xuncW = true := by
        rw [hxEq]; refine f64IsFinite_of_nearestOrOverflow_lt hdNO ?_
        rw [rat_abs_div_of_pos hcurvPos]
        have hinv := rat_one_div_le_one_div (pow2Z_pos (-202)) hcurv202
        have hmul := rat_mul_le_mul (rat_abs_nonneg _)
          (rat_div_nonneg (by decide) hcurvPos) hnumAbs636 hinv
        have hpowEq : pow2Z 636 * (1 / pow2Z (-202)) = pow2Z 838 := by
          have hp : pow2Z 838 * pow2Z (-202) = pow2Z 636 := by rw [← pow2Z_add]; rfl
          rw [← hp, ← r_div_eq_mul_one_div, r_mul_div_cancel (Rat.ne_of_gt (pow2Z_pos (-202)))]
        rw [← r_div_eq_mul_one_div, hpowEq] at hmul
        exact pow2Z_le_lt_maxFinP hmul (by decide)
      exact ⟨hxF, hnumF, hxEq⟩
  have hxuncRes : f64IsFinite xuncW = true ∧
      (f64ValRat lpW < f64ValRat gW →
        f64IsFinite (f64Sub gW lpW) = true ∧ xuncW = f64Div (f64Sub gW lpW) curvW) ∧
      (¬(f64ValRat lpW < f64ValRat gW) → f64ValRat gW < -f64ValRat lnW →
        f64IsFinite (f64Add gW lnW) = true ∧ xuncW = f64Div (f64Add gW lnW) curvW) ∧
      (¬(f64ValRat lpW < f64ValRat gW) → ¬(f64ValRat gW < -f64ValRat lnW) →
        f64ValRat xuncW = 0) := by
    by_cases h1 : f64ValRat lpW < f64ValRat gW
    · obtain ⟨numW, hnumRel, hdivRel⟩ := hBrPos h1
      have ⟨hnumNN, hnumNO⟩ := fsub_nearestOrOverflow hgF hlpF
      have hlpNN : 0 ≤ f64ValRat lpW := hlpV ▸ (R.hlamNN j).1
      have hnumExAbs : (f64ValRat gW - f64ValRat lpW).abs ≤ R.M_g + l0LeafDeltaC R := by
        rw [r_abs_of_nonneg (r_sub_nonneg (Rat.le_of_lt h1))]
        exact r_tr (r_sub_le_self hlpNN) (rat_abs_le_iff.mp hgAbsLe).2
      have ⟨hxF, hnumF, hxEq⟩ := hdivBranch numW (f64Sub gW lpW) _
        (floatResultRel_eq_pack_of_res_not_nan hnumRel hnumNN)
        (f64IsFinite_of_nearestOrOverflow_lt hnumNO) hnumExAbs
        (fsub_exact_subnormal_relErr hgF hlpF) hdivRel
      exact ⟨hxF, fun _ => ⟨hnumF, hxEq⟩, fun h => absurd h1 h, fun h => absurd h1 h⟩
    · by_cases h2 : f64ValRat gW < -f64ValRat lnW
      · obtain ⟨numW, hnumRel, hdivRel⟩ := hBrNeg h1 h2
        have ⟨hnumNN, hnumNO⟩ := fadd_nearestOrOverflow hgF hlnF
        have hlnNN : 0 ≤ f64ValRat lnW := hlnV ▸ (R.hlamNN j).2
        have hnumExAbs : (f64ValRat gW + f64ValRat lnW).abs ≤ R.M_g + l0LeafDeltaC R := by
          have hneg : ¬(0 ≤ f64ValRat gW + f64ValRat lnW) := Rat.not_le.mpr (by
            have h := Rat.add_lt_add_right (c := f64ValRat lnW).mpr h2
            rwa [Rat.neg_add_cancel] at h)
          rw [rat_abs_eq, ite_eq_right hneg, Rat.neg_add, ← Rat.sub_eq_add_neg]
          have hnegG : -f64ValRat gW ≤ R.M_g + l0LeafDeltaC R := by
            have h := Rat.neg_le_neg (rat_abs_le_iff.mp hgAbsLe).1; rwa [Rat.neg_neg] at h
          exact r_tr (r_sub_le_self hlnNN) hnegG
        have ⟨hxF, hnumF, hxEq⟩ := hdivBranch numW (f64Add gW lnW) _
          (floatResultRel_eq_pack_of_res_not_nan hnumRel hnumNN)
          (f64IsFinite_of_nearestOrOverflow_lt hnumNO) hnumExAbs
          (fadd_exact_subnormal_relErr hgF hlnF) hdivRel
        exact ⟨hxF, fun h => absurd h h1, fun _ _ => ⟨hnumF, hxEq⟩, fun _ h => absurd h2 h⟩
      · rw [hBrZero h1 h2]
        exact ⟨f64IsFinite_zero, fun h => absurd h h1, fun _ h => absurd h h2,
          fun _ _ => f64ValRat_zero⟩
  have hxuncF := hxuncRes.1
  dsimp only at hbnewDef
  have hbnewF : f64IsFinite bnewW = true := by
    rw [hbnewDef]; split <;> split <;> assumption
  have hbnewVal : f64ValRat bnewW = ratClamp (f64ValRat loW) (f64ValRat hiW) (f64ValRat xuncW) := by
    rw [hbnewDef]; unfold ratClamp
    have hboxW : f64ValRat loW ≤ f64ValRat hiW := by rw [hloV, hhiV]; exact B.hbox j
    by_cases hlt : fcmpLeaf .lt .d xuncW loW = true
    · have hltR := (fcmpLeaf_eq_rat_lt hxuncF hloF).mp hlt
      have hngt : fcmpLeaf .gt .d loW hiW = false := by
        cases h : fcmpLeaf .gt .d loW hiW with
        | false => rfl
        | true => exact absurd ((fcmpLeaf_eq_rat_gt hloF hhiF).mp h) (Rat.not_lt.mpr hboxW)
      simp [hlt, hltR, hngt]
    · have hnltR : ¬(f64ValRat xuncW < f64ValRat loW) :=
        fun hc => hlt ((fcmpLeaf_eq_rat_lt hxuncF hloF).mpr hc)
      by_cases hgt : fcmpLeaf .gt .d xuncW hiW = true
      · have hgtR := (fcmpLeaf_eq_rat_gt hxuncF hhiF).mp hgt
        simp [hlt, hnltR, hgt, hgtR]
      · have hngtR : ¬(f64ValRat hiW < f64ValRat xuncW) :=
          fun hc => hgt ((fcmpLeaf_eq_rat_gt hxuncF hhiF).mpr hc)
        simp [hlt, hnltR, hgt, hngtR]
  have hProx := leaf_scalar_prox_err hgF hcurvF hlpF hlnF hloF hhiF
    (hlpV ▸ (R.hlamNN j).1) (hlnV ▸ (R.hlamNN j).2) (by rw [hloV, hhiV]; exact B.hbox j)
    hcurvPos (B.curv_pos j) hgErr hcurvErr hxuncF hxuncRes.2 hbnewVal
  have hbnewBox : B.lo j ≤ f64ValRat bnewW ∧ f64ValRat bnewW ≤ B.hi j := by
    rw [hloV, hhiV] at hProx; exact hProx.1
  have hProx2 : (f64ValRat bnewW - B.coordTarget β j).abs ≤
      ((2 + u64) * u64 * (ratSoftAsym (B.lamPos j) (B.lamNeg j) (f64ValRat gW)).abs +
        l0LeafDeltaC R) / f64ValRat curvW +
      (ratSoftAsym (B.lamPos j) (B.lamNeg j) (B.colSq j * β j + B.corr β j)).abs * R.δ_a /
        (f64ValRat curvW * B.curv j) + eta64 := by
    have h2 := hProx.2; rw [hloV, hhiV, hlpV, hlnV] at h2; exact h2
  have hδcNN : 0 ≤ l0LeafDeltaC R := r_tr (rat_abs_nonneg _) hgErr
  have hbnewErrCMin : (f64ValRat bnewW - B.coordTarget β j).abs ≤ l0LeafEpsCoordCMin R :=
    leaf_ccd_prox_err_of_curv_lo R j (rat_div_pos R.hcMinPos (by decide)) R.hcMinPos
      hcurvPos hcurvLo (R.hcurvLo j) hgAbsLe hgExAbs hδcNN hProx2
  have hbnewErr : 0 < R.ρMin → R.cMin = R.ρMin →
      (f64ValRat bnewW - B.coordTarget β j).abs ≤ l0LeafEpsCoord R := fun hρPos hcMinEq =>
    leaf_ccd_prox_err_of_curv_lo R j (rat_div_pos hρPos (by decide)) hρPos
      hcurvPos (hcurvLoRho hρPos hcMinEq) (hcMinEq ▸ R.hcurvLo j) hgAbsLe hgExAbs hδcNN hProx2
  -- `diffW = bnewW - boldW`
  have ⟨hdNN, hdNO⟩ := fsub_nearestOrOverflow hbnewF hboldF
  have hdiffEq : diffW = f64Sub bnewW boldW := floatResultRel_eq_pack_of_res_not_nan hdiffRel hdNN
  have hbnewAbs : (f64ValRat bnewW).abs ≤ R.M_β := by
    have h1 := (rat_abs_le_iff.mp (R.hbox j).1).1
    have h2 := (rat_abs_le_iff.mp (R.hbox j).2).2
    exact rat_abs_le_iff.mpr ⟨r_tr h1 hbnewBox.1, r_tr hbnewBox.2 h2⟩
  have hdiffF : f64IsFinite diffW = true := by
    rw [hdiffEq]; refine f64IsFinite_of_nearestOrOverflow_lt hdNO ?_
    rw [hboldV]
    have hdiffLe : (f64ValRat bnewW - β j).abs ≤ 2 * R.M_β := by
      rw [r_two_mul]; exact r_abs_sub_le hbnewAbs hβjAbs
    exact pow2Z_le_lt_maxFinP
      (r_tr hdiffLe (pow2Z_two_mul_le R.hNoOverflow.2.2.1 (c := 201) (by decide))) (by decide)
  have hdiffZero := fsub_eq_zero_iff_valRat_eq hbnewF hboldF (hdiffEq ▸ hdiffF)
  rw [← hdiffEq, hboldV] at hdiffZero
  exact ⟨hxuncF, hbnewF, hbnewBox.1, hbnewBox.2, hbnewErrCMin, hbnewErr, hdiffF, hdiffZero⟩

/-- Non-FMA residual update step `prod = diff * xj[i]; rNew = r[i] - prod` in
`bwen_l0_vsolv_leaf_ccd`: advances `l0LeafDriftBound R j → l0LeafDriftBound R (j + 1)`! -/
public theorem leaf_ccd_res_update_step {n p : Nat} {B : BwenProblem n p} (R : BwenBoxRegime B)
    (hpM : p ≤ l0VsolvMaxP) {β : RVec p} (j : Fin p) (i : Fin n)
    (hβBox : B.BoxFeas β)
    {boldW bnewW diffW xW rW prodW rNewW : BitVec 64}
    (hboldF : f64IsFinite boldW = true) (hboldV : f64ValRat boldW = β j)
    (hbnewF : f64IsFinite bnewW = true)
    (hbnewBox : B.lo j ≤ f64ValRat bnewW ∧ f64ValRat bnewW ≤ B.hi j)
    (hdiffRel : floatResultRel .d (UnpackedFloat.sub .binary64
      (unpackFloat .d bnewW) (unpackFloat .d boldW)) diffW)
    (hdiffF : f64IsFinite diffW = true)
    (hxF : f64IsFinite xW = true) (hxV : f64ValRat xW = B.X i j)
    (hrF : f64IsFinite rW = true)
    (hrDrift : (f64ValRat rW - B.res β i).abs ≤ l0LeafDriftBound R j.val)
    (hpRel : floatResultRel .d (UnpackedFloat.mul .binary64
      (unpackFloat .d diffW) (unpackFloat .d xW)) prodW)
    (hrNewRel : floatResultRel .d (UnpackedFloat.sub .binary64
      (unpackFloat .d rW) (unpackFloat .d prodW)) rNewW) :
    let β' := setCoord β j (f64ValRat bnewW)
    f64IsFinite prodW = true ∧ f64IsFinite rNewW = true ∧
    (f64ValRat rNewW - B.res β' i).abs ≤ l0LeafDriftBound R (j.val + 1) := by
  intro β'
  have hBds := l0_regime_pow2_bounds R hpM
  have hMrHat414 := hBds.2.2.2.1
  have hβ'Box : B.BoxFeas β' := B.setCoord_boxFeas hβBox j hbnewBox
  have holdBAbs : (β j).abs ≤ R.M_β := R.boxFeas_abs_le hβBox j
  have hnewBAbs : (f64ValRat bnewW).abs ≤ R.M_β := by
    have h := R.boxFeas_abs_le hβ'Box j; dsimp only [β'] at h; unfold setCoord at h; simpa using h
  have hdiffExAbs : (f64ValRat bnewW - β j).abs ≤ 2 * R.M_β := by
    rw [r_two_mul]; exact r_abs_sub_le hnewBAbs holdBAbs
  have ⟨hdNN, _⟩ := fsub_nearestOrOverflow hbnewF hboldF
  have hdiffEq : diffW = f64Sub bnewW boldW := floatResultRel_eq_pack_of_res_not_nan hdiffRel hdNN
  have hdiffRelErr := fsub_exact_subnormal_relErr hbnewF hboldF (hdiffEq ▸ hdiffF)
  rw [← hdiffEq, hboldV] at hdiffRelErr
  have hdiffAbs : (f64ValRat diffW).abs ≤ 3 * R.M_β := by
    have ht := r_abs_le_of_sub_le hdiffRelErr
    have hm := r_tr (r_mr u64_le_half (rat_abs_nonneg _)) (r_ml hdiffExAbs r_half_nn)
    rw [show (1 / 2 : Rat) * (2 * R.M_β) = R.M_β by
      rw [← Rat.mul_assoc, r_div_mul_cancel (by decide), Rat.one_mul]] at hm
    have h1 := r_tr ht (r_add_le hm hdiffExAbs)
    rwa [show R.M_β + 2 * R.M_β = 3 * R.M_β by
      rw [← r_nat_add 1 2 3 rfl, Rat.add_mul, Rat.one_mul]] at h1
  have hprodExAbs : (f64ValRat diffW * f64ValRat xW).abs ≤ 3 * R.M_X * R.M_β := by
    rw [rat_abs_mul, hxV]
    have hm := rat_mul_le_mul (rat_abs_nonneg _) (rat_abs_nonneg _) hdiffAbs (R.hX i j)
    rwa [show 3 * R.M_β * R.M_X = 3 * R.M_X * R.M_β by ac_rfl] at hm
  have ⟨hpNN, hpNO⟩ := fmul_nearestOrOverflow hdiffF hxF
  have hpEq : prodW = f64Mul diffW xW := floatResultRel_eq_pack_of_res_not_nan hpRel hpNN
  have hpF : f64IsFinite prodW = true := by
    rw [hpEq]; refine f64IsFinite_of_nearestOrOverflow_lt hpNO ?_
    have h4Mb : 3 * R.M_β ≤ pow2Z 202 := by
      have h1 := pow2Z_two_mul_le R.hNoOverflow.2.2.1 (c := 201) (by decide)
      have h2 := pow2Z_two_mul_le h1 (c := 202) (by decide)
      rw [← Rat.mul_assoc, r_nat_mul 2 2 4 rfl] at h2
      exact r_tr (r_mr (by decide : (3 : Rat) ≤ 4) R.hMβ) h2
    have h402 := pow2Z_mul_le (r_mn (by decide) R.hMβ) R.hMX
      h4Mb R.hNoOverflow.1 (c := 402) (by decide)
    rw [show 3 * R.M_β * R.M_X = 3 * R.M_X * R.M_β by ac_rfl] at h402
    exact pow2Z_le_lt_maxFinP (r_tr hprodExAbs h402) (by decide)
  have hpMix := fmul_mixedRnErr hdiffF hxF (hpEq ▸ hpF)
  unfold MixedRnErr at hpMix; rw [← hpEq] at hpMix
  have hresId := B.res_setCoord β j (f64ValRat bnewW) i
  have hmidErr : (f64ValRat rW - f64ValRat prodW - B.res β' i).abs ≤
      l0LeafDriftBound R j.val + 5 * u64 * R.M_X * R.M_β + eta64 := by
    have heq : f64ValRat rW - f64ValRat prodW - B.res β' i =
        (f64ValRat rW - B.res β i) -
        ((f64ValRat prodW - f64ValRat diffW * f64ValRat xW) +
          (f64ValRat diffW - (f64ValRat bnewW - β j)) * B.X i j) := by
      dsimp only [β']; rw [hresId, hxV, r_sub_mul]
      simp only [Rat.sub_eq_add_neg, Rat.neg_add, Rat.neg_neg]
      rw [Rat.add_mul (f64ValRat diffW), Rat.add_mul (-f64ValRat bnewW), Rat.neg_mul,
        Rat.neg_add, Rat.neg_add, Rat.neg_neg,
        show f64ValRat rW + -B.res β i +
          (-f64ValRat prodW + f64ValRat diffW * B.X i j +
            (-(f64ValRat diffW * B.X i j) + (f64ValRat bnewW * B.X i j + -(β j * B.X i j)))) =
        f64ValRat rW + -f64ValRat prodW + (-B.res β i + (f64ValRat bnewW * B.X i j +
          -(β j * B.X i j))) + (f64ValRat diffW * B.X i j + -(f64ValRat diffW * B.X i j)) by
          ac_rfl,
        Rat.add_neg_cancel, Rat.add_zero]
    rw [heq]
    have h1 : (f64ValRat diffW - (f64ValRat bnewW - β j)).abs ≤ 2 * u64 * R.M_β := by
      have hm := r_tr hdiffRelErr (r_ml hdiffExAbs r_u64_nn)
      rwa [show u64 * (2 * R.M_β) = 2 * u64 * R.M_β by ac_rfl] at hm
    have h2 : ((f64ValRat diffW - (f64ValRat bnewW - β j)) * B.X i j).abs ≤
        2 * u64 * R.M_X * R.M_β := by
      rw [rat_abs_mul]
      have hm := rat_mul_le_mul (rat_abs_nonneg _) (rat_abs_nonneg _) h1 (R.hX i j)
      rwa [show 2 * u64 * R.M_β * R.M_X = 2 * u64 * R.M_X * R.M_β by ac_rfl] at hm
    have h3 : (f64ValRat prodW - f64ValRat diffW * f64ValRat xW).abs ≤
        3 * u64 * R.M_X * R.M_β + eta64 := by
      have hm := r_tr hpMix (r_ar (r_ml hprodExAbs r_u64_nn))
      rwa [show u64 * (3 * R.M_X * R.M_β) = 3 * u64 * R.M_X * R.M_β by ac_rfl] at hm
    have htot := r_abs_sub_le hrDrift (r_tr (rat_abs_add_le _ _) (r_add_le h3 h2))
    rwa [show l0LeafDriftBound R j.val +
        (3 * u64 * R.M_X * R.M_β + eta64 + 2 * u64 * R.M_X * R.M_β) =
      l0LeafDriftBound R j.val + 5 * u64 * R.M_X * R.M_β + eta64 by
        rw [← r_nat_add 3 2 5 rfl, Rat.add_mul, Rat.add_mul, Rat.add_mul]; ac_rfl]
      at htot
  have hmidAbs : (f64ValRat rW - f64ValRat prodW).abs ≤
      R.M_r + l0LeafDriftBound R j.val + 5 * u64 * R.M_X * R.M_β + eta64 := by
    have ht := r_tr (r_abs_le_of_sub_le hmidErr) (r_al (regime_res_abs_le_Mr R hβ'Box i).2)
    rwa [show l0LeafDriftBound R j.val + 5 * u64 * R.M_X * R.M_β + eta64 + R.M_r =
      R.M_r + l0LeafDriftBound R j.val + 5 * u64 * R.M_X * R.M_β + eta64 by ac_rfl] at ht
  have hMxMbLe : R.M_X * R.M_β ≤ R.M_r := by
    unfold BwenBoxRegime.M_r
    have hp1 : (1 : Rat) ≤ (p : Rat) := Rat.natCast_le_natCast.mpr R.hDims.2.2.1
    have hm := r_mr hp1 (r_mn R.hMX R.hMβ)
    rw [Rat.one_mul, ← Rat.mul_assoc] at hm
    exact r_tr hm (r_le_add_l R.hMy)
  have ⟨hrNN, hrNO⟩ := fsub_nearestOrOverflow hrF hpF
  have hrNewEq : rNewW = f64Sub rW prodW := floatResultRel_eq_pack_of_res_not_nan hrNewRel hrNN
  have hrNewF : f64IsFinite rNewW = true := by
    rw [hrNewEq]
    refine f64IsFinite_of_nearestOrOverflow_lt hrNO ?_
    have hδLe := l0LeafDriftBound_le_max R hpM (Nat.le_of_lt j.isLt)
    have h5u : 5 * u64 * R.M_X * R.M_β ≤ R.M_r := by
      have hm := rat_mul_le_mul (r_mn (by decide) r_u64_nn) (r_mn R.hMX R.hMβ)
        (r_tr r_5u_le_quarter r_quarter_le_one) hMxMbLe
      rwa [Rat.one_mul, ← Rat.mul_assoc] at hm
    have hMr2 : R.M_r + l0LeafDriftBound R j.val + 5 * u64 * R.M_X * R.M_β ≤ 2 * l0LeafMrHat R := by
      have hδrmNN : 0 ≤ l0LeafDeltaRMax R := r_tr (r_tr (rat_abs_nonneg _) hrDrift) hδLe
      unfold l0LeafMrHat
      rw [Rat.mul_add, r_two_mul R.M_r, r_two_mul (l0LeafDeltaRMax R)]
      have h1 := r_add_le (r_add_le (Rat.le_refl (a := R.M_r)) hδLe) h5u
      have h2 := r_le_add_r (a := R.M_r + l0LeafDeltaRMax R + R.M_r) hδrmNN
      exact r_tr h1 (r_tr h2 (by
        rw [show R.M_r + l0LeafDeltaRMax R + R.M_r + l0LeafDeltaRMax R =
          R.M_r + R.M_r + (l0LeafDeltaRMax R + l0LeafDeltaRMax R) by ac_rfl]
        exact Rat.le_refl))
    have h415 := pow2Z_two_mul_le hMrHat414 (c := 415) (by decide)
    exact pow2Z_le_lt_maxFinP (r_tr hmidAbs (pow2Z_sum_le (r_tr hMr2 h415)
      eta64_le_pow2Z (k := 415) (c := 416) (by decide) (by decide) (by decide))) (by decide)
  have hrSubRel := fsub_exact_subnormal_relErr hrF hpF (hrNewEq ▸ hrNewF)
  rw [← hrNewEq] at hrSubRel
  refine ⟨hpF, hrNewF, ?_⟩
  have hstepTri : (f64ValRat rNewW - B.res β' i).abs ≤
      (1 + u64) * l0LeafDriftBound R j.val +
        (u64 * R.M_r + (1 + u64) * (5 * u64 * R.M_X * R.M_β + eta64)) := by
    have htri := r_abs_sub_le_tri (r_tr hrSubRel (r_ml hmidAbs r_u64_nn)) hmidErr
    rwa [show u64 * (R.M_r + l0LeafDriftBound R j.val + 5 * u64 * R.M_X * R.M_β + eta64) +
        (l0LeafDriftBound R j.val + 5 * u64 * R.M_X * R.M_β + eta64) =
      (1 + u64) * l0LeafDriftBound R j.val +
        (u64 * R.M_r + (1 + u64) * (5 * u64 * R.M_X * R.M_β + eta64)) by
        rw [Rat.mul_add, Rat.mul_add, Rat.mul_add, Rat.add_mul, Rat.one_mul, Rat.add_mul,
          Rat.one_mul, Rat.mul_add]; ac_rfl] at htri
  have hArBd : u64 * R.M_r + (1 + u64) * (5 * u64 * R.M_X * R.M_β + eta64) ≤
      8 * u64 * R.M_r + 2 * eta64 := by
    have h5le7 : (1 + u64) * 5 ≤ 7 := by
      rw [Rat.add_mul, Rat.one_mul, Rat.mul_comm u64 5]
      exact r_tr (r_al (r_tr r_5u_le_quarter r_quarter_le_one))
        (by rw [r_nat_add 5 1 6 rfl]; decide)
    have hm1 := r_ml hMxMbLe r_u64_nn
    have hm2 := rat_mul_le_mul (r_mn r_1u_nn (by decide))
      (r_mn r_u64_nn (r_mn R.hMX R.hMβ)) h5le7 hm1
    have hm3 := r_mr r_1u_le_2 r_eta_nn
    rw [Rat.mul_add]
    have hcomb := r_add_le (r_al (c := u64 * R.M_r) hm2) hm3
    rw [show u64 * R.M_r + (1 + u64) * 5 * (u64 * (R.M_X * R.M_β)) =
        u64 * R.M_r + (1 + u64) * (5 * u64 * R.M_X * R.M_β) by ac_rfl,
      show u64 * R.M_r + 7 * (u64 * R.M_r) = 8 * u64 * R.M_r by
        rw [← r_nat_add 1 7 8 rfl, Rat.add_mul, Rat.add_mul, Rat.one_mul,
          Rat.mul_assoc]] at hcomb
    rwa [Rat.add_assoc] at hcomb
  have hArNN : 0 ≤ 8 * u64 * R.M_r + 2 * eta64 :=
    r_an (r_mn (r_mn (by decide) r_u64_nn) R.M_r_nonneg) (r_mn (by decide) r_eta_nn)
  have hArMul := r_mr (ratPow_one_add_u64_ge_one (j.val + 1)) hArNN
  rw [Rat.one_mul] at hArMul
  have hcast : ((j.val + 1 : Nat) : Rat) = (j.val : Rat) + 1 := by simp [Rat.natCast_add]
  unfold l0LeafDriftBound at hstepTri ⊢
  rw [ratPow_succ, hcast]; rw [ratPow_succ] at hArMul
  refine r_tr hstepTri (r_tr (r_al (r_tr hArBd hArMul)) ?_)
  rw [← Rat.mul_assoc (1 + u64) (ratPow (1 + u64) j.val),
    ← Rat.mul_add ((1 + u64) * ratPow (1 + u64) j.val), Rat.add_assoc,
    Rat.add_mul (j.val : Rat) 1, Rat.one_mul]
  exact Rat.le_refl

/-- For a `fixed0` coordinate on `B_a = leafBwenProb P a`, `coordTarget` is identically `0`! -/
public theorem leaf_ccd_fixed0_target {n p : Nat} (P : L0BwenProb n p)
    (a : Fin p → NodeState) (j : Fin p) (ha0 : a j = .fixed0) (β : RVec p) :
    (leafBwenProb P a).coordTarget β j = 0 := by
  unfold BwenProblem.coordTarget ratClamp leafBwenProb
  simp only [ha0, ↓reduceIte]
  split
  · rfl
  · rename_i h1; split
    · rfl
    · rename_i h2; exact Rat.le_antisymm (Rat.not_lt.mp h2) (Rat.not_lt.mp h1)

/-! ## 4. Full-Cycle Contraction & `K`-Sweep Suboptimality (`<= std3`) -/

public theorem leaf_approxCycle_boxFeas {n p : Nat} {B : BwenProblem n p}
    (steps : List (ApproxStep p)) {β0 : RVec p} (hβ0 : B.BoxFeas β0)
    (hstepBox : ∀ st ∈ steps, st.accepted = true →
      B.lo st.coord ≤ st.value ∧ st.value ≤ B.hi st.coord) :
    B.BoxFeas (approxCycle steps β0) := by
  induction steps generalizing β0 with
  | nil => exact hβ0
  | cons st rest ih =>
    apply ih
    · unfold applyApproxStep; split
      · rename_i ha; exact B.setCoord_boxFeas hβ0 st.coord (hstepBox st List.mem_cons_self ha)
      · exact hβ0
    · intro s hs ha; exact hstepBox s (List.mem_cons_of_mem st hs) ha

public theorem leaf_approxCycle_snoc_accepted {p : Nat} (steps : List (ApproxStep p)) (j : Fin p)
    (v : Rat) (β0 : RVec p) :
    approxCycle (steps ++ [⟨j, v, true⟩]) β0 = setCoord (approxCycle steps β0) j v := by
  rw [approxCycle_append]; rfl

public theorem leaf_finRange_take_succ {p j : Nat} (hj : j < p) :
    (List.finRange p).take (j + 1) = (List.finRange p).take j ++ [⟨j, hj⟩] := by
  have hjLen : j < (List.finRange p).length := by simp [hj]
  rw [List.take_succ_eq_append_getElem hjLen]; simp only [List.getElem_finRange]; rfl

public theorem leaf_list_split_of_snoc {α : Type} :
    ∀ {xs pre suf : List α} {xNew x : α},
      xs ++ [xNew] = pre ++ x :: suf →
      (pre = xs ∧ x = xNew ∧ suf = []) ∨
      (∃ suf', suf = suf' ++ [xNew] ∧ xs = pre ++ x :: suf')
  | xs, [], suf, xNew, x, h => by
    cases xs with
    | nil =>
      simp only [List.nil_append, List.cons.injEq] at h
      exact Or.inl ⟨rfl, h.1.symm, h.2.symm⟩
    | cons a rest =>
      simp only [List.cons_append, List.nil_append, List.cons.injEq] at h
      obtain ⟨rfl, hrest⟩ := h; exact Or.inr ⟨rest, hrest.symm, rfl⟩
  | xs, a :: pre, suf, xNew, x, h => by
    cases xs with
    | nil =>
      simp only [List.nil_append, List.cons_append, List.cons.injEq] at h
      have hlen := congrArg List.length h.2; simp at hlen
    | cons b rest =>
      simp only [List.cons_append, List.cons.injEq] at h
      obtain ⟨rfl, hrest⟩ := h
      rcases leaf_list_split_of_snoc hrest with ⟨rfl, rfl, rfl⟩ | ⟨suf', rfl, rfl⟩
      · exact Or.inl ⟨rfl, rfl, rfl⟩
      · exact Or.inr ⟨suf', rfl, rfl⟩

public theorem leaf_setCoord_of_getD_update {p : Nat} (betaWs : List (BitVec 64)) (j : Fin p)
    (newB : BitVec 64) (hlen : betaWs.length = p) :
    (fun k : Fin p => f64ValRat ((betaWs.set j.val newB).getD k.val 0#64)) =
      setCoord (fun k : Fin p => f64ValRat (betaWs.getD k.val 0#64)) j (f64ValRat newB) := by
  funext k; unfold setCoord
  by_cases hkj : k = j
  · subst hkj
    rw [ite_eq_left rfl, List.getD_eq_getElem?_getD, List.getElem?_set_self (hlen.symm ▸ k.isLt)]
    rfl
  · have hne : j.val ≠ k.val := fun hv => hkj (Fin.ext hv.symm)
    rw [ite_eq_right hkj, List.getD_eq_getElem?_getD, List.getElem?_set_ne hne,
      ← List.getD_eq_getElem?_getD]

public theorem l0LeafEpsCoord_nonneg {n p : Nat} {B : BwenProblem n p} (R : BwenBoxRegime B)
    (hρPos : 0 < R.ρMin) : 0 ≤ l0LeafEpsCoord R := by
  have hpNN : (0 : Rat) ≤ (p : Rat) := Rat.natCast_nonneg
  have hnNN : (0 : Rat) ≤ (n : Rat) := Rat.natCast_nonneg
  have hδrmNN : 0 ≤ l0LeafDeltaRMax R := by
    unfold l0LeafDeltaRMax
    exact r_an (r_mn (r_mn (r_mn (by decide) hpNN) r_u64_nn) R.M_r_nonneg)
      (r_mn (r_mn (by decide) hpNN) r_eta_nn)
  have hddNN : 0 ≤ l0LeafDeltaDot R := by
    unfold l0LeafDeltaDot
    exact r_an
      (r_mn (r_mn (r_mn (r_mn (r_mn (by decide) hnNN) hnNN) r_u64_nn) R.hMX) (l0LeafMrHat_nonneg R))
      (r_mn (r_mn (by decide) hnNN) r_eta_nn)
  have hdrNN : 0 ≤ l0LeafDeltaDrift R := r_mn (r_mn hnNN R.hMX) hδrmNN
  have hδdgNN : 0 ≤ R.δ_diag := by
    unfold BwenBoxRegime.δ_diag
    exact r_an
      (r_an (r_mn (r_mn r_1u_nn R.δ_col_nonneg) R.hMβ)
        (r_mn (r_mn (r_mn r_u64_nn hnNN) (ratSq_nonneg R.M_X)) R.hMβ))
      r_eta_nn
  have hdcNN : 0 ≤ l0LeafDeltaC R := by
    unfold l0LeafDeltaC
    exact r_an (r_mn r_1u_nn (r_an (r_an hddNN hdrNN) hδdgNN)) (r_mn r_u64_nn R.M_g_nonneg)
  unfold l0LeafEpsCoord
  have h1 := r_mn (r_mn (r_an (by decide : (0 : Rat) ≤ 2) r_u64_nn) r_u64_nn)
    (r_an R.M_g_nonneg hdcNN)
  have h2 := rat_div_nonneg (r_an h1 hdcNN) (rat_div_pos hρPos (by decide : (0 : Rat) < 2))
  have h3 := rat_div_nonneg (r_mn R.M_g_nonneg R.δ_a_nonneg)
    (rat_mul_pos (rat_div_pos hρPos (by decide : (0 : Rat) < 2)) hρPos)
  exact r_an (r_an h2 h3) r_eta_nn

/-- **Full-Cycle Leaf CCD Geometric Contraction (`<= std3`):**
Bridges a completed covering step list on `B_a = leafBwenProb P a` directly into
`B_a.obj β' - B_a.obj γ ≤ q * (B_a.obj β0 - B_a.obj γ) + l0LeafECyc R`! -/
public theorem leaf_ccd_cycle_contraction {n p : Nat} {B : BwenProblem n p} (R : BwenBoxRegime B)
    (hρPos : 0 < R.ρMin) (hcMinEq : R.cMin = R.ρMin)
    {steps : List (ApproxStep p)} (hcoords : steps.map ApproxStep.coord = List.finRange p)
    (hacc : ∀ st ∈ steps, st.accepted = true)
    {β0 : RVec p} (hβ0 : B.BoxFeas β0)
    (hstepBox : ∀ st ∈ steps, B.lo st.coord ≤ st.value ∧ st.value ≤ B.hi st.coord)
    (hstepErr : ∀ pre st suf, steps = pre ++ st :: suf →
      (st.value - B.coordTarget (approxCycle pre β0) st.coord).abs ≤ l0LeafEpsCoord R) :
    let β' := approxCycle steps β0
    B.BoxFeas β' ∧
    ∀ γ : RVec p, B.BoxFeas γ →
      B.obj β' - B.obj γ ≤ bwenCycleFactorQ p R.ρMin R.L * (B.obj β0 - B.obj γ) + l0LeafECyc R := by
  intro β'
  have hlen : steps.length = p := by
    have := congrArg List.length hcoords; simp at this; exact this
  have hnodup : (steps.map ApproxStep.coord).Nodup := by
    rw [hcoords]; exact List.nodup_finRange p
  have hfinalBox : B.BoxFeas β' :=
    leaf_approxCycle_boxFeas steps hβ0 (fun st hst _ => hstepBox st hst)
  refine ⟨hfinalBox, fun γ hγ => ?_⟩
  let before : Fin p → RVec p := fun j => approxCycle (steps.take j.val) β0
  have hjLtLen : ∀ j : Fin p, j.val < steps.length := fun j => hlen.symm ▸ j.isLt
  have hsplit_j : ∀ j : Fin p,
      steps = steps.take j.val ++ steps[j.val]'(hjLtLen j) :: steps.drop (j.val + 1) ∧
      (steps[j.val]'(hjLtLen j)).coord = j := fun j => by
    have hj := hjLtLen j
    refine ⟨by rw [← List.drop_eq_getElem_cons hj, List.take_append_drop], ?_⟩
    have hmap := congrArg (fun l => l[j.val]?) hcoords
    rw [List.getElem?_map, List.getElem?_eq_getElem hj, Option.map_some,
      List.getElem?_eq_getElem (by simp [j.isLt]), List.getElem_finRange] at hmap
    exact Option.some.inj hmap
  have hbefore : ∀ j : Fin p, ∃ pre suf st, steps = pre ++ st :: suf ∧ st.coord = j ∧
      before j = approxCycle pre β0 := fun j =>
    ⟨steps.take j.val, steps.drop (j.val + 1), steps[j.val]'(hjLtLen j),
      (hsplit_j j).1, (hsplit_j j).2, rfl⟩
  have hcover : ∀ j : Fin p, ∃ pre suf st, steps = pre ++ st :: suf ∧ st.coord = j := fun j =>
    let ⟨pre, suf, st, hs, hc, _⟩ := hbefore j; ⟨pre, suf, st, hs, hc⟩
  let w : RVec p := fun j => B.coordTarget (before j) j
  have hwBox : B.BoxFeas w := fun j => B.coordTarget_boxFeas (before j) j
  have hepsNN := l0LeafEpsCoord_nonneg R hρPos
  have hfinal_sub_w : ∀ j : Fin p, (β' j - w j).abs ≤ l0LeafEpsCoord R := fun j => by
    have ⟨hsp, hcj⟩ := hsplit_j j
    let pre := steps.take j.val
    let st := steps[j.val]'(hjLtLen j)
    let suf := steps.drop (j.val + 1)
    have htail_nodup : ((st :: suf).map ApproxStep.coord).Nodup := by
      rw [hsp, List.map_append] at hnodup; exact (List.nodup_append.mp hnodup).2.1
    simp only [List.map_cons, List.nodup_cons] at htail_nodup
    have hstAcc : st.accepted = true := hacc st (List.getElem_mem (hjLtLen j))
    have hβ'j : β' j = st.value := by
      dsimp only [β']; rw [hsp, approxCycle_append]
      change approxCycle suf (applyApproxStep (before j) st) j = st.value
      rw [approxCycle_apply_of_not_mem (hcj ▸ htail_nodup.1)]
      unfold applyApproxStep; rw [ite_eq_left hstAcc]
      unfold setCoord; rw [hcj, ite_eq_left rfl]
    rw [hβ'j]; have herr := hstepErr pre st suf hsp; rwa [hcj] at herr
  have hΔ2 : normSq (vecSub β' w) ≤ l0LeafDelta2 R := by
    unfold normSq vecSub l0LeafDelta2
    rw [← finSum_const (n := p)]
    refine finSum_le fun j => rat_sq_le_sq_of_abs_le ?_
    rw [r_abs_of_nonneg hepsNN]; exact hfinal_sub_w j
  have hEw : B.obj β' - B.obj w ≤ l0LeafEw R :=
    B.obj_sub_le_of_coord_err R.hMX R.hMy R.hMβ R.hMlam R.hMρ hepsNN
      R.hX R.hy R.hlamNN R.hlam R.hrhoHi (fun j => R.boxFeas_abs_le hwBox j) hfinal_sub_w
  have hstepObj : ∀ pre st suf, steps = pre ++ st :: suf → st.accepted = true →
      B.obj (setCoord (approxCycle pre β0) st.coord st.value) -
      B.obj (setCoord (approxCycle pre β0) st.coord (B.coordTarget (approxCycle pre β0) st.coord)) ≤
        l0LeafEStep R := by
    intro pre st suf hsp _
    have hpreBox : B.BoxFeas (approxCycle pre β0) :=
      leaf_approxCycle_boxFeas pre hβ0 (fun s hs _ => hstepBox s (by rw [hsp]; simp [hs]))
    have htBox : (B.coordTarget (approxCycle pre β0) st.coord).abs ≤ R.M_β :=
      R.boxFeas_abs_le (fun k => B.coordTarget_boxFeas (approxCycle pre β0) k) st.coord
    exact B.coord_obj_lipschitz_excess R.hMX R.hMy R.hMβ R.hMρ hepsNN
      R.hX R.hy R.hlamNN R.hlam R.hrhoHi (fun k => R.boxFeas_abs_le hpreBox k)
      st.coord htBox (hstepErr pre st suf hsp)
  have hEStepNN : 0 ≤ l0LeafEStep R := by
    unfold l0LeafEStep
    exact r_an (r_mn (rat_div_nonneg R.c_max_nonneg (by decide)) (ratSq_nonneg _))
      (r_mn R.G_1_nonneg hepsNN)
  have hPath : actualStepSq steps β0 ≤ (4 / R.ρMin) * (B.obj β0 - B.obj β') + l0LeafEPath R := by
    have hp := B.actualStepSq_le_of_step_slack hρPos (hcMinEq ▸ R.hcurvLo) hEStepNN steps β0 hβ0
      (fun st hst _ => hstepBox st hst) (fun pre st suf hsp _ => hstepErr pre st suf hsp) hstepObj
    rwa [hlen] at hp
  have hcon := B.perturbed_ccd_cycle_contraction hρPos R.hrhoLo R.hLip hnodup hcover hγ
    before hbefore hEw hPath
  dsimp only at hcon
  let c := (4 * (p : Rat) * ratSq R.L) / ratSq R.ρMin
  have hcNN : 0 ≤ c := rat_div_nonneg
    (r_mn (r_mn (by decide) Rat.natCast_nonneg) (ratSq_nonneg R.L)) (rat_mul_pos hρPos hρPos)
  have h1cPos : 0 < 1 + c := rat_lt_of_lt_of_le (by decide) (r_le_add_r hcNN)
  have hcoefNN : 0 ≤ (p : Rat) * ratSq R.L / R.ρMin :=
    rat_div_nonneg (r_mn Rat.natCast_nonneg (ratSq_nonneg R.L)) hρPos
  have hnumLe :
      l0LeafEw R + ((p : Rat) * ratSq R.L / R.ρMin) * (l0LeafEPath R + 4 * normSq (vecSub β' w)) ≤
      l0LeafEw R + ((p : Rat) * ratSq R.L / R.ρMin) * (l0LeafEPath R + 4 * l0LeafDelta2 R) :=
    r_al (r_ml (r_al (r_ml hΔ2 (by decide))) hcoefNN)
  have hEcycLe := rat_div_le_div_of_nonneg_right hnumLe h1cPos
  unfold bwenCycleFactorQ l0LeafECyc bwenCycleRatioC
  dsimp only [β', w, c] at hcon hEcycLe ⊢
  exact r_tr hcon (r_al hEcycLe)

/-- Geometric induction step across sweeps of `bwen_l0_vsolv_leaf_ccd`. -/
public theorem leaf_ccd_geom_step {p : Nat} {ρMin L H0 E d0 d1 : Rat} {k : Nat}
    (hρPos : 0 < ρMin) (hPrev : d0 ≤ ratPow (bwenCycleFactorQ p ρMin L) k * H0 +
      E / (1 - bwenCycleFactorQ p ρMin L))
    (hStep : d1 ≤ bwenCycleFactorQ p ρMin L * d0 + E) :
    d1 ≤ ratPow (bwenCycleFactorQ p ρMin L) (k + 1) * H0 +
      E / (1 - bwenCycleFactorQ p ρMin L) := by
  let c := bwenCycleRatioC p ρMin L
  have hcNN : 0 ≤ c := rat_div_nonneg
    (r_mn (r_mn (by decide) Rat.natCast_nonneg) (ratSq_nonneg L)) (rat_mul_pos hρPos hρPos)
  have h1cPos : 0 < 1 + c := rat_lt_of_lt_of_le (by decide) (r_le_add_r hcNN)
  let q := bwenCycleFactorQ p ρMin L
  have hqNN : 0 ≤ q := rat_div_nonneg hcNN h1cPos
  have h1subq : 1 - q = 1 / (1 + c) := by
    dsimp only [q, bwenCycleFactorQ]
    have h1 : (1 : Rat) = (1 + c) / (1 + c) := (r_div_self (Rat.ne_of_gt h1cPos)).symm
    conv => lhs; lhs; rw [h1]
    rw [r_div_sub_div, Rat.add_sub_cancel]
  have h1qNe : 1 - q ≠ 0 := Rat.ne_of_gt (h1subq ▸ rat_div_pos (by decide) h1cPos)
  have hident : q * (E / (1 - q)) + E = E / (1 - q) := by
    have hm : q * (E / (1 - q)) = (q * E) / (1 - q) := by
      rw [Rat.div_def, Rat.div_def, Rat.mul_assoc]
    have hE : E = ((1 - q) * E) / (1 - q) := by
      rw [Rat.mul_comm (1 - q) E, r_mul_div_cancel h1qNe]
    rw [hm]; conv => lhs; rhs; rw [hE]
    rw [r_div_add_div, ← Rat.add_mul, Rat.add_comm q (1 - q), Rat.sub_add_cancel, Rat.one_mul]
  have hm := r_ml hPrev hqNN
  rw [Rat.mul_add, ← Rat.mul_assoc] at hm
  have h2 := r_tr hStep (r_ar (c := E) hm)
  rw [Rat.add_assoc, hident] at h2
  rw [ratPow_succ]; exact h2

#assert_std3 rn_dot_step
#assert_std3 rn_dot_finish
#assert_std3 rn_refresh_step
#assert_std3 rn_refresh_skip
#assert_std3 rn_refresh_finish
#assert_std3 l0LeafDriftBound_le_max
#assert_std3 leaf_ccd_coord_curv_g_prox
#assert_std3 leaf_ccd_res_update_step
#assert_std3 leaf_ccd_cycle_contraction
#assert_std3 leaf_ccd_geom_step

end LeanQbe.T.Examples.NumOpt.Proofs.L0Solver.LeafCcdMath
