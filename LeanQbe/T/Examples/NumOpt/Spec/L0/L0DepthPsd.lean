/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.NumOpt.Spec.L0.L0El0psTricks
public import LeanQbe.T.Examples.NumOpt.Spec.L0.L0ObbtSoundness
public import LeanQbe.T.Examples.NumOpt.Spec.MixedPrecCert
public import LeanQbe.T.Examples.NumOpt.Interval.Float64ModelBridge1
import LeanQbe.T.Examples.NumOpt.Spec.ArchimedeanGrind
import Init.Grind
meta import LeanQbe.T.Native.Std3Guard

/-!
# `NumOpt.Spec.L0DepthPsd`: Tier-0 Subspace SDD AM–GM Depth-Triggered PSD Lifting (`<= std3`)

Pure Tier-0 (`Init`-only, `0` Mathlib, `<= std3`, `0` sorry, over `ℚ` and EVERY
`[ArchimedeanField R]`) soundness theory for Upgrade 1B (`T2b_DepthPSD`):
1. **Subspace Zero-Leakage Identity & Subtree Monotonicity**:
   For sorted injective `cols : Fin m → Fin p` and `β` supported on `cols`,
   `X β = X_S β_S` and `‖y - X β‖₂² = ‖y‖₂² - 2 ⟨X_Sᵀ y, β_S⟩ + β_Sᵀ (X_Sᵀ X_S) β_S`
   (zero cross-block leakage), preserved across all `FIXED0`-monotone descendants.
2. **SDD AM–GM PSD Matrix Inequality & Outward-Rounded SDD PSD Split**:
   Via `(x_a ± x_b)² ≥ 0`, `∑_a ∑_b E a b * x a * x b ≥ - ∑_a rowErr e a * (x a)²` whenever
   `|E a b| ≤ e a b` and `e a b = e b a`, yielding
   `xᵀ G_S x + ∑_a ρ_{cols a} x_a² ≥ ‖Lᵀ x‖₂² + ∑_a ρ_eff_a x_a²`.
3. **Fenchel Completion-of-the-Square Single-Cut & Multi-Cut Lifted Dual Lower Bound**:
   For any `η : Fin m → R` (and any `T`-cut dyadic `2^48` convex combination `∑_t w_t = 1`),
   produces `(bar_fit, bar_C)` satisfying the exact `UnifiedProb` coordinate-conjugate
   precondition consumed by `l0c1_eval_cj_top` and `l0c1_apply_screen_ops` (unifying
   `OP_PSD_PRUNE`, `OP_PSD_MC_PRUNE`, and `OP_PSD_SCREEN` `FIX0`/`FIX1`/`MP_COMP`/`MP_DOM0`).
4. **Outward-Rounded `iv64` Bridge Lemmas & `R1 P1-5` `rb_hi` Monotonicity**:
   Exact `BitVec 64` / `Rat` interval bridges for `d_lo/d_hi/e_ab`, `r_eff`, `a_lo/a_hi`,
   `fit_lo`, `halfConjHi` / `coordConjHiWithRho` `ρ`-antitonicity, and `l0c1_coord_conj_hi_rho`
   `rb_hi = f64_mul_hi` soundness.
-/

set_option autoImplicit false

universe u

namespace LeanQbe.T.Examples.NumOpt.Spec

open ArchimedeanField
open scoped ArchimedeanGrind

/-! ## 0. Private Algebraic Helpers -/

private theorem rat_half_two_psd : (1 / 2 : Rat) * 2 = 1 := by grind

private theorem ofRat_half_two_psd {R : Type u} [ArchimedeanField R] :
    ofRat (R := R) (1 / 2) * ofRat 2 = ofRat 1 := by
  rw [← ofRat_mul]; exact congrArg ofRat rat_half_two_psd

private theorem finSumR_mul_right {R : Type u} [ArchimedeanField R] {n : Nat}
    (f : Fin n → R) (c : R) :
    finSumR (fun i => f i * c) = finSumR f * c := by
  rw [finSumR_congr (g := fun i => c * f i) (fun i => mul_comm (f i) c),
    finSumR_mul_left, mul_comm]

private theorem finSum_mul_right {n : Nat} (f : Fin n → Rat) (c : Rat) :
    finSum (fun i => f i * c) = finSum f * c := by
  rw [finSum_congr (g := fun i => c * f i) (fun i => Rat.mul_comm (f i) c),
    finSum_mul_left, Rat.mul_comm]

private theorem half_le_of_two_mul_le {R : Type u} [ArchimedeanField R] {a b : R}
    (h : ofRat 2 * a ≤ ofRat 2 * b) : a ≤ b := by
  have hm := mul_le_mul_of_nonneg_left h (le_of_lt (ofRat_half_pos (R := R)))
  rw [← mul_assoc, ← mul_assoc, ofRat_half_two_psd, one_mul, one_mul] at hm
  exact hm

private theorem amgm_pair_R {R : Type u} [ArchimedeanField R] {c e u v : R}
    (hlo : -e ≤ c) (hhi : c ≤ e) :
    -(e * (sqR u + sqR v)) ≤ ofRat 2 * (c * u * v) := by
  have he : (0 : R) ≤ e := by grind
  rcases le_total (0 : R) (u * v) with huv | huv
  · have h1 : (-e) * (u * v) ≤ c * (u * v) := mul_le_mul_of_nonneg_right hlo huv
    have hsq : (0 : R) ≤ sqR (u - v) := sq_nonneg (u - v)
    have h2 : ofRat 2 * (u * v) ≤ sqR u + sqR v := by unfold sqR at hsq ⊢; grind
    have h3 : e * (ofRat 2 * (u * v)) ≤ e * (sqR u + sqR v) :=
      mul_le_mul_of_nonneg_left h2 he
    have h4 : ofRat 2 * ((-e) * (u * v)) ≤ ofRat 2 * (c * (u * v)) :=
      mul_le_mul_of_nonneg_left h1 (le_of_lt ofRat_two_pos)
    grind
  · have hnuv : (0 : R) ≤ -(u * v) := by grind
    have h1 : c * (-(u * v)) ≤ e * (-(u * v)) := mul_le_mul_of_nonneg_right hhi hnuv
    have hsq : (0 : R) ≤ sqR (u + v) := sq_nonneg (u + v)
    have h2 : ofRat 2 * (-(u * v)) ≤ sqR u + sqR v := by unfold sqR at hsq ⊢; grind
    have h3 : e * (ofRat 2 * (-(u * v))) ≤ e * (sqR u + sqR v) :=
      mul_le_mul_of_nonneg_left h2 he
    have h4 : ofRat 2 * (c * (-(u * v))) ≤ ofRat 2 * (e * (-(u * v))) :=
      mul_le_mul_of_nonneg_left h1 (le_of_lt ofRat_two_pos)
    grind

private theorem rat_le_max_left_psd (a b : Rat) : a ≤ max a b := by
  change a ≤ if a ≤ b then b else a; split <;> grind

private theorem rat_le_max_right_psd (a b : Rat) : b ≤ max a b := by
  change b ≤ if a ≤ b then b else a; split <;> grind

private theorem right_distrib_sub {R : Type u} [ArchimedeanField R] (a b c : R) :
    (a - b) * c = a * c - b * c := by
  rw [sub_eq_add_neg, right_distrib, neg_mul, ← sub_eq_add_neg]

private theorem halfConj_fenchel_ineq_quad_R {R : Type u} [ArchimedeanField R]
    {c bar_c rho x : R} (hrho : 0 < rho) (hc : c ≤ bar_c) (hx : 0 ≤ x) :
    c * x - (rho / ofRat 2) * sqR x ≤ sqR bar_c / (ofRat 2 * rho) := by
  have h2rho : (0 : R) < ofRat 2 * rho := mul_pos ofRat_two_pos hrho
  have h2ne : ofRat (R := R) 2 ≠ 0 := by have := ofRat_two_pos (R := R); grind
  have h2rne : ofRat (R := R) 2 * rho ≠ 0 := by grind
  have hsq : (0 : R) ≤ sqR (rho * x - bar_c) := sq_nonneg _
  have h1 : (0 : R) ≤ sqR (rho * x - bar_c) / (ofRat 2 * rho) := div_nonneg hsq h2rho
  have halg : (sqR (rho * x - bar_c) / (ofRat 2 * rho)) * (ofRat 2 * rho) =
      ((rho / ofRat 2) * sqR x + sqR bar_c / (ofRat 2 * rho) - bar_c * x) * (ofRat 2 * rho) := by
    rw [div_mul_cancel h2rne, right_distrib_sub, right_distrib]
    have ht1 : (rho / ofRat 2) * sqR x * (ofRat 2 * rho) = rho * rho * sqR x := by
      have ha : (rho / ofRat 2) * ofRat 2 = rho := div_mul_cancel h2ne
      calc (rho / ofRat 2) * sqR x * (ofRat 2 * rho)
          = ((rho / ofRat 2) * ofRat 2) * (rho * sqR x) := by grind
        _ = rho * (rho * sqR x) := by rw [ha]
        _ = rho * rho * sqR x := by grind
    have ht2 : (sqR bar_c / (ofRat 2 * rho)) * (ofRat 2 * rho) = sqR bar_c :=
      div_mul_cancel h2rne
    rw [ht1, ht2]; unfold sqR; grind
  have heq : sqR (rho * x - bar_c) / (ofRat 2 * rho) =
      (rho / ofRat 2) * sqR x + sqR bar_c / (ofRat 2 * rho) - bar_c * x :=
    mul_right_cancel h2rne halg
  have hm : c * x ≤ bar_c * x := mul_le_mul_of_nonneg_right hc hx
  rw [heq] at h1; grind

private theorem halfConj_fenchel_ineq_lo_R {R : Type u} [ArchimedeanField R]
    {c bar_c rho a x : R} (hrho : 0 ≤ rho) (hc : c ≤ bar_c) (ha : 0 ≤ a)
    (hax : a ≤ x) (hslope : bar_c ≤ rho * a) :
    c * x - (rho / ofRat 2) * sqR x ≤ bar_c * a - (rho / ofRat 2) * sqR a := by
  have hx : (0 : R) ≤ x := le_trans ha hax
  have h1 : c * x ≤ bar_c * x := mul_le_mul_of_nonneg_right hc hx
  have h2 : (bar_c - rho * a) * (x - a) ≤ 0 := by
    have := mul_nonneg (by grind : (0 : R) ≤ rho * a - bar_c) (by grind : (0 : R) ≤ x - a); grind
  have h3 : (0 : R) ≤ (rho / ofRat 2) * sqR (x - a) :=
    mul_nonneg (div_nonneg hrho ofRat_two_pos) (sq_nonneg _)
  have h2ne : ofRat (R := R) 2 ≠ 0 := by have := ofRat_two_pos (R := R); grind
  have halg : ((bar_c * x - (rho / ofRat 2) * sqR x) - (bar_c * a - (rho / ofRat 2) * sqR a)) *
      ofRat 2 = ((bar_c - rho * a) * (x - a) - (rho / ofRat 2) * sqR (x - a)) * ofRat 2 := by
    have hmul : ∀ t : R, (rho / ofRat 2) * t * ofRat 2 = rho * t := fun t => by
      calc (rho / ofRat 2) * t * ofRat 2 = ((rho / ofRat 2) * ofRat 2) * t := by grind
        _ = rho * t := by rw [div_mul_cancel h2ne]
    rw [right_distrib_sub, right_distrib_sub, right_distrib_sub, right_distrib_sub,
      hmul, hmul, hmul]
    unfold sqR; grind
  have heq := mul_right_cancel h2ne halg
  grind

private theorem halfConj_fenchel_ineq_hi_R {R : Type u} [ArchimedeanField R]
    {c bar_c rho b x : R} (hrho : 0 ≤ rho) (hc : c ≤ bar_c) (hx : 0 ≤ x)
    (hxb : x ≤ b) (hslope : rho * b ≤ bar_c) :
    c * x - (rho / ofRat 2) * sqR x ≤ bar_c * b - (rho / ofRat 2) * sqR b := by
  have h1 : c * x ≤ bar_c * x := mul_le_mul_of_nonneg_right hc hx
  have h2 : (0 : R) ≤ (bar_c - rho * b) * (b - x) :=
    mul_nonneg (by grind : (0 : R) ≤ bar_c - rho * b) (by grind : (0 : R) ≤ b - x)
  have h3 : (0 : R) ≤ (rho / ofRat 2) * sqR (b - x) :=
    mul_nonneg (div_nonneg hrho ofRat_two_pos) (sq_nonneg _)
  have h2ne : ofRat (R := R) 2 ≠ 0 := by have := ofRat_two_pos (R := R); grind
  have halg : ((bar_c * b - (rho / ofRat 2) * sqR b) - (bar_c * x - (rho / ofRat 2) * sqR x)) *
      ofRat 2 = ((bar_c - rho * b) * (b - x) + (rho / ofRat 2) * sqR (b - x)) * ofRat 2 := by
    have hmul : ∀ t : R, (rho / ofRat 2) * t * ofRat 2 = rho * t := fun t => by
      calc (rho / ofRat 2) * t * ofRat 2 = ((rho / ofRat 2) * ofRat 2) * t := by grind
        _ = rho * t := by rw [div_mul_cancel h2ne]
    rw [right_distrib_sub, right_distrib_sub, right_distrib_sub, right_distrib,
      hmul, hmul, hmul]
    unfold sqR; grind
  have heq := mul_right_cancel h2ne halg
  grind

private theorem absR_rat_eq (q : Rat) : absR (R := Rat) q = q.abs :=
  (ofRat_abs (R := Rat) q).symm

/-! ## 1. Subspace Zero-Leakage Identity & Subtree Monotonicity (`ℚ` & `[ArchimedeanField R]`) -/

/-- Strictly increasing subspace column index map `cols : Fin m → Fin p`. -/
@[expose] public def SortedCols {m p : Nat} (cols : Fin m → Fin p) : Prop :=
  ∀ a b : Fin m, a.val < b.val → (cols a).val < (cols b).val

/-- Support containment over `ℚ`: `β` vanishes outside `range(cols)`. -/
@[expose] public def SupportedOnCols {m p : Nat} (cols : Fin m → Fin p) (β : RVec p) : Prop :=
  ∀ j : Fin p, (∀ a : Fin m, cols a ≠ j) → β j = 0

/-- Support containment over any `[ArchimedeanField R]`: `β` vanishes outside `range(cols)`. -/
@[expose] public def SupportedOnColsR {R : Type u} [ArchimedeanField R] {m p : Nat}
    (cols : Fin m → Fin p) (β : Fin p → R) : Prop :=
  ∀ j : Fin p, (∀ a : Fin m, cols a ≠ j) → β j = 0

/-- Restriction `β_S : Fin m → Rat` of `β` to subspace `cols`. -/
@[expose] public def subVec {m p : Nat} (cols : Fin m → Fin p) (β : RVec p) : RVec m :=
  fun a => β (cols a)

/-- Restriction `β_S : Fin m → R` of `β` to subspace `cols`. -/
@[expose] public def subVecR {R : Type u} [ArchimedeanField R] {m p : Nat}
    (cols : Fin m → Fin p) (β : Fin p → R) : Fin m → R :=
  fun a => β (cols a)

/-- Restricted matrix-vector product `(X_S β_S)_i = ∑_a X_{i, cols a} β_{cols a}` over `ℚ`. -/
@[expose] public def subMatVec {n m p : Nat} (cols : Fin m → Fin p)
    (X : Fin n → Fin p → Rat) (βS : RVec m) : RVec n :=
  fun i => finSum fun a => X i (cols a) * βS a

/-- Restricted matrix-vector product `(X_S β_S)_i` over `[ArchimedeanField R]`. -/
@[expose] public def subMatVecR {R : Type u} [ArchimedeanField R] {n m p : Nat}
    (cols : Fin m → Fin p) (X : Fin n → Fin p → R) (βS : Fin m → R) : Fin n → R :=
  fun i => finSumR fun a => X i (cols a) * βS a

/-- Subspace Gram matrix `G_S = X_Sᵀ X_S` over `ℚ`: `G_S a b = ⟨X_{cols a}, X_{cols b}⟩`. -/
@[expose] public def subGram {n m p : Nat} (cols : Fin m → Fin p)
    (X : Fin n → Fin p → Rat) : Fin m → Fin m → Rat :=
  fun a b => finSum fun i => X i (cols a) * X i (cols b)

/-- Subspace Gram matrix `G_S = X_Sᵀ X_S` over `[ArchimedeanField R]`. -/
@[expose] public def subGramR {R : Type u} [ArchimedeanField R] {n m p : Nat}
    (cols : Fin m → Fin p) (X : Fin n → Fin p → R) : Fin m → Fin m → R :=
  fun a b => finSumR fun i => X i (cols a) * X i (cols b)

/-- Subspace correlation vector `(X_Sᵀ y)_a = ⟨X_{cols a}, y⟩` over `ℚ`. -/
@[expose] public def subXty {n m p : Nat} (cols : Fin m → Fin p)
    (X : Fin n → Fin p → Rat) (y : RVec n) : RVec m :=
  fun a => finSum fun i => X i (cols a) * y i

/-- Subspace correlation vector `(X_Sᵀ y)_a = ⟨X_{cols a}, y⟩` over `[ArchimedeanField R]`. -/
@[expose] public def subXtyR {R : Type u} [ArchimedeanField R] {n m p : Nat}
    (cols : Fin m → Fin p) (X : Fin n → Fin p → R) (y : Fin n → R) : Fin m → R :=
  fun a => finSumR fun i => X i (cols a) * y i

/-- Subspace coverage of a `NodeState` assignment: `{j : assign j ≠ .fixed0} ⊆ range(cols)`. -/
@[expose] public def SubspaceCoversAssign {m p : Nat} (cols : Fin m → Fin p)
    (assign : Fin p → NodeState) : Prop :=
  ∀ j : Fin p, assign j ≠ .fixed0 → ∃ a : Fin m, cols a = j

/-- Subspace coverage of a raw `L0C1` byte assignment (`1#8 = L0C1_FIXED0`):
`{j : raw j ≠ 1#8} ⊆ range(cols)`. -/
@[expose] public def SubspaceCoversRaw {m p : Nat} (cols : Fin m → Fin p)
    (raw : Fin p → BitVec 8) : Prop :=
  ∀ j : Fin p, raw j ≠ 1#8 → ∃ a : Fin m, cols a = j

public section

/-- Strictly sorted column indices are injective. -/
public theorem sortedCols_injective {m p : Nat} {cols : Fin m → Fin p}
    (hsort : SortedCols cols) : Function.Injective cols := by
  intro a b hab
  by_cases hlt : a.val < b.val
  · have := hsort a b hlt; rw [hab] at this; omega
  · by_cases hgt : b.val < a.val
    · have := hsort b a hgt; rw [hab] at this; omega
    · exact Fin.ext (by omega)

/-- Exact zero-leakage sum compression over `[ArchimedeanField R]`:
for injective `cols` and any `f : Fin p → R` vanishing outside `range(cols)`,
`∑_{j : Fin p} f j = ∑_{a : Fin m} f (cols a)`. -/
public theorem finSumR_eq_subSum_of_supp {R : Type u} [ArchimedeanField R] {m p : Nat}
    {cols : Fin m → Fin p} (hinj : Function.Injective cols) (f : Fin p → R)
    (hsupp : ∀ j : Fin p, (∀ a : Fin m, cols a ≠ j) → f j = 0) :
    finSumR f = finSumR (fun a : Fin m => f (cols a)) := by
  have h1 : finSumR (fun a : Fin m => f (cols a)) =
      finSumR (fun a : Fin m => finSumR (fun j : Fin p => if j = cols a then f j else 0)) := by
    refine finSumR_congr fun a => ?_
    have hite := finSumR_ite_eq (R := R) (cols a) (f (cols a))
    rw [← hite]; refine finSumR_congr fun j => ?_
    by_cases hj : j = cols a
    · subst hj; simp
    · simp [hj]
  rw [h1, finSumR_swap]
  refine finSumR_congr fun j => ?_
  by_cases hex : ∃ a : Fin m, cols a = j
  · rcases hex with ⟨a0, ha0⟩
    have huniq : finSumR (fun a : Fin m => if j = cols a then f j else 0) =
        finSumR (fun a : Fin m => if a = a0 then f j else 0) := by
      refine finSumR_congr fun a => ?_
      by_cases ha : a = a0
      · subst ha; simp [ha0]
      · have hne : j ≠ cols a := fun h => ha (hinj (h.symm.trans ha0.symm))
        simp [ha, hne]
    rw [huniq, finSumR_ite_eq]
  · have hall : ∀ a : Fin m, cols a ≠ j := fun a h => hex ⟨a, h⟩
    have hfz := hsupp j hall
    have hz : finSumR (fun a : Fin m => if j = cols a then f j else 0) = 0 := by
      rw [finSumR_congr (g := fun _ => (0 : R)) (fun a => by
        have hne : j ≠ cols a := fun h => hall a h.symm
        simp [hne]), finSumR_zero]
    rw [hz, hfz]

/-- Exact zero-leakage sum compression over `ℚ`. -/
public theorem finSum_eq_subSum_of_supp {m p : Nat} {cols : Fin m → Fin p}
    (hinj : Function.Injective cols) (f : Fin p → Rat)
    (hsupp : ∀ j : Fin p, (∀ a : Fin m, cols a ≠ j) → f j = 0) :
    finSum f = finSum (fun a : Fin m => f (cols a)) :=
  finSumR_eq_subSum_of_supp (R := Rat) hinj f hsupp

/-- **Subspace Zero-Leakage Matrix-Vector Identity (`[ArchimedeanField R]`):**
For sorted injective `cols` and `β` supported on `cols`, `X β = X_S β_S`. -/
public theorem subspace_matVec_eq_zero_leakage_R {R : Type u} [ArchimedeanField R] {n m p : Nat}
    {cols : Fin m → Fin p} (hsort : SortedCols cols) (X : Fin n → Fin p → R)
    {β : Fin p → R} (hsupp : SupportedOnColsR cols β) (i : Fin n) :
    finSumR (fun j : Fin p => X i j * β j) = subMatVecR cols X (subVecR cols β) i :=
  finSumR_eq_subSum_of_supp (sortedCols_injective hsort) (fun j => X i j * β j)
    fun j hj => by rw [hsupp j hj, mul_zero]

/-- **Subspace Zero-Leakage Matrix-Vector Identity (`ℚ`):** `X β = X_S β_S`. -/
public theorem subspace_matVec_eq_zero_leakage {n m p : Nat}
    {cols : Fin m → Fin p} (hsort : SortedCols cols) (X : Fin n → Fin p → Rat)
    {β : RVec p} (hsupp : SupportedOnCols cols β) (i : Fin n) :
    finSum (fun j : Fin p => X i j * β j) = subMatVec cols X (subVec cols β) i :=
  subspace_matVec_eq_zero_leakage_R (R := Rat) hsort X hsupp i

/-- **Subspace Zero-Leakage Residual Norm Identity (`[ArchimedeanField R]`, `<= std3`):**
For sorted injective `cols` and `β` supported on `cols`:
`‖y - X β‖₂² = ‖y‖₂² - 2 ⟨X_Sᵀ y, β_S⟩ + β_Sᵀ (X_Sᵀ X_S) β_S` (zero cross-block leakage!). -/
public theorem subspace_res_normSq_zero_leakage_R {R : Type u} [ArchimedeanField R] {n m p : Nat}
    {cols : Fin m → Fin p} (hsort : SortedCols cols)
    (X : Fin n → Fin p → R) (y : Fin n → R)
    {β : Fin p → R} (hsupp : SupportedOnColsR cols β) :
    normSqR (fun i => y i - finSumR (fun j : Fin p => X i j * β j)) =
      normSqR y - ofRat 2 * dotR (subXtyR cols X y) (subVecR cols β) +
        finSumR (fun a : Fin m => finSumR (fun b : Fin m =>
          subGramR cols X a b * β (cols a) * β (cols b))) := by
  let xβ := subMatVecR cols X (subVecR cols β)
  have hmv : normSqR (fun i => y i - finSumR (fun j : Fin p => X i j * β j)) =
      normSqR (fun i => y i - xβ i) := by
    unfold normSqR
    exact finSumR_congr fun i => by
      dsimp only; rw [subspace_matVec_eq_zero_leakage_R hsort X hsupp i]
  rw [hmv]
  have hexp : normSqR (fun i => y i - xβ i) =
      normSqR y - ofRat 2 * dotR y xβ + normSqR xβ := by
    unfold normSqR dotR sqR
    have h1 : finSumR (fun i => (y i - xβ i) * (y i - xβ i)) =
        finSumR (fun i => y i * y i + ((-ofRat 2) * (y i * xβ i) + xβ i * xβ i)) :=
      finSumR_congr fun i => by grind
    rw [h1, finSumR_add, finSumR_add, finSumR_mul_left]; grind
  have hcross : dotR y xβ = dotR (subXtyR cols X y) (subVecR cols β) := by
    unfold dotR subXtyR subVecR
    dsimp only [xβ]; unfold subMatVecR subVecR
    have h1 : finSumR (fun i => y i * finSumR (fun a => X i (cols a) * β (cols a))) =
        finSumR (fun i => finSumR (fun a => X i (cols a) * y i * β (cols a))) := by
      refine finSumR_congr fun i => ?_
      rw [← finSumR_mul_left]; exact finSumR_congr fun a => by grind
    rw [h1, finSumR_swap]
    exact finSumR_congr fun a => finSumR_mul_right _ _
  have hgram : normSqR xβ = finSumR (fun a : Fin m => finSumR (fun b : Fin m =>
      subGramR cols X a b * β (cols a) * β (cols b))) := by
    unfold normSqR sqR subGramR
    dsimp only [xβ]; unfold subMatVecR subVecR
    have h1 : finSumR (fun i =>
          finSumR (fun a => X i (cols a) * β (cols a)) *
          finSumR (fun b => X i (cols b) * β (cols b))) =
        finSumR (fun i => finSumR (fun a => finSumR (fun b =>
          X i (cols a) * X i (cols b) * β (cols a) * β (cols b)))) := by
      refine finSumR_congr fun i => ?_
      rw [← finSumR_mul_right]
      refine finSumR_congr fun a => ?_
      rw [← finSumR_mul_left]
      exact finSumR_congr fun b => by grind
    rw [h1, finSumR_swap]
    refine finSumR_congr fun a => ?_
    rw [finSumR_swap]
    refine finSumR_congr fun b => ?_
    rw [← finSumR_mul_right, ← finSumR_mul_right]
  rw [hexp, hcross, hgram]

/-- **Subspace Zero-Leakage Residual Norm Identity (`ℚ`, `<= std3`):**
`‖y - X β‖₂² = ‖y‖₂² - 2 ⟨X_Sᵀ y, β_S⟩ + β_Sᵀ (X_Sᵀ X_S) β_S`. -/
public theorem subspace_res_normSq_zero_leakage {n m p : Nat}
    {cols : Fin m → Fin p} (hsort : SortedCols cols)
    (X : Fin n → Fin p → Rat) (y : RVec n)
    {β : RVec p} (hsupp : SupportedOnCols cols β) :
    normSq (vecSub y (fun i => finSum fun j : Fin p => X i j * β j)) =
      normSq y - 2 * dot (subXty cols X y) (subVec cols β) +
        finSum (fun a : Fin m => finSum (fun b : Fin m =>
          subGram cols X a b * β (cols a) * β (cols b))) :=
  subspace_res_normSq_zero_leakage_R (R := Rat) hsort X y hsupp

/-- **Subtree Monotonicity (`NodeState`, `[ArchimedeanField R]`, `<= std3`):**
If ancestor `assign_u` is covered by `cols` and descendant `assign_v` preserves all `FIXED0`
coordinates of `assign_u`, then `assign_v` is also covered by `cols` and EVERY `β` consistent
with `assign_v` is supported on `cols`! -/
public theorem subspace_subtree_fixed0_mono_R {R : Type u} [ArchimedeanField R] {m p : Nat}
    {cols : Fin m → Fin p} {assign_u assign_v : Fin p → NodeState}
    (hcov : SubspaceCoversAssign cols assign_u)
    (hmono : ∀ j : Fin p, assign_u j = .fixed0 → assign_v j = .fixed0) :
    SubspaceCoversAssign cols assign_v ∧
    ∀ β : Fin p → R, (∀ j : Fin p, assign_v j = .fixed0 → β j = 0) →
      SupportedOnColsR cols β := by
  have hcovV : SubspaceCoversAssign cols assign_v := fun j hj =>
    hcov j (fun hu0 => hj (hmono j hu0))
  refine ⟨hcovV, fun β hβ j hnot => ?_⟩
  by_cases hv : assign_v j = .fixed0
  · exact hβ j hv
  · rcases hcovV j hv with ⟨a, ha⟩
    exact False.elim (hnot a ha)

/-- **Subtree Monotonicity (`NodeState`, `ℚ`, `<= std3`):** -/
public theorem subspace_subtree_fixed0_mono {m p : Nat}
    {cols : Fin m → Fin p} {assign_u assign_v : Fin p → NodeState}
    (hcov : SubspaceCoversAssign cols assign_u)
    (hmono : ∀ j : Fin p, assign_u j = .fixed0 → assign_v j = .fixed0) :
    SubspaceCoversAssign cols assign_v ∧
    ∀ β : RVec p, Consistent assign_v β → SupportedOnCols cols β := by
  have h := subspace_subtree_fixed0_mono_R (R := Rat) hcov hmono
  exact ⟨h.1, fun β hcons => h.2 β (fun j hv => (hcons j).1 hv)⟩

/-- **Subtree Monotonicity (`L0C1` raw `BitVec 8` assignments with `1#8 = FIXED0`,
`[ArchimedeanField R]`):** -/
public theorem subspace_subtree_raw_fixed0_mono_R {R : Type u} [ArchimedeanField R] {m p : Nat}
    {cols : Fin m → Fin p} {raw_u raw_v : Fin p → BitVec 8}
    (hcov : SubspaceCoversRaw cols raw_u)
    (hmono : ∀ j : Fin p, raw_u j = 1#8 → raw_v j = 1#8) :
    SubspaceCoversRaw cols raw_v ∧
    ∀ β : Fin p → R, (∀ j : Fin p, raw_v j = 1#8 → β j = 0) →
      SupportedOnColsR cols β := by
  have hcovV : SubspaceCoversRaw cols raw_v := fun j hj =>
    hcov j (fun hu0 => hj (hmono j hu0))
  refine ⟨hcovV, fun β hβ j hnot => ?_⟩
  by_cases hv : raw_v j = 1#8
  · exact hβ j hv
  · rcases hcovV j hv with ⟨a, ha⟩
    exact False.elim (hnot a ha)

/-- **Subtree Monotonicity (`L0C1` raw `BitVec 8` assignments, `ℚ`):** -/
public theorem subspace_subtree_raw_fixed0_mono {m p : Nat}
    {cols : Fin m → Fin p} {raw_u raw_v : Fin p → BitVec 8}
    (hcov : SubspaceCoversRaw cols raw_u)
    (hmono : ∀ j : Fin p, raw_u j = 1#8 → raw_v j = 1#8) :
    SubspaceCoversRaw cols raw_v ∧
    ∀ β : RVec p, (∀ j : Fin p, raw_v j = 1#8 → β j = 0) →
      SupportedOnCols cols β :=
  subspace_subtree_raw_fixed0_mono_R (R := Rat) hcov hmono

end

/-! ## 2. SDD AM–GM PSD Matrix Inequality & Outward-Rounded SDD PSD Split -/

/-- Row-sum error bound `rowErr e a = ∑_b e a b` over `ℚ`. -/
@[expose] public def rowErr {m : Nat} (e : Fin m → Fin m → Rat) (a : Fin m) : Rat :=
  finSum fun b => e a b

/-- Row-sum error bound `rowErrR e a = ∑_b e a b` over `[ArchimedeanField R]`. -/
@[expose] public def rowErrR {R : Type u} [ArchimedeanField R] {m : Nat}
    (e : Fin m → Fin m → R) (a : Fin m) : R :=
  finSumR fun b => e a b

/-- Matrix product `(L Lᵀ)_{a b} = ∑_k L a k * L b k` over `ℚ`. -/
@[expose] public def matMulT {m : Nat} (L : Fin m → Fin m → Rat) (a b : Fin m) : Rat :=
  finSum fun k => L a k * L b k

/-- Matrix product `(L Lᵀ)_{a b} = ∑_k L a k * L b k` over `[ArchimedeanField R]`. -/
@[expose] public def matMulTR {R : Type u} [ArchimedeanField R] {m : Nat}
    (L : Fin m → Fin m → R) (a b : Fin m) : R :=
  finSumR fun k => L a k * L b k

/-- Transpose matrix-vector product `(Lᵀ x)_k = ∑_a L a k * x a` over `ℚ`. -/
@[expose] public def matTVec {m : Nat} (L : Fin m → Fin m → Rat) (x : RVec m) : RVec m :=
  fun k => finSum fun a => L a k * x a

/-- Transpose matrix-vector product `(Lᵀ x)_k = ∑_a L a k * x a` over `[ArchimedeanField R]`. -/
@[expose] public def matTVecR {R : Type u} [ArchimedeanField R] {m : Nat}
    (L : Fin m → Fin m → R) (x : Fin m → R) : Fin m → R :=
  fun k => finSumR fun a => L a k * x a

/-- Forward matrix-vector product `(L η)_a = ∑_k L a k * η k` over `ℚ`. -/
@[expose] public def matVecM {m : Nat} (L : Fin m → Fin m → Rat) (η : RVec m) : RVec m :=
  fun a => finSum fun k => L a k * η k

/-- Forward matrix-vector product `(L η)_a = ∑_k L a k * η k` over `[ArchimedeanField R]`. -/
@[expose] public def matVecMR {R : Type u} [ArchimedeanField R] {m : Nat}
    (L : Fin m → Fin m → R) (η : Fin m → R) : Fin m → R :=
  fun a => finSumR fun k => L a k * η k

/-- Lower-triangular matrix predicate over `ℚ`: `L a k = 0` for `k > a`. -/
@[expose] public def IsLowerTri {m : Nat} (L : Fin m → Fin m → Rat) : Prop :=
  ∀ a k : Fin m, a.val < k.val → L a k = 0

/-- Lower-triangular matrix predicate over `[ArchimedeanField R]`: `L a k = 0` for `k > a`. -/
@[expose] public def IsLowerTriR {R : Type u} [ArchimedeanField R] {m : Nat}
    (L : Fin m → Fin m → R) : Prop :=
  ∀ a k : Fin m, a.val < k.val → L a k = 0

public section

/-- Lower-triangular `(L Lᵀ)_{a b}` truncates to `k ≤ min(a, b)`. -/
public theorem lowerTri_matMulT_trunc {m : Nat} {L : Fin m → Fin m → Rat}
    (hL : IsLowerTri L) (a b : Fin m) :
    matMulT L a b =
      finSum (fun k : Fin m => if k.val ≤ min a.val b.val then L a k * L b k else 0) :=
  finSum_congr fun k => by
    by_cases hk : k.val ≤ min a.val b.val
    · simp [hk]
    · simp only [hk, ↓reduceIte]
      by_cases ha : a.val < k.val
      · rw [hL a k ha]; grind
      · have hb : b.val < k.val := by omega
        rw [hL b k hb]; grind

/-- Lower-triangular `(L η)_a` truncates to `k ≤ a`. -/
public theorem lowerTri_matVecM_trunc {m : Nat} {L : Fin m → Fin m → Rat}
    (hL : IsLowerTri L) (η : RVec m) (a : Fin m) :
    matVecM L η a = finSum (fun k : Fin m => if k.val ≤ a.val then L a k * η k else 0) :=
  finSum_congr fun k => by
    by_cases hk : k.val ≤ a.val
    · simp [hk]
    · simp only [hk, ↓reduceIte]
      rw [hL a k (by omega)]; grind

private theorem matMulTR_quad_eq_normSqR {R : Type u} [ArchimedeanField R] {m : Nat}
    (L : Fin m → Fin m → R) (x : Fin m → R) :
    finSumR (fun a : Fin m => finSumR (fun b : Fin m => matMulTR L a b * x a * x b)) =
      normSqR (matTVecR L x) := by
  unfold matMulTR normSqR matTVecR sqR
  have hL : finSumR (fun a : Fin m => finSumR (fun b : Fin m =>
        finSumR (fun k : Fin m => L a k * L b k) * x a * x b)) =
      finSumR (fun a : Fin m => finSumR (fun k : Fin m => finSumR (fun b : Fin m =>
        L a k * L b k * x a * x b))) := by
    refine finSumR_congr fun a => ?_
    rw [finSumR_swap]
    refine finSumR_congr fun b => ?_
    rw [← finSumR_mul_right, ← finSumR_mul_right]
  rw [hL, finSumR_swap]
  refine finSumR_congr fun k => ?_
  rw [← finSumR_mul_right]
  refine finSumR_congr fun a => ?_
  rw [← finSumR_mul_left]
  exact finSumR_congr fun b => by grind

private theorem dotR_matTVecR_eq_matVecMR {R : Type u} [ArchimedeanField R] {m : Nat}
    (L : Fin m → Fin m → R) (x η : Fin m → R) :
    dotR (matTVecR L x) η = dotR (matVecMR L η) x := by
  unfold dotR matTVecR matVecMR
  have h1 : finSumR (fun k => finSumR (fun a => L a k * x a) * η k) =
      finSumR (fun k => finSumR (fun a => L a k * η k * x a)) := by
    refine finSumR_congr fun k => ?_
    rw [← finSumR_mul_right]
    exact finSumR_congr fun a => by grind
  rw [h1, finSumR_swap]
  exact finSumR_congr fun a => finSumR_mul_right _ _

/-- **SDD AM–GM PSD Matrix Inequality (`[ArchimedeanField R]`, `<= std3`):**
For ANY residual error matrix `E : Fin m → Fin m → R` and symmetric entrywise upper bounds
`e : Fin m → Fin m → R` (`∀ a b, absR (E a b) ≤ e a b`, `e a b = e b a`),
elementary AM–GM `(x_a ± x_b)² ≥ 0` proves:
`- ∑_a rowErrR e a * (x a)² ≤ ∑_a ∑_b E a b * x a * x b`. -/
public theorem sdd_amgm_quad_ge_R {R : Type u} [ArchimedeanField R] {m : Nat}
    (E e : Fin m → Fin m → R)
    (he : ∀ a b : Fin m, absR (E a b) ≤ e a b)
    (heSym : ∀ a b : Fin m, e a b = e b a)
    (x : Fin m → R) :
    -finSumR (fun a : Fin m => rowErrR e a * sqR (x a)) ≤
      finSumR (fun a : Fin m => finSumR (fun b : Fin m => E a b * x a * x b)) := by
  have hpair : ∀ a b : Fin m,
      -(e a b * (sqR (x a) + sqR (x b))) ≤ ofRat 2 * (E a b * x a * x b) := fun a b => by
    have habs := absR_le_iff.mp (he a b)
    exact amgm_pair_R habs.1 habs.2
  have hsum : finSumR (fun a => finSumR (fun b => -(e a b * (sqR (x a) + sqR (x b))))) ≤
      finSumR (fun a => finSumR (fun b => ofRat 2 * (E a b * x a * x b))) :=
    finSumR_le fun a => finSumR_le fun b => hpair a b
  have hR : finSumR (fun a => finSumR (fun b => ofRat 2 * (E a b * x a * x b))) =
      ofRat 2 * finSumR (fun a => finSumR (fun b => E a b * x a * x b)) := by
    rw [← finSumR_mul_left]
    exact finSumR_congr fun a => finSumR_mul_left _ _
  have hL : finSumR (fun a => finSumR (fun b => -(e a b * (sqR (x a) + sqR (x b))))) =
      ofRat 2 * (-finSumR (fun a => rowErrR e a * sqR (x a))) := by
    have hsplit : finSumR (fun a => finSumR (fun b => e a b * (sqR (x a) + sqR (x b)))) =
        finSumR (fun a => finSumR (fun b => e a b * sqR (x a))) +
        finSumR (fun a => finSumR (fun b => e a b * sqR (x b))) := by
      rw [← finSumR_add]; refine finSumR_congr fun a => ?_
      rw [← finSumR_add]; exact finSumR_congr fun b => left_distrib _ _ _
    have h1 : finSumR (fun a => finSumR (fun b => e a b * sqR (x a))) =
        finSumR (fun a => rowErrR e a * sqR (x a)) :=
      finSumR_congr fun a => finSumR_mul_right (fun b => e a b) (sqR (x a))
    have h2 : finSumR (fun a => finSumR (fun b => e a b * sqR (x b))) =
        finSumR (fun a => rowErrR e a * sqR (x a)) := by
      rw [finSumR_swap]
      refine finSumR_congr fun b => ?_
      rw [finSumR_congr (g := fun a => e b a * sqR (x b)) (fun a => by rw [heSym a b])]
      exact finSumR_mul_right (fun a => e b a) (sqR (x b))
    have hneg : finSumR (fun a => finSumR (fun b => -(e a b * (sqR (x a) + sqR (x b))))) =
        -finSumR (fun a => finSumR (fun b => e a b * (sqR (x a) + sqR (x b)))) := by
      have hmul := finSumR_mul_left (R := R) (-ofRat 1)
        (fun a => finSumR (fun b => e a b * (sqR (x a) + sqR (x b))))
      have hinner : finSumR (fun a => (-ofRat 1) *
            finSumR (fun b => e a b * (sqR (x a) + sqR (x b)))) =
          finSumR (fun a => finSumR (fun b => -(e a b * (sqR (x a) + sqR (x b))))) := by
        refine finSumR_congr fun a => ?_
        rw [← finSumR_mul_left]; exact finSumR_congr fun b => by grind
      rw [hinner] at hmul; grind
    rw [hneg, hsplit, h1, h2]; grind
  rw [hL, hR] at hsum
  exact half_le_of_two_mul_le hsum

/-- **SDD AM–GM PSD Matrix Inequality (`ℚ`, `<= std3`):**
`- ∑_a rowErr e a * (x a)² ≤ ∑_a ∑_b E a b * x a * x b`. -/
public theorem sdd_amgm_quad_ge {m : Nat} (E e : Fin m → Fin m → Rat)
    (he : ∀ a b : Fin m, (E a b).abs ≤ e a b)
    (heSym : ∀ a b : Fin m, e a b = e b a)
    (x : RVec m) :
    -finSum (fun a : Fin m => rowErr e a * ratSq (x a)) ≤
      finSum (fun a : Fin m => finSum (fun b : Fin m => E a b * x a * x b)) :=
  sdd_amgm_quad_ge_R (R := Rat) E e (fun a b => by rw [absR_rat_eq]; exact he a b) heSym x

/-- **Outward-Rounded SDD PSD Split Corollary (`[ArchimedeanField R]`, `<= std3`):**
Given `G_S`, factor `L`, diagonal shift `B_diag`, residual
`E a b = G_S a b - (if a = b then B_diag a else 0) - (L Lᵀ) a b` with symmetric entrywise
bounds `|E a b| ≤ e a b`, and effective diagonal curvature
`rho_eff a ≤ rho (cols a) + B_diag a - rowErrR e a`:
`‖Lᵀ x‖₂² + ∑_a rho_eff a * (x a)² ≤ xᵀ G_S x + ∑_a rho (cols a) * (x a)²`. -/
public theorem sdd_psd_split_quad_ge_R {R : Type u} [ArchimedeanField R] {m p : Nat}
    (cols : Fin m → Fin p) (G_S L e : Fin m → Fin m → R)
    (B_diag rho_eff : Fin m → R) (rho : Fin p → R)
    (he : ∀ a b : Fin m,
      absR (G_S a b - (if a = b then B_diag a else 0) - matMulTR L a b) ≤ e a b)
    (heSym : ∀ a b : Fin m, e a b = e b a)
    (hrhoEff : ∀ a : Fin m, rho_eff a ≤ rho (cols a) + B_diag a - rowErrR e a)
    (x : Fin m → R) :
    normSqR (matTVecR L x) + finSumR (fun a : Fin m => rho_eff a * sqR (x a)) ≤
      finSumR (fun a : Fin m => finSumR (fun b : Fin m => G_S a b * x a * x b)) +
        finSumR (fun a : Fin m => rho (cols a) * sqR (x a)) := by
  let E : Fin m → Fin m → R := fun a b =>
    G_S a b - (if a = b then B_diag a else 0) - matMulTR L a b
  have hdecomp : finSumR (fun a => finSumR (fun b => G_S a b * x a * x b)) =
      finSumR (fun a => B_diag a * sqR (x a)) + normSqR (matTVecR L x) +
        finSumR (fun a => finSumR (fun b => E a b * x a * x b)) := by
    rw [← matMulTR_quad_eq_normSqR L x]
    have hB : finSumR (fun a => B_diag a * sqR (x a)) =
        finSumR (fun a => finSumR (fun b => (if a = b then B_diag a else 0) * x a * x b)) := by
      refine finSumR_congr fun a => ?_
      have hite := finSumR_ite_eq (R := R) a (B_diag a * sqR (x a))
      rw [← hite]; refine finSumR_congr fun b => ?_
      by_cases hab : b = a
      · subst hab; unfold sqR; simp; grind
      · have hne : a ≠ b := fun h => hab h.symm
        simp [hab, hne]; grind
    rw [hB, ← finSumR_add, ← finSumR_add]
    refine finSumR_congr fun a => ?_
    rw [← finSumR_add, ← finSumR_add]
    refine finSumR_congr fun b => ?_
    dsimp only [E]; grind
  have hamgm := sdd_amgm_quad_ge_R E e he heSym x
  have hdiag : finSumR (fun a => rho_eff a * sqR (x a)) ≤
      finSumR (fun a => (rho (cols a) + B_diag a - rowErrR e a) * sqR (x a)) :=
    finSumR_le fun a => mul_le_mul_of_nonneg_right (hrhoEff a) (sq_nonneg (x a))
  have hdiag_split : finSumR (fun a => (rho (cols a) + B_diag a - rowErrR e a) * sqR (x a)) =
      finSumR (fun a => rho (cols a) * sqR (x a)) +
      finSumR (fun a => B_diag a * sqR (x a)) -
      finSumR (fun a => rowErrR e a * sqR (x a)) := by
    rw [← finSumR_add, ← finSumR_sub]
    exact finSumR_congr fun a => by grind
  rw [hdecomp]; rw [hdiag_split] at hdiag; grind

/-- **Outward-Rounded SDD PSD Split Corollary (`ℚ`, `<= std3`):** -/
public theorem sdd_psd_split_quad_ge {m p : Nat}
    (cols : Fin m → Fin p) (G_S L e : Fin m → Fin m → Rat)
    (B_diag rho_eff : Fin m → Rat) (rho : RVec p)
    (he : ∀ a b : Fin m,
      (G_S a b - (if a = b then B_diag a else 0) - matMulT L a b).abs ≤ e a b)
    (heSym : ∀ a b : Fin m, e a b = e b a)
    (hrhoEff : ∀ a : Fin m, rho_eff a ≤ rho (cols a) + B_diag a - rowErr e a)
    (x : RVec m) :
    normSq (matTVec L x) + finSum (fun a : Fin m => rho_eff a * ratSq (x a)) ≤
      finSum (fun a : Fin m => finSum (fun b : Fin m => G_S a b * x a * x b)) +
        finSum (fun a : Fin m => rho (cols a) * ratSq (x a)) :=
  sdd_psd_split_quad_ge_R (R := Rat) cols G_S L e B_diag rho_eff rho
    (fun a b => by rw [absR_rat_eq]; exact he a b) heSym hrhoEff x

end

/-! ## 3. Fenchel Completion-of-the-Square Single-Cut & Multi-Cut Lifted Dual Bounds -/

/-- Per-coordinate asymmetric Elastic Net penalty with custom ridge curvature `ρ` over `ℚ`. -/
@[expose] public def penCoordWithRho (lp ln ρ z : Rat) : Rat :=
  lp * ratPosPart z + ln * ratNegPart z + (ρ / 2) * ratSq z

/-- Per-coordinate asymmetric Elastic Net penalty with custom ridge curvature `ρ` over `R`. -/
@[expose] public noncomputable def penCoordWithRhoR {R : Type u} [ArchimedeanField R]
    (lp ln ρ z : R) : R :=
  lp * posPartR z + ln * negPartR z + (ρ / ofRat 2) * sqR z

/-- Lifted single-cut PSD data-fit dual constant `½ ‖y‖₂² - ½ ‖η‖₂²` over `ℚ`. -/
@[expose] public def psdDualFit {n m : Nat} (y : RVec n) (η : RVec m) : Rat :=
  (1 / 2) * normSq y - (1 / 2) * normSq η

/-- Lifted single-cut PSD data-fit dual constant `½ ‖y‖₂² - ½ ‖η‖₂²` over `R`. -/
@[expose] public def psdDualFitR {R : Type u} [ArchimedeanField R] {n m : Nat}
    (y : Fin n → R) (η : Fin m → R) : R :=
  ofRat (1 / 2) * normSqR y - ofRat (1 / 2) * normSqR η

/-- Lifted multi-cut `w`-aggregated PSD data-fit constant
`∑_t w_t * (½ ‖y‖₂² - ½ ‖η_t‖₂²)` over `ℚ`. -/
@[expose] public def psdMcDualFit {n m T : Nat} (y : RVec n) (w : Fin T → Rat)
    (η : Fin T → RVec m) : Rat :=
  finSum fun t => w t * psdDualFit y (η t)

/-- Lifted multi-cut `w`-aggregated PSD data-fit constant over `R`. -/
@[expose] public def psdMcDualFitR {R : Type u} [ArchimedeanField R] {n m T : Nat}
    (y : Fin n → R) (w : Fin T → R) (η : Fin T → Fin m → R) : R :=
  finSumR fun t => w t * psdDualFitR y (η t)

/-- Lifted PSD active-coordinate dual gradient `(X_Sᵀ y - L η)_a` over `ℚ`. -/
@[expose] public def psdDualGrad {n m p : Nat} (X : Fin n → Fin p → Rat) (y : RVec n)
    (cols : Fin m → Fin p) (L : Fin m → Fin m → Rat) (η : RVec m) (a : Fin m) : Rat :=
  subXty cols X y a - matVecM L η a

/-- Lifted PSD active-coordinate dual gradient `(X_Sᵀ y - L η)_a` over `R`. -/
@[expose] public def psdDualGradR {R : Type u} [ArchimedeanField R] {n m p : Nat}
    (X : Fin n → Fin p → R) (y : Fin n → R) (cols : Fin m → Fin p)
    (L : Fin m → Fin m → R) (η : Fin m → R) (a : Fin m) : R :=
  subXtyR cols X y a - matVecMR L η a

/-- Exact `2^48` dyadic convex weight `m_t * 2^-48` matching `L0C1_WEIGHT_ONE` /
`L0C1_WEIGHT_SCALE_BITS`. -/
@[expose] public def dyadic48Weight (mt : Nat) : Rat :=
  (mt : Rat) * pow2Z (-48)

/-- Interval coordinate conjugate upper bound with custom effective ridge `rho_eff ≥ 0`,
matching `l0c1_coord_conj_hi_rho` verbatim! -/
@[expose] public noncomputable def coordConjHiWithRho (P : UnifiedProb) (j : Fin P.p)
    (rho_eff v_lo v_hi : Rat) : Option Rat :=
  let posNonEmpty : Bool :=
    match P.hi j with
    | none => true
    | some h => decide (0 ≤ h)
  let negNonEmpty : Bool :=
    match P.lo j with
    | none => true
    | some l => decide (l ≤ 0)
  let posOpt : Option Rat :=
    if posNonEmpty then
      let aPos : Rat := match P.lo j with | none => 0 | some l => if 0 ≤ l then l else 0
      halfConjHi (v_hi - P.lamPos j) rho_eff aPos (P.hi j)
    else none
  let negOpt : Option Rat :=
    if negNonEmpty then
      let aNeg : Rat := match P.hi j with | none => 0 | some h => if h ≤ 0 then -h else 0
      let bNeg : Option Rat := match P.lo j with | none => none | some l => some (-l)
      halfConjHi (-v_lo - P.lamNeg j) rho_eff aNeg bNeg
    else none
  match posNonEmpty, negNonEmpty with
  | true, true =>
    match posOpt, negOpt with
    | some cp, some cn => some (if cp ≤ cn then cn else cp)
    | _, _ => none
  | true, false => posOpt
  | false, true => negOpt
  | false, false => none

public section

/-- Exact agreement between `unifiedL0ObjSpec` and `UnifiedProb.l0ObjR` at `R = Rat`
(matching `L0CardSpecs.unifiedL0Obj` verbatim). -/
public theorem unifiedL0ObjSpec_eq_l0ObjR_rat (P : UnifiedProb) (lam0 : RVec P.p) (β : RVec P.p) :
    unifiedL0ObjSpec P lam0 β = P.l0ObjR (R := Rat) lam0 β := by
  unfold unifiedL0ObjSpec UnifiedProb.l0ObjR UnifiedProb.resR UnifiedProb.matVecR
    UnifiedProb.res UnifiedProb.matVec UnifiedProb.penCoordR UnifiedProb.penCoord
    vecSub normSqR normSq sqR ratSq
  congr 1
  refine finSum_congr fun j => ?_
  have hp : posPartR (R := Rat) (β j) = ratPosPart (β j) := (ofRat_posPart (R := Rat) (β j)).symm
  have hn : negPartR (R := Rat) (β j) = ratNegPart (β j) := (ofRat_negPart (R := Rat) (β j)).symm
  dsimp only [ofRat, id]; rw [hp, hn]; grind

/-- **Fenchel Completion-of-the-Square Quadratic Lower Bound (`[ArchimedeanField R]`, `<= std3`):**
For sorted injective `cols`, `β` supported on `cols`, SDD PSD split `(L, B_diag, e, rho_eff)`,
and ANY `η : Fin m → R`:
`½ ‖y - X β‖₂² + ½ ∑_j ρ_j β_j² ≥`
`(½ ‖y‖₂² - ½ ‖η‖₂²) - ∑_a ((X_Sᵀ y - L η)_a β_{cols a} - ½ ρ_eff_a β_{cols a}²)`. -/
public theorem l0_depth_psd_quad_lower_bound_R {R : Type u} [ArchimedeanField R] {n m p : Nat}
    {cols : Fin m → Fin p} (hsort : SortedCols cols)
    (X : Fin n → Fin p → R) (y : Fin n → R) (rho : Fin p → R)
    (L e : Fin m → Fin m → R) (B_diag rho_eff : Fin m → R)
    (he : ∀ a b : Fin m,
      absR (subGramR cols X a b - (if a = b then B_diag a else 0) - matMulTR L a b) ≤ e a b)
    (heSym : ∀ a b : Fin m, e a b = e b a)
    (hrhoEff : ∀ a : Fin m, rho_eff a ≤ rho (cols a) + B_diag a - rowErrR e a)
    (η : Fin m → R) {β : Fin p → R} (hsupp : SupportedOnColsR cols β) :
    psdDualFitR y η -
      finSumR (fun a : Fin m =>
        psdDualGradR X y cols L η a * β (cols a) -
          (rho_eff a / ofRat 2) * sqR (β (cols a))) ≤
      ofRat (1 / 2) * normSqR (fun i => y i - finSumR (fun j : Fin p => X i j * β j)) +
        finSumR (fun j : Fin p => (rho j / ofRat 2) * sqR (β j)) := by
  have hres := subspace_res_normSq_zero_leakage_R hsort X y hsupp
  have hrho_sum : finSumR (fun j : Fin p => (rho j / ofRat 2) * sqR (β j)) =
      finSumR (fun a : Fin m => (rho (cols a) / ofRat 2) * sqR (β (cols a))) :=
    finSumR_eq_subSum_of_supp (sortedCols_injective hsort)
      (fun j => (rho j / ofRat 2) * sqR (β j))
      fun j hj => by rw [hsupp j hj]; unfold sqR; rw [mul_zero, mul_zero]
  have hpsd := sdd_psd_split_quad_ge_R cols (subGramR cols X) L e B_diag rho_eff rho
    he heSym hrhoEff (subVecR cols β)
  have hcomp : (0 : R) ≤ normSqR (fun k => matTVecR L (subVecR cols β) k - η k) :=
    normSqR_nonneg _
  have hcomp_exp : normSqR (fun k => matTVecR L (subVecR cols β) k - η k) =
      normSqR (matTVecR L (subVecR cols β)) - ofRat 2 * dotR (matVecMR L η) (subVecR cols β) +
        normSqR η := by
    rw [← dotR_matTVecR_eq_matVecMR L (subVecR cols β) η]
    unfold normSqR dotR sqR
    have h1 : finSumR (fun k => (matTVecR L (subVecR cols β) k - η k) *
          (matTVecR L (subVecR cols β) k - η k)) =
        finSumR (fun k => matTVecR L (subVecR cols β) k * matTVecR L (subVecR cols β) k +
          ((-ofRat 2) * (matTVecR L (subVecR cols β) k * η k) + η k * η k)) :=
      finSumR_congr fun k => by grind
    rw [h1, finSumR_add, finSumR_add, finSumR_mul_left]; grind
  have hhalf_eq : ∀ u : R, u / ofRat 2 = ofRat (1 / 2) * u := fun u => by
    have h2ne : ofRat (R := R) 2 ≠ 0 := by have := ofRat_two_pos (R := R); grind
    apply mul_right_cancel h2ne
    rw [div_mul_cancel h2ne, mul_assoc, mul_comm u, ← mul_assoc, ofRat_half_two_psd, one_mul]
  have hhalf_rho : finSumR (fun a : Fin m => (rho (cols a) / ofRat 2) * sqR (β (cols a))) =
      ofRat (1 / 2) * finSumR (fun a : Fin m => rho (cols a) * sqR (β (cols a))) := by
    rw [← finSumR_mul_left]; exact finSumR_congr fun a => by rw [hhalf_eq]; grind
  have hhalf_eff : finSumR (fun a : Fin m => (rho_eff a / ofRat 2) * sqR (β (cols a))) =
      ofRat (1 / 2) * finSumR (fun a : Fin m => rho_eff a * sqR (β (cols a))) := by
    rw [← finSumR_mul_left]; exact finSumR_congr fun a => by rw [hhalf_eq]; grind
  have hgrad_split : finSumR (fun a : Fin m =>
        psdDualGradR X y cols L η a * β (cols a) -
          (rho_eff a / ofRat 2) * sqR (β (cols a))) =
      dotR (subXtyR cols X y) (subVecR cols β) - dotR (matVecMR L η) (subVecR cols β) -
        ofRat (1 / 2) * finSumR (fun a : Fin m => rho_eff a * sqR (β (cols a))) := by
    rw [finSumR_sub, hhalf_eff]
    congr 1; unfold psdDualGradR dotR subVecR
    rw [← finSumR_sub]; exact finSumR_congr fun a => by grind
  have hcomb : normSqR (matTVecR L (subVecR cols β)) ≥
      ofRat 2 * dotR (matVecMR L η) (subVecR cols β) - normSqR η := by
    rw [hcomp_exp] at hcomp; grind
  have hmul : ofRat (1 / 2) *
        (ofRat 2 * dotR (matVecMR L η) (subVecR cols β) - normSqR η +
          finSumR (fun a : Fin m => rho_eff a * sqR (β (cols a)))) ≤
      ofRat (1 / 2) *
        (finSumR (fun a : Fin m => finSumR (fun b : Fin m =>
          subGramR cols X a b * β (cols a) * β (cols b))) +
          finSumR (fun a : Fin m => rho (cols a) * sqR (β (cols a)))) :=
    mul_le_mul_of_nonneg_left
      (le_trans (add_le_add_right hcomb _) hpsd)
      (le_of_lt ofRat_half_pos)
  rw [hres, hrho_sum, hhalf_rho, hgrad_split]
  unfold psdDualFitR
  have h21 : ofRat (R := R) (1 / 2) * (ofRat 2 * dotR (subXtyR cols X y) (subVecR cols β)) =
      dotR (subXtyR cols X y) (subVecR cols β) := by
    rw [← mul_assoc, ofRat_half_two_psd, one_mul]
  have h22 : ofRat (R := R) (1 / 2) * (ofRat 2 * dotR (matVecMR L η) (subVecR cols β)) =
      dotR (matVecMR L η) (subVecR cols β) := by
    rw [← mul_assoc, ofRat_half_two_psd, one_mul]
  rw [left_distrib, sub_eq_add_neg (normSqR y), left_distrib, mul_neg, h21]
  rw [left_distrib, sub_eq_add_neg, left_distrib, mul_neg, h22, left_distrib] at hmul
  grind

/-- **Fenchel Completion-of-the-Square Quadratic Lower Bound (`ℚ`, `<= std3`):** -/
public theorem l0_depth_psd_quad_lower_bound {n m p : Nat}
    {cols : Fin m → Fin p} (hsort : SortedCols cols)
    (X : Fin n → Fin p → Rat) (y : RVec n) (rho : RVec p)
    (L e : Fin m → Fin m → Rat) (B_diag rho_eff : RVec m)
    (he : ∀ a b : Fin m,
      (subGram cols X a b - (if a = b then B_diag a else 0) - matMulT L a b).abs ≤ e a b)
    (heSym : ∀ a b : Fin m, e a b = e b a)
    (hrhoEff : ∀ a : Fin m, rho_eff a ≤ rho (cols a) + B_diag a - rowErr e a)
    (η : RVec m) {β : RVec p} (hsupp : SupportedOnCols cols β) :
    psdDualFit y η -
      finSum (fun a : Fin m =>
        psdDualGrad X y cols L η a * β (cols a) -
          (rho_eff a / 2) * ratSq (β (cols a))) ≤
      (1 / 2) * normSq (vecSub y (fun i => finSum fun j : Fin p => X i j * β j)) +
        finSum (fun j : Fin p => (rho j / 2) * ratSq (β j)) :=
  l0_depth_psd_quad_lower_bound_R (R := Rat) hsort X y rho L e B_diag rho_eff
    (fun a b => by rw [absR_rat_eq]; exact he a b) heSym hrhoEff η hsupp

/-- **Single-Cut Lifted DepthPSD Dual Lower Bound on `UnifiedProb`
(`[ArchimedeanField R]`, `<= std3`):**
Produces `(fit_lo, C)` satisfying the exact `UnifiedProb` `CachedDualBound` inequality consumed
by `l0c1_eval_cj_top` AND `l0c1_apply_screen_ops`! -/
public theorem l0_depth_psd_dual_lb_R {R : Type u} [ArchimedeanField R]
    (P : UnifiedProb) (lam0 : RVec P.p) {m : Nat} {cols : Fin m → Fin P.p}
    (hsort : SortedCols cols)
    (L e : Fin m → Fin m → R) (B_diag rho_eff : Fin m → R)
    (he : ∀ a b : Fin m,
      absR (subGramR cols (fun i j => ofRat (P.X i j)) a b -
        (if a = b then B_diag a else 0) - matMulTR L a b) ≤ e a b)
    (heSym : ∀ a b : Fin m, e a b = e b a)
    (hrhoEff : ∀ a : Fin m, rho_eff a ≤ ofRat (P.rho (cols a)) + B_diag a - rowErrR e a)
    (η : Fin m → R) {fit_lo : R} (C : Fin P.p → R)
    (hfit : fit_lo ≤ psdDualFitR (fun i => ofRat (P.y i)) η)
    (hC : ∀ a : Fin m, ∀ z : R, loSatR (P.lo (cols a)) z → hiSatR (P.hi (cols a)) z →
      psdDualGradR (fun i j => ofRat (P.X i j)) (fun i => ofRat (P.y i)) cols L η a * z ≤
        penCoordWithRhoR (ofRat (P.lamPos (cols a))) (ofRat (P.lamNeg (cols a))) (rho_eff a) z +
          C (cols a))
    {β : Fin P.p → R} (hβ : P.BoxFeasR β) (hsupp : SupportedOnColsR cols β) :
    fit_lo - finSumR (fun j : Fin P.p =>
        open Classical in if β j ≠ 0 then C j - ofRat (lam0 j) else 0) ≤
      P.l0ObjR lam0 β := by
  let XR : Fin P.n → Fin P.p → R := fun i j => ofRat (P.X i j)
  let yR : Fin P.n → R := fun i => ofRat (P.y i)
  let rhoR : Fin P.p → R := fun j => ofRat (P.rho j)
  have hquad := l0_depth_psd_quad_lower_bound_R hsort XR yR rhoR L e B_diag rho_eff
    he heSym hrhoEff η hsupp
  have hlin_sub : finSumR (fun j : Fin P.p =>
        (open Classical in if β j = 0 then (0 : R) else ofRat (lam0 j)) +
        ofRat (P.lamPos j) * posPartR (β j) + ofRat (P.lamNeg j) * negPartR (β j)) =
      finSumR (fun a : Fin m =>
        (open Classical in if β (cols a) = 0 then (0 : R) else ofRat (lam0 (cols a))) +
        ofRat (P.lamPos (cols a)) * posPartR (β (cols a)) +
        ofRat (P.lamNeg (cols a)) * negPartR (β (cols a))) :=
    finSumR_eq_subSum_of_supp (sortedCols_injective hsort) _ fun j hj => by
      classical
      have hz := hsupp j hj
      have hp0 : posPartR (0 : R) = 0 := by unfold posPartR; simp
      have hn0 : negPartR (0 : R) = 0 := by unfold negPartR; simp; grind
      simp only [hz, ↓reduceIte, hp0, hn0]; grind
  have hC_sub : finSumR (fun j : Fin P.p =>
        open Classical in if β j ≠ 0 then C j - ofRat (lam0 j) else 0) =
      finSumR (fun a : Fin m =>
        open Classical in if β (cols a) ≠ 0 then C (cols a) - ofRat (lam0 (cols a)) else 0) :=
    finSumR_eq_subSum_of_supp (sortedCols_injective hsort) _ fun j hj => by
      classical simp [hsupp j hj]
  have hcoord : finSumR (fun a : Fin m =>
        psdDualGradR XR yR cols L η a * β (cols a) -
          (rho_eff a / ofRat 2) * sqR (β (cols a))) -
      finSumR (fun a : Fin m =>
        (open Classical in if β (cols a) = 0 then (0 : R) else ofRat (lam0 (cols a))) +
        ofRat (P.lamPos (cols a)) * posPartR (β (cols a)) +
        ofRat (P.lamNeg (cols a)) * negPartR (β (cols a))) ≤
      finSumR (fun a : Fin m =>
        open Classical in if β (cols a) ≠ 0 then C (cols a) - ofRat (lam0 (cols a)) else 0) := by
    rw [← finSumR_sub]
    refine finSumR_le fun a => ?_
    classical
    by_cases hz : β (cols a) = 0
    · have hp0 : posPartR (0 : R) = 0 := by unfold posPartR; simp
      have hn0 : negPartR (0 : R) = 0 := by unfold negPartR; simp; grind
      simp only [hz, ne_eq, not_true_eq_false, ↓reduceIte, hp0, hn0, sqR]; grind
    · simp only [hz, ne_eq, not_false_eq_true, ↓reduceIte]
      have hfc := hC a (β (cols a)) (hβ (cols a)).1 (hβ (cols a)).2
      unfold penCoordWithRhoR at hfc
      grind
  have hobj_split : P.l0ObjR lam0 β =
      (ofRat (1 / 2) * normSqR (fun i => yR i - finSumR (fun j : Fin P.p => XR i j * β j)) +
        finSumR (fun j : Fin P.p => (rhoR j / ofRat 2) * sqR (β j))) +
      finSumR (fun j : Fin P.p =>
        (open Classical in if β j = 0 then (0 : R) else ofRat (lam0 j)) +
        ofRat (P.lamPos j) * posPartR (β j) + ofRat (P.lamNeg j) * negPartR (β j)) := by
    unfold UnifiedProb.l0ObjR UnifiedProb.resR UnifiedProb.matVecR UnifiedProb.penCoordR
    rw [add_assoc, ← finSumR_add]
    congr 1; refine finSumR_congr fun j => ?_
    have hdiv : ofRat (R := R) (P.rho j / 2) = rhoR j / ofRat 2 := by
      dsimp only [rhoR]; exact ofRat_div (P.rho j) 2 (by decide)
    rw [hdiv]; grind
  rw [hobj_split, hlin_sub, hC_sub]
  grind

/-- **Single-Cut Lifted DepthPSD Dual Lower Bound on `UnifiedProb` (`ℚ`, `<= std3`):**
Directly yields the exact `CachedDualBound` inequality consumed by `l0c1_eval_cj_top` and
`l0c1_apply_screen_ops`! -/
public theorem l0_depth_psd_dual_lb
    (P : UnifiedProb) (lam0 : RVec P.p) {m : Nat} {cols : Fin m → Fin P.p}
    (hsort : SortedCols cols)
    (L e : Fin m → Fin m → Rat) (B_diag rho_eff : RVec m)
    (he : ∀ a b : Fin m,
      (subGram cols P.X a b - (if a = b then B_diag a else 0) - matMulT L a b).abs ≤ e a b)
    (heSym : ∀ a b : Fin m, e a b = e b a)
    (hrhoEff : ∀ a : Fin m, rho_eff a ≤ P.rho (cols a) + B_diag a - rowErr e a)
    (η : RVec m) {fit_lo : Rat} (C : RVec P.p)
    (hfit : fit_lo ≤ psdDualFit P.y η)
    (hC : ∀ a : Fin m, ∀ z : Rat, loSat (P.lo (cols a)) z → hiSat (P.hi (cols a)) z →
      psdDualGrad P.X P.y cols L η a * z ≤
        penCoordWithRho (P.lamPos (cols a)) (P.lamNeg (cols a)) (rho_eff a) z + C (cols a))
    {β : RVec P.p} (hβ : P.BoxFeas β) (hsupp : SupportedOnCols cols β) :
    fit_lo - finSum (fun j : Fin P.p => if β j ≠ 0 then C j - lam0 j else 0) ≤
      unifiedL0ObjSpec P lam0 β := by
  rw [unifiedL0ObjSpec_eq_l0ObjR_rat]
  have hmain := l0_depth_psd_dual_lb_R (R := Rat) P lam0 hsort L e B_diag rho_eff
    (fun a b => by rw [absR_rat_eq]; exact he a b) heSym hrhoEff η C hfit
    (fun a z hlo hhi => by
      have h1 := hC a z
        (by
          unfold loSatR at hlo; unfold loSat
          cases hl : P.lo (cols a) <;> rw [hl] at hlo <;> exact hlo)
        (by
          unfold hiSatR at hhi; unfold hiSat
          cases hh : P.hi (cols a) <;> rw [hh] at hhi <;> exact hhi)
      unfold penCoordWithRhoR; unfold penCoordWithRho at h1
      have hp : posPartR (R := Rat) z = ratPosPart z := (ofRat_posPart (R := Rat) z).symm
      have hn : negPartR (R := Rat) z = ratNegPart z := (ofRat_negPart (R := Rat) z).symm
      dsimp only [ofRat, id]; rw [hp, hn]; exact h1)
    ((P.boxFeasR_ofRat_iff (R := Rat) β).mpr hβ) hsupp
  have hsumEq :
      finSumR (R := Rat) (fun j : Fin P.p =>
        @ite Rat (ofRat (R := Rat) (β j) ≠ 0)
          (@instDecidableNot _ (Classical.propDecidable _))
          (C j - ofRat (lam0 j)) 0) =
      finSum (fun j : Fin P.p => if β j ≠ 0 then C j - lam0 j else 0) :=
    finSum_congr fun j => by
      by_cases hz : β j = 0 <;> simp [hz, ofRat, id]
  rw [hsumEq] at hmain
  exact hmain

/-- **`T`-Cut Convex-Combination Lifted DepthPSD Dual Lower Bound
(`[ArchimedeanField R]`, `<= std3`):**
For ANY `T` lifted cuts `η : Fin T → Fin m → R` and convex weights `w`
(`∀ t, 0 ≤ w t`, `∑_t w_t = 1`),
`bar_fit ≤ ∑_t w_t * (½ ‖y‖₂² - ½ ‖η_t‖₂²)` and `∑_t w_t * c t a ≤ bar_C (cols a)` satisfy the
EXACT SAME `UnifiedProb` coordinate-conjugate precondition consumed by `l0c1_eval_cj_top` AND
`l0c1_apply_screen_ops` (covering `OP_PSD_PRUNE`, `OP_PSD_MC_PRUNE`, AND `OP_PSD_SCREEN`)! -/
public theorem l0_depth_psd_mc_dual_lb_R {R : Type u} [ArchimedeanField R]
    (P : UnifiedProb) (lam0 : RVec P.p) {m T : Nat} {cols : Fin m → Fin P.p}
    (hsort : SortedCols cols)
    (L e : Fin m → Fin m → R) (B_diag rho_eff : Fin m → R)
    (he : ∀ a b : Fin m,
      absR (subGramR cols (fun i j => ofRat (P.X i j)) a b -
        (if a = b then B_diag a else 0) - matMulTR L a b) ≤ e a b)
    (heSym : ∀ a b : Fin m, e a b = e b a)
    (hrhoEff : ∀ a : Fin m, rho_eff a ≤ ofRat (P.rho (cols a)) + B_diag a - rowErrR e a)
    (w : Fin T → R) (hw : ∀ t : Fin T, 0 ≤ w t) (hw1 : finSumR w = ofRat 1)
    (η : Fin T → Fin m → R) (c : Fin T → Fin m → R)
    {bar_fit : R} (bar_C : Fin P.p → R)
    (hfit : bar_fit ≤ psdMcDualFitR (fun i => ofRat (P.y i)) w η)
    (hct : ∀ t : Fin T, ∀ a : Fin m, ∀ z : R,
      loSatR (P.lo (cols a)) z → hiSatR (P.hi (cols a)) z →
      psdDualGradR (fun i j => ofRat (P.X i j)) (fun i => ofRat (P.y i)) cols L (η t) a * z ≤
        penCoordWithRhoR (ofRat (P.lamPos (cols a))) (ofRat (P.lamNeg (cols a))) (rho_eff a) z +
          c t a)
    (hbarC : ∀ a : Fin m, finSumR (fun t : Fin T => w t * c t a) ≤ bar_C (cols a))
    {β : Fin P.p → R} (hβ : P.BoxFeasR β) (hsupp : SupportedOnColsR cols β) :
    bar_fit - finSumR (fun j : Fin P.p =>
        open Classical in if β j ≠ 0 then bar_C j - ofRat (lam0 j) else 0) ≤
      P.l0ObjR lam0 β := by
  have hsingle : ∀ t : Fin T,
      psdDualFitR (fun i => ofRat (P.y i)) (η t) -
        finSumR (fun a : Fin m =>
          open Classical in if β (cols a) ≠ 0 then c t a - ofRat (lam0 (cols a)) else 0) ≤
        P.l0ObjR lam0 β := fun t => by
    let Ct : Fin P.p → R := fun j =>
      open Classical in
      if h : ∃ a : Fin m, cols a = j then c t (Classical.choose h) else 0
    have hCt_eq : ∀ a : Fin m, Ct (cols a) = c t a := fun a => by
      dsimp only [Ct]
      have hex : ∃ a' : Fin m, cols a' = cols a := ⟨a, rfl⟩
      rw [dite_eq_left hex]
      exact congrArg (c t) (sortedCols_injective hsort (Classical.choose_spec hex))
    have h1 := l0_depth_psd_dual_lb_R P lam0 hsort L e B_diag rho_eff he heSym hrhoEff (η t) Ct
      (le_refl _) (fun a z hlo hhi => by rw [hCt_eq a]; exact hct t a z hlo hhi) hβ hsupp
    have hsub : finSumR (fun j : Fin P.p =>
          open Classical in if β j ≠ 0 then Ct j - ofRat (lam0 j) else 0) =
        finSumR (fun a : Fin m =>
          open Classical in if β (cols a) ≠ 0 then c t a - ofRat (lam0 (cols a)) else 0) := by
      rw [finSumR_eq_subSum_of_supp (sortedCols_injective hsort) _
        (fun j hj => by classical simp [hsupp j hj])]
      exact finSumR_congr fun a => by classical rw [hCt_eq a]
    rwa [hsub] at h1
  have hwsum : finSumR (fun t : Fin T =>
        w t * (psdDualFitR (fun i => ofRat (P.y i)) (η t) -
          finSumR (fun a : Fin m =>
            open Classical in if β (cols a) ≠ 0 then c t a - ofRat (lam0 (cols a)) else 0))) ≤
      finSumR (fun t : Fin T => w t * P.l0ObjR lam0 β) :=
    finSumR_le fun t => mul_le_mul_of_nonneg_left (hsingle t) (hw t)
  have hRHS : finSumR (fun t : Fin T => w t * P.l0ObjR lam0 β) = P.l0ObjR lam0 β := by
    rw [finSumR_mul_right, hw1, one_mul]
  have hLHS : finSumR (fun t : Fin T =>
        w t * (psdDualFitR (fun i => ofRat (P.y i)) (η t) -
          finSumR (fun a : Fin m =>
            open Classical in if β (cols a) ≠ 0 then c t a - ofRat (lam0 (cols a)) else 0))) =
      psdMcDualFitR (fun i => ofRat (P.y i)) w η -
        finSumR (fun a : Fin m =>
          open Classical in if β (cols a) ≠ 0 then
            finSumR (fun t : Fin T => w t * c t a) - ofRat (lam0 (cols a)) else 0) := by
    unfold psdMcDualFitR
    rw [finSumR_congr (g := fun t => w t * psdDualFitR (fun i => ofRat (P.y i)) (η t) -
        w t * finSumR (fun a : Fin m =>
          open Classical in if β (cols a) ≠ 0 then c t a - ofRat (lam0 (cols a)) else 0))
      (fun t => by grind), finSumR_sub]
    congr 1
    have hsw : finSumR (fun t : Fin T => w t * finSumR (fun a : Fin m =>
          open Classical in if β (cols a) ≠ 0 then c t a - ofRat (lam0 (cols a)) else 0)) =
        finSumR (fun a : Fin m => finSumR (fun t : Fin T =>
          w t * (open Classical in
            if β (cols a) ≠ 0 then c t a - ofRat (lam0 (cols a)) else 0))) := by
      rw [← finSumR_swap]
      exact finSumR_congr fun t => (finSumR_mul_left _ _).symm
    rw [hsw]; refine finSumR_congr fun a => ?_
    classical
    by_cases hnz : β (cols a) = 0
    · rw [ite_eq_right (fun h => h hnz)]
      rw [finSumR_congr (g := fun _ => (0 : R))
        (fun t => by rw [ite_eq_right (fun h => h hnz), mul_zero]),
        finSumR_zero]
    · rw [ite_eq_left hnz]
      rw [finSumR_congr (g := fun t => w t * c t a - w t * ofRat (lam0 (cols a)))
        (fun t => by rw [ite_eq_left hnz]; grind), finSumR_sub, finSumR_mul_right, hw1, one_mul]
  have hC_le : finSumR (fun a : Fin m =>
        open Classical in if β (cols a) ≠ 0 then
          finSumR (fun t : Fin T => w t * c t a) - ofRat (lam0 (cols a)) else 0) ≤
      finSumR (fun a : Fin m =>
        open Classical in if β (cols a) ≠ 0 then bar_C (cols a) - ofRat (lam0 (cols a)) else 0) :=
    finSumR_le fun a => by
      classical
      by_cases hnz : β (cols a) = 0
      · rw [ite_eq_right (fun h => h hnz), ite_eq_right (fun h => h hnz)]; exact le_refl 0
      · rw [ite_eq_left hnz, ite_eq_left hnz]; have := hbarC a; grind
  have hC_sub : finSumR (fun j : Fin P.p =>
        open Classical in if β j ≠ 0 then bar_C j - ofRat (lam0 j) else 0) =
      finSumR (fun a : Fin m =>
        open Classical in if β (cols a) ≠ 0 then bar_C (cols a) - ofRat (lam0 (cols a)) else 0) :=
    finSumR_eq_subSum_of_supp (sortedCols_injective hsort) _ fun j hj => by
      classical simp [hsupp j hj]
  rw [hLHS, hRHS] at hwsum
  rw [hC_sub]
  grind

/-- **`T`-Cut Convex-Combination Lifted DepthPSD Dual Lower Bound (`ℚ`, `<= std3`):**
Directly produces the exact `UnifiedProb` `CachedDualBound` inequality consumed by
`l0c1_eval_cj_top` AND `l0c1_apply_screen_ops`! -/
public theorem l0_depth_psd_mc_dual_lb
    (P : UnifiedProb) (lam0 : RVec P.p) {m T : Nat} {cols : Fin m → Fin P.p}
    (hsort : SortedCols cols)
    (L e : Fin m → Fin m → Rat) (B_diag rho_eff : RVec m)
    (he : ∀ a b : Fin m,
      (subGram cols P.X a b - (if a = b then B_diag a else 0) - matMulT L a b).abs ≤ e a b)
    (heSym : ∀ a b : Fin m, e a b = e b a)
    (hrhoEff : ∀ a : Fin m, rho_eff a ≤ P.rho (cols a) + B_diag a - rowErr e a)
    (w : Fin T → Rat) (hw : ∀ t : Fin T, 0 ≤ w t) (hw1 : finSum w = 1)
    (η : Fin T → RVec m) (c : Fin T → RVec m)
    {bar_fit : Rat} (bar_C : RVec P.p)
    (hfit : bar_fit ≤ psdMcDualFit P.y w η)
    (hct : ∀ t : Fin T, ∀ a : Fin m, ∀ z : Rat,
      loSat (P.lo (cols a)) z → hiSat (P.hi (cols a)) z →
      psdDualGrad P.X P.y cols L (η t) a * z ≤
        penCoordWithRho (P.lamPos (cols a)) (P.lamNeg (cols a)) (rho_eff a) z + c t a)
    (hbarC : ∀ a : Fin m, finSum (fun t : Fin T => w t * c t a) ≤ bar_C (cols a))
    {β : RVec P.p} (hβ : P.BoxFeas β) (hsupp : SupportedOnCols cols β) :
    bar_fit - finSum (fun j : Fin P.p => if β j ≠ 0 then bar_C j - lam0 j else 0) ≤
      unifiedL0ObjSpec P lam0 β := by
  rw [unifiedL0ObjSpec_eq_l0ObjR_rat]
  have hmain := l0_depth_psd_mc_dual_lb_R (R := Rat) P lam0 hsort L e B_diag rho_eff
    (fun a b => by rw [absR_rat_eq]; exact he a b) heSym hrhoEff w hw hw1 η c bar_C hfit
    (fun t a z hlo hhi => by
      have h1 := hct t a z
        (by
          unfold loSatR at hlo; unfold loSat
          cases hl : P.lo (cols a) <;> rw [hl] at hlo <;> exact hlo)
        (by
          unfold hiSatR at hhi; unfold hiSat
          cases hh : P.hi (cols a) <;> rw [hh] at hhi <;> exact hhi)
      unfold penCoordWithRhoR; unfold penCoordWithRho at h1
      have hp : posPartR (R := Rat) z = ratPosPart z := (ofRat_posPart (R := Rat) z).symm
      have hn : negPartR (R := Rat) z = ratNegPart z := (ofRat_negPart (R := Rat) z).symm
      dsimp only [ofRat, id]; rw [hp, hn]; exact h1)
    hbarC ((P.boxFeasR_ofRat_iff (R := Rat) β).mpr hβ) hsupp
  have hsumEq :
      finSumR (R := Rat) (fun j : Fin P.p =>
        @ite Rat (ofRat (R := Rat) (β j) ≠ 0)
          (@instDecidableNot _ (Classical.propDecidable _))
          (bar_C j - ofRat (lam0 j)) 0) =
      finSum (fun j : Fin P.p => if β j ≠ 0 then bar_C j - lam0 j else 0) :=
    finSum_congr fun j => by
      by_cases hz : β j = 0 <;> simp [hz, ofRat, id]
  rw [hsumEq] at hmain
  exact hmain

/-- **Dyadic `2^48` Convex-Weight Simplex Lemma (`<= std3`):**
Positive integer weights `m_t > 0` summing to `2^48` yield exact strictly positive simplex
weights `w_t = m_t * 2^-48` with `∑_t w_t = 1`. -/
public theorem dyadic48_weights_simplex {T : Nat} (ms : Fin T → Nat)
    (hpos : ∀ t : Fin T, 0 < ms t)
    (hsum : (List.finRange T).foldl (fun acc t => acc + ms t) 0 = 2 ^ 48) :
    (∀ t : Fin T, 0 < dyadic48Weight (ms t)) ∧
    finSum (fun t : Fin T => dyadic48Weight (ms t)) = 1 := by
  have hpowPos : 0 < pow2Z (-48) := pow2Z_pos (-48)
  refine ⟨fun t => rat_mul_pos (Rat.natCast_lt_natCast.mpr (hpos t)) hpowPos, ?_⟩
  unfold dyadic48Weight
  rw [finSum_mul_right]
  have hcast : ∀ (l : List (Fin T)),
      l.foldl (fun acc t => acc + (ms t : Rat)) 0 =
        ((l.foldl (fun acc t => acc + ms t) 0 : Nat) : Rat) := by
    intro l
    have hshift : ∀ (l' : List (Fin T)) (init : Nat),
        l'.foldl (fun acc t => acc + ms t) init =
          init + l'.foldl (fun acc t => acc + ms t) 0 := by
      intro l'; induction l' with
      | nil => intro init; simp
      | cons a rest ih =>
        intro init; simp only [List.foldl_cons]
        rw [ih (init + ms a), ih (0 + ms a)]; omega
    have hrshift : ∀ (l' : List (Fin T)) (init : Rat),
        l'.foldl (fun acc t => acc + (ms t : Rat)) init =
          init + l'.foldl (fun acc t => acc + (ms t : Rat)) 0 := by
      intro l'; induction l' with
      | nil => intro init; grind
      | cons a rest ih =>
        intro init; simp only [List.foldl_cons]
        rw [ih (init + (ms a : Rat)), ih (0 + (ms a : Rat))]; grind
    induction l with
    | nil => rfl
    | cons a rest ih =>
      simp only [List.foldl_cons]
      rw [hrshift rest (0 + (ms a : Rat)), hshift rest (0 + ms a),
        Rat.natCast_add, ih]; grind
  change (List.finRange T).foldl (fun acc t => acc + (ms t : Rat)) 0 * pow2Z (-48) = 1
  rw [hcast (List.finRange T), hsum, ← pow2Z_ofNat_eq 48, ← pow2Z_add]
  rfl

/-- **End-to-End `L0C1` Subtree-Monotone `T`-Cut Dyadic-`2^48` `CachedDualBound` Precondition
(`ℚ`, `<= std3`):**
Combines ancestor subspace coverage (`SubspaceCoversRaw cols raw_u`), descendant `FIXED0`
monotonicity (`raw_u j = 1#8 → raw_v j = 1#8`), SDD AM–GM PSD split `(L, B_diag, e, rho_eff)`,
exact `2^48` dyadic convex weights `ms`, and per-cut lifted coordinate conjugate bounds `c t a`
to directly discharge the exact `UnifiedProb` `CachedDualBound` inequality consumed by
`l0c1_eval_cj_top` AND `l0c1_apply_screen_ops` (`OP_PSD_PRUNE`, `OP_PSD_MC_PRUNE`,
`OP_PSD_SCREEN` `FIX0`/`FIX1`/`MP_COMP`/`MP_DOM0`)! -/
public theorem l0_depth_psd_mc_cached_dual_bound
    (P : UnifiedProb) (lam0 : RVec P.p) {m T : Nat} {cols : Fin m → Fin P.p}
    (hsort : SortedCols cols)
    {raw_u raw_v : Fin P.p → BitVec 8}
    (hcov : SubspaceCoversRaw cols raw_u)
    (hmono : ∀ j : Fin P.p, raw_u j = 1#8 → raw_v j = 1#8)
    (L e : Fin m → Fin m → Rat) (B_diag rho_eff : RVec m)
    (he : ∀ a b : Fin m,
      (subGram cols P.X a b - (if a = b then B_diag a else 0) - matMulT L a b).abs ≤ e a b)
    (heSym : ∀ a b : Fin m, e a b = e b a)
    (hrhoEff : ∀ a : Fin m, rho_eff a ≤ P.rho (cols a) + B_diag a - rowErr e a)
    (ms : Fin T → Nat) (hmsPos : ∀ t : Fin T, 0 < ms t)
    (hmsSum : (List.finRange T).foldl (fun acc t => acc + ms t) 0 = 2 ^ 48)
    (η : Fin T → RVec m) (c : Fin T → RVec m)
    {bar_fit : Rat} (bar_C : RVec P.p)
    (hfit : bar_fit ≤ psdMcDualFit P.y (fun t => dyadic48Weight (ms t)) η)
    (hct : ∀ t : Fin T, ∀ a : Fin m, ∀ z : Rat,
      loSat (P.lo (cols a)) z → hiSat (P.hi (cols a)) z →
      psdDualGrad P.X P.y cols L (η t) a * z ≤
        penCoordWithRho (P.lamPos (cols a)) (P.lamNeg (cols a)) (rho_eff a) z + c t a)
    (hbarC : ∀ a : Fin m,
      finSum (fun t : Fin T => dyadic48Weight (ms t) * c t a) ≤ bar_C (cols a)) :
    ∀ β : RVec P.p, P.BoxFeas β → (∀ j : Fin P.p, raw_v j = 1#8 → β j = 0) →
      bar_fit - finSum (fun j : Fin P.p => if β j ≠ 0 then bar_C j - lam0 j else 0) ≤
        unifiedL0ObjSpec P lam0 β := by
  have ⟨hwPos, hw1⟩ := dyadic48_weights_simplex ms hmsPos hmsSum
  have ⟨_, hsuppV⟩ := subspace_subtree_raw_fixed0_mono hcov hmono
  exact fun β hβ hF0 =>
    l0_depth_psd_mc_dual_lb P lam0 hsort L e B_diag rho_eff he heSym hrhoEff
      (fun t => dyadic48Weight (ms t)) (fun t => Rat.le_of_lt (hwPos t)) hw1
      η c bar_C hfit hct hbarC hβ (hsuppV β hF0)

/-- **Real-Lifted (`[ArchimedeanField R]`) `μ`-Shifted Cardinality Weak Duality & `OP_PSD_SCREEN`
(`FIX0`/`FIX1`) Corollary (`<= std3`):** -/
public theorem l0_depth_psd_card_dual_and_screen_R {R : Type u} [ArchimedeanField R]
    (P : UnifiedProb) (lam0 : RVec P.p) {ν : Fin P.p → NodeState} {K : Nat}
    {fit_lo μ : Rat} (C : RVec P.p)
    (hμ : 0 ≤ μ)
    (hcb : ∀ β : Fin P.p → R, P.BoxFeasR β → (∀ j : Fin P.p, ν j = .fixed0 → β j = 0) →
      ofRat fit_lo - finSumR (fun j : Fin P.p =>
        open Classical in if β j ≠ 0 then ofRat (C j) - ofRat (lam0 j) else 0) ≤
        P.l0ObjR lam0 β) :
    let g := fun j : Fin P.p => C j - lam0 j
    (∀ β : Fin P.p → R, P.BoxFeasR β → ConsistentR ν β → supportSizeR β ≤ K →
      ofRat (R := R) (cachedCardDualObj fit_lo g ν K μ) ≤ P.l0ObjR lam0 β) ∧
    (∀ (cutoff G : Rat) (β : Fin P.p → R) (j : Fin P.p),
      P.BoxFeasR β → ConsistentR ν β → supportSizeR β ≤ K →
      P.l0ObjR lam0 β ≤ ofRat cutoff →
      cutoff - cachedCardDualObj fit_lo g ν K μ ≤ G →
      ν j = .undec → C j + G < lam0 j + μ → β j = 0) ∧
    (∀ (cutoff G : Rat) (β : Fin P.p → R) (j : Fin P.p),
      P.BoxFeasR β → ConsistentR ν β → supportSizeR β ≤ K →
      P.l0ObjR lam0 β ≤ ofRat cutoff →
      cutoff - cachedCardDualObj fit_lo g ν K μ ≤ G →
      ν j = .undec → lam0 j + μ + G < C j → β j ≠ 0) := by
  intro g
  have hwd : ∀ (ν' : Fin P.p → NodeState),
      (∀ j : Fin P.p, ν j = .fixed0 → ν' j = .fixed0) →
      ∀ β : Fin P.p → R, P.BoxFeasR β → ConsistentR ν' β → supportSizeR β ≤ K →
        ofRat (R := R) (cachedCardDualObj fit_lo g ν' K μ) ≤ P.l0ObjR lam0 β := by
    intro ν' hmono β hβ hcons hcard
    have hbase := hcb β hβ (fun j h0 => (hcons j).1 (hmono j h0))
    let uAct : Nat := open Classical in
      finCount (fun j : Fin P.p => (ν' j == .undec) && !(β j == 0))
    have hcnt : supportSizeR β = nodeFixed1Count ν' + uAct := by
      classical
      have hdisj : ∀ j : Fin P.p, (ν' j == .fixed1) = true →
          ((ν' j == .undec) && !(β j == 0)) = false := by
        intro j hf1; cases hs : ν' j <;> simp_all
      unfold supportSizeR nodeFixed1Count; dsimp only [uAct]
      rw [← finCount_add_disjoint _ _ hdisj]
      refine finCount_congr fun j => ?_
      cases hs : ν' j
      · by_cases h0 : β j = 0 <;> simp [h0]
      · simp [(hcons j).1 hs]
      · simp [(hcons j).2 hs]
    have hrem : uAct ≤ K - nodeFixed1Count ν' := by omega
    have hmu_le : ofRat (R := R) ((uAct : Rat) * μ) ≤
        ofRat (((K - nodeFixed1Count ν' : Nat) : Rat) * μ) :=
      ofRat_le (Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.mpr hrem) hμ)
    have hmu_sum : ofRat (R := R) ((uAct : Rat) * μ) =
        finSumR (fun j : Fin P.p =>
          open Classical in if ν' j = .undec ∧ β j ≠ 0 then ofRat μ else 0) := by
      classical
      have hmul := finSum_ite_bool_const (fun j : Fin P.p => (ν' j == .undec) && !(β j == 0)) μ
      rw [← hmul, ofRat_finSum]
      refine finSumR_congr fun j => ?_
      cases ν' j <;> by_cases h0 : β j = 0 <;> simp [h0, ofRat_zero]
    have hcoord : finSumR (fun j : Fin P.p =>
          open Classical in if β j ≠ 0 then ofRat (R := R) (C j) - ofRat (lam0 j) else (0 : R)) ≤
        ofRat (R := R) (finSum (fun j : Fin P.p =>
          match ν' j with | .fixed0 => (0 : Rat) | .fixed1 => g j | .undec => max 0 (g j - μ))) +
        ofRat (R := R) ((uAct : Rat) * μ) := by
      rw [ofRat_finSum (R := R), hmu_sum, ← finSumR_add]
      refine finSumR_le fun j => ?_
      classical
      cases hs : ν' j with
      | fixed0 =>
        have hz := (hcons j).1 hs
        simp only [hz, ne_eq, not_true_eq_false, ↓reduceIte, reduceCtorEq, false_and, ofRat_zero]
        grind
      | fixed1 =>
        have hnz := (hcons j).2 hs
        simp only [hnz, ne_eq, not_false_eq_true, ↓reduceIte, reduceCtorEq, false_and]
        dsimp only [g]; rw [ofRat_sub]; grind
      | undec =>
        by_cases hz : β j = 0
        · simp only [hz, ne_eq, not_true_eq_false, ↓reduceIte, and_false]
          have := ofRat_le (R := R) (rat_le_max_left_psd 0 (g j - μ))
          rw [ofRat_zero] at this; grind
        · simp only [hz, ne_eq, not_false_eq_true, ↓reduceIte, and_self]
          have := ofRat_le (R := R) (rat_le_max_right_psd 0 (g j - μ))
          dsimp only [g] at this; rw [ofRat_sub, ofRat_sub] at this; grind
    unfold cachedCardDualObj
    rw [ofRat_sub, ofRat_sub]; grind
  refine ⟨hwd ν (fun _ h => h), ?_, ?_⟩
  · intro cutoff G β j hβ hcons hcard hU hG hu hscr
    by_cases h0 : β j = 0
    · exact h0
    · exfalso
      have hcons1 : ConsistentR (setAssign ν j .fixed1) β := fun i => by
        unfold setAssign; by_cases hi : i = j
        · subst hi; simp [h0]
        · simp [hi]; exact hcons i
      have hcnt1 : nodeFixed1Count (setAssign ν j .fixed1) ≤ supportSizeR β := by
        classical
        unfold nodeFixed1Count supportSizeR
        refine finCount_le fun i hi => ?_
        have hf1 : setAssign ν j .fixed1 i = .fixed1 := beq_iff_eq.mp hi
        simp [(hcons1 i).2 hf1]
      have hcnt_eq := nodeFixed1Count_setAssign_fixed1 ν j hu
      have hltK : nodeFixed1Count ν < K := by omega
      have hbd := hwd (setAssign ν j .fixed1) (fun i hi => by
        unfold setAssign; by_cases hij : i = j
        · subst hij; rw [hu] at hi; cases hi
        · simp [hij, hi]) β hβ hcons1 hcard
      have hle_q := (ofRat_le_iff (R := R)).mp (le_trans hbd hU)
      have hbud : ((K - nodeFixed1Count (setAssign ν j .fixed1) : Nat) : Rat) =
          ((K - nodeFixed1Count ν : Nat) : Rat) - 1 := by
        rw [hcnt_eq]
        have hnat : K - (nodeFixed1Count ν + 1) + 1 = K - nodeFixed1Count ν := by omega
        have hc := congrArg (fun n : Nat => (n : Rat)) hnat
        rw [Rat.natCast_add] at hc; grind
      have hdiff : finSum (fun i : Fin P.p =>
            match setAssign ν j .fixed1 i with
            | .fixed0 => 0 | .fixed1 => g i | .undec => max 0 (g i - μ)) -
          finSum (fun i : Fin P.p =>
            match ν i with
            | .fixed0 => 0 | .fixed1 => g i | .undec => max 0 (g i - μ)) =
          g j - max 0 (g j - μ) := by
        rw [← finSum_sub]
        rw [finSum_congr (g := fun i => if i = j then g j - max 0 (g j - μ) else 0) (fun i => by
          unfold setAssign; by_cases hij : i = j
          · subst hij; simp [hu]
          · simp [hij]; grind), finSum_ite_eq]
      have hdual_eq : cachedCardDualObj fit_lo g (setAssign ν j .fixed1) K μ =
          cachedCardDualObj fit_lo g ν K μ + (μ - g j + max 0 (g j - μ)) := by
        unfold cachedCardDualObj; rw [hbud]
        have h1 := hdiff; grind
      have hge := rat_le_max_left_psd 0 (g j - μ)
      dsimp only [g] at hdual_eq hge; grind
  · intro cutoff G β j hβ hcons hcard hU hG hu hscr h0
    have hcons0 : ConsistentR (setAssign ν j .fixed0) β := fun i => by
      unfold setAssign; by_cases hi : i = j
      · subst hi; simp [h0]
      · simp [hi]; exact hcons i
    have hbd := hwd (setAssign ν j .fixed0) (fun i hi => by
      unfold setAssign; by_cases hij : i = j
      · subst hij; simp
      · simp [hij, hi]) β hβ hcons0 hcard
    have hle_q := (ofRat_le_iff (R := R)).mp (le_trans hbd hU)
    have hcnt0 := nodeFixed1Count_setAssign_fixed0 ν j hu
    have hdiff : finSum (fun i : Fin P.p =>
          match setAssign ν j .fixed0 i with
          | .fixed0 => 0 | .fixed1 => g i | .undec => max 0 (g i - μ)) -
        finSum (fun i : Fin P.p =>
          match ν i with
          | .fixed0 => 0 | .fixed1 => g i | .undec => max 0 (g i - μ)) =
        -max 0 (g j - μ) := by
      rw [← finSum_sub]
      rw [finSum_congr (g := fun i => if i = j then -max 0 (g j - μ) else 0) (fun i => by
        unfold setAssign; by_cases hij : i = j
        · subst hij; simp [hu]; grind
        · simp [hij]; grind), finSum_ite_eq]
    have hdual_eq : cachedCardDualObj fit_lo g (setAssign ν j .fixed0) K μ =
        cachedCardDualObj fit_lo g ν K μ + max 0 (g j - μ) := by
      unfold cachedCardDualObj; rw [hcnt0]
      have h1 := hdiff; grind
    have hge := rat_le_max_right_psd 0 (g j - μ)
    dsimp only [g] at hdual_eq hge; grind

/-- **Unified `μ`-Shifted Cardinality Weak Duality & `OP_PSD_SCREEN` (`FIX0`/`FIX1`) Corollary
(`ℚ`, `<= std3`):** -/
public theorem l0_depth_psd_card_dual_and_screen
    (P : UnifiedProb) (lam0 : RVec P.p) {ν : Fin P.p → NodeState} {K : Nat}
    {fit_lo μ : Rat} (C : RVec P.p)
    (hμ : 0 ≤ μ)
    (hcb : ∀ β : RVec P.p, P.BoxFeas β → (∀ j : Fin P.p, ν j = .fixed0 → β j = 0) →
      fit_lo - finSum (fun j : Fin P.p => if β j ≠ 0 then C j - lam0 j else 0) ≤
        unifiedL0ObjSpec P lam0 β) :
    let g := fun j : Fin P.p => C j - lam0 j
    (∀ β : RVec P.p, P.BoxFeas β → Consistent ν β → supportCount β ≤ K →
      cachedCardDualObj fit_lo g ν K μ ≤ unifiedL0ObjSpec P lam0 β) ∧
    (∀ (cutoff G : Rat) (β : RVec P.p) (j : Fin P.p),
      P.BoxFeas β → Consistent ν β → supportCount β ≤ K →
      unifiedL0ObjSpec P lam0 β ≤ cutoff →
      cutoff - cachedCardDualObj fit_lo g ν K μ ≤ G →
      ν j = .undec → C j + G < lam0 j + μ → β j = 0) ∧
    (∀ (cutoff G : Rat) (β : RVec P.p) (j : Fin P.p),
      P.BoxFeas β → Consistent ν β → supportCount β ≤ K →
      unifiedL0ObjSpec P lam0 β ≤ cutoff →
      cutoff - cachedCardDualObj fit_lo g ν K μ ≤ G →
      ν j = .undec → lam0 j + μ + G < C j → β j ≠ 0) := by
  have hR := l0_depth_psd_card_dual_and_screen_R (R := Rat) P lam0 (ν := ν) (K := K) C hμ
    (fun β hβ hF0 => by
      have h1 := hcb β ((P.boxFeasR_ofRat_iff (R := Rat) β).mp hβ) hF0
      rw [unifiedL0ObjSpec_eq_l0ObjR_rat] at h1
      have hsumEq :
          finSumR (R := Rat) (fun j : Fin P.p =>
            @ite Rat (β j ≠ 0) (@instDecidableNot _ (Classical.propDecidable _))
              (ofRat (R := Rat) (C j) - ofRat (lam0 j)) 0) =
          finSum (fun j : Fin P.p => if β j ≠ 0 then C j - lam0 j else 0) :=
        finSum_congr fun j => by by_cases hz : β j = 0 <;> simp [hz, ofRat, id]
      rw [hsumEq]; exact h1)
  have hsz : ∀ β : RVec P.p, supportSizeR (R := Rat) β = supportCount β :=
    fun β => L0BwenProb.supportSizeR_ofRat (R := Rat) β
  refine ⟨fun β hβ hcons hcard => ?_, fun cutoff G β j hβ hcons hcard hU hG hu hscr => ?_,
    fun cutoff G β j hβ hcons hcard hU hG hu hscr => ?_⟩
  · rw [unifiedL0ObjSpec_eq_l0ObjR_rat]
    exact hR.1 β ((P.boxFeasR_ofRat_iff (R := Rat) β).mpr hβ) hcons (hsz β ▸ hcard)
  · rw [unifiedL0ObjSpec_eq_l0ObjR_rat] at hU
    exact hR.2.1 cutoff G β j ((P.boxFeasR_ofRat_iff (R := Rat) β).mpr hβ) hcons
      (hsz β ▸ hcard) hU hG hu hscr
  · rw [unifiedL0ObjSpec_eq_l0ObjR_rat] at hU
    exact hR.2.2 cutoff G β j ((P.boxFeasR_ofRat_iff (R := Rat) β).mpr hβ) hcons
      (hsz β ▸ hcard) hU hG hu hscr

end

/-! ## 4. Outward-Rounded `iv64` Bridge Lemmas & `R1 P1-5` `rb_hi` Monotonicity -/

public section

/-- **Outward-Rounded `iv64` Residual-Error Bridge (`l0c1_step_node_psd`, `<= std3`):**
For `d_lo = f64_sub_lo(f64_sub_lo(g_lo, b_ab), m_hi)`,
`d_hi = f64_sub_hi(f64_sub_hi(g_hi, b_ab), m_lo)`, and `e_ab = max(|d_lo|, |d_hi|)`:
`0 ≤ e_ab ∧ |G_ab - b_ab - M_ab| ≤ e_ab`. -/
public theorem iv64_psd_err_abs_le {G_ab M_ab : Rat}
    {g_lo g_hi b_ab m_lo m_hi s_lo s_hi d_lo d_hi e_ab : BitVec 64}
    (hGlo : f64ValRat g_lo ≤ G_ab) (hGhi : G_ab ≤ f64ValRat g_hi)
    (hMlo : f64ValRat m_lo ≤ M_ab) (hMhi : M_ab ≤ f64ValRat m_hi)
    (hSlo : f64ValRat s_lo ≤ f64ValRat g_lo - f64ValRat b_ab)
    (hShi : f64ValRat g_hi - f64ValRat b_ab ≤ f64ValRat s_hi)
    (hDlo : f64ValRat d_lo ≤ f64ValRat s_lo - f64ValRat m_hi)
    (hDhi : f64ValRat s_hi - f64ValRat m_lo ≤ f64ValRat d_hi)
    (hElo : (f64ValRat d_lo).abs ≤ f64ValRat e_ab)
    (hEhi : (f64ValRat d_hi).abs ≤ f64ValRat e_ab) :
    0 ≤ f64ValRat e_ab ∧ (G_ab - f64ValRat b_ab - M_ab).abs ≤ f64ValRat e_ab := by
  have h1 : f64ValRat d_lo ≤ G_ab - f64ValRat b_ab - M_ab := by grind
  have h2 : G_ab - f64ValRat b_ab - M_ab ≤ f64ValRat d_hi := by grind
  have hnn : 0 ≤ f64ValRat e_ab := Rat.le_trans (rat_abs_nonneg _) hElo
  have habs_lo := rat_abs_le_iff.mp hElo
  have habs_hi := rat_abs_le_iff.mp hEhi
  exact ⟨hnn, rat_abs_le_iff.mpr ⟨by grind, by grind⟩⟩

/-- Bit-level `iv_abs` (`&&& 0x7FFFFFFFFFFFFFFF#64`) specialization of `iv64_psd_err_abs_le`. -/
public theorem iv64_psd_err_max_fabs_le {G_ab M_ab : Rat}
    {g_lo g_hi b_ab m_lo m_hi s_lo s_hi d_lo d_hi e_ab : BitVec 64}
    (hGlo : f64ValRat g_lo ≤ G_ab) (hGhi : G_ab ≤ f64ValRat g_hi)
    (hMlo : f64ValRat m_lo ≤ M_ab) (hMhi : M_ab ≤ f64ValRat m_hi)
    (hSlo : f64ValRat s_lo ≤ f64ValRat g_lo - f64ValRat b_ab)
    (hShi : f64ValRat g_hi - f64ValRat b_ab ≤ f64ValRat s_hi)
    (hDlo : f64ValRat d_lo ≤ f64ValRat s_lo - f64ValRat m_hi)
    (hDhi : f64ValRat s_hi - f64ValRat m_lo ≤ f64ValRat d_hi)
    (hElo : f64ValRat (d_lo &&& 0x7FFFFFFFFFFFFFFF#64) ≤ f64ValRat e_ab)
    (hEhi : f64ValRat (d_hi &&& 0x7FFFFFFFFFFFFFFF#64) ≤ f64ValRat e_ab) :
    0 ≤ f64ValRat e_ab ∧ (G_ab - f64ValRat b_ab - M_ab).abs ≤ f64ValRat e_ab := by
  rw [f64ValRat_fabs] at hElo hEhi
  exact iv64_psd_err_abs_le hGlo hGhi hMlo hMhi hSlo hShi hDlo hDhi hElo hEhi

/-- **Outward-Rounded `iv64` Effective Curvature Bridge (`r_eff`, `<= std3`):**
`r_eff = f64_sub_lo(f64_add_lo(rho, b_diag), row_err_hi) ≥ 0` satisfies
`0 ≤ r_eff ≤ rho + b_diag - rowErr`. -/
public theorem iv64_psd_rho_eff_sound {rowErrExact : Rat}
    {rho b_diag sum_lo row_err_hi r_eff : BitVec 64}
    (hSumLo : f64ValRat sum_lo ≤ f64ValRat rho + f64ValRat b_diag)
    (hRowHi : rowErrExact ≤ f64ValRat row_err_hi)
    (hReffLo : f64ValRat r_eff ≤ f64ValRat sum_lo - f64ValRat row_err_hi)
    (hReffNN : 0 ≤ f64ValRat r_eff) :
    0 ≤ f64ValRat r_eff ∧
      f64ValRat r_eff ≤ f64ValRat rho + f64ValRat b_diag - rowErrExact :=
  ⟨hReffNN, by grind⟩

/-- **Outward-Rounded `iv64` Lifted Dual-Gradient Enclosure (`a_lo, a_hi`, `<= std3`):**
For `a_lo = f64_sub_lo(xty_lo, le_hi)` and `a_hi = f64_sub_hi(xty_hi, le_lo)`:
`a_lo ≤ (X_Sᵀ y)_a - (L η)_a ≤ a_hi`. -/
public theorem iv64_psd_grad_enclosure {xtyExact leExact : Rat}
    {xty_lo xty_hi le_lo le_hi a_lo a_hi : BitVec 64}
    (hXlo : f64ValRat xty_lo ≤ xtyExact) (hXhi : xtyExact ≤ f64ValRat xty_hi)
    (hLlo : f64ValRat le_lo ≤ leExact) (hLhi : leExact ≤ f64ValRat le_hi)
    (hAlo : f64ValRat a_lo ≤ f64ValRat xty_lo - f64ValRat le_hi)
    (hAhi : f64ValRat xty_hi - f64ValRat le_lo ≤ f64ValRat a_hi) :
    f64ValRat a_lo ≤ xtyExact - leExact ∧ xtyExact - leExact ≤ f64ValRat a_hi :=
  ⟨by grind, by grind⟩

/-- **Outward-Rounded `iv64` Lifted Data-Fit Lower Bound (`fit_lo`, `<= std3`):**
`fit_lo = f64_sub_lo(f64_mul_lo(0.5, yy_lo), f64_mul_hi(0.5, ee_hi)) ≤ ½ ‖y‖₂² - ½ ‖η‖₂²`. -/
public theorem iv64_psd_fit_lo_sound {yyExact eeExact : Rat}
    {yy_lo ee_hi half_yy_lo half_ee_hi fit_lo : BitVec 64}
    (hYlo : f64ValRat yy_lo ≤ yyExact) (hEhi : eeExact ≤ f64ValRat ee_hi)
    (hHy : f64ValRat half_yy_lo ≤ (1 / 2) * f64ValRat yy_lo)
    (hHe : (1 / 2) * f64ValRat ee_hi ≤ f64ValRat half_ee_hi)
    (hFit : f64ValRat fit_lo ≤ f64ValRat half_yy_lo - f64ValRat half_ee_hi) :
    f64ValRat fit_lo ≤ (1 / 2) * yyExact - (1 / 2) * eeExact := by
  grind

/-- **Half-Line Conjugate Soundness Over `[ArchimedeanField R]` (`<= std3`):** -/
public theorem halfConjHi_sound_R {R : Type u} [ArchimedeanField R]
    {c_hi rho a C : Rat} {b : Option Rat} {c : R}
    (hrho : 0 ≤ rho) (hc : c ≤ ofRat c_hi) (ha : 0 ≤ a)
    (hres : halfConjHi c_hi rho a b = some C) :
    ∀ x : R, ofRat a ≤ x → hiSatR b x →
      c * x - (ofRat rho / ofRat 2) * sqR x ≤ ofRat C := by
  intro x hax hbx
  have hx : (0 : R) ≤ x := le_trans (ofRat_nonneg ha) hax
  unfold halfConjHi at hres
  by_cases hr0 : rho = 0
  · subst hr0
    simp only [beq_self_eq_true, ↓reduceIte] at hres
    have hq0 : (ofRat (R := R) 0 / ofRat 2) * sqR x = 0 := by
      rw [← ofRat_div 0 2 (by decide), show (0 : Rat) / 2 = 0 by grind, ofRat_zero, zero_mul]
    rw [hq0]
    cases b with
    | none =>
      by_cases hc0 : c_hi ≤ 0
      · simp only [hc0, ↓reduceIte, Option.some.injEq] at hres; subst hres
        have h1 : c * x ≤ ofRat c_hi * x := mul_le_mul_of_nonneg_right hc hx
        have h2 : (-ofRat (R := R) c_hi) * ofRat a ≤ (-ofRat c_hi) * x :=
          mul_le_mul_of_nonneg_left hax (by rw [← ofRat_neg]; exact ofRat_nonneg (by grind))
        rw [ofRat_mul]; grind
      · simp [hc0] at hres
    | some bVal =>
      dsimp only [hiSatR] at hbx
      by_cases hc0 : 0 ≤ c_hi
      · simp only [hc0, ↓reduceIte, Option.some.injEq] at hres; subst hres
        have h1 : c * x ≤ ofRat c_hi * x := mul_le_mul_of_nonneg_right hc hx
        have h2 : ofRat c_hi * x ≤ ofRat c_hi * ofRat bVal :=
          mul_le_mul_of_nonneg_left hbx (ofRat_nonneg hc0)
        rw [ofRat_mul]; grind
      · simp only [hc0, ↓reduceIte, Option.some.injEq] at hres; subst hres
        have h1 : c * x ≤ ofRat c_hi * x := mul_le_mul_of_nonneg_right hc hx
        have h2 : (-ofRat (R := R) c_hi) * ofRat a ≤ (-ofRat c_hi) * x :=
          mul_le_mul_of_nonneg_left hax (by rw [← ofRat_neg]; exact ofRat_nonneg (by grind))
        rw [ofRat_mul]; grind
  · have hr0b : (rho == 0) = false := beq_false_of_ne hr0
    have hrpos : 0 < rho := by grind
    simp only [hr0b, Bool.false_eq_true, ↓reduceIte] at hres
    by_cases hlo : c_hi ≤ rho * a
    · simp only [hlo, ↓reduceIte, Option.some.injEq] at hres; subst hres
      have h := halfConj_fenchel_ineq_lo_R (ofRat_nonneg hrho) hc (ofRat_nonneg ha) hax
        (by rw [← ofRat_mul]; exact ofRat_le hlo)
      rw [ofRat_sub, ofRat_mul, ofRat_mul, ofRat_div rho 2 (by decide), ofRat_sq]; exact h
    · simp only [hlo, ↓reduceIte] at hres
      cases b with
      | none =>
        simp only [Option.some.injEq] at hres; subst hres
        have h := halfConj_fenchel_ineq_quad_R (ofRat_pos hrpos) hc hx
        rw [ofRat_div _ _ (by grind), ofRat_sq, ofRat_mul]; exact h
      | some bVal =>
        dsimp only [hiSatR] at hbx
        by_cases hhi : rho * bVal ≤ c_hi
        · simp only [hhi, ↓reduceIte, Option.some.injEq] at hres; subst hres
          have h := halfConj_fenchel_ineq_hi_R (ofRat_nonneg hrho) hc hx hbx
            (by rw [← ofRat_mul]; exact ofRat_le hhi)
          rw [ofRat_sub, ofRat_mul, ofRat_mul, ofRat_div rho 2 (by decide), ofRat_sq]; exact h
        · simp only [hhi, ↓reduceIte, Option.some.injEq] at hres; subst hres
          have h := halfConj_fenchel_ineq_quad_R (ofRat_pos hrpos) hc hx
          rw [ofRat_div _ _ (by grind), ofRat_sq, ofRat_mul]; exact h

/-- **Coordinate Conjugate With Custom `rho_eff` Soundness (`[ArchimedeanField R]`, `<= std3`):** -/
public theorem coordConjHiWithRho_sound_R {R : Type u} [ArchimedeanField R]
    (P : UnifiedProb) (j : Fin P.p) {rho_eff v_lo v_hi C : Rat} {v : R}
    (hrho : 0 ≤ rho_eff) (hv_lo : ofRat v_lo ≤ v) (hv_hi : v ≤ ofRat v_hi)
    (hres : coordConjHiWithRho P j rho_eff v_lo v_hi = some C) :
    ∀ z : R, loSatR (P.lo j) z → hiSatR (P.hi j) z →
      v * z ≤ penCoordWithRhoR (ofRat (P.lamPos j)) (ofRat (P.lamNeg j)) (ofRat rho_eff) z +
        ofRat C := by
  let aPos : Rat := match P.lo j with | none => 0 | some l => if 0 ≤ l then l else 0
  let aNeg : Rat := match P.hi j with | none => 0 | some h => if h ≤ 0 then -h else 0
  let bNeg : Option Rat := match P.lo j with | none => none | some l => some (-l)
  have haPos0 : 0 ≤ aPos := by
    dsimp only [aPos]; cases P.lo j with | none => decide | some l => split <;> grind
  have haNeg0 : 0 ≤ aNeg := by
    dsimp only [aNeg]; cases P.hi j with | none => decide | some h => split <;> grind
  have haPos_le : ∀ z : R, 0 ≤ z → loSatR (P.lo j) z → ofRat aPos ≤ z := by
    intro z hz hlo; dsimp only [aPos]
    cases hl : P.lo j with
    | none => rw [ofRat_zero]; exact hz
    | some l =>
      rw [hl] at hlo; dsimp only [loSatR] at hlo
      dsimp only; split
      · exact hlo
      · rw [ofRat_zero]; exact hz
  have haNeg_le : ∀ y : R, 0 ≤ y → hiSatR (P.hi j) (-y) → ofRat aNeg ≤ y := by
    intro y hy hhi; dsimp only [aNeg]
    cases hh : P.hi j with
    | none => rw [ofRat_zero]; exact hy
    | some h =>
      rw [hh] at hhi; dsimp only [hiSatR] at hhi
      dsimp only; split
      · rw [ofRat_neg]; grind
      · rw [ofRat_zero]; exact hy
  have hbNeg_sat : ∀ y : R, loSatR (P.lo j) (-y) → hiSatR bNeg y := by
    intro y hlo; dsimp only [bNeg]
    cases hl : P.lo j with
    | none => trivial
    | some l => rw [hl] at hlo; dsimp only [loSatR, hiSatR] at hlo ⊢; rw [ofRat_neg]; grind
  have hcp_le : v - ofRat (P.lamPos j) ≤ ofRat (v_hi - P.lamPos j) := by rw [ofRat_sub]; grind
  have hcn_le : -v - ofRat (P.lamNeg j) ≤ ofRat (-v_lo - P.lamNeg j) := by
    rw [ofRat_sub, ofRat_neg]; grind
  have hpos_branch : ∀ z : R, 0 ≤ z → loSatR (P.lo j) z → hiSatR (P.hi j) z →
      (v - ofRat (P.lamPos j)) * z - (ofRat rho_eff / ofRat 2) * sqR z ≤ ofRat C := by
    intro z hz hlo hhi
    unfold coordConjHiWithRho at hres; dsimp only at hres
    cases hp : (match P.hi j with | none => true | some h => decide (0 ≤ h)) with
    | false =>
      cases hh : P.hi j with
      | none => simp [hh] at hp
      | some h =>
        rw [hh] at hp hhi; dsimp only [hiSatR] at hhi
        have hlt : h < 0 := by have : ¬(0 ≤ h) := of_decide_eq_false hp; grind
        have := ofRat_lt (R := R) hlt; rw [ofRat_zero] at this; grind
    | true =>
      cases hn : (match P.lo j with | none => true | some l => decide (l ≤ 0)) with
      | false =>
        simp only [hp, hn, ↓reduceIte] at hres
        exact halfConjHi_sound_R hrho hcp_le haPos0 hres z (haPos_le z hz hlo) hhi
      | true =>
        simp only [hp, hn, ↓reduceIte] at hres
        cases hpo : halfConjHi (v_hi - P.lamPos j) rho_eff
            (match P.lo j with | none => 0 | some l => if 0 ≤ l then l else 0) (P.hi j) with
        | none => simp [hpo] at hres
        | some cp =>
          cases hno : halfConjHi (-v_lo - P.lamNeg j) rho_eff
              (match P.hi j with | none => 0 | some h => if h ≤ 0 then -h else 0)
              (match P.lo j with | none => none | some l => some (-l)) with
          | none => simp [hpo, hno] at hres
          | some cn =>
            simp only [hpo, hno, Option.some.injEq] at hres
            have h1 := halfConjHi_sound_R hrho hcp_le haPos0 hpo z (haPos_le z hz hlo) hhi
            have hle : cp ≤ C := by rw [← hres]; split <;> grind
            exact le_trans h1 (ofRat_le hle)
  have hneg_branch : ∀ y : R, 0 ≤ y → loSatR (P.lo j) (-y) → hiSatR (P.hi j) (-y) →
      (-v - ofRat (P.lamNeg j)) * y - (ofRat rho_eff / ofRat 2) * sqR y ≤ ofRat C := by
    intro y hy hlo hhi
    unfold coordConjHiWithRho at hres; dsimp only at hres
    cases hn : (match P.lo j with | none => true | some l => decide (l ≤ 0)) with
    | false =>
      cases hl : P.lo j with
      | none => simp [hl] at hn
      | some l =>
        rw [hl] at hn hlo; dsimp only [loSatR] at hlo
        have hgt : 0 < l := by have : ¬(l ≤ 0) := of_decide_eq_false hn; grind
        have := ofRat_lt (R := R) hgt; rw [ofRat_zero] at this; grind
    | true =>
      cases hp : (match P.hi j with | none => true | some h => decide (0 ≤ h)) with
      | false =>
        simp only [hp, hn, ↓reduceIte] at hres
        exact halfConjHi_sound_R hrho hcn_le haNeg0 hres y (haNeg_le y hy hhi) (hbNeg_sat y hlo)
      | true =>
        simp only [hp, hn, ↓reduceIte] at hres
        cases hpo : halfConjHi (v_hi - P.lamPos j) rho_eff
            (match P.lo j with | none => 0 | some l => if 0 ≤ l then l else 0) (P.hi j) with
        | none => simp [hpo] at hres
        | some cp =>
          cases hno : halfConjHi (-v_lo - P.lamNeg j) rho_eff
              (match P.hi j with | none => 0 | some h => if h ≤ 0 then -h else 0)
              (match P.lo j with | none => none | some l => some (-l)) with
          | none => simp [hpo, hno] at hres
          | some cn =>
            simp only [hpo, hno, Option.some.injEq] at hres
            have h1 := halfConjHi_sound_R hrho hcn_le haNeg0 hno y
              (haNeg_le y hy hhi) (hbNeg_sat y hlo)
            have hle : cn ≤ C := by rw [← hres]; split <;> grind
            exact le_trans h1 (ofRat_le hle)
  intro z hlo hhi
  unfold penCoordWithRhoR
  rcases le_total (0 : R) z with hz | hz
  · have h1 := hpos_branch z hz hlo hhi
    have hpos : posPartR z = z := by unfold posPartR; simp [hz]
    have hneg : negPartR z = 0 := by
      unfold negPartR; by_cases h0 : z ≤ 0
      · have : z = 0 := le_antisymm h0 hz; subst this; simp; grind
      · simp [h0]
    rw [hpos, hneg]; grind
  · have hny : (0 : R) ≤ -z := by grind
    have hlo' : loSatR (P.lo j) (-(-z)) := by
      have : -(-z) = z := by grind
      rwa [this]
    have hhi' : hiSatR (P.hi j) (-(-z)) := by
      have : -(-z) = z := by grind
      rwa [this]
    have h1 := hneg_branch (-z) hny hlo' hhi'
    have hpos : posPartR z = 0 := by
      unfold posPartR; by_cases h0 : 0 ≤ z
      · have : z = 0 := le_antisymm hz h0; subst this; simp
      · simp [h0]
    have hneg : negPartR z = -z := by unfold negPartR; simp [hz]
    have hsq : sqR (-z) = sqR z := by unfold sqR; grind
    rw [hsq] at h1; rw [hpos, hneg]; grind

/-- **Coordinate Conjugate With Custom `rho_eff` Soundness (`ℚ`, `<= std3`):** -/
public theorem coordConjHiWithRho_sound (P : UnifiedProb) (j : Fin P.p)
    {rho_eff v v_lo v_hi C : Rat}
    (hrho : 0 ≤ rho_eff) (hv_lo : v_lo ≤ v) (hv_hi : v ≤ v_hi)
    (hres : coordConjHiWithRho P j rho_eff v_lo v_hi = some C) :
    ∀ z : Rat, loSat (P.lo j) z → hiSat (P.hi j) z →
      v * z ≤ penCoordWithRho (P.lamPos j) (P.lamNeg j) rho_eff z + C := by
  intro z hlo hhi
  have h1 := coordConjHiWithRho_sound_R (R := Rat) P j hrho hv_lo hv_hi hres z
    (by unfold loSatR; unfold loSat at hlo; cases hl : P.lo j <;> rw [hl] at hlo <;> exact hlo)
    (by unfold hiSatR; unfold hiSat at hhi; cases hh : P.hi j <;> rw [hh] at hhi <;> exact hhi)
  unfold penCoordWithRhoR at h1; unfold penCoordWithRho
  have hp : posPartR (R := Rat) z = ratPosPart z := (ofRat_posPart (R := Rat) z).symm
  have hn : negPartR (R := Rat) z = ratNegPart z := (ofRat_negPart (R := Rat) z).symm
  dsimp only [ofRat, id] at h1; rw [hp, hn] at h1; exact h1

/-- **`R1 P1-5` Half-Line Conjugate `ρ`-Antitonicity (`<= std3`):**
Lowering effective curvature (`0 ≤ rho₁ ≤ rho₂`) monotonically INCREASES `halfConjHi`
(`halfConjHi c_hi rho₂ a b ≤ halfConjHi c_hi rho₁ a b`)! -/
public theorem halfConjHi_anti_mono_rho {c_hi rho₁ rho₂ a C₁ C₂ : Rat} {b : Option Rat}
    (hρ1 : 0 ≤ rho₁) (hρ12 : rho₁ ≤ rho₂) (ha : 0 ≤ a) (hab : hiSat b a)
    (h1 : halfConjHi c_hi rho₁ a b = some C₁) (h2 : halfConjHi c_hi rho₂ a b = some C₂) :
    C₂ ≤ C₁ := by
  have hmono_x : ∀ x : Rat, a ≤ x → hiSat b x →
      c_hi * x - (rho₂ / 2) * ratSq x ≤ C₁ := fun x hax hbx => by
    have h1x := halfConjHi_sound hρ1 Rat.le_refl ha h1 x hax hbx
    have hsq := ratSq_nonneg x
    have hdiff := Rat.mul_le_mul_of_nonneg_right (by grind : rho₁ / 2 ≤ rho₂ / 2) hsq
    grind
  by_cases hr2 : rho₂ = 0
  · subst hr2
    have hr1 : rho₁ = 0 := by grind
    subst hr1; rw [h1] at h2; cases h2; exact Rat.le_refl
  · unfold halfConjHi at h2
    have hr2b : (rho₂ == 0) = false := beq_false_of_ne hr2
    have hr2pos : 0 < rho₂ := by grind
    simp only [hr2b, Bool.false_eq_true, ↓reduceIte] at h2
    by_cases hlo : c_hi ≤ rho₂ * a
    · simp only [hlo, ↓reduceIte, Option.some.injEq] at h2; subst h2
      exact hmono_x a Rat.le_refl hab
    · simp only [hlo, ↓reduceIte] at h2
      have hEvalStar : c_hi * (c_hi / rho₂) - (rho₂ / 2) * ratSq (c_hi / rho₂) =
          ratSq c_hi / (2 * rho₂) := by
        unfold ratSq; grind
      have haLt : a ≤ c_hi / rho₂ := (rat_le_div_iff hr2pos).mpr (by grind)
      cases b with
      | none =>
        simp only [Option.some.injEq] at h2; subst h2
        rw [← hEvalStar]; exact hmono_x (c_hi / rho₂) haLt trivial
      | some bVal =>
        by_cases hhi : rho₂ * bVal ≤ c_hi
        · simp only [hhi, ↓reduceIte, Option.some.injEq] at h2; subst h2
          exact hmono_x bVal hab Rat.le_refl
        · simp only [hhi, ↓reduceIte, Option.some.injEq] at h2; subst h2
          have hbLe : c_hi / rho₂ ≤ bVal := (rat_div_le_iff hr2pos).mpr (by grind)
          rw [← hEvalStar]; exact hmono_x (c_hi / rho₂) haLt hbLe

/-- **`R1 P1-5` Coordinate Conjugate `ρ`-Antitonicity (`<= std3`):**
Lowering effective curvature (`0 ≤ rho₁ ≤ rho₂`) monotonically INCREASES `coordConjHiWithRho`! -/
public theorem coordConjHiWithRho_anti_mono_rho (P : UnifiedProb) (j : Fin P.p)
    {rho₁ rho₂ v_lo v_hi C₁ C₂ : Rat}
    (hρ1 : 0 ≤ rho₁) (hρ12 : rho₁ ≤ rho₂)
    (h1 : coordConjHiWithRho P j rho₁ v_lo v_hi = some C₁)
    (h2 : coordConjHiWithRho P j rho₂ v_lo v_hi = some C₂) :
    C₂ ≤ C₁ := by
  have hbox := P.hbox j
  have hpos_ab : (match P.hi j with | none => true | some h => decide (0 ≤ h)) = true →
      (0 : Rat) ≤ (match P.lo j with | none => (0 : Rat) | some l => if 0 ≤ l then l else 0) ∧
      hiSat (P.hi j)
        (match P.lo j with | none => (0 : Rat) | some l => if 0 ≤ l then l else 0) := by
    intro hp
    cases hl : P.lo j <;> cases hh : P.hi j <;> simp only [hl, hh] at hbox hp ⊢
    · exact ⟨Rat.le_refl, trivial⟩
    · dsimp only [hiSat]; exact ⟨Rat.le_refl, of_decide_eq_true hp⟩
    · split <;> exact ⟨by grind, trivial⟩
    · unfold optBoundLe at hbox
      have hlh : _ ≤ _ := of_decide_eq_true hbox
      have hh0 : (0 : Rat) ≤ _ := of_decide_eq_true hp
      dsimp only [hiSat]; split <;> exact ⟨by grind, by grind⟩
  have hneg_ab : (match P.lo j with | none => true | some l => decide (l ≤ 0)) = true →
      (0 : Rat) ≤ (match P.hi j with | none => (0 : Rat) | some h => if h ≤ 0 then -h else 0) ∧
      hiSat (match P.lo j with | none => none | some l => some (-l))
        (match P.hi j with | none => (0 : Rat) | some h => if h ≤ 0 then -h else 0) := by
    intro hn
    cases hl : P.lo j <;> cases hh : P.hi j <;> simp only [hl, hh] at hbox hn ⊢
    · exact ⟨Rat.le_refl, trivial⟩
    · split <;> exact ⟨by grind, trivial⟩
    · dsimp only [hiSat]; have hl0 : _ ≤ (0 : Rat) := of_decide_eq_true hn
      exact ⟨Rat.le_refl, by grind⟩
    · unfold optBoundLe at hbox
      have hlh : _ ≤ _ := of_decide_eq_true hbox
      have hl0 : _ ≤ (0 : Rat) := of_decide_eq_true hn
      dsimp only [hiSat]; split <;> exact ⟨by grind, by grind⟩
  unfold coordConjHiWithRho at h1 h2; dsimp only at h1 h2
  cases hp : (match P.hi j with | none => true | some h => decide (0 ≤ h)) <;>
    cases hn : (match P.lo j with | none => true | some l => decide (l ≤ 0)) <;>
    simp only [hp, hn, ↓reduceIte] at h1 h2
  · cases h2
  · have ⟨ha, hab⟩ := hneg_ab hn
    exact halfConjHi_anti_mono_rho hρ1 hρ12 ha hab h1 h2
  · have ⟨ha, hab⟩ := hpos_ab hp
    exact halfConjHi_anti_mono_rho hρ1 hρ12 ha hab h1 h2
  · have ⟨haP, habP⟩ := hpos_ab hp
    have ⟨haN, habN⟩ := hneg_ab hn
    cases hp1 : halfConjHi (v_hi - P.lamPos j) rho₁
        (match P.lo j with | none => 0 | some l => if 0 ≤ l then l else 0) (P.hi j) with
    | none => simp [hp1] at h1
    | some cp1 =>
      cases hn1 : halfConjHi (-v_lo - P.lamNeg j) rho₁
          (match P.hi j with | none => 0 | some h => if h ≤ 0 then -h else 0)
          (match P.lo j with | none => none | some l => some (-l)) with
      | none => simp [hp1, hn1] at h1
      | some cn1 =>
        cases hp2 : halfConjHi (v_hi - P.lamPos j) rho₂
            (match P.lo j with | none => 0 | some l => if 0 ≤ l then l else 0) (P.hi j) with
        | none => simp [hp2] at h2
        | some cp2 =>
          cases hn2 : halfConjHi (-v_lo - P.lamNeg j) rho₂
              (match P.hi j with | none => 0 | some h => if h ≤ 0 then -h else 0)
              (match P.lo j with | none => none | some l => some (-l)) with
          | none => simp [hp2, hn2] at h2
          | some cn2 =>
            simp only [hp1, hn1, Option.some.injEq] at h1
            simp only [hp2, hn2, Option.some.injEq] at h2
            have hP := halfConjHi_anti_mono_rho hρ1 hρ12 haP habP hp1 hp2
            have hN := halfConjHi_anti_mono_rho hρ1 hρ12 haN habN hn1 hn2
            rw [← h1, ← h2]; split <;> split <;> grind

/-- **`R1 P1-5` Outward-Rounded `l0c1_half_conj_hi` `rb_hi = f64_mul_hi` Soundness &
`ρ`-Monotonicity (`BitVec 64`, `<= std3`):**
Models the upper-endpoint branch `rb_hi = f64_mul_hi(rho_eff, b)` (`bar_c ≥ rb_hi`) of
`l0c1_half_conj_hi` / `l0c1_coord_conj_hi_rho` and proves soundness for EVERY `rho_true ≥ rho_eff`
and EVERY `x ∈ [0, b]`:
`c * x - (rho_true / 2) * x² ≤ f64ValRat res`!
(Proves why `rb_hi = f64_mul_hi` is mandatory — `f64_mul_lo` would break `rho_eff * b ≤ bar_c`!) -/
public theorem l0c1_half_conj_hi_rb_hi_sound {c rho_true : Rat}
    {bar_c rho_eff b rb_hi lin_hi b_sq_lo rho_b2_lo quad_lo res : BitVec 64}
    (hρ0 : 0 ≤ f64ValRat rho_eff)
    (hρMono : f64ValRat rho_eff ≤ rho_true)
    (hc : c ≤ f64ValRat bar_c)
    (hRbHi : f64ValRat rho_eff * f64ValRat b ≤ f64ValRat rb_hi)
    (hBranch : f64ValRat rb_hi ≤ f64ValRat bar_c)
    (hLinHi : f64ValRat bar_c * f64ValRat b ≤ f64ValRat lin_hi)
    (hBsqLo : f64ValRat b_sq_lo ≤ f64ValRat b * f64ValRat b)
    (hRb2Lo : f64ValRat rho_b2_lo ≤ f64ValRat rho_eff * f64ValRat b_sq_lo)
    (hQuadLo : f64ValRat quad_lo ≤ (1 / 2) * f64ValRat rho_b2_lo)
    (hResHi : f64ValRat lin_hi - f64ValRat quad_lo ≤ f64ValRat res)
    {x : Rat} (hx0 : 0 ≤ x) (hxb : x ≤ f64ValRat b) :
    c * x - (rho_true / 2) * ratSq x ≤ f64ValRat res := by
  have hslope : f64ValRat rho_eff * f64ValRat b ≤ f64ValRat bar_c := Rat.le_trans hRbHi hBranch
  have hquad_eff : f64ValRat quad_lo ≤ (f64ValRat rho_eff / 2) * ratSq (f64ValRat b) := by
    have h1 := Rat.mul_le_mul_of_nonneg_left hBsqLo hρ0
    unfold ratSq; grind
  have hhi := halfConj_fenchel_ineq_hi hρ0 hc hx0 hxb hslope
  have hmono := Rat.mul_le_mul_of_nonneg_right (by grind : f64ValRat rho_eff / 2 ≤ rho_true / 2)
    (ratSq_nonneg x)
  grind

/-- **`R1 P1-5` Outward-Rounded `l0c1_coord_conj_hi_rho` Monotonicity & Bridge
(`BitVec 64`, `<= std3`):**
For ANY `rho_eff` with `0 ≤ f64ValRat rho_eff ≤ rho_true`, if `l0c1_coord_conj_hi_rho` returns a
finite `BitVec 64` `res` bounding both half-lines at `rho_eff` on `[v_lo, v_hi]`, then `res` is
simultaneously a valid coordinate conjugate upper bound for `rho_true` over EVERY `v ∈ [v_lo, v_hi]`
and EVERY box-feasible `z ∈ [P.lo j, P.hi j]`! -/
public theorem l0c1_coord_conj_hi_rho_sound (P : UnifiedProb) (j : Fin P.p)
    {rho_true : Rat} {rho_eff v_lo v_hi res : BitVec 64}
    (hρMono : f64ValRat rho_eff ≤ rho_true)
    (hPos : ∀ z : Rat, 0 ≤ z → loSat (P.lo j) z → hiSat (P.hi j) z →
      (f64ValRat v_hi - P.lamPos j) * z - (f64ValRat rho_eff / 2) * ratSq z ≤ f64ValRat res)
    (hNeg : ∀ y : Rat, 0 ≤ y → loSat (P.lo j) (-y) → hiSat (P.hi j) (-y) →
      (-f64ValRat v_lo - P.lamNeg j) * y - (f64ValRat rho_eff / 2) * ratSq y ≤ f64ValRat res)
    {v z : Rat} (hvlo : f64ValRat v_lo ≤ v) (hvhi : v ≤ f64ValRat v_hi)
    (hlo : loSat (P.lo j) z) (hhi : hiSat (P.hi j) z) :
    v * z ≤ penCoordWithRho (P.lamPos j) (P.lamNeg j) rho_true z + f64ValRat res := by
  unfold penCoordWithRho ratPosPart ratNegPart
  by_cases hz : 0 ≤ z
  · have h1 := hPos z hz hlo hhi
    have hv := Rat.mul_le_mul_of_nonneg_right hvhi hz
    have hρ := Rat.mul_le_mul_of_nonneg_right (by grind : f64ValRat rho_eff / 2 ≤ rho_true / 2)
      (ratSq_nonneg z)
    by_cases hz0 : z ≤ 0
    · have : z = 0 := by grind
      subst this; simp [ratSq] at h1 ⊢; grind
    · simp only [hz, hz0, ↓reduceIte]; grind
  · have hny : 0 ≤ -z := by grind
    have h1 := hNeg (-z) hny (by simpa using hlo) (by simpa using hhi)
    have hv := Rat.mul_le_mul_of_nonneg_right (by grind : -v ≤ -f64ValRat v_lo) hny
    have hsq : ratSq (-z) = ratSq z := by unfold ratSq; grind
    have hρ := Rat.mul_le_mul_of_nonneg_right (by grind : f64ValRat rho_eff / 2 ≤ rho_true / 2)
      (ratSq_nonneg z)
    rw [hsq] at h1
    have hle : z ≤ 0 := by grind
    simp only [hz, hle, ↓reduceIte]; grind

end

/-! ## 5. Strict `<= std3` Compile-Time Axiom Guards -/

#assert_std3 sortedCols_injective
#assert_std3 finSumR_eq_subSum_of_supp
#assert_std3 finSum_eq_subSum_of_supp
#assert_std3 subspace_matVec_eq_zero_leakage_R
#assert_std3 subspace_matVec_eq_zero_leakage
#assert_std3 subspace_res_normSq_zero_leakage_R
#assert_std3 subspace_res_normSq_zero_leakage
#assert_std3 subspace_subtree_fixed0_mono_R
#assert_std3 subspace_subtree_fixed0_mono
#assert_std3 subspace_subtree_raw_fixed0_mono_R
#assert_std3 subspace_subtree_raw_fixed0_mono
#assert_std3 lowerTri_matMulT_trunc
#assert_std3 lowerTri_matVecM_trunc
#assert_std3 sdd_amgm_quad_ge_R
#assert_std3 sdd_amgm_quad_ge
#assert_std3 sdd_psd_split_quad_ge_R
#assert_std3 sdd_psd_split_quad_ge
#assert_std3 unifiedL0ObjSpec_eq_l0ObjR_rat
#assert_std3 l0_depth_psd_quad_lower_bound_R
#assert_std3 l0_depth_psd_quad_lower_bound
#assert_std3 l0_depth_psd_dual_lb_R
#assert_std3 l0_depth_psd_dual_lb
#assert_std3 l0_depth_psd_mc_dual_lb_R
#assert_std3 l0_depth_psd_mc_dual_lb
#assert_std3 dyadic48_weights_simplex
#assert_std3 l0_depth_psd_mc_cached_dual_bound
#assert_std3 l0_depth_psd_card_dual_and_screen_R
#assert_std3 l0_depth_psd_card_dual_and_screen
#assert_std3 iv64_psd_err_abs_le
#assert_std3 iv64_psd_err_max_fabs_le
#assert_std3 iv64_psd_rho_eff_sound
#assert_std3 iv64_psd_grad_enclosure
#assert_std3 iv64_psd_fit_lo_sound
#assert_std3 halfConjHi_sound_R
#assert_std3 coordConjHiWithRho_sound_R
#assert_std3 coordConjHiWithRho_sound
#assert_std3 halfConjHi_anti_mono_rho
#assert_std3 coordConjHiWithRho_anti_mono_rho
#assert_std3 l0c1_half_conj_hi_rb_hi_sound
#assert_std3 l0c1_coord_conj_hi_rho_sound

end LeanQbe.T.Examples.NumOpt.Spec
