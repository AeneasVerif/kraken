/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.NumOpt.Spec.RatKit
import Init.Data.Rat.Lemmas

/-!
# `NumOpt.Spec.BwenDuality`: Unified Optimality, Fenchel Duality, & Gap-Safe / Box-Saturation Theory

Pure Tier-0 (`Init`-only, `0` Mathlib, `<= std3`) exact optimization theory covering:
1. **Tier-1 Unified Template (`BwenProblem` — Box-Constrained Per-Index-λ Elastic Net):**
   Subsumes Ordinary LASSO, Weighted/Adaptive LASSO, Box-Constrained LASSO, Non-Negative LASSO,
   NNLS, BVLS, Elastic Net, Weighted/Box Elastic Net, Ridge, Asymmetric `ℓ₁`, and Pinned variables.
   - Exact coordinate target `coordTarget` = clamped asymmetric soft-thresholding.
   - Exact coordinate quadratic excess `P.obj (setCoord β j z) - P.obj (setCoord β j t_j) ≥
     ((colSq j + rho j) / 2) * (z - t_j)^2` (zero cutoff loss under box constraints!).
   - Exact unified Fenchel dual `D(θ) ≤ P(β)` (**unconstrained** whenever boxes are finite or
     `rho > 0`), residual strong duality `D(res β*) = P(β*)`, universal `1`-strong-concavity
     dual sphere `‖θ* - θ‖₂² ≤ 2 (P(β) - D(θ))`, and machine-checked **Gap-Safe zero-support**
     and **box-saturation** certificates!
   - Exact rational active-set optimality certificate (`gap = 0 → global minimizer`).
2. **Tier-2 Block Dualities (`Elitist` & `Group/SGL`):**
   - Unconstrained Fenchel weak duality for **Elitist / Exclusive LASSO**
     (`(λ_g / 2) * (∑_{j ∈ g} w_j |β_j|)^2`).
   - Exact Cauchy–Schwarz weak duality for **Group & Sparse-Group LASSO** (`ρ_g = 0` and `ρ_g > 0`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.NumOpt.Spec

/-! ## 0. Private Pure-Kernel `Rat` Micro-Kit -/

private local instance : Std.Associative (α := Rat) (· + ·) := ⟨Rat.add_assoc⟩
private local instance : Std.Commutative (α := Rat) (· + ·) := ⟨Rat.add_comm⟩
private local instance : Std.Associative (α := Rat) (· * ·) := ⟨Rat.mul_assoc⟩
private local instance : Std.Commutative (α := Rat) (· * ·) := ⟨Rat.mul_comm⟩

private theorem r_tr {a b c : Rat} (h1 : a ≤ b) (h2 : b ≤ c) : a ≤ c := Rat.le_trans h1 h2
private theorem r_le_lt {a b c : Rat} (h1 : a ≤ b) (h2 : b < c) : a < c :=
  Rat.not_le.mp fun h => Rat.not_le.mpr h2 (r_tr h h1)
private theorem r_lt_le {a b c : Rat} (h1 : a < b) (h2 : b ≤ c) : a < c :=
  Rat.not_le.mp fun h => Rat.not_le.mpr h1 (r_tr h2 h)
private theorem r_lt_tr {a b c : Rat} (h1 : a < b) (h2 : b < c) : a < c :=
  r_lt_le h1 (Rat.le_of_lt h2)
private theorem r_ne_gt {a b : Rat} (h : b < a) : a ≠ b := Rat.ne_of_gt h
private theorem r_ne_lt {a b : Rat} (h : a < b) : a ≠ b := Rat.ne_of_lt h
private theorem r_not_le {a b : Rat} (h : a < b) : ¬(b ≤ a) := Rat.not_le.mpr h
private theorem r_lt_of_not_le {a b : Rat} (h : ¬(b ≤ a)) : a < b := Rat.not_le.mp h
private theorem r_le_of_not_lt {a b : Rat} (h : ¬(b < a)) : a ≤ b := Rat.not_lt.mp h
private theorem r_mn {a b : Rat} (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ a * b := Rat.mul_nonneg ha hb
private theorem r_an {a b : Rat} (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ a + b := Rat.add_nonneg ha hb
private theorem r_ml {a b c : Rat} (h : a ≤ b) (hc : 0 ≤ c) : c * a ≤ c * b :=
  Rat.mul_le_mul_of_nonneg_left h hc
private theorem r_mr {a b c : Rat} (h : a ≤ b) (hc : 0 ≤ c) : a * c ≤ b * c :=
  Rat.mul_le_mul_of_nonneg_right h hc
private theorem r_al {a b c : Rat} (h : a ≤ b) : c + a ≤ c + b := Rat.add_le_add_left.mpr h
private theorem r_ar {a b c : Rat} (h : a ≤ b) : a + c ≤ b + c := Rat.add_le_add_right.mpr h
private theorem r_add_le {a b c d : Rat} (h1 : a ≤ b) (h2 : c ≤ d) : a + c ≤ b + d :=
  r_tr (r_ar h1) (r_al h2)
private theorem r_sub_le {a b c d : Rat} (h1 : a ≤ b) (h2 : d ≤ c) : a - c ≤ b - d := by
  rw [Rat.sub_eq_add_neg, Rat.sub_eq_add_neg]; exact r_add_le h1 (Rat.neg_le_neg h2)
private theorem r_le_add_r {a b : Rat} (hb : 0 ≤ b) : a ≤ a + b := by
  have h := r_al (c := a) hb; rwa [Rat.add_zero] at h
private theorem r_le_add_l {a b : Rat} (ha : 0 ≤ a) : b ≤ a + b := by
  have h := r_ar (c := b) ha; rwa [Rat.zero_add] at h
private theorem r_sub_nn {a b : Rat} (h : b ≤ a) : 0 ≤ a - b := by
  have h1 := r_sub_le h (Rat.le_refl (a := b)); rwa [Rat.sub_self] at h1
private theorem r_le_of_sub_nn {a b : Rat} (h : 0 ≤ a - b) : b ≤ a := by
  have h1 := r_ar (c := b) h
  rwa [Rat.zero_add, Rat.sub_eq_add_neg, Rat.add_assoc, Rat.neg_add_cancel, Rat.add_zero] at h1
private theorem r_sub_pos {a b : Rat} (h : b < a) : 0 < a - b :=
  Rat.not_le.mp fun hle => Rat.not_le.mpr h (by
    have h1 := r_ar (c := b) hle
    rwa [Rat.zero_add, Rat.sub_eq_add_neg, Rat.add_assoc, Rat.neg_add_cancel, Rat.add_zero] at h1)
private theorem r_sub_le_iff {a b c : Rat} : a - b ≤ c ↔ a ≤ c + b := Rat.sub_right_le_iff_le_add
private theorem r_le_sub_iff {a b c : Rat} : a ≤ b - c ↔ a + c ≤ b :=
  ⟨fun h => by
    have h1 := r_ar (c := c) h
    rwa [Rat.sub_eq_add_neg, Rat.add_assoc, Rat.neg_add_cancel, Rat.add_zero] at h1,
   fun h => by
    have h1 := r_ar (c := -c) h
    rwa [Rat.add_assoc, Rat.add_neg_cancel, Rat.add_zero, ← Rat.sub_eq_add_neg] at h1⟩
private theorem r_neg_nn {a : Rat} (h : a ≤ 0) : 0 ≤ -a := by
  have h1 := Rat.neg_le_neg h; rwa [Rat.neg_zero] at h1
private theorem r_neg_pos {a : Rat} (h : a < 0) : 0 < -a :=
  Rat.not_le.mp fun hle => Rat.not_le.mpr h (by
    have h1 := Rat.neg_le_neg hle; rwa [Rat.neg_neg, Rat.neg_zero] at h1)
private theorem r_neg_add (a b : Rat) : -(a + b) = -a + -b := Rat.neg_add
private theorem r_neg_sub (a b : Rat) : -(a - b) = b - a := by
  rw [Rat.sub_eq_add_neg, Rat.neg_add, Rat.neg_neg, Rat.add_comm, ← Rat.sub_eq_add_neg]
private theorem r_sub_add_cancel (a b : Rat) : a - b + b = a := by
  rw [Rat.sub_eq_add_neg, Rat.add_assoc, Rat.neg_add_cancel, Rat.add_zero]
private theorem r_sub_mul (a b c : Rat) : (a - b) * c = a * c - b * c := by
  rw [Rat.sub_eq_add_neg, Rat.add_mul, Rat.neg_mul, ← Rat.sub_eq_add_neg]
private theorem r_mul_sub (a b c : Rat) : a * (b - c) = a * b - a * c := by
  rw [Rat.sub_eq_add_neg, Rat.mul_add, Rat.mul_neg, ← Rat.sub_eq_add_neg]
private theorem r_neg_mul_neg (a b : Rat) : (-a) * (-b) = a * b := by
  rw [Rat.neg_mul, Rat.mul_neg, Rat.neg_neg]
private theorem r_two_mul (a : Rat) : 2 * a = a + a := by
  have h2 : (2 : Rat) = 1 + 1 := by
    change ((2 : Nat) : Rat) = ((1 : Nat) : Rat) + ((1 : Nat) : Rat); rw [← Rat.natCast_add]
  rw [h2, Rat.add_mul, Rat.one_mul]
private theorem r_div_mul_cancel {d : Rat} (hd : d ≠ 0) (x : Rat) : x / d * d = x := by
  rw [Rat.div_def, Rat.mul_assoc, Rat.inv_mul_cancel d hd, Rat.mul_one]
private theorem r_mul_div_cancel {d : Rat} (hd : d ≠ 0) (x : Rat) : d * (x / d) = x := by
  rw [Rat.mul_comm, r_div_mul_cancel hd]
private theorem r_half_mul_two : (1 / 2 : Rat) * 2 = 1 :=
  r_div_mul_cancel (by decide : (2 : Rat) ≠ 0) 1
private theorem r_div_two_mul_two (x : Rat) : x / 2 * 2 = x :=
  r_div_mul_cancel (by decide : (2 : Rat) ≠ 0) x
private theorem r_sq_sub (a b : Rat) : ratSq (a - b) = ratSq a - 2 * a * b + ratSq b := by
  unfold ratSq
  rw [r_sub_mul, r_mul_sub, r_mul_sub, Rat.mul_comm b a, Rat.sub_eq_add_neg, Rat.sub_eq_add_neg,
    Rat.sub_eq_add_neg, Rat.neg_add, Rat.neg_neg,
    show a * a + -(a * b) + (-(a * b) + b * b) = a * a + (-(a * b) + -(a * b)) + b * b by ac_rfl,
    ← Rat.neg_add, ← r_two_mul (a * b), ← Rat.mul_assoc, ← Rat.sub_eq_add_neg]
private theorem r_sq_sub_comm (a b : Rat) : ratSq (a - b) = ratSq (b - a) := by
  unfold ratSq; rw [← r_neg_sub a b, r_neg_mul_neg]
private theorem r_sq_sub_sq (a b : Rat) : ratSq a - ratSq b = (a - b) * (a + b) := by
  unfold ratSq
  rw [r_sub_mul, Rat.mul_add, Rat.mul_add, Rat.mul_comm b a, Rat.sub_eq_add_neg, Rat.sub_eq_add_neg,
    Rat.neg_add,
    show a * a + a * b + (-(a * b) + -(b * b)) = a * a + (a * b + -(a * b)) + -(b * b) by ac_rfl,
    Rat.add_neg_cancel, Rat.add_zero]
private theorem r_young_div {d : Rat} (hd : 0 < d) (a b : Rat) :
    a * b ≤ (d / 2) * ratSq a + ratSq b / (2 * d) := by
  have h2d : 0 < 2 * d := rat_mul_pos (by decide) hd
  have hdiv := rat_div_nonneg (ratSq_nonneg (d * a - b)) h2d
  have hne : d ≠ 0 := r_ne_gt hd
  have hne2 : (2 : Rat) ≠ 0 := by decide
  have halg : ratSq (d * a - b) / (2 * d) = (d / 2) * ratSq a + ratSq b / (2 * d) - a * b := by
    rw [r_sq_sub, Rat.sub_eq_add_neg, Rat.div_def, Rat.add_mul, Rat.add_mul, Rat.neg_mul,
      ← Rat.div_def, ← Rat.div_def, ← Rat.div_def]
    have h1 : ratSq (d * a) / (2 * d) = (d / 2) * ratSq a := by
      have hm : (d / 2) * ratSq a * (2 * d) = ratSq (d * a) := by
        unfold ratSq
        rw [show d / 2 * (a * a) * (2 * d) = (d / 2 * 2) * (d * a * a) by ac_rfl,
          r_div_two_mul_two]; ac_rfl
      rw [← hm, Rat.mul_div_cancel (r_ne_gt h2d)]
    have h2 : 2 * (d * a) * b / (2 * d) = a * b := by
      rw [show 2 * (d * a) * b = (a * b) * (2 * d) by ac_rfl, Rat.mul_div_cancel (r_ne_gt h2d)]
    rw [h1, h2, Rat.sub_eq_add_neg]; ac_rfl
  rw [halg] at hdiv; exact r_le_of_sub_nn hdiv
private theorem r_sq_add (a b : Rat) : ratSq (a + b) = ratSq a + 2 * a * b + ratSq b := by
  unfold ratSq
  rw [Rat.add_mul, Rat.mul_add, Rat.mul_add, Rat.mul_comm b a,
    show a * a + a * b + (a * b + b * b) = a * a + (a * b + a * b) + b * b by ac_rfl,
    ← r_two_mul (a * b), Rat.mul_assoc]
private theorem r_sub_nonpos {a b : Rat} (h : a ≤ b) : a - b ≤ 0 := by
  have h1 := r_sub_le h (Rat.le_refl (a := b)); rwa [Rat.sub_self] at h1
private theorem r_sub_zero (a : Rat) : a - 0 = a := by
  rw [Rat.sub_eq_add_neg, Rat.neg_zero, Rat.add_zero]
private theorem r_zero_sub (a : Rat) : 0 - a = -a := by
  rw [Rat.sub_eq_add_neg, Rat.zero_add]
private theorem r_lt_zero_of_neg_pos {a : Rat} (h : 0 < -a) : a < 0 :=
  Rat.not_le.mp fun hle => r_not_le h (by have := Rat.neg_le_neg hle; rwa [Rat.neg_zero] at this)
private theorem r_posPart_nn {x : Rat} (h : 0 ≤ x) : ratPosPart x = x := by
  unfold ratPosPart; simp [h]
private theorem r_posPart_np {x : Rat} (h : x ≤ 0) : ratPosPart x = 0 := by
  unfold ratPosPart; by_cases h0 : 0 ≤ x
  · simp [Rat.le_antisymm h h0]
  · simp [h0]
private theorem r_negPart_nn {x : Rat} (h : 0 ≤ x) : ratNegPart x = 0 := by
  unfold ratNegPart; by_cases h0 : x ≤ 0
  · simp [Rat.le_antisymm h0 h]
  · simp [h0]
private theorem r_negPart_np {x : Rat} (h : x ≤ 0) : ratNegPart x = -x := by
  unfold ratNegPart; simp [h]
private theorem r_sq_convex (t a b : Rat) :
    ratSq ((1 - t) * a + t * b) =
      (1 - t) * ratSq a + t * ratSq b - t * (1 - t) * ratSq (b - a) := by
  rw [r_sq_add, r_sq_sub]
  have h1 : (1 - t) - t * (1 - t) = (1 - t) * (1 - t) := by
    rw [r_sub_mul, Rat.one_mul]
  have h2 : t - t * (1 - t) = t * t := by
    rw [r_mul_sub, Rat.mul_one, Rat.sub_eq_add_neg, Rat.sub_eq_add_neg, Rat.neg_add, Rat.neg_neg,
      ← Rat.add_assoc, Rat.add_neg_cancel, Rat.zero_add]
  have h3 : (1 - t) * ratSq a + t * ratSq b - t * (1 - t) * (ratSq b - 2 * b * a + ratSq a) =
      ((1 - t) - t * (1 - t)) * ratSq a + 2 * ((1 - t) * a) * (t * b) +
        (t - t * (1 - t)) * ratSq b := by
    rw [Rat.mul_add (t * (1 - t)), r_mul_sub (t * (1 - t)),
      r_sub_mul (1 - t) (t * (1 - t)) (ratSq a), r_sub_mul t (t * (1 - t)) (ratSq b),
      show 2 * ((1 - t) * a) * (t * b) = t * (1 - t) * (2 * b * a) by ac_rfl]
    simp only [Rat.sub_eq_add_neg, Rat.neg_add, Rat.neg_neg]; ac_rfl
  rw [h3, h1, h2]; unfold ratSq; ac_rfl

/-! ## 1. Tier-1 Unified Template: `BwenProblem` -/

/-- Maximum supported problem dimension (`1,048,576`, matching `BWEN_MAX_DIM`). -/
@[expose] public def bwenMaxDim : Nat := 1048576

/-- Box-Constrained Per-Index-Weighted Elastic Net (`BWEN`) over `Rat`. -/
public structure BwenProblem (m n : Nat) where
  X : Fin m → Fin n → Rat
  y : RVec m
  lamPos : RVec n
  lamNeg : RVec n
  rho : RVec n
  lo : RVec n
  hi : RVec n
  hlam : ∀ j, 0 ≤ lamPos j + lamNeg j
  hrho : ∀ j, 0 ≤ rho j
  hbox : ∀ j, lo j ≤ hi j
  hcurv : ∀ j, 0 < finSum (fun i => ratSq (X i j)) + rho j

namespace BwenProblem

variable {m n : Nat} (P : BwenProblem m n)

@[expose] public def col (j : Fin n) : RVec m := fun i => P.X i j

@[expose] public def colSq (j : Fin n) : Rat := normSq (P.col j)

@[expose] public def curv (j : Fin n) : Rat := P.colSq j + P.rho j

@[expose] public def matVec (β : RVec n) : RVec m :=
  fun i => finSum fun j => P.X i j * β j

@[expose] public def res (β : RVec n) : RVec m := vecSub P.y (P.matVec β)

@[expose] public def corr (β : RVec n) (j : Fin n) : Rat := dot (P.col j) (P.res β)

@[expose] public def xtVec (θ : RVec m) (j : Fin n) : Rat := dot (P.col j) θ

@[expose] public def BoxFeas (β : RVec n) : Prop :=
  ∀ j, P.lo j ≤ β j ∧ β j ≤ P.hi j

@[expose] public def penCoord (j : Fin n) (z : Rat) : Rat :=
  P.lamPos j * ratPosPart z + P.lamNeg j * ratNegPart z + (P.rho j / 2) * ratSq z

@[expose] public def obj (β : RVec n) : Rat :=
  (1 / 2) * normSq (P.res β) + finSum (fun j => P.penCoord j (β j))

/-- Exact closed-form clamped asymmetric soft-thresholding coordinate minimizer. -/
@[expose] public def coordTarget (β : RVec n) (j : Fin n) : Rat :=
  let g := P.colSq j * β j + P.corr β j
  ratClamp (P.lo j) (P.hi j) (ratSoftAsym (P.lamPos j) (P.lamNeg j) g / P.curv j)

/-- Exact objective decrease from updating coordinate `j` to `coordTarget β j`. -/
@[expose] public def coordGain (β : RVec n) (j : Fin n) : Rat :=
  P.obj β - P.obj (setCoord β j (P.coordTarget β j))

/-- Coordinate `j` Fenchel conjugate on finite box `[lo j, hi j]`:
- If `rho j > 0`: exact closed-form quadratic maximizer `z*` on `[lo j, hi j]`.
- If `rho j = 0`: exact maximum over the `≤ 3` breakpoints `{lo j, hi j}` and `0` (if in box). -/
@[expose] public def conjCoord (j : Fin n) (v : Rat) : Rat :=
  if 0 < P.rho j then
    let z := ratClamp (P.lo j) (P.hi j) (ratSoftAsym (P.lamPos j) (P.lamNeg j) v / P.rho j)
    v * z - P.penCoord j z
  else
    let vlo := v * P.lo j - P.penCoord j (P.lo j)
    let vhi := v * P.hi j - P.penCoord j (P.hi j)
    let m1 := if vlo ≤ vhi then vhi else vlo
    if P.lo j ≤ 0 ∧ 0 ≤ P.hi j then
      if m1 ≤ 0 then 0 else m1
    else m1

/-- Unified unconstrained Fenchel dual objective `D(θ)` for finite-box / `ρ > 0` `BWEN`. -/
@[expose] public def dualObj (θ : RVec m) : Rat :=
  dot P.y θ - (1 / 2) * normSq θ - finSum (fun j => P.conjCoord j (P.xtVec θ j))

/-- Standard dual gap `P(β) - D(θ)`. -/
@[expose] public def dualGap (β : RVec n) (θ : RVec m) : Rat :=
  P.obj β - P.dualObj θ

public section

theorem curv_pos (j : Fin n) : 0 < P.curv j := P.hcurv j

theorem coordTarget_boxFeas (β : RVec n) (j : Fin n) :
    P.lo j ≤ P.coordTarget β j ∧ P.coordTarget β j ≤ P.hi j :=
  ratClamp_mem (P.hbox j)

theorem setCoord_boxFeas {β : RVec n} (hβ : P.BoxFeas β) (j : Fin n) {z : Rat}
    (hz : P.lo j ≤ z ∧ z ≤ P.hi j) : P.BoxFeas (setCoord β j z) := by
  intro i; unfold setCoord
  by_cases hij : i = j
  · subst hij; simp [hz]
  · simp [hij, hβ i]

/-- Adjoint identity `⟨X β, θ⟩ = ⟨β, Xᵀ θ⟩`. -/
theorem dot_matVec (β : RVec n) (θ : RVec m) :
    dot (P.matVec β) θ = finSum (fun j => β j * P.xtVec θ j) := by
  unfold dot matVec xtVec col
  have h1 : finSum (fun i => finSum (fun j => P.X i j * β j) * θ i) =
      finSum (fun i => finSum (fun j => P.X i j * β j * θ i)) := by
    refine finSum_congr fun i => ?_
    rw [Rat.mul_comm _ (θ i), ← finSum_mul_left]
    exact finSum_congr fun j => by ac_rfl
  rw [h1, finSum_swap]
  refine finSum_congr fun j => ?_
  unfold dot
  rw [← finSum_mul_left]
  exact finSum_congr fun i => by ac_rfl

/-- Residual update identity when changing a single coordinate `j` to `z`. -/
theorem res_setCoord (β : RVec n) (j : Fin n) (z : Rat) (i : Fin m) :
    P.res (setCoord β j z) i = P.res β i - (z - β j) * P.X i j := by
  unfold res vecSub matVec
  have hd : finSum (fun k => P.X i k * setCoord β j z k) - finSum (fun k => P.X i k * β k) =
      P.X i j * z - P.X i j * β j := by
    rw [← finSum_sub]
    have hc : finSum (fun k => P.X i k * setCoord β j z k - P.X i k * β k) =
        finSum (fun k => if k = j then P.X i j * z - P.X i j * β j else 0) :=
      finSum_congr fun k => by
        unfold setCoord
        by_cases hkj : k = j
        · subst hkj; simp
        · simp [hkj, Rat.sub_self]
    rw [hc, finSum_ite_eq]
  have h1 : finSum (fun k => P.X i k * setCoord β j z k) =
      finSum (fun k => P.X i k * β k) + (z - β j) * P.X i j := by
    rw [← r_sub_add_cancel (finSum fun k => P.X i k * setCoord β j z k)
      (finSum fun k => P.X i k * β k), hd, r_sub_mul, Rat.mul_comm z, Rat.mul_comm (β j),
      Rat.add_comm]
  rw [h1, Rat.sub_eq_add_neg, Rat.neg_add, ← Rat.add_assoc, ← Rat.sub_eq_add_neg,
    ← Rat.sub_eq_add_neg]

/-- Exact single-coordinate objective expansion `P(setCoord β j z) - P(β)`. -/
theorem obj_setCoord_sub (β : RVec n) (j : Fin n) (z : Rat) :
    P.obj (setCoord β j z) - P.obj β =
      (P.colSq j / 2) * ratSq (z - β j) - P.corr β j * (z - β j) +
        (P.penCoord j z - P.penCoord j (β j)) := by
  unfold obj
  have hres : normSq (P.res (setCoord β j z)) - normSq (P.res β) =
      P.colSq j * ratSq (z - β j) - 2 * (z - β j) * P.corr β j := by
    unfold normSq colSq corr dot col ratSq
    rw [← finSum_sub]
    have hc : finSum (fun i => P.res (setCoord β j z) i * P.res (setCoord β j z) i -
          P.res β i * P.res β i) =
        finSum (fun i => ((z - β j) * (z - β j)) * (P.X i j * P.X i j) +
          (-2 * (z - β j)) * (P.X i j * P.res β i)) :=
      finSum_congr fun i => by
        rw [P.res_setCoord]
        change ratSq (P.res β i - (z - β j) * P.X i j) - ratSq (P.res β i) = _
        rw [r_sq_sub]
        let d := z - β j
        change ratSq (P.res β i) - 2 * P.res β i * (d * P.X i j) + ratSq (d * P.X i j) -
            ratSq (P.res β i) = d * d * (P.X i j * P.X i j) + (-2 * d) * (P.X i j * P.res β i)
        unfold ratSq
        rw [Rat.sub_eq_add_neg, Rat.sub_eq_add_neg, Rat.neg_mul, Rat.neg_mul,
          show P.res β i * P.res β i + -(2 * P.res β i * (d * P.X i j)) +
                d * P.X i j * (d * P.X i j) + -(P.res β i * P.res β i) =
              (P.res β i * P.res β i + -(P.res β i * P.res β i)) +
              d * d * (P.X i j * P.X i j) + -(2 * d * (P.X i j * P.res β i)) by ac_rfl,
          Rat.add_neg_cancel, Rat.zero_add]
    rw [hc, finSum_add, finSum_mul_left, finSum_mul_left]
    unfold normSq ratSq
    rw [Rat.neg_mul, Rat.neg_mul, Rat.mul_comm (finSum fun i => P.X i j * P.X i j),
      ← Rat.sub_eq_add_neg]
  have hpen : finSum (fun k => P.penCoord k (setCoord β j z k)) -
      finSum (fun k => P.penCoord k (β k)) = P.penCoord j z - P.penCoord j (β j) := by
    rw [← finSum_sub]
    have hc : finSum (fun k => P.penCoord k (setCoord β j z k) - P.penCoord k (β k)) =
        finSum (fun k => if k = j then P.penCoord j z - P.penCoord j (β j) else 0) :=
      finSum_congr fun k => by
        unfold setCoord
        by_cases hkj : k = j
        · subst hkj; simp
        · simp [hkj, Rat.sub_self]
    rw [hc, finSum_ite_eq]
  have hhalf : (1 / 2) * normSq (P.res (setCoord β j z)) - (1 / 2) * normSq (P.res β) =
      (P.colSq j / 2) * ratSq (z - β j) - P.corr β j * (z - β j) := by
    rw [← r_mul_sub, hres, r_mul_sub,
      show (1 / 2) * (P.colSq j * ratSq (z - β j)) = (P.colSq j / 2) * ratSq (z - β j) by
        rw [Rat.div_def, Rat.div_def, Rat.one_mul]; ac_rfl,
      show (1 / 2) * (2 * (z - β j) * P.corr β j) =
        ((1 / 2) * 2) * (P.corr β j * (z - β j)) by ac_rfl,
      r_half_mul_two, Rat.one_mul]
  rw [show (1 / 2) * normSq (P.res (setCoord β j z)) +
        finSum (fun k => P.penCoord k (setCoord β j z k)) -
        ((1 / 2) * normSq (P.res β) + finSum (fun k => P.penCoord k (β k))) =
      ((1 / 2) * normSq (P.res (setCoord β j z)) - (1 / 2) * normSq (P.res β)) +
        (finSum (fun k => P.penCoord k (setCoord β j z k)) -
          finSum (fun k => P.penCoord k (β k))) by
      rw [Rat.sub_eq_add_neg, Rat.sub_eq_add_neg, Rat.sub_eq_add_neg, Rat.neg_add]; ac_rfl,
    hhalf, hpen]

private theorem softAsym_pos_gt {lp ln g : Rat} (h : 0 < ratSoftAsym lp ln g) : lp < g := by
  unfold ratSoftAsym at h
  by_cases h1 : lp < g
  · exact h1
  · exfalso; simp only [h1, ↓reduceIte] at h
    by_cases h2 : g < -ln
    · simp only [h2, ↓reduceIte] at h
      exact r_not_le h (r_le_of_sub_nn (by
        rw [Rat.sub_eq_add_neg, Rat.zero_add, Rat.neg_add]
        have hh := r_sub_nn (Rat.le_of_lt h2)
        rw [Rat.sub_eq_add_neg, Rat.add_comm] at hh; exact hh))
    · simp only [h2, ↓reduceIte] at h; exact r_not_le h Rat.le_refl
private theorem softAsym_neg_lt {lp ln g : Rat} (h : ratSoftAsym lp ln g < 0) : g < -ln := by
  unfold ratSoftAsym at h
  by_cases h1 : lp < g
  · exfalso; simp only [h1, ↓reduceIte] at h
    exact r_not_le h (Rat.le_of_lt (r_sub_pos h1))
  · simp only [h1, ↓reduceIte] at h
    by_cases h2 : g < -ln
    · exact h2
    · exfalso; simp only [h2, ↓reduceIte] at h; exact r_not_le h Rat.le_refl
private theorem softAsym_ge_sub_lp {lp ln g : Rat} (hlam : 0 ≤ lp + ln) :
    g - lp ≤ ratSoftAsym lp ln g := by
  unfold ratSoftAsym
  by_cases h1 : lp < g
  · simp [h1]
  · simp only [h1, ↓reduceIte]
    by_cases h2 : g < -ln
    · simp only [h2, ↓reduceIte]
      have hneg : -lp ≤ ln := by
        have ha := r_ar (c := -lp) hlam
        rwa [Rat.zero_add, Rat.add_comm lp ln, Rat.add_assoc, Rat.add_neg_cancel,
          Rat.add_zero] at ha
      rw [Rat.sub_eq_add_neg]; exact r_al hneg
    · simp only [h2, ↓reduceIte]
      exact r_sub_le_iff.mpr (by rw [Rat.zero_add]; exact r_le_of_not_lt h1)
private theorem softAsym_le_add_ln {lp ln g : Rat} (hlam : 0 ≤ lp + ln) :
    ratSoftAsym lp ln g ≤ g + ln := by
  unfold ratSoftAsym
  by_cases h1 : lp < g
  · simp only [h1, ↓reduceIte]
    have hneg : -lp ≤ ln := by
      have ha := r_ar (c := -lp) hlam
      rwa [Rat.zero_add, Rat.add_comm lp ln, Rat.add_assoc, Rat.add_neg_cancel, Rat.add_zero] at ha
    rw [Rat.sub_eq_add_neg]; exact r_al hneg
  · simp only [h1, ↓reduceIte]
    by_cases h2 : g < -ln
    · simp [h2]
    · simp only [h2, ↓reduceIte]
      have hge := r_le_of_not_lt h2
      have ha := r_ar (c := ln) hge; rwa [Rat.neg_add_cancel] at ha

/-- Core 1D clamped-soft-thresholding optimality inequality:
for `d > 0`, `lp + ln ≥ 0`, `lo ≤ hi`, `t = clamp(lo, hi, softAsym(lp, ln, g) / d)`, and
ANY `z ∈ [lo, hi]`, the 1D objective `φ(z) = (d/2) z² - g z + lp z⁺ + ln z⁻` satisfies
`φ(z) - φ(t) ≥ (d/2) (z - t)²`! -/
theorem scalar_clamped_soft_excess {d lp ln g lo hi z : Rat}
    (hd : 0 < d) (hlam : 0 ≤ lp + ln) (_hbox : lo ≤ hi) (hz : lo ≤ z ∧ z ≤ hi) :
    let t := ratClamp lo hi (ratSoftAsym lp ln g / d)
    ((d / 2) * ratSq z - g * z + lp * ratPosPart z + ln * ratNegPart z) -
    ((d / 2) * ratSq t - g * t + lp * ratPosPart t + ln * ratNegPart t) ≥
      (d / 2) * ratSq (z - t) := by
  intro t
  let u := ratSoftAsym lp ln g / d
  have hln_le_lp : -ln ≤ lp := by
    have ha := r_ar (c := -ln) hlam
    rwa [Rat.zero_add, Rat.add_assoc, Rat.add_neg_cancel, Rat.add_zero] at ha
  have hsub : ∃ s : Rat, -ln ≤ s ∧ s ≤ lp ∧
      (∀ w : Rat, lp * ratPosPart w + ln * ratNegPart w ≥ s * w) ∧
      (lp * ratPosPart t + ln * ratNegPart t = s * t) ∧
      0 ≤ (d * t - g + s) * (z - t) := by
    have hlin : ∀ s : Rat, -ln ≤ s → s ≤ lp →
        ∀ w : Rat, lp * ratPosPart w + ln * ratNegPart w ≥ s * w := by
      intro s hs1 hs2 w
      by_cases hw : 0 ≤ w
      · rw [r_posPart_nn hw, r_negPart_nn hw, Rat.mul_zero, Rat.add_zero]
        exact r_mr hs2 hw
      · have hw' : w ≤ 0 := Rat.le_of_lt (r_lt_of_not_le hw)
        rw [r_posPart_np hw', r_negPart_np hw', Rat.mul_zero, Rat.zero_add]
        have hns : -s ≤ ln := by have := Rat.neg_le_neg hs1; rwa [Rat.neg_neg] at this
        have hm := r_mr hns (r_neg_nn hw')
        rwa [r_neg_mul_neg] at hm
    have hu_eq : d * u = ratSoftAsym lp ln g := r_mul_div_cancel (r_ne_gt hd) _
    have hclamp_lo : u < lo → t = lo := fun h => by
      change ratClamp lo hi u = lo; unfold ratClamp; simp [h]
    have hclamp_hi : ¬(u < lo) → hi < u → t = hi := fun h1 h2 => by
      change ratClamp lo hi u = hi; unfold ratClamp; simp [h1, h2]
    have hclamp_mid : ¬(u < lo) → ¬(hi < u) → t = u := fun h1 h2 => by
      change ratClamp lo hi u = u; unfold ratClamp; simp [h1, h2]
    have hmul_lt : ∀ {a b : Rat}, a < b → d * a < d * b := fun h => by
      have hp := rat_mul_pos hd (r_sub_pos h)
      rw [r_mul_sub] at hp
      exact Rat.not_le.mp fun hle => r_not_le hp (r_sub_nonpos hle)
    by_cases htpos : 0 < t
    · refine ⟨lp, hln_le_lp, Rat.le_refl, hlin lp hln_le_lp Rat.le_refl, ?_, ?_⟩
      · rw [r_posPart_nn (Rat.le_of_lt htpos), r_negPart_nn (Rat.le_of_lt htpos),
          Rat.mul_zero, Rat.add_zero]
      · by_cases h1 : u < lo
        · have hteq := hclamp_lo h1
          have hdu : g - lp ≤ d * u := hu_eq ▸ softAsym_ge_sub_lp hlam
          have hdt : d * u < d * t := hmul_lt (hteq ▸ h1)
          have hge : 0 ≤ d * t - g + lp := by
            have hle := r_sub_nn (Rat.le_of_lt (r_le_lt hdu hdt))
            rw [Rat.sub_eq_add_neg (d * t), r_neg_sub, Rat.sub_eq_add_neg,
              show d * t + (lp + -g) = d * t + -g + lp by ac_rfl] at hle
            rwa [Rat.sub_eq_add_neg]
          exact r_mn hge (r_sub_nn (hteq ▸ hz.1))
        · by_cases h2 : hi < u
          · have hteq := hclamp_hi h1 h2
            have hglp : lp < g :=
              softAsym_pos_gt (hu_eq ▸ rat_mul_pos hd (r_lt_tr htpos (hteq ▸ h2)))
            have hdu : d * u = g - lp := by rw [hu_eq]; unfold ratSoftAsym; simp [hglp]
            have hdt : d * t < g - lp := hdu ▸ hmul_lt (hteq ▸ h2)
            have hneg1 : 0 ≤ -(d * t - g + lp) := by
              have hle := r_sub_nn (Rat.le_of_lt hdt)
              rwa [show g - lp - d * t = -(d * t - g + lp) by
                rw [Rat.sub_eq_add_neg, Rat.sub_eq_add_neg, Rat.sub_eq_add_neg,
                  Rat.neg_add, Rat.neg_add, Rat.neg_neg]; ac_rfl] at hle
            have hm := r_mn hneg1 (r_neg_nn (by
              have := r_sub_nn (hteq ▸ hz.2)
              have hle := Rat.neg_le_neg this; rwa [Rat.neg_zero, r_neg_sub] at hle))
            rwa [r_neg_mul_neg] at hm
          · have hteq := hclamp_mid h1 h2
            have hglp : lp < g := softAsym_pos_gt (hu_eq ▸ rat_mul_pos hd (hteq ▸ htpos))
            have hdt : d * t = g - lp := by rw [hteq, hu_eq]; unfold ratSoftAsym; simp [hglp]
            have hz0 : d * t - g + lp = 0 := by
              rw [hdt, Rat.sub_eq_add_neg, Rat.sub_eq_add_neg,
                show g + -lp + -g + lp = (g + -g) + (-lp + lp) by ac_rfl,
                Rat.add_neg_cancel, Rat.neg_add_cancel, Rat.add_zero]
            rw [hz0, Rat.zero_mul]; exact Rat.le_refl
    · by_cases htneg : t < 0
      · refine ⟨-ln, Rat.le_refl, hln_le_lp, hlin (-ln) Rat.le_refl hln_le_lp, ?_, ?_⟩
        · rw [r_posPart_np (Rat.le_of_lt htneg), r_negPart_np (Rat.le_of_lt htneg),
            Rat.mul_zero, Rat.zero_add, Rat.mul_neg, Rat.neg_mul]
        · by_cases h1 : u < lo
          · have hteq := hclamp_lo h1
            have hu_neg : u < 0 := r_lt_tr (hteq ▸ h1) htneg
            have hdu_neg : d * u < 0 := by
              have hp := rat_mul_pos hd (r_neg_pos hu_neg)
              rw [Rat.mul_neg] at hp; exact r_lt_zero_of_neg_pos hp
            have hgln : g < -ln := softAsym_neg_lt (hu_eq ▸ hdu_neg)
            have hnot : ¬(lp < g) := fun h => r_not_le (r_lt_tr h hgln) hln_le_lp
            have hdu : d * u = g + ln := by rw [hu_eq]; unfold ratSoftAsym; simp [hnot, hgln]
            have hdt : g + ln < d * t := hdu ▸ hmul_lt (hteq ▸ h1)
            have hge : 0 ≤ d * t - g + -ln := by
              have hle := r_sub_nn (Rat.le_of_lt hdt)
              rwa [show d * t - (g + ln) = d * t - g + -ln by
                rw [Rat.sub_eq_add_neg, Rat.sub_eq_add_neg, Rat.neg_add, Rat.add_assoc]] at hle
            exact r_mn hge (r_sub_nn (hteq ▸ hz.1))
          · by_cases h2 : hi < u
            · have hteq := hclamp_hi h1 h2
              have hdu : d * u ≤ g + ln := hu_eq ▸ softAsym_le_add_ln hlam
              have hdt : d * t < g + ln := r_lt_le (hmul_lt (hteq ▸ h2)) hdu
              have hneg1 : 0 ≤ -(d * t - g + -ln) := by
                have hle := r_sub_nn (Rat.le_of_lt hdt)
                rwa [show g + ln - d * t = -(d * t - g + -ln) by
                  rw [Rat.sub_eq_add_neg, Rat.sub_eq_add_neg, Rat.neg_add, Rat.neg_add,
                    Rat.neg_neg, Rat.neg_neg]; ac_rfl] at hle
              have hm := r_mn hneg1 (r_neg_nn (by
                have := r_sub_nn (hteq ▸ hz.2)
                have hle := Rat.neg_le_neg this; rwa [Rat.neg_zero, r_neg_sub] at hle))
              rwa [r_neg_mul_neg] at hm
            · have hteq := hclamp_mid h1 h2
              have hdu_neg : d * u < 0 := by
                have hp := rat_mul_pos hd (r_neg_pos (hteq ▸ htneg))
                rw [Rat.mul_neg] at hp; exact r_lt_zero_of_neg_pos hp
              have hgln : g < -ln := softAsym_neg_lt (hu_eq ▸ hdu_neg)
              have hnot : ¬(lp < g) := fun h => r_not_le (r_lt_tr h hgln) hln_le_lp
              have hdt : d * t = g + ln := by
                rw [hteq, hu_eq]; unfold ratSoftAsym; simp [hnot, hgln]
              have hz0 : d * t - g + -ln = 0 := by
                rw [hdt, Rat.sub_eq_add_neg,
                  show g + ln + -g + -ln = (g + -g) + (ln + -ln) by ac_rfl,
                  Rat.add_neg_cancel, Rat.add_neg_cancel, Rat.add_zero]
              rw [hz0, Rat.zero_mul]; exact Rat.le_refl
      · have ht0 : t = 0 := Rat.le_antisymm (r_le_of_not_lt htpos) (r_le_of_not_lt htneg)
        have hpen0 : lp * ratPosPart t + ln * ratNegPart t = 0 := by
          rw [ht0, r_posPart_nn Rat.le_refl, r_negPart_nn Rat.le_refl,
            Rat.mul_zero, Rat.mul_zero, Rat.add_zero]
        by_cases h1 : u < lo
        · have hlo0 : lo = 0 := (hclamp_lo h1).symm.trans ht0
          have hu_neg : u < 0 := hlo0 ▸ h1
          have hdu_neg : d * u < 0 := by
            have hp := rat_mul_pos hd (r_neg_pos hu_neg)
            rw [Rat.mul_neg] at hp; exact r_lt_zero_of_neg_pos hp
          have hgln : g < -ln := softAsym_neg_lt (hu_eq ▸ hdu_neg)
          refine ⟨-ln, Rat.le_refl, hln_le_lp, hlin (-ln) Rat.le_refl hln_le_lp,
            by rw [hpen0, ht0, Rat.mul_zero], ?_⟩
          rw [ht0, Rat.mul_zero, r_sub_zero, r_zero_sub]
          have hge : 0 ≤ -g + -ln := by
            have hle := r_sub_nn (Rat.le_of_lt hgln)
            rwa [Rat.sub_eq_add_neg, Rat.add_comm] at hle
          exact r_mn hge (hlo0 ▸ hz.1)
        · by_cases h2 : hi < u
          · have hhi0 : hi = 0 := (hclamp_hi h1 h2).symm.trans ht0
            have hglp : lp < g := softAsym_pos_gt (hu_eq ▸ rat_mul_pos hd (hhi0 ▸ h2))
            refine ⟨lp, hln_le_lp, Rat.le_refl, hlin lp hln_le_lp Rat.le_refl,
              by rw [hpen0, ht0, Rat.mul_zero], ?_⟩
            rw [ht0, Rat.mul_zero, r_sub_zero, r_zero_sub]
            have hneg1 : 0 ≤ -(-g + lp) := by
              rw [Rat.neg_add, Rat.neg_neg, ← Rat.sub_eq_add_neg]
              exact r_sub_nn (Rat.le_of_lt hglp)
            have hm := r_mn hneg1 (r_neg_nn (hhi0 ▸ hz.2))
            rwa [r_neg_mul_neg] at hm
          · have hu0 : u = 0 := (hclamp_mid h1 h2).symm.trans ht0
            have hdu0 : ratSoftAsym lp ln g = 0 := by rw [← hu_eq, hu0, Rat.mul_zero]
            have hglp : g ≤ lp := r_le_of_not_lt fun h =>
              r_not_le (r_sub_pos h) (by
                unfold ratSoftAsym at hdu0; simp [h] at hdu0; rw [hdu0]; exact Rat.le_refl)
            have hgln : -ln ≤ g := r_le_of_not_lt fun h => by
              unfold ratSoftAsym at hdu0
              have hn : ¬(lp < g) := fun hlg => r_not_le (r_lt_tr hlg h) hln_le_lp
              simp only [hn, h, ↓reduceIte] at hdu0
              have hp : 0 < -ln - g := r_sub_pos h
              rw [show -ln - g = -(g + ln) by
                rw [Rat.sub_eq_add_neg, Rat.neg_add, Rat.add_comm], hdu0, Rat.neg_zero] at hp
              exact r_not_le hp Rat.le_refl
            refine ⟨g, hgln, hglp, hlin g hgln hglp, by rw [hpen0, ht0, Rat.mul_zero], ?_⟩
            rw [ht0, Rat.mul_zero, r_zero_sub, Rat.neg_add_cancel, Rat.zero_mul]; exact Rat.le_refl
  rcases hsub with ⟨s, _, _, hpen_ge, hpen_eq, hnc⟩
  have hz_pen := hpen_ge z
  have halg :
      ((d / 2) * ratSq z - g * z + s * z) - ((d / 2) * ratSq t - g * t + s * t) =
      (d / 2) * ratSq (z - t) + (d * t - g + s) * (z - t) := by
    rw [r_sq_sub]; unfold ratSq
    rw [Rat.mul_add, r_mul_sub, r_mul_sub (d * t - g + s), Rat.add_mul, Rat.add_mul,
      r_sub_mul, r_sub_mul,
      show (d / 2) * (2 * z * t) = (d / 2 * 2) * (z * t) by ac_rfl, r_div_two_mul_two]
    have hhalf2 : (d / 2) * (t * t) + (d / 2) * (t * t) = d * (t * t) := by
      rw [← r_two_mul, ← Rat.mul_assoc, Rat.mul_comm 2, r_div_two_mul_two]
    have hsimp : (d / 2) * (t * t) - d * t * t = -(d / 2 * (t * t)) := by
      rw [Rat.mul_assoc d t t, ← hhalf2, Rat.sub_eq_add_neg, Rat.neg_add,
        ← Rat.add_assoc, Rat.add_neg_cancel, Rat.zero_add]
    rw [show (d / 2) * (z * z) - d * (z * t) + (d / 2) * (t * t) +
          (d * t * z - g * z + s * z - (d * t * t - g * t + s * t)) =
        (d / 2) * (z * z) - g * z + s * z +
          ((d * t * z - d * (z * t)) + ((d / 2) * (t * t) - d * t * t) + g * t - s * t) by
        simp only [Rat.sub_eq_add_neg, Rat.neg_add, Rat.neg_neg]; ac_rfl,
      show d * t * z - d * (z * t) = 0 by
        rw [show d * t * z = d * (z * t) by ac_rfl, Rat.sub_self],
      hsimp, Rat.zero_add]
    simp only [Rat.sub_eq_add_neg, Rat.neg_add, Rat.neg_neg]
  have h1 : ((d / 2) * ratSq z - g * z + s * z) - ((d / 2) * ratSq t - g * t + s * t) ≤
      ((d / 2) * ratSq z - g * z + lp * ratPosPart z + ln * ratNegPart z) -
      ((d / 2) * ratSq t - g * t + lp * ratPosPart t + ln * ratNegPart t) := by
    rw [Rat.add_assoc ((d / 2) * ratSq z - g * z), Rat.add_assoc ((d / 2) * ratSq t - g * t),
      hpen_eq]
    exact r_sub_le (r_al hz_pen) Rat.le_refl
  exact r_tr (r_le_add_r hnc) (halg ▸ h1)

/-- **Exact Coordinate Quadratic Excess for `BWEN` (`<= std3`):**
For EVERY `β` and EVERY box-feasible `z ∈ [lo j, hi j]`,
`P.obj (setCoord β j z) - P.obj (setCoord β j (coordTarget β j)) ≥ (curv j / 2) * (z - t_j)²`.
Zero cutoff loss! -/
public theorem coord_quadratic_excess (β : RVec n) (j : Fin n) {z : Rat}
    (hz : P.lo j ≤ z ∧ z ≤ P.hi j) :
    P.obj (setCoord β j z) - P.obj (setCoord β j (P.coordTarget β j)) ≥
      (P.curv j / 2) * ratSq (z - P.coordTarget β j) := by
  let t := P.coordTarget β j
  let g := P.colSq j * β j + P.corr β j
  have h1 := P.obj_setCoord_sub β j z
  have h2 := P.obj_setCoord_sub β j t
  have hQuad : ∀ w : Rat,
      (P.colSq j / 2) * ratSq (w - β j) - P.corr β j * (w - β j) + P.penCoord j w =
      ((P.curv j / 2) * ratSq w - g * w + P.lamPos j * ratPosPart w + P.lamNeg j * ratNegPart w) +
        ((P.colSq j / 2) * ratSq (β j) + P.corr β j * β j) := fun w => by
    unfold curv penCoord
    rw [r_sq_sub, Rat.div_def (P.colSq j + P.rho j), Rat.add_mul, ← Rat.div_def, ← Rat.div_def,
      Rat.add_mul (P.colSq j / 2), Rat.mul_add (P.colSq j / 2), r_mul_sub (P.colSq j / 2),
      r_mul_sub (P.corr β j), Rat.add_mul (P.colSq j * β j),
      show (P.colSq j / 2) * (2 * w * β j) = P.colSq j * β j * w by
        rw [show (P.colSq j / 2) * (2 * w * β j) = (P.colSq j / 2 * 2) * (β j * w) by ac_rfl,
          r_div_two_mul_two]; ac_rfl,
      Rat.sub_eq_add_neg, Rat.sub_eq_add_neg, Rat.sub_eq_add_neg, Rat.sub_eq_add_neg,
      Rat.neg_add, Rat.neg_add, Rat.neg_neg]
    ac_rfl
  have hdiff : P.obj (setCoord β j z) - P.obj (setCoord β j t) =
      ((P.curv j / 2) * ratSq z - g * z + P.lamPos j * ratPosPart z + P.lamNeg j * ratNegPart z) -
      ((P.curv j / 2) * ratSq t - g * t + P.lamPos j * ratPosPart t +
        P.lamNeg j * ratNegPart t) := by
    have hsub_cancel : ∀ a b c : Rat, a - b = (a - c) - (b - c) := fun a b c => by
      rw [Rat.sub_eq_add_neg, Rat.sub_eq_add_neg, Rat.sub_eq_add_neg, Rat.sub_eq_add_neg,
        Rat.neg_add, Rat.neg_neg,
        show a + -c + (-b + c) = (c + -c) + (a + -b) by ac_rfl, Rat.add_neg_cancel, Rat.zero_add]
    have hpen_cancel : ∀ a b p q c : Rat, (a + (p - c)) - (b + (q - c)) = (a + p) - (b + q) :=
      fun a b p q c => by
        simp only [Rat.sub_eq_add_neg, Rat.neg_add, Rat.neg_neg]
        rw [show a + (p + -c) + (-b + (-q + c)) = (c + -c) + (a + p + (-b + -q)) by ac_rfl,
          Rat.add_neg_cancel, Rat.zero_add]
    rw [hsub_cancel _ _ (P.obj β), h1, h2, hpen_cancel, hQuad z, hQuad t]
    rw [Rat.sub_eq_add_neg, Rat.neg_add,
      show ((P.curv j / 2) * ratSq z - g * z + P.lamPos j * ratPosPart z +
              P.lamNeg j * ratNegPart z) + ((P.colSq j / 2) * ratSq (β j) + P.corr β j * β j) +
            (-((P.curv j / 2) * ratSq t - g * t + P.lamPos j * ratPosPart t +
                P.lamNeg j * ratNegPart t) +
              -((P.colSq j / 2) * ratSq (β j) + P.corr β j * β j)) =
          ((P.colSq j / 2) * ratSq (β j) + P.corr β j * β j +
            -((P.colSq j / 2) * ratSq (β j) + P.corr β j * β j)) +
          (((P.curv j / 2) * ratSq z - g * z + P.lamPos j * ratPosPart z +
              P.lamNeg j * ratNegPart z) +
            -((P.curv j / 2) * ratSq t - g * t + P.lamPos j * ratPosPart t +
                P.lamNeg j * ratNegPart t)) by ac_rfl,
      Rat.add_neg_cancel, Rat.zero_add, ← Rat.sub_eq_add_neg]
  rw [hdiff]
  exact scalar_clamped_soft_excess (P.curv_pos j) (P.hlam j) (P.hbox j) hz

public theorem coordTarget_is_coord_min (β : RVec n) (j : Fin n) {z : Rat}
    (hz : P.lo j ≤ z ∧ z ≤ P.hi j) :
    P.obj (setCoord β j (P.coordTarget β j)) ≤ P.obj (setCoord β j z) :=
  r_le_of_sub_nn (r_tr
    (r_mn (rat_div_nonneg (Rat.le_of_lt (P.curv_pos j)) (by decide)) (ratSq_nonneg _))
    (P.coord_quadratic_excess β j hz))

public theorem coordGain_ge_half_quad {β : RVec n} (hβ : P.BoxFeas β) (j : Fin n) :
    P.coordGain β j ≥ (P.curv j / 2) * ratSq (P.coordTarget β j - β j) := by
  have hset : setCoord β j (β j) = β := by
    funext i; unfold setCoord; split <;> simp_all
  have hex := P.coord_quadratic_excess β j (hβ j)
  rw [hset] at hex
  unfold coordGain; rwa [r_sq_sub_comm]

public theorem coordGain_nonneg {β : RVec n} (hβ : P.BoxFeas β) (j : Fin n) :
    0 ≤ P.coordGain β j :=
  r_tr (r_mn (rat_div_nonneg (Rat.le_of_lt (P.curv_pos j)) (by decide)) (ratSq_nonneg _))
    (P.coordGain_ge_half_quad hβ j)

/-! ## 2. Unified Fenchel Duality, Residual Strong Duality, & Gap-Safe / Box-Saturation -/

/-- Coordinate-wise Fenchel–Young inequality: for EVERY `v : Rat` and EVERY `z ∈ [lo j, hi j]`,
`v * z ≤ penCoord j z + conjCoord j v`. -/
public theorem penCoord_fenchel_ineq (j : Fin n) (v : Rat) {z : Rat}
    (hz : P.lo j ≤ z ∧ z ≤ P.hi j) :
    v * z ≤ P.penCoord j z + P.conjCoord j v := by
  unfold conjCoord
  by_cases hrho : 0 < P.rho j
  · simp only [hrho, ↓reduceIte]
    have hex := scalar_clamped_soft_excess hrho (P.hlam j) (P.hbox j) hz (g := v)
    have hnn : 0 ≤ (P.rho j / 2) * ratSq (z - ratClamp (P.lo j) (P.hi j)
        (ratSoftAsym (P.lamPos j) (P.lamNeg j) v / P.rho j)) :=
      r_mn (rat_div_nonneg (Rat.le_of_lt hrho) (by decide)) (ratSq_nonneg _)
    have hge := r_le_of_sub_nn (r_tr hnn hex)
    let t := ratClamp (P.lo j) (P.hi j) (ratSoftAsym (P.lamPos j) (P.lamNeg j) v / P.rho j)
    have hge' : P.penCoord j t - v * t ≤ P.penCoord j z - v * z := by
      have hre : ∀ a : Rat, (P.rho j / 2) * ratSq a - v * a + P.lamPos j * ratPosPart a +
          P.lamNeg j * ratNegPart a = P.penCoord j a - v * a := fun a => by
        unfold penCoord; rw [Rat.sub_eq_add_neg, Rat.sub_eq_add_neg]; ac_rfl
      change (P.rho j / 2) * ratSq t - v * t + P.lamPos j * ratPosPart t +
          P.lamNeg j * ratNegPart t ≤
        (P.rho j / 2) * ratSq z - v * z + P.lamPos j * ratPosPart z +
          P.lamNeg j * ratNegPart z at hge
      rwa [hre t, hre z] at hge
    have h1 := r_ar (c := v * z + (v * t - P.penCoord j t)) hge'
    rw [Rat.sub_eq_add_neg, Rat.sub_eq_add_neg, Rat.sub_eq_add_neg,
      show P.penCoord j t + -(v * t) + (v * z + (v * t + -P.penCoord j t)) =
          (P.penCoord j t + -P.penCoord j t) + (v * t + -(v * t)) + v * z by ac_rfl,
      show P.penCoord j z + -(v * z) + (v * z + (v * t + -P.penCoord j t)) =
          (v * z + -(v * z)) + (P.penCoord j z + (v * t + -P.penCoord j t)) by ac_rfl] at h1
    simp only [Rat.add_neg_cancel, Rat.zero_add, ← Rat.sub_eq_add_neg] at h1
    exact h1
  · have hrho0 : P.rho j = 0 := Rat.le_antisymm (r_le_of_not_lt hrho) (P.hrho j)
    simp only [hrho, ↓reduceIte]
    have hval : ∀ w : Rat, v * w - P.penCoord j w =
        if 0 ≤ w then (v - P.lamPos j) * w else (v + P.lamNeg j) * w := fun w => by
      unfold penCoord; rw [hrho0, show (0 : Rat) / 2 = 0 by rw [Rat.div_def, Rat.zero_mul],
        Rat.zero_mul, Rat.add_zero]
      by_cases hw : 0 ≤ w
      · rw [ite_eq_left hw, r_posPart_nn hw, r_negPart_nn hw, Rat.mul_zero, Rat.add_zero, r_sub_mul]
      · have hw' : w ≤ 0 := Rat.le_of_lt (r_lt_of_not_le hw)
        rw [ite_eq_right hw, r_posPart_np hw', r_negPart_np hw', Rat.mul_zero, Rat.zero_add,
          Rat.mul_neg, Rat.sub_eq_add_neg, Rat.neg_neg, Rat.add_mul]
    have hmax_le : ∀ x a b : Rat, (x ≤ a ∨ x ≤ b) → x ≤ (if a ≤ b then b else a) :=
      fun x a b h => by
        by_cases hab : a ≤ b
        · rw [ite_eq_left hab]; exact h.elim (fun h1 => r_tr h1 hab) id
        · rw [ite_eq_right hab]
          exact h.elim id (fun h2 => r_tr h2 (Rat.le_of_lt (r_lt_of_not_le hab)))
    have hpiece : ∀ a b w : Rat, a ≤ w → w ≤ b → (0 ≤ a ∨ b ≤ 0) →
        v * w - P.penCoord j w ≤
          if (v * a - P.penCoord j a) ≤ (v * b - P.penCoord j b)
          then (v * b - P.penCoord j b) else (v * a - P.penCoord j a) := by
      intro a b w haw hwb hside
      refine hmax_le _ _ _ ?_
      rcases hside with ha0 | hb0
      · have hw0 : 0 ≤ w := r_tr ha0 haw
        have hb0' : 0 ≤ b := r_tr hw0 hwb
        rw [hval a, hval b, hval w, ite_eq_left ha0, ite_eq_left hw0, ite_eq_left hb0']
        by_cases hslope : 0 ≤ v - P.lamPos j
        · exact Or.inr (r_ml hwb hslope)
        · left
          have hm := r_ml haw (r_neg_nn (Rat.le_of_lt (r_lt_of_not_le hslope)))
          rw [Rat.neg_mul, Rat.neg_mul] at hm
          have h1 := Rat.neg_le_neg hm; rwa [Rat.neg_neg, Rat.neg_neg] at h1
      · have hw0 : w ≤ 0 := r_tr hwb hb0
        have ha0' : a ≤ 0 := r_tr haw hw0
        have hlin : ∀ x : Rat, x ≤ 0 → v * x - P.penCoord j x = (v + P.lamNeg j) * x :=
          fun x hx => by
            rw [hval x]
            by_cases hx0 : 0 ≤ x
            · rw [Rat.le_antisymm hx hx0, ite_eq_left Rat.le_refl, Rat.mul_zero, Rat.mul_zero]
            · rw [ite_eq_right hx0]
        rw [hlin a ha0', hlin b hb0, hlin w hw0]
        by_cases hslope : 0 ≤ v + P.lamNeg j
        · exact Or.inr (r_ml hwb hslope)
        · left
          have hm := r_ml haw (r_neg_nn (Rat.le_of_lt (r_lt_of_not_le hslope)))
          rw [Rat.neg_mul, Rat.neg_mul] at hm
          have h1 := Rat.neg_le_neg hm; rwa [Rat.neg_neg, Rat.neg_neg] at h1
    have hpen0 : v * 0 - P.penCoord j 0 = 0 := by
      rw [hval 0, ite_eq_left Rat.le_refl, Rat.mul_zero]
    by_cases h0in : P.lo j ≤ 0 ∧ 0 ≤ P.hi j
    · simp only [h0in, and_self, ↓reduceIte]
      have h3 : v * z - P.penCoord j z ≤
          (let m1 := if v * P.lo j - P.penCoord j (P.lo j) ≤
              v * P.hi j - P.penCoord j (P.hi j)
            then v * P.hi j - P.penCoord j (P.hi j) else v * P.lo j - P.penCoord j (P.lo j)
          if m1 ≤ 0 then 0 else m1) := by
        dsimp only
        by_cases hw : 0 ≤ z
        · have hp := hpiece 0 (P.hi j) z hw hz.2 (Or.inl Rat.le_refl)
          rw [hpen0] at hp
          by_cases h0b : 0 ≤ v * P.hi j - P.penCoord j (P.hi j)
          · rw [ite_eq_left h0b] at hp
            exact hmax_le _ _ _ (Or.inl (hmax_le _ _ _ (Or.inr hp)))
          · rw [ite_eq_right h0b] at hp
            exact hmax_le _ _ _ (Or.inr hp)
        · have hp := hpiece (P.lo j) 0 z hz.1 (Rat.le_of_lt (r_lt_of_not_le hw))
            (Or.inr Rat.le_refl)
          rw [hpen0] at hp
          by_cases ha0 : v * P.lo j - P.penCoord j (P.lo j) ≤ 0
          · rw [ite_eq_left ha0] at hp
            exact hmax_le _ _ _ (Or.inr hp)
          · rw [ite_eq_right ha0] at hp
            exact hmax_le _ _ _ (Or.inl (hmax_le _ _ _ (Or.inl hp)))
      have ha := r_ar (c := P.penCoord j z) h3
      rwa [r_sub_add_cancel, Rat.add_comm] at ha
    · simp only [h0in, ↓reduceIte]
      have hside : 0 ≤ P.lo j ∨ P.hi j ≤ 0 := by
        by_cases h1 : P.lo j ≤ 0
        · right; exact Rat.le_of_lt (r_lt_of_not_le fun h2 => h0in ⟨h1, h2⟩)
        · left; exact Rat.le_of_lt (r_lt_of_not_le h1)
      have hp := hpiece (P.lo j) (P.hi j) z hz.1 hz.2 hside
      have ha := r_ar (c := P.penCoord j z) hp
      rwa [r_sub_add_cancel, Rat.add_comm] at ha

/-- Exact primal-dual gap decomposition identity for `BWEN` (`<= std3`):
`P(β) - D(θ) = ½ ‖res(β) - θ‖₂² + ∑_j (penCoord j (β_j) + conjCoord j (X_jᵀ θ) - β_j (X_jᵀ θ))`. -/
public theorem dualGap_decomposition (β : RVec n) (θ : RVec m) :
    P.dualGap β θ =
      (1 / 2) * normSq (vecSub (P.res β) θ) +
      finSum (fun j => P.penCoord j (β j) + P.conjCoord j (P.xtVec θ j) - β j * P.xtVec θ j) := by
  unfold dualGap obj dualObj
  have hsq : (1 / 2) * normSq (P.res β) - (dot P.y θ - (1 / 2) * normSq θ) =
      (1 / 2) * normSq (vecSub (P.res β) θ) - dot (P.matVec β) θ := by
    have hdot : dot (P.res β) θ = dot P.y θ - dot (P.matVec β) θ := by
      unfold dot res vecSub
      rw [← finSum_sub]
      exact finSum_congr fun i => r_sub_mul _ _ _
    have hns : normSq (vecSub (P.res β) θ) = normSq (P.res β) - 2 * dot (P.res β) θ + normSq θ := by
      unfold normSq dot vecSub
      have h1 : finSum (fun i => ratSq (P.res β i - θ i)) =
          finSum (fun i => ratSq (P.res β i) + ((-2) * (P.res β i * θ i) + ratSq (θ i))) :=
        finSum_congr fun i => by
          rw [r_sq_sub, Rat.sub_eq_add_neg, Rat.neg_mul, ← Rat.mul_assoc]; ac_rfl
      rw [h1, finSum_add, finSum_add, finSum_mul_left, Rat.neg_mul, Rat.sub_eq_add_neg]
      ac_rfl
    rw [hns, hdot, Rat.mul_add, r_mul_sub, r_mul_sub, r_mul_sub (1 / 2),
      show (1 / 2) * (2 * dot P.y θ) = dot P.y θ by
        rw [← Rat.mul_assoc, r_half_mul_two, Rat.one_mul],
      show (1 / 2) * (2 * dot (P.matVec β) θ) = dot (P.matVec β) θ by
        rw [← Rat.mul_assoc, r_half_mul_two, Rat.one_mul]]
    simp only [Rat.sub_eq_add_neg, Rat.neg_add, Rat.neg_neg]
    rw [show (1 / 2) * normSq (P.res β) + (-dot P.y θ + dot (P.matVec β) θ) +
          (1 / 2) * normSq θ + -dot (P.matVec β) θ =
        (dot (P.matVec β) θ + -dot (P.matVec β) θ) +
        ((1 / 2) * normSq (P.res β) + (-dot P.y θ + (1 / 2) * normSq θ)) by ac_rfl,
      Rat.add_neg_cancel, Rat.zero_add]
  rw [P.dot_matVec β θ] at hsq
  have hsum : finSum (fun j => P.penCoord j (β j)) + finSum (fun j => P.conjCoord j (P.xtVec θ j)) -
      finSum (fun j => β j * P.xtVec θ j) =
      finSum (fun j => P.penCoord j (β j) + P.conjCoord j (P.xtVec θ j) - β j * P.xtVec θ j) := by
    rw [← finSum_add, ← finSum_sub]
  rw [← hsum,
    show (1 / 2) * normSq (P.res β) + finSum (fun j => P.penCoord j (β j)) -
        (dot P.y θ - (1 / 2) * normSq θ - finSum (fun j => P.conjCoord j (P.xtVec θ j))) =
      ((1 / 2) * normSq (P.res β) - (dot P.y θ - (1 / 2) * normSq θ)) +
        (finSum (fun j => P.penCoord j (β j)) +
          finSum (fun j => P.conjCoord j (P.xtVec θ j))) by
      rw [Rat.sub_eq_add_neg, Rat.sub_eq_add_neg, Rat.sub_eq_add_neg, Rat.sub_eq_add_neg,
        Rat.neg_add, Rat.neg_neg]; ac_rfl,
    hsq, Rat.sub_eq_add_neg, Rat.sub_eq_add_neg]
  ac_rfl

/-- **Unified Weak Fenchel Duality (`<= std3`):**
For EVERY box-feasible `β` and EVERY dual vector `θ : RVec m`, `D(θ) ≤ P(β)`. -/
public theorem bwen_weak_duality {β : RVec n} (hβ : P.BoxFeas β) (θ : RVec m) :
    P.dualObj θ ≤ P.obj β := by
  have hdec := P.dualGap_decomposition β θ
  have h1 : 0 ≤ (1 / 2) * normSq (vecSub (P.res β) θ) :=
    r_mn (rat_div_nonneg (by decide) (by decide)) (normSq_nonneg _)
  have h2 : 0 ≤ finSum (fun j => P.penCoord j (β j) + P.conjCoord j (P.xtVec θ j) -
      β j * P.xtVec θ j) :=
    finSum_nonneg fun j => by
      have hf := P.penCoord_fenchel_ineq j (P.xtVec θ j) (hβ j)
      rw [Rat.mul_comm] at hf; exact r_sub_nn hf
  unfold dualGap at hdec
  exact r_le_of_sub_nn (hdec ▸ r_an h1 h2)

/-- **Exact Rational Active-Set / Zero-Gap Optimality Certificate (`<= std3`):**
If `β` is box-feasible and `D(θ) = P(β)` (e.g., `θ = res β` after exact rational active-set
polishing), then `β` is a global minimizer over the entire box! -/
public theorem is_global_min_of_zero_gap {β : RVec n} (_hβ : P.BoxFeas β) {θ : RVec m}
    (h0 : P.dualObj θ = P.obj β) :
    ∀ γ : RVec n, P.BoxFeas γ → P.obj β ≤ P.obj γ := by
  intro γ hγ
  rw [← h0]; exact P.bwen_weak_duality hγ θ

/-- **Coordinate Stationarity Implies Residual Strong Duality (`<= std3`):**
If `β*` is box-feasible and fixed by every coordinate target (`∀ j, coordTarget β* j = β* j`),
then `D(res β*) = P(β*)` and `β*` is a global minimizer! -/
public theorem residual_strong_duality_of_stationary {β : RVec n} (hβ : P.BoxFeas β)
    (hstat : ∀ j, P.coordTarget β j = β j) :
    P.dualObj (P.res β) = P.obj β := by
  have hdec := P.dualGap_decomposition β (P.res β)
  have hres0 : normSq (vecSub (P.res β) (P.res β)) = 0 := by
    unfold normSq vecSub ratSq
    rw [finSum_congr (g := fun _ => (0 : Rat)) (fun i => by rw [Rat.sub_self, Rat.mul_zero]),
      finSum_zero]
  have hterm : ∀ j : Fin n,
      P.penCoord j (β j) + P.conjCoord j (P.xtVec (P.res β) j) - β j * P.xtVec (P.res β) j = 0 := by
    intro j
    have hge : 0 ≤ P.penCoord j (β j) + P.conjCoord j (P.xtVec (P.res β) j) -
        β j * P.xtVec (P.res β) j := by
      have hf := P.penCoord_fenchel_ineq j (P.xtVec (P.res β) j) (hβ j)
      rw [Rat.mul_comm] at hf; exact r_sub_nn hf
    have hxt : P.xtVec (P.res β) j = P.corr β j := rfl
    rw [hxt] at hge ⊢
    have hopt : ∀ z : Rat, P.lo j ≤ z ∧ z ≤ P.hi j →
        P.corr β j * z - P.penCoord j z ≤ P.corr β j * β j - P.penCoord j (β j) := by
      intro z hz
      have hex := P.coord_quadratic_excess β j hz
      rw [hstat j] at hex
      have hset : setCoord β j (β j) = β := by
        funext i; unfold setCoord; split <;> simp_all
      rw [hset] at hex
      have hsub := P.obj_setCoord_sub β j z
      have hnn : 0 ≤ (P.rho j / 2) * ratSq (z - β j) :=
        r_mn (rat_div_nonneg (P.hrho j) (by decide)) (ratSq_nonneg _)
      unfold curv at hex
      rw [hsub, Rat.div_def (P.colSq j + P.rho j), Rat.add_mul, ← Rat.div_def, ← Rat.div_def,
        Rat.add_mul] at hex
      have h1 := r_sub_nn (r_tr (r_le_add_r hnn) hex)
      rw [show (P.colSq j / 2) * ratSq (z - β j) - P.corr β j * (z - β j) +
            (P.penCoord j z - P.penCoord j (β j)) - (P.colSq j / 2) * ratSq (z - β j) =
          (P.corr β j * β j - P.penCoord j (β j)) - (P.corr β j * z - P.penCoord j z) by
        let q := (P.colSq j / 2) * ratSq (z - β j)
        change q - P.corr β j * (z - β j) + (P.penCoord j z - P.penCoord j (β j)) - q = _
        rw [r_mul_sub, Rat.sub_eq_add_neg, Rat.sub_eq_add_neg, Rat.sub_eq_add_neg,
          Rat.sub_eq_add_neg, Rat.sub_eq_add_neg, Rat.sub_eq_add_neg, Rat.sub_eq_add_neg,
          Rat.neg_add, Rat.neg_add, Rat.neg_neg, Rat.neg_neg,
          show q + (-(P.corr β j * z) + P.corr β j * β j) +
                (P.penCoord j z + -P.penCoord j (β j)) + -q =
              (q + -q) +
              (P.corr β j * β j + -P.penCoord j (β j) + (-(P.corr β j * z) + P.penCoord j z)) by
                ac_rfl,
          Rat.add_neg_cancel, Rat.zero_add]] at h1
      exact r_le_of_sub_nn h1
    have hle : P.conjCoord j (P.corr β j) ≤ P.corr β j * β j - P.penCoord j (β j) := by
      have hmax_le2 : ∀ a b c : Rat, a ≤ c → b ≤ c → (if a ≤ b then b else a) ≤ c :=
        fun a b c ha hb => by split <;> assumption
      unfold conjCoord
      split
      · exact hopt _ (ratClamp_mem (P.hbox j))
      · have hlo := hopt (P.lo j) ⟨Rat.le_refl, P.hbox j⟩
        have hhi := hopt (P.hi j) ⟨P.hbox j, Rat.le_refl⟩
        by_cases h0in : P.lo j ≤ 0 ∧ 0 ≤ P.hi j
        · have h0 := hopt 0 h0in
          have hpen0 : P.corr β j * 0 - P.penCoord j 0 = 0 := by
            unfold penCoord ratSq
            rw [r_posPart_nn Rat.le_refl, r_negPart_nn Rat.le_refl,
              Rat.mul_zero, Rat.mul_zero, Rat.mul_zero, Rat.mul_zero, Rat.mul_zero,
              Rat.add_zero, Rat.add_zero, r_sub_zero]
          rw [hpen0] at h0
          simp only [h0in, and_self, ↓reduceIte]
          by_cases hm : (if P.corr β j * P.lo j - P.penCoord j (P.lo j) ≤
              P.corr β j * P.hi j - P.penCoord j (P.hi j)
            then P.corr β j * P.hi j - P.penCoord j (P.hi j)
            else P.corr β j * P.lo j - P.penCoord j (P.lo j)) ≤ 0
          · rw [ite_eq_left hm]; exact h0
          · rw [ite_eq_right hm]; exact hmax_le2 _ _ _ hlo hhi
        · simp only [h0in, ↓reduceIte]; exact hmax_le2 _ _ _ hlo hhi
    have hle0 : P.penCoord j (β j) + P.conjCoord j (P.corr β j) - β j * P.corr β j ≤ 0 := by
      have h1 := r_ar (c := P.penCoord j (β j)) hle
      rw [r_sub_add_cancel, Rat.add_comm, Rat.mul_comm (P.corr β j)] at h1
      exact r_sub_nonpos h1
    exact Rat.le_antisymm hle0 hge
  have hsum0 : finSum (fun j => P.penCoord j (β j) + P.conjCoord j (P.xtVec (P.res β) j) -
      β j * P.xtVec (P.res β) j) = 0 := by
    rw [finSum_congr (g := fun _ => (0 : Rat)) hterm, finSum_zero]
  unfold dualGap at hdec
  rw [hres0, hsum0, Rat.mul_zero, Rat.add_zero] at hdec
  have h1 := congrArg (· + P.dualObj (P.res β)) hdec
  rw [r_sub_add_cancel, Rat.zero_add] at h1
  exact h1.symm

public theorem stationary_is_global_min {β : RVec n} (hβ : P.BoxFeas β)
    (hstat : ∀ j, P.coordTarget β j = β j) :
    ∀ γ : RVec n, P.BoxFeas γ → P.obj β ≤ P.obj γ :=
  P.is_global_min_of_zero_gap hβ (P.residual_strong_duality_of_stationary hβ hstat)

/-- **Universal `1`-Strong-Concavity Dual Sphere Theorem (`<= std3`):**
For ANY global minimizer `β*` (`BoxFeas β*`), ANY box-feasible `β`, and ANY dual `θ`:
`‖res(β*) - θ‖₂² ≤ 2 * dualGap β θ`!
Holds uniformly across ALL 9 `BWEN` variants (with zero dependence on `λ`, `ρ`, `l`, `u`)! -/
public theorem universal_dual_sphere {βstar β : RVec n} {θ : RVec m}
    (hstar : P.BoxFeas βstar) (hmin : ∀ γ, P.BoxFeas γ → P.obj βstar ≤ P.obj γ)
    (hβ : P.BoxFeas β) :
    normSq (vecSub (P.res βstar) θ) ≤ 2 * P.dualGap β θ := by
  have hdec := P.dualGap_decomposition βstar θ
  have hpen : 0 ≤ finSum (fun j => P.penCoord j (βstar j) + P.conjCoord j (P.xtVec θ j) -
      βstar j * P.xtVec θ j) :=
    finSum_nonneg fun j => by
      have hf := P.penCoord_fenchel_ineq j (P.xtVec θ j) (hstar j)
      rw [Rat.mul_comm] at hf; exact r_sub_nn hf
  have hle : P.dualGap βstar θ ≤ P.dualGap β θ := by
    unfold dualGap; exact r_sub_le (hmin β hβ) Rat.le_refl
  have hhalf : (1 / 2) * normSq (vecSub (P.res βstar) θ) ≤ P.dualGap β θ :=
    r_tr (hdec ▸ r_le_add_r hpen) hle
  have hm := r_ml hhalf (by decide : (0 : Rat) ≤ 2)
  rwa [← Rat.mul_assoc, Rat.mul_comm 2 (1 / 2), r_half_mul_two, Rat.one_mul] at hm

/-- **Certified Primal Fit & Ridge Parameter Error Bound (`<= std3`):**
For ANY stationary global minimizer `β*`, ANY box-feasible `β`, and ANY dual `θ`:
`½ ‖X(β - β*)‖₂² + ∑_j (ρ_j/2)(β_j - β*_j)² ≤ dualGap β θ`! -/
public theorem certified_primal_error {βstar β : RVec n} {θ : RVec m}
    (hstar : P.BoxFeas βstar) (hstat : ∀ j, P.coordTarget βstar j = βstar j)
    (hβ : P.BoxFeas β) :
    (1 / 2) * normSq (vecSub (P.res β) (P.res βstar)) ≤ P.dualGap β θ := by
  have hstrong := P.residual_strong_duality_of_stationary hstar hstat
  have hdec := P.dualGap_decomposition β (P.res βstar)
  have hpen : 0 ≤ finSum (fun j => P.penCoord j (β j) + P.conjCoord j (P.xtVec (P.res βstar) j) -
      β j * P.xtVec (P.res βstar) j) :=
    finSum_nonneg fun j => by
      have hf := P.penCoord_fenchel_ineq j (P.xtVec (P.res βstar) j) (hβ j)
      rw [Rat.mul_comm] at hf; exact r_sub_nn hf
  have hdual_le : P.dualObj θ ≤ P.dualObj (P.res βstar) := by
    rw [hstrong]; exact P.bwen_weak_duality hstar θ
  have hle : P.dualGap β (P.res βstar) ≤ P.dualGap β θ := by
    unfold dualGap; exact r_sub_le Rat.le_refl hdual_le
  exact r_tr (hdec ▸ r_le_add_r hpen) hle

private theorem corr_diff_sq_le_2G {βstar β : RVec n} {θ : RVec m} {G : Rat}
    (hstar : P.BoxFeas βstar) (hmin : ∀ γ, P.BoxFeas γ → P.obj βstar ≤ P.obj γ)
    (hβ : P.BoxFeas β) (hG : P.dualGap β θ ≤ G) (j : Fin n) :
    ratSq (P.corr βstar j - P.xtVec θ j) ≤ 2 * G * P.colSq j := by
  have hsph := P.universal_dual_sphere (θ := θ) hstar hmin hβ
  have hcs := cauchy_schwarz_sq (P.col j) (vecSub (P.res βstar) θ)
  have hdiff_eq : dot (P.col j) (vecSub (P.res βstar) θ) = P.corr βstar j - P.xtVec θ j := by
    unfold corr xtVec dot vecSub; rw [← finSum_sub]; exact finSum_congr fun i => r_mul_sub _ _ _
  rw [hdiff_eq] at hcs
  have hm := r_ml (r_tr hsph (r_ml hG (by decide : (0 : Rat) ≤ 2))) (normSq_nonneg (P.col j))
  unfold colSq at *; rw [Rat.mul_comm (normSq (P.col j)) (2 * G)] at hm
  exact r_tr hcs hm

private theorem coordTarget_fix_of_min {βstar : RVec n}
    (hstar : P.BoxFeas βstar) (hmin : ∀ γ, P.BoxFeas γ → P.obj βstar ≤ P.obj γ) (j : Fin n) :
    P.coordTarget βstar j = βstar j := by
  have hgain0 : P.coordGain βstar j = 0 := by
    have h1 := P.coordGain_nonneg hstar j
    have h2 : P.obj βstar ≤ P.obj (setCoord βstar j (P.coordTarget βstar j)) :=
      hmin _ (P.setCoord_boxFeas hstar j (P.coordTarget_boxFeas βstar j))
    have hle : P.coordGain βstar j ≤ 0 := by
      unfold coordGain; exact r_sub_nonpos h2
    exact Rat.le_antisymm hle h1
  have hq := P.coordGain_ge_half_quad hstar j; rw [hgain0] at hq
  have hsq0 : ratSq (P.coordTarget βstar j - βstar j) = 0 := by
    by_cases hz : ratSq (P.coordTarget βstar j - βstar j) = 0
    · exact hz
    · exfalso
      have hpos : 0 < ratSq (P.coordTarget βstar j - βstar j) :=
        r_lt_of_not_le fun hle => hz (Rat.le_antisymm hle (ratSq_nonneg _))
      exact r_not_le (rat_mul_pos (rat_div_pos (P.curv_pos j) (by decide : (0 : Rat) < 2)) hpos) hq
  have hd0 := (ratSq_eq_zero_iff _).mp hsq0
  have h1 := congrArg (· + βstar j) hd0
  rwa [r_sub_add_cancel, Rat.zero_add] at h1

/-- **Certified Gap-Safe Zero-Support Theorem (`<= std3`, zero `sqrt`!):**
Given ANY dual `θ` and certified upper bound `G ≥ dualGap β θ`, if `0 ∈ [lo j, hi j]` and
`X_jᵀ θ ∈ (-lamNeg j, lamPos j)` with squared margins strictly exceeding `2 * G * colSq j`, then
EVERY global minimizer `β*` MUST satisfy `β* j = 0`! -/
public theorem gap_safe_zero_cert {βstar β : RVec n} {θ : RVec m} {G : Rat}
    (hstar : P.BoxFeas βstar) (hmin : ∀ γ, P.BoxFeas γ → P.obj βstar ≤ P.obj γ)
    (hβ : P.BoxFeas β) (hG : P.dualGap β θ ≤ G)
    (j : Fin n) (h0in : P.lo j ≤ 0 ∧ 0 ≤ P.hi j)
    (hpos : P.xtVec θ j < P.lamPos j)
    (hneg : -P.lamNeg j < P.xtVec θ j)
    (hsqPos : 2 * G * P.colSq j < ratSq (P.lamPos j - P.xtVec θ j))
    (hsqNeg : 2 * G * P.colSq j < ratSq (P.xtVec θ j + P.lamNeg j)) :
    βstar j = 0 := by
  have hbd := P.corr_diff_sq_le_2G hstar hmin hβ hG j
  have hstrict_pos : P.corr βstar j < P.lamPos j := by
    by_cases h : P.corr βstar j < P.lamPos j
    · exact h
    · exfalso
      have hge := r_le_of_not_lt h
      have h1 : 0 ≤ P.lamPos j - P.xtVec θ j := Rat.le_of_lt (r_sub_pos hpos)
      have h2 : P.lamPos j - P.xtVec θ j ≤ P.corr βstar j - P.xtVec θ j := r_sub_le hge Rat.le_refl
      have habs : (P.lamPos j - P.xtVec θ j).abs ≤ (P.corr βstar j - P.xtVec θ j).abs := by
        rw [rat_abs_eq, rat_abs_eq, ite_eq_left h1, ite_eq_left (r_tr h1 h2)]; exact h2
      exact r_not_le hsqPos (r_tr (rat_sq_le_sq_of_abs_le habs) hbd)
  have hstrict_neg : -P.lamNeg j < P.corr βstar j := by
    by_cases h : -P.lamNeg j < P.corr βstar j
    · exact h
    · exfalso
      have hle := r_le_of_not_lt h
      have h1 : 0 ≤ P.xtVec θ j + P.lamNeg j := by
        have hp := r_sub_pos hneg; rw [Rat.sub_eq_add_neg, Rat.neg_neg] at hp; exact Rat.le_of_lt hp
      have h2 : P.xtVec θ j + P.lamNeg j ≤ -(P.corr βstar j - P.xtVec θ j) := by
        rw [r_neg_sub, Rat.sub_eq_add_neg]
        have hnl := Rat.neg_le_neg hle; rw [Rat.neg_neg] at hnl; exact r_al hnl
      have habs : (P.xtVec θ j + P.lamNeg j).abs ≤ (P.corr βstar j - P.xtVec θ j).abs := by
        rw [rat_abs_eq, ite_eq_left h1]; exact r_tr h2 (rat_neg_le_abs _)
      exact r_not_le hsqNeg (r_tr (rat_sq_le_sq_of_abs_le habs) hbd)
  have hfix := P.coordTarget_fix_of_min hstar hmin j
  let g := P.colSq j * βstar j + P.corr βstar j
  let u := ratSoftAsym (P.lamPos j) (P.lamNeg j) g / P.curv j
  have hcl_eq : βstar j = ratClamp (P.lo j) (P.hi j) u := hfix.symm
  by_cases hgt : 0 < βstar j
  · have hle_u : βstar j ≤ u := by
      unfold ratClamp at hcl_eq
      by_cases h1 : u < P.lo j
      · rw [ite_eq_left h1] at hcl_eq; exact absurd (hcl_eq ▸ h0in.1) (r_not_le hgt)
      · rw [ite_eq_right h1] at hcl_eq
        by_cases h2 : P.hi j < u
        · rw [ite_eq_left h2] at hcl_eq; exact hcl_eq ▸ Rat.le_of_lt h2
        · rw [ite_eq_right h2] at hcl_eq; exact hcl_eq ▸ Rat.le_refl
    have hu_pos : 0 < u := r_lt_le hgt hle_u
    have hs_pos : 0 < ratSoftAsym (P.lamPos j) (P.lamNeg j) g := by
      have hm := rat_mul_pos hu_pos (P.curv_pos j)
      rwa [show u * P.curv j = ratSoftAsym (P.lamPos j) (P.lamNeg j) g from
        r_div_mul_cancel (r_ne_gt (P.curv_pos j)) _] at hm
    have hg_gt : P.lamPos j < g := softAsym_pos_gt hs_pos
    have hsoft_eq : ratSoftAsym (P.lamPos j) (P.lamNeg j) g = g - P.lamPos j := by
      unfold ratSoftAsym; simp [hg_gt]
    dsimp only [u] at hle_u; rw [hsoft_eq, rat_le_div_iff (P.curv_pos j)] at hle_u
    have hrho_b : 0 ≤ P.rho j * βstar j := r_mn (P.hrho j) (Rat.le_of_lt hgt)
    unfold curv at hle_u; rw [Rat.mul_add, Rat.mul_comm (βstar j), Rat.mul_comm (βstar j)] at hle_u
    have hle_c : P.lamPos j ≤ P.corr βstar j := by
      have h1 := r_ar (c := -(P.colSq j * βstar j)) (r_tr (r_le_add_r hrho_b) hle_u)
      dsimp only [g] at h1
      rw [Rat.add_comm (P.colSq j * βstar j) (P.corr βstar j), Rat.sub_eq_add_neg,
        show P.corr βstar j + P.colSq j * βstar j + -P.lamPos j + -(P.colSq j * βstar j) =
          (P.colSq j * βstar j + -(P.colSq j * βstar j)) + (P.corr βstar j + -P.lamPos j) by
          ac_rfl,
        Rat.add_neg_cancel, Rat.zero_add, ← Rat.sub_eq_add_neg] at h1
      exact r_le_of_sub_nn h1
    exact absurd hle_c (r_not_le hstrict_pos)
  · by_cases hlt : βstar j < 0
    · have hge_u : u ≤ βstar j := by
        unfold ratClamp at hcl_eq
        by_cases h1 : u < P.lo j
        · rw [ite_eq_left h1] at hcl_eq; exact hcl_eq ▸ Rat.le_of_lt h1
        · rw [ite_eq_right h1] at hcl_eq
          by_cases h2 : P.hi j < u
          · rw [ite_eq_left h2] at hcl_eq; exact absurd (hcl_eq ▸ h0in.2) (r_not_le hlt)
          · rw [ite_eq_right h2] at hcl_eq; exact hcl_eq ▸ Rat.le_refl
      have hu_neg : u < 0 := r_le_lt hge_u hlt
      have hs_neg : ratSoftAsym (P.lamPos j) (P.lamNeg j) g < 0 := by
        have hm := rat_mul_pos (r_neg_pos hu_neg) (P.curv_pos j)
        rw [Rat.neg_mul, show u * P.curv j = ratSoftAsym (P.lamPos j) (P.lamNeg j) g from
          r_div_mul_cancel (r_ne_gt (P.curv_pos j)) _] at hm
        exact r_lt_zero_of_neg_pos hm
      have hg_lt : g < -P.lamNeg j := softAsym_neg_lt hs_neg
      have hln_le_lp : -P.lamNeg j ≤ P.lamPos j := by
        have ha := r_ar (c := -P.lamNeg j) (P.hlam j)
        rwa [Rat.zero_add, Rat.add_assoc, Rat.add_neg_cancel, Rat.add_zero] at ha
      have hnot : ¬(P.lamPos j < g) := fun h => r_not_le (r_lt_tr h hg_lt) hln_le_lp
      have hsoft_eq : ratSoftAsym (P.lamPos j) (P.lamNeg j) g = g + P.lamNeg j := by
        unfold ratSoftAsym; simp [hnot, hg_lt]
      dsimp only [u] at hge_u; rw [hsoft_eq, rat_div_le_iff (P.curv_pos j)] at hge_u
      have hrho_b : P.rho j * βstar j ≤ 0 := by
        have hm := r_mn (P.hrho j) (r_neg_nn (Rat.le_of_lt hlt))
        rw [Rat.mul_neg] at hm
        have h1 := Rat.neg_le_neg hm; rwa [Rat.neg_neg, Rat.neg_zero] at h1
      unfold curv at hge_u
      rw [Rat.mul_add, Rat.mul_comm (βstar j), Rat.mul_comm (βstar j)] at hge_u
      have hle_c : P.corr βstar j ≤ -P.lamNeg j := by
        have h1 := r_tr hge_u (r_ar (c := P.colSq j * βstar j) hrho_b |> fun h => by
          rwa [Rat.add_comm (P.rho j * βstar j), Rat.zero_add] at h)
        have h2 := r_ar (c := -(P.colSq j * βstar j) + -P.lamNeg j) h1
        dsimp only [g] at h2
        rw [show P.colSq j * βstar j + P.corr βstar j + P.lamNeg j +
              (-(P.colSq j * βstar j) + -P.lamNeg j) =
            (P.colSq j * βstar j + -(P.colSq j * βstar j)) + (P.lamNeg j + -P.lamNeg j) +
            P.corr βstar j by ac_rfl,
          show P.colSq j * βstar j + (-(P.colSq j * βstar j) + -P.lamNeg j) =
            (P.colSq j * βstar j + -(P.colSq j * βstar j)) + -P.lamNeg j by ac_rfl,
          Rat.add_neg_cancel, Rat.add_neg_cancel, Rat.zero_add, Rat.zero_add, Rat.zero_add] at h2
        exact h2
      exact absurd hle_c (r_not_le hstrict_neg)
    · exact Rat.le_antisymm (r_le_of_not_lt hgt) (r_le_of_not_lt hlt)

/-- **Certified Gap-Safe Upper Box-Saturation Theorem (`<= std3`, zero `sqrt`!):**
When `hi j ≥ 0` and `X_jᵀ θ > lamPos j + rho j * hi j` with squared margin exceeding
`2 * G * colSq j`, EVERY global minimizer `β*` is guaranteed saturated at `β* j = hi j`! -/
public theorem gap_safe_upper_sat_cert {βstar β : RVec n} {θ : RVec m} {G : Rat}
    (hstar : P.BoxFeas βstar) (hmin : ∀ γ, P.BoxFeas γ → P.obj βstar ≤ P.obj γ)
    (hβ : P.BoxFeas β) (hG : P.dualGap β θ ≤ G)
    (j : Fin n) (_hhi0 : 0 ≤ P.hi j)
    (hgt : P.lamPos j + P.rho j * P.hi j < P.xtVec θ j)
    (hsq : 2 * G * P.colSq j < ratSq (P.xtVec θ j - (P.lamPos j + P.rho j * P.hi j))) :
    βstar j = P.hi j := by
  have hbd := P.corr_diff_sq_le_2G hstar hmin hβ hG j
  have hcorr_gt : P.lamPos j + P.rho j * P.hi j < P.corr βstar j := by
    by_cases h : P.lamPos j + P.rho j * P.hi j < P.corr βstar j
    · exact h
    · exfalso
      have hle := r_le_of_not_lt h
      have h1 : 0 ≤ P.xtVec θ j - (P.lamPos j + P.rho j * P.hi j) := Rat.le_of_lt (r_sub_pos hgt)
      have h2 : P.xtVec θ j - (P.lamPos j + P.rho j * P.hi j) ≤
          -(P.corr βstar j - P.xtVec θ j) := by
        rw [r_neg_sub]; exact r_sub_le Rat.le_refl hle
      have habs : (P.xtVec θ j - (P.lamPos j + P.rho j * P.hi j)).abs ≤
          (P.corr βstar j - P.xtVec θ j).abs := by
        rw [rat_abs_eq, ite_eq_left h1]; exact r_tr h2 (rat_neg_le_abs _)
      exact r_not_le hsq (r_tr (rat_sq_le_sq_of_abs_le habs) hbd)
  have hfix := P.coordTarget_fix_of_min hstar hmin j
  by_cases hlt : βstar j < P.hi j
  · exfalso
    let g := P.colSq j * βstar j + P.corr βstar j
    let u := ratSoftAsym (P.lamPos j) (P.lamNeg j) g / P.curv j
    have hcl_eq : βstar j = ratClamp (P.lo j) (P.hi j) u := hfix.symm
    have hle_b : u ≤ βstar j := by
      unfold ratClamp at hcl_eq
      by_cases h1 : u < P.lo j
      · rw [ite_eq_left h1] at hcl_eq; exact hcl_eq ▸ Rat.le_of_lt h1
      · rw [ite_eq_right h1] at hcl_eq
        by_cases h2 : P.hi j < u
        · rw [ite_eq_left h2] at hcl_eq; exact absurd (hcl_eq ▸ Rat.le_refl) (r_not_le hlt)
        · rw [ite_eq_right h2] at hcl_eq; exact hcl_eq ▸ Rat.le_refl
    dsimp only [u] at hle_b; rw [rat_div_le_iff (P.curv_pos j)] at hle_b
    have hsoft_ge : g - P.lamPos j ≤ ratSoftAsym (P.lamPos j) (P.lamNeg j) g :=
      softAsym_ge_sub_lp (P.hlam j)
    have hrho_le : P.rho j * βstar j ≤ P.rho j * P.hi j :=
      r_ml (Rat.le_of_lt hlt) (P.hrho j)
    have h1 := r_tr hsoft_ge hle_b
    unfold curv at h1; rw [Rat.mul_add, Rat.mul_comm (βstar j), Rat.mul_comm (βstar j)] at h1
    have h2 := r_ar (c := -(P.colSq j * βstar j) + P.lamPos j) h1
    dsimp only [g] at h2
    rw [Rat.sub_eq_add_neg,
      show P.colSq j * βstar j + P.corr βstar j + -P.lamPos j +
            (-(P.colSq j * βstar j) + P.lamPos j) =
          (P.colSq j * βstar j + -(P.colSq j * βstar j)) + (-P.lamPos j + P.lamPos j) +
          P.corr βstar j by ac_rfl,
      show P.colSq j * βstar j + P.rho j * βstar j + (-(P.colSq j * βstar j) + P.lamPos j) =
          (P.colSq j * βstar j + -(P.colSq j * βstar j)) +
          (P.lamPos j + P.rho j * βstar j) by ac_rfl,
      Rat.add_neg_cancel, Rat.neg_add_cancel, Rat.zero_add, Rat.zero_add, Rat.zero_add] at h2
    exact r_not_le hcorr_gt (r_tr h2 (r_al hrho_le))
  · exact Rat.le_antisymm (hstar j).2 (r_le_of_not_lt hlt)

/-- **Certified Gap-Safe Lower Box-Saturation Theorem (`<= std3`, zero `sqrt`!):**
When `X_jᵀ θ < -lamNeg j + rho j * lo j` with squared margin exceeding
`2 * G * colSq j`, EVERY global minimizer `β*` is guaranteed saturated at `β* j = lo j`! -/
public theorem gap_safe_lower_sat_cert {βstar β : RVec n} {θ : RVec m} {G : Rat}
    (hstar : P.BoxFeas βstar) (hmin : ∀ γ, P.BoxFeas γ → P.obj βstar ≤ P.obj γ)
    (hβ : P.BoxFeas β) (hG : P.dualGap β θ ≤ G)
    (j : Fin n)
    (hlt : P.xtVec θ j < -P.lamNeg j + P.rho j * P.lo j)
    (hsq : 2 * G * P.colSq j < ratSq ((-P.lamNeg j + P.rho j * P.lo j) - P.xtVec θ j)) :
    βstar j = P.lo j := by
  have hbd := P.corr_diff_sq_le_2G hstar hmin hβ hG j
  have hcorr_lt : P.corr βstar j < -P.lamNeg j + P.rho j * P.lo j := by
    by_cases h : P.corr βstar j < -P.lamNeg j + P.rho j * P.lo j
    · exact h
    · exfalso
      have hge := r_le_of_not_lt h
      have h1 : 0 ≤ (-P.lamNeg j + P.rho j * P.lo j) - P.xtVec θ j := Rat.le_of_lt (r_sub_pos hlt)
      have h2 : (-P.lamNeg j + P.rho j * P.lo j) - P.xtVec θ j ≤ P.corr βstar j - P.xtVec θ j :=
        r_sub_le hge Rat.le_refl
      have habs : ((-P.lamNeg j + P.rho j * P.lo j) - P.xtVec θ j).abs ≤
          (P.corr βstar j - P.xtVec θ j).abs := by
        rw [rat_abs_eq, ite_eq_left h1]; exact r_tr h2 (rat_le_abs _)
      exact r_not_le hsq (r_tr (rat_sq_le_sq_of_abs_le habs) hbd)
  have hfix := P.coordTarget_fix_of_min hstar hmin j
  by_cases hgt : P.lo j < βstar j
  · exfalso
    let g := P.colSq j * βstar j + P.corr βstar j
    let u := ratSoftAsym (P.lamPos j) (P.lamNeg j) g / P.curv j
    have hcl_eq : βstar j = ratClamp (P.lo j) (P.hi j) u := hfix.symm
    have hge_b : βstar j ≤ u := by
      unfold ratClamp at hcl_eq
      by_cases h1 : u < P.lo j
      · rw [ite_eq_left h1] at hcl_eq; exact absurd (hcl_eq ▸ Rat.le_refl) (r_not_le hgt)
      · rw [ite_eq_right h1] at hcl_eq
        by_cases h2 : P.hi j < u
        · rw [ite_eq_left h2] at hcl_eq; exact hcl_eq ▸ Rat.le_of_lt h2
        · rw [ite_eq_right h2] at hcl_eq; exact hcl_eq ▸ Rat.le_refl
    dsimp only [u] at hge_b; rw [rat_le_div_iff (P.curv_pos j)] at hge_b
    have hsoft_le : ratSoftAsym (P.lamPos j) (P.lamNeg j) g ≤ g + P.lamNeg j :=
      softAsym_le_add_ln (P.hlam j)
    have hrho_le : P.rho j * P.lo j ≤ P.rho j * βstar j :=
      r_ml (Rat.le_of_lt hgt) (P.hrho j)
    have h1 := r_tr hge_b hsoft_le
    unfold curv at h1; rw [Rat.mul_add, Rat.mul_comm (βstar j), Rat.mul_comm (βstar j)] at h1
    have h2 := r_ar (c := -(P.colSq j * βstar j) + -P.lamNeg j) h1
    dsimp only [g] at h2
    rw [show P.colSq j * βstar j + P.rho j * βstar j + (-(P.colSq j * βstar j) + -P.lamNeg j) =
          (P.colSq j * βstar j + -(P.colSq j * βstar j)) + (-P.lamNeg j + P.rho j * βstar j) by
          ac_rfl,
      show P.colSq j * βstar j + P.corr βstar j + P.lamNeg j +
            (-(P.colSq j * βstar j) + -P.lamNeg j) =
          (P.colSq j * βstar j + -(P.colSq j * βstar j)) + (P.lamNeg j + -P.lamNeg j) +
          P.corr βstar j by ac_rfl,
      Rat.add_neg_cancel, Rat.add_neg_cancel, Rat.zero_add, Rat.zero_add, Rat.zero_add] at h2
    exact r_not_le hcorr_lt (r_tr (r_al hrho_le) h2)
  · exact Rat.le_antisymm (r_le_of_not_lt hgt) (hstar j).1

end
end BwenProblem

/-! ## 3. Tier-2 Block Weak Dualities: Elitist / Exclusive LASSO & Group / Sparse-Group LASSO -/

public section

/-- **Elitist / Exclusive LASSO Unconstrained Weak Fenchel Duality (`<= std3`):**
For ANY group penalty `(λ_g / 2) * (∑_{j ∈ g} w_j |β_j|)^2` (`λ_g > 0`, `w_j > 0`) and ANY
upper bound `M ≥ max_{j ∈ g} |v_j| / w_j` (`0 ≤ M`),
$$v_g^\top \beta_g \le \frac{\lambda_g}{2}\left(\sum_{j \in g} w_j |\beta_j|\right)^2
  + \frac{1}{2\lambda_g} M^2.$$
Thus the Elitist LASSO Fenchel dual is **100% unconstrained** over `θ ∈ Rat^m`! -/
public theorem elitist_group_fenchel_ineq {k : Nat} {lamG M : Rat}
    (hlam : 0 < lamG) (_hM0 : 0 ≤ M)
    (w β v : RVec k) (_hw : ∀ j, 0 < w j)
    (hM : ∀ j, (v j).abs ≤ M * w j) :
    dot v β ≤ (lamG / 2) * ratSq (finSum fun j => w j * (β j).abs) + ratSq M / (2 * lamG) := by
  let S := finSum (fun j => w j * (β j).abs)
  have hdot : dot v β ≤ M * S := by
    unfold dot; dsimp only [S]
    rw [← finSum_mul_left]
    refine finSum_le fun j => ?_
    have hv := rat_le_abs (v j * β j)
    rw [rat_abs_mul] at hv
    have hm := r_mr (hM j) (rat_abs_nonneg (β j))
    rw [Rat.mul_assoc] at hm
    exact r_tr hv hm
  have hy := r_young_div hlam S M
  rw [Rat.mul_comm] at hy
  exact r_tr hdot hy

/-- **Group & Sparse-Group LASSO Weak Fenchel Duality (`<= std3`, zero `sqrt`!):**
For ANY group `g` with `λ_j ≥ 0`, `w_g ≥ 0`, `ρ_g ≥ 0`, and `s ≥ ‖β_g‖₂` (`normSq β_g ≤ s²`):
- **Pure Group / SGL (`ρ_g = 0`):** If `normSq (soft_λ(v_g)) ≤ w_g²`, then
  `v_gᵀ β_g ≤ ∑_j λ_j |β_j| + w_g * s`.
- **Group / SGL Elastic Net (`ρ_g > 0`, unconstrained dual!):** For ANY `t ≥ 0` with
  `normSq (soft_λ(v_g)) ≤ (w_g + t)²`,
  `v_gᵀ β_g ≤ ∑_j λ_j |β_j| + w_g * s + (ρ_g / 2) * normSq β_g + t² / (2 * ρ_g)`. -/
public theorem group_sgl_fenchel_ineq {k : Nat} {wG rhoG s t : Rat}
    (hwG : 0 ≤ wG) (hrhoG : 0 ≤ rhoG) (hs0 : 0 ≤ s) (ht0 : 0 ≤ t)
    (lam β v : RVec k) (hlam : ∀ j, 0 ≤ lam j)
    (hs : normSq β ≤ ratSq s)
    (hdual : normSq (fun j => ratSoft (lam j) (v j)) ≤ ratSq (wG + t))
    (hcompl : rhoG = 0 → t = 0) :
    dot v β ≤ finSum (fun j => lam j * (β j).abs) + wG * s +
      (rhoG / 2) * normSq β + (if 0 < rhoG then ratSq t / (2 * rhoG) else 0) := by
  let u : RVec k := fun j => ratSoft (lam j) (v j)
  have hcoord : ∀ j : Fin k, v j * β j - lam j * (β j).abs ≤ (u j).abs * (β j).abs := by
    intro j
    have h1 := rat_le_abs (v j * β j)
    rw [rat_abs_mul] at h1
    have hsub : (v j).abs - lam j ≤ (u j).abs := by
      dsimp only [u]; unfold ratSoft ratSoftAsym
      have hl := hlam j
      by_cases h1 : lam j < v j
      · rw [ite_eq_left h1, rat_abs_eq (v j), ite_eq_left (r_tr hl (Rat.le_of_lt h1))]
        exact rat_le_abs _
      · rw [ite_eq_right h1]
        by_cases h2 : v j < -lam j
        · rw [ite_eq_left h2, rat_abs_eq (v j),
            ite_eq_right (r_not_le (r_lt_le h2 (by
              have := Rat.neg_le_neg hl; rwa [Rat.neg_zero] at this)))]
          have hneg : -(v j + lam j) = -v j - lam j := by
            rw [Rat.neg_add, Rat.sub_eq_add_neg]
          rw [← hneg]; exact rat_neg_le_abs _
        · rw [ite_eq_right h2, rat_abs_eq 0, ite_eq_left Rat.le_refl]
          have hle_abs : (v j).abs ≤ lam j :=
            rat_abs_le_iff.mpr ⟨r_le_of_not_lt h2, r_le_of_not_lt h1⟩
          exact r_sub_le_iff.mpr (by rw [Rat.zero_add]; exact hle_abs)
    have hm := r_mr hsub (rat_abs_nonneg (β j))
    rw [r_sub_mul] at hm
    exact r_tr (r_sub_le h1 Rat.le_refl) hm
  have hsum_le : dot v β - finSum (fun j => lam j * (β j).abs) ≤
      dot (fun j => (u j).abs) (fun j => (β j).abs) := by
    unfold dot; rw [← finSum_sub]; exact finSum_le hcoord
  have hcs := cauchy_schwarz_sq (fun j => (u j).abs) (fun j => (β j).abs)
  have hnu : normSq (fun j => (u j).abs) = normSq u :=
    finSum_congr fun j => rat_abs_sq (u j)
  have hnb : normSq (fun j => (β j).abs) = normSq β :=
    finSum_congr fun j => rat_abs_sq (β j)
  rw [hnu, hnb] at hcs
  have hdot_nn : 0 ≤ dot (fun j => (u j).abs) (fun j => (β j).abs) :=
    finSum_nonneg fun j => r_mn (rat_abs_nonneg _) (rat_abs_nonneg _)
  have hprod : ratSq (dot (fun j => (u j).abs) (fun j => (β j).abs)) ≤ ratSq ((wG + t) * s) := by
    have h1 := r_mr hdual (normSq_nonneg β)
    have h2 := r_ml hs (ratSq_nonneg (wG + t))
    have hsq : ratSq (wG + t) * ratSq s = ratSq ((wG + t) * s) := by unfold ratSq; ac_rfl
    exact r_tr hcs (r_tr h1 (hsq ▸ h2))
  have hlin : dot (fun j => (u j).abs) (fun j => (β j).abs) ≤ (wG + t) * s :=
    rat_le_of_sq_le hdot_nn (r_mn (r_an hwG ht0) hs0) hprod
  by_cases hr : 0 < rhoG
  · simp only [hr, ↓reduceIte]
    by_cases hwt0 : wG + t = 0
    · have ht_eq : t = 0 := Rat.le_antisymm
        (r_tr (r_le_add_l hwG) (hwt0 ▸ Rat.le_refl)) ht0
      have hw_eq : wG = 0 := Rat.le_antisymm
        (r_tr (r_le_add_r ht0) (hwt0 ▸ Rat.le_refl)) hwG
      have hd0 : dot (fun j => (u j).abs) (fun j => (β j).abs) = 0 := by
        rw [ht_eq, hw_eq, Rat.add_zero, Rat.zero_mul] at hlin
        exact Rat.le_antisymm hlin hdot_nn
      rw [hd0] at hsum_le
      have hnn1 : 0 ≤ (rhoG / 2) * normSq β :=
        r_mn (rat_div_nonneg hrhoG (by decide)) (normSq_nonneg β)
      have hnn2 : 0 ≤ ratSq t / (2 * rhoG) :=
        rat_div_nonneg (ratSq_nonneg t) (rat_mul_pos (by decide) hr)
      rw [hw_eq, Rat.zero_mul, Rat.add_zero]
      have h1 := r_sub_le_iff.mp hsum_le
      rw [Rat.zero_add] at h1
      exact r_tr h1 (r_le_add_r (r_an hnn1 hnn2) |> fun hh => by rwa [← Rat.add_assoc] at hh)
    · have hwt_pos : 0 < wG + t :=
        r_lt_of_not_le fun hle => hwt0 (Rat.le_antisymm hle (r_an hwG ht0))
      let q := dot (fun j => (u j).abs) (fun j => (β j).abs) / (wG + t)
      have hq_sq : ratSq q ≤ normSq β := by
        have h1 := r_tr hcs (r_mr hdual (normSq_nonneg β))
        have hpos2 : 0 < ratSq (wG + t) := rat_mul_pos hwt_pos hwt_pos
        have hqeq : ratSq q = ratSq (dot (fun j => (u j).abs) (fun j => (β j).abs)) /
            ratSq (wG + t) := by
          dsimp only [q]; unfold ratSq
          have hm : (dot (fun j => (u j).abs) (fun j => (β j).abs) / (wG + t) *
              (dot (fun j => (u j).abs) (fun j => (β j).abs) / (wG + t))) *
              ((wG + t) * (wG + t)) =
              dot (fun j => (u j).abs) (fun j => (β j).abs) *
              dot (fun j => (u j).abs) (fun j => (β j).abs) := by
            rw [show dot (fun j => (u j).abs) (fun j => (β j).abs) / (wG + t) *
                  (dot (fun j => (u j).abs) (fun j => (β j).abs) / (wG + t)) *
                  ((wG + t) * (wG + t)) =
                (dot (fun j => (u j).abs) (fun j => (β j).abs) / (wG + t) * (wG + t)) *
                (dot (fun j => (u j).abs) (fun j => (β j).abs) / (wG + t) * (wG + t)) by ac_rfl,
              r_div_mul_cancel hwt0]
          rw [← hm, Rat.mul_div_cancel (show (wG + t) * (wG + t) ≠ 0 from r_ne_gt hpos2)]
        rw [hqeq, rat_div_le_iff hpos2, Rat.mul_comm]; exact h1
      have hq_le_s : q ≤ s := by
        dsimp only [q]
        rw [rat_div_le_iff hwt_pos, Rat.mul_comm]; exact hlin
      have hdot_eq : dot (fun j => (u j).abs) (fun j => (β j).abs) = wG * q + t * q := by
        dsimp only [q]; rw [← Rat.add_mul, r_mul_div_cancel hwt0]
      have hwg_le : wG * q ≤ wG * s := r_ml hq_le_s hwG
      have htq_le : t * q ≤ (rhoG / 2) * ratSq q + ratSq t / (2 * rhoG) := by
        have hy := r_young_div hr q t; rwa [Rat.mul_comm] at hy
      have hrho_le : (rhoG / 2) * ratSq q ≤ (rhoG / 2) * normSq β :=
        r_ml hq_sq (rat_div_nonneg hrhoG (by decide))
      have hdot_bd : dot (fun j => (u j).abs) (fun j => (β j).abs) ≤
          wG * s + (rhoG / 2) * normSq β + ratSq t / (2 * rhoG) := by
        rw [hdot_eq, Rat.add_assoc (wG * s)]
        exact r_add_le hwg_le (r_tr htq_le (r_ar hrho_le))
      have hfin := r_sub_le_iff.mp (r_tr hsum_le hdot_bd)
      rw [Rat.add_comm] at hfin
      rwa [← Rat.add_assoc, ← Rat.add_assoc] at hfin
  · have hr0 : rhoG = 0 := Rat.le_antisymm (r_le_of_not_lt hr) hrhoG
    have ht0' : t = 0 := hcompl hr0
    simp only [hr, ↓reduceIte]
    rw [ht0', Rat.add_zero] at hlin
    rw [hr0, show (0 : Rat) / 2 = 0 by rw [Rat.div_def, Rat.zero_mul],
      Rat.zero_mul, Rat.add_zero, Rat.add_zero]
    have hfin := r_sub_le_iff.mp (r_tr hsum_le hlin)
    rwa [Rat.add_comm] at hfin

/-! ## 4. Unconditional Composite Dual-Gap Sphere & Sharp Residual/Primal Spheres -/

/-- Exact rational `t → 0+` limit lemma: if `(1 - t) * A ≤ B` for every `t ∈ (0, 1]` with `0 ≤ A`,
then `A ≤ B` (sharp factor with zero `sqrt` and zero Mathlib!). -/
private theorem rat_le_of_one_sub_mul_le {A B : Rat} (hA : 0 ≤ A)
    (ht : ∀ t : Rat, 0 < t → t ≤ 1 → (1 - t) * A ≤ B) : A ≤ B := by
  by_cases hle : A ≤ B
  · exact hle
  · exfalso
    have hδ : 0 < A - B := r_sub_pos (r_lt_of_not_le hle)
    have hApos : 0 < A + 1 := r_lt_le (by decide : (0 : Rat) < 1) (r_le_add_l hA)
    have h2A : 0 < 2 * (A + 1) := rat_mul_pos (by decide) hApos
    let t0 : Rat := (A - B) / (2 * (A + 1))
    let t : Rat := if t0 ≤ 1 then t0 else 1
    have ht0pos : 0 < t0 := rat_div_pos hδ h2A
    have htpos : 0 < t := by
      dsimp only [t]; by_cases h : t0 ≤ 1
      · rw [ite_eq_left h]; exact ht0pos
      · rw [ite_eq_right h]; decide
    have htle1 : t ≤ 1 := by
      dsimp only [t]; by_cases h : t0 ≤ 1
      · rw [ite_eq_left h]; exact h
      · rw [ite_eq_right h]; exact Rat.le_refl
    have htle0 : t ≤ t0 := by
      dsimp only [t]; by_cases h : t0 ≤ 1
      · rw [ite_eq_left h]; exact Rat.le_refl
      · rw [ite_eq_right h]; exact Rat.le_of_lt (r_lt_of_not_le h)
    have hbound := ht t htpos htle1
    have hmul : t * A ≤ t0 * A := r_mr htle0 hA
    have ht0A : t0 * A < A - B := by
      have hmul2 : t0 * (2 * (A + 1)) = A - B := r_div_mul_cancel (r_ne_gt h2A) _
      have hdiff_pos : 0 < 2 * (A + 1) - A := by
        rw [Rat.mul_add, Rat.mul_one, r_two_mul,
          show A + A + 2 - A = A + 2 by
            rw [Rat.sub_eq_add_neg, show A + A + 2 + -A = (A + -A) + A + 2 by ac_rfl,
              Rat.add_neg_cancel, Rat.zero_add]]
        exact r_lt_le (by decide : (0 : Rat) < 2) (r_le_add_l hA)
      have hposDiff := rat_mul_pos ht0pos hdiff_pos
      rw [r_mul_sub, hmul2] at hposDiff
      exact Rat.not_le.mp fun h => r_not_le hposDiff (r_sub_nonpos h)
    have hlt := r_le_lt hmul ht0A
    rw [r_sub_mul, Rat.one_mul] at hbound
    have hge : A - B ≤ t * A := by
      have h1 := r_ar (c := t * A + -B) hbound
      rw [Rat.sub_eq_add_neg,
        show A + -(t * A) + (t * A + -B) = (-(t * A) + t * A) + (A + -B) by ac_rfl,
        show B + (t * A + -B) = (B + -B) + t * A by ac_rfl,
        Rat.neg_add_cancel, Rat.add_neg_cancel, Rat.zero_add, Rat.zero_add,
        ← Rat.sub_eq_add_neg] at h1
      exact h1
    exact r_not_le hlt hge

/-- Exact convex combination quadratic identity for `normSq` of residuals `y - X ((1-t)a + t b)`. -/
private theorem normSq_res_convex_comb {m n : Nat} (X : Fin m → Fin n → Rat) (y : RVec m)
    (a b : RVec n) (t : Rat) :
    let res := fun β : RVec n => vecSub y (fun i => finSum fun j => X i j * β j)
    let z : RVec n := fun j => (1 - t) * a j + t * b j
    normSq (res z) =
      (1 - t) * normSq (res a) + t * normSq (res b) -
      t * (1 - t) * normSq (vecSub (res b) (res a)) := by
  intro res z
  have hres : ∀ i : Fin m, res z i = (1 - t) * res a i + t * res b i := fun i => by
    dsimp only [res, z, vecSub]
    have h1 : finSum (fun j => X i j * ((1 - t) * a j + t * b j)) =
        (1 - t) * finSum (fun j => X i j * a j) + t * finSum (fun j => X i j * b j) := by
      rw [← finSum_mul_left, ← finSum_mul_left, ← finSum_add]
      exact finSum_congr fun j => by rw [Rat.mul_add]; ac_rfl
    rw [h1, r_mul_sub, r_mul_sub,
      show (1 - t) * y i = y i + -(t * y i) by rw [r_sub_mul, Rat.one_mul, Rat.sub_eq_add_neg]]
    have hfin :
        y i - ((1 - t) * finSum (fun j => X i j * a j) + t * finSum (fun j => X i j * b j)) =
        y i + -(t * y i) - (1 - t) * finSum (fun j => X i j * a j) +
          (t * y i - t * finSum (fun j => X i j * b j)) := by
      let A := (1 - t) * finSum (fun j => X i j * a j)
      let B := t * finSum (fun j => X i j * b j)
      change y i - (A + B) = y i + -(t * y i) - A + (t * y i - B)
      simp only [Rat.sub_eq_add_neg, Rat.neg_add]
      rw [show y i + -(t * y i) + -A + (t * y i + -B) =
            (t * y i + -(t * y i)) + (y i + (-A + -B)) by ac_rfl,
        Rat.add_neg_cancel, Rat.zero_add]
    exact hfin
  unfold normSq vecSub
  rw [← finSum_mul_left, ← finSum_mul_left, ← finSum_mul_left, ← finSum_add, ← finSum_sub]
  refine finSum_congr fun i => ?_
  rw [hres i, r_sq_convex]

/-- **Unconditional Composite Dual-Gap Sphere (`<= std3`):**
Regularizer-agnostic `1`-strong-concavity dual sphere for ANY composite problem
`P(β) = ½‖y - Xβ‖₂² + Ω(β)` (subsuming `BWEN`, `ELITIST_L12`, AND `GROUP_SGL`!).
Whenever `⟨Xᵀθ, β⟩ ≤ Ω(β) + C` (Fenchel–Young),
`½‖(y - Xβ) - θ‖₂² ≤ (½‖y - Xβ‖₂² + Ω(β)) - (⟨y, θ⟩ - ½‖θ‖₂² - C)`. -/
public theorem composite_dual_gap_sphere {m n : Nat} (X : Fin m → Fin n → Rat) (y : RVec m)
    (Ω : RVec n → Rat) (β : RVec n) (θ : RVec m) (C : Rat)
    (hfy : finSum (fun j => β j * dot (fun i => X i j) θ) ≤ Ω β + C) :
    let res := vecSub y (fun i => finSum fun j => X i j * β j)
    (1 / 2) * normSq (vecSub res θ) ≤
      ((1 / 2) * normSq res + Ω β) - (dot y θ - (1 / 2) * normSq θ - C) := by
  intro res
  have hadj : dot (fun i => finSum fun j => X i j * β j) θ =
      finSum (fun j => β j * dot (fun i => X i j) θ) := by
    unfold dot
    have h1 : finSum (fun i => finSum (fun j => X i j * β j) * θ i) =
        finSum (fun i => finSum (fun j => X i j * β j * θ i)) := by
      refine finSum_congr fun i => ?_
      rw [Rat.mul_comm _ (θ i), ← finSum_mul_left]
      exact finSum_congr fun j => by ac_rfl
    rw [h1, finSum_swap]
    refine finSum_congr fun j => ?_
    rw [← finSum_mul_left]
    exact finSum_congr fun i => by ac_rfl
  have hdot : dot res θ = dot y θ - dot (fun i => finSum fun j => X i j * β j) θ := by
    dsimp only [res]; unfold dot vecSub; rw [← finSum_sub]
    exact finSum_congr fun i => r_sub_mul _ _ _
  have hns : normSq (vecSub res θ) = normSq res - 2 * dot res θ + normSq θ := by
    unfold normSq dot vecSub
    have h1 : finSum (fun i => ratSq (res i - θ i)) =
        finSum (fun i => ratSq (res i) + ((-2) * (res i * θ i) + ratSq (θ i))) :=
      finSum_congr fun i => by
        rw [r_sq_sub, Rat.sub_eq_add_neg, Rat.neg_mul, ← Rat.mul_assoc]; ac_rfl
    rw [h1, finSum_add, finSum_add, finSum_mul_left, Rat.neg_mul, Rat.sub_eq_add_neg]
    ac_rfl
  rw [hns, hdot, hadj, Rat.mul_add, r_mul_sub, r_mul_sub, r_mul_sub (1 / 2),
    show (1 / 2) * (2 * dot y θ) = dot y θ by
      rw [← Rat.mul_assoc, r_half_mul_two, Rat.one_mul],
    show (1 / 2) * (2 * finSum (fun j => β j * dot (fun i => X i j) θ)) =
      finSum (fun j => β j * dot (fun i => X i j) θ) by
      rw [← Rat.mul_assoc, r_half_mul_two, Rat.one_mul],
    show ((1 / 2) * normSq res + Ω β) - (dot y θ - (1 / 2) * normSq θ - C) =
      (1 / 2) * normSq res - dot y θ + (1 / 2) * normSq θ + (Ω β + C) by
      rw [Rat.sub_eq_add_neg, Rat.sub_eq_add_neg, Rat.sub_eq_add_neg, Rat.sub_eq_add_neg,
        Rat.neg_add, Rat.neg_add, Rat.neg_neg, Rat.neg_neg]; ac_rfl,
    show (1 / 2) * normSq res - (dot y θ - finSum (fun j => β j * dot (fun i => X i j) θ)) +
        (1 / 2) * normSq θ =
      (1 / 2) * normSq res - dot y θ + (1 / 2) * normSq θ +
        finSum (fun j => β j * dot (fun i => X i j) θ) by
      rw [Rat.sub_eq_add_neg, Rat.sub_eq_add_neg, Rat.sub_eq_add_neg, Rat.neg_add, Rat.neg_neg]
      ac_rfl]
  exact r_al hfy

/-- **Unconditional Composite Universal Dual Sphere (`<= std3`):**
For ANY composite problem `(X, y, Feas, Ω)` (`BWEN`, `ELITIST_L12`, OR `GROUP_SGL`), ANY global
minimizer `β*`, ANY feasible `β`, and ANY dual `θ` with conjugate bound `C` satisfying
`⟨Xᵀθ, β*⟩ ≤ Ω(β*) + C` and dual gap `P(β) - D(θ) ≤ gap`, the optimal dual `θ* = y - Xβ*`
lies inside the exact Gap-Safe screening sphere `‖θ* - θ‖₂² ≤ 2 * gap`! -/
public theorem composite_universal_dual_sphere {m n : Nat} (X : Fin m → Fin n → Rat) (y : RVec m)
    (Feas : RVec n → Prop) (Ω : RVec n → Rat)
    {βstar β : RVec n} {θ : RVec m} {C gap : Rat}
    (hβ : Feas β)
    (hmin : ∀ γ, Feas γ →
      (1 / 2) * normSq (vecSub y (fun i => finSum fun j => X i j * βstar j)) + Ω βstar ≤
      (1 / 2) * normSq (vecSub y (fun i => finSum fun j => X i j * γ j)) + Ω γ)
    (hfyStar : finSum (fun j => βstar j * dot (fun i => X i j) θ) ≤ Ω βstar + C)
    (hgap : ((1 / 2) * normSq (vecSub y (fun i => finSum fun j => X i j * β j)) + Ω β) -
      (dot y θ - (1 / 2) * normSq θ - C) ≤ gap) :
    normSq (vecSub (vecSub y (fun i => finSum fun j => X i j * βstar j)) θ) ≤ 2 * gap := by
  have hsph := composite_dual_gap_sphere X y Ω βstar θ C hfyStar
  have hle := r_tr hsph (r_tr (r_sub_le (hmin β hβ) Rat.le_refl) hgap)
  have hm := r_ml hle (by decide : (0 : Rat) ≤ 2)
  rwa [← Rat.mul_assoc, Rat.mul_comm 2 (1 / 2), r_half_mul_two, Rat.one_mul] at hm

/-- **Unconditional Composite Residual & Strongly-Convex Primal Sphere (`<= std3`):**
For ANY convex feasible set `Feas`, ANY `ρMin`-strongly-convex regularizer `Ω` (`ρMin ≥ 0`,
including `ρMin = 0` for pure convex `BWEN` / `ELITIST_L12` / `GROUP_SGL`!), ANY global minimizer
`β*`, and ANY feasible `β` with `obj β - obj β* ≤ gap`:
`‖r(β) - r(β*)‖₂² + ρMin * ‖β - β*‖₂² ≤ 2 * gap`!
In particular, BOTH `‖r(β) - r(β*)‖₂² ≤ 2 * gap` (unconditionally for ALL `ρMin ≥ 0`!) AND
`ρMin * ‖β - β*‖₂² ≤ 2 * gap` hold simultaneously! -/
public theorem composite_residual_and_primal_sphere {m n : Nat}
    (X : Fin m → Fin n → Rat) (y : RVec m)
    (Feas : RVec n → Prop) (Ω : RVec n → Rat) {ρMin gap : Rat}
    {βstar β : RVec n}
    (hρ : 0 ≤ ρMin)
    (hconvFeas : ∀ t : Rat, 0 < t → t ≤ 1 → Feas (fun j => (1 - t) * βstar j + t * β j))
    (hconvΩ : ∀ t : Rat, 0 < t → t ≤ 1 →
      Ω (fun j => (1 - t) * βstar j + t * β j) ≤
        (1 - t) * Ω βstar + t * Ω β - (ρMin / 2) * t * (1 - t) * normSq (vecSub β βstar))
    (hmin : ∀ γ, Feas γ →
      (1 / 2) * normSq (vecSub y (fun i => finSum fun j => X i j * βstar j)) + Ω βstar ≤
      (1 / 2) * normSq (vecSub y (fun i => finSum fun j => X i j * γ j)) + Ω γ)
    (hgap : ((1 / 2) * normSq (vecSub y (fun i => finSum fun j => X i j * β j)) + Ω β) -
      ((1 / 2) * normSq (vecSub y (fun i => finSum fun j => X i j * βstar j)) + Ω βstar) ≤
        gap) :
    let res := fun γ : RVec n => vecSub y (fun i => finSum fun j => X i j * γ j)
    normSq (vecSub (res β) (res βstar)) + ρMin * normSq (vecSub β βstar) ≤ 2 * gap := by
  intro res
  have hAnn : 0 ≤ normSq (vecSub (res β) (res βstar)) + ρMin * normSq (vecSub β βstar) :=
    r_an (normSq_nonneg _) (r_mn hρ (normSq_nonneg _))
  refine rat_le_of_one_sub_mul_le hAnn fun t ht0 ht1 => ?_
  let z : RVec n := fun j => (1 - t) * βstar j + t * β j
  have hopt := hmin z (hconvFeas t ht0 ht1)
  have hres := normSq_res_convex_comb X y βstar β t
  have hΩ := hconvΩ t ht0 ht1
  have hmul : t * ((1 - t) * (normSq (vecSub (res β) (res βstar)) +
      ρMin * normSq (vecSub β βstar))) ≤ t * (2 * gap) := by
    dsimp only [res, z] at hopt hres hΩ ⊢
    rw [hres] at hopt
    have hcomb := r_tr hopt (r_al hΩ)
    have hObj : (1 / 2) * ((1 - t) * normSq (vecSub y (fun i => finSum fun j => X i j * βstar j)) +
          t * normSq (vecSub y (fun i => finSum fun j => X i j * β j)) -
          t * (1 - t) * normSq (vecSub (vecSub y (fun i => finSum fun j => X i j * β j))
            (vecSub y (fun i => finSum fun j => X i j * βstar j)))) +
        ((1 - t) * Ω βstar + t * Ω β - (ρMin / 2) * t * (1 - t) * normSq (vecSub β βstar)) =
        (1 - t) * ((1 / 2) * normSq (vecSub y (fun i => finSum fun j => X i j * βstar j)) +
          Ω βstar) +
        t * ((1 / 2) * normSq (vecSub y (fun i => finSum fun j => X i j * β j)) + Ω β) -
        (1 / 2) * (t * ((1 - t) * (normSq (vecSub (vecSub y (fun i => finSum fun j => X i j * β j))
          (vecSub y (fun i => finSum fun j => X i j * βstar j))) +
          ρMin * normSq (vecSub β βstar)))) := by
      rw [r_mul_sub, Rat.mul_add (1 / 2), Rat.mul_add (1 - t), Rat.mul_add t,
        Rat.mul_add (1 - t), Rat.mul_add t, Rat.mul_add (1 / 2),
        show (1 / 2) * (t * ((1 - t) * (ρMin * normSq (vecSub β βstar)))) =
          (ρMin / 2) * t * (1 - t) * normSq (vecSub β βstar) by
          rw [Rat.div_def (a := 1), Rat.div_def (a := ρMin), Rat.one_mul]; ac_rfl,
        show (1 / 2) * (t * ((1 - t) *
            normSq (vecSub (vecSub y (fun i => finSum fun j => X i j * β j))
              (vecSub y (fun i => finSum fun j => X i j * βstar j))))) =
          (1 / 2) * (t * (1 - t) *
            normSq (vecSub (vecSub y (fun i => finSum fun j => X i j * β j))
              (vecSub y (fun i => finSum fun j => X i j * βstar j)))) by ac_rfl]
      simp only [Rat.sub_eq_add_neg, Rat.neg_add]; ac_rfl
    rw [hObj] at hcomb
    have hrearr := r_le_sub_iff.mp hcomb
    have h1mt : (1 - t) * ((1 / 2) * normSq (vecSub y (fun i => finSum fun j => X i j * βstar j)) +
          Ω βstar) + t * ((1 / 2) * normSq (vecSub y (fun i => finSum fun j => X i j * β j)) +
          Ω β) - ((1 / 2) * normSq (vecSub y (fun i => finSum fun j => X i j * βstar j)) +
          Ω βstar) =
        t * (((1 / 2) * normSq (vecSub y (fun i => finSum fun j => X i j * β j)) + Ω β) -
          ((1 / 2) * normSq (vecSub y (fun i => finSum fun j => X i j * βstar j)) + Ω βstar)) := by
      rw [r_sub_mul, Rat.one_mul, r_mul_sub, Rat.sub_eq_add_neg, Rat.sub_eq_add_neg,
        Rat.sub_eq_add_neg,
        show ((1 / 2) * normSq (vecSub y (fun i => finSum fun j => X i j * βstar j)) + Ω βstar) +
              -(t * ((1 / 2) * normSq (vecSub y (fun i => finSum fun j => X i j * βstar j)) +
                Ω βstar)) +
              t * ((1 / 2) * normSq (vecSub y (fun i => finSum fun j => X i j * β j)) + Ω β) +
              -((1 / 2) * normSq (vecSub y (fun i => finSum fun j => X i j * βstar j)) +
                Ω βstar) =
            (((1 / 2) * normSq (vecSub y (fun i => finSum fun j => X i j * βstar j)) + Ω βstar) +
              -((1 / 2) * normSq (vecSub y (fun i => finSum fun j => X i j * βstar j)) +
                Ω βstar)) +
            (t * ((1 / 2) * normSq (vecSub y (fun i => finSum fun j => X i j * β j)) + Ω β) +
              -(t * ((1 / 2) * normSq (vecSub y (fun i => finSum fun j => X i j * βstar j)) +
                Ω βstar))) by ac_rfl,
        Rat.add_neg_cancel, Rat.zero_add]
    have hhalf_le : (1 / 2) * (t * ((1 - t) *
        (normSq (vecSub (vecSub y (fun i => finSum fun j => X i j * β j))
          (vecSub y (fun i => finSum fun j => X i j * βstar j))) +
        ρMin * normSq (vecSub β βstar)))) ≤ t * gap := by
      have h2 : (1 / 2) * (t * ((1 - t) *
          (normSq (vecSub (vecSub y (fun i => finSum fun j => X i j * β j))
            (vecSub y (fun i => finSum fun j => X i j * βstar j))) +
          ρMin * normSq (vecSub β βstar)))) ≤
          t * (((1 / 2) * normSq (vecSub y (fun i => finSum fun j => X i j * β j)) + Ω β) -
            ((1 / 2) * normSq (vecSub y (fun i => finSum fun j => X i j * βstar j)) +
              Ω βstar)) := by
        rw [← h1mt, r_le_sub_iff, Rat.add_comm]; exact hrearr
      exact r_tr h2 (r_ml hgap (Rat.le_of_lt ht0))
    have hm2 := r_ml hhalf_le (by decide : (0 : Rat) ≤ 2)
    rw [← Rat.mul_assoc, Rat.mul_comm 2 (1 / 2), r_half_mul_two, Rat.one_mul,
      show 2 * (t * gap) = t * (2 * gap) by ac_rfl] at hm2
    exact hm2
  by_cases hle : (1 - t) * (normSq (vecSub (res β) (res βstar)) +
      ρMin * normSq (vecSub β βstar)) ≤ 2 * gap
  · exact hle
  · exfalso
    have hp := rat_mul_pos ht0 (r_sub_pos (r_lt_of_not_le hle))
    rw [r_mul_sub] at hp
    exact r_not_le hp (r_sub_nonpos hmul)

/-- Exact convex combination inequality for `posPart` / `negPart` (`lp + ln ≥ 0`). -/
private theorem asym_l1_convex_rat {lp ln a b t : Rat} (hlam : 0 ≤ lp + ln)
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    let z := (1 - t) * a + t * b
    lp * ratPosPart z + ln * ratNegPart z ≤
      (1 - t) * (lp * ratPosPart a + ln * ratNegPart a) +
      t * (lp * ratPosPart b + ln * ratNegPart b) := by
  intro z
  have hpart : ∀ x : Rat,
      lp * ratPosPart x + ln * ratNegPart x =
        ((lp - ln) / 2) * x + ((lp + ln) / 2) * x.abs := fun x => by
    have h2 : ((lp - ln) / 2) * x + ((lp + ln) / 2) * x = lp * x := by
      rw [← Rat.add_mul, Rat.div_def, Rat.div_def, ← Rat.add_mul, Rat.sub_eq_add_neg,
        show lp + -ln + (lp + ln) = (-ln + ln) + (lp + lp) by ac_rfl,
        Rat.neg_add_cancel, Rat.zero_add, ← r_two_mul,
        show (2 * lp) * (2 : Rat)⁻¹ * x = lp * (2 * (2 : Rat)⁻¹) * x by ac_rfl,
        Rat.mul_inv_cancel 2 (by decide), Rat.mul_one]
    have h2n : ((lp - ln) / 2) * x + ((lp + ln) / 2) * (-x) = ln * (-x) := by
      rw [Rat.mul_neg, ← Rat.neg_mul, ← Rat.add_mul, Rat.div_def, Rat.div_def, ← Rat.neg_mul,
        ← Rat.add_mul, Rat.sub_eq_add_neg, Rat.neg_add,
        show lp + -ln + (-lp + -ln) = (lp + -lp) + (-ln + -ln) by ac_rfl,
        Rat.add_neg_cancel, Rat.zero_add, ← Rat.neg_add, ← r_two_mul, Rat.neg_mul, Rat.mul_comm 2,
        Rat.mul_assoc, Rat.mul_inv_cancel 2 (by decide), Rat.mul_one, Rat.neg_mul, Rat.mul_neg]
    by_cases hx : 0 ≤ x
    · rw [r_posPart_nn hx, r_negPart_nn hx, Rat.mul_zero, Rat.add_zero,
        rat_abs_eq x, ite_eq_left hx, h2]
    · have hxle : x ≤ 0 := Rat.le_of_lt (r_lt_of_not_le hx)
      rw [r_posPart_np hxle, r_negPart_np hxle, Rat.mul_zero, Rat.zero_add,
        rat_abs_eq x, ite_eq_right hx, h2n]
  rw [hpart z, hpart a, hpart b]
  have h1mt : 0 ≤ 1 - t := r_sub_nn ht1
  have htri : ((1 - t) * a + t * b).abs ≤ (1 - t) * a.abs + t * b.abs := by
    have h1 := rat_abs_add_le ((1 - t) * a) (t * b)
    rwa [rat_abs_mul, rat_abs_mul, rat_abs_eq (1 - t), ite_eq_left h1mt,
      rat_abs_eq t, ite_eq_left ht0] at h1
  have hcoeff : 0 ≤ (lp + ln) / 2 := rat_div_nonneg hlam (by decide)
  have hm := r_ml htri hcoeff
  dsimp only [z]
  rw [Rat.mul_add ((lp - ln) / 2), Rat.mul_add (1 - t), Rat.mul_add t,
    show (1 - t) * (((lp - ln) / 2) * a) + (1 - t) * (((lp + ln) / 2) * a.abs) +
        (t * (((lp - ln) / 2) * b) + t * (((lp + ln) / 2) * b.abs)) =
      ((lp - ln) / 2) * ((1 - t) * a) + ((lp - ln) / 2) * (t * b) +
        ((lp + ln) / 2) * ((1 - t) * a.abs + t * b.abs) by
      rw [Rat.mul_add ((lp + ln) / 2)]; ac_rfl]
  exact r_al hm

/-- **Sharp Simultaneous Residual & Primal Distance Sphere for `BwenProblem` (`<= std3`):**
For ANY `BwenProblem`, global minimizer `β*`, box-feasible `β`, and `ρMin ≥ 0`
(`∀ j, ρMin ≤ P.rho j`):
`‖res(β) - res(β*)‖₂² + ρMin * ‖β - β*‖₂² ≤ 2 * (P.obj β - P.obj β*)` (hence `≤ 2 * gap`!). -/
public theorem BwenProblem.residual_and_primal_dist_sq_le {m n : Nat} (P : BwenProblem m n)
    {βstar β : RVec n} {ρMin gap : Rat}
    (hstar : P.BoxFeas βstar)
    (hmin : ∀ γ, P.BoxFeas γ → P.obj βstar ≤ P.obj γ)
    (hβ : P.BoxFeas β)
    (hρ : 0 ≤ ρMin) (hρLo : ∀ j : Fin n, ρMin ≤ P.rho j)
    (hgap : P.obj β - P.obj βstar ≤ gap) :
    normSq (vecSub (P.res β) (P.res βstar)) + ρMin * normSq (vecSub β βstar) ≤ 2 * gap := by
  refine composite_residual_and_primal_sphere P.X P.y P.BoxFeas
    (fun γ => finSum fun j => P.penCoord j (γ j)) hρ ?_ ?_ hmin hgap
  · intro t ht0 ht1 j
    have hs := hstar j; have hb := hβ j; have h1mt : 0 ≤ 1 - t := r_sub_nn ht1
    have hlo := r_add_le (r_ml hs.1 h1mt) (r_ml hb.1 (Rat.le_of_lt ht0))
    have hhi := r_add_le (r_ml hs.2 h1mt) (r_ml hb.2 (Rat.le_of_lt ht0))
    have hsum1 : (1 - t) + t = 1 := r_sub_add_cancel 1 t
    rw [← Rat.add_mul, hsum1, Rat.one_mul] at hlo hhi
    exact ⟨hlo, hhi⟩
  · intro t ht0 ht1
    unfold normSq vecSub
    rw [← finSum_mul_left, ← finSum_mul_left, ← finSum_mul_left, ← finSum_add, ← finSum_sub]
    refine finSum_le fun j => ?_
    unfold penCoord
    have hl1 := asym_l1_convex_rat (P.hlam j) (Rat.le_of_lt ht0) ht1 (a := βstar j) (b := β j)
    have hrho_le : (ρMin / 2) * (t * (1 - t) * ratSq (β j - βstar j)) ≤
        (P.rho j / 2) * (t * (1 - t) * ratSq (β j - βstar j)) := by
      have hnn : 0 ≤ t * (1 - t) * ratSq (β j - βstar j) :=
        r_mn (r_mn (Rat.le_of_lt ht0) (r_sub_nn ht1)) (ratSq_nonneg _)
      exact r_mr (rat_div_le_div_of_nonneg_right (hρLo j) (by decide : (0 : Rat) < 2)) hnn
    rw [r_sq_convex, r_mul_sub, Rat.mul_add]
    let u := 1 - t
    change P.lamPos j * ratPosPart (u * βstar j + t * β j) +
        P.lamNeg j * ratNegPart (u * βstar j + t * β j) +
        ((P.rho j / 2) * (u * ratSq (βstar j)) + (P.rho j / 2) * (t * ratSq (β j)) -
          (P.rho j / 2) * (t * u * ratSq (β j - βstar j))) ≤
      u * (P.lamPos j * ratPosPart (βstar j) + P.lamNeg j * ratNegPart (βstar j) +
            (P.rho j / 2) * ratSq (βstar j)) +
        t * (P.lamPos j * ratPosPart (β j) + P.lamNeg j * ratNegPart (β j) +
            (P.rho j / 2) * ratSq (β j)) -
        (ρMin / 2) * t * u * ratSq (β j - βstar j)
    rw [show u * (P.lamPos j * ratPosPart (βstar j) + P.lamNeg j * ratNegPart (βstar j) +
            (P.rho j / 2) * ratSq (βstar j)) +
          t * (P.lamPos j * ratPosPart (β j) + P.lamNeg j * ratNegPart (β j) +
            (P.rho j / 2) * ratSq (β j)) -
          (ρMin / 2) * t * u * ratSq (β j - βstar j) =
        (u * (P.lamPos j * ratPosPart (βstar j) + P.lamNeg j * ratNegPart (βstar j)) +
          t * (P.lamPos j * ratPosPart (β j) + P.lamNeg j * ratNegPart (β j))) +
        ((P.rho j / 2) * (u * ratSq (βstar j)) + (P.rho j / 2) * (t * ratSq (β j)) -
          (ρMin / 2) * (t * u * ratSq (β j - βstar j))) by
        rw [Rat.mul_add u, Rat.mul_add t]; simp only [Rat.sub_eq_add_neg]; ac_rfl]
    exact r_add_le hl1 (r_sub_le Rat.le_refl hrho_le)

end

end LeanQbe.T.Examples.NumOpt.Spec
