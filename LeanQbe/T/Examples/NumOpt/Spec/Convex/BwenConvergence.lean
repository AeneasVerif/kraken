/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.NumOpt.Spec.Convex.BwenDuality
public import LeanQbe.T.Examples.NumOpt.Spec.RateGuard
public import LeanQbe.T.Examples.NumOpt.Interval.Float64Rat
import Init.Data.Rat.Lemmas

/-!
# `NumOpt.Spec.BwenConvergence`: Complete Concrete Finite-Precision Convergence Theorems (`<= std3`)

Zero-Mathlib (`Init`/`Rat` only, `<= std3`) formal convergence & finite-precision termination
bounds covering ALL solver tiers and ALL LASSO variants in our unified architecture:

1. **Exact & Approximate Covering-Cycle Path Identity (`normSq_approxCycle_sub_of_nodup`):**
   Exact Euclidean Pythagorean identity for ANY duplicate-free (`Nodup`) sequence of rounded or
   guarded coordinate updates (`ApproxStep`), directly generalizing `CcdCyclePath.lean`.
2. **Virtual-Target Perturbed Covering-Cycle CCD Theorem for `BWEN` (`ρMin > 0`):**
   **Closes the open actual-path `hgain` gap** from `CcdCycleRefinement.lean`! Along ANY literal
   rounded/guarded binary64 duplicate-free covering cycle `steps`, constructs the virtual
   exact-target vector `w j := coordTarget β_before_j j`, derives the exact non-accumulating
   contractive-with-floor recurrence directly on the literal trajectory:
   $$h(\mathrm{final}) \le q_{\mathrm{ccd}}\, h(\beta_0) + E_{\mathrm{cycle}},$$
   and combines with `contractive_floor_le` & `certifiedSafeguarded_contractive_floor` to obtain
   concrete multi-cycle convergence & termination bounds for BOTH pure rounded CCD AND safeguarded
   hybrid `AndersonBCD` + CCD!
3. **Devolder–Glineur–Nesterov $(\delta, L)$-Oracle Monotone Proximal Gradient Theorem:**
   Exact telescoping `O(L R² / (2 K)) + δ` non-accumulating finite-precision convergence bound
   (zero Hoffman constants, zero strong convexity required!), covering non-strongly-convex
   `BWEN` (`ρ = 0`), `ELITIST_L12`, and `GROUP_SGL_L2` (general `X_gᵀ X_g`, no `ScalarGram`!).
4. **Guarded Gauss–Southwell Coordinate Descent Reciprocal Bound for `BWEN` (`ρ = 0`):**
   Explicit coordinate max-gain modulus `a = 1 / (2 n B²)` under box + weighted `ℓ₁` constraints,
   combining with `Guard` and `reciprocal_last_iterate_le` for literal last-iterate termination.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.NumOpt.Spec

/-! ## 0. Private Pure-Kernel `Rat` Micro-Kit -/

private local instance : Std.Associative (α := Rat) (· + ·) := ⟨Rat.add_assoc⟩
private local instance : Std.Commutative (α := Rat) (· + ·) := ⟨Rat.add_comm⟩
private local instance : Std.Associative (α := Rat) (· * ·) := ⟨Rat.mul_assoc⟩
private local instance : Std.Commutative (α := Rat) (· * ·) := ⟨Rat.mul_comm⟩

private theorem r_tr {a b c : Rat} (h1 : a ≤ b) (h2 : b ≤ c) : a ≤ c := Rat.le_trans h1 h2
private theorem r_lt_le {a b c : Rat} (h1 : a < b) (h2 : b ≤ c) : a < c :=
  Rat.not_le.mp fun h => Rat.not_le.mpr h1 (r_tr h2 h)
private theorem r_ne_gt {a b : Rat} (h : b < a) : a ≠ b := Rat.ne_of_gt h
private theorem r_not_le {a b : Rat} (h : a < b) : ¬(b ≤ a) := Rat.not_le.mpr h
private theorem r_lt_of_not_le {a b : Rat} (h : ¬(b ≤ a)) : a < b := Rat.not_le.mp h
private theorem r_mn {a b : Rat} (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ a * b := Rat.mul_nonneg ha hb
private theorem r_an {a b : Rat} (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ a + b := Rat.add_nonneg ha hb
private theorem r_nn {n : Nat} : (0 : Rat) ≤ (n : Rat) := Rat.natCast_nonneg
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
private theorem r_sub_pos {a b : Rat} (h : b < a) : 0 < a - b :=
  Rat.not_le.mp fun hle => Rat.not_le.mpr h (by
    have h1 := r_ar (c := b) hle
    rwa [Rat.zero_add, Rat.sub_eq_add_neg, Rat.add_assoc, Rat.neg_add_cancel, Rat.add_zero] at h1)
private theorem r_le_of_sub_nn {a b : Rat} (h : 0 ≤ a - b) : b ≤ a := by
  have h1 := r_ar (c := b) h
  rwa [Rat.zero_add, Rat.sub_eq_add_neg, Rat.add_assoc, Rat.neg_add_cancel, Rat.add_zero] at h1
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
private theorem r_neg_sub (a b : Rat) : -(a - b) = b - a := by
  rw [Rat.sub_eq_add_neg, Rat.neg_add, Rat.neg_neg, Rat.add_comm, ← Rat.sub_eq_add_neg]
private theorem r_sub_add_cancel (a b : Rat) : a - b + b = a := by
  rw [Rat.sub_eq_add_neg, Rat.add_assoc, Rat.neg_add_cancel, Rat.add_zero]
private theorem r_sub_mul (a b c : Rat) : (a - b) * c = a * c - b * c := by
  rw [Rat.sub_eq_add_neg, Rat.add_mul, Rat.neg_mul, ← Rat.sub_eq_add_neg]
private theorem r_mul_sub (a b c : Rat) : a * (b - c) = a * b - a * c := by
  rw [Rat.sub_eq_add_neg, Rat.mul_add, Rat.mul_neg, ← Rat.sub_eq_add_neg]
private theorem r_two_mul (a : Rat) : 2 * a = a + a := by
  have h2 : (2 : Rat) = 1 + 1 := by
    change ((2 : Nat) : Rat) = ((1 : Nat) : Rat) + ((1 : Nat) : Rat); rw [← Rat.natCast_add]
  rw [h2, Rat.add_mul, Rat.one_mul]
private theorem r_div_mul_cancel {d : Rat} (hd : d ≠ 0) (x : Rat) : x / d * d = x := by
  rw [Rat.div_def, Rat.mul_assoc, Rat.inv_mul_cancel d hd, Rat.mul_one]
private theorem r_mul_div_cancel {d : Rat} (hd : d ≠ 0) (x : Rat) : d * (x / d) = x := by
  rw [Rat.mul_comm, r_div_mul_cancel hd]
private theorem r_mul_div_cancel_right {d : Rat} (hd : d ≠ 0) (x : Rat) : x * d / d = x :=
  Rat.mul_div_cancel hd
private theorem r_half_mul_two : (1 / 2 : Rat) * 2 = 1 :=
  r_div_mul_cancel (by decide : (2 : Rat) ≠ 0) 1
private theorem r_div_two_mul_two (x : Rat) : x / 2 * 2 = x :=
  r_div_mul_cancel (by decide : (2 : Rat) ≠ 0) x
private theorem r_sq_neg (a : Rat) : ratSq (-a) = ratSq a := by
  unfold ratSq; rw [Rat.neg_mul, Rat.mul_neg, Rat.neg_neg]
private theorem r_sq_sub_comm (a b : Rat) : ratSq (a - b) = ratSq (b - a) := by
  rw [← r_neg_sub a b, r_sq_neg]
private theorem r_sq_sub (a b : Rat) : ratSq (a - b) = ratSq a - 2 * a * b + ratSq b := by
  unfold ratSq
  rw [r_sub_mul, r_mul_sub, r_mul_sub, Rat.mul_comm b a]
  simp only [Rat.sub_eq_add_neg, Rat.neg_add, Rat.neg_neg]
  rw [show a * a + -(a * b) + (-(a * b) + b * b) = a * a + (-(a * b) + -(a * b)) + b * b by ac_rfl,
    ← Rat.neg_add, ← r_two_mul (a * b), ← Rat.mul_assoc]
private theorem r_sq_add (a b : Rat) : ratSq (a + b) = ratSq a + 2 * a * b + ratSq b := by
  have h := r_sq_sub a (-b)
  rw [Rat.sub_eq_add_neg, Rat.neg_neg, Rat.mul_neg, r_sq_neg, Rat.sub_eq_add_neg, Rat.neg_neg] at h
  exact h
private theorem r_young_plus {d : Rat} (hd : 0 < d) (r x : Rat) :
    -(1 / (2 * d)) * ratSq r ≤ r * x + (d / 2) * ratSq x := by
  have h2d : 0 < 2 * d := rat_mul_pos (by decide) hd
  have hdiv := rat_div_nonneg (ratSq_nonneg (r + d * x)) h2d
  have halg :
      ratSq (r + d * x) / (2 * d) = (1 / (2 * d)) * ratSq r + r * x + (d / 2) * ratSq x := by
    rw [r_sq_add, Rat.div_def, Rat.add_mul, Rat.add_mul, ← Rat.div_def, ← Rat.div_def,
      ← Rat.div_def]
    have h1 : ratSq r / (2 * d) = (1 / (2 * d)) * ratSq r := by
      rw [Rat.div_def, Rat.div_def, Rat.one_mul, Rat.mul_comm]
    have h2 : 2 * r * (d * x) / (2 * d) = r * x := by
      rw [show 2 * r * (d * x) = (r * x) * (2 * d) by ac_rfl, Rat.mul_div_cancel (r_ne_gt h2d)]
    have h3 : ratSq (d * x) / (2 * d) = (d / 2) * ratSq x := by
      have hm : (d / 2) * ratSq x * (2 * d) = ratSq (d * x) := by
        unfold ratSq
        rw [show d / 2 * (x * x) * (2 * d) = (d / 2 * 2) * (d * x * x) by ac_rfl,
          r_div_two_mul_two]; ac_rfl
      rw [← hm, Rat.mul_div_cancel (r_ne_gt h2d)]
    rw [h1, h2, h3]
  rw [halg, Rat.add_assoc] at hdiv
  have h1 := r_ar (c := -((1 / (2 * d)) * ratSq r)) hdiv
  rw [Rat.zero_add, Rat.add_comm ((1 / (2 * d)) * ratSq r), Rat.add_assoc,
    Rat.add_neg_cancel, Rat.add_zero, ← Rat.neg_mul] at h1
  exact h1
private theorem r_one_sub_div_add {d : Rat} (hd : 1 + d ≠ 0) :
    1 - d / (1 + d) = 1 / (1 + d) := by
  have hm : (1 - d / (1 + d)) * (1 + d) = 1 := by
    rw [r_sub_mul, Rat.one_mul, r_div_mul_cancel hd,
      Rat.sub_eq_add_neg, Rat.add_assoc, Rat.add_neg_cancel, Rat.add_zero]
  exact (Rat.mul_div_cancel (a := 1 - d / (1 + d)) hd).symm.trans (congrArg (· / (1 + d)) hm)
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

/-! ## 1. Actual Rounded/Guarded CCD Cycle Paths & Pythagorean Identity -/

/-- One actual rounded or guarded coordinate update step in a cyclic sweep. -/
public structure ApproxStep (n : Nat) where
  coord : Fin n
  value : Rat
  accepted : Bool

@[expose] public def applyApproxStep {n : Nat} (β : RVec n) (st : ApproxStep n) : RVec n :=
  if st.accepted then setCoord β st.coord st.value else β

@[expose] public def approxCycle {n : Nat} : List (ApproxStep n) → RVec n → RVec n
  | [], β => β
  | st :: rest, β => approxCycle rest (applyApproxStep β st)

/-- Sum of squared actual scalar coordinate displacements along `steps`. -/
@[expose] public def actualStepSq {n : Nat} : List (ApproxStep n) → RVec n → Rat
  | [], _ => 0
  | st :: rest, β =>
    let next := applyApproxStep β st
    ratSq (next st.coord - β st.coord) + actualStepSq rest next

public section

theorem approxCycle_append {n : Nat} (s₁ s₂ : List (ApproxStep n)) (β : RVec n) :
    approxCycle (s₁ ++ s₂) β = approxCycle s₂ (approxCycle s₁ β) := by
  induction s₁ generalizing β with
  | nil => rfl
  | cons st rest ih => exact ih (applyApproxStep β st)

theorem actualStepSq_append {n : Nat} (s₁ s₂ : List (ApproxStep n)) (β : RVec n) :
    actualStepSq (s₁ ++ s₂) β = actualStepSq s₁ β + actualStepSq s₂ (approxCycle s₁ β) := by
  induction s₁ generalizing β with
  | nil => simp only [List.nil_append, actualStepSq, approxCycle, Rat.zero_add]
  | cons st rest ih =>
    simp only [List.cons_append, actualStepSq, approxCycle]
    rw [ih (applyApproxStep β st), Rat.add_assoc]

theorem actualStepSq_nonneg {n : Nat} (steps : List (ApproxStep n)) (β : RVec n) :
    0 ≤ actualStepSq steps β := by
  induction steps generalizing β with
  | nil => unfold actualStepSq; decide
  | cons st rest ih =>
    unfold actualStepSq
    exact r_an (ratSq_nonneg (applyApproxStep β st st.coord - β st.coord))
      (ih (applyApproxStep β st))

theorem approxCycle_apply_of_not_mem {n : Nat} {steps : List (ApproxStep n)}
    {β : RVec n} {j : Fin n} (hj : j ∉ steps.map ApproxStep.coord) :
    approxCycle steps β j = β j := by
  induction steps generalizing β with
  | nil => rfl
  | cons st rest ih =>
    simp only [List.map_cons, List.mem_cons, not_or] at hj
    have hne : j ≠ st.coord := hj.1
    change approxCycle rest (applyApproxStep β st) j = β j
    rw [ih hj.2]
    unfold applyApproxStep; split
    · unfold setCoord; simp [hne]
    · rfl

/-- **Exact Euclidean Pythagorean Identity on ANY Duplicate-Free Approximate/Guarded Cycle:**
`‖approxCycle steps β - β‖₂² = actualStepSq steps β`! -/
public theorem normSq_approxCycle_sub_of_nodup {n : Nat} {steps : List (ApproxStep n)}
    (hnodup : (steps.map ApproxStep.coord).Nodup) (β : RVec n) :
    normSq (vecSub (approxCycle steps β) β) = actualStepSq steps β := by
  induction steps generalizing β with
  | nil =>
    simp only [approxCycle, actualStepSq]
    unfold normSq vecSub ratSq
    rw [finSum_congr (g := fun _ => (0 : Rat)) (fun i => by rw [Rat.sub_self, Rat.mul_zero]),
      finSum_zero]
  | cons st rest ih =>
    simp only [List.map_cons, List.nodup_cons] at hnodup
    let next := applyApproxStep β st
    have hfinalj : approxCycle rest next st.coord = next st.coord :=
      approxCycle_apply_of_not_mem hnodup.1
    have hdecomp : normSq (vecSub (approxCycle rest next) β) =
        ratSq (next st.coord - β st.coord) + normSq (vecSub (approxCycle rest next) next) := by
      unfold normSq vecSub
      have hc : finSum (fun k => ratSq (approxCycle rest next k - β k)) =
          finSum (fun k => ratSq (approxCycle rest next k - next k) +
            if k = st.coord then ratSq (next st.coord - β st.coord) else 0) :=
        finSum_congr fun k => by
          by_cases hk : k = st.coord
          · subst hk
            simp only [hfinalj, ↓reduceIte]
            rw [show ratSq (next st.coord - next st.coord) = 0 by
              unfold ratSq; rw [Rat.sub_self, Rat.mul_zero], Rat.zero_add]
          · have hnk : next k = β k := by
              dsimp only [next]; unfold applyApproxStep; split
              · unfold setCoord; simp [hk]
              · rfl
            simp [hk, hnk, Rat.add_zero]
      rw [hc, finSum_add, finSum_ite_eq, Rat.add_comm]
    change normSq (vecSub (approxCycle rest next) β) =
      ratSq (next st.coord - β st.coord) + actualStepSq rest next
    rw [hdecomp, ih hnodup.2 next]

/-! ## 2. Virtual-Target Perturbed Covering-Cycle CCD Theorem for `BWEN` (`ρMin > 0`) -/

namespace BwenProblem

variable {m n : Nat} (P : BwenProblem m n)

/-- Global coordinatewise correlation Lipschitz constant `L`:
`(corr β j - corr γ j)² ≤ L² · ‖β - γ‖₂²`.
(Holds automatically for `L = √(max_j colSq j · ‖X‖_F²)` or Frobenius bound `‖XᵀX‖_F`.) -/
@[expose] public def CorrelationLipschitz (L : Rat) : Prop :=
  ∀ (β γ : RVec n) (j : Fin n),
    ratSq (P.corr β j - P.corr γ j) ≤ ratSq L * normSq (vecSub β γ)

/-- Exact 1-coordinate subgradient/optimality lower bound at `hat = setCoord β j (coordTarget β j)`:
for EVERY box-feasible `z ∈ [lo j, hi j]`,
`penCoord j z - penCoord j (hat j) ≥ corr hat j * (z - hat j) + (rho j / 2) * (z - hat j)²`! -/
public theorem penCoord_ge_of_coordTarget (β : RVec n) (j : Fin n) {z : Rat}
    (hz : P.lo j ≤ z ∧ z ≤ P.hi j) :
    let t := P.coordTarget β j
    let hat := setCoord β j t
    P.penCoord j z - P.penCoord j t ≥ P.corr hat j * (z - t) + (P.rho j / 2) * ratSq (z - t) := by
  intro t hat
  have hset_eq : setCoord hat j z = setCoord β j z := by
    funext i; dsimp only [hat]; unfold setCoord; by_cases hij : i = j <;> simp [hij]
  have hhatj : hat j = t := by dsimp only [hat]; unfold setCoord; simp
  have hex := P.coord_quadratic_excess β j hz
  have hsub := P.obj_setCoord_sub hat j z
  rw [hset_eq, hhatj] at hsub
  change P.obj (setCoord β j z) - P.obj hat ≥ (P.curv j / 2) * ratSq (z - t) at hex
  unfold curv at hex
  rw [hsub, Rat.div_def (P.colSq j + P.rho j), Rat.add_mul, ← Rat.div_def, ← Rat.div_def,
    Rat.add_mul] at hex
  let d := z - t
  change P.colSq j / 2 * ratSq d - P.corr hat j * d + (P.penCoord j z - P.penCoord j t) ≥
    P.colSq j / 2 * ratSq d + P.rho j / 2 * ratSq d at hex
  have h1 := r_ar (c := -((P.colSq j / 2) * ratSq d) + P.corr hat j * d) hex
  rw [Rat.sub_eq_add_neg ((P.colSq j / 2) * ratSq d),
    show (P.colSq j / 2) * ratSq d + (P.rho j / 2) * ratSq d +
          (-((P.colSq j / 2) * ratSq d) + P.corr hat j * d) =
        ((P.colSq j / 2) * ratSq d + -((P.colSq j / 2) * ratSq d)) +
        (P.corr hat j * d + (P.rho j / 2) * ratSq d) by ac_rfl,
    show (P.colSq j / 2) * ratSq d + -(P.corr hat j * d) +
          (P.penCoord j z - P.penCoord j t) +
          (-((P.colSq j / 2) * ratSq d) + P.corr hat j * d) =
        ((P.colSq j / 2) * ratSq d + -((P.colSq j / 2) * ratSq d)) +
        (P.corr hat j * d + -(P.corr hat j * d)) +
        (P.penCoord j z - P.penCoord j t) by ac_rfl,
    Rat.add_neg_cancel, Rat.add_neg_cancel, Rat.zero_add, Rat.zero_add, Rat.zero_add] at h1
  exact h1

/-- Exact global quadratic expansion of `P.obj γ - P.obj w` around ANY `w`:
`P.obj γ - P.obj w = ½ ‖X(γ - w)‖₂² - ∑_j corr w j * (γ j - w j)
  + ∑_j (penCoord j (γ j) - penCoord j (w j))`. -/
public theorem obj_sub_expansion (γ w : RVec n) :
    P.obj γ - P.obj w =
      (1 / 2) * normSq (vecSub (P.matVec γ) (P.matVec w)) -
      finSum (fun j => P.corr w j * (γ j - w j)) +
      finSum (fun j => P.penCoord j (γ j) - P.penCoord j (w j)) := by
  unfold obj
  have hres : normSq (P.res γ) - normSq (P.res w) =
      normSq (vecSub (P.matVec γ) (P.matVec w)) -
      2 * finSum (fun j => P.corr w j * (γ j - w j)) := by
    have hdiff : ∀ i : Fin m, P.res γ i = P.res w i - (P.matVec γ i - P.matVec w i) := by
      intro i; unfold res vecSub
      simp only [Rat.sub_eq_add_neg, Rat.neg_add, Rat.neg_neg]
      rw [show P.y i + -P.matVec w i + (-P.matVec γ i + P.matVec w i) =
            (P.matVec w i + -P.matVec w i) + (P.y i + -P.matVec γ i) by ac_rfl,
        Rat.add_neg_cancel, Rat.zero_add]
    have hns : normSq (P.res γ) - normSq (P.res w) =
        normSq (vecSub (P.matVec γ) (P.matVec w)) -
        2 * dot (vecSub (P.matVec γ) (P.matVec w)) (P.res w) := by
      unfold normSq dot vecSub
      rw [← finSum_sub]
      have hc : finSum (fun i => ratSq (P.res γ i) - ratSq (P.res w i)) =
          finSum (fun i => ratSq (P.matVec γ i - P.matVec w i) +
            (-2) * ((P.matVec γ i - P.matVec w i) * P.res w i)) :=
        finSum_congr fun i => by
          rw [hdiff i, r_sq_sub]
          let d := P.matVec γ i - P.matVec w i
          change ratSq (P.res w i) - 2 * P.res w i * d + ratSq d - ratSq (P.res w i) =
            ratSq d + (-2) * (d * P.res w i)
          rw [Rat.sub_eq_add_neg, Rat.sub_eq_add_neg, Rat.neg_mul,
            show ratSq (P.res w i) + -(2 * P.res w i * d) + ratSq d + -ratSq (P.res w i) =
              (ratSq (P.res w i) + -ratSq (P.res w i)) +
              (ratSq d + -(2 * (d * P.res w i))) by
              rw [show 2 * P.res w i * d = 2 * (d * P.res w i) by ac_rfl]; ac_rfl,
            Rat.add_neg_cancel, Rat.zero_add]
      rw [hc, finSum_add, finSum_mul_left, Rat.neg_mul, ← Rat.sub_eq_add_neg]
    have hdot : dot (vecSub (P.matVec γ) (P.matVec w)) (P.res w) =
        finSum (fun j => P.corr w j * (γ j - w j)) := by
      have hsub_mv : vecSub (P.matVec γ) (P.matVec w) = P.matVec (vecSub γ w) := by
        funext i; unfold vecSub matVec; rw [← finSum_sub]
        exact finSum_congr fun j => (r_mul_sub _ _ _).symm
      rw [hsub_mv, P.dot_matVec]
      exact finSum_congr fun j => by unfold vecSub corr xtVec; exact Rat.mul_comm _ _
    rw [hns, hdot]
  rw [finSum_sub,
    show (1 / 2) * normSq (P.res γ) + finSum (fun j => P.penCoord j (γ j)) -
        ((1 / 2) * normSq (P.res w) + finSum (fun j => P.penCoord j (w j))) =
      (1 / 2) * (normSq (P.res γ) - normSq (P.res w)) +
        (finSum (fun j => P.penCoord j (γ j)) - finSum (fun j => P.penCoord j (w j))) by
      rw [r_mul_sub]; simp only [Rat.sub_eq_add_neg, Rat.neg_add]; ac_rfl,
    hres, r_mul_sub,
    show (1 / 2) * (2 * finSum (fun j => P.corr w j * (γ j - w j))) =
      ((1 / 2) * 2) * finSum (fun j => P.corr w j * (γ j - w j)) by ac_rfl,
    r_half_mul_two, Rat.one_mul]

/-- **Virtual-Target Suboptimality Bound (`<= std3`):**
If `w` is a virtual vector where each coordinate `w j = coordTarget (before j) j` for some state
`before j`, and `ρMin > 0` bounds `∀ j, ρMin ≤ P.rho j`, then for EVERY box-feasible `β*`:
$$P.\mathrm{obj}\;w - P.\mathrm{obj}\;\beta^* \le \frac{1}{2\rho_{\min}}
  \sum_j \big(P.\mathrm{corr}(\mathrm{setCoord}(\mathrm{before}\;j)\;j\;(w\;j))\;j
    - P.\mathrm{corr}\;w\;j\big)^2!$$ -/
public theorem virtual_target_gap_le {ρMin : Rat} (hρ : 0 < ρMin)
    (hρLe : ∀ j, ρMin ≤ P.rho j)
    (before : Fin n → RVec n) {βstar : RVec n} (hstar : P.BoxFeas βstar) :
    let w : RVec n := fun j => P.coordTarget (before j) j
    let hat : Fin n → RVec n := fun j => setCoord (before j) j (w j)
    P.obj w - P.obj βstar ≤
      (1 / (2 * ρMin)) * finSum (fun j => ratSq (P.corr (hat j) j - P.corr w j)) := by
  intro w hat
  have hexp := P.obj_sub_expansion βstar w
  have hmat_nn : 0 ≤ (1 / 2) * normSq (vecSub (P.matVec βstar) (P.matVec w)) :=
    r_mn (rat_div_nonneg (by decide) (by decide)) (normSq_nonneg _)
  have hsum_ge :
      finSum (fun j => P.penCoord j (βstar j) - P.penCoord j (w j) - P.corr w j * (βstar j - w j)) ≥
      -(1 / (2 * ρMin)) * finSum (fun j => ratSq (P.corr (hat j) j - P.corr w j)) := by
    have hmul : -(1 / (2 * ρMin)) * finSum (fun j => ratSq (P.corr (hat j) j - P.corr w j)) =
        finSum (fun j => -(1 / (2 * ρMin)) * ratSq (P.corr (hat j) j - P.corr w j)) :=
      (finSum_mul_left _ _).symm
    rw [hmul]
    refine finSum_le fun j => ?_
    have hpen := P.penCoord_ge_of_coordTarget (before j) j (hstar j)
    have hρj : (ρMin / 2) * ratSq (βstar j - w j) ≤ (P.rho j / 2) * ratSq (βstar j - w j) :=
      r_mr (rat_div_le_div_of_nonneg_right (hρLe j) (by decide : (0 : Rat) < 2)) (ratSq_nonneg _)
    have hyoung := r_young_plus hρ (P.corr (hat j) j - P.corr w j) (βstar j - w j)
    have h1 := r_sub_le (r_tr (r_al hρj) hpen) (Rat.le_refl (a := P.corr w j * (βstar j - w j)))
    rw [show P.corr (hat j) j * (βstar j - w j) + (ρMin / 2) * ratSq (βstar j - w j) -
        P.corr w j * (βstar j - w j) =
      (P.corr (hat j) j - P.corr w j) * (βstar j - w j) + (ρMin / 2) * ratSq (βstar j - w j) by
      rw [r_sub_mul]; simp only [Rat.sub_eq_add_neg]; ac_rfl] at h1
    exact r_tr hyoung h1
  have hsub_eq : finSum (fun j => P.penCoord j (βstar j) - P.penCoord j (w j)) -
      finSum (fun j => P.corr w j * (βstar j - w j)) =
      finSum (fun j => P.penCoord j (βstar j) - P.penCoord j (w j) -
        P.corr w j * (βstar j - w j)) := (finSum_sub _ _).symm
  have hge_obj : -(1 / (2 * ρMin)) * finSum (fun j => ratSq (P.corr (hat j) j - P.corr w j)) ≤
      P.obj βstar - P.obj w := by
    rw [hexp,
      show (1 / 2) * normSq (vecSub (P.matVec βstar) (P.matVec w)) -
          finSum (fun j => P.corr w j * (βstar j - w j)) +
          finSum (fun j => P.penCoord j (βstar j) - P.penCoord j (w j)) =
        (1 / 2) * normSq (vecSub (P.matVec βstar) (P.matVec w)) +
          (finSum (fun j => P.penCoord j (βstar j) - P.penCoord j (w j)) -
            finSum (fun j => P.corr w j * (βstar j - w j))) by
        simp only [Rat.sub_eq_add_neg]; ac_rfl,
      hsub_eq]
    exact r_tr hsum_ge (r_le_add_l hmat_nn)
  have hneg := Rat.neg_le_neg hge_obj
  rwa [r_neg_sub, Rat.neg_mul, Rat.neg_neg] at hneg

/-- Helper: given `st ∈ steps` with `(steps.map coord).Nodup`, split `steps = pre ++ st :: suf`
so we can extract the exact pre-step state `before = approxCycle pre β0` and bound
`normSq (vecSub final hat) ≤ (final j - w j)² + actualStepSq steps β0`! -/
theorem normSq_final_sub_hat_le {steps : List (ApproxStep n)}
    (hnodup : (steps.map ApproxStep.coord).Nodup)
    (β0 : RVec n) {pre suf : List (ApproxStep n)} {st : ApproxStep n}
    (hsplit : steps = pre ++ st :: suf) (t : Rat) :
    let final := approxCycle steps β0
    let before := approxCycle pre β0
    let hat := setCoord before st.coord t
    normSq (vecSub final hat) ≤
      ratSq (final st.coord - t) + actualStepSq steps β0 := by
  intro final before hat
  let after := applyApproxStep before st
  have htail_nodup : ((st :: suf).map ApproxStep.coord).Nodup := by
    rw [hsplit, List.map_append] at hnodup
    exact (List.nodup_append.mp hnodup).2.1
  simp only [List.map_cons, List.nodup_cons] at htail_nodup
  have hfinal_eq : final = approxCycle suf after := by
    dsimp only [final, before, after]
    rw [hsplit, approxCycle_append]; rfl
  have hfinalj : final st.coord = after st.coord := by
    rw [hfinal_eq]; exact approxCycle_apply_of_not_mem htail_nodup.1
  have hdecomp : normSq (vecSub final hat) =
      ratSq (final st.coord - t) + normSq (vecSub final after) := by
    unfold normSq vecSub
    have hc : finSum (fun k => ratSq (final k - hat k)) =
        finSum (fun k => ratSq (final k - after k) +
          if k = st.coord then ratSq (final st.coord - t) else 0) :=
      finSum_congr fun k => by
        by_cases hk : k = st.coord
        · subst hk
          have hhk : hat st.coord = t := by dsimp only [hat]; unfold setCoord; simp
          rw [hhk, hfinalj, show ratSq (after st.coord - after st.coord) = 0 by
            unfold ratSq; rw [Rat.sub_self, Rat.mul_zero], ite_eq_left rfl, Rat.zero_add]
        · have hhk : hat k = before k := by dsimp only [hat]; unfold setCoord; simp [hk]
          have hak : after k = before k := by
            dsimp only [after]; unfold applyApproxStep; split
            · unfold setCoord; simp [hk]
            · rfl
          simp [hk, hhk, hak, Rat.add_zero]
    rw [hc, finSum_add, finSum_ite_eq, Rat.add_comm]
  rw [hdecomp, hfinal_eq, normSq_approxCycle_sub_of_nodup htail_nodup.2 after]
  have hsuf_le : actualStepSq suf after ≤ actualStepSq steps β0 := by
    rw [hsplit, actualStepSq_append]
    have hpre_nn := actualStepSq_nonneg pre β0
    change actualStepSq suf after ≤ actualStepSq pre β0 +
      (ratSq (after st.coord - before st.coord) + actualStepSq suf after)
    rw [← Rat.add_assoc]
    exact r_le_add_l (r_an hpre_nn (ratSq_nonneg _))
  exact r_al hsuf_le

private theorem corr_hat_sub_w_sq_le {L : Rat} (hLip : P.CorrelationLipschitz L)
    {steps : List (ApproxStep n)} (hnodup : (steps.map ApproxStep.coord).Nodup)
    (β0 : RVec n) (before : Fin n → RVec n)
    (hbefore : ∀ j : Fin n, ∃ pre suf st, steps = pre ++ st :: suf ∧ st.coord = j ∧
      before j = approxCycle pre β0) (j : Fin n) :
    let final := approxCycle steps β0
    let w : RVec n := fun k => P.coordTarget (before k) k
    let hat : Fin n → RVec n := fun k => setCoord (before k) k (w k)
    let Δ2 := normSq (vecSub final w)
    ratSq (P.corr (hat j) j - P.corr w j) ≤
      ratSq L * (4 * Δ2 + 2 * actualStepSq steps β0) := by
  intro final w hat Δ2
  rcases hbefore j with ⟨pre, suf, st, hsplit, hstj, hbj⟩
  have h1 := hLip (hat j) w j
  have htri : normSq (vecSub (hat j) w) ≤ 2 * normSq (vecSub final (hat j)) + 2 * Δ2 := by
    dsimp only [Δ2]; unfold normSq vecSub
    rw [← finSum_mul_left, ← finSum_mul_left, ← finSum_add]
    refine finSum_le fun k => ?_
    have hsq := rat_sq_add_le_two_mul (hat j k - final k) (final k - w k)
    have heq1 : hat j k - final k + (final k - w k) = hat j k - w k := by
      simp only [Rat.sub_eq_add_neg]
      rw [show hat j k + -final k + (final k + -w k) =
            (-final k + final k) + (hat j k + -w k) by ac_rfl,
        Rat.neg_add_cancel, Rat.zero_add]
    rw [heq1, r_sq_sub_comm (hat j k) (final k)] at hsq; exact hsq
  have hfh : normSq (vecSub final (hat j)) ≤ ratSq (final j - w j) + actualStepSq steps β0 := by
    have hraw := normSq_final_sub_hat_le hnodup β0 hsplit (w j)
    dsimp only at hraw; rw [hstj] at hraw
    have hhat_eq : hat j = setCoord (approxCycle pre β0) j (w j) := by
      dsimp only [hat]; rw [hbj]
    rw [hhat_eq]; exact hraw
  have hsingle : ratSq (final j - w j) ≤ Δ2 :=
    finSum_le_of_nonneg_single (fun k => ratSq_nonneg (final k - w k)) j
  have hns_bd : normSq (vecSub (hat j) w) ≤ 4 * Δ2 + 2 * actualStepSq steps β0 := by
    have h2fh := r_ml (r_tr hfh (r_ar hsingle)) (by decide : (0 : Rat) ≤ 2)
    rw [Rat.mul_add] at h2fh
    have hsum := r_tr htri (r_ar h2fh)
    rwa [show 2 * Δ2 + 2 * actualStepSq steps β0 + 2 * Δ2 =
        4 * Δ2 + 2 * actualStepSq steps β0 by
      rw [show 2 * Δ2 + 2 * actualStepSq steps β0 + 2 * Δ2 =
          (2 + 2) * Δ2 + 2 * actualStepSq steps β0 by rw [Rat.add_mul]; ac_rfl,
        show (2 : Rat) + 2 = 4 by
          change ((2 : Nat) : Rat) + ((2 : Nat) : Rat) = ((4 : Nat) : Rat)
          rw [← Rat.natCast_add]]] at hsum
  exact r_tr h1 (r_ml hns_bd (ratSq_nonneg L))

/-- **Generalized Virtual-Target Perturbed Covering-Cycle CCD Contraction (`<= std3`):**
Generalizes `perturbed_ccd_cycle_contraction` to any positive uniform coordinate curvature lower
bound `cMin > 0` (`∀ j, cMin ≤ P.curv j`, typically `R.ρMin ≤ R.cMin`), giving the tighter
contraction ratio `c = 4 n L² / (ρMin * cMin)` and `q = c / (1 + c)`. -/
public theorem perturbed_ccd_cycle_contraction_curv
    {ρMin cMin L E_w E_path : Rat} (hρ : 0 < ρMin) (hcMin : 0 < cMin) (hρLe : ∀ j, ρMin ≤ P.rho j)
    (hLip : P.CorrelationLipschitz L)
    {steps : List (ApproxStep n)} (hnodup : (steps.map ApproxStep.coord).Nodup)
    (_hcover : ∀ j : Fin n, ∃ pre suf st, steps = pre ++ st :: suf ∧ st.coord = j)
    {β0 βstar : RVec n} (hstar : P.BoxFeas βstar)
    (before : Fin n → RVec n)
    (hbefore : ∀ j : Fin n, ∃ pre suf st, steps = pre ++ st :: suf ∧ st.coord = j ∧
      before j = approxCycle pre β0)
    (hEw : P.obj (approxCycle steps β0) - P.obj (fun j => P.coordTarget (before j) j) ≤ E_w)
    (hPath : actualStepSq steps β0 ≤
      (4 / cMin) * (P.obj β0 - P.obj (approxCycle steps β0)) + E_path) :
    let final := approxCycle steps β0
    let w : RVec n := fun j => P.coordTarget (before j) j
    let Δ2 := normSq (vecSub final w)
    let c := (4 * (n : Rat) * ratSq L) / (ρMin * cMin)
    let q := c / (1 + c)
    let E_cyc := (E_w + ((n : Rat) * ratSq L / ρMin) * (E_path + 4 * Δ2)) / (1 + c)
    P.obj final - P.obj βstar ≤ q * (P.obj β0 - P.obj βstar) + E_cyc := by
  intro final w Δ2 c q E_cyc
  let hat : Fin n → RVec n := fun j => setCoord (before j) j (w j)
  have hvg := P.virtual_target_gap_le hρ hρLe before hstar
  have hcorr_bd : ∀ j : Fin n,
      ratSq (P.corr (hat j) j - P.corr w j) ≤
        ratSq L * (4 * Δ2 + 2 * actualStepSq steps β0) :=
    fun j => P.corr_hat_sub_w_sq_le hLip hnodup β0 before hbefore j
  have hsum_bd : finSum (fun j => ratSq (P.corr (hat j) j - P.corr w j)) ≤
      (n : Rat) * (ratSq L * (4 * Δ2 + 2 * actualStepSq steps β0)) := by
    rw [← finSum_const (n := n)]; exact finSum_le hcorr_bd
  have h2ρ : 0 < 2 * ρMin := rat_mul_pos (by decide) hρ
  have hinv_nn : 0 ≤ 1 / (2 * ρMin) := rat_div_nonneg (by decide) h2ρ
  have hvg2 : P.obj w - P.obj βstar ≤
      ((n : Rat) * ratSq L / ρMin) * (actualStepSq steps β0 + 2 * Δ2) := by
    have hm := r_ml hsum_bd hinv_nn
    have halg : (1 / (2 * ρMin)) * ((n : Rat) * (ratSq L * (4 * Δ2 + 2 * actualStepSq steps β0))) =
        ((n : Rat) * ratSq L / ρMin) * (actualStepSq steps β0 + 2 * Δ2) := by
      have hmul2 : (1 / (2 * ρMin)) * ((n : Rat) *
          (ratSq L * (4 * Δ2 + 2 * actualStepSq steps β0))) * (2 * ρMin) =
          ((n : Rat) * ratSq L / ρMin) * (actualStepSq steps β0 + 2 * Δ2) * (2 * ρMin) := by
        rw [show (1 / (2 * ρMin)) * ((n : Rat) *
              (ratSq L * (4 * Δ2 + 2 * actualStepSq steps β0))) * (2 * ρMin) =
            ((1 / (2 * ρMin)) * (2 * ρMin)) *
              ((n : Rat) * ratSq L * (4 * Δ2 + 2 * actualStepSq steps β0)) by ac_rfl,
          r_div_mul_cancel (r_ne_gt h2ρ), Rat.one_mul,
          show ((n : Rat) * ratSq L / ρMin) * (actualStepSq steps β0 + 2 * Δ2) * (2 * ρMin) =
            ((n : Rat) * ratSq L / ρMin * ρMin) * (2 * (actualStepSq steps β0 + 2 * Δ2)) by ac_rfl,
          r_div_mul_cancel (r_ne_gt hρ), Rat.mul_add 2,
          show 2 * (2 * Δ2) = 4 * Δ2 by
            rw [← Rat.mul_assoc, show (2 : Rat) * 2 = 4 by
              change ((2 : Nat) : Rat) * ((2 : Nat) : Rat) = ((4 : Nat) : Rat)
              rw [← Rat.natCast_mul]]]
        ac_rfl
      rw [← Rat.mul_div_cancel (a := (1 / (2 * ρMin)) * ((n : Rat) *
            (ratSq L * (4 * Δ2 + 2 * actualStepSq steps β0)))) (r_ne_gt h2ρ),
        hmul2, Rat.mul_div_cancel (r_ne_gt h2ρ)]
    rw [halg] at hm; exact r_tr hvg hm
  have hcoef_nn : 0 ≤ (n : Rat) * ratSq L / ρMin :=
    rat_div_nonneg (r_mn r_nn (ratSq_nonneg L)) hρ
  have hpath_mul : ((n : Rat) * ratSq L / ρMin) * (actualStepSq steps β0 + 2 * Δ2) ≤
      ((n : Rat) * ratSq L / ρMin) *
        ((4 / cMin) * (P.obj β0 - P.obj final) + (E_path + 4 * Δ2)) := by
    have hΔ2 : 2 * Δ2 ≤ 4 * Δ2 := by
      have h24 : (2 : Rat) ≤ 4 := by decide
      exact r_mr h24 (normSq_nonneg _)
    have hsum := r_add_le hPath hΔ2
    rw [Rat.add_assoc] at hsum
    exact r_ml hsum hcoef_nn
  have h_raw : P.obj final - P.obj βstar ≤
      c * ((P.obj β0 - P.obj βstar) - (P.obj final - P.obj βstar)) +
      (E_w + ((n : Rat) * ratSq L / ρMin) * (E_path + 4 * Δ2)) := by
    have hce : ((n : Rat) * ratSq L / ρMin) * (4 / cMin) = c := by
      dsimp only [c]
      have hne := r_ne_gt (rat_mul_pos hρ hcMin)
      have hm : ((n : Rat) * ratSq L / ρMin) * (4 / cMin) * (ρMin * cMin) =
          4 * (n : Rat) * ratSq L := by
        rw [show ((n : Rat) * ratSq L / ρMin) * (4 / cMin) * (ρMin * cMin) =
            ((n : Rat) * ratSq L / ρMin * ρMin) * (4 / cMin * cMin) by ac_rfl,
          r_div_mul_cancel (r_ne_gt hρ), r_div_mul_cancel (r_ne_gt hcMin)]; ac_rfl
      rw [← hm, Rat.mul_div_cancel hne]
    have hdist : ((n : Rat) * ratSq L / ρMin) *
        ((4 / cMin) * (P.obj β0 - P.obj final) + (E_path + 4 * Δ2)) =
        c * ((P.obj β0 - P.obj βstar) - (P.obj final - P.obj βstar)) +
        ((n : Rat) * ratSq L / ρMin) * (E_path + 4 * Δ2) := by
      rw [Rat.mul_add, ← Rat.mul_assoc, hce,
        show (P.obj β0 - P.obj βstar) - (P.obj final - P.obj βstar) = P.obj β0 - P.obj final by
          simp only [Rat.sub_eq_add_neg, Rat.neg_add, Rat.neg_neg]
          rw [show P.obj β0 + -P.obj βstar + (-P.obj final + P.obj βstar) =
              (P.obj βstar + -P.obj βstar) + (P.obj β0 + -P.obj final) by ac_rfl,
            Rat.add_neg_cancel, Rat.zero_add]]
    rw [hdist] at hpath_mul
    have hcomb := r_add_le hEw (r_tr hvg2 hpath_mul)
    rw [show (P.obj final - P.obj w) + (P.obj w - P.obj βstar) = P.obj final - P.obj βstar by
      simp only [Rat.sub_eq_add_neg]
      rw [show P.obj final + -P.obj w + (P.obj w + -P.obj βstar) =
          (-P.obj w + P.obj w) + (P.obj final + -P.obj βstar) by ac_rfl,
        Rat.neg_add_cancel, Rat.zero_add]] at hcomb
    rwa [show E_w + (c * ((P.obj β0 - P.obj βstar) - (P.obj final - P.obj βstar)) +
        ((n : Rat) * ratSq L / ρMin) * (E_path + 4 * Δ2)) =
      c * ((P.obj β0 - P.obj βstar) - (P.obj final - P.obj βstar)) +
        (E_w + ((n : Rat) * ratSq L / ρMin) * (E_path + 4 * Δ2)) by ac_rfl] at hcomb
  have hc_nn : 0 ≤ c := rat_div_nonneg
    (r_mn (r_mn (by decide) r_nn) (ratSq_nonneg L)) (rat_mul_pos hρ hcMin)
  have h1c : 0 < 1 + c := r_lt_le (by decide : (0 : Rat) < 1) (r_le_add_r hc_nn)
  have hrearr : (1 + c) * (P.obj final - P.obj βstar) ≤
      c * (P.obj β0 - P.obj βstar) + (E_w + ((n : Rat) * ratSq L / ρMin) * (E_path + 4 * Δ2)) := by
    rw [r_mul_sub] at h_raw
    have h1 := r_ar (c := c * (P.obj final - P.obj βstar)) h_raw
    rw [show P.obj final - P.obj βstar + c * (P.obj final - P.obj βstar) =
          (1 + c) * (P.obj final - P.obj βstar) by rw [Rat.add_mul, Rat.one_mul],
      show c * (P.obj β0 - P.obj βstar) - c * (P.obj final - P.obj βstar) +
            (E_w + ((n : Rat) * ratSq L / ρMin) * (E_path + 4 * Δ2)) +
            c * (P.obj final - P.obj βstar) =
          (c * (P.obj final - P.obj βstar) + -(c * (P.obj final - P.obj βstar))) +
          (c * (P.obj β0 - P.obj βstar) +
            (E_w + ((n : Rat) * ratSq L / ρMin) * (E_path + 4 * Δ2))) by
        simp only [Rat.sub_eq_add_neg]; ac_rfl,
      Rat.add_neg_cancel, Rat.zero_add] at h1
    exact h1
  have hdiv := rat_div_le_div_of_nonneg_right hrearr h1c
  have hl : (1 + c) * (P.obj final - P.obj βstar) / (1 + c) = P.obj final - P.obj βstar := by
    rw [Rat.mul_comm, Rat.mul_div_cancel (r_ne_gt h1c)]
  have hr : (c * (P.obj β0 - P.obj βstar) +
      (E_w + ((n : Rat) * ratSq L / ρMin) * (E_path + 4 * Δ2))) / (1 + c) =
      q * (P.obj β0 - P.obj βstar) + E_cyc := by
    dsimp only [q, E_cyc]
    rw [Rat.div_def, Rat.add_mul, Rat.div_def c, Rat.div_def (E_w + _),
      show c * (P.obj β0 - P.obj βstar) * (1 + c)⁻¹ = c * (1 + c)⁻¹ * (P.obj β0 - P.obj βstar) by
        ac_rfl]
  rw [hl, hr] at hdiv; exact hdiv

/-- **MAIN THEOREM 1 — Virtual-Target Perturbed Covering-Cycle CCD Contraction (`<= std3`):**
Directly closes the open actual-path `hgain` gap on ANY literal rounded/guarded binary64
duplicate-free covering cycle `steps` for `BWEN` with `ρMin > 0`! -/
public theorem perturbed_ccd_cycle_contraction
    {ρMin L E_w E_path : Rat} (hρ : 0 < ρMin) (hρLe : ∀ j, ρMin ≤ P.rho j)
    (hLip : P.CorrelationLipschitz L)
    {steps : List (ApproxStep n)} (hnodup : (steps.map ApproxStep.coord).Nodup)
    (hcover : ∀ j : Fin n, ∃ pre suf st, steps = pre ++ st :: suf ∧ st.coord = j)
    {β0 βstar : RVec n} (hstar : P.BoxFeas βstar)
    (before : Fin n → RVec n)
    (hbefore : ∀ j : Fin n, ∃ pre suf st, steps = pre ++ st :: suf ∧ st.coord = j ∧
      before j = approxCycle pre β0)
    (hEw : P.obj (approxCycle steps β0) - P.obj (fun j => P.coordTarget (before j) j) ≤ E_w)
    (hPath : actualStepSq steps β0 ≤
      (4 / ρMin) * (P.obj β0 - P.obj (approxCycle steps β0)) + E_path) :
    let final := approxCycle steps β0
    let w : RVec n := fun j => P.coordTarget (before j) j
    let Δ2 := normSq (vecSub final w)
    let c := (4 * (n : Rat) * ratSq L) / ratSq ρMin
    let q := c / (1 + c)
    let E_cyc := (E_w + ((n : Rat) * ratSq L / ρMin) * (E_path + 4 * Δ2)) / (1 + c)
    P.obj final - P.obj βstar ≤ q * (P.obj β0 - P.obj βstar) + E_cyc :=
  P.perturbed_ccd_cycle_contraction_curv hρ hρ hρLe hLip hnodup hcover hstar before hbefore hEw
    hPath

/-- **Generalized Path Descent Lemma (`<= std3`, valid at box boundaries, `0`-kink, and `ρ = 0`):**
Discharges `hPath` for BOTH `perturbed_ccd_cycle_contraction` (`cMin = ρMin`) AND
`perturbed_ccd_cycle_reciprocal` (`ρ = 0, cMin > 0`), allowing arbitrary nonnegative per-step
objective slack `E_step` (e.g., `(c_max / 2) * eT² + G_1 * eT`). -/
public theorem actualStepSq_le_of_step_slack {cMin eT E_step : Rat}
    (hcMin : 0 < cMin) (hcurvLe : ∀ j, cMin ≤ P.curv j)
    (hEstep : 0 ≤ E_step)
    (steps : List (ApproxStep n)) (β0 : RVec n)
    (hβ0 : P.BoxFeas β0)
    (hstepBox : ∀ st ∈ steps, st.accepted = true →
      P.lo st.coord ≤ st.value ∧ st.value ≤ P.hi st.coord)
    (hstepErr : ∀ pre st suf, steps = pre ++ st :: suf → st.accepted = true →
      (st.value - P.coordTarget (approxCycle pre β0) st.coord).abs ≤ eT)
    (hstepObj : ∀ pre st suf, steps = pre ++ st :: suf → st.accepted = true →
      P.obj (setCoord (approxCycle pre β0) st.coord st.value) -
      P.obj (setCoord (approxCycle pre β0) st.coord (P.coordTarget (approxCycle pre β0) st.coord)) ≤
        E_step) :
    actualStepSq steps β0 ≤
      (4 / cMin) * (P.obj β0 - P.obj (approxCycle steps β0)) +
      (steps.length : Rat) * ((4 / cMin) * E_step + 2 * ratSq eT) := by
  induction steps generalizing β0 with
  | nil =>
    simp only [actualStepSq, approxCycle, List.length_nil]
    change (0 : Rat) ≤ (4 / cMin) * (P.obj β0 - P.obj β0) +
      (0 : Rat) * ((4 / cMin) * E_step + 2 * ratSq eT)
    rw [Rat.sub_self, Rat.mul_zero, Rat.zero_mul, Rat.add_zero]; exact Rat.le_refl
  | cons st rest ih =>
    simp only [actualStepSq, approxCycle, List.length_cons]
    let next := applyApproxStep β0 st
    have hnextBox : P.BoxFeas next := by
      dsimp only [next]; unfold applyApproxStep; split
      · rename_i ha
        exact P.setCoord_boxFeas hβ0 st.coord (hstepBox st List.mem_cons_self ha)
      · exact hβ0
    have hih := ih next hnextBox
      (fun s hs ha => hstepBox s (List.mem_cons_of_mem st hs) ha)
      (fun pre s suf hsp ha => by
        have h := hstepErr (st :: pre) s suf (by rw [List.cons_append, hsp]) ha
        simpa [approxCycle, next] using h)
      (fun pre s suf hsp ha => by
        have h := hstepObj (st :: pre) s suf (by rw [List.cons_append, hsp]) ha
        simpa [approxCycle, next] using h)
    have hfirst : ratSq (next st.coord - β0 st.coord) ≤
        (4 / cMin) * (P.obj β0 - P.obj next) + ((4 / cMin) * E_step + 2 * ratSq eT) := by
      dsimp only [next]; unfold applyApproxStep
      by_cases ha : st.accepted = true
      · simp only [ha, ↓reduceIte]
        have hval_eq : setCoord β0 st.coord st.value st.coord = st.value := by
          unfold setCoord; simp
        rw [hval_eq]
        let t := P.coordTarget β0 st.coord
        have herr : (st.value - t).abs ≤ eT := by
          have := hstepErr [] st rest rfl ha
          simpa [approxCycle, t] using this
        have herrSq : ratSq (st.value - t) ≤ ratSq eT := by
          have hnn : 0 ≤ eT := r_tr (rat_abs_nonneg _) herr
          have habs : (st.value - t).abs ≤ eT.abs := by
            rw [rat_abs_eq eT, ite_eq_left hnn]; exact herr
          exact rat_sq_le_sq_of_abs_le habs
        have htri :
            ratSq (st.value - β0 st.coord) ≤ 2 * ratSq (t - β0 st.coord) + 2 * ratSq eT := by
          have h1 := rat_sq_add_le_two_mul (st.value - t) (t - β0 st.coord)
          have heq : st.value - t + (t - β0 st.coord) = st.value - β0 st.coord := by
            simp only [Rat.sub_eq_add_neg]
            rw [show st.value + -t + (t + -β0 st.coord) =
                (-t + t) + (st.value + -β0 st.coord) by ac_rfl,
              Rat.neg_add_cancel, Rat.zero_add]
          rw [heq] at h1
          have h2 := r_ml herrSq (by decide : (0 : Rat) ≤ 2)
          exact r_tr h1 (by rw [Rat.add_comm]; exact r_al h2)
        have hgain := P.coordGain_ge_half_quad hβ0 st.coord
        have hgain_c : (cMin / 2) * ratSq (t - β0 st.coord) ≤ P.coordGain β0 st.coord := by
          have hm := r_mr
            (rat_div_le_div_of_nonneg_right (hcurvLe st.coord) (by decide : (0 : Rat) < 2))
            (ratSq_nonneg (t - β0 st.coord))
          exact r_tr hm hgain
        have hobj_err : P.obj (setCoord β0 st.coord st.value) - P.obj (setCoord β0 st.coord t) ≤
            E_step := by
          have := hstepObj [] st rest rfl ha
          simpa [approxCycle, t] using this
        have hdrop : (cMin / 2) * ratSq (t - β0 st.coord) ≤
            (P.obj β0 - P.obj (setCoord β0 st.coord st.value)) + E_step := by
          unfold coordGain at hgain_c
          have hdiff_le : P.obj β0 - P.obj (setCoord β0 st.coord t) ≤
              P.obj β0 - P.obj (setCoord β0 st.coord st.value) + E_step := by
            have h1 := r_ar (c := P.obj β0 - P.obj (setCoord β0 st.coord st.value)) hobj_err
            rw [show P.obj (setCoord β0 st.coord st.value) - P.obj (setCoord β0 st.coord t) +
                  (P.obj β0 - P.obj (setCoord β0 st.coord st.value)) =
                P.obj β0 - P.obj (setCoord β0 st.coord t) by
              simp only [Rat.sub_eq_add_neg]
              rw [show P.obj (setCoord β0 st.coord st.value) + -P.obj (setCoord β0 st.coord t) +
                    (P.obj β0 + -P.obj (setCoord β0 st.coord st.value)) =
                  (P.obj (setCoord β0 st.coord st.value) + -P.obj (setCoord β0 st.coord st.value)) +
                    (P.obj β0 + -P.obj (setCoord β0 st.coord t)) by ac_rfl,
                Rat.add_neg_cancel, Rat.zero_add]] at h1
            rwa [Rat.add_comm] at h1
          exact r_tr hgain_c hdiff_le
        have hmul := r_ml hdrop (rat_div_nonneg (by decide : (0 : Rat) ≤ 4) hcMin)
        have hl : (4 / cMin) * ((cMin / 2) * ratSq (t - β0 st.coord)) =
            2 * ratSq (t - β0 st.coord) := by
          have h42 : (4 : Rat) / 2 = 2 := by
            have hm : (2 : Rat) * 2 = 4 := by
              change ((2 : Nat) : Rat) * ((2 : Nat) : Rat) = ((4 : Nat) : Rat)
              rw [← Rat.natCast_mul]
            rw [← hm, Rat.mul_div_cancel (by decide : (2 : Rat) ≠ 0)]
          rw [show (4 / cMin) * ((cMin / 2) * ratSq (t - β0 st.coord)) =
              ((4 / cMin * cMin) / 2) * ratSq (t - β0 st.coord) by
              rw [Rat.div_def (a := cMin), Rat.div_def (a := 4 / cMin * cMin)]; ac_rfl,
            r_div_mul_cancel (r_ne_gt hcMin), h42]
        rw [hl, Rat.mul_add] at hmul
        have hfin := r_tr htri (r_ar hmul)
        rwa [Rat.add_assoc] at hfin
      · have haf : st.accepted = false := Bool.eq_false_iff.mpr ha
        simp only [haf, Bool.false_eq_true, ↓reduceIte]
        have hnn1 : 0 ≤ (4 / cMin) * E_step :=
          r_mn (rat_div_nonneg (by decide : (0 : Rat) ≤ 4) hcMin) hEstep
        have hnn2 : 0 ≤ 2 * ratSq eT := r_mn (by decide) (ratSq_nonneg eT)
        rw [Rat.sub_self, Rat.sub_self, Rat.mul_zero, Rat.zero_add,
          show ratSq (0 : Rat) = 0 from Rat.mul_zero 0]
        exact r_an hnn1 hnn2
    have hcast : ((rest.length + 1 : Nat) : Rat) = (rest.length : Rat) + 1 := by
      simp [Rat.natCast_add]
    rw [hcast]
    have hsum := r_add_le hfirst hih
    rwa [show (4 / cMin) * (P.obj β0 - P.obj next) + ((4 / cMin) * E_step + 2 * ratSq eT) +
        ((4 / cMin) * (P.obj next - P.obj (approxCycle rest next)) +
          (rest.length : Rat) * ((4 / cMin) * E_step + 2 * ratSq eT)) =
      (4 / cMin) * (P.obj β0 - P.obj (approxCycle rest next)) +
        ((rest.length : Rat) + 1) * ((4 / cMin) * E_step + 2 * ratSq eT) by
      rw [Rat.add_mul (rest.length : Rat) 1, Rat.one_mul,
        show (4 / cMin) * (P.obj β0 - P.obj next) + ((4 / cMin) * E_step + 2 * ratSq eT) +
            ((4 / cMin) * (P.obj next - P.obj (approxCycle rest next)) +
              (rest.length : Rat) * ((4 / cMin) * E_step + 2 * ratSq eT)) =
          ((4 / cMin) * (P.obj β0 - P.obj next) +
            (4 / cMin) * (P.obj next - P.obj (approxCycle rest next))) +
          ((rest.length : Rat) * ((4 / cMin) * E_step + 2 * ratSq eT) +
            ((4 / cMin) * E_step + 2 * ratSq eT)) by ac_rfl,
        ← Rat.mul_add,
        show P.obj β0 - P.obj next + (P.obj next - P.obj (approxCycle rest next)) =
          P.obj β0 - P.obj (approxCycle rest next) by
          simp only [Rat.sub_eq_add_neg]
          rw [show P.obj β0 + -P.obj next + (P.obj next + -P.obj (approxCycle rest next)) =
              (-P.obj next + P.obj next) + (P.obj β0 + -P.obj (approxCycle rest next)) by ac_rfl,
            Rat.neg_add_cancel, Rat.zero_add]]] at hsum

private theorem l1_asym_sub_le {lp ln M_lam z t : Rat}
    (hlp0 : 0 ≤ lp) (hlpM : lp ≤ M_lam) (hln0 : 0 ≤ ln) (hlnM : ln ≤ M_lam) :
    (lp * ratPosPart z + ln * ratNegPart z) - (lp * ratPosPart t + ln * ratNegPart t) ≤
      M_lam * (z - t).abs := by
  have hMnn : 0 ≤ M_lam := r_tr hlp0 hlpM
  by_cases hz : 0 ≤ z <;> by_cases ht : 0 ≤ t
  · rw [r_posPart_nn hz, r_negPart_nn hz, r_posPart_nn ht, r_negPart_nn ht,
      Rat.mul_zero, Rat.add_zero, Rat.add_zero, ← r_mul_sub]
    exact r_tr (r_ml (rat_le_abs (z - t)) hlp0) (r_mr hlpM (rat_abs_nonneg (z - t)))
  · have ht' : t ≤ 0 := Rat.le_of_lt (r_lt_of_not_le ht)
    rw [r_posPart_nn hz, r_negPart_nn hz, r_posPart_np ht', r_negPart_np ht']
    simp only [Rat.mul_zero, Rat.add_zero, Rat.zero_add]
    have h1 := r_sub_le (Rat.le_refl (a := lp * z)) (r_mn hln0 (r_neg_nn ht'))
    rw [Rat.sub_eq_add_neg (lp * z) 0, Rat.neg_zero, Rat.add_zero] at h1
    have hz_le : z ≤ (z - t).abs := by
      have hnt : 0 ≤ -t := r_neg_nn ht'
      have hzt : z ≤ z - t := by rw [Rat.sub_eq_add_neg]; exact r_le_add_r hnt
      exact r_tr hzt (rat_le_abs (z - t))
    exact r_tr h1 (r_tr (r_mr hlpM hz) (r_ml hz_le hMnn))
  · have hz' : z ≤ 0 := Rat.le_of_lt (r_lt_of_not_le hz)
    rw [r_posPart_np hz', r_negPart_np hz', r_posPart_nn ht, r_negPart_nn ht]
    simp only [Rat.mul_zero, Rat.add_zero, Rat.zero_add]
    have h1 := r_sub_le (Rat.le_refl (a := ln * -z)) (r_mn hlp0 ht)
    rw [Rat.sub_eq_add_neg (ln * -z) 0, Rat.neg_zero, Rat.add_zero] at h1
    have hnz_le : -z ≤ (z - t).abs := by
      have hzt : -z ≤ -(z - t) := by
        rw [r_neg_sub, Rat.sub_eq_add_neg]; exact r_le_add_l ht
      exact r_tr hzt (rat_neg_le_abs (z - t))
    exact r_tr h1 (r_tr (r_mr hlnM (r_neg_nn hz')) (r_ml hnz_le hMnn))
  · have hz' : z ≤ 0 := Rat.le_of_lt (r_lt_of_not_le hz)
    have ht' : t ≤ 0 := Rat.le_of_lt (r_lt_of_not_le ht)
    rw [r_posPart_np hz', r_negPart_np hz', r_posPart_np ht', r_negPart_np ht',
      Rat.mul_zero, Rat.zero_add, Rat.zero_add, ← r_mul_sub,
      show -z - -t = -(z - t) by
        rw [r_neg_sub]; simp only [Rat.sub_eq_add_neg, Rat.neg_neg]; ac_rfl]
    exact r_tr (r_ml (rat_neg_le_abs (z - t)) hln0) (r_mr hlnM (rat_abs_nonneg (z - t)))

private theorem res_abs_le_of_bounds {M_X M_y M_β : Rat}
    (hMX : 0 ≤ M_X) (_hMβ : 0 ≤ M_β)
    (hX : ∀ i j, (P.X i j).abs ≤ M_X) (hy : ∀ i, (P.y i).abs ≤ M_y)
    {β : RVec n} (hβ : ∀ j, (β j).abs ≤ M_β) (i : Fin m) :
    (P.res β i).abs ≤ M_y + (n : Rat) * M_X * M_β := by
  unfold res vecSub matVec
  have h1 := rat_abs_add_le (P.y i) (-(finSum fun j => P.X i j * β j))
  rw [← Rat.sub_eq_add_neg, rat_abs_neg] at h1
  have h2 : (finSum fun j => P.X i j * β j).abs ≤ finSum (fun j => (P.X i j * β j).abs) :=
    finSum_abs_le_l1 (fun j => P.X i j * β j)
  have h3 : finSum (fun j => (P.X i j * β j).abs) ≤ (n : Rat) * (M_X * M_β) := by
    rw [← finSum_const (n := n)]
    refine finSum_le fun j => ?_
    rw [rat_abs_mul]
    exact r_tr (r_mr (hX i j) (rat_abs_nonneg (β j))) (r_ml (hβ j) hMX)
  rw [← Rat.mul_assoc] at h3
  exact r_tr h1 (r_add_le (hy i) (r_tr h2 h3))

private theorem corr_abs_le_of_bounds {M_X M_y M_β : Rat}
    (hMX : 0 ≤ M_X) (_hMy : 0 ≤ M_y) (hMβ : 0 ≤ M_β)
    (hX : ∀ i j, (P.X i j).abs ≤ M_X) (hy : ∀ i, (P.y i).abs ≤ M_y)
    {β : RVec n} (hβ : ∀ j, (β j).abs ≤ M_β) (j : Fin n) :
    (P.corr β j).abs ≤ (m : Rat) * M_X * (M_y + (n : Rat) * M_X * M_β) := by
  unfold corr dot col
  have h1 : (finSum fun i => P.X i j * P.res β i).abs ≤
      finSum (fun i => (P.X i j * P.res β i).abs) :=
    finSum_abs_le_l1 (fun i => P.X i j * P.res β i)
  have h2 : finSum (fun i => (P.X i j * P.res β i).abs) ≤
      (m : Rat) * (M_X * (M_y + (n : Rat) * M_X * M_β)) := by
    rw [← finSum_const (n := m)]
    refine finSum_le fun i => ?_
    rw [rat_abs_mul]
    have hr := P.res_abs_le_of_bounds hMX hMβ hX hy hβ i
    exact r_tr (r_mr (hX i j) (rat_abs_nonneg (P.res β i))) (r_ml hr hMX)
  rw [← Rat.mul_assoc] at h2
  exact r_tr h1 h2

private theorem penCoord_sub_decomp (j : Fin n) (z t : Rat) :
    P.penCoord j z - P.penCoord j t =
      ((P.lamPos j * ratPosPart z + P.lamNeg j * ratNegPart z) -
       (P.lamPos j * ratPosPart t + P.lamNeg j * ratNegPart t)) +
      (P.rho j / 2) * ratSq (z - t) + P.rho j * t * (z - t) := by
  unfold penCoord
  have hq : (P.rho j / 2) * ratSq z - (P.rho j / 2) * ratSq t =
      (P.rho j / 2) * ratSq (z - t) + P.rho j * t * (z - t) := by
    rw [r_sq_sub, Rat.mul_add, r_mul_sub, r_mul_sub (P.rho j * t),
      show (P.rho j / 2) * (2 * z * t) = P.rho j * t * z by
        rw [show (P.rho j / 2) * (2 * z * t) = (P.rho j / 2 * 2) * (t * z) by ac_rfl,
          r_div_two_mul_two]; ac_rfl,
      show P.rho j * t * t = (P.rho j / 2) * ratSq t + (P.rho j / 2) * ratSq t by
        unfold ratSq; rw [← r_two_mul, ← Rat.mul_assoc, Rat.mul_comm 2, r_div_two_mul_two]; ac_rfl]
    simp only [Rat.sub_eq_add_neg, Rat.neg_add]
    rw [show (P.rho j / 2) * ratSq z + -(P.rho j * t * z) + (P.rho j / 2) * ratSq t +
          (P.rho j * t * z + (-((P.rho j / 2) * ratSq t) + -((P.rho j / 2) * ratSq t))) =
        (P.rho j * t * z + -(P.rho j * t * z)) +
        ((P.rho j / 2) * ratSq t + -((P.rho j / 2) * ratSq t)) +
        ((P.rho j / 2) * ratSq z + -((P.rho j / 2) * ratSq t)) by ac_rfl,
      Rat.add_neg_cancel, Rat.add_neg_cancel, Rat.zero_add, Rat.zero_add]
  rw [Rat.add_assoc ((P.lamPos j * ratPosPart z + P.lamNeg j * ratNegPart z) - _), ← hq]
  simp only [Rat.sub_eq_add_neg, Rat.neg_add]; ac_rfl

/-- **1D Objective Lipschitz-Plus-Quadratic Excess (`<= std3`):**
Valid at interior points, at the `0`-kink of `|z|`, AND at box boundaries `[lo j, hi j]`! -/
public theorem coord_obj_lipschitz_excess {M_X M_y M_β M_lam M_ρ eT : Rat}
    (hMX : 0 ≤ M_X) (hMy : 0 ≤ M_y) (hMβ : 0 ≤ M_β) (hMρ : 0 ≤ M_ρ) (heT : 0 ≤ eT)
    (hX : ∀ i j, (P.X i j).abs ≤ M_X) (hy : ∀ i, (P.y i).abs ≤ M_y)
    (hlamNN : ∀ j, 0 ≤ P.lamPos j ∧ 0 ≤ P.lamNeg j)
    (hlam : ∀ j, P.lamPos j ≤ M_lam ∧ P.lamNeg j ≤ M_lam)
    (hrho : ∀ j, P.rho j ≤ M_ρ)
    {β : RVec n} (hβ : ∀ k, (β k).abs ≤ M_β) (j : Fin n) {z t : Rat}
    (ht : t.abs ≤ M_β) (herr : (z - t).abs ≤ eT) :
    let M_r := M_y + (n : Rat) * M_X * M_β
    let c_max := (m : Rat) * ratSq M_X + M_ρ
    let G_1 := (m : Rat) * M_X * M_r + M_lam + M_ρ * M_β
    P.obj (setCoord β j z) - P.obj (setCoord β j t) ≤ (c_max / 2) * ratSq eT + G_1 * eT := by
  intro M_r c_max G_1
  let βt := setCoord β j t
  have hβt_bd : ∀ k, (βt k).abs ≤ M_β := fun k => by
    dsimp only [βt]; unfold setCoord; split
    · exact ht
    · exact hβ k
  have hset : setCoord βt j z = setCoord β j z := by
    funext k; dsimp only [βt]; unfold setCoord; by_cases hk : k = j <;> simp [hk]
  have hsub := P.obj_setCoord_sub βt j z
  rw [hset, show βt j = t by dsimp only [βt]; unfold setCoord; simp] at hsub
  have hcurv_le : P.curv j ≤ c_max := by
    unfold curv colSq normSq col; dsimp only [c_max]
    have hcs : finSum (fun i : Fin m => ratSq (P.X i j)) ≤ (m : Rat) * ratSq M_X := by
      rw [← finSum_const (n := m)]
      refine finSum_le fun i => rat_sq_le_sq_of_abs_le ?_
      rw [rat_abs_eq M_X]; simp [hMX, hX i j]
    exact r_add_le hcs (hrho j)
  have hsq_le : ratSq (z - t) ≤ ratSq eT := by
    refine rat_sq_le_sq_of_abs_le ?_
    rw [rat_abs_eq eT]; simp [heT, herr]
  have hquad : (P.curv j / 2) * ratSq (z - t) ≤ (c_max / 2) * ratSq eT := by
    have h1 := r_mr
      (rat_div_le_div_of_nonneg_right hcurv_le (by decide : (0 : Rat) < 2)) (ratSq_nonneg (z - t))
    have hc_nn : 0 ≤ c_max / 2 :=
      rat_div_nonneg (r_an (r_mn r_nn (ratSq_nonneg M_X)) hMρ) (by decide)
    exact r_tr h1 (r_ml hsq_le hc_nn)
  have hcorr_le : -(P.corr βt j * (z - t)) ≤ ((m : Rat) * M_X * M_r) * eT := by
    have h1 := rat_le_abs (-(P.corr βt j * (z - t)))
    rw [rat_abs_neg, rat_abs_mul] at h1
    have hc := P.corr_abs_le_of_bounds hMX hMy hMβ hX hy hβt_bd j
    have hm1 := r_mr hc (rat_abs_nonneg (z - t))
    have hMrNN : 0 ≤ M_r := r_an hMy (r_mn (r_mn (r_nn (n := n)) hMX) hMβ)
    have hm2 := r_ml herr (r_mn (r_mn (r_nn (n := m)) hMX) hMrNN)
    exact r_tr h1 (r_tr hm1 hm2)
  have hl1 : (P.lamPos j * ratPosPart z + P.lamNeg j * ratNegPart z) -
      (P.lamPos j * ratPosPart t + P.lamNeg j * ratNegPart t) ≤ M_lam * eT := by
    have h1 := l1_asym_sub_le (hlamNN j).1 (hlam j).1 (hlamNN j).2 (hlam j).2 (z := z) (t := t)
    exact r_tr h1 (r_ml herr (r_tr (hlamNN j).1 (hlam j).1))
  have hrho_lin : P.rho j * t * (z - t) ≤ (M_ρ * M_β) * eT := by
    have h1 := rat_le_abs (P.rho j * t * (z - t))
    rw [rat_abs_mul, rat_abs_mul, rat_abs_eq (P.rho j), ite_eq_left (P.hrho j)] at h1
    have hm1 := r_mr (hrho j) (rat_abs_nonneg t)
    have hm2 := r_ml ht hMρ
    have hm3 := r_mr (r_tr hm1 hm2) (rat_abs_nonneg (z - t))
    exact r_tr h1 (r_tr hm3 (r_ml herr (r_mn hMρ hMβ)))
  rw [P.penCoord_sub_decomp j z t] at hsub
  have hcomb : (P.colSq j / 2) * ratSq (z - t) + (P.rho j / 2) * ratSq (z - t) =
      (P.curv j / 2) * ratSq (z - t) := by
    unfold curv; rw [Rat.div_def (P.colSq j + P.rho j), Rat.add_mul, ← Rat.div_def, ← Rat.div_def,
      Rat.add_mul]
  rw [show P.obj (setCoord β j z) - P.obj (setCoord β j t) =
      (P.curv j / 2) * ratSq (z - t) +
        (-(P.corr βt j * (z - t)) +
          ((P.lamPos j * ratPosPart z + P.lamNeg j * ratNegPart z) -
            (P.lamPos j * ratPosPart t + P.lamNeg j * ratNegPart t)) +
          P.rho j * t * (z - t)) by
      rw [hsub, ← hcomb]; simp only [Rat.sub_eq_add_neg]; ac_rfl,
    show G_1 * eT = ((m : Rat) * M_X * M_r) * eT + M_lam * eT + (M_ρ * M_β) * eT by
      dsimp only [G_1]; rw [Rat.add_mul, Rat.add_mul]]
  exact r_add_le hquad (r_add_le (r_add_le hcorr_le hl1) hrho_lin)

/-- **Global Virtual-Target Objective Transfer Bound (`<= std3`):**
Discharges `hEw` (`P.obj final - P.obj w ≤ E_w`) from uniform coordinatewise error
`∀ j, |final j - w j| ≤ eT`. -/
public theorem obj_sub_le_of_coord_err {M_X M_y M_β M_lam M_ρ eT : Rat}
    (hMX : 0 ≤ M_X) (hMy : 0 ≤ M_y) (hMβ : 0 ≤ M_β) (hMlam : 0 ≤ M_lam) (hMρ : 0 ≤ M_ρ)
    (heT : 0 ≤ eT)
    (hX : ∀ i j, (P.X i j).abs ≤ M_X) (hy : ∀ i, (P.y i).abs ≤ M_y)
    (hlamNN : ∀ j, 0 ≤ P.lamPos j ∧ 0 ≤ P.lamNeg j)
    (hlam : ∀ j, P.lamPos j ≤ M_lam ∧ P.lamNeg j ≤ M_lam)
    (hrho : ∀ j, P.rho j ≤ M_ρ)
    {γ w : RVec n} (hw : ∀ j, (w j).abs ≤ M_β) (herr : ∀ j, (γ j - w j).abs ≤ eT) :
    let M_r := M_y + (n : Rat) * M_X * M_β
    let G_1 := (m : Rat) * M_X * M_r + M_lam + M_ρ * M_β
    P.obj γ - P.obj w ≤
      ((n : Rat) * ((m : Rat) * (n : Rat) * ratSq M_X + M_ρ) / 2) * ratSq eT +
      (n : Rat) * G_1 * eT := by
  intro M_r G_1
  have hexp := P.obj_sub_expansion γ w
  have hmv : normSq (vecSub (P.matVec γ) (P.matVec w)) ≤
      (m : Rat) * ((n : Rat) * (n : Rat) * ratSq M_X * ratSq eT) := by
    unfold normSq vecSub matVec
    rw [← finSum_const (n := m)]
    refine finSum_le fun i => ?_
    have hdiff : finSum (fun j => P.X i j * γ j) - finSum (fun j => P.X i j * w j) =
        finSum (fun j => P.X i j * (γ j - w j)) := by
      rw [← finSum_sub]; exact finSum_congr fun j => (r_mul_sub _ _ _).symm
    rw [hdiff]
    have habs1 : (finSum fun j => P.X i j * (γ j - w j)).abs ≤
        finSum (fun j => (P.X i j * (γ j - w j)).abs) :=
      finSum_abs_le_l1 (fun j => P.X i j * (γ j - w j))
    have habs2 : finSum (fun j => (P.X i j * (γ j - w j)).abs) ≤ (n : Rat) * (M_X * eT) := by
      rw [← finSum_const (n := n)]
      refine finSum_le fun j => ?_
      rw [rat_abs_mul]
      exact r_tr (r_mr (hX i j) (rat_abs_nonneg (γ j - w j))) (r_ml (herr j) hMX)
    have hle : (finSum (fun j => P.X i j * (γ j - w j))).abs ≤ ((n : Rat) * M_X * eT).abs := by
      have hnn : 0 ≤ (n : Rat) * M_X * eT := r_mn (r_mn r_nn hMX) heT
      rw [rat_abs_eq ((n : Rat) * M_X * eT), ite_eq_left hnn, Rat.mul_assoc]
      exact r_tr habs1 habs2
    have hsq := rat_sq_le_sq_of_abs_le hle
    have heq : ratSq ((n : Rat) * M_X * eT) = (n : Rat) * (n : Rat) * ratSq M_X * ratSq eT := by
      unfold ratSq; ac_rfl
    rwa [heq] at hsq
  have hrest :
      finSum (fun j => P.penCoord j (γ j) - P.penCoord j (w j)) -
      finSum (fun j => P.corr w j * (γ j - w j)) ≤
      (n : Rat) * ((M_ρ / 2) * ratSq eT + G_1 * eT) := by
    rw [← finSum_sub, ← finSum_const (n := n)]
    refine finSum_le fun j => ?_
    have hcorr_le : -(P.corr w j * (γ j - w j)) ≤ ((m : Rat) * M_X * M_r) * eT := by
      have h1 := rat_le_abs (-(P.corr w j * (γ j - w j)))
      rw [rat_abs_neg, rat_abs_mul] at h1
      have hc := P.corr_abs_le_of_bounds hMX hMy hMβ hX hy hw j
      have hm1 := r_mr hc (rat_abs_nonneg (γ j - w j))
      have hMrNN : 0 ≤ M_r := r_an hMy (r_mn (r_mn (r_nn (n := n)) hMX) hMβ)
      have hm2 := r_ml (herr j) (r_mn (r_mn (r_nn (n := m)) hMX) hMrNN)
      exact r_tr h1 (r_tr hm1 hm2)
    have hl1 : (P.lamPos j * ratPosPart (γ j) + P.lamNeg j * ratNegPart (γ j)) -
        (P.lamPos j * ratPosPart (w j) + P.lamNeg j * ratNegPart (w j)) ≤ M_lam * eT := by
      have h1 := l1_asym_sub_le (hlamNN j).1 (hlam j).1 (hlamNN j).2 (hlam j).2
        (z := γ j) (t := w j)
      exact r_tr h1 (r_ml (herr j) hMlam)
    have hsq_le : ratSq (γ j - w j) ≤ ratSq eT := by
      refine rat_sq_le_sq_of_abs_le ?_
      rw [rat_abs_eq eT]; simp [heT, herr j]
    have hrho_q : (P.rho j / 2) * ratSq (γ j - w j) ≤ (M_ρ / 2) * ratSq eT := by
      have h1 := r_mr (rat_div_le_div_of_nonneg_right (hrho j) (by decide : (0 : Rat) < 2))
        (ratSq_nonneg (γ j - w j))
      exact r_tr h1 (r_ml hsq_le (rat_div_nonneg hMρ (by decide : (0 : Rat) < 2)))
    have hrho_l : P.rho j * w j * (γ j - w j) ≤ (M_ρ * M_β) * eT := by
      have h1 := rat_le_abs (P.rho j * w j * (γ j - w j))
      rw [rat_abs_mul, rat_abs_mul, rat_abs_eq (P.rho j), ite_eq_left (P.hrho j)] at h1
      have hm1 := r_mr (hrho j) (rat_abs_nonneg (w j))
      have hm2 := r_ml (hw j) hMρ
      have hm3 := r_mr (r_tr hm1 hm2) (rat_abs_nonneg (γ j - w j))
      exact r_tr h1 (r_tr hm3 (r_ml (herr j) (r_mn hMρ hMβ)))
    rw [P.penCoord_sub_decomp j (γ j) (w j),
      show ((P.lamPos j * ratPosPart (γ j) + P.lamNeg j * ratNegPart (γ j)) -
            (P.lamPos j * ratPosPart (w j) + P.lamNeg j * ratNegPart (w j))) +
            (P.rho j / 2) * ratSq (γ j - w j) + P.rho j * w j * (γ j - w j) -
            P.corr w j * (γ j - w j) =
          (P.rho j / 2) * ratSq (γ j - w j) +
            (-(P.corr w j * (γ j - w j)) +
              ((P.lamPos j * ratPosPart (γ j) + P.lamNeg j * ratNegPart (γ j)) -
                (P.lamPos j * ratPosPart (w j) + P.lamNeg j * ratNegPart (w j))) +
              P.rho j * w j * (γ j - w j)) by
        simp only [Rat.sub_eq_add_neg]; ac_rfl,
      show G_1 * eT = ((m : Rat) * M_X * M_r) * eT + M_lam * eT + (M_ρ * M_β) * eT by
        dsimp only [G_1]; rw [Rat.add_mul, Rat.add_mul]]
    exact r_add_le hrho_q (r_add_le (r_add_le hcorr_le hl1) hrho_l)
  have hmv_half := r_ml hmv (rat_div_nonneg (by decide : (0 : Rat) ≤ 1) (by decide : (0 : Rat) < 2))
  have hcomb := r_add_le hmv_half hrest
  rw [show P.obj γ - P.obj w = (1 / 2) * normSq (vecSub (P.matVec γ) (P.matVec w)) +
      (finSum (fun j => P.penCoord j (γ j) - P.penCoord j (w j)) -
        finSum (fun j => P.corr w j * (γ j - w j))) by
      rw [hexp]; simp only [Rat.sub_eq_add_neg]; ac_rfl]
  rwa [show (1 / 2) * ((m : Rat) * ((n : Rat) * (n : Rat) * ratSq M_X * ratSq eT)) +
        (n : Rat) * ((M_ρ / 2) * ratSq eT + G_1 * eT) =
      ((n : Rat) * ((m : Rat) * (n : Rat) * ratSq M_X + M_ρ) / 2) * ratSq eT +
        (n : Rat) * G_1 * eT by
      simp only [Rat.div_def, Rat.mul_add, Rat.add_mul, Rat.one_mul]; ac_rfl] at hcomb

/-- **Default Frobenius Entry-Bound Correlation Lipschitz Constant (`<= std3`):**
Every `BwenProblem m n` with `|X i j| ≤ M_X` satisfies `CorrelationLipschitz (m * n * M_X²)`. -/
public theorem correlationLipschitz_of_entry_bound {M_X : Rat}
    (hX : ∀ i j, (P.X i j).abs ≤ M_X) :
    P.CorrelationLipschitz ((m : Rat) * (n : Rat) * ratSq M_X) := by
  intro β γ j
  have hdiff : P.corr β j - P.corr γ j = -dot (P.col j) (P.matVec (vecSub β γ)) := by
    unfold corr dot col res vecSub matVec
    rw [← finSum_sub]
    have h1 : finSum (fun i => P.X i j * (P.y i - finSum (fun k => P.X i k * β k)) -
        P.X i j * (P.y i - finSum (fun k => P.X i k * γ k))) =
        finSum (fun i => (-1 : Rat) * (P.X i j * finSum (fun k => P.X i k * (β k - γ k)))) := by
      refine finSum_congr fun i => ?_
      have hs : finSum (fun k => P.X i k * β k) - finSum (fun k => P.X i k * γ k) =
          finSum (fun k => P.X i k * (β k - γ k)) := by
        rw [← finSum_sub]; exact finSum_congr fun k => (r_mul_sub _ _ _).symm
      rw [← r_mul_sub, ← hs,
        show (P.y i - finSum (fun k => P.X i k * β k)) -
            (P.y i - finSum (fun k => P.X i k * γ k)) =
          -(finSum (fun k => P.X i k * β k) - finSum (fun k => P.X i k * γ k)) by
          simp only [Rat.sub_eq_add_neg, Rat.neg_add, Rat.neg_neg]
          rw [show P.y i + -finSum (fun k => P.X i k * β k) +
                (-P.y i + finSum (fun k => P.X i k * γ k)) =
              (P.y i + -P.y i) + (-finSum (fun k => P.X i k * β k) +
                finSum (fun k => P.X i k * γ k)) by ac_rfl,
            Rat.add_neg_cancel, Rat.zero_add],
        Rat.mul_neg, Rat.neg_mul, Rat.one_mul]
    rw [h1, finSum_mul_left, Rat.neg_mul, Rat.one_mul]
  rw [hdiff, r_sq_neg]
  have hcs1 := cauchy_schwarz_sq (P.col j) (P.matVec (vecSub β γ))
  have hcol_le : normSq (P.col j) ≤ (m : Rat) * ratSq M_X := by
    unfold normSq col
    rw [← finSum_const (n := m)]
    refine finSum_le fun i => rat_sq_le_sq_of_abs_le ?_
    have hMX_nn : 0 ≤ M_X := r_tr (rat_abs_nonneg (P.X i j)) (hX i j)
    rw [rat_abs_eq M_X]; simp [hMX_nn, hX i j]
  have hmv_le : normSq (P.matVec (vecSub β γ)) ≤
      ((m : Rat) * (n : Rat) * ratSq M_X) * normSq (vecSub β γ) := by
    have hconst : ((m : Rat) * (n : Rat) * ratSq M_X) * normSq (vecSub β γ) =
        (m : Rat) * (((n : Rat) * ratSq M_X) * normSq (vecSub β γ)) := by ac_rfl
    rw [hconst, ← finSum_const (n := m)]
    change finSum (fun i => ratSq (finSum fun k => P.X i k * vecSub β γ k)) ≤ _
    refine finSum_le fun i => ?_
    have hcs2 := cauchy_schwarz_sq (fun k => P.X i k) (vecSub β γ)
    have hrow : normSq (fun k => P.X i k) ≤ (n : Rat) * ratSq M_X := by
      unfold normSq; rw [← finSum_const (n := n)]
      refine finSum_le fun k => rat_sq_le_sq_of_abs_le ?_
      have hMX_nn : 0 ≤ M_X := r_tr (rat_abs_nonneg (P.X i k)) (hX i k)
      rw [rat_abs_eq M_X]; simp [hMX_nn, hX i k]
    exact r_tr hcs2 (r_mr hrow (normSq_nonneg (vecSub β γ)))
  have hprod : normSq (P.col j) * normSq (P.matVec (vecSub β γ)) ≤
      ((m : Rat) * ratSq M_X) * (((m : Rat) * (n : Rat) * ratSq M_X) * normSq (vecSub β γ)) :=
    r_tr (r_mr hcol_le (normSq_nonneg (P.matVec (vecSub β γ))))
      (r_ml hmv_le (r_mn r_nn (ratSq_nonneg M_X)))
  have hn1 : (1 : Rat) ≤ (n : Rat) :=
    Rat.natCast_le_natCast.mpr (Nat.succ_le_of_lt (Nat.lt_of_le_of_lt (Nat.zero_le j.val) j.isLt))
  have hn_sq : (n : Rat) ≤ (n : Rat) * (n : Rat) := by
    have hm := r_ml hn1 (r_nn (n := n)); rwa [Rat.mul_one] at hm
  have hcoef_le : ((m : Rat) * ratSq M_X) * ((m : Rat) * (n : Rat) * ratSq M_X) ≤
      ratSq ((m : Rat) * (n : Rat) * ratSq M_X) := by
    have hnn : 0 ≤ (m : Rat) * (m : Rat) * ratSq (ratSq M_X) :=
      r_mn (r_mn r_nn r_nn) (ratSq_nonneg _)
    have hm := r_ml hn_sq hnn
    unfold ratSq at hm ⊢
    rwa [show (m : Rat) * (m : Rat) * (M_X * M_X * (M_X * M_X)) * (n : Rat) =
        (m : Rat) * (M_X * M_X) * ((m : Rat) * (n : Rat) * (M_X * M_X)) by ac_rfl,
      show (m : Rat) * (m : Rat) * (M_X * M_X * (M_X * M_X)) * ((n : Rat) * (n : Rat)) =
        (m : Rat) * (n : Rat) * (M_X * M_X) * ((m : Rat) * (n : Rat) * (M_X * M_X)) by ac_rfl] at hm
  have hfinal := r_mr hcoef_le (normSq_nonneg (vecSub β γ))
  rw [Rat.mul_assoc] at hfinal
  exact r_tr hcs1 (r_tr hprod hfinal)

/-- **MAIN THEOREM 1B — Perturbed Covering-Cycle CCD Reciprocal Progress at `ρ = 0` (`<= std3`):**
For ANY finite-box `BwenProblem` with positive uniform curvature `0 < cMin` (even when `ρ = 0`!),
proves the exact perturbed implicit-quadratic one-cycle recurrence matching
`RateGuard.reciprocal_trapping_last_iterate_le`! -/
public theorem perturbed_ccd_cycle_reciprocal
    {cMin L E_w E_path : Rat} (hcMin : 0 < cMin) (hLpos : 0 < L)
    (hLip : P.CorrelationLipschitz L)
    {steps : List (ApproxStep n)} (hnodup : (steps.map ApproxStep.coord).Nodup)
    {β0 βstar : RVec n} (hstar : P.BoxFeas βstar)
    (hDboxPos : 0 < finSum (fun j : Fin n => ratSq (P.hi j - P.lo j)))
    (before : Fin n → RVec n)
    (hbefore : ∀ j : Fin n, ∃ pre suf st, steps = pre ++ st :: suf ∧ st.coord = j ∧
      before j = approxCycle pre β0)
    (hEw : P.obj (approxCycle steps β0) - P.obj (fun j => P.coordTarget (before j) j) ≤ E_w)
    (hPath : actualStepSq steps β0 ≤
      (4 / cMin) * (P.obj β0 - P.obj (approxCycle steps β0)) + E_path) :
    let final := approxCycle steps β0
    let w : RVec n := fun j => P.coordTarget (before j) j
    let Δ2 := normSq (vecSub final w)
    let Dbox2 := finSum (fun j : Fin n => ratSq (P.hi j - P.lo j))
    let a_ccd := cMin / (8 * (n : Rat) * ratSq L * Dbox2)
    let E_fl := (cMin / 4) * (E_path + 2 * Δ2)
    let h0 := P.obj β0 - P.obj βstar
    let h1 := P.obj final - P.obj βstar
    (E_w < h1 → h1 ≤ h0 - a_ccd * ratSq (h1 - E_w) + E_fl) ∧
    (h1 ≤ h0 + E_fl) := by
  intro final w Δ2 Dbox2 a_ccd E_fl h0 h1
  have hstepNN := actualStepSq_nonneg steps β0
  have hΔNN : 0 ≤ Δ2 := normSq_nonneg _
  have h_raw_mono : h1 ≤ h0 + E_fl := by
    have hc4nn : 0 ≤ cMin / 4 := rat_div_nonneg (Rat.le_of_lt hcMin) (by decide : (0 : Rat) < 4)
    have hmul := r_ml hPath hc4nn
    have hcEq : (cMin / 4) * ((4 / cMin) * (P.obj β0 - P.obj final) + E_path) =
        (P.obj β0 - P.obj final) + (cMin / 4) * E_path := by
      rw [Rat.mul_add, ← Rat.mul_assoc,
        show (cMin / 4) * (4 / cMin) = 1 by
          rw [Rat.div_def, Rat.div_def, show cMin * 4⁻¹ * (4 * cMin⁻¹) =
            (cMin * cMin⁻¹) * (4 * 4⁻¹) by ac_rfl,
            Rat.mul_inv_cancel cMin (r_ne_gt hcMin), Rat.mul_inv_cancel 4 (by decide), Rat.one_mul],
        Rat.one_mul]
    rw [hcEq] at hmul
    have hge0 := r_tr (r_mn hc4nn hstepNN) hmul
    have hnn2 : 0 ≤ (cMin / 4) * (2 * Δ2) := r_mn hc4nn (r_mn (by decide) hΔNN)
    have hle1 : 0 ≤ (P.obj β0 - P.obj final) + E_fl := by
      dsimp only [E_fl]; rw [Rat.mul_add, ← Rat.add_assoc]; exact r_tr hge0 (r_le_add_r hnn2)
    have hle2 := r_ar (c := P.obj final - P.obj βstar) hle1
    rw [Rat.zero_add,
      show P.obj β0 - P.obj final + E_fl + (P.obj final - P.obj βstar) =
        (P.obj β0 - P.obj βstar) + E_fl by
        simp only [Rat.sub_eq_add_neg]
        rw [show P.obj β0 + -P.obj final + E_fl + (P.obj final + -P.obj βstar) =
            (-P.obj final + P.obj final) + (P.obj β0 + -P.obj βstar + E_fl) by ac_rfl,
          Rat.neg_add_cancel, Rat.zero_add]] at hle2
    exact hle2
  refine ⟨fun hgt => ?_, h_raw_mono⟩
  have hnPos : (0 : Rat) < (n : Rat) := by
    by_cases hn0 : n = 0
    · subst hn0; exfalso
      have hz : Dbox2 = 0 := by dsimp only [Dbox2]; unfold finSum; rfl
      exact r_not_le hDboxPos (hz ▸ Rat.le_refl)
    · exact Rat.natCast_pos.mpr (Nat.pos_of_ne_zero hn0)
  let hat : Fin n → RVec n := fun j => setCoord (before j) j (w j)
  have hwBox : P.BoxFeas w := fun j => P.coordTarget_boxFeas (before j) j
  have hexp := P.obj_sub_expansion βstar w
  have hmat_nn : 0 ≤ (1 / 2) * normSq (vecSub (P.matVec βstar) (P.matVec w)) :=
    r_mn (rat_div_nonneg (by decide) (by decide)) (normSq_nonneg _)
  have hdot_ge : P.obj w - P.obj βstar ≤
      dot (fun j => P.corr w j - P.corr (hat j) j) (vecSub βstar w) := by
    have hsum_ge :
        finSum (fun j => P.penCoord j (βstar j) - P.penCoord j (w j) -
          P.corr w j * (βstar j - w j)) ≥
        finSum (fun j => (P.corr (hat j) j - P.corr w j) * (βstar j - w j)) := by
      refine finSum_le fun j => ?_
      have hpen := P.penCoord_ge_of_coordTarget (before j) j (hstar j)
      have hρnn : 0 ≤ (P.rho j / 2) * ratSq (βstar j - w j) :=
        r_mn (rat_div_nonneg (P.hrho j) (by decide)) (ratSq_nonneg _)
      have h1 := r_sub_le (r_tr (r_le_add_r hρnn) hpen)
        (Rat.le_refl (a := P.corr w j * (βstar j - w j)))
      rwa [r_sub_mul]
    have hsub_eq : finSum (fun j => P.penCoord j (βstar j) - P.penCoord j (w j)) -
        finSum (fun j => P.corr w j * (βstar j - w j)) =
        finSum (fun j => P.penCoord j (βstar j) - P.penCoord j (w j) -
          P.corr w j * (βstar j - w j)) := (finSum_sub _ _).symm
    have hneg_dot : dot (fun j => P.corr w j - P.corr (hat j) j) (vecSub βstar w) =
        -finSum (fun j => (P.corr (hat j) j - P.corr w j) * (βstar j - w j)) := by
      unfold dot vecSub
      have h1 : finSum (fun j => (P.corr w j - P.corr (hat j) j) * (βstar j - w j)) =
          finSum (fun j => (-1 : Rat) * ((P.corr (hat j) j - P.corr w j) * (βstar j - w j))) :=
        finSum_congr fun j => by
          rw [← r_neg_sub (P.corr (hat j) j), Rat.neg_mul, Rat.neg_mul, Rat.one_mul]
      rw [h1, finSum_mul_left, Rat.neg_mul, Rat.one_mul]
    have hge_obj : finSum (fun j => (P.corr (hat j) j - P.corr w j) * (βstar j - w j)) ≤
        P.obj βstar - P.obj w := by
      rw [hexp,
        show (1 / 2) * normSq (vecSub (P.matVec βstar) (P.matVec w)) -
            finSum (fun j => P.corr w j * (βstar j - w j)) +
            finSum (fun j => P.penCoord j (βstar j) - P.penCoord j (w j)) =
          (1 / 2) * normSq (vecSub (P.matVec βstar) (P.matVec w)) +
            (finSum (fun j => P.penCoord j (βstar j) - P.penCoord j (w j)) -
              finSum (fun j => P.corr w j * (βstar j - w j))) by
          simp only [Rat.sub_eq_add_neg]; ac_rfl,
        hsub_eq]
      exact r_tr hsum_ge (r_le_add_l hmat_nn)
    rw [hneg_dot]; have hneg := Rat.neg_le_neg hge_obj; rwa [r_neg_sub] at hneg
  have hlin : h1 - E_w ≤ dot (fun j => P.corr w j - P.corr (hat j) j) (vecSub βstar w) := by
    have h1' : h1 - E_w ≤ P.obj w - P.obj βstar := by
      dsimp only [h1, final, w]
      have hsub := r_ar (c := -(P.obj βstar) + -E_w) hEw
      rw [show P.obj (approxCycle steps β0) - P.obj (fun j => P.coordTarget (before j) j) +
            (-P.obj βstar + -E_w) =
          (P.obj (approxCycle steps β0) - P.obj βstar - E_w) -
            P.obj (fun j => P.coordTarget (before j) j) by
          simp only [Rat.sub_eq_add_neg]; ac_rfl,
        show E_w + (-P.obj βstar + -E_w) = -P.obj βstar by
          rw [show E_w + (-P.obj βstar + -E_w) = (E_w + -E_w) + -P.obj βstar by ac_rfl,
            Rat.add_neg_cancel, Rat.zero_add]] at hsub
      have h2 := r_sub_le_iff.mp hsub
      rwa [Rat.add_comm, ← Rat.sub_eq_add_neg] at h2
    exact r_tr h1' hdot_ge
  have hsq_lin : ratSq (h1 - E_w) ≤
      ratSq (dot (fun j => P.corr w j - P.corr (hat j) j) (vecSub βstar w)) := by
    refine rat_sq_le_sq_of_abs_le ?_
    have hpos : 0 ≤ h1 - E_w := Rat.le_of_lt (r_sub_pos hgt)
    have hdot_nn : 0 ≤ dot (fun j => P.corr w j - P.corr (hat j) j) (vecSub βstar w) :=
      r_tr hpos hlin
    rw [rat_abs_eq (h1 - E_w), rat_abs_eq (dot _ _)]; simp [hpos, hdot_nn, hlin]
  have hcs := cauchy_schwarz_sq (fun j => P.corr w j - P.corr (hat j) j) (vecSub βstar w)
  have hdiam : normSq (vecSub βstar w) ≤ Dbox2 := by
    unfold normSq vecSub; dsimp only [Dbox2]
    refine finSum_le fun j => ?_
    have habs : (βstar j - w j).abs ≤ (P.hi j - P.lo j).abs := by
      have h1' := hstar j; have h2' := hwBox j
      have hhi_lo : 0 ≤ P.hi j - P.lo j := r_sub_nn (P.hbox j)
      rw [rat_abs_eq (P.hi j - P.lo j), ite_eq_left hhi_lo, rat_abs_le_iff]
      exact ⟨by
        have hlo := r_sub_le h1'.1 h2'.2
        rwa [r_neg_sub], r_sub_le h1'.2 h2'.1⟩
    exact rat_sq_le_sq_of_abs_le habs
  have hcorr_bd : ∀ j : Fin n,
      ratSq (P.corr w j - P.corr (hat j) j) ≤
        ratSq L * (4 * Δ2 + 2 * actualStepSq steps β0) := fun j => by
    rw [r_sq_sub_comm]; exact P.corr_hat_sub_w_sq_le hLip hnodup β0 before hbefore j
  have hsum_bd : normSq (fun j => P.corr w j - P.corr (hat j) j) ≤
      (n : Rat) * (ratSq L * (4 * Δ2 + 2 * actualStepSq steps β0)) := by
    unfold normSq; rw [← finSum_const (n := n)]; exact finSum_le hcorr_bd
  have hsq_bd : ratSq (h1 - E_w) ≤
      ((n : Rat) * ratSq L * Dbox2) * (4 * Δ2 + 2 * actualStepSq steps β0) := by
    have h1' := r_mr hsum_bd (normSq_nonneg (vecSub βstar w))
    have h2' := r_ml hdiam
      (r_mn (Rat.le_of_lt hnPos) (r_mn (ratSq_nonneg L)
        (r_an (r_mn (by decide : (0 : Rat) ≤ 4) hΔNN)
          (r_mn (by decide : (0 : Rat) ≤ 2) hstepNN))))
    have hfin := r_tr hsq_lin (r_tr hcs (r_tr h1' h2'))
    rwa [show (n : Rat) * (ratSq L * (4 * Δ2 + 2 * actualStepSq steps β0)) * Dbox2 =
        ((n : Rat) * ratSq L * Dbox2) * (4 * Δ2 + 2 * actualStepSq steps β0) by ac_rfl] at hfin
  have hdenPos : 0 < 8 * (n : Rat) * ratSq L * Dbox2 :=
    rat_mul_pos (rat_mul_pos (rat_mul_pos (by decide) hnPos) (rat_mul_pos hLpos hLpos)) hDboxPos
  have haPos : 0 < a_ccd := rat_div_pos hcMin hdenPos
  have hmul1 := r_ml hsq_bd (Rat.le_of_lt haPos)
  have haCancel : a_ccd * (((n : Rat) * ratSq L * Dbox2) * (4 * Δ2 + 2 * actualStepSq steps β0)) =
      (cMin / 8) * (4 * Δ2 + 2 * actualStepSq steps β0) := by
    dsimp only [a_ccd]
    have hne : (n : Rat) * ratSq L * Dbox2 ≠ 0 :=
      r_ne_gt (rat_mul_pos (rat_mul_pos hnPos (rat_mul_pos hLpos hLpos)) hDboxPos)
    have hmul8 : cMin / (8 * (n : Rat) * ratSq L * Dbox2) *
        (((n : Rat) * ratSq L * Dbox2) * (4 * Δ2 + 2 * actualStepSq steps β0)) * 8 =
        cMin * (4 * Δ2 + 2 * actualStepSq steps β0) := by
      rw [show cMin / (8 * (n : Rat) * ratSq L * Dbox2) *
            (((n : Rat) * ratSq L * Dbox2) * (4 * Δ2 + 2 * actualStepSq steps β0)) * 8 =
          (cMin / (8 * (n : Rat) * ratSq L * Dbox2) * (8 * (n : Rat) * ratSq L * Dbox2)) *
            (4 * Δ2 + 2 * actualStepSq steps β0) by ac_rfl,
        r_div_mul_cancel (r_ne_gt hdenPos)]
    rw [← Rat.mul_div_cancel (a := cMin / (8 * (n : Rat) * ratSq L * Dbox2) *
          (((n : Rat) * ratSq L * Dbox2) * (4 * Δ2 + 2 * actualStepSq steps β0)))
          (by decide : (8 : Rat) ≠ 0),
      hmul8, Rat.div_def, Rat.div_def]; ac_rfl
  rw [haCancel] at hmul1
  have hpath2 : (cMin / 8) * (4 * Δ2 + 2 * actualStepSq steps β0) ≤ h0 - h1 + E_fl := by
    have hstep_le : 4 * Δ2 + 2 * actualStepSq steps β0 ≤
        (8 / cMin) * (h0 - h1) + (2 * E_path + 4 * Δ2) := by
      have hm2 := r_ml hPath (by decide : (0 : Rat) ≤ 2)
      rw [Rat.mul_add, ← Rat.mul_assoc,
        show 2 * (4 / cMin) = 8 / cMin by
          rw [Rat.div_def, Rat.div_def, ← Rat.mul_assoc,
            show (2 : Rat) * 4 = 8 by
              change ((2 : Nat) : Rat) * ((4 : Nat) : Rat) = ((8 : Nat) : Rat)
              rw [← Rat.natCast_mul]],
        show P.obj β0 - P.obj final = h0 - h1 by
          dsimp only [h0, h1, final]; simp only [Rat.sub_eq_add_neg, Rat.neg_add, Rat.neg_neg]
          rw [show P.obj β0 + -P.obj βstar + (-P.obj (approxCycle steps β0) + P.obj βstar) =
              (P.obj βstar + -P.obj βstar) + (P.obj β0 + -P.obj (approxCycle steps β0)) by ac_rfl,
            Rat.add_neg_cancel, Rat.zero_add]] at hm2
      have hadd := r_al (c := 4 * Δ2) hm2
      rwa [show 4 * Δ2 + ((8 / cMin) * (h0 - h1) + 2 * E_path) =
        (8 / cMin) * (h0 - h1) + (2 * E_path + 4 * Δ2) by ac_rfl] at hadd
    have hm := r_ml hstep_le (rat_div_nonneg (Rat.le_of_lt hcMin) (by decide : (0 : Rat) < 8))
    have heq : (cMin / 8) * ((8 / cMin) * (h0 - h1) + (2 * E_path + 4 * Δ2)) =
        h0 - h1 + E_fl := by
      dsimp only [E_fl]
      have h18 : (cMin / 8) * (8 / cMin) = 1 := by
        rw [Rat.div_def, Rat.div_def,
          show cMin * 8⁻¹ * (8 * cMin⁻¹) = (cMin * cMin⁻¹) * (8 * 8⁻¹) by ac_rfl,
          Rat.mul_inv_cancel cMin (r_ne_gt hcMin), Rat.mul_inv_cancel 8 (by decide), Rat.one_mul]
      have h28 : (cMin / 8) * (2 * E_path + 4 * Δ2) = (cMin / 4) * (E_path + 2 * Δ2) := by
        have h2f : 2 * E_path + 4 * Δ2 = 2 * (E_path + 2 * Δ2) := by
          rw [Rat.mul_add, ← Rat.mul_assoc,
            show (2 : Rat) * 2 = 4 by
              change ((2 : Nat) : Rat) * ((2 : Nat) : Rat) = ((4 : Nat) : Rat)
              rw [← Rat.natCast_mul]]
        have hc8 : (cMin / 8) * 2 = cMin / 4 := by
          have h42 : (4 : Rat) * 2 = 8 := by
            change ((4 : Nat) : Rat) * ((2 : Nat) : Rat) = ((8 : Nat) : Rat)
            rw [← Rat.natCast_mul]
          have hm8 : (cMin / 8) * 2 * 4 = cMin := by
            rw [show cMin / 8 * 2 * 4 = cMin / 8 * (4 * 2) by ac_rfl, h42,
              r_div_mul_cancel (by decide : (8 : Rat) ≠ 0)]
          exact (Rat.mul_div_cancel (a := cMin / 8 * 2) (by decide : (4 : Rat) ≠ 0)).symm.trans
            (congrArg (· / 4) hm8)
        rw [h2f, ← Rat.mul_assoc, hc8]
      rw [Rat.mul_add, ← Rat.mul_assoc, h18, Rat.one_mul, h28]
    rwa [heq] at hm
  have hfin := r_tr hmul1 hpath2
  have hrearr := r_ar (c := h1 + -(a_ccd * ratSq (h1 - E_w))) hfin
  rw [show a_ccd * ratSq (h1 - E_w) + (h1 + -(a_ccd * ratSq (h1 - E_w))) = h1 by
        rw [show a_ccd * ratSq (h1 - E_w) + (h1 + -(a_ccd * ratSq (h1 - E_w))) =
            (a_ccd * ratSq (h1 - E_w) + -(a_ccd * ratSq (h1 - E_w))) + h1 by ac_rfl,
          Rat.add_neg_cancel, Rat.zero_add],
      show h0 - h1 + E_fl + (h1 + -(a_ccd * ratSq (h1 - E_w))) =
          h0 - a_ccd * ratSq (h1 - E_w) + E_fl by
        simp only [Rat.sub_eq_add_neg]
        rw [show h0 + -h1 + E_fl + (h1 + -(a_ccd * ratSq (h1 + -E_w))) =
            (-h1 + h1) + (h0 + -(a_ccd * ratSq (h1 + -E_w)) + E_fl) by ac_rfl,
          Rat.neg_add_cancel, Rat.zero_add]] at hrearr
  exact hrearr

end BwenProblem

/-! ## 3. Devolder–Glineur–Nesterov `(δ, L)`-Oracle Monotone Proximal Gradient (`<= std3`) -/

/-- **MAIN THEOREM 2 — Devolder–Glineur–Nesterov `(δ, L)`-Oracle Convergence (`<= std3`):**
Applies to ANY convex composite objective `F : RVec n → Rat` (covering non-strongly-convex
`BWEN` `ρ = 0`, `ELITIST_L12`, `GROUP_SGL_L2` with arbitrary `X_gᵀ X_g`, 1D Fused LASSO, SLOPE,
and `ℓ₁`-budgeted LASSO!).

If a monotone safeguarded proximal-gradient orbit `x : Nat → RVec n` satisfies the standard
3-point `(δ, L)`-inexact proximal inequality at every step `k`:
$$F(x_{k+1}) - F(x^*) \le \frac{L}{2}\big(\|x_k - x^*\|_2^2 - \|x_{k+1} - x^*\|_2^2\big) + \delta,$$
then for EVERY `K ≥ 1`, the literal `K`-th iterate achieves the **non-accumulating** bound:
$$F(x_K) - F(x^*) \le \frac{L \|x_0 - x^*\|_2^2}{2 K} + \delta!$$ -/
public theorem dgn_monotone_prox_grad_bound {n : Nat} (F : RVec n → Rat)
    (x : Nat → RVec n) (xStar : RVec n) {L delta : Rat} (hL : 0 ≤ L)
    (hmono : ∀ k, F (x (k + 1)) ≤ F (x k))
    (h3pt : ∀ k, F (x (k + 1)) - F xStar ≤
      (L / 2) * (normSq (vecSub (x k) xStar) - normSq (vecSub (x (k + 1)) xStar)) + delta)
    (K : Nat) (hK : 0 < K) :
    F (x K) - F xStar ≤ (L * normSq (vecSub (x 0) xStar)) / (2 * (K : Rat)) + delta := by
  have htele : ∀ m : Nat,
      (m : Rat) * (F (x m) - F xStar) ≤
        (L / 2) * (normSq (vecSub (x 0) xStar) - normSq (vecSub (x m) xStar)) +
        (m : Rat) * delta := by
    intro m
    induction m with
    | zero =>
      change (0 : Rat) * (F (x 0) - F xStar) ≤
        (L / 2) * (normSq (vecSub (x 0) xStar) - normSq (vecSub (x 0) xStar)) + (0 : Rat) * delta
      rw [Rat.zero_mul, Rat.zero_mul, Rat.sub_self, Rat.mul_zero, Rat.add_zero]; exact Rat.le_refl
    | succ m ih =>
      have hcast : ((m + 1 : Nat) : Rat) = (m : Rat) + 1 := by simp [Rat.natCast_add]
      rw [hcast]
      have hdec : (m : Rat) * (F (x (m + 1)) - F xStar) ≤ (m : Rat) * (F (x m) - F xStar) :=
        r_ml (r_sub_le (hmono m) Rat.le_refl) r_nn
      have hsum := r_add_le (r_tr hdec ih) (h3pt m)
      rw [Rat.add_mul, Rat.one_mul, Rat.add_mul (m : Rat) 1 delta, Rat.one_mul]
      rwa [show (L / 2) * (normSq (vecSub (x 0) xStar) - normSq (vecSub (x m) xStar)) +
            (m : Rat) * delta +
            ((L / 2) * (normSq (vecSub (x m) xStar) - normSq (vecSub (x (m + 1)) xStar)) + delta) =
          (L / 2) * (normSq (vecSub (x 0) xStar) - normSq (vecSub (x (m + 1)) xStar)) +
            ((m : Rat) * delta + delta) by
        rw [show (L / 2) * (normSq (vecSub (x 0) xStar) - normSq (vecSub (x m) xStar)) +
              (m : Rat) * delta +
              ((L / 2) * (normSq (vecSub (x m) xStar) - normSq (vecSub (x (m + 1)) xStar)) +
                delta) =
            ((L / 2) * (normSq (vecSub (x 0) xStar) - normSq (vecSub (x m) xStar)) +
              (L / 2) * (normSq (vecSub (x m) xStar) - normSq (vecSub (x (m + 1)) xStar))) +
            ((m : Rat) * delta + delta) by ac_rfl,
          ← Rat.mul_add,
          show normSq (vecSub (x 0) xStar) - normSq (vecSub (x m) xStar) +
              (normSq (vecSub (x m) xStar) - normSq (vecSub (x (m + 1)) xStar)) =
            normSq (vecSub (x 0) xStar) - normSq (vecSub (x (m + 1)) xStar) by
            simp only [Rat.sub_eq_add_neg]
            rw [show normSq (vecSub (x 0) xStar) + -normSq (vecSub (x m) xStar) +
                  (normSq (vecSub (x m) xStar) + -normSq (vecSub (x (m + 1)) xStar)) =
                (-normSq (vecSub (x m) xStar) + normSq (vecSub (x m) xStar)) +
                  (normSq (vecSub (x 0) xStar) + -normSq (vecSub (x (m + 1)) xStar)) by ac_rfl,
              Rat.neg_add_cancel, Rat.zero_add]]] at hsum
  have hKpos : (0 : Rat) < (K : Rat) := (Rat.natCast_lt_natCast).mpr hK
  have htK := htele K
  have hnn : 0 ≤ (L / 2) * normSq (vecSub (x K) xStar) :=
    r_mn (rat_div_nonneg hL (by decide)) (normSq_nonneg _)
  have hnum : (K : Rat) * (F (x K) - F xStar) ≤
      (L / 2) * normSq (vecSub (x 0) xStar) + (K : Rat) * delta := by
    rw [r_mul_sub (L / 2)] at htK
    have hsub := r_sub_le (Rat.le_refl (a := (L / 2) * normSq (vecSub (x 0) xStar))) hnn
    rw [Rat.sub_eq_add_neg _ 0, Rat.neg_zero, Rat.add_zero] at hsub
    exact r_tr htK (r_ar hsub)
  have hdiv := rat_div_le_div_of_nonneg_right hnum hKpos
  have hl : (K : Rat) * (F (x K) - F xStar) / (K : Rat) = F (x K) - F xStar := by
    rw [Rat.mul_comm, Rat.mul_div_cancel (r_ne_gt hKpos)]
  have hr : ((L / 2) * normSq (vecSub (x 0) xStar) + (K : Rat) * delta) / (K : Rat) =
      (L * normSq (vecSub (x 0) xStar)) / (2 * (K : Rat)) + delta := by
    have h2K : 2 * (K : Rat) ≠ 0 := r_ne_gt (rat_mul_pos (by decide) hKpos)
    rw [Rat.div_def, Rat.add_mul, ← Rat.div_def, ← Rat.div_def,
      Rat.mul_comm (K : Rat) delta, Rat.mul_div_cancel (r_ne_gt hKpos),
      show (L / 2) * normSq (vecSub (x 0) xStar) / (K : Rat) =
        (L * normSq (vecSub (x 0) xStar)) / (2 * (K : Rat)) by
        have hm : (L / 2) * normSq (vecSub (x 0) xStar) / (K : Rat) * (2 * (K : Rat)) =
            L * normSq (vecSub (x 0) xStar) := by
          rw [show (L / 2) * normSq (vecSub (x 0) xStar) / (K : Rat) * (2 * (K : Rat)) =
              ((L / 2) * normSq (vecSub (x 0) xStar) / (K : Rat) * (K : Rat)) * 2 by ac_rfl,
            r_div_mul_cancel (r_ne_gt hKpos),
            show (L / 2) * normSq (vecSub (x 0) xStar) * 2 =
              (L / 2 * 2) * normSq (vecSub (x 0) xStar) by ac_rfl,
            r_div_two_mul_two]
        rw [← hm, Rat.mul_div_cancel h2K]]
  rw [hl, hr] at hdiv; exact hdiv

/-- **Explicit Sublevel-Ball Diameter for Finite-Box `BWEN` (`<= std3`):**
For ANY finite-box `BWEN` instance (even when `λ_j = 0` and `ρ_j = 0`!), any two box-feasible
vectors `β, β*` satisfy `‖β - β*‖₂² ≤ ∑_j (hi j - lo j)²`! -/
public theorem bwen_box_diam_sq {m n : Nat} (P : BwenProblem m n) {β βstar : RVec n}
    (hβ : P.BoxFeas β) (hstar : P.BoxFeas βstar) :
    normSq (vecSub β βstar) ≤ finSum (fun j => ratSq (P.hi j - P.lo j)) := by
  unfold normSq vecSub
  refine finSum_le fun j => ?_
  have habs : (β j - βstar j).abs ≤ (P.hi j - P.lo j).abs := by
    have h1 := hβ j; have h2 := hstar j
    rw [rat_abs_eq (P.hi j - P.lo j), ite_eq_left (r_sub_nn (P.hbox j)), rat_abs_le_iff]
    exact ⟨by have hlo := r_sub_le h1.1 h2.2; rwa [r_neg_sub], r_sub_le h1.2 h2.1⟩
  exact rat_sq_le_sq_of_abs_le habs

/-- **Explicit Coercivity Sublevel-Ball Diameter for Elitist / Exclusive LASSO (`<= std3`):**
If `½‖y - Xβ‖₂² + (λ_min / 2) ∑_g (∑_{j ∈ g} |β_j|)² ≤ ½‖y‖₂²`, then `‖β‖₂² ≤ ‖y‖₂² / λ_min`! -/
public theorem elitist_sublevel_normSq_le {n : Nat} {lamMin ySq : Rat}
    (hlam : 0 < lamMin) (β : RVec n)
    (hsub : (lamMin / 2) * normSq β ≤ (1 / 2) * ySq) :
    normSq β ≤ ySq / lamMin := by
  rw [rat_le_div_iff hlam]
  have hm := r_ml hsub (by decide : (0 : Rat) ≤ 2)
  rwa [← Rat.mul_assoc, ← Rat.mul_assoc, Rat.mul_comm 2 (lamMin / 2), r_div_two_mul_two,
    Rat.mul_comm 2 (1 / 2), r_half_mul_two, Rat.one_mul, Rat.mul_comm lamMin] at hm

/-! ## 4. Guarded Coordinate Descent Reciprocal Bound for Non-Strongly-Convex `BWEN` (`ρ = 0`) -/

/-- **MAIN THEOREM 3 — Guarded Coordinate Descent Reciprocal Convergence for `BWEN` (`<= std3`):**
Given a `BWEN` instance (even with `ρ = 0` and rank-deficient `X`!) with coordinate-gain modulus
`a > 0` (`∀ β, a * (P.obj β - P.obj β*)² ≤ dmax β`), if every guarded coordinate step achieves
`s * dmax β - E ≤ d ≤ Dhat` with error budget `2 * E ≤ s * a * eps²`, then the literal `N`-th
guarded iterate achieves `P.obj β_N - P.obj β* ≤ eps` for `N ≥ (1/eps - 1/H0) / (s * a / 2)`! -/
public theorem bwen_guarded_cd_last_iterate_le
    (h : Nat → Rat) {s E a H0 eps : Rat} {N : Nat}
    (hs : 0 < s) (ha : 0 < a) (heps : 0 < eps) (hH0 : h 0 ≤ H0)
    (hbudget : 2 * E ≤ s * a * ratSq eps)
    (dmax Dhat d : Nat → Rat)
    (hgap : ∀ k, a * ratSq (h k) ≤ dmax k)
    (hlower : ∀ k, s * dmax k - E ≤ d k)
    (hupper : ∀ k, d k ≤ Dhat k)
    (hnext : ∀ k, h (k + 1) = guardNext (d k) (h k) (h k - Dhat k))
    (hfuel : H0 ≤ eps ∨ (1 / eps - 1 / H0) / (s * a / 2) ≤ (N : Rat)) :
    h N ≤ eps := by
  have hb : 0 < s * a / 2 := rat_div_pos (rat_mul_pos hs ha) (by decide)
  have hmono : ∀ k, h (k + 1) ≤ h k := fun k => by
    rw [hnext k]; exact guardNext_le_old rfl (hupper k)
  have hstep : ∀ k, eps < h k → h (k + 1) ≤ h k - (s * a / 2) * ratSq (h k) := by
    intro k habove
    have hd_ge := guard_decrease_ge_half_quad (hlower k) hs ha (hgap k) heps hbudget habove
    have hd_nn : 0 ≤ d k := r_tr (r_mn (Rat.le_of_lt hb) (ratSq_nonneg _)) hd_ge
    rw [hnext k]
    have hacc := guardNext_accepted_le (h := h k) (hProp := h k - Dhat k) rfl hd_nn (hupper k)
    exact r_tr hacc (r_sub_le Rat.le_refl hd_ge)
  exact reciprocal_last_iterate_le h hmono heps hb hH0 hstep hfuel

/-! ## 5. Static A Priori Regime (`BwenBoxRegime`) & Computable Iteration Bounds -/

/-- Computable nonnegative ceiling of a rational `r : Rat` as `Nat`. -/
@[expose] public def ratCeilNat (r : Rat) : Nat :=
  if r.num ≤ 0 then 0 else (r.num.toNat + r.den - 1) / r.den

public theorem rat_le_ratCeilNat (r : Rat) : r ≤ (ratCeilNat r : Rat) := by
  have hEq : r = (r.num : Rat) / (r.den : Rat) := by
    conv => lhs; rw [← Rat.num_divInt_den r, Rat.divInt_eq_div, Rat.intCast_natCast]
  unfold ratCeilNat
  by_cases hle : r.num ≤ 0
  · simp only [hle, ↓reduceIte]
    have hden : (0 : Rat) < (r.den : Rat) := Rat.natCast_pos.mpr r.den_pos
    have hnum : (r.num : Rat) ≤ 0 := by exact_mod_cast hle
    conv => lhs; rw [hEq]
    rw [rat_div_le_iff hden]
    change (r.num : Rat) ≤ (0 : Rat) * (r.den : Rat)
    rw [Rat.zero_mul]; exact hnum
  · simp only [hle, ↓reduceIte]
    have hpos : 0 < r.num := Int.lt_of_not_ge hle
    have hdenPos : 0 < r.den := r.den_pos
    have hdenR : (0 : Rat) < (r.den : Rat) := Rat.natCast_pos.mpr hdenPos
    have hdiv : r.num.toNat ≤ ((r.num.toNat + r.den - 1) / r.den) * r.den := by
      have hdm := Nat.div_add_mod (r.num.toNat + r.den - 1) r.den
      have hmlt := Nat.mod_lt (r.num.toNat + r.den - 1) hdenPos
      have hmod_le : (r.num.toNat + r.den - 1) % r.den ≤ r.den - 1 := Nat.le_sub_one_of_lt hmlt
      have hsum_le : r.num.toNat + (r.den - 1) ≤
          ((r.num.toNat + r.den - 1) / r.den) * r.den + (r.den - 1) := by
        calc r.num.toNat + (r.den - 1)
            = r.num.toNat + r.den - 1 := (Nat.add_sub_assoc hdenPos _).symm
          _ = r.den * ((r.num.toNat + r.den - 1) / r.den) +
                (r.num.toNat + r.den - 1) % r.den := hdm.symm
          _ = ((r.num.toNat + r.den - 1) / r.den) * r.den +
                (r.num.toNat + r.den - 1) % r.den := by rw [Nat.mul_comm]
          _ ≤ ((r.num.toNat + r.den - 1) / r.den) * r.den + (r.den - 1) :=
                Nat.add_le_add_left hmod_le _
      exact Nat.le_of_add_le_add_right hsum_le
    have hdivR : (r.num : Rat) ≤
        (((r.num.toNat + r.den - 1) / r.den : Nat) : Rat) * (r.den : Rat) := by
      have hc := Rat.natCast_le_natCast.mpr hdiv
      rw [Rat.natCast_mul] at hc
      have hnr : ((r.num.toNat : Nat) : Rat) = (r.num : Rat) := by
        rw [← Rat.intCast_natCast, Int.toNat_of_nonneg (Int.le_of_lt hpos)]
      rwa [hnr] at hc
    conv => lhs; rw [hEq]
    rw [rat_div_le_iff hdenR]
    exact hdivR

/-- Exact a priori cycle contraction ratio `c = 4 p L² / ρMin²` and `q = c / (1 + c)`. -/
@[expose] public def bwenCycleRatioC (p : Nat) (ρMin L : Rat) : Rat :=
  (4 * (p : Rat) * ratSq L) / ratSq ρMin

@[expose] public def bwenCycleFactorQ (p : Nat) (ρMin L : Rat) : Rat :=
  let c := bwenCycleRatioC p ρMin L
  c / (1 + c)

/-- Curvature-aware cycle contraction ratio `c' = 4 p L² / (ρMin * cMin)` and `q' = c' / (1 + c')`
valid whenever `0 < ρMin ≤ cMin` (`q' ≤ q` with the same asymptotic floor `E_cyc / (1 - q)`). -/
@[expose] public def bwenCycleRatioCCurv (p : Nat) (ρMin cMin L : Rat) : Rat :=
  (4 * (p : Rat) * ratSq L) / (ρMin * cMin)

@[expose] public def bwenCycleFactorQCurv (p : Nat) (ρMin cMin L : Rat) : Rat :=
  let c := bwenCycleRatioCCurv p ρMin cMin L
  c / (1 + c)

/-- **Computable A Priori Iteration Bound `K(tol) : Nat` (`ρMin > 0`, `<= std3`):**
For any Tier-1 `BwenProblem` with `ρMin > 0`, `CorrelationLipschitz L`, per-cycle rounding floor
`E_cyc`, initial suboptimality `H0`, and target `tol > E_cyc / (1 - q)`, guarantees
`q^K * H0 + E_cyc / (1 - q) ≤ tol` for every `K ≥ bwenCodeIterBound ...` covering cycles! -/
@[expose] public def bwenCodeIterBound (p : Nat) (ρMin L E_cyc H0 tol : Rat) : Nat :=
  let c := bwenCycleRatioC p ρMin L
  let q := bwenCycleFactorQ p ρMin L
  let margin := tol - E_cyc / (1 - q)
  if margin ≤ 0 || H0 ≤ margin then 0
  else max 1 (ratCeilNat (c * (H0 / margin)))

/-- Static a priori box, magnitude, curvature, and no-overflow bounds for Tier-1 `BwenProblem`. -/
public structure BwenBoxRegime {n p : Nat} (B : BwenProblem n p) where
  M_X : Rat
  M_y : Rat
  M_β : Rat
  M_lam : Rat
  M_ρ : Rat
  cMin : Rat
  ρMin : Rat
  L : Rat
  hMX : 0 ≤ M_X
  hMy : 0 ≤ M_y
  hMβ : 0 ≤ M_β
  hMlam : 0 ≤ M_lam
  hMρ : 0 ≤ M_ρ
  hcMinPos : 0 < cMin
  hρMinNN : 0 ≤ ρMin
  hX : ∀ i j, (B.X i j).abs ≤ M_X
  hy : ∀ i, (B.y i).abs ≤ M_y
  hbox : ∀ j, (B.lo j).abs ≤ M_β ∧ (B.hi j).abs ≤ M_β
  hlamNN : ∀ j, 0 ≤ B.lamPos j ∧ 0 ≤ B.lamNeg j
  hlam : ∀ j, B.lamPos j ≤ M_lam ∧ B.lamNeg j ≤ M_lam
  hrhoHi : ∀ j, B.rho j ≤ M_ρ
  hrhoLo : ∀ j, ρMin ≤ B.rho j
  hcurvLo : ∀ j, cMin ≤ B.curv j
  hLip : B.CorrelationLipschitz L
  hDims : 1 ≤ n ∧ n ≤ bwenMaxDim ∧ 1 ≤ p ∧ p ≤ bwenMaxDim
  /-- A priori no-overflow envelope (`> 175` bits below `ivMaxFinP > 2^1023`). -/
  hNoOverflow :
    M_X ≤ pow2Z 200 ∧ M_y ≤ pow2Z 200 ∧ M_β ≤ pow2Z 200 ∧
    M_lam ≤ pow2Z 200 ∧ M_ρ ≤ pow2Z 200 ∧ pow2Z (-200) ≤ cMin ∧
    (2 * (n : Rat) * (n : Rat) * u64 * ratSq M_X + 2 * (n : Rat) * eta64 ≤ cMin / 2)

namespace BwenBoxRegime

variable {n p : Nat} {B : BwenProblem n p} (R : BwenBoxRegime B)

@[expose] public def M_r : Rat := R.M_y + (p : Rat) * R.M_X * R.M_β

@[expose] public def c_max : Rat := (n : Rat) * ratSq R.M_X + R.M_ρ

@[expose] public def M_g : Rat :=
  (n : Rat) * ratSq R.M_X * R.M_β + (n : Rat) * R.M_X * R.M_r

@[expose] public def G_1 : Rat := (n : Rat) * R.M_X * R.M_r + R.M_lam + R.M_ρ * R.M_β

@[expose] public def δ_r0 : Rat := 2 * (p : Rat) * u64 * R.M_r + 2 * (p : Rat) * eta64

@[expose] public def δ_rMax : Rat := 12 * (p : Rat) * u64 * R.M_r + 6 * (p : Rat) * eta64

@[expose] public def M_rHat : Rat := R.M_r + R.δ_rMax

@[expose] public def δ_col : Rat :=
  2 * (n : Rat) * (n : Rat) * u64 * ratSq R.M_X + 2 * (n : Rat) * eta64

@[expose] public def δ_a : Rat := (1 + u64) * R.δ_col + u64 * R.c_max

@[expose] public def δ_dot : Rat :=
  2 * (n : Rat) * (n : Rat) * u64 * R.M_X * R.M_rHat + 2 * (n : Rat) * eta64

@[expose] public def δ_drift : Rat := (n : Rat) * R.M_X * R.δ_rMax

@[expose] public def δ_diag : Rat :=
  (1 + u64) * R.δ_col * R.M_β + u64 * (n : Rat) * ratSq R.M_X * R.M_β + eta64

@[expose] public def δ_c : Rat :=
  (1 + u64) * (R.δ_dot + R.δ_drift + R.δ_diag) + u64 * R.M_g

@[expose] public def aMin : Rat := if 0 < R.ρMin then R.ρMin / 2 else R.cMin / 4

@[expose] public def ε_coord : Rat :=
  ((2 + u64) * u64 * (R.M_g + R.δ_c) + R.δ_c) / R.aMin +
  (R.M_g * R.δ_a) / (R.aMin * R.cMin) + eta64

@[expose] public def Δ2_bd : Rat := (p : Rat) * ratSq R.ε_coord

@[expose] public def E_step : Rat := (R.c_max / 2) * ratSq R.ε_coord + R.G_1 * R.ε_coord

@[expose] public def E_path : Rat :=
  (p : Rat) * ((4 / R.cMin) * R.E_step + 2 * ratSq R.ε_coord)

@[expose] public def E_w : Rat :=
  ((p : Rat) * ((n : Rat) * (p : Rat) * ratSq R.M_X + R.M_ρ) / 2) * ratSq R.ε_coord +
  (p : Rat) * R.G_1 * R.ε_coord

@[expose] public def E_cyc : Rat :=
  (R.E_w + ((p : Rat) * ratSq R.L / R.ρMin) * (R.E_path + 4 * R.Δ2_bd)) /
    (1 + bwenCycleRatioC p R.ρMin R.L)

@[expose] public def E_cyc_curv : Rat :=
  (R.E_w + ((p : Rat) * ratSq R.L / R.ρMin) * (R.E_path + 4 * R.Δ2_bd)) /
    (1 + bwenCycleRatioCCurv p R.ρMin R.cMin R.L)

@[expose] public def D_box2 {n p : Nat} {B : BwenProblem n p} (_R : BwenBoxRegime B) : Rat :=
  finSum (fun j : Fin p => ratSq (B.hi j - B.lo j))

@[expose] public def a_ccd : Rat := R.cMin / (8 * (p : Rat) * ratSq R.L * R.D_box2)

@[expose] public def E_floor_rho0 : Rat := (R.cMin / 4) * (R.E_path + 2 * R.Δ2_bd)

public theorem boxFeas_abs_le {β : RVec p} (hβ : B.BoxFeas β) (j : Fin p) :
    (β j).abs ≤ R.M_β := by
  have ⟨hlo, hhi⟩ := hβ j
  have ⟨hloA, hhiA⟩ := R.hbox j
  rw [rat_abs_le_iff] at hloA hhiA ⊢
  exact ⟨r_tr hloA.1 hlo, r_tr hhi hhiA.2⟩

public theorem M_r_nonneg : 0 ≤ R.M_r :=
  r_an R.hMy (r_mn (r_mn r_nn R.hMX) R.hMβ)

public theorem c_max_nonneg : 0 ≤ R.c_max :=
  r_an (r_mn r_nn (ratSq_nonneg R.M_X)) R.hMρ

public theorem M_g_nonneg : 0 ≤ R.M_g :=
  r_an (r_mn (r_mn r_nn (ratSq_nonneg R.M_X)) R.hMβ) (r_mn (r_mn r_nn R.hMX) R.M_r_nonneg)

public theorem G_1_nonneg : 0 ≤ R.G_1 :=
  r_an (r_an (r_mn (r_mn r_nn R.hMX) R.M_r_nonneg) R.hMlam) (r_mn R.hMρ R.hMβ)

public theorem δ_r0_nonneg : 0 ≤ R.δ_r0 :=
  r_an (r_mn (r_mn (r_mn (by decide) r_nn) (Rat.le_of_lt u64_pos)) R.M_r_nonneg)
    (r_mn (r_mn (by decide) r_nn) (Rat.le_of_lt eta64_pos))

public theorem δ_rMax_nonneg : 0 ≤ R.δ_rMax :=
  r_an (r_mn (r_mn (r_mn (by decide) r_nn) (Rat.le_of_lt u64_pos)) R.M_r_nonneg)
    (r_mn (r_mn (by decide) r_nn) (Rat.le_of_lt eta64_pos))

public theorem M_rHat_nonneg : 0 ≤ R.M_rHat :=
  r_an R.M_r_nonneg R.δ_rMax_nonneg

public theorem δ_col_nonneg : 0 ≤ R.δ_col :=
  r_an (r_mn (r_mn (r_mn (r_mn (by decide) r_nn) r_nn) (Rat.le_of_lt u64_pos))
      (ratSq_nonneg R.M_X))
    (r_mn (r_mn (by decide) r_nn) (Rat.le_of_lt eta64_pos))

public theorem δ_a_nonneg : 0 ≤ R.δ_a :=
  r_an (r_mn (r_an (by decide) (Rat.le_of_lt u64_pos)) R.δ_col_nonneg)
    (r_mn (Rat.le_of_lt u64_pos) R.c_max_nonneg)

public theorem δ_c_nonneg : 0 ≤ R.δ_c := by
  unfold δ_c δ_dot δ_drift δ_diag
  have h1u : 0 ≤ 1 + u64 := r_an (by decide) (Rat.le_of_lt u64_pos)
  have hdot : 0 ≤ 2 * (n : Rat) * (n : Rat) * u64 * R.M_X * R.M_rHat + 2 * (n : Rat) * eta64 :=
    r_an (r_mn (r_mn (r_mn (r_mn (r_mn (by decide) r_nn) r_nn) (Rat.le_of_lt u64_pos)) R.hMX)
      R.M_rHat_nonneg) (r_mn (r_mn (by decide) r_nn) (Rat.le_of_lt eta64_pos))
  have hdrift : 0 ≤ (n : Rat) * R.M_X * R.δ_rMax := r_mn (r_mn r_nn R.hMX) R.δ_rMax_nonneg
  have hdiag : 0 ≤ (1 + u64) * R.δ_col * R.M_β + u64 * (n : Rat) * ratSq R.M_X * R.M_β + eta64 :=
    r_an (r_an (r_mn (r_mn h1u R.δ_col_nonneg) R.hMβ)
      (r_mn (r_mn (r_mn (Rat.le_of_lt u64_pos) r_nn) (ratSq_nonneg R.M_X)) R.hMβ))
      (Rat.le_of_lt eta64_pos)
  exact r_an (r_mn h1u (r_an (r_an hdot hdrift) hdiag)) (r_mn (Rat.le_of_lt u64_pos) R.M_g_nonneg)

public theorem aMin_pos : 0 < R.aMin := by
  unfold aMin; split
  · rename_i h; exact rat_div_pos h (by decide)
  · exact rat_div_pos R.hcMinPos (by decide)

public theorem ε_coord_nonneg : 0 ≤ R.ε_coord := by
  unfold ε_coord
  have h2u : 0 ≤ (2 + u64) * u64 :=
    r_mn (r_an (by decide) (Rat.le_of_lt u64_pos)) (Rat.le_of_lt u64_pos)
  have h2 := rat_div_nonneg (r_an (r_mn h2u (r_an R.M_g_nonneg R.δ_c_nonneg)) R.δ_c_nonneg)
    R.aMin_pos
  have h3 := rat_div_nonneg (r_mn R.M_g_nonneg R.δ_a_nonneg) (rat_mul_pos R.aMin_pos R.hcMinPos)
  exact r_an (r_an h2 h3) (Rat.le_of_lt eta64_pos)

public theorem Δ2_bd_nonneg : 0 ≤ R.Δ2_bd := r_mn r_nn (ratSq_nonneg R.ε_coord)

public theorem E_step_nonneg : 0 ≤ R.E_step :=
  r_an (r_mn (rat_div_nonneg R.c_max_nonneg (by decide)) (ratSq_nonneg R.ε_coord))
    (r_mn R.G_1_nonneg R.ε_coord_nonneg)

public theorem E_path_nonneg : 0 ≤ R.E_path :=
  r_mn r_nn (r_an (r_mn (rat_div_nonneg (by decide) R.hcMinPos) R.E_step_nonneg)
    (r_mn (by decide) (ratSq_nonneg R.ε_coord)))

public theorem E_w_nonneg : 0 ≤ R.E_w :=
  r_an (r_mn (rat_div_nonneg (r_mn r_nn (r_an (r_mn (r_mn r_nn r_nn) (ratSq_nonneg R.M_X)) R.hMρ))
      (by decide)) (ratSq_nonneg R.ε_coord))
    (r_mn (r_mn r_nn R.G_1_nonneg) R.ε_coord_nonneg)

public theorem E_cyc_nonneg (hρPos : 0 < R.ρMin) : 0 ≤ R.E_cyc := by
  unfold E_cyc bwenCycleRatioC
  have hcNN : 0 ≤ (4 * (p : Rat) * ratSq R.L) / ratSq R.ρMin :=
    rat_div_nonneg (r_mn (r_mn (by decide) r_nn) (ratSq_nonneg R.L)) (rat_mul_pos hρPos hρPos)
  have hnum : 0 ≤ R.E_w + ((p : Rat) * ratSq R.L / R.ρMin) * (R.E_path + 4 * R.Δ2_bd) :=
    r_an R.E_w_nonneg (r_mn (rat_div_nonneg (r_mn r_nn (ratSq_nonneg R.L)) hρPos)
      (r_an R.E_path_nonneg (r_mn (by decide) R.Δ2_bd_nonneg)))
  exact rat_div_nonneg hnum (r_lt_le (by decide : (0 : Rat) < 1) (r_le_add_r hcNN))

public theorem a_ccd_pos (hDboxPos : 0 < R.D_box2) (hLpos : 0 < R.L) : 0 < R.a_ccd := by
  unfold a_ccd
  have hpPos : (0 : Rat) < (p : Rat) :=
    Rat.natCast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one R.hDims.2.2.1)
  have hden := rat_mul_pos (rat_mul_pos (rat_mul_pos (by decide : (0 : Rat) < 8) hpPos)
    (rat_mul_pos hLpos hLpos)) hDboxPos
  exact rat_div_pos R.hcMinPos hden

public theorem bwenCycleFactorQCurv_le {ρMin cMin L : Rat} (p : Nat)
    (hρ : 0 < ρMin) (hρLe : ρMin ≤ cMin) :
    0 ≤ bwenCycleFactorQCurv p ρMin cMin L ∧
    bwenCycleFactorQCurv p ρMin cMin L ≤ bwenCycleFactorQ p ρMin L ∧
    bwenCycleFactorQ p ρMin L < 1 := by
  have hcMin : 0 < cMin := r_lt_le hρ hρLe
  let c' := bwenCycleRatioCCurv p ρMin cMin L
  let c := bwenCycleRatioC p ρMin L
  have hnumNN : 0 ≤ 4 * (p : Rat) * ratSq L := r_mn (r_mn (by decide) r_nn) (ratSq_nonneg L)
  have hden1 : 0 < ratSq ρMin := rat_mul_pos hρ hρ
  have hden2 : 0 < ρMin * cMin := rat_mul_pos hρ hcMin
  have hdenLe : ratSq ρMin ≤ ρMin * cMin := by
    unfold ratSq; exact r_ml hρLe (Rat.le_of_lt hρ)
  have hc'NN : 0 ≤ c' := rat_div_nonneg hnumNN hden2
  have hcNN : 0 ≤ c := rat_div_nonneg hnumNN hden1
  have hc'Le : c' ≤ c := by
    dsimp only [c', c, bwenCycleRatioCCurv, bwenCycleRatioC]
    have hm := r_ml (rat_one_div_le_one_div hden1 hdenLe) hnumNN
    rwa [Rat.div_def 1, Rat.div_def 1, Rat.one_mul, Rat.one_mul, ← Rat.div_def, ← Rat.div_def] at hm
  have h1c' : 0 < 1 + c' := r_lt_le (by decide : (0 : Rat) < 1) (r_le_add_r hc'NN)
  have h1c : 0 < 1 + c := r_lt_le (by decide : (0 : Rat) < 1) (r_le_add_r hcNN)
  refine ⟨rat_div_nonneg hc'NN h1c', ?_, ?_⟩
  · change c' / (1 + c') ≤ c / (1 + c)
    rw [rat_div_le_iff h1c']
    have h1 : c' * (1 + c) ≤ c * (1 + c') := by
      rw [Rat.mul_add, Rat.mul_add, Rat.mul_one, Rat.mul_one, Rat.mul_comm c c']
      exact r_ar hc'Le
    have hdiv := rat_div_le_div_of_nonneg_right h1 h1c
    rwa [Rat.mul_div_cancel (r_ne_gt h1c),
      show c * (1 + c') / (1 + c) = c / (1 + c) * (1 + c') by
        rw [Rat.div_def, Rat.div_def]; ac_rfl] at hdiv
  · change c / (1 + c) < 1
    refine Rat.not_le.mp fun hle => ?_
    have hm := r_mr hle (Rat.le_of_lt h1c)
    rw [Rat.one_mul, r_div_mul_cancel (r_ne_gt h1c)] at hm
    have h2 := r_ar (c := -c) hm
    rw [Rat.add_neg_cancel, Rat.add_assoc, Rat.add_neg_cancel, Rat.add_zero] at h2
    exact r_not_le (by decide : (0 : Rat) < 1) h2

public theorem E_cyc_curv_floor_eq (hρPos : 0 < R.ρMin) :
    R.E_cyc_curv / (1 - bwenCycleFactorQCurv p R.ρMin R.cMin R.L) =
      R.E_cyc / (1 - bwenCycleFactorQ p R.ρMin R.L) := by
  let c' := bwenCycleRatioCCurv p R.ρMin R.cMin R.L
  let c := bwenCycleRatioC p R.ρMin R.L
  let num := R.E_w + ((p : Rat) * ratSq R.L / R.ρMin) * (R.E_path + 4 * R.Δ2_bd)
  have hc'NN : 0 ≤ c' := rat_div_nonneg
    (r_mn (r_mn (by decide) r_nn) (ratSq_nonneg R.L)) (rat_mul_pos hρPos R.hcMinPos)
  have hcNN : 0 ≤ c := rat_div_nonneg
    (r_mn (r_mn (by decide) r_nn) (ratSq_nonneg R.L)) (rat_mul_pos hρPos hρPos)
  have h1c' : 1 + c' ≠ 0 := r_ne_gt (r_lt_le (by decide : (0 : Rat) < 1) (r_le_add_r hc'NN))
  have h1c : 1 + c ≠ 0 := r_ne_gt (r_lt_le (by decide : (0 : Rat) < 1) (r_le_add_r hcNN))
  have hdiv_inv : ∀ d : Rat, d ≠ 0 → (num / d) / (1 / d) = num := fun d hd => by
    have hinv : (1 / d) ≠ 0 := fun h => by
      have hm := congrArg (· * d) h
      rw [r_div_mul_cancel hd, Rat.zero_mul] at hm
      exact (by decide : (1 : Rat) ≠ 0) hm
    have hm : num * (1 / d) = num / d := by rw [Rat.div_def, Rat.div_def, Rat.one_mul]
    exact (congrArg (· / (1 / d)) hm.symm).trans (Rat.mul_div_cancel hinv)
  change (num / (1 + c')) / (1 - c' / (1 + c')) = (num / (1 + c)) / (1 - c / (1 + c))
  rw [r_one_sub_div_add h1c', r_one_sub_div_add h1c, hdiv_inv (1 + c') h1c', hdiv_inv (1 + c) h1c]

end BwenBoxRegime

/-- Single-step induction helper for a tighter contraction factor `0 ≤ q' ≤ q < 1` sharing the
same asymptotic floor `E' / (1 - q') = F` (used to relax `R.cMin = R.ρMin` to `R.ρMin ≤ R.cMin`). -/
public theorem contractive_floor_step_of_le_q {q' q E' F H0 x y : Rat} {k : Nat}
    (hq'0 : 0 ≤ q') (hq'Le : q' ≤ q) (hq1 : q < 1) (hH0nn : 0 ≤ H0)
    (hFloor : E' / (1 - q') = F)
    (hx : x ≤ ratPow q k * H0 + F) (hstep : y ≤ q' * x + E') :
    y ≤ ratPow q (k + 1) * H0 + F := by
  have hq0 : 0 ≤ q := r_tr hq'0 hq'Le
  have hq'1 : q' < 1 := r_lt_of_not_le fun h => r_not_le hq1 (r_tr h hq'Le)
  have h1q' : 1 - q' ≠ 0 := r_ne_gt (r_sub_pos hq'1)
  have hE' : E' = (1 - q') * F := by
    have hm := congrArg (· * (1 - q')) hFloor
    rw [r_div_mul_cancel h1q', Rat.mul_comm] at hm; exact hm
  have hpowNN : 0 ≤ ratPow q k * H0 := r_mn (ratPow_nonneg hq0 k) hH0nn
  have hmul1 := r_ml hx hq'0
  have hmul2 := r_mr hq'Le hpowNN
  rw [ratPow_succ, Rat.mul_assoc]
  have h1 := r_tr hstep (r_ar hmul1)
  rw [Rat.mul_add, hE', Rat.add_assoc, ← Rat.add_mul,
    show q' + (1 - q') = 1 by
      rw [Rat.add_comm, r_sub_add_cancel], Rat.one_mul] at h1
  exact r_tr h1 (r_ar hmul2)

/-- **Computable A Priori Reciprocal Iteration Bound `K(tol) : Nat` (`ρ = 0`, `<= std3`):**
For any finite-box `BwenProblem` with static regime `R` (`cMin > 0`, even when `ρ = 0`!),
initial suboptimality `0 < H0`, and target `0 < tol`, guarantees `h_K ≤ tol` via
`RateGuard.reciprocal_trapping_last_iterate_le` for every `K ≥ bwenCodeIterBoundRho0 R H0 tol`! -/
@[expose] public def bwenCodeIterBoundRho0 {n p : Nat} {B : BwenProblem n p}
    (R : BwenBoxRegime B) (H0 tol : Rat) : Nat :=
  let b_eff := if 1 / H0 ≤ (5 / 32) * R.a_ccd then 1 / H0 else (5 / 32) * R.a_ccd
  if H0 ≤ tol then 0
  else max 1 (ratCeilNat ((1 / tol - 1 / H0) / b_eff))

/-- Direct hitting-time consequence of `bwenCodeIterBound` for `contractive_floor_step`. -/
public theorem bwenCodeIterBound_hit {p : Nat} {ρMin L E_cyc H0 tol : Rat} {K : Nat}
    (hρ : 0 < ρMin) (hH0nn : 0 ≤ H0)
    (hFloor : E_cyc / (1 - bwenCycleFactorQ p ρMin L) < tol)
    (hK : bwenCodeIterBound p ρMin L E_cyc H0 tol ≤ K) :
    ratPow (bwenCycleFactorQ p ρMin L) K * H0 + E_cyc / (1 - bwenCycleFactorQ p ρMin L) ≤ tol := by
  let c := bwenCycleRatioC p ρMin L
  let q := bwenCycleFactorQ p ρMin L
  change ratPow q K * H0 + E_cyc / (1 - q) ≤ tol
  have hcNN : 0 ≤ c := rat_div_nonneg
    (r_mn (r_mn (by decide) r_nn) (ratSq_nonneg L)) (rat_mul_pos hρ hρ)
  have h1cPos : 0 < 1 + c := r_lt_le (by decide : (0 : Rat) < 1) (r_le_add_r hcNN)
  have hq0 : 0 ≤ q := rat_div_nonneg hcNN h1cPos
  have hq1 : q < 1 := by
    dsimp only [q, bwenCycleFactorQ]
    refine Rat.not_le.mp fun hle => ?_
    have hm := r_mr hle (Rat.le_of_lt h1cPos)
    rw [Rat.one_mul, r_div_mul_cancel (r_ne_gt h1cPos)] at hm
    have h2 := r_ar (c := -c) hm
    rw [Rat.add_neg_cancel, Rat.add_assoc, Rat.add_neg_cancel, Rat.add_zero] at h2
    exact r_not_le (by decide : (0 : Rat) < 1) h2
  have hMarginPos : 0 < tol - E_cyc / (1 - q) := r_sub_pos hFloor
  by_cases hSmall : H0 ≤ tol - E_cyc / (1 - q)
  · have hqLe1 := ratPow_le_one hq0 (Rat.le_of_lt hq1) K
    have h2 := r_mr hqLe1 hH0nn; rw [Rat.one_mul] at h2
    have h3 := r_ar (c := E_cyc / (1 - q)) (r_tr h2 hSmall)
    rwa [r_sub_add_cancel] at h3
  · have hK' : (if (tol - E_cyc / (1 - q) ≤ 0 || H0 ≤ tol - E_cyc / (1 - q)) then 0
        else max 1 (ratCeilNat (c * (H0 / (tol - E_cyc / (1 - q)))))) ≤ K := hK
    have hnot1 : ¬(tol - E_cyc / (1 - q) ≤ 0) := r_not_le hMarginPos
    simp only [hnot1, hSmall, decide_false, Bool.or_false, Bool.false_eq_true, ↓reduceIte] at hK'
    by_cases hc0 : c = 0
    · have hqZ : q = 0 := by
        have hqe : q = c / (1 + c) := rfl
        rw [hqe, hc0, Rat.div_def, Rat.zero_mul]
      cases K with
      | zero => exact absurd (Nat.le_trans (Nat.le_max_left 1 _) hK') (Nat.not_succ_le_zero 0)
      | succ k =>
        rw [ratPow_succ]
        have hz : q * ratPow q k * H0 = 0 := by rw [hqZ, Rat.zero_mul, Rat.zero_mul]
        rw [hz, Rat.zero_add]; exact Rat.le_of_lt hFloor
    · have hcPos : 0 < c := r_lt_of_not_le fun hle => hc0 (Rat.le_antisymm hle hcNN)
      have hqPos : 0 < q := rat_div_pos hcPos h1cPos
      have hBern := ratPow_le_inv_bernoulli hqPos hq1 K
      have h1q_q : (1 - q) / q = 1 / c := by
        have h1q : 1 - q = 1 / (1 + c) := r_one_sub_div_add (r_ne_gt h1cPos)
        rw [h1q]
        have hm : (1 / c) * q = 1 / (1 + c) := by
          change (1 / c) * (c / (1 + c)) = 1 / (1 + c)
          rw [Rat.div_def 1 c, Rat.div_def c, Rat.div_def 1 (1 + c), Rat.one_mul, Rat.one_mul,
            ← Rat.mul_assoc, Rat.inv_mul_cancel c (r_ne_gt hcPos), Rat.one_mul]
        exact (congrArg (· / q) hm.symm).trans (Rat.mul_div_cancel (r_ne_gt hqPos))
      rw [h1q_q] at hBern
      have hK_ge : c * (H0 / (tol - E_cyc / (1 - q))) ≤ (K : Rat) :=
        r_tr (rat_le_ratCeilNat _)
          (Rat.natCast_le_natCast.mpr (Nat.le_trans (Nat.le_max_right _ _) hK'))
      have hdenGe : H0 / (tol - E_cyc / (1 - q)) ≤ 1 + (K : Rat) * (1 / c) := by
        have h1 := rat_div_le_div_of_nonneg_right hK_ge hcPos
        rw [Rat.mul_comm c, Rat.mul_div_cancel (r_ne_gt hcPos),
          show (K : Rat) / c = (K : Rat) * (1 / c) by
            rw [Rat.div_def, Rat.div_def, Rat.one_mul]] at h1
        exact r_tr h1 (r_le_add_l (by decide : (0 : Rat) ≤ 1))
      have hH0Pos : 0 < H0 := r_lt_le hMarginPos (Rat.le_of_lt (r_lt_of_not_le hSmall))
      have hinv := rat_one_div_le_one_div (rat_div_pos hH0Pos hMarginPos) hdenGe
      have hinvEq : 1 / (H0 / (tol - E_cyc / (1 - q))) = (tol - E_cyc / (1 - q)) / H0 := by
        let M := tol - E_cyc / (1 - q)
        change 1 / (H0 / M) = M / H0
        have hm : (M / H0) * (H0 / M) = 1 := by
          rw [Rat.div_def M H0, Rat.div_def H0 M,
            show M * H0⁻¹ * (H0 * M⁻¹) = (M * M⁻¹) * (H0⁻¹ * H0) by ac_rfl,
            Rat.mul_inv_cancel M (r_ne_gt hMarginPos), Rat.inv_mul_cancel H0 (r_ne_gt hH0Pos),
            Rat.one_mul]
        exact (congrArg (· / (H0 / M)) hm.symm).trans
          (Rat.mul_div_cancel (r_ne_gt (rat_div_pos hH0Pos hMarginPos)))
      rw [hinvEq] at hinv
      have hqK : ratPow q K ≤ (tol - E_cyc / (1 - q)) / H0 := r_tr hBern hinv
      have hmul := r_mr hqK hH0nn
      rw [r_div_mul_cancel (r_ne_gt hH0Pos)] at hmul
      have hfin := r_ar (c := E_cyc / (1 - q)) hmul
      rwa [r_sub_add_cancel] at hfin

/-- Direct fuel consequence of `bwenCodeIterBoundRho0` for `reciprocal_trapping_exit_le`. -/
public theorem bwenCodeIterBoundRho0_fuel {n p : Nat} {B : BwenProblem n p}
    (R : BwenBoxRegime B) {H0 tol : Rat} {K : Nat}
    (hK : bwenCodeIterBoundRho0 R H0 tol ≤ K) :
    let b_eff := if 1 / H0 ≤ (5 / 32) * R.a_ccd then 1 / H0 else (5 / 32) * R.a_ccd
    H0 ≤ tol ∨ (1 / tol - 1 / H0) / b_eff ≤ (K : Rat) := by
  intro b_eff
  by_cases hle : H0 ≤ tol
  · exact Or.inl hle
  · right
    unfold bwenCodeIterBoundRho0 at hK
    simp only [hle, ↓reduceIte] at hK
    exact Rat.le_trans (rat_le_ratCeilNat _)
      (Rat.natCast_le_natCast.mpr (Nat.le_trans (Nat.le_max_right _ _) hK))

end

end LeanQbe.T.Examples.NumOpt.Spec
