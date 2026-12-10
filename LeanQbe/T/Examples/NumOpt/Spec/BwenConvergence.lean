/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.NumOpt.Spec.BwenDuality
public import LeanQbe.T.Examples.NumOpt.Spec.RateGuard
public import LeanQbe.T.Examples.NumOpt.Spec.Float64Rat
public import LeanQbe.T.Examples.NumOpt.Spec.Wire
import Init.Grind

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
  | nil => simp only [List.nil_append, actualStepSq, approxCycle]; grind
  | cons st rest ih =>
    simp only [List.cons_append, actualStepSq, approxCycle]
    rw [ih (applyApproxStep β st)]; grind

theorem actualStepSq_nonneg {n : Nat} (steps : List (ApproxStep n)) (β : RVec n) :
    0 ≤ actualStepSq steps β := by
  induction steps generalizing β with
  | nil => unfold actualStepSq; decide
  | cons st rest ih =>
    unfold actualStepSq
    have h1 := ratSq_nonneg (applyApproxStep β st st.coord - β st.coord)
    have h2 := ih (applyApproxStep β st)
    grind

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
    rw [finSum_congr (g := fun _ => (0 : Rat)) (fun i => by grind), finSum_zero]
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
            have h0 : ratSq (approxCycle rest next st.coord - next st.coord) = 0 := by
              rw [hfinalj]; unfold ratSq; grind
            simp [hfinalj]; grind
          · have hnk : next k = β k := by
              dsimp only [next]; unfold applyApproxStep; split
              · unfold setCoord; simp [hk]
              · rfl
            simp [hk, hnk]; grind
      rw [hc, finSum_add, finSum_ite_eq]; grind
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
  unfold curv at hex; grind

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
      intro i; unfold res vecSub; grind
    have hns : normSq (P.res γ) - normSq (P.res w) =
        normSq (vecSub (P.matVec γ) (P.matVec w)) -
        2 * dot (vecSub (P.matVec γ) (P.matVec w)) (P.res w) := by
      unfold normSq dot vecSub ratSq
      rw [← finSum_sub]
      have hc : finSum (fun i => P.res γ i * P.res γ i - P.res w i * P.res w i) =
          finSum (fun i => (P.matVec γ i - P.matVec w i) * (P.matVec γ i - P.matVec w i) +
            (-2) * ((P.matVec γ i - P.matVec w i) * P.res w i)) :=
        finSum_congr fun i => by rw [hdiff i]; grind
      rw [hc, finSum_add, finSum_mul_left]; grind
    have hdot : dot (vecSub (P.matVec γ) (P.matVec w)) (P.res w) =
        finSum (fun j => P.corr w j * (γ j - w j)) := by
      have hsub_mv : vecSub (P.matVec γ) (P.matVec w) = P.matVec (vecSub γ w) := by
        funext i; unfold vecSub matVec; rw [← finSum_sub]
        exact finSum_congr fun j => by grind
      rw [hsub_mv, P.dot_matVec]
      exact finSum_congr fun j => by unfold vecSub corr xtVec; grind
    rw [hns, hdot]
  rw [finSum_sub]; grind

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
    Rat.mul_nonneg (rat_div_nonneg (by decide) (by decide)) (normSq_nonneg _)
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
      Rat.mul_le_mul_of_nonneg_right
        (rat_div_le_div_of_nonneg_right (hρLe j) (by decide : (0 : Rat) < 2)) (ratSq_nonneg _)
    -- Young's inequality: `r * d + (ρMin / 2) * d² ≥ - r² / (2 * ρMin)`
    let r := P.corr (hat j) j - P.corr w j
    let d := βstar j - w j
    have hyoung : -(1 / (2 * ρMin)) * ratSq r ≤ r * d + (ρMin / 2) * ratSq d := by
      have hsq := ratSq_nonneg (r + ρMin * d)
      have hdiv := rat_div_nonneg hsq (by grind : 0 < 2 * ρMin)
      have halg : ratSq (r + ρMin * d) / (2 * ρMin) =
          (1 / (2 * ρMin)) * ratSq r + r * d + (ρMin / 2) * ratSq d := by
        unfold ratSq
        have hne : ρMin ≠ 0 := by grind
        grind
      grind
    dsimp only [r, d] at hyoung
    dsimp only [w, hat] at hpen hρj hyoung ⊢
    grind
  have hsub_eq : finSum (fun j => P.penCoord j (βstar j) - P.penCoord j (w j)) -
      finSum (fun j => P.corr w j * (βstar j - w j)) =
      finSum (fun j => P.penCoord j (βstar j) - P.penCoord j (w j) -
        P.corr w j * (βstar j - w j)) := (finSum_sub _ _).symm
  grind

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
  -- `hat` agrees with `after` on every `k ≠ st.coord`!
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
          rw [hhk, hfinalj]; unfold ratSq; grind
        · have hhk : hat k = before k := by dsimp only [hat]; unfold setCoord; simp [hk]
          have hak : after k = before k := by
            dsimp only [after]; unfold applyApproxStep; split
            · unfold setCoord; simp [hk]
            · rfl
          simp [hk, hhk, hak]; grind
    rw [hc, finSum_add, finSum_ite_eq]; grind
  rw [hdecomp, hfinal_eq, normSq_approxCycle_sub_of_nodup htail_nodup.2 after]
  have hsuf_le : actualStepSq suf after ≤ actualStepSq steps β0 := by
    rw [hsplit, actualStepSq_append]
    have hpre_nn := actualStepSq_nonneg pre β0
    change actualStepSq suf after ≤ actualStepSq pre β0 +
      (ratSq (after st.coord - before st.coord) + actualStepSq suf after)
    have hsq_nn := ratSq_nonneg (after st.coord - before st.coord)
    grind
  grind

/-- **MAIN THEOREM 1 — Virtual-Target Perturbed Covering-Cycle CCD Contraction (`<= std3`):**
Directly closes the open actual-path `hgain` gap on ANY literal rounded/guarded binary64
duplicate-free covering cycle `steps` for `BWEN` with `ρMin > 0`!

Given:
- `ρMin > 0` with `∀ j, ρMin ≤ P.rho j`,
- `P.CorrelationLipschitz L`,
- A duplicate-free covering list `steps` (`Nodup` + every `j : Fin n` has `pre ++ st :: suf`),
- Virtual target vector `w j := P.coordTarget (approxCycle (pre j) β0) j` with per-cycle
  target discrepancy `Δ² := normSq (vecSub final w)` (bounded by `n * eT²` for cycle-guarded
  CCD or `n * max(eT², 2 * eRej / ρMin)` for per-step guarded CCD!),
- Objective transfer slack `P.obj final - P.obj w ≤ E_w`, and
- Path descent relation `actualStepSq steps β0 ≤ (4 / ρMin) * (P.obj β0 - P.obj final) + E_path`
  (directly proved below from per-step accepted target error `eT` and rejected no-op `0`!),

then the literal actual-path final state `final = approxCycle steps β0` satisfies the
**non-accumulating geometric contraction with constant floor**:
$$P.\mathrm{obj}\;\mathrm{final} - P.\mathrm{obj}\;\beta^* \le
  \frac{4 n L^2}{\rho_{\min}^2 + 4 n L^2} (P.\mathrm{obj}\;\beta_0 - P.\mathrm{obj}\;\beta^*)
  + E_{\mathrm{cycle}}!$$ -/
public theorem perturbed_ccd_cycle_contraction
    {ρMin L E_w E_path : Rat} (hρ : 0 < ρMin) (hρLe : ∀ j, ρMin ≤ P.rho j)
    (hLip : P.CorrelationLipschitz L)
    {steps : List (ApproxStep n)} (hnodup : (steps.map ApproxStep.coord).Nodup)
    (_hcover : ∀ j : Fin n, ∃ pre suf st, steps = pre ++ st :: suf ∧ st.coord = j)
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
    P.obj final - P.obj βstar ≤ q * (P.obj β0 - P.obj βstar) + E_cyc := by
  intro final w Δ2 c q E_cyc
  let hat : Fin n → RVec n := fun j => setCoord (before j) j (w j)
  have hvg := P.virtual_target_gap_le hρ hρLe before hstar
  -- Bound each `(corr (hat j) j - corr w j)² ≤ L² * (4 * Δ2 + 2 * actualStepSq)`:
  have hcorr_bd : ∀ j : Fin n,
      ratSq (P.corr (hat j) j - P.corr w j) ≤
        ratSq L * (4 * Δ2 + 2 * actualStepSq steps β0) := by
    intro j
    rcases hbefore j with ⟨pre, suf, st, hsplit, hstj, hbj⟩
    have h1 := hLip (hat j) w j
    -- `vecSub (hat j) w = vecSub (hat j) final + vecSub final w`
    have htri : normSq (vecSub (hat j) w) ≤ 2 * normSq (vecSub final (hat j)) + 2 * Δ2 := by
      dsimp only [Δ2]; unfold normSq vecSub
      rw [← finSum_mul_left, ← finSum_mul_left, ← finSum_add]
      refine finSum_le fun k => ?_
      have hsq := rat_sq_add_le_two_mul (hat j k - final k) (final k - w k)
      have heq1 : hat j k - final k + (final k - w k) = hat j k - w k := by grind
      have heq2 : ratSq (hat j k - final k) = ratSq (final k - hat j k) := by unfold ratSq; grind
      rw [heq1, heq2] at hsq; exact hsq
    have hfh : normSq (vecSub final (hat j)) ≤ ratSq (final j - w j) + actualStepSq steps β0 := by
      have hraw := normSq_final_sub_hat_le hnodup β0 hsplit (w j)
      dsimp only at hraw
      rw [hstj] at hraw
      have hhat_eq : hat j = setCoord (approxCycle pre β0) j (w j) := by
        dsimp only [hat]; rw [hbj]
      rw [hhat_eq]; exact hraw
    have hsingle : ratSq (final j - w j) ≤ Δ2 :=
      finSum_le_of_nonneg_single (fun k => ratSq_nonneg (final k - w k)) j
    have hns_bd : normSq (vecSub (hat j) w) ≤ 4 * Δ2 + 2 * actualStepSq steps β0 := by grind
    have hLnn := ratSq_nonneg L
    have hm := Rat.mul_le_mul_of_nonneg_left hns_bd hLnn
    grind
  have hsum_bd : finSum (fun j => ratSq (P.corr (hat j) j - P.corr w j)) ≤
      (n : Rat) * (ratSq L * (4 * Δ2 + 2 * actualStepSq steps β0)) := by
    have hconst := finSum_const (n := n) (ratSq L * (4 * Δ2 + 2 * actualStepSq steps β0))
    rw [← hconst]
    exact finSum_le hcorr_bd
  have hinv_nn : 0 ≤ 1 / (2 * ρMin) := rat_div_nonneg (by decide) (by grind)
  have hvg2 : P.obj w - P.obj βstar ≤
      ((n : Rat) * ratSq L / ρMin) * (actualStepSq steps β0 + 2 * Δ2) := by
    have hm := Rat.mul_le_mul_of_nonneg_left hsum_bd hinv_nn
    have halg : (1 / (2 * ρMin)) * ((n : Rat) * (ratSq L * (4 * Δ2 + 2 * actualStepSq steps β0))) =
        ((n : Rat) * ratSq L / ρMin) * (actualStepSq steps β0 + 2 * Δ2) := by
      have hne : ρMin ≠ 0 := by grind
      grind
    rw [halg] at hm
    dsimp only [w, hat] at hvg ⊢
    grind
  -- Combine with `hEw` and `hPath`:
  have hcoef_nn : 0 ≤ (n : Rat) * ratSq L / ρMin := by
    have hn0 : (0 : Rat) ≤ (n : Rat) := (Rat.natCast_le_natCast).mpr (Nat.zero_le n)
    exact rat_div_nonneg (Rat.mul_nonneg hn0 (ratSq_nonneg L)) hρ
  have hpath_mul : ((n : Rat) * ratSq L / ρMin) * (actualStepSq steps β0 + 2 * Δ2) ≤
      ((n : Rat) * ratSq L / ρMin) *
        ((4 / ρMin) * (P.obj β0 - P.obj final) + (E_path + 4 * Δ2)) := by
    have hΔnn : 0 ≤ Δ2 := normSq_nonneg _
    exact Rat.mul_le_mul_of_nonneg_left
      (by grind : actualStepSq steps β0 + 2 * Δ2 ≤
        (4 / ρMin) * (P.obj β0 - P.obj final) + (E_path + 4 * Δ2)) hcoef_nn
  have h_raw : P.obj final - P.obj βstar ≤
      c * ((P.obj β0 - P.obj βstar) - (P.obj final - P.obj βstar)) +
      (E_w + ((n : Rat) * ratSq L / ρMin) * (E_path + 4 * Δ2)) := by
    have hce : ((n : Rat) * ratSq L / ρMin) * (4 / ρMin) = c := by
      dsimp only [c]; unfold ratSq
      have hne : ρMin ≠ 0 := by grind
      grind
    have hdist : ((n : Rat) * ratSq L / ρMin) *
        ((4 / ρMin) * (P.obj β0 - P.obj final) + (E_path + 4 * Δ2)) =
        c * ((P.obj β0 - P.obj βstar) - (P.obj final - P.obj βstar)) +
        ((n : Rat) * ratSq L / ρMin) * (E_path + 4 * Δ2) := by
      calc ((n : Rat) * ratSq L / ρMin) *
            ((4 / ρMin) * (P.obj β0 - P.obj final) + (E_path + 4 * Δ2))
          = (((n : Rat) * ratSq L / ρMin) * (4 / ρMin)) * (P.obj β0 - P.obj final) +
              ((n : Rat) * ratSq L / ρMin) * (E_path + 4 * Δ2) := by grind
        _ = c * (P.obj β0 - P.obj final) +
              ((n : Rat) * ratSq L / ρMin) * (E_path + 4 * Δ2) := by rw [hce]
        _ = _ := by grind
    rw [hdist] at hpath_mul
    grind
  -- Divide by `(1 + c) > 0`:
  have hc_nn : 0 ≤ c := by
    dsimp only [c]
    have hn0 : (0 : Rat) ≤ (n : Rat) := (Rat.natCast_le_natCast).mpr (Nat.zero_le n)
    exact rat_div_nonneg (Rat.mul_nonneg (by grind) (ratSq_nonneg L)) (rat_mul_pos hρ hρ)
  have h1c : 0 < 1 + c := by grind
  have hrearr : (1 + c) * (P.obj final - P.obj βstar) ≤
      c * (P.obj β0 - P.obj βstar) + (E_w + ((n : Rat) * ratSq L / ρMin) * (E_path + 4 * Δ2)) := by
    grind
  have hdiv := rat_div_le_div_of_nonneg_right hrearr h1c
  have hl : (1 + c) * (P.obj final - P.obj βstar) / (1 + c) = P.obj final - P.obj βstar := by
    have hne : 1 + c ≠ 0 := by grind
    grind
  have hr : (c * (P.obj β0 - P.obj βstar) +
      (E_w + ((n : Rat) * ratSq L / ρMin) * (E_path + 4 * Δ2))) / (1 + c) =
      q * (P.obj β0 - P.obj βstar) + E_cyc := by
    dsimp only [q, E_cyc]
    have hne : 1 + c ≠ 0 := by grind
    grind
  rw [hl, hr] at hdiv; exact hdiv

/-- **Path Descent Lemma (`<= std3`):**
Discharges the `hPath` hypothesis of `perturbed_ccd_cycle_contraction` directly from per-step
target error `eT` (and box-feasible accepted updates)!
For every step `st` in `steps`:
- If `st.accepted = false`: actual displacement is `0` and objective drop is `0`!
- If `st.accepted = true` with `|st.value - coordTarget β j| ≤ eT` and `st.value ∈ [lo j, hi j]`:
  `ratSq (st.value - β j) ≤ (4 / ρMin) * (P.obj β - P.obj (setCoord β j st.value)) +
    (4 * cMax / ρMin + 2) * ratSq eT`! -/
public theorem actualStepSq_le_of_target_err {ρMin cMax eT : Rat}
    (hρ : 0 < ρMin) (hρLe : ∀ j, ρMin ≤ P.rho j)
    (hcLe : ∀ j, P.curv j ≤ cMax)
    (steps : List (ApproxStep n)) (β0 : RVec n)
    (hβ0 : P.BoxFeas β0)
    (hstepBox : ∀ st ∈ steps, st.accepted = true →
      P.lo st.coord ≤ st.value ∧ st.value ≤ P.hi st.coord)
    (hstepErr : ∀ pre st suf, steps = pre ++ st :: suf → st.accepted = true →
      (st.value - P.coordTarget (approxCycle pre β0) st.coord).abs ≤ eT)
    (hstepObj : ∀ pre st suf, steps = pre ++ st :: suf → st.accepted = true →
      P.obj (setCoord (approxCycle pre β0) st.coord st.value) -
      P.obj (setCoord (approxCycle pre β0) st.coord (P.coordTarget (approxCycle pre β0) st.coord)) ≤
        (cMax / 2) * ratSq eT) :
    actualStepSq steps β0 ≤
      (4 / ρMin) * (P.obj β0 - P.obj (approxCycle steps β0)) +
      (steps.length : Rat) * ((2 * cMax / ρMin + 2) * ratSq eT) := by
  induction steps generalizing β0 with
  | nil =>
    simp only [actualStepSq, approxCycle, List.length_nil]
    change (0 : Rat) ≤ (4 / ρMin) * (P.obj β0 - P.obj β0) +
      (0 : Rat) * ((2 * cMax / ρMin + 2) * ratSq eT)
    grind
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
        (4 / ρMin) * (P.obj β0 - P.obj next) + (2 * cMax / ρMin + 2) * ratSq eT := by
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
          have hnn : 0 ≤ eT := Rat.le_trans (rat_abs_nonneg _) herr
          have habs : (st.value - t).abs ≤ eT.abs := by
            have heT : eT.abs = eT := by rw [rat_abs_eq]; simp [hnn]
            rw [heT]; exact herr
          exact rat_sq_le_sq_of_abs_le habs
        have htri :
            ratSq (st.value - β0 st.coord) ≤ 2 * ratSq (t - β0 st.coord) + 2 * ratSq eT := by
          have h1 := rat_sq_add_le_two_mul (st.value - t) (t - β0 st.coord)
          have heq : st.value - t + (t - β0 st.coord) = st.value - β0 st.coord := by grind
          rw [heq] at h1; grind
        have hgain := P.coordGain_ge_half_quad hβ0 st.coord
        have hcurv : ρMin ≤ P.curv st.coord := by
          unfold curv
          have h1 := normSq_nonneg (P.col st.coord)
          have h2 := hρLe st.coord
          change ρMin ≤ normSq (P.col st.coord) + P.rho st.coord
          grind
        have hgain_rho : (ρMin / 2) * ratSq (t - β0 st.coord) ≤ P.coordGain β0 st.coord := by
          have hm := Rat.mul_le_mul_of_nonneg_right
            (rat_div_le_div_of_nonneg_right hcurv (by decide : (0 : Rat) < 2))
            (ratSq_nonneg (t - β0 st.coord))
          dsimp only [t] at hm ⊢; grind
        have hobj_err : P.obj (setCoord β0 st.coord st.value) - P.obj (setCoord β0 st.coord t) ≤
            (cMax / 2) * ratSq eT := by
          have := hstepObj [] st rest rfl ha
          simpa [approxCycle, t] using this
        have hdrop : (ρMin / 2) * ratSq (t - β0 st.coord) ≤
            (P.obj β0 - P.obj (setCoord β0 st.coord st.value)) + (cMax / 2) * ratSq eT := by
          unfold coordGain at hgain_rho; dsimp only [t] at hgain_rho; grind
        have hmul := Rat.mul_le_mul_of_nonneg_left hdrop
          (rat_div_nonneg (by decide : (0 : Rat) ≤ 4) hρ)
        have hl : (4 / ρMin) * ((ρMin / 2) * ratSq (t - β0 st.coord)) =
            2 * ratSq (t - β0 st.coord) := by
          have hne : ρMin ≠ 0 := by grind
          grind
        have hr : (4 / ρMin) * ((P.obj β0 - P.obj (setCoord β0 st.coord st.value)) +
            (cMax / 2) * ratSq eT) =
            (4 / ρMin) * (P.obj β0 - P.obj (setCoord β0 st.coord st.value)) +
            (2 * cMax / ρMin) * ratSq eT := by
          have hne : ρMin ≠ 0 := by grind
          grind
        rw [hl, hr] at hmul; grind
      · have haf : st.accepted = false := Bool.eq_false_iff.mpr ha
        simp only [haf, Bool.false_eq_true, ↓reduceIte]
        have hcpos : 0 ≤ cMax := Rat.le_trans (Rat.le_of_lt (P.curv_pos st.coord)) (hcLe st.coord)
        have hnn : 0 ≤ (2 * cMax / ρMin + 2) * ratSq eT :=
          Rat.mul_nonneg (by have := rat_div_nonneg (by grind : 0 ≤ 2 * cMax) hρ; grind)
            (ratSq_nonneg eT)
        have h0 : ratSq (β0 st.coord - β0 st.coord) = 0 := by unfold ratSq; grind
        rw [h0]; grind
    have hcast : ((rest.length + 1 : Nat) : Rat) = (rest.length : Rat) + 1 := by
      simp [Rat.natCast_add]
    rw [hcast]; grind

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
    grind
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
          have hnn : 0 ≤ eT := Rat.le_trans (rat_abs_nonneg _) herr
          have habs : (st.value - t).abs ≤ eT.abs := by
            have heT : eT.abs = eT := by rw [rat_abs_eq]; simp [hnn]
            rw [heT]; exact herr
          exact rat_sq_le_sq_of_abs_le habs
        have htri :
            ratSq (st.value - β0 st.coord) ≤ 2 * ratSq (t - β0 st.coord) + 2 * ratSq eT := by
          have h1 := rat_sq_add_le_two_mul (st.value - t) (t - β0 st.coord)
          have heq : st.value - t + (t - β0 st.coord) = st.value - β0 st.coord := by grind
          rw [heq] at h1; grind
        have hgain := P.coordGain_ge_half_quad hβ0 st.coord
        have hgain_c : (cMin / 2) * ratSq (t - β0 st.coord) ≤ P.coordGain β0 st.coord := by
          have hm := Rat.mul_le_mul_of_nonneg_right
            (rat_div_le_div_of_nonneg_right (hcurvLe st.coord) (by decide : (0 : Rat) < 2))
            (ratSq_nonneg (t - β0 st.coord))
          dsimp only [t] at hm ⊢; grind
        have hobj_err : P.obj (setCoord β0 st.coord st.value) - P.obj (setCoord β0 st.coord t) ≤
            E_step := by
          have := hstepObj [] st rest rfl ha
          simpa [approxCycle, t] using this
        have hdrop : (cMin / 2) * ratSq (t - β0 st.coord) ≤
            (P.obj β0 - P.obj (setCoord β0 st.coord st.value)) + E_step := by
          unfold coordGain at hgain_c; dsimp only [t] at hgain_c; grind
        have hmul := Rat.mul_le_mul_of_nonneg_left hdrop
          (rat_div_nonneg (by decide : (0 : Rat) ≤ 4) hcMin)
        have hl : (4 / cMin) * ((cMin / 2) * ratSq (t - β0 st.coord)) =
            2 * ratSq (t - β0 st.coord) := by
          have hne : cMin ≠ 0 := by grind
          grind
        rw [hl] at hmul; grind
      · have haf : st.accepted = false := Bool.eq_false_iff.mpr ha
        simp only [haf, Bool.false_eq_true, ↓reduceIte]
        have hnn1 : 0 ≤ (4 / cMin) * E_step :=
          Rat.mul_nonneg (rat_div_nonneg (by decide : (0 : Rat) ≤ 4) hcMin) hEstep
        have hnn2 : 0 ≤ 2 * ratSq eT := Rat.mul_nonneg (by decide) (ratSq_nonneg eT)
        have h0 : ratSq (β0 st.coord - β0 st.coord) = 0 := by unfold ratSq; grind
        rw [h0]; grind
    have hcast : ((rest.length + 1 : Nat) : Rat) = (rest.length : Rat) + 1 := by
      simp [Rat.natCast_add]
    rw [hcast]; grind

private theorem l1_asym_sub_le {lp ln M_lam z t : Rat}
    (hlp0 : 0 ≤ lp) (hlpM : lp ≤ M_lam) (hln0 : 0 ≤ ln) (hlnM : ln ≤ M_lam) :
    (lp * ratPosPart z + ln * ratNegPart z) - (lp * ratPosPart t + ln * ratNegPart t) ≤
      M_lam * (z - t).abs := by
  have hMnn : 0 ≤ M_lam := Rat.le_trans hlp0 hlpM
  have hp : ∀ x : Rat, 0 ≤ x → ratPosPart x = x ∧ ratNegPart x = 0 := fun x hx => by
    unfold ratPosPart ratNegPart
    by_cases h0 : x ≤ 0
    · have hx0 : x = 0 := by grind
      subst hx0; simp
    · simp [hx, h0]
  have hn : ∀ x : Rat, ¬(0 ≤ x) → ratPosPart x = 0 ∧ ratNegPart x = -x := fun x hx => by
    unfold ratPosPart ratNegPart
    have hx' : x ≤ 0 := by grind
    simp [hx, hx']
  by_cases hz : 0 ≤ z <;> by_cases ht : 0 ≤ t
  · rw [(hp z hz).1, (hp z hz).2, (hp t ht).1, (hp t ht).2]
    have h1 := Rat.mul_le_mul_of_nonneg_left (rat_le_abs (z - t)) hlp0
    have h2 := Rat.mul_le_mul_of_nonneg_right hlpM (rat_abs_nonneg (z - t))
    grind
  · rw [(hp z hz).1, (hp z hz).2, (hn t ht).1, (hn t ht).2]
    have hnt : 0 ≤ -t := by grind
    have h1 := Rat.mul_nonneg hln0 hnt
    have h2 := Rat.mul_le_mul_of_nonneg_right hlpM hz
    have h3 := Rat.mul_le_mul_of_nonneg_left
      (show z ≤ (z - t).abs by rw [rat_abs_eq]; split <;> grind) hMnn
    grind
  · rw [(hn z hz).1, (hn z hz).2, (hp t ht).1, (hp t ht).2]
    have hnz : 0 ≤ -z := by grind
    have h1 := Rat.mul_nonneg hlp0 ht
    have h2 := Rat.mul_le_mul_of_nonneg_right hlnM hnz
    have h3 := Rat.mul_le_mul_of_nonneg_left
      (show -z ≤ (z - t).abs by rw [rat_abs_eq]; split <;> grind) hMnn
    grind
  · rw [(hn z hz).1, (hn z hz).2, (hn t ht).1, (hn t ht).2]
    have h1 := Rat.mul_le_mul_of_nonneg_left (rat_neg_le_abs (z - t)) hln0
    have h2 := Rat.mul_le_mul_of_nonneg_right hlnM (rat_abs_nonneg (z - t))
    grind

private theorem res_abs_le_of_bounds {M_X M_y M_β : Rat}
    (hMX : 0 ≤ M_X) (_hMβ : 0 ≤ M_β)
    (hX : ∀ i j, (P.X i j).abs ≤ M_X) (hy : ∀ i, (P.y i).abs ≤ M_y)
    {β : RVec n} (hβ : ∀ j, (β j).abs ≤ M_β) (i : Fin m) :
    (P.res β i).abs ≤ M_y + (n : Rat) * M_X * M_β := by
  unfold res vecSub matVec
  have h1 := rat_abs_add_le (P.y i) (-(finSum fun j => P.X i j * β j))
  rw [show P.y i + -(finSum fun j => P.X i j * β j) = P.y i - finSum (fun j => P.X i j * β j) by
    grind, rat_abs_neg] at h1
  have h2 : (finSum fun j => P.X i j * β j).abs ≤ finSum (fun j => (P.X i j * β j).abs) :=
    finSum_abs_le_l1 (fun j => P.X i j * β j)
  have h3 : finSum (fun j => (P.X i j * β j).abs) ≤ (n : Rat) * (M_X * M_β) := by
    rw [← finSum_const (n := n)]
    refine finSum_le fun j => ?_
    rw [rat_abs_mul]
    have ha := Rat.mul_le_mul_of_nonneg_right (hX i j) (rat_abs_nonneg (β j))
    have hb := Rat.mul_le_mul_of_nonneg_left (hβ j) hMX
    grind
  have := hy i; grind

private theorem corr_abs_le_of_bounds {M_X M_y M_β : Rat}
    (hMX : 0 ≤ M_X) (hMy : 0 ≤ M_y) (hMβ : 0 ≤ M_β)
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
    have ha := Rat.mul_le_mul_of_nonneg_right (hX i j) (rat_abs_nonneg (P.res β i))
    have hb := Rat.mul_le_mul_of_nonneg_left hr hMX
    grind
  have _ := hMy; grind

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
    have := hrho j; grind
  have hsq_le : ratSq (z - t) ≤ ratSq eT := by
    refine rat_sq_le_sq_of_abs_le ?_
    rw [rat_abs_eq eT]; simp [heT, herr]
  have hquad : (P.curv j / 2) * ratSq (z - t) ≤ (c_max / 2) * ratSq eT := by
    have h1 := Rat.mul_le_mul_of_nonneg_right
      (rat_div_le_div_of_nonneg_right hcurv_le (by decide : (0 : Rat) < 2)) (ratSq_nonneg (z - t))
    have hc_nn : 0 ≤ c_max / 2 := rat_div_nonneg
      (by have := Rat.mul_nonneg (Rat.natCast_nonneg (a := m)) (ratSq_nonneg M_X); grind)
      (by decide)
    have h2 := Rat.mul_le_mul_of_nonneg_left hsq_le hc_nn
    grind
  have hcorr_le : -(P.corr βt j * (z - t)) ≤ ((m : Rat) * M_X * M_r) * eT := by
    have h1 := rat_le_abs (-(P.corr βt j * (z - t)))
    rw [rat_abs_neg, rat_abs_mul] at h1
    have hc := P.corr_abs_le_of_bounds hMX hMy hMβ hX hy hβt_bd j
    have hm1 := Rat.mul_le_mul_of_nonneg_right hc (rat_abs_nonneg (z - t))
    have hMrNN : 0 ≤ M_y + (n : Rat) * M_X * M_β := by
      have := Rat.mul_nonneg (Rat.mul_nonneg (Rat.natCast_nonneg (a := n)) hMX) hMβ; grind
    have hm2 := Rat.mul_le_mul_of_nonneg_left herr
      (Rat.mul_nonneg (Rat.mul_nonneg (Rat.natCast_nonneg (a := m)) hMX) hMrNN)
    dsimp only [M_r]; grind
  have hl1 : (P.lamPos j * ratPosPart z + P.lamNeg j * ratNegPart z) -
      (P.lamPos j * ratPosPart t + P.lamNeg j * ratNegPart t) ≤ M_lam * eT := by
    have h1 := l1_asym_sub_le (hlamNN j).1 (hlam j).1 (hlamNN j).2 (hlam j).2 (z := z) (t := t)
    have hMlam_nn : 0 ≤ M_lam := Rat.le_trans (hlamNN j).1 (hlam j).1
    have h2 := Rat.mul_le_mul_of_nonneg_left herr hMlam_nn
    grind
  have hrho_lin : P.rho j * t * (z - t) ≤ (M_ρ * M_β) * eT := by
    have h1 := rat_le_abs (P.rho j * t * (z - t))
    rw [rat_abs_mul, rat_abs_mul] at h1
    have hra : (P.rho j).abs = P.rho j := by rw [rat_abs_eq]; simp [P.hrho j]
    rw [hra] at h1
    have hm1 := Rat.mul_le_mul_of_nonneg_right (hrho j) (rat_abs_nonneg t)
    have hm2 := Rat.mul_le_mul_of_nonneg_left ht hMρ
    have hm3 := Rat.mul_le_mul_of_nonneg_right (Rat.le_trans hm1 hm2) (rat_abs_nonneg (z - t))
    have hm4 := Rat.mul_le_mul_of_nonneg_left herr (Rat.mul_nonneg hMρ hMβ)
    grind
  have hpen_decomp : P.penCoord j z - P.penCoord j t =
      ((P.lamPos j * ratPosPart z + P.lamNeg j * ratNegPart z) -
       (P.lamPos j * ratPosPart t + P.lamNeg j * ratNegPart t)) +
      (P.rho j / 2) * ratSq (z - t) + P.rho j * t * (z - t) := by
    unfold penCoord ratSq; grind
  rw [hpen_decomp] at hsub
  unfold curv at hquad; dsimp only [G_1]; grind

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
      rw [← finSum_sub]; exact finSum_congr fun j => by grind
    rw [hdiff]
    have habs1 : (finSum fun j => P.X i j * (γ j - w j)).abs ≤
        finSum (fun j => (P.X i j * (γ j - w j)).abs) :=
      finSum_abs_le_l1 (fun j => P.X i j * (γ j - w j))
    have habs2 : finSum (fun j => (P.X i j * (γ j - w j)).abs) ≤ (n : Rat) * (M_X * eT) := by
      rw [← finSum_const (n := n)]
      refine finSum_le fun j => ?_
      rw [rat_abs_mul]
      have ha := Rat.mul_le_mul_of_nonneg_right (hX i j) (rat_abs_nonneg (γ j - w j))
      have hb := Rat.mul_le_mul_of_nonneg_left (herr j) hMX
      grind
    have hle : (finSum (fun j => P.X i j * (γ j - w j))).abs ≤ ((n : Rat) * M_X * eT).abs := by
      have hnn : 0 ≤ (n : Rat) * M_X * eT :=
        Rat.mul_nonneg (Rat.mul_nonneg Rat.natCast_nonneg hMX) heT
      rw [rat_abs_eq ((n : Rat) * M_X * eT)]; simp [hnn]; grind
    have hsq := rat_sq_le_sq_of_abs_le hle
    have heq : ratSq ((n : Rat) * M_X * eT) = (n : Rat) * (n : Rat) * ratSq M_X * ratSq eT := by
      unfold ratSq; grind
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
      have hm1 := Rat.mul_le_mul_of_nonneg_right hc (rat_abs_nonneg (γ j - w j))
      have hMrNN : 0 ≤ M_y + (n : Rat) * M_X * M_β := by
        have := Rat.mul_nonneg (Rat.mul_nonneg (Rat.natCast_nonneg (a := n)) hMX) hMβ; grind
      have hm2 := Rat.mul_le_mul_of_nonneg_left (herr j)
        (Rat.mul_nonneg (Rat.mul_nonneg (Rat.natCast_nonneg (a := m)) hMX) hMrNN)
      dsimp only [M_r]; grind
    have hl1 : (P.lamPos j * ratPosPart (γ j) + P.lamNeg j * ratNegPart (γ j)) -
        (P.lamPos j * ratPosPart (w j) + P.lamNeg j * ratNegPart (w j)) ≤ M_lam * eT := by
      have h1 := l1_asym_sub_le (hlamNN j).1 (hlam j).1 (hlamNN j).2 (hlam j).2
        (z := γ j) (t := w j)
      have h2 := Rat.mul_le_mul_of_nonneg_left (herr j) hMlam
      grind
    have hsq_le : ratSq (γ j - w j) ≤ ratSq eT := by
      refine rat_sq_le_sq_of_abs_le ?_
      rw [rat_abs_eq eT]; simp [heT, herr j]
    have hrho_q : (P.rho j / 2) * ratSq (γ j - w j) ≤ (M_ρ / 2) * ratSq eT := by
      have h1 := Rat.mul_le_mul_of_nonneg_right
        (rat_div_le_div_of_nonneg_right (hrho j) (by decide : (0 : Rat) < 2))
        (ratSq_nonneg (γ j - w j))
      have h2 := Rat.mul_le_mul_of_nonneg_left hsq_le
        (rat_div_nonneg hMρ (by decide : (0 : Rat) < 2))
      grind
    have hrho_l : P.rho j * w j * (γ j - w j) ≤ (M_ρ * M_β) * eT := by
      have h1 := rat_le_abs (P.rho j * w j * (γ j - w j))
      rw [rat_abs_mul, rat_abs_mul] at h1
      have hra : (P.rho j).abs = P.rho j := by rw [rat_abs_eq]; simp [P.hrho j]
      rw [hra] at h1
      have hm1 := Rat.mul_le_mul_of_nonneg_right (hrho j) (rat_abs_nonneg (w j))
      have hm2 := Rat.mul_le_mul_of_nonneg_left (hw j) hMρ
      have hm3 := Rat.mul_le_mul_of_nonneg_right (Rat.le_trans hm1 hm2)
        (rat_abs_nonneg (γ j - w j))
      have hm4 := Rat.mul_le_mul_of_nonneg_left (herr j) (Rat.mul_nonneg hMρ hMβ)
      grind
    have hpen_decomp : P.penCoord j (γ j) - P.penCoord j (w j) =
        ((P.lamPos j * ratPosPart (γ j) + P.lamNeg j * ratNegPart (γ j)) -
         (P.lamPos j * ratPosPart (w j) + P.lamNeg j * ratNegPart (w j))) +
        (P.rho j / 2) * ratSq (γ j - w j) + P.rho j * w j * (γ j - w j) := by
      unfold penCoord ratSq; grind
    rw [hpen_decomp]; dsimp only [G_1]; grind
  grind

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
        rw [← finSum_sub]; exact finSum_congr fun k => by grind
      grind
    rw [h1, finSum_mul_left]; grind
  rw [hdiff, show ratSq (-dot (P.col j) (P.matVec (vecSub β γ))) =
    ratSq (dot (P.col j) (P.matVec (vecSub β γ))) by unfold ratSq; grind]
  have hcs1 := cauchy_schwarz_sq (P.col j) (P.matVec (vecSub β γ))
  have hcol_le : normSq (P.col j) ≤ (m : Rat) * ratSq M_X := by
    unfold normSq col
    rw [← finSum_const (n := m)]
    refine finSum_le fun i => rat_sq_le_sq_of_abs_le ?_
    have hMX_nn : 0 ≤ M_X := Rat.le_trans (rat_abs_nonneg (P.X i j)) (hX i j)
    rw [rat_abs_eq M_X]; simp [hMX_nn, hX i j]
  have hmv_le : normSq (P.matVec (vecSub β γ)) ≤
      ((m : Rat) * (n : Rat) * ratSq M_X) * normSq (vecSub β γ) := by
    have hconst : ((m : Rat) * (n : Rat) * ratSq M_X) * normSq (vecSub β γ) =
        (m : Rat) * (((n : Rat) * ratSq M_X) * normSq (vecSub β γ)) := by grind
    rw [hconst, ← finSum_const (n := m)]
    change finSum (fun i => ratSq (finSum fun k => P.X i k * vecSub β γ k)) ≤ _
    refine finSum_le fun i => ?_
    have hcs2 := cauchy_schwarz_sq (fun k => P.X i k) (vecSub β γ)
    have hrow : normSq (fun k => P.X i k) ≤ (n : Rat) * ratSq M_X := by
      unfold normSq; rw [← finSum_const (n := n)]
      refine finSum_le fun k => rat_sq_le_sq_of_abs_le ?_
      have hMX_nn : 0 ≤ M_X := Rat.le_trans (rat_abs_nonneg (P.X i k)) (hX i k)
      rw [rat_abs_eq M_X]; simp [hMX_nn, hX i k]
    have hm := Rat.mul_le_mul_of_nonneg_right hrow (normSq_nonneg (vecSub β γ))
    unfold dot at hcs2; grind
  have hprod : normSq (P.col j) * normSq (P.matVec (vecSub β γ)) ≤
      ((m : Rat) * ratSq M_X) * (((m : Rat) * (n : Rat) * ratSq M_X) * normSq (vecSub β γ)) := by
    have h1 := Rat.mul_le_mul_of_nonneg_right hcol_le (normSq_nonneg (P.matVec (vecSub β γ)))
    have h2 := Rat.mul_le_mul_of_nonneg_left hmv_le
      (Rat.mul_nonneg (Rat.natCast_nonneg (a := m)) (ratSq_nonneg M_X))
    grind
  have hn1 : (1 : Rat) ≤ (n : Rat) := by
    have hnat : 1 ≤ n := Nat.succ_le_of_lt (Nat.lt_of_le_of_lt (Nat.zero_le j.val) j.isLt)
    exact Rat.natCast_le_natCast.mpr hnat
  have hn_sq : (n : Rat) ≤ (n : Rat) * (n : Rat) := by
    have hm := Rat.mul_le_mul_of_nonneg_left hn1 (Rat.natCast_nonneg (a := n)); grind
  have hcoef_le : ((m : Rat) * ratSq M_X) * ((m : Rat) * (n : Rat) * ratSq M_X) ≤
      ratSq ((m : Rat) * (n : Rat) * ratSq M_X) := by
    have hnn : 0 ≤ (m : Rat) * (m : Rat) * ratSq (ratSq M_X) :=
      Rat.mul_nonneg (Rat.mul_nonneg Rat.natCast_nonneg Rat.natCast_nonneg) (ratSq_nonneg _)
    have hm := Rat.mul_le_mul_of_nonneg_left hn_sq hnn
    unfold ratSq at hm ⊢; grind
  have hfinal := Rat.mul_le_mul_of_nonneg_right hcoef_le (normSq_nonneg (vecSub β γ))
  grind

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
    have hmul := Rat.mul_le_mul_of_nonneg_left hPath
      (rat_div_nonneg (Rat.le_of_lt hcMin) (by decide : (0 : Rat) < 4))
    have hcEq : (cMin / 4) * ((4 / cMin) * (P.obj β0 - P.obj final) + E_path) =
        (P.obj β0 - P.obj final) + (cMin / 4) * E_path := by
      have hne : cMin ≠ 0 := by grind
      grind
    rw [hcEq] at hmul
    have hnn1 : 0 ≤ (cMin / 4) * actualStepSq steps β0 :=
      Rat.mul_nonneg (rat_div_nonneg (Rat.le_of_lt hcMin) (by decide)) hstepNN
    have hnn2 : 0 ≤ (cMin / 4) * (2 * Δ2) :=
      Rat.mul_nonneg (rat_div_nonneg (Rat.le_of_lt hcMin) (by decide)) (by grind)
    dsimp only [h0, h1, final, E_fl]; grind
  refine ⟨fun hgt => ?_, h_raw_mono⟩
  -- `0 < Dbox2` forces `0 < n`:
  have hnPos : (0 : Rat) < (n : Rat) := by
    by_cases hn0 : n = 0
    · subst hn0; exfalso
      have hz : Dbox2 = 0 := by dsimp only [Dbox2]; unfold finSum; rfl
      grind
    · exact Rat.natCast_pos.mpr (Nat.pos_of_ne_zero hn0)
  let hat : Fin n → RVec n := fun j => setCoord (before j) j (w j)
  -- Virtual-target linear gap bound (zero `ρ > 0` needed!):
  have hwBox : P.BoxFeas w := fun j => P.coordTarget_boxFeas (before j) j
  have hexp := P.obj_sub_expansion βstar w
  have hmat_nn : 0 ≤ (1 / 2) * normSq (vecSub (P.matVec βstar) (P.matVec w)) :=
    Rat.mul_nonneg (rat_div_nonneg (by decide) (by decide)) (normSq_nonneg _)
  have hdot_ge : P.obj w - P.obj βstar ≤
      dot (fun j => P.corr w j - P.corr (hat j) j) (vecSub βstar w) := by
    have hsum_ge :
        finSum (fun j => P.penCoord j (βstar j) - P.penCoord j (w j) -
          P.corr w j * (βstar j - w j)) ≥
        finSum (fun j => (P.corr (hat j) j - P.corr w j) * (βstar j - w j)) := by
      refine finSum_le fun j => ?_
      have hpen := P.penCoord_ge_of_coordTarget (before j) j (hstar j)
      have hρnn : 0 ≤ (P.rho j / 2) * ratSq (βstar j - w j) :=
        Rat.mul_nonneg (rat_div_nonneg (P.hrho j) (by decide)) (ratSq_nonneg _)
      dsimp only [w, hat] at hpen ⊢; grind
    have hsub_eq : finSum (fun j => P.penCoord j (βstar j) - P.penCoord j (w j)) -
        finSum (fun j => P.corr w j * (βstar j - w j)) =
        finSum (fun j => P.penCoord j (βstar j) - P.penCoord j (w j) -
          P.corr w j * (βstar j - w j)) := (finSum_sub _ _).symm
    have hneg_dot : dot (fun j => P.corr w j - P.corr (hat j) j) (vecSub βstar w) =
        -finSum (fun j => (P.corr (hat j) j - P.corr w j) * (βstar j - w j)) := by
      unfold dot vecSub
      have h1 : finSum (fun j => (P.corr w j - P.corr (hat j) j) * (βstar j - w j)) =
          finSum (fun j => (-1 : Rat) * ((P.corr (hat j) j - P.corr w j) * (βstar j - w j))) :=
        finSum_congr fun j => by grind
      rw [h1, finSum_mul_left]; grind
    grind
  -- Square `(h1 - E_w) ≤ dot ...` and apply Cauchy–Schwarz + `bwen_box_diam_sq`:
  have hlin : h1 - E_w ≤ dot (fun j => P.corr w j - P.corr (hat j) j) (vecSub βstar w) := by
    dsimp only [h1, final, w] at hEw hdot_ge ⊢; grind
  have hsq_lin : ratSq (h1 - E_w) ≤
      ratSq (dot (fun j => P.corr w j - P.corr (hat j) j) (vecSub βstar w)) := by
    refine rat_sq_le_sq_of_abs_le ?_
    have hpos : 0 ≤ h1 - E_w := by grind
    have hdot_nn : 0 ≤ dot (fun j => P.corr w j - P.corr (hat j) j) (vecSub βstar w) := by grind
    rw [rat_abs_eq (h1 - E_w), rat_abs_eq (dot _ _)]; simp [hpos, hdot_nn, hlin]
  have hcs := cauchy_schwarz_sq (fun j => P.corr w j - P.corr (hat j) j) (vecSub βstar w)
  have hdiam : normSq (vecSub βstar w) ≤ Dbox2 := by
    unfold normSq vecSub; dsimp only [Dbox2]
    refine finSum_le fun j => ?_
    have habs : (βstar j - w j).abs ≤ (P.hi j - P.lo j).abs := by
      have h1' := hstar j; have h2' := hwBox j
      rw [rat_abs_eq, rat_abs_eq]; split <;> split <;> grind
    exact rat_sq_le_sq_of_abs_le habs
  -- Bound `normSq (corr w - corr hat) ≤ n * L² * (4 * Δ2 + 2 * actualStepSq)`:
  have hcorr_bd : ∀ j : Fin n,
      ratSq (P.corr w j - P.corr (hat j) j) ≤
        ratSq L * (4 * Δ2 + 2 * actualStepSq steps β0) := by
    intro j
    have hsym : ratSq (P.corr w j - P.corr (hat j) j) = ratSq (P.corr (hat j) j - P.corr w j) := by
      unfold ratSq; grind
    rw [hsym]
    rcases hbefore j with ⟨pre, suf, st, hsplit, hstj, hbj⟩
    have h1' := hLip (hat j) w j
    have htri : normSq (vecSub (hat j) w) ≤ 2 * normSq (vecSub final (hat j)) + 2 * Δ2 := by
      dsimp only [Δ2]; unfold normSq vecSub
      rw [← finSum_mul_left, ← finSum_mul_left, ← finSum_add]
      refine finSum_le fun k => ?_
      have hsq := rat_sq_add_le_two_mul (hat j k - final k) (final k - w k)
      have heq1 : hat j k - final k + (final k - w k) = hat j k - w k := by grind
      have heq2 : ratSq (hat j k - final k) = ratSq (final k - hat j k) := by unfold ratSq; grind
      rw [heq1, heq2] at hsq; exact hsq
    have hfh : normSq (vecSub final (hat j)) ≤ ratSq (final j - w j) + actualStepSq steps β0 := by
      have hraw := normSq_final_sub_hat_le hnodup β0 hsplit (w j)
      dsimp only at hraw; rw [hstj] at hraw
      have hhat_eq : hat j = setCoord (approxCycle pre β0) j (w j) := by
        dsimp only [hat]; rw [hbj]
      rw [hhat_eq]; exact hraw
    have hsingle : ratSq (final j - w j) ≤ Δ2 :=
      finSum_le_of_nonneg_single (fun k => ratSq_nonneg (final k - w k)) j
    have hns_bd : normSq (vecSub (hat j) w) ≤ 4 * Δ2 + 2 * actualStepSq steps β0 := by grind
    have hm := Rat.mul_le_mul_of_nonneg_left hns_bd (ratSq_nonneg L)
    grind
  have hsum_bd : normSq (fun j => P.corr w j - P.corr (hat j) j) ≤
      (n : Rat) * (ratSq L * (4 * Δ2 + 2 * actualStepSq steps β0)) := by
    unfold normSq; rw [← finSum_const (n := n)]; exact finSum_le hcorr_bd
  have hsq_bd : ratSq (h1 - E_w) ≤
      ((n : Rat) * ratSq L * Dbox2) * (4 * Δ2 + 2 * actualStepSq steps β0) := by
    have h1' := Rat.mul_le_mul_of_nonneg_right hsum_bd (normSq_nonneg (vecSub βstar w))
    have h2' := Rat.mul_le_mul_of_nonneg_left hdiam
      (Rat.mul_nonneg (Rat.le_of_lt hnPos)
        (Rat.mul_nonneg (ratSq_nonneg L) (by grind : 0 ≤ 4 * Δ2 + 2 * actualStepSq steps β0)))
    grind
  have hdenPos : 0 < 8 * (n : Rat) * ratSq L * Dbox2 := by
    have hL2 : 0 < ratSq L := rat_mul_pos hLpos hLpos
    exact rat_mul_pos (rat_mul_pos (rat_mul_pos (by decide) hnPos) hL2) hDboxPos
  have haPos : 0 < a_ccd := rat_div_pos hcMin hdenPos
  have hmul1 := Rat.mul_le_mul_of_nonneg_left hsq_bd (Rat.le_of_lt haPos)
  have haCancel : a_ccd * (((n : Rat) * ratSq L * Dbox2) * (4 * Δ2 + 2 * actualStepSq steps β0)) =
      (cMin / 8) * (4 * Δ2 + 2 * actualStepSq steps β0) := by
    dsimp only [a_ccd]
    have hne : 8 * (n : Rat) * ratSq L * Dbox2 ≠ 0 := by grind
    grind
  rw [haCancel] at hmul1
  have hpath2 : (cMin / 8) * (4 * Δ2 + 2 * actualStepSq steps β0) ≤ h0 - h1 + E_fl := by
    have hstep_le : 4 * Δ2 + 2 * actualStepSq steps β0 ≤
        (8 / cMin) * (h0 - h1) + (2 * E_path + 4 * Δ2) := by
      dsimp only [h0, h1, final]; grind
    have hm := Rat.mul_le_mul_of_nonneg_left hstep_le
      (rat_div_nonneg (Rat.le_of_lt hcMin) (by decide : (0 : Rat) < 8))
    have heq : (cMin / 8) * ((8 / cMin) * (h0 - h1) + (2 * E_path + 4 * Δ2)) =
        h0 - h1 + E_fl := by
      dsimp only [E_fl]
      have hne : cMin ≠ 0 := by grind
      grind
    rwa [heq] at hm
  grind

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
      grind
    | succ m ih =>
      have hcast : ((m + 1 : Nat) : Rat) = (m : Rat) + 1 := by simp [Rat.natCast_add]
      rw [hcast]
      have hm0 : (0 : Rat) ≤ (m : Rat) := (Rat.natCast_le_natCast).mpr (Nat.zero_le m)
      have hdec : (m : Rat) * (F (x (m + 1)) - F xStar) ≤ (m : Rat) * (F (x m) - F xStar) :=
        Rat.mul_le_mul_of_nonneg_left (by have := hmono m; grind) hm0
      have hst := h3pt m
      grind
  have hKpos : (0 : Rat) < (K : Rat) := (Rat.natCast_lt_natCast).mpr hK
  have htK := htele K
  have hnn : 0 ≤ (L / 2) * normSq (vecSub (x K) xStar) :=
    Rat.mul_nonneg (rat_div_nonneg hL (by decide)) (normSq_nonneg _)
  have hnum : (K : Rat) * (F (x K) - F xStar) ≤
      (L / 2) * normSq (vecSub (x 0) xStar) + (K : Rat) * delta := by grind
  have hdiv := rat_div_le_div_of_nonneg_right hnum hKpos
  have hl : (K : Rat) * (F (x K) - F xStar) / (K : Rat) = F (x K) - F xStar := by
    have hne : (K : Rat) ≠ 0 := by grind
    grind
  have hr : ((L / 2) * normSq (vecSub (x 0) xStar) + (K : Rat) * delta) / (K : Rat) =
      (L * normSq (vecSub (x 0) xStar)) / (2 * (K : Rat)) + delta := by
    have hne : (K : Rat) ≠ 0 := by grind
    grind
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
    rw [rat_abs_eq, rat_abs_eq]; split <;> split <;> grind
  exact rat_sq_le_sq_of_abs_le habs

/-- **Explicit Coercivity Sublevel-Ball Diameter for Elitist / Exclusive LASSO (`<= std3`):**
If `½‖y - Xβ‖₂² + (λ_min / 2) ∑_g (∑_{j ∈ g} |β_j|)² ≤ ½‖y‖₂²`, then `‖β‖₂² ≤ ‖y‖₂² / λ_min`! -/
public theorem elitist_sublevel_normSq_le {n : Nat} {lamMin ySq : Rat}
    (hlam : 0 < lamMin) (β : RVec n)
    (hsub : (lamMin / 2) * normSq β ≤ (1 / 2) * ySq) :
    normSq β ≤ ySq / lamMin := by
  rw [rat_le_div_iff hlam]; grind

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
    have hd_nn : 0 ≤ d k :=
      Rat.le_trans (Rat.mul_nonneg (Rat.le_of_lt hb) (ratSq_nonneg _)) hd_ge
    rw [hnext k]
    have hacc := guardNext_accepted_le (h := h k) (hProp := h k - Dhat k) rfl hd_nn (hupper k)
    grind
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
    rw [rat_div_le_iff hden]; grind
  · simp only [hle, ↓reduceIte]
    have hpos : 0 < r.num := by omega
    have hdenPos : 0 < r.den := r.den_pos
    have hdenR : (0 : Rat) < (r.den : Rat) := Rat.natCast_pos.mpr hdenPos
    have hdiv : r.num.toNat ≤ ((r.num.toNat + r.den - 1) / r.den) * r.den := by
      have hdm := Nat.div_add_mod (r.num.toNat + r.den - 1) r.den
      have hmlt := Nat.mod_lt (r.num.toNat + r.den - 1) hdenPos
      rw [Nat.mul_comm] at hdm
      omega
    have hdivR : (r.num : Rat) ≤
        (((r.num.toNat + r.den - 1) / r.den : Nat) : Rat) * (r.den : Rat) := by
      have hc := Rat.natCast_le_natCast.mpr hdiv
      rw [Rat.natCast_mul] at hc
      have hnr : ((r.num.toNat : Nat) : Rat) = (r.num : Rat) := by
        rw [← Rat.intCast_natCast, Int.toNat_of_nonneg (by omega)]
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

@[expose] public def D_box2 {n p : Nat} {B : BwenProblem n p} (_R : BwenBoxRegime B) : Rat :=
  finSum (fun j : Fin p => ratSq (B.hi j - B.lo j))

@[expose] public def a_ccd : Rat := R.cMin / (8 * (p : Rat) * ratSq R.L * R.D_box2)

@[expose] public def E_floor_rho0 : Rat := (R.cMin / 4) * (R.E_path + 2 * R.Δ2_bd)

public theorem boxFeas_abs_le {β : RVec p} (hβ : B.BoxFeas β) (j : Fin p) :
    (β j).abs ≤ R.M_β := by
  have ⟨hlo, hhi⟩ := hβ j
  have ⟨hloA, hhiA⟩ := R.hbox j
  rw [rat_abs_le_iff] at hloA hhiA ⊢
  grind

public theorem M_r_nonneg : 0 ≤ R.M_r := by
  unfold M_r
  have := Rat.mul_nonneg (Rat.mul_nonneg (Rat.natCast_nonneg (a := p)) R.hMX) R.hMβ
  have := R.hMy; grind

public theorem c_max_nonneg : 0 ≤ R.c_max := by
  unfold c_max
  have := Rat.mul_nonneg (Rat.natCast_nonneg (a := n)) (ratSq_nonneg R.M_X)
  have := R.hMρ; grind

public theorem M_g_nonneg : 0 ≤ R.M_g := by
  unfold M_g
  have := Rat.mul_nonneg (Rat.mul_nonneg (Rat.natCast_nonneg (a := n)) (ratSq_nonneg R.M_X)) R.hMβ
  have := Rat.mul_nonneg (Rat.mul_nonneg (Rat.natCast_nonneg (a := n)) R.hMX) R.M_r_nonneg
  grind

public theorem G_1_nonneg : 0 ≤ R.G_1 := by
  unfold G_1
  have := Rat.mul_nonneg (Rat.mul_nonneg (Rat.natCast_nonneg (a := n)) R.hMX) R.M_r_nonneg
  have := Rat.mul_nonneg R.hMρ R.hMβ
  have := R.hMlam; grind

public theorem δ_r0_nonneg : 0 ≤ R.δ_r0 := by
  unfold δ_r0
  have hp : (0 : Rat) ≤ 2 * (p : Rat) := by have := Rat.natCast_nonneg (a := p); grind
  have h1 := Rat.mul_nonneg (Rat.mul_nonneg hp (Rat.le_of_lt u64_pos)) R.M_r_nonneg
  have h2 := Rat.mul_nonneg hp (Rat.le_of_lt eta64_pos)
  grind

public theorem δ_rMax_nonneg : 0 ≤ R.δ_rMax := by
  unfold δ_rMax
  have hp12 : (0 : Rat) ≤ 12 * (p : Rat) := by have := Rat.natCast_nonneg (a := p); grind
  have hp6 : (0 : Rat) ≤ 6 * (p : Rat) := by have := Rat.natCast_nonneg (a := p); grind
  have h1 := Rat.mul_nonneg (Rat.mul_nonneg hp12 (Rat.le_of_lt u64_pos)) R.M_r_nonneg
  have h2 := Rat.mul_nonneg hp6 (Rat.le_of_lt eta64_pos)
  grind

public theorem M_rHat_nonneg : 0 ≤ R.M_rHat := by
  unfold M_rHat; have := R.M_r_nonneg; have := R.δ_rMax_nonneg; grind

public theorem δ_col_nonneg : 0 ≤ R.δ_col := by
  unfold δ_col
  have h1 := Rat.mul_nonneg (Rat.mul_nonneg (Rat.natCast_nonneg (a := n))
    (Rat.natCast_nonneg (a := n))) (Rat.le_of_lt u64_pos)
  have h2 := Rat.mul_nonneg h1 (ratSq_nonneg R.M_X)
  have h3 := Rat.mul_nonneg (Rat.natCast_nonneg (a := n)) (Rat.le_of_lt eta64_pos)
  grind

public theorem δ_a_nonneg : 0 ≤ R.δ_a := by
  unfold δ_a
  have h1u : 0 ≤ 1 + u64 := by have := u64_pos; grind
  have h1 := Rat.mul_nonneg h1u R.δ_col_nonneg
  have h2 := Rat.mul_nonneg (Rat.le_of_lt u64_pos) R.c_max_nonneg
  grind

public theorem δ_c_nonneg : 0 ≤ R.δ_c := by
  unfold δ_c δ_dot δ_drift δ_diag
  have h1u : 0 ≤ 1 + u64 := by have := u64_pos; grind
  have hdot : 0 ≤ 2 * (n : Rat) * (n : Rat) * u64 * R.M_X * R.M_rHat + 2 * (n : Rat) * eta64 := by
    have h1 := Rat.mul_nonneg (Rat.mul_nonneg (Rat.natCast_nonneg (a := n))
      (Rat.natCast_nonneg (a := n))) (Rat.le_of_lt u64_pos)
    have h2 := Rat.mul_nonneg (Rat.mul_nonneg h1 R.hMX) R.M_rHat_nonneg
    have h3 := Rat.mul_nonneg (Rat.natCast_nonneg (a := n)) (Rat.le_of_lt eta64_pos)
    grind
  have hdrift : 0 ≤ (n : Rat) * R.M_X * R.δ_rMax :=
    Rat.mul_nonneg (Rat.mul_nonneg (Rat.natCast_nonneg (a := n)) R.hMX) R.δ_rMax_nonneg
  have hdiag : 0 ≤ (1 + u64) * R.δ_col * R.M_β + u64 * (n : Rat) * ratSq R.M_X * R.M_β + eta64 := by
    have h1 := Rat.mul_nonneg (Rat.mul_nonneg h1u R.δ_col_nonneg) R.hMβ
    have h2 := Rat.mul_nonneg (Rat.mul_nonneg (Rat.mul_nonneg (Rat.le_of_lt u64_pos)
      (Rat.natCast_nonneg (a := n))) (ratSq_nonneg R.M_X)) R.hMβ
    have h3 := eta64_pos
    grind
  have h4 := Rat.mul_nonneg h1u (by grind :
    0 ≤ (2 * (n : Rat) * (n : Rat) * u64 * R.M_X * R.M_rHat + 2 * (n : Rat) * eta64) +
        (n : Rat) * R.M_X * R.δ_rMax +
        ((1 + u64) * R.δ_col * R.M_β + u64 * (n : Rat) * ratSq R.M_X * R.M_β + eta64))
  have h5 := Rat.mul_nonneg (Rat.le_of_lt u64_pos) R.M_g_nonneg
  grind

public theorem aMin_pos : 0 < R.aMin := by
  unfold aMin; split
  · rename_i h; exact rat_div_pos h (by decide)
  · exact rat_div_pos R.hcMinPos (by decide)

public theorem ε_coord_nonneg : 0 ≤ R.ε_coord := by
  unfold ε_coord
  have h2u : 0 ≤ (2 + u64) * u64 :=
    Rat.mul_nonneg (by have := u64_pos; grind) (Rat.le_of_lt u64_pos)
  have hmg : 0 ≤ R.M_g + R.δ_c := by have := R.M_g_nonneg; have := R.δ_c_nonneg; grind
  have h1 := Rat.mul_nonneg h2u hmg
  have h2 := rat_div_nonneg (by have := R.δ_c_nonneg; grind :
    0 ≤ (2 + u64) * u64 * (R.M_g + R.δ_c) + R.δ_c) R.aMin_pos
  have h3 := rat_div_nonneg (Rat.mul_nonneg R.M_g_nonneg R.δ_a_nonneg)
    (rat_mul_pos R.aMin_pos R.hcMinPos)
  have h4 := eta64_pos
  grind

public theorem Δ2_bd_nonneg : 0 ≤ R.Δ2_bd :=
  Rat.mul_nonneg (Rat.natCast_nonneg (a := p)) (ratSq_nonneg R.ε_coord)

public theorem E_step_nonneg : 0 ≤ R.E_step := by
  unfold E_step
  have h1 := Rat.mul_nonneg (rat_div_nonneg R.c_max_nonneg (by decide : (0 : Rat) < 2))
    (ratSq_nonneg R.ε_coord)
  have h2 := Rat.mul_nonneg R.G_1_nonneg R.ε_coord_nonneg
  grind

public theorem E_path_nonneg : 0 ≤ R.E_path := by
  unfold E_path
  have h1 := Rat.mul_nonneg (rat_div_nonneg (by decide : (0 : Rat) ≤ 4) R.hcMinPos) R.E_step_nonneg
  have h2 := Rat.mul_nonneg (by decide : (0 : Rat) ≤ 2) (ratSq_nonneg R.ε_coord)
  exact Rat.mul_nonneg (Rat.natCast_nonneg (a := p)) (by grind)

public theorem E_w_nonneg : 0 ≤ R.E_w := by
  unfold E_w
  have h1 : 0 ≤ (n : Rat) * (p : Rat) * ratSq R.M_X + R.M_ρ := by
    have := Rat.mul_nonneg (Rat.mul_nonneg (Rat.natCast_nonneg (a := n))
      (Rat.natCast_nonneg (a := p))) (ratSq_nonneg R.M_X)
    have := R.hMρ; grind
  have h2 := Rat.mul_nonneg
    (rat_div_nonneg (Rat.mul_nonneg (Rat.natCast_nonneg (a := p)) h1) (by decide : (0 : Rat) < 2))
    (ratSq_nonneg R.ε_coord)
  have h3 := Rat.mul_nonneg
    (Rat.mul_nonneg (Rat.natCast_nonneg (a := p)) R.G_1_nonneg) R.ε_coord_nonneg
  grind

public theorem E_cyc_nonneg (hρPos : 0 < R.ρMin) : 0 ≤ R.E_cyc := by
  unfold E_cyc bwenCycleRatioC
  have hcNN : 0 ≤ (4 * (p : Rat) * ratSq R.L) / ratSq R.ρMin :=
    rat_div_nonneg (Rat.mul_nonneg (by have := Rat.natCast_nonneg (a := p); grind)
      (ratSq_nonneg R.L)) (rat_mul_pos hρPos hρPos)
  have hnum : 0 ≤ R.E_w + ((p : Rat) * ratSq R.L / R.ρMin) * (R.E_path + 4 * R.Δ2_bd) := by
    have h1 := rat_div_nonneg (Rat.mul_nonneg (Rat.natCast_nonneg (a := p)) (ratSq_nonneg R.L))
      hρPos
    have h1b : 0 ≤ R.E_path + 4 * R.Δ2_bd := by
      have := R.E_path_nonneg; have := R.Δ2_bd_nonneg; grind
    have h2 := Rat.mul_nonneg h1 h1b
    have := R.E_w_nonneg; grind
  exact rat_div_nonneg hnum (by grind)

public theorem a_ccd_pos (hDboxPos : 0 < R.D_box2) (hLpos : 0 < R.L) : 0 < R.a_ccd := by
  unfold a_ccd
  have hpPos : (0 : Rat) < (p : Rat) := Rat.natCast_pos.mpr (by have := R.hDims; omega)
  have hden := rat_mul_pos (rat_mul_pos (rat_mul_pos (by decide : (0 : Rat) < 8) hpPos)
    (rat_mul_pos hLpos hLpos)) hDboxPos
  exact rat_div_pos R.hcMinPos hden

end BwenBoxRegime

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
  have hcNN : 0 ≤ c := by
    dsimp only [c, bwenCycleRatioC]
    exact rat_div_nonneg (Rat.mul_nonneg (by
      have := Rat.natCast_nonneg (a := p); grind) (ratSq_nonneg L)) (rat_mul_pos hρ hρ)
  have h1cPos : 0 < 1 + c := by grind
  have hq0 : 0 ≤ q := rat_div_nonneg hcNN h1cPos
  have hq1 : q < 1 := by
    dsimp only [q, bwenCycleFactorQ]
    have hdiv := rat_div_le_div_of_nonneg_right (show c ≤ 1 + c by grind) h1cPos
    have hne : c / (1 + c) ≠ 1 := fun h => by
      have := congrArg (· * (1 + c)) h; grind
    have h1 : (1 + c) / (1 + c) = 1 := by grind
    rw [h1] at hdiv; grind
  have hMarginPos : 0 < tol - E_cyc / (1 - q) := by grind
  by_cases hSmall : H0 ≤ tol - E_cyc / (1 - q)
  · have hqLe1 := ratPow_le_one hq0 (Rat.le_of_lt hq1) K
    have h2 := Rat.mul_le_mul_of_nonneg_right hqLe1 hH0nn
    grind
  · have hK' : (if (tol - E_cyc / (1 - q) ≤ 0 || H0 ≤ tol - E_cyc / (1 - q)) then 0
        else max 1 (ratCeilNat (c * (H0 / (tol - E_cyc / (1 - q)))))) ≤ K := hK
    have hnot1 : ¬(tol - E_cyc / (1 - q) ≤ 0) := by grind
    simp only [hnot1, hSmall, decide_false, Bool.or_false, Bool.false_eq_true, ↓reduceIte] at hK'
    by_cases hc0 : c = 0
    · have hqZ : q = 0 := by
        have hqe : q = c / (1 + c) := rfl
        rw [hqe, hc0]; grind
      cases K with
      | zero => omega
      | succ k =>
        rw [ratPow_succ, hqZ]
        have : (0 : Rat) * ratPow 0 k * H0 = 0 := by grind
        grind
    · have hcPos : 0 < c := by grind
      have hqPos : 0 < q := rat_div_pos hcPos h1cPos
      have hBern := ratPow_le_inv_bernoulli hqPos hq1 K
      have h1q_q : (1 - q) / q = 1 / c := by
        dsimp only [q, bwenCycleFactorQ]
        have : 1 + c ≠ 0 := by grind
        have : c ≠ 0 := by grind
        grind
      rw [h1q_q] at hBern
      have hK_ge : c * (H0 / (tol - E_cyc / (1 - q))) ≤ (K : Rat) :=
        Rat.le_trans (rat_le_ratCeilNat _)
          (Rat.natCast_le_natCast.mpr (Nat.le_trans (Nat.le_max_right _ _) hK'))
      have hdenGe : H0 / (tol - E_cyc / (1 - q)) ≤ 1 + (K : Rat) * (1 / c) := by
        have h1 := rat_div_le_div_of_nonneg_right hK_ge hcPos
        have heq1 : c * (H0 / (tol - E_cyc / (1 - q))) / c = H0 / (tol - E_cyc / (1 - q)) := by
          have : c ≠ 0 := by grind
          grind
        have heq2 : (K : Rat) / c = (K : Rat) * (1 / c) := by grind
        rw [heq1, heq2] at h1; grind
      have hinv := rat_one_div_le_one_div (rat_div_pos (by grind) hMarginPos) hdenGe
      have hinvEq : 1 / (H0 / (tol - E_cyc / (1 - q))) = (tol - E_cyc / (1 - q)) / H0 := by
        have : H0 ≠ 0 := by grind
        have : tol - E_cyc / (1 - q) ≠ 0 := by grind
        grind
      rw [hinvEq] at hinv
      have hqK : ratPow q K ≤ (tol - E_cyc / (1 - q)) / H0 := Rat.le_trans hBern hinv
      have hmul := Rat.mul_le_mul_of_nonneg_right hqK hH0nn
      have hcancel : (tol - E_cyc / (1 - q)) / H0 * H0 = tol - E_cyc / (1 - q) := by
        have : H0 ≠ 0 := by grind
        grind
      rw [hcancel] at hmul; grind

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
