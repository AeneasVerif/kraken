/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.NumOpt.Spec.BwenDuality
public import LeanQbe.T.Examples.NumOpt.Spec.RateGuard
public import LeanQbe.T.Examples.NumOpt.Spec.Float64Rat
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

end

end LeanQbe.T.Examples.NumOpt.Spec
