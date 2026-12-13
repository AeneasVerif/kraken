/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.NumOpt.Spec.Convex.BwenConvergence
public import LeanQbe.T.Examples.NumOpt.Interval.Float64ModelBridge3
import Init.Grind
meta import LeanQbe.T.Native.Std3Guard

/-!
# `NumOpt.Spec.DualGapTermination`: Primal-to-Dual-Gap & Outward-Rounding Termination (`<= std3`)

Pure Tier-0 (`Init`/`Rat` only, `0` Mathlib, `<= std3`) mathematical theory bridging primal
suboptimality of `bwen_vsolv_solve_and_check_bytes` to guaranteed outward-rounded certificate
acceptance (`f64_sub_hi P_hi D_lo ≤ tol`):

1. **Exact Rational Primal-to-Dual-Gap Theory (Zero `Real`, Zero `sqrt`):**
   - `BwenProblem.stationary_of_global_min`: any box-feasible global minimizer `β*` is fixed by
     every coordinate target `B.coordTarget β* j = β* j`.
   - `BwenProblem.conjCoord_attained` & `BwenProblem.conjCoord_lipschitz`: every coordinate
     conjugate `conjCoord j` on a finite box `[lo j, hi j]` is attained and Lipschitz with constant
     `max (|lo j|, |hi j|)`.
   - `BwenProblem.dualGap_le_of_primal_err_rho` (**Regime A, `ρMin > 0` — Linear `O(ε)`!**):
     for any global minimizer `β*`, box-feasible `β`, and dual witness `θ` (exact residual `B.res β`
     or perturbed rounded residual `θ̂`):
     $$P(\beta) - D(\theta) \le \Big(3 + \frac{2 \|X\|_F^2}{\rho_{\min}}\Big)(P(\beta) - P(\beta^*))
       + \Big(1 + \frac{\|X\|_F^2}{\rho_{\min}}\Big) \|\theta - B.\mathrm{res}\;\beta\|_2^2.$$
   - `BwenProblem.dualGap_le_of_primal_err_box` (**Regime B, `ρ = 0` finite box — `O(√ε)`!**):
     exact rational AM-GM linearized form for any target `η > 0`:
     $$P(\beta) - D(\theta) \le \Big(3 + \frac{2 D_{\mathrm{box}}^2 \|X\|_F^2}{\eta}\Big)
       (P(\beta) - P(\beta^*)) + \frac{\eta}{2}
       + \Big(1 + \frac{D_{\mathrm{box}}^2 \|X\|_F^2}{\eta}\Big) \|\theta -
       B.\mathrm{res}\;\beta\|_2^2.$$
2. **IEEE-754 Binary64 Outward-Rounding Error & No-Overflow Primitives:**
   - Tight finiteness and `2 * u64 * |x| + 2 * eta64` step bounds for `f64NextUp`/`f64NextDn` and
     `ivNextUp`/`ivNextDn` across `|x| ≤ 2^1000`.
   - Uniform `4 * u64 * |z| + 4 * eta64` accuracy & finiteness bounds for
   `f64_{add,sub,mul,div}_{lo,hi}`
     and `f64_sqrt_hi` across `|z| ≤ 2^900`.
3. **Computable Certification Error Floors & Dual-Gap Iteration Bounds:**
   - Explicit computable rational floors `E_primal_hi`, `E_dual_lo`, `E_cert_rho`,
     `primalTargetRho`, `primalTargetBox`, and iteration bounds `bwenDualGapIterBoundRho` /
     `bwenDualGapIterBoundBox` on `BwenBoxRegime B`.
   - Pure outward-rounded termination theorems `dual_gap_cert_of_primal_err_rho` and
     `dual_gap_cert_of_primal_err_box`: once primal suboptimality hits the computable primal target,
     `f64_sub_hi P_hi D_lo` is finite, nonnegative, and `≤ tol`!
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.NumOpt.Spec

open Float.Model

/-! ## 1. Exact Rational Primal-to-Dual-Gap Theorems (`<= std3`) -/

namespace BwenProblem

variable {m n : Nat} (P : BwenProblem m n)

/-- Frobenius norm squared `‖X‖_F² = ∑_j ‖X_j‖₂²` of the design matrix `X`. -/
@[expose] public def frobSq : Rat :=
  finSum (fun j : Fin n => P.colSq j)

/-- Squared box diameter `D_box² = ∑_j (hi j - lo j)²`. -/
@[expose] public def boxDiamSq : Rat :=
  finSum (fun j : Fin n => ratSq (P.hi j - P.lo j))

public section

theorem frobSq_nonneg : 0 ≤ P.frobSq :=
  finSum_nonneg fun j => normSq_nonneg (P.col j)

theorem boxDiamSq_nonneg : 0 ≤ P.boxDiamSq :=
  finSum_nonneg fun j => ratSq_nonneg (P.hi j - P.lo j)

theorem frobSq_le_of_entry_bound {M_X : Rat} (hX : ∀ i j, (P.X i j).abs ≤ M_X) :
    P.frobSq ≤ (m : Rat) * (n : Rat) * ratSq M_X := by
  unfold frobSq
  have hcol : ∀ j : Fin n, P.colSq j ≤ (m : Rat) * ratSq M_X := fun j => by
    unfold colSq normSq col
    rw [← finSum_const (n := m)]
    refine finSum_le fun i => rat_sq_le_sq_of_abs_le ?_
    have hMX : 0 ≤ M_X := Rat.le_trans (rat_abs_nonneg (P.X i j)) (hX i j)
    rw [rat_abs_eq M_X]; simp [hMX, hX i j]
  have h1 : finSum (fun j : Fin n => P.colSq j) ≤ (n : Rat) * ((m : Rat) * ratSq M_X) := by
    rw [← finSum_const (n := n)]; exact finSum_le hcol
  grind

/-- Every box-feasible global minimizer `β*` is coordinate-wise stationary
(`coordTarget β* j = β* j`). -/
public theorem stationary_of_global_min {βstar : RVec n}
    (hstar : P.BoxFeas βstar) (hmin : ∀ γ, P.BoxFeas γ → P.obj βstar ≤ P.obj γ) :
    ∀ j : Fin n, P.coordTarget βstar j = βstar j := by
  intro j
  have hgain0 : P.coordGain βstar j = 0 := by
    have h1 := P.coordGain_nonneg hstar j
    have h2 : P.obj βstar ≤ P.obj (setCoord βstar j (P.coordTarget βstar j)) :=
      hmin _ (P.setCoord_boxFeas hstar j (P.coordTarget_boxFeas βstar j))
    unfold coordGain at h1 ⊢; grind
  have hq := P.coordGain_ge_half_quad hstar j
  rw [hgain0] at hq
  have hcpos := P.curv_pos j
  have hsq0 : ratSq (P.coordTarget βstar j - βstar j) = 0 := by
    have hnn := ratSq_nonneg (P.coordTarget βstar j - βstar j)
    by_cases hz : ratSq (P.coordTarget βstar j - βstar j) = 0
    · exact hz
    · have hpos : 0 < ratSq (P.coordTarget βstar j - βstar j) := by grind
      have hmul := rat_mul_pos (rat_div_pos hcpos (by decide : (0 : Rat) < 2)) hpos
      grind
  have := (ratSq_eq_zero_iff _).mp hsq0
  grind

/-- Every coordinate Fenchel conjugate `P.conjCoord j v` on finite box `[lo j, hi j]` is attained
at some box-feasible `z ∈ [lo j, hi j]`. -/
public theorem conjCoord_attained (j : Fin n) (v : Rat) :
    ∃ z : Rat, (P.lo j ≤ z ∧ z ≤ P.hi j) ∧ P.conjCoord j v = v * z - P.penCoord j z := by
  unfold conjCoord
  by_cases hrho : 0 < P.rho j
  · simp only [hrho, ↓reduceIte]
    exact ⟨_, ratClamp_mem (P.hbox j), rfl⟩
  · simp only [hrho, ↓reduceIte]
    have hrho0 : P.rho j = 0 := by have := P.hrho j; grind
    have hpen0 : v * 0 - P.penCoord j 0 = 0 := by
      unfold penCoord ratPosPart ratNegPart ratSq; rw [hrho0]; simp; grind
    by_cases h0in : P.lo j ≤ 0 ∧ 0 ≤ P.hi j
    · simp only [h0in, and_self, ↓reduceIte]
      split
      · split
        · exact ⟨0, h0in, hpen0.symm⟩
        · exact ⟨P.hi j, ⟨P.hbox j, Rat.le_refl⟩, rfl⟩
      · split
        · exact ⟨0, h0in, hpen0.symm⟩
        · exact ⟨P.lo j, ⟨Rat.le_refl, P.hbox j⟩, rfl⟩
    · simp only [h0in, ↓reduceIte]
      split
      · exact ⟨P.hi j, ⟨P.hbox j, Rat.le_refl⟩, rfl⟩
      · exact ⟨P.lo j, ⟨Rat.le_refl, P.hbox j⟩, rfl⟩

/-- **Coordinate Conjugate Lipschitz Bound (`<= std3`):**
For finite box `[lo j, hi j]`, `P.conjCoord j` is Lipschitz with constant
`M_j := max (|lo j|, |hi j|)` (and hence bounded by any `M_β ≥ |lo j|, |hi j|`). -/
public theorem conjCoord_lipschitz (j : Fin n) {M_j : Rat}
    (hlo : (P.lo j).abs ≤ M_j) (hhi : (P.hi j).abs ≤ M_j) (v₁ v₂ : Rat) :
    (P.conjCoord j v₁ - P.conjCoord j v₂).abs ≤ M_j * (v₁ - v₂).abs := by
  have hone : ∀ a b : Rat, P.conjCoord j a - P.conjCoord j b ≤ M_j * (a - b).abs := by
    intro a b
    obtain ⟨z, hz, hval⟩ := P.conjCoord_attained j a
    have hfen := P.penCoord_fenchel_ineq j b hz
    have hzAbs : z.abs ≤ M_j := by
      rw [rat_abs_le_iff] at hlo hhi ⊢; grind
    have hlin : (a - b) * z ≤ M_j * (a - b).abs := by
      have h1 := rat_le_abs ((a - b) * z)
      rw [rat_abs_mul] at h1
      have h2 := Rat.mul_le_mul_of_nonneg_left hzAbs (rat_abs_nonneg (a - b))
      grind
    grind
  have h1 := hone v₁ v₂
  have h2 := hone v₂ v₁
  have hsym : (v₂ - v₁).abs = (v₁ - v₂).abs := by
    rw [show v₂ - v₁ = -(v₁ - v₂) by grind, rat_abs_neg]
  rw [hsym] at h2
  rw [rat_abs_le_iff]; exact ⟨by grind, h1⟩

/-- **Strongly-Convex Coordinate Conjugate Quadratic Expansion (`<= std3`):**
At any stationary minimizer `β*` (`v* = P.corr β*`) with `0 < P.rho j`, for ANY `v : Rat`:
`P.conjCoord j v - P.conjCoord j (v* j) ≤ (v - v* j) * β* j + (v - v* j)² / (2 * P.rho j)`. -/
public theorem conjCoord_sub_stationary_le_rho {βstar : RVec n}
    (hstar : P.BoxFeas βstar) (hstat : ∀ j, P.coordTarget βstar j = βstar j)
    (j : Fin n) (hρj : 0 < P.rho j) (v : Rat) :
    P.conjCoord j v - P.conjCoord j (P.corr βstar j) ≤
      (v - P.corr βstar j) * βstar j + ratSq (v - P.corr βstar j) / (2 * P.rho j) := by
  obtain ⟨z, hz, hval⟩ := P.conjCoord_attained j v
  have hpen := P.penCoord_ge_of_coordTarget βstar j hz
  dsimp only at hpen
  rw [hstat j] at hpen
  have hset : setCoord βstar j (βstar j) = βstar := by
    funext i; unfold setCoord; by_cases hij : i = j <;> simp [hij]
  rw [hset] at hpen
  have hfenStar := P.penCoord_fenchel_ineq j (P.corr βstar j) (hstar j)
  let r := v - P.corr βstar j
  let d := z - βstar j
  have hyoung : r * d - (P.rho j / 2) * ratSq d ≤ ratSq r / (2 * P.rho j) := by
    have hsq := ratSq_nonneg (r - P.rho j * d)
    have hdiv := rat_div_nonneg hsq (by grind : 0 < 2 * P.rho j)
    have halg : ratSq (r - P.rho j * d) / (2 * P.rho j) =
        ratSq r / (2 * P.rho j) - r * d + (P.rho j / 2) * ratSq d := by
      unfold ratSq
      have hne : P.rho j ≠ 0 := by grind
      grind
    grind
  dsimp only [r, d] at hyoung
  grind

/-- **Finite-Box Coordinate Conjugate Linear Expansion (`<= std3`, valid at `ρ = 0`!):**
At any stationary minimizer `β*` (`v* = P.corr β*`), for ANY `v : Rat`:
`P.conjCoord j v - P.conjCoord j (v* j) ≤ (v - v* j) * β* j + (P.hi j - P.lo j) * |v - v* j|`. -/
public theorem conjCoord_sub_stationary_le_box {βstar : RVec n}
    (hstar : P.BoxFeas βstar) (hstat : ∀ j, P.coordTarget βstar j = βstar j)
    (j : Fin n) (v : Rat) :
    P.conjCoord j v - P.conjCoord j (P.corr βstar j) ≤
      (v - P.corr βstar j) * βstar j + (P.hi j - P.lo j) * (v - P.corr βstar j).abs := by
  obtain ⟨z, hz, hval⟩ := P.conjCoord_attained j v
  have hpen := P.penCoord_ge_of_coordTarget βstar j hz
  dsimp only at hpen
  rw [hstat j] at hpen
  have hset : setCoord βstar j (βstar j) = βstar := by
    funext i; unfold setCoord; by_cases hij : i = j <;> simp [hij]
  rw [hset] at hpen
  have hfenStar := P.penCoord_fenchel_ineq j (P.corr βstar j) (hstar j)
  have hρnn : 0 ≤ (P.rho j / 2) * ratSq (z - βstar j) :=
    Rat.mul_nonneg (rat_div_nonneg (P.hrho j) (by decide)) (ratSq_nonneg _)
  have hdiam : (z - βstar j).abs ≤ P.hi j - P.lo j := by
    have h1 := hstar j
    rw [rat_abs_le_iff]; grind
  have hlin : (v - P.corr βstar j) * (z - βstar j) ≤
      (P.hi j - P.lo j) * (v - P.corr βstar j).abs := by
    have h1 := rat_le_abs ((v - P.corr βstar j) * (z - βstar j))
    rw [rat_abs_mul] at h1
    have h2 := Rat.mul_le_mul_of_nonneg_left hdiam (rat_abs_nonneg (v - P.corr βstar j))
    grind
  grind

/-- Exact dual-suboptimality cancellation identity around `θ* = P.res β*`:
`D(θ*) - D(θ) = ½‖θ - θ*‖₂² + ∑_j (conjCoord j (X_jᵀ θ) - conjCoord j (X_jᵀ θ*) - β*_j (X_jᵀ(θ -
θ*)))`. -/
public theorem dualObj_sub_stationary_eq (βstar : RVec n) (θ : RVec m) :
    P.dualObj (P.res βstar) - P.dualObj θ =
      (1 / 2) * normSq (vecSub θ (P.res βstar)) +
      finSum (fun j => P.conjCoord j (P.xtVec θ j) - P.conjCoord j (P.corr βstar j) -
        (P.xtVec θ j - P.corr βstar j) * βstar j) := by
  unfold dualObj
  have hxtDiff : ∀ j : Fin n,
      P.xtVec θ j - P.corr βstar j = P.xtVec (vecSub θ (P.res βstar)) j := by
    intro j; unfold xtVec corr dot vecSub
    rw [← finSum_sub]; exact finSum_congr fun i => by grind
  have hdotAdj : finSum (fun j => (P.xtVec θ j - P.corr βstar j) * βstar j) =
      dot (P.matVec βstar) (vecSub θ (P.res βstar)) := by
    rw [P.dot_matVec βstar (vecSub θ (P.res βstar))]
    exact finSum_congr fun j => by rw [hxtDiff j]; grind
  have hquad :
      (dot P.y (P.res βstar) - (1 / 2) * normSq (P.res βstar)) -
      (dot P.y θ - (1 / 2) * normSq θ) +
      dot (P.matVec βstar) (vecSub θ (P.res βstar)) =
      (1 / 2) * normSq (vecSub θ (P.res βstar)) := by
    unfold dot normSq res vecSub ratSq
    have h1 : finSum (fun i => P.y i * (P.y i - P.matVec βstar i)) -
        finSum (fun i => P.y i * θ i) +
        finSum (fun i => P.matVec βstar i * (θ i - (P.y i - P.matVec βstar i))) =
        finSum (fun i => (P.y i - P.matVec βstar i) * ((P.y i - P.matVec βstar i) - θ i)) := by
      rw [← finSum_sub, ← finSum_add]
      exact finSum_congr fun i => by grind
    have h2 : finSum (fun i => (θ i - (P.y i - P.matVec βstar i)) *
          (θ i - (P.y i - P.matVec βstar i))) =
        finSum (fun i => θ i * θ i) -
        finSum (fun i => (P.y i - P.matVec βstar i) * (P.y i - P.matVec βstar i)) +
        2 * finSum (fun i => (P.y i - P.matVec βstar i) * ((P.y i - P.matVec βstar i) - θ i)) := by
      rw [← finSum_mul_left, ← finSum_sub, ← finSum_add]
      exact finSum_congr fun i => by grind
    grind
  have hsum : finSum (fun j => P.conjCoord j (P.xtVec θ j) - P.conjCoord j (P.corr βstar j) -
      (P.xtVec θ j - P.corr βstar j) * βstar j) =
      finSum (fun j => P.conjCoord j (P.xtVec θ j)) -
      finSum (fun j => P.conjCoord j (P.corr βstar j)) -
      finSum (fun j => (P.xtVec θ j - P.corr βstar j) * βstar j) := by
    rw [finSum_sub, finSum_sub]
  have hcorrEq : (fun j => P.conjCoord j (P.xtVec (P.res βstar) j)) =
      (fun j => P.conjCoord j (P.corr βstar j)) := rfl
  rw [hcorrEq, hsum, hdotAdj]
  grind

/-- **Primal Fit Error Bound (`<= std3`):**
For any global minimizer `β*` and box-feasible `β`, `‖P.res β - P.res β*‖₂² ≤ 2 (P(β) - P(β*))`. -/
public theorem primal_err_normSq_res_le {βstar β : RVec n}
    (hstar : P.BoxFeas βstar) (hmin : ∀ γ, P.BoxFeas γ → P.obj βstar ≤ P.obj γ)
    (hβ : P.BoxFeas β) :
    normSq (vecSub (P.res β) (P.res βstar)) ≤ 2 * (P.obj β - P.obj βstar) := by
  have hstat := P.stationary_of_global_min hstar hmin
  have hstrong := P.residual_strong_duality_of_stationary hstar hstat
  have hcer := P.certified_primal_error (θ := P.res βstar) hstar hstat hβ
  unfold dualGap at hcer
  rw [hstrong] at hcer
  grind

/-- **Strongly-Convex Parameter Error Bound (`<= std3`):**
If `0 < ρMin ≤ P.rho j` for all `j`, then `‖β - β*‖₂² ≤ 2 (P(β) - P(β*)) / ρMin`. -/
public theorem primal_err_normSq_beta_le {ρMin : Rat} (hρ : 0 < ρMin)
    (hρLe : ∀ j, ρMin ≤ P.rho j) {βstar β : RVec n}
    (hstar : P.BoxFeas βstar) (hmin : ∀ γ, P.BoxFeas γ → P.obj βstar ≤ P.obj γ)
    (hβ : P.BoxFeas β) :
    normSq (vecSub β βstar) ≤ 2 * (P.obj β - P.obj βstar) / ρMin := by
  have hstat := P.stationary_of_global_min hstar hmin
  have hexp := P.obj_sub_expansion β βstar
  have hmatNN : 0 ≤ (1 / 2) * normSq (vecSub (P.matVec β) (P.matVec βstar)) :=
    Rat.mul_nonneg (rat_div_nonneg (by decide) (by decide)) (normSq_nonneg _)
  have hsumGe : (ρMin / 2) * normSq (vecSub β βstar) ≤
      finSum (fun j => P.penCoord j (β j) - P.penCoord j (βstar j)) -
      finSum (fun j => P.corr βstar j * (β j - βstar j)) := by
    rw [← finSum_sub]
    unfold normSq vecSub
    rw [← finSum_mul_left]
    refine finSum_le fun j => ?_
    have hpen := P.penCoord_ge_of_coordTarget βstar j (hβ j)
    dsimp only at hpen
    rw [hstat j] at hpen
    have hset : setCoord βstar j (βstar j) = βstar := by
      funext i; unfold setCoord; by_cases hij : i = j <;> simp [hij]
    rw [hset] at hpen
    have hρj := Rat.mul_le_mul_of_nonneg_right
      (rat_div_le_div_of_nonneg_right (hρLe j) (by decide : (0 : Rat) < 2))
      (ratSq_nonneg (β j - βstar j))
    grind
  rw [rat_le_div_iff hρ]; grind

/-- Frobenius operator norm bound `‖Xᵀ v‖₂² ≤ ‖X‖_F² · ‖v‖₂²`. -/
public theorem normSq_xtVec_le (v : RVec m) :
    normSq (P.xtVec v) ≤ P.frobSq * normSq v := by
  unfold normSq frobSq
  have hr : (finSum fun j : Fin n => P.colSq j) * (finSum fun i : Fin m => ratSq (v i)) =
      finSum fun j : Fin n => P.colSq j * finSum fun i : Fin m => ratSq (v i) := by
    rw [show (finSum fun j : Fin n => P.colSq j) * (finSum fun i : Fin m => ratSq (v i)) =
      (finSum fun i : Fin m => ratSq (v i)) * (finSum fun j : Fin n => P.colSq j) by grind,
      ← finSum_mul_left]
    exact finSum_congr fun j => by grind
  rw [hr]
  refine finSum_le fun j => ?_
  exact cauchy_schwarz_sq (P.col j) v

private theorem normSq_vecSub_triangle (a b c : RVec m) :
    normSq (vecSub a c) ≤ 2 * normSq (vecSub a b) + 2 * normSq (vecSub b c) := by
  unfold normSq vecSub
  rw [← finSum_mul_left, ← finSum_mul_left, ← finSum_add]
  refine finSum_le fun i => ?_
  have h := rat_sq_add_le_two_mul (a i - b i) (b i - c i)
  have heq : a i - b i + (b i - c i) = a i - c i := by grind
  rwa [heq] at h

/-- **MAIN DUAL-GAP THEOREM A — Linear `O(ε)` Primal-to-Dual-Gap Bound (`ρMin > 0`, `<= std3`):**
For ANY strongly-convex finite-box `BWEN` instance (`0 < ρMin ≤ P.rho j`), ANY global minimizer
`β*`, ANY box-feasible `β`, and ANY dual witness `θ` (exact `P.res β` or rounded `θ̂`):
$$P.\mathrm{dualGap}\;\beta\;\theta \le
  \Big(3 + \frac{2\,\|X\|_F^2}{\rho_{\min}}\Big)(P(\beta) - P(\beta^*))
  + \Big(1 + \frac{\|X\|_F^2}{\rho_{\min}}\Big)\|\theta - P.\mathrm{res}\;\beta\|_2^2!$$ -/
public theorem dualGap_le_of_primal_err_rho {ρMin : Rat} (hρ : 0 < ρMin)
    (hρLe : ∀ j, ρMin ≤ P.rho j) {βstar β : RVec n}
    (hstar : P.BoxFeas βstar) (hmin : ∀ γ, P.BoxFeas γ → P.obj βstar ≤ P.obj γ)
    (hβ : P.BoxFeas β) (θ : RVec m) :
    P.dualGap β θ ≤
      (3 + 2 * P.frobSq / ρMin) * (P.obj β - P.obj βstar) +
      (1 + P.frobSq / ρMin) * normSq (vecSub θ (P.res β)) := by
  have hstat := P.stationary_of_global_min hstar hmin
  have hstrong := P.residual_strong_duality_of_stationary hstar hstat
  have hdeq := P.dualObj_sub_stationary_eq βstar θ
  have hsumLe :
      finSum (fun j => P.conjCoord j (P.xtVec θ j) - P.conjCoord j (P.corr βstar j) -
        (P.xtVec θ j - P.corr βstar j) * βstar j) ≤
      (1 / (2 * ρMin)) * normSq (P.xtVec (vecSub θ (P.res βstar))) := by
    unfold normSq
    rw [← finSum_mul_left]
    refine finSum_le fun j => ?_
    have hρj : 0 < P.rho j := by have := hρLe j; grind
    have hc := P.conjCoord_sub_stationary_le_rho hstar hstat j hρj (P.xtVec θ j)
    have hxt : P.xtVec θ j - P.corr βstar j = P.xtVec (vecSub θ (P.res βstar)) j := by
      unfold xtVec corr dot vecSub; rw [← finSum_sub]; exact finSum_congr fun i => by grind
    have hden := rat_one_div_le_one_div (by grind : 0 < 2 * ρMin)
      (by have := hρLe j; grind : 2 * ρMin ≤ 2 * P.rho j)
    have hm := Rat.mul_le_mul_of_nonneg_right hden (ratSq_nonneg (P.xtVec θ j - P.corr βstar j))
    have he1 : 1 / (2 * P.rho j) * ratSq (P.xtVec θ j - P.corr βstar j) =
        ratSq (P.xtVec θ j - P.corr βstar j) / (2 * P.rho j) := by grind
    have he2 : 1 / (2 * ρMin) * ratSq (P.xtVec θ j - P.corr βstar j) =
        (1 / (2 * ρMin)) * ratSq (P.xtVec (vecSub θ (P.res βstar)) j) := by rw [hxt]
    grind
  have hxtBd := P.normSq_xtVec_le (vecSub θ (P.res βstar))
  have hinvNN : 0 ≤ 1 / (2 * ρMin) := rat_div_nonneg (by decide) (by grind)
  have hdualBd : P.dualObj (P.res βstar) - P.dualObj θ ≤
      ((1 + P.frobSq / ρMin) / 2) * normSq (vecSub θ (P.res βstar)) := by
    have hm := Rat.mul_le_mul_of_nonneg_left hxtBd hinvNN
    have halg : (1 / (2 * ρMin)) * (P.frobSq * normSq (vecSub θ (P.res βstar))) =
        (P.frobSq / (2 * ρMin)) * normSq (vecSub θ (P.res βstar)) := by
      have hne : ρMin ≠ 0 := by grind
      grind
    have halg2 : (1 / 2) * normSq (vecSub θ (P.res βstar)) +
        (P.frobSq / (2 * ρMin)) * normSq (vecSub θ (P.res βstar)) =
        ((1 + P.frobSq / ρMin) / 2) * normSq (vecSub θ (P.res βstar)) := by
      have hne : ρMin ≠ 0 := by grind
      grind
    grind
  have htri := normSq_vecSub_triangle θ (P.res β) (P.res βstar)
  have hresBd := P.primal_err_normSq_res_le hstar hmin hβ
  have hcoefNN : 0 ≤ (1 + P.frobSq / ρMin) / 2 :=
    rat_div_nonneg (by have := rat_div_nonneg P.frobSq_nonneg hρ; grind) (by decide)
  have hcomb := Rat.mul_le_mul_of_nonneg_left
    (show normSq (vecSub θ (P.res βstar)) ≤
        2 * normSq (vecSub θ (P.res β)) + 4 * (P.obj β - P.obj βstar) by grind) hcoefNN
  unfold dualGap
  have hsplit : P.obj β - P.dualObj θ =
      (P.obj β - P.obj βstar) + (P.dualObj (P.res βstar) - P.dualObj θ) := by
    rw [hstrong]; grind
  grind

/-- Exact residual specialization (`θ = P.res β`) of `dualGap_le_of_primal_err_rho` (`<= std3`):
`P.dualGap β (P.res β) ≤ (2 + P.frobSq / ρMin) * (P.obj β - P.obj β*)`. -/
public theorem dualGap_res_le_of_primal_err_rho {ρMin : Rat} (hρ : 0 < ρMin)
    (hρLe : ∀ j, ρMin ≤ P.rho j) {βstar β : RVec n}
    (hstar : P.BoxFeas βstar) (hmin : ∀ γ, P.BoxFeas γ → P.obj βstar ≤ P.obj γ)
    (hβ : P.BoxFeas β) :
    P.dualGap β (P.res β) ≤ (2 + P.frobSq / ρMin) * (P.obj β - P.obj βstar) := by
  have hstat := P.stationary_of_global_min hstar hmin
  have hstrong := P.residual_strong_duality_of_stationary hstar hstat
  have hdeq := P.dualObj_sub_stationary_eq βstar (P.res β)
  have hsumLe :
      finSum (fun j => P.conjCoord j (P.xtVec (P.res β) j) - P.conjCoord j (P.corr βstar j) -
        (P.xtVec (P.res β) j - P.corr βstar j) * βstar j) ≤
      (1 / (2 * ρMin)) * normSq (P.xtVec (vecSub (P.res β) (P.res βstar))) := by
    unfold normSq
    rw [← finSum_mul_left]
    refine finSum_le fun j => ?_
    have hρj : 0 < P.rho j := by have := hρLe j; grind
    have hc := P.conjCoord_sub_stationary_le_rho hstar hstat j hρj (P.xtVec (P.res β) j)
    have hxt : P.xtVec (P.res β) j - P.corr βstar j =
        P.xtVec (vecSub (P.res β) (P.res βstar)) j := by
      unfold xtVec corr dot vecSub; rw [← finSum_sub]; exact finSum_congr fun i => by grind
    have hden := rat_one_div_le_one_div (by grind : 0 < 2 * ρMin)
      (by have := hρLe j; grind : 2 * ρMin ≤ 2 * P.rho j)
    have hm := Rat.mul_le_mul_of_nonneg_right hden
      (ratSq_nonneg (P.xtVec (P.res β) j - P.corr βstar j))
    have he1 : 1 / (2 * P.rho j) * ratSq (P.xtVec (P.res β) j - P.corr βstar j) =
        ratSq (P.xtVec (P.res β) j - P.corr βstar j) / (2 * P.rho j) := by grind
    have he2 : 1 / (2 * ρMin) * ratSq (P.xtVec (P.res β) j - P.corr βstar j) =
        (1 / (2 * ρMin)) * ratSq (P.xtVec (vecSub (P.res β) (P.res βstar)) j) := by rw [hxt]
    grind
  have hxtBd := P.normSq_xtVec_le (vecSub (P.res β) (P.res βstar))
  have hinvNN : 0 ≤ 1 / (2 * ρMin) := rat_div_nonneg (by decide) (by grind)
  have hresBd := P.primal_err_normSq_res_le hstar hmin hβ
  have hcoefNN : 0 ≤ (1 + P.frobSq / ρMin) / 2 :=
    rat_div_nonneg (by have := rat_div_nonneg P.frobSq_nonneg hρ; grind) (by decide)
  have hm := Rat.mul_le_mul_of_nonneg_left hxtBd hinvNN
  have halg : (1 / (2 * ρMin)) * (P.frobSq * normSq (vecSub (P.res β) (P.res βstar))) =
      (P.frobSq / (2 * ρMin)) * normSq (vecSub (P.res β) (P.res βstar)) := by
    have hne : ρMin ≠ 0 := by grind
    grind
  have hdualBd : P.dualObj (P.res βstar) - P.dualObj (P.res β) ≤
      ((1 + P.frobSq / ρMin) / 2) * normSq (vecSub (P.res β) (P.res βstar)) := by
    have hne : ρMin ≠ 0 := by grind
    have halg2 : (1 / 2) * normSq (vecSub (P.res β) (P.res βstar)) +
        (P.frobSq / (2 * ρMin)) * normSq (vecSub (P.res β) (P.res βstar)) =
        ((1 + P.frobSq / ρMin) / 2) * normSq (vecSub (P.res β) (P.res βstar)) := by grind
    grind
  have hm2 := Rat.mul_le_mul_of_nonneg_left hresBd hcoefNN
  unfold dualGap
  have hsplit : P.obj β - P.dualObj (P.res β) =
      (P.obj β - P.obj βstar) + (P.dualObj (P.res βstar) - P.dualObj (P.res β)) := by
    rw [hstrong]; grind
  grind

/-- **MAIN DUAL-GAP THEOREM B — Finite-Box `O(√ε)` Primal-to-Dual-Gap Bound (`ρ = 0`, `<= std3`):**
Valid with ZERO strong convexity (`ρ = 0` allowed!): for ANY global minimizer `β*`, ANY box-feasible
`β`, ANY dual witness `θ`, and ANY rational AM-GM scale `η > 0`:
$$P.\mathrm{dualGap}\;\beta\;\theta \le
  \Big(3 + \frac{2\,D_{\mathrm{box}}^2 \|X\|_F^2}{\eta}\Big)(P(\beta) - P(\beta^*))
  + \frac{\eta}{2}
  + \Big(1 + \frac{D_{\mathrm{box}}^2 \|X\|_F^2}{\eta}\Big)\|\theta - P.\mathrm{res}\;\beta\|_2^2!$$
  -/
public theorem dualGap_le_of_primal_err_box {βstar β : RVec n}
    (hstar : P.BoxFeas βstar) (hmin : ∀ γ, P.BoxFeas γ → P.obj βstar ≤ P.obj γ)
    (hβ : P.BoxFeas β) (θ : RVec m) {η : Rat} (hη : 0 < η) :
    P.dualGap β θ ≤
      (3 + 2 * P.boxDiamSq * P.frobSq / η) * (P.obj β - P.obj βstar) +
      η / 2 +
      (1 + P.boxDiamSq * P.frobSq / η) * normSq (vecSub θ (P.res β)) := by
  have hstat := P.stationary_of_global_min hstar hmin
  have hstrong := P.residual_strong_duality_of_stationary hstar hstat
  have hdeq := P.dualObj_sub_stationary_eq βstar θ
  let S := finSum (fun j => (P.hi j - P.lo j) * (P.xtVec (vecSub θ (P.res βstar)) j).abs)
  have hsumLe :
      finSum (fun j => P.conjCoord j (P.xtVec θ j) - P.conjCoord j (P.corr βstar j) -
        (P.xtVec θ j - P.corr βstar j) * βstar j) ≤ S := by
    dsimp only [S]
    refine finSum_le fun j => ?_
    have hc := P.conjCoord_sub_stationary_le_box hstar hstat j (P.xtVec θ j)
    have hxt : P.xtVec θ j - P.corr βstar j = P.xtVec (vecSub θ (P.res βstar)) j := by
      unfold xtVec corr dot vecSub; rw [← finSum_sub]; exact finSum_congr fun i => by grind
    rw [hxt] at hc
    have hsub : P.conjCoord j (P.xtVec θ j) - P.conjCoord j (P.corr βstar j) -
        (P.xtVec θ j - P.corr βstar j) * βstar j =
        P.conjCoord j (P.xtVec θ j) - P.conjCoord j (P.corr βstar j) -
        P.xtVec (vecSub θ (P.res βstar)) j * βstar j := by rw [hxt]
    grind
  have hcs : ratSq S ≤ P.boxDiamSq * P.frobSq * normSq (vecSub θ (P.res βstar)) := by
    have h1 := cauchy_schwarz_sq (fun j => P.hi j - P.lo j)
      (fun j => (P.xtVec (vecSub θ (P.res βstar)) j).abs)
    have hnsAbs : normSq (fun j => (P.xtVec (vecSub θ (P.res βstar)) j).abs) =
        normSq (P.xtVec (vecSub θ (P.res βstar))) := by
      unfold normSq; exact finSum_congr fun j => rat_abs_sq _
    rw [hnsAbs] at h1
    have h2 := Rat.mul_le_mul_of_nonneg_left (P.normSq_xtVec_le (vecSub θ (P.res βstar)))
      P.boxDiamSq_nonneg
    unfold dot at h1
    unfold boxDiamSq at h2 ⊢
    change ratSq S ≤ (finSum fun j => ratSq (P.hi j - P.lo j)) * P.frobSq *
      normSq (vecSub θ (P.res βstar))
    change ratSq S ≤ (finSum fun j => ratSq (P.hi j - P.lo j)) *
      normSq (P.xtVec (vecSub θ (P.res βstar))) at h1
    grind
  have hamgm : S ≤ η / 2 + ratSq S / (2 * η) := by
    have hsq := ratSq_nonneg (S - η)
    have hdiv := rat_div_nonneg hsq (by grind : 0 < 2 * η)
    have hne : η ≠ 0 := by grind
    have halg : ratSq (S - η) / (2 * η) = ratSq S / (2 * η) - S + η / 2 := by
      unfold ratSq; grind
    grind
  have hSbd : S ≤ η / 2 + (P.boxDiamSq * P.frobSq / (2 * η)) * normSq (vecSub θ (P.res βstar)) := by
    have hdiv := rat_div_le_div_of_nonneg_right hcs (by grind : 0 < 2 * η)
    have hne : η ≠ 0 := by grind
    have heq : P.boxDiamSq * P.frobSq * normSq (vecSub θ (P.res βstar)) / (2 * η) =
        (P.boxDiamSq * P.frobSq / (2 * η)) * normSq (vecSub θ (P.res βstar)) := by grind
    grind
  have htri := normSq_vecSub_triangle θ (P.res β) (P.res βstar)
  have hresBd := P.primal_err_normSq_res_le hstar hmin hβ
  have hcoefNN : 0 ≤ (1 + P.boxDiamSq * P.frobSq / η) / 2 :=
    rat_div_nonneg (by
      have := rat_div_nonneg (Rat.mul_nonneg P.boxDiamSq_nonneg P.frobSq_nonneg) hη; grind)
      (by decide)
  have hne : η ≠ 0 := by grind
  have halg : (1 / 2) * normSq (vecSub θ (P.res βstar)) +
      (P.boxDiamSq * P.frobSq / (2 * η)) * normSq (vecSub θ (P.res βstar)) =
      ((1 + P.boxDiamSq * P.frobSq / η) / 2) * normSq (vecSub θ (P.res βstar)) := by grind
  have hm := Rat.mul_le_mul_of_nonneg_left
    (show normSq (vecSub θ (P.res βstar)) ≤
        2 * normSq (vecSub θ (P.res β)) + 4 * (P.obj β - P.obj βstar) by grind) hcoefNN
  unfold dualGap
  have hsplit : P.obj β - P.dualObj θ =
      (P.obj β - P.obj βstar) + (P.dualObj (P.res βstar) - P.dualObj θ) := by
    rw [hstrong]; grind
  grind

end

end BwenProblem

/-! ## 2. IEEE-754 Binary64 Outward-Rounding Error & No-Overflow Primitives (`<= std3`) -/

public section

private theorem isFloatNaN_false_of_finite {b : BitVec 64} (hb : f64IsFinite b = true) :
    isFloatNaN .d b = false := by
  have hfin := f64IsFinite_iff_isFinite b
  rw [hb] at hfin; dsimp only [isFloatNaN]
  cases hu : unpackFloat .d b <;> rw [hu] at hfin <;> cases hfin <;> rfl

private theorem bv64_xor_sign_inv (b : BitVec 64) :
    (b ^^^ 0x8000000000000000#64) ^^^ 0x8000000000000000#64 = b := by
  rw [BitVec.xor_assoc, BitVec.xor_self, BitVec.xor_zero]

private theorem bv64_and_abs_xor_sign (b : BitVec 64) :
    (b ^^^ 0x8000000000000000#64) &&& 0x7FFFFFFFFFFFFFFF#64 = b &&& 0x7FFFFFFFFFFFFFFF#64 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_xor]
  by_cases h63 : i = 63
  · subst h63; simp
  · have h0 : (0x8000000000000000#64 : BitVec 64).getLsbD i = false := by
      have heq : (0x8000000000000000 : Nat) = 2 ^ 63 := by decide
      rw [BitVec.getLsbD_ofNat, heq, Nat.testBit_two_pow]
      have hne : 63 ≠ i := by omega
      simp [hne]
    simp [h0]

/-- Any finite `binary64` with `|val(b)| ≤ 2^1000` has exponent `< 2046`. -/
public theorem f64Exp_lt_2046_of_abs_le {b : BitVec 64}
    (_hb : f64IsFinite b = true) (habs : (f64ValRat b).abs ≤ pow2Z 1000) :
    f64Exp b < 2046 := by
  by_cases hlt : f64Exp b < 2046
  · exact hlt
  · exfalso
    have hge : 2046 ≤ f64Exp b := by omega
    have hmag : pow2Z 1023 ≤ f64MagRat b := by
      unfold f64MagRat
      have hne0 : (f64Exp b == 0) = false := by simp only [beq_eq_false_iff_ne]; omega
      simp only [hne0, Bool.false_eq_true, ↓reduceIte]
      have h52 : pow2Z ((52 : Nat) : Int) ≤ ((2 ^ 52 + f64Mant b : Nat) : Rat) := by
        rw [pow2Z_ofNat_eq 52]; exact Rat.natCast_le_natCast.mpr (Nat.le_add_right _ _)
      have hpow : pow2Z 971 ≤ pow2Z ((f64Exp b : Int) - 1075) := pow2Z_le_of_le (by omega)
      have hm := Rat.mul_le_mul_of_nonneg_right h52 (Rat.le_of_lt (pow2Z_pos 971))
      have hm2 := Rat.mul_le_mul_of_nonneg_left hpow
        (Rat.natCast_nonneg (a := 2 ^ 52 + f64Mant b))
      have hadd : pow2Z ((52 : Nat) : Int) * pow2Z 971 = pow2Z 1023 := by rw [← pow2Z_add]; rfl
      grind
    rw [f64ValRat_abs] at habs
    have hlt2 : pow2Z 1000 < pow2Z 1023 := by
      have hle := pow2Z_le_of_le (show (1001 : Int) ≤ 1023 by omega)
      have h1 : pow2Z 1001 = 2 * pow2Z 1000 := by rw [← pow2Z_add_one]; rfl
      have hpos := pow2Z_pos 1000
      grind
    grind

private theorem f64IsFinite_f64NextUp_of_exp_lt {b : BitVec 64}
    (hexp : f64Exp b < 2046) : f64IsFinite (f64NextUp b) = true := by
  have hbFin : f64IsFinite b = true := (f64IsFinite_iff_exp_lt b).mpr (by omega)
  have hnotNan : ¬(0x7FF0000000000000#64 < (b &&& 0x7FFFFFFFFFFFFFFF#64)) := by
    intro hlt
    have hnan := (f64IsNaN_iff b).mpr hlt
    have hfin := f64IsFinite_iff_isFinite b
    rw [hbFin] at hfin; dsimp only [isFloatNaN] at hnan
    cases hu : unpackFloat .d b <;> rw [hu] at hnan hfin <;> cases hnan <;> cases hfin
  have hnotInf : (b == 0x7FF0000000000000#64) = false := by
    simp only [beq_eq_false_iff_ne]; intro heq; subst heq
    have : f64Exp 0x7FF0000000000000#64 = 2047 := rfl; omega
  unfold f64NextUp
  simp only [hnotNan, hnotInf, Bool.false_eq_true, ↓reduceIte]
  by_cases hz : (b &&& 0x7FFFFFFFFFFFFFFF#64) == 0#64
  · simp only [hz, ↓reduceIte]; exact f64IsFinite_ivEta
  · simp only [hz, Bool.false_eq_true, ↓reduceIte]
    have hmlt := f64Mant_lt b
    have hbeq := f64_toNat_decomp b
    have h2048 : 2 ^ 63 = 2048 * 2 ^ 52 := by decide
    have hpow64 : 2 ^ 64 = 2 ^ 63 + 2 ^ 63 := by omega
    by_cases hs : f64Sign b = true
    · simp only [hs, ↓reduceIte]
      have habsPos : 0 < (b &&& 0x7FFFFFFFFFFFFFFF#64).toNat := by
        by_cases h0 : (b &&& 0x7FFFFFFFFFFFFFFF#64) = 0#64
        · exact absurd (beq_iff_eq.mpr h0) hz
        · have hne : (b &&& 0x7FFFFFFFFFFFFFFF#64).toNat ≠ 0 := fun ht =>
            h0 (BitVec.eq_of_toNat_eq ht)
          omega
      rw [f64AbsBits_toNat] at habsPos
      simp only [hs, ↓reduceIte] at hbeq
      have hpred : (b - 1#64).toNat = b.toNat - 1 := by
        rw [BitVec.toNat_sub]; simp; omega
      have hsign' : f64Sign (b - 1#64) = true := by
        rw [f64Sign_iff_ge, hpred]; omega
      have hde' := f64_toNat_decomp (b - 1#64)
      simp only [hsign', ↓reduceIte, hpred] at hde'
      rw [f64IsFinite_iff_exp_lt]
      have hmlt' := f64Mant_lt (b - 1#64)
      have : f64Exp b * 2 ^ 52 + f64Mant b < 2046 * 2 ^ 52 := by
        have := Nat.mul_le_mul_right (2 ^ 52) (show f64Exp b ≤ 2045 by omega)
        omega
      omega
    · have hsf : f64Sign b = false := Bool.eq_false_iff.mpr hs
      simp only [hsf, Bool.false_eq_true, ↓reduceIte]
      simp only [hsf, Bool.false_eq_true, ↓reduceIte, Nat.zero_add] at hbeq
      have hbmul : b.toNat < 2046 * 2 ^ 52 := by
        have := Nat.mul_le_mul_right (2 ^ 52) (show f64Exp b ≤ 2045 by omega)
        omega
      have hsucc : (b + 1#64).toNat = b.toNat + 1 := by
        rw [BitVec.toNat_add]; simp; omega
      have hsign' : f64Sign (b + 1#64) = false :=
        Bool.eq_false_iff.mpr fun h => by rw [f64Sign_iff_ge, hsucc] at h; omega
      have hde' := f64_toNat_decomp (b + 1#64)
      simp only [hsign', Bool.false_eq_true, ↓reduceIte, Nat.zero_add, hsucc] at hde'
      rw [f64IsFinite_iff_exp_lt]
      have hmlt' := f64Mant_lt (b + 1#64)
      have h2047 : 2047 * 2 ^ 52 = 2046 * 2 ^ 52 + 2 ^ 52 := by omega
      have hpos52 := Nat.two_pow_pos 52
      omega

/-- Exact ULP upper bound on `f64NextUp b - b` for EVERY finite `b` with finite `f64NextUp b`:
`0 < val(f64NextUp b) - val(b) ≤ 2 * u64 * |val(b)| + 2 * eta64`. -/
private theorem f64ValRat_nextUp_sub_le {b : BitVec 64}
    (hbFin : f64IsFinite b = true) (hnextFin : f64IsFinite (f64NextUp b) = true) :
    f64ValRat (f64NextUp b) - f64ValRat b ≤ 2 * u64 * (f64ValRat b).abs + 2 * eta64 := by
  have hulp := half_ulp_le_mixed b
  by_cases hs : f64Sign b = false
  · rw [f64ValRat_nextUp_nonneg hs hbFin hnextFin]; grind
  · have hst : f64Sign b = true := by cases h : f64Sign b <;> simp_all
    let nb := b ^^^ 0x8000000000000000#64
    have hnbFin : f64IsFinite nb = true := by dsimp only [nb]; rwa [f64IsFinite_fneg]
    have hnbSign : f64Sign nb = false := by
      dsimp only [nb]; unfold f64Sign at hst ⊢; simp [hst]
    by_cases hnb0 : nb = 0#64
    · have hbNeg0 : b = 0x8000000000000000#64 := by
        have := congrArg (· ^^^ 0x8000000000000000#64) hnb0
        dsimp only [nb] at this
        simpa [bv64_xor_sign_inv] using this
      subst hbNeg0
      have h1 : f64NextUp 0x8000000000000000#64 = 1#64 := by decide
      rw [h1, f64ValRat_ivEta, f64ValRat_negZero]
      have := Rat.mul_nonneg (Rat.le_of_lt u64_pos) (rat_abs_nonneg (0 : Rat))
      grind
    · have hdn := f64ValRat_nextDn_pos hnbSign hnbFin hnb0
      have hnuEq : f64NextUp b = (f64NextDn nb) ^^^ 0x8000000000000000#64 := by
        unfold f64NextDn; dsimp only [nb]
        rw [bv64_xor_sign_inv, bv64_xor_sign_inv]
      rw [hnuEq, f64ValRat_neg, hdn]
      have hnbVal : f64ValRat nb = -f64ValRat b := f64ValRat_neg b
      have hnbUlp : f64UlpRat nb = f64UlpRat b := by
        unfold f64UlpRat; dsimp only [nb]; rw [f64Exp_fneg]
      rw [hnbVal, hnbUlp]
      have hulpPos := f64UlpRat_pos b
      split <;> grind

/-- Exact ULP upper bound on `b - f64NextDn b` for EVERY finite `b` with finite `f64NextDn b`:
`0 < val(b) - val(f64NextDn b) ≤ 2 * u64 * |val(b)| + 2 * eta64`. -/
public theorem f64ValRat_sub_nextDn_le {b : BitVec 64}
    (hbFin : f64IsFinite b = true) (hprevFin : f64IsFinite (f64NextDn b) = true) :
    f64ValRat b - f64ValRat (f64NextDn b) ≤ 2 * u64 * (f64ValRat b).abs + 2 * eta64 := by
  let nb := b ^^^ 0x8000000000000000#64
  have hnbFin : f64IsFinite nb = true := by dsimp only [nb]; rwa [f64IsFinite_fneg]
  have hnuFin : f64IsFinite (f64NextUp nb) = true := by
    unfold f64NextDn at hprevFin; rwa [f64IsFinite_fneg] at hprevFin
  have h := f64ValRat_nextUp_sub_le hnbFin hnuFin
  unfold f64NextDn; dsimp only [nb] at h ⊢
  rw [f64ValRat_neg, rat_abs_neg] at h
  rw [f64ValRat_neg]; grind

/-- Combined finiteness + tight error bound for `ivNextUp` whenever `|val(b)| ≤ 2^1000`. -/
public theorem ivNextUp_finite_and_err {b : BitVec 64}
    (hbFin : f64IsFinite b = true) (habs : (f64ValRat b).abs ≤ pow2Z 1000) :
    f64IsFinite (ivNextUp b) = true ∧
    f64ValRat b < f64ValRat (ivNextUp b) ∧
    f64ValRat (ivNextUp b) - f64ValRat b ≤ 2 * u64 * (f64ValRat b).abs + 2 * eta64 := by
  have hnan : isFloatNaN .d b = false := isFloatNaN_false_of_finite hbFin
  have hexp := f64Exp_lt_2046_of_abs_le hbFin habs
  have hupFin : f64IsFinite (f64NextUp b) = true := f64IsFinite_f64NextUp_of_exp_lt hexp
  rw [f64IsFinite_ivNextUp b hnan, ivNextUp_valRat_eq_f64NextUp b hnan]
  exact ⟨hupFin, f64ValRat_lt_nextUp hbFin hupFin, f64ValRat_nextUp_sub_le hbFin hupFin⟩

/-- Combined finiteness + tight error bound for `ivNextDn` whenever `|val(b)| ≤ 2^1000`. -/
public theorem ivNextDn_finite_and_err {b : BitVec 64}
    (hbFin : f64IsFinite b = true) (habs : (f64ValRat b).abs ≤ pow2Z 1000) :
    f64IsFinite (ivNextDn b) = true ∧
    f64ValRat (ivNextDn b) < f64ValRat b ∧
    f64ValRat b - f64ValRat (ivNextDn b) ≤ 2 * u64 * (f64ValRat b).abs + 2 * eta64 := by
  have hnan : isFloatNaN .d b = false := isFloatNaN_false_of_finite hbFin
  let nb := b ^^^ 0x8000000000000000#64
  have hnbFin : f64IsFinite nb = true := by dsimp only [nb]; rwa [f64IsFinite_fneg]
  have hnbAbs : (f64ValRat nb).abs ≤ pow2Z 1000 := by
    dsimp only [nb]; rwa [f64ValRat_neg, rat_abs_neg]
  have hexp := f64Exp_lt_2046_of_abs_le hnbFin hnbAbs
  have hdnFin : f64IsFinite (f64NextDn b) = true := by
    unfold f64NextDn; rw [f64IsFinite_fneg]
    exact f64IsFinite_f64NextUp_of_exp_lt hexp
  rw [f64IsFinite_ivNextDn b hnan, ivNextDn_valRat_eq_f64NextDn b hnan]
  exact ⟨hdnFin, f64NextDn_lt_valRat hbFin hdnFin, f64ValRat_sub_nextDn_le hbFin hdnFin⟩

/-- Universal outward-up rounding accuracy from `IsNearestF64` + `MixedRnErr`:
if `z` is a nearest finite `binary64` to exact `x` with `|x| ≤ 2^950`, then `ivNextUp z` is
finite and satisfies `x ≤ val(ivNextUp z) ≤ x + 4 * u64 * |x| + 4 * eta64`. -/
public theorem ivNextUp_of_nearest_bound {x : Rat} {z : BitVec 64}
    (hnear : IsNearestF64 x z) (hmix : MixedRnErr u64 eta64 x (f64ValRat z))
    (hx : x.abs ≤ pow2Z 950) :
    f64IsFinite (ivNextUp z) = true ∧
    x ≤ f64ValRat (ivNextUp z) ∧
    f64ValRat (ivNextUp z) ≤ x + 4 * u64 * x.abs + 4 * eta64 := by
  have huHalf : u64 ≤ (1 : Rat) / 2 := by
    unfold u64; rw [← pow2Z_neg_one]; exact pow2Z_le_of_le (by omega)
  have hzAbs : (f64ValRat z).abs ≤ (1 + u64) * x.abs + eta64 := by
    have htri := rat_abs_add_le (f64ValRat z - x) x
    rw [show f64ValRat z - x + x = f64ValRat z by grind] at htri
    unfold MixedRnErr at hmix; grind
  have hz1000 : (f64ValRat z).abs ≤ pow2Z 1000 := by
    have h1 : (1 + u64) * x.abs ≤ 2 * pow2Z 950 := by
      have hm := Rat.mul_le_mul_of_nonneg_left hx (by have := u64_pos; grind : 0 ≤ 1 + u64)
      have hm2 := Rat.mul_le_mul_of_nonneg_right (by grind : 1 + u64 ≤ 2)
        (Rat.le_of_lt (pow2Z_pos 950))
      grind
    have h2 : eta64 ≤ pow2Z 950 := pow2Z_le_of_le (by omega)
    have h3 : pow2Z 952 ≤ pow2Z 1000 := pow2Z_le_of_le (by omega)
    have h4 : pow2Z 952 = 4 * pow2Z 950 := by
      rw [show (952 : Int) = 951 + 1 by omega, pow2Z_add_one,
          show (951 : Int) = 950 + 1 by omega, pow2Z_add_one]; grind
    have hpos := pow2Z_pos 950
    grind
  obtain ⟨hupF, _, hstep⟩ := ivNextUp_finite_and_err hnear.1 hz1000
  have hnan : isFloatNaN .d z = false := isFloatNaN_false_of_finite hnear.1
  have hle : x ≤ f64ValRat (ivNextUp z) := by
    rw [ivNextUp_valRat_eq_f64NextUp z hnan]
    have hupF' : f64IsFinite (f64NextUp z) = true := by rwa [← f64IsFinite_ivNextUp z hnan]
    have hdnF' : f64IsFinite (f64NextDn z) = true := by
      have ⟨hf, _, _⟩ := ivNextDn_finite_and_err hnear.1 hz1000
      rwa [← f64IsFinite_ivNextDn z hnan]
    exact (nearest_bracketed_by_nextDn_nextUp hnear hdnF' hupF').2
  have hu2 : 2 * u64 * u64 ≤ u64 := by
    have hm := Rat.mul_le_mul_of_nonneg_right (by grind : 2 * u64 ≤ 1) (Rat.le_of_lt u64_pos)
    grind
  have huEta : 2 * u64 * eta64 ≤ eta64 := by
    have hm := Rat.mul_le_mul_of_nonneg_right (by grind : 2 * u64 ≤ 1) (Rat.le_of_lt eta64_pos)
    grind
  have hmZ := Rat.mul_le_mul_of_nonneg_left hzAbs (by have := u64_pos; grind : 0 ≤ 2 * u64)
  have hmSq := Rat.mul_le_mul_of_nonneg_right hu2 (rat_abs_nonneg x)
  unfold MixedRnErr at hmix
  have hdiff : f64ValRat z - x ≤ u64 * x.abs + eta64 := by rw [rat_abs_le_iff] at hmix; exact hmix.2
  exact ⟨hupF, hle, by grind⟩

/-- Universal outward-down rounding accuracy from `IsNearestF64` + `MixedRnErr`:
if `z` is a nearest finite `binary64` to exact `x` with `|x| ≤ 2^950`, then `ivNextDn z` is
finite and satisfies `x - 4 * u64 * |x| - 4 * eta64 ≤ val(ivNextDn z) ≤ x`. -/
public theorem ivNextDn_of_nearest_bound {x : Rat} {z : BitVec 64}
    (hnear : IsNearestF64 x z) (hmix : MixedRnErr u64 eta64 x (f64ValRat z))
    (hx : x.abs ≤ pow2Z 950) :
    f64IsFinite (ivNextDn z) = true ∧
    x - 4 * u64 * x.abs - 4 * eta64 ≤ f64ValRat (ivNextDn z) ∧
    f64ValRat (ivNextDn z) ≤ x := by
  have huHalf : u64 ≤ (1 : Rat) / 2 := by
    unfold u64; rw [← pow2Z_neg_one]; exact pow2Z_le_of_le (by omega)
  have hzAbs : (f64ValRat z).abs ≤ (1 + u64) * x.abs + eta64 := by
    have htri := rat_abs_add_le (f64ValRat z - x) x
    rw [show f64ValRat z - x + x = f64ValRat z by grind] at htri
    unfold MixedRnErr at hmix; grind
  have hz1000 : (f64ValRat z).abs ≤ pow2Z 1000 := by
    have h1 : (1 + u64) * x.abs ≤ 2 * pow2Z 950 := by
      have hm := Rat.mul_le_mul_of_nonneg_left hx (by have := u64_pos; grind : 0 ≤ 1 + u64)
      have hm2 := Rat.mul_le_mul_of_nonneg_right (by grind : 1 + u64 ≤ 2)
        (Rat.le_of_lt (pow2Z_pos 950))
      grind
    have h2 : eta64 ≤ pow2Z 950 := pow2Z_le_of_le (by omega)
    have h3 : pow2Z 952 ≤ pow2Z 1000 := pow2Z_le_of_le (by omega)
    have h4 : pow2Z 952 = 4 * pow2Z 950 := by
      rw [show (952 : Int) = 951 + 1 by omega, pow2Z_add_one,
          show (951 : Int) = 950 + 1 by omega, pow2Z_add_one]; grind
    have hpos := pow2Z_pos 950
    grind
  obtain ⟨hdnF, _, hstep⟩ := ivNextDn_finite_and_err hnear.1 hz1000
  have hnan : isFloatNaN .d z = false := isFloatNaN_false_of_finite hnear.1
  have hle : f64ValRat (ivNextDn z) ≤ x := by
    rw [ivNextDn_valRat_eq_f64NextDn z hnan]
    have hdnF' : f64IsFinite (f64NextDn z) = true := by rwa [← f64IsFinite_ivNextDn z hnan]
    have hupF' : f64IsFinite (f64NextUp z) = true := by
      have ⟨hf, _, _⟩ := ivNextUp_finite_and_err hnear.1 hz1000
      rwa [← f64IsFinite_ivNextUp z hnan]
    exact (nearest_bracketed_by_nextDn_nextUp hnear hdnF' hupF').1
  have hu2 : 2 * u64 * u64 ≤ u64 := by
    have hm := Rat.mul_le_mul_of_nonneg_right (by grind : 2 * u64 ≤ 1) (Rat.le_of_lt u64_pos)
    grind
  have huEta : 2 * u64 * eta64 ≤ eta64 := by
    have hm := Rat.mul_le_mul_of_nonneg_right (by grind : 2 * u64 ≤ 1) (Rat.le_of_lt eta64_pos)
    grind
  have hmZ := Rat.mul_le_mul_of_nonneg_left hzAbs (by have := u64_pos; grind : 0 ≤ 2 * u64)
  have hmSq := Rat.mul_le_mul_of_nonneg_right hu2 (rat_abs_nonneg x)
  unfold MixedRnErr at hmix
  have hdiff : -(u64 * x.abs + eta64) ≤ f64ValRat z - x := by
    rw [rat_abs_le_iff] at hmix; exact hmix.1
  exact ⟨hdnF, by grind, hle⟩

private theorem f64NextDn_finite_of_nonneg {b : BitVec 64}
    (hb : f64IsFinite b = true) (hnn : 0 ≤ f64ValRat b) :
    f64IsFinite (f64NextDn b) = true := by
  have hexp : f64Exp b < 2047 := (f64IsFinite_iff_exp_lt b).mp hb
  by_cases hz : (b &&& 0x7FFFFFFFFFFFFFFF#64) == 0#64
  · have hnb : ((b ^^^ 0x8000000000000000#64) &&& 0x7FFFFFFFFFFFFFFF#64) == 0#64 := by
      rw [bv64_and_abs_xor_sign]; exact hz
    have hup : f64NextUp (b ^^^ 0x8000000000000000#64) = 1#64 := by
      have hnotNan : ¬(0x7FF0000000000000#64 <
          ((b ^^^ 0x8000000000000000#64) &&& 0x7FFFFFFFFFFFFFFF#64)) := by
        rw [eq_of_beq hnb]; decide
      have hnotInf : ((b ^^^ 0x8000000000000000#64) == 0x7FF0000000000000#64) = false := by
        simp only [beq_eq_false_iff_ne]; intro heq
        have h0 := eq_of_beq hnb; rw [heq] at h0; revert h0; decide
      unfold f64NextUp; simp [hnotNan, hnotInf, hnb]
    unfold f64NextDn; rw [hup, f64IsFinite_fneg]; exact f64IsFinite_ivEta
  · have hpos : f64Sign b = false := by
      by_cases hs : f64Sign b = true
      · exfalso
        have hval : f64ValRat b = -f64MagRat b := by unfold f64ValRat; simp [hs]
        have hmag0 : f64MagRat b = 0 := by have := f64MagRat_nonneg b; grind
        have hbe := f64_toNat_decomp b
        simp only [hs, ↓reduceIte] at hbe
        have hex0 : f64Exp b = 0 ∧ f64Mant b = 0 := by
          unfold f64MagRat at hmag0
          by_cases he : f64Exp b == 0
          · simp only [he, ↓reduceIte] at hmag0
            have hm0 : (f64Mant b : Rat) = 0 := by
              have hp := pow2Z_pos (-1074); grind
            exact ⟨eq_of_beq he, by exact_mod_cast hm0⟩
          · simp only [he, Bool.false_eq_true, ↓reduceIte] at hmag0
            have hp := pow2Z_pos ((f64Exp b : Int) - 1075)
            have hge : (0 : Rat) < ((2 ^ 52 + f64Mant b : Nat) : Rat) :=
              Rat.natCast_pos.mpr (by have := Nat.two_pow_pos 52; omega)
            have := rat_mul_pos hge hp; grind
        have habs0 : (b &&& 0x7FFFFFFFFFFFFFFF#64) = 0#64 := by
          apply BitVec.eq_of_toNat_eq; rw [f64AbsBits_toNat, hbe, hex0.1, hex0.2]; simp
        exact absurd (beq_iff_eq.mpr habs0) hz
      · exact Bool.eq_false_iff.mpr hs
    have hnbSign : f64Sign (b ^^^ 0x8000000000000000#64) = true := by
      unfold f64Sign at hpos ⊢
      rw [BitVec.getLsbD_xor, hpos]; decide
    have hnbFin : f64IsFinite (b ^^^ 0x8000000000000000#64) = true := by
      rwa [f64IsFinite_fneg]
    have hnbNotNan : ¬(0x7FF0000000000000#64 <
        ((b ^^^ 0x8000000000000000#64) &&& 0x7FFFFFFFFFFFFFFF#64)) := by
      intro hlt
      have hnan := (f64IsNaN_iff _).mpr hlt
      have hfn := isFloatNaN_false_of_finite hnbFin
      rw [hnan] at hfn; cases hfn
    have hnbNotInf : ((b ^^^ 0x8000000000000000#64) == 0x7FF0000000000000#64) = false := by
      simp only [beq_eq_false_iff_ne]; intro heq; rw [heq] at hnbFin; revert hnbFin; decide
    have hnbNotZ : ((b ^^^ 0x8000000000000000#64) &&& 0x7FFFFFFFFFFFFFFF#64 == 0#64) = false := by
      rw [bv64_and_abs_xor_sign]; exact Bool.eq_false_iff.mpr hz
    unfold f64NextDn f64NextUp
    simp only [hnbNotNan, hnbNotInf, hnbNotZ, hnbSign, Bool.false_eq_true, ↓reduceIte]
    rw [f64IsFinite_fneg, f64IsFinite_iff_exp_lt]
    have hbe := f64_toNat_decomp (b ^^^ 0x8000000000000000#64)
    simp only [hnbSign, ↓reduceIte, f64Exp_fneg, f64Mant_fneg] at hbe
    have hmlt := f64Mant_lt b
    have habsPos : 0 < (b &&& 0x7FFFFFFFFFFFFFFF#64).toNat := by
      by_cases h0 : (b &&& 0x7FFFFFFFFFFFFFFF#64) = 0#64
      · exact absurd (beq_iff_eq.mpr h0) hz
      · have hne : (b &&& 0x7FFFFFFFFFFFFFFF#64).toNat ≠ 0 := fun ht =>
          h0 (BitVec.eq_of_toNat_eq ht)
        omega
    rw [f64AbsBits_toNat] at habsPos
    have hbeB := f64_toNat_decomp b
    simp only [hpos, Bool.false_eq_true, ↓reduceIte, Nat.zero_add] at hbeB
    have h2048 : 2 ^ 63 = 2048 * 2 ^ 52 := by decide
    have hpow64 : 2 ^ 64 = 2 ^ 63 + 2 ^ 63 := by omega
    have hlt63 : b.toNat < 2047 * 2 ^ 52 := by
      have := Nat.mul_le_mul_right (2 ^ 52) (show f64Exp b ≤ 2046 by omega); omega
    have hnbLt64 : (b ^^^ 0x8000000000000000#64).toNat < 2 ^ 64 :=
      (b ^^^ 0x8000000000000000#64).isLt
    have hnbPos : 1 ≤ (b ^^^ 0x8000000000000000#64).toNat := by omega
    have hpred : ((b ^^^ 0x8000000000000000#64) - 1#64).toNat =
        (b ^^^ 0x8000000000000000#64).toNat - 1 := by
      rw [BitVec.toNat_sub, show (1#64 : BitVec 64).toNat = 1 from rfl]
      omega
    have hs' : f64Sign ((b ^^^ 0x8000000000000000#64) - 1#64) = true := by
      rw [f64Sign_iff_ge, hpred]; omega
    have hde' := f64_toNat_decomp ((b ^^^ 0x8000000000000000#64) - 1#64)
    simp only [hs', ↓reduceIte, hpred] at hde'
    have hmlt' := f64Mant_lt ((b ^^^ 0x8000000000000000#64) - 1#64)
    omega

/-- Outward-rounded `f64_sqrt_hi` finiteness & rational upper bound for `0 ≤ x ≤ 2^900`:
given `hsFin : f64IsFinite (f64Sqrt x) = true`, `ivNextUp (f64Sqrt x)` is finite, nonnegative,
satisfies `val(x) ≤ val(r)²`, AND for EVERY `B ≥ 0` with `val(x) ≤ B²`,
`val(r) ≤ (1 + 8 * u64) * B + 8 * eta64`! -/
public theorem ivNextUp_sqrt_bound {x : BitVec 64}
    (hx : f64IsFinite x = true) (hxNN : 0 ≤ f64ValRat x) (hxBd : f64ValRat x ≤ pow2Z 900)
    (hsFin : f64IsFinite (f64Sqrt x) = true) :
    let r := ivNextUp (f64Sqrt x)
    f64IsFinite r = true ∧ 0 ≤ f64ValRat r ∧ f64ValRat x ≤ ratSq (f64ValRat r) ∧
    (∀ B : Rat, 0 ≤ B → f64ValRat x ≤ ratSq B →
      f64ValRat r ≤ (1 + 8 * u64) * B + 8 * eta64) := by
  intro r
  obtain ⟨hsNN, hdnSq, hupSq⟩ := sqrt_bracket_rat hx hxNN hsFin
  have hsNotNan : isFloatNaN .d (f64Sqrt x) = false := isFloatNaN_false_of_finite hsFin
  have hdnFin : f64IsFinite (f64NextDn (f64Sqrt x)) = true :=
    f64NextDn_finite_of_nonneg hsFin hsNN
  have hdnStep := f64ValRat_sub_nextDn_le hsFin hdnFin
  rw [rat_abs_eq (f64ValRat (f64Sqrt x)), ite_eq_left hsNN] at hdnStep
  have huSmall : 8 * u64 ≤ (1 : Rat) / 2 := by
    have h1 : 8 * u64 = pow2Z (-50) := by
      unfold u64
      rw [show (-50 : Int) = (-51) + 1 by omega, pow2Z_add_one,
          show (-51 : Int) = (-52) + 1 by omega, pow2Z_add_one,
          show (-52 : Int) = (-53) + 1 by omega, pow2Z_add_one]; grind
    rw [h1, ← pow2Z_neg_one]; exact pow2Z_le_of_le (by omega)
  have hsBound : ∀ B : Rat, 0 ≤ B → f64ValRat x ≤ ratSq B →
      f64ValRat (f64Sqrt x) ≤ (1 + 4 * u64) * B + 4 * eta64 := by
    intro B hB hBsq
    have hdnLeB : f64ValRat (f64NextDn (f64Sqrt x)) ≤ B := by
      by_cases hdnNN : 0 ≤ f64ValRat (f64NextDn (f64Sqrt x))
      · have hsq := hdnSq hdnFin hdnNN
        by_cases hle : f64ValRat (f64NextDn (f64Sqrt x)) ≤ B
        · exact hle
        · exfalso
          have hlt : B < f64ValRat (f64NextDn (f64Sqrt x)) := by grind
          have hsqLt : ratSq B < ratSq (f64ValRat (f64NextDn (f64Sqrt x))) := by
            unfold ratSq
            have h1 := rat_mul_pos (by grind : 0 < f64ValRat (f64NextDn (f64Sqrt x)) - B)
              (by grind : 0 < f64ValRat (f64NextDn (f64Sqrt x)) + B)
            grind
          grind
      · grind
    have h1 : (1 - 2 * u64) * f64ValRat (f64Sqrt x) ≤ B + 2 * eta64 := by grind
    have hdenPos : 0 < 1 - 2 * u64 := by have := u64_pos; grind
    have hdiv := rat_div_le_div_of_nonneg_right h1 hdenPos
    have hl : (1 - 2 * u64) * f64ValRat (f64Sqrt x) / (1 - 2 * u64) = f64ValRat (f64Sqrt x) := by
      have : 1 - 2 * u64 ≠ 0 := by grind
      grind
    rw [hl] at hdiv
    have hinv : 1 / (1 - 2 * u64) ≤ 1 + 4 * u64 := by
      rw [rat_div_le_iff hdenPos]
      have hsq : 0 ≤ 8 * u64 * u64 :=
        Rat.mul_nonneg (by have := u64_pos; grind) (Rat.le_of_lt u64_pos)
      have hle : 2 * u64 ≤ 4 * u64 * (1 - 2 * u64) := by
        have := Rat.mul_le_mul_of_nonneg_left (by grind : (1 : Rat) / 2 ≤ 1 - 2 * u64)
          (by have := u64_pos; grind : 0 ≤ 4 * u64)
        grind
      grind
    have hmul :=
      Rat.mul_le_mul_of_nonneg_left hinv (by have := eta64_pos; grind : 0 ≤ B + 2 * eta64)
    have hr : (B + 2 * eta64) * (1 / (1 - 2 * u64)) = (B + 2 * eta64) / (1 - 2 * u64) := by grind
    have he2 : 2 * eta64 * (1 + 4 * u64) ≤ 4 * eta64 := by
      have := Rat.mul_le_mul_of_nonneg_left (by grind : 1 + 4 * u64 ≤ 2)
        (by have := eta64_pos; grind : 0 ≤ 2 * eta64)
      grind
    grind
  have hsLe1000 : (f64ValRat (f64Sqrt x)).abs ≤ pow2Z 1000 := by
    rw [rat_abs_eq, ite_eq_left hsNN]
    have hB : f64ValRat x ≤ ratSq (pow2Z 450) := by
      unfold ratSq; rw [← pow2Z_add]; exact hxBd
    have hb := hsBound (pow2Z 450) (Rat.le_of_lt (pow2Z_pos 450)) hB
    have h1 : (1 + 4 * u64) * pow2Z 450 ≤ 2 * pow2Z 450 :=
      Rat.mul_le_mul_of_nonneg_right (by grind) (Rat.le_of_lt (pow2Z_pos 450))
    have h2 : 4 * eta64 ≤ pow2Z 450 := by
      have : 4 * eta64 = pow2Z (-1073) := by
        unfold eta64
        rw [show (-1073 : Int) = (-1074) + 1 by omega, pow2Z_add_one,
            show (-1074 : Int) = (-1075) + 1 by omega, pow2Z_add_one]; grind
      rw [this]; exact pow2Z_le_of_le (by omega)
    have h3 : 3 * pow2Z 450 ≤ pow2Z 1000 := by
      have h452 : pow2Z 452 = 4 * pow2Z 450 := by
        rw [show (452 : Int) = 451 + 1 by omega, pow2Z_add_one,
            show (451 : Int) = 450 + 1 by omega, pow2Z_add_one]; grind
      have hle := pow2Z_le_of_le (show (452 : Int) ≤ 1000 by omega)
      have hpos := pow2Z_pos 450
      grind
    grind
  obtain ⟨hrFin, hrGt, hrStep⟩ := ivNextUp_finite_and_err hsFin hsLe1000
  rw [rat_abs_eq (f64ValRat (f64Sqrt x)), ite_eq_left hsNN] at hrStep
  have hrSq : f64ValRat x ≤ ratSq (f64ValRat r) := by
    dsimp only [r]
    rw [ivNextUp_valRat_eq_f64NextUp _ hsNotNan]
    have hupF' : f64IsFinite (f64NextUp (f64Sqrt x)) = true := by
      rwa [← f64IsFinite_ivNextUp _ hsNotNan]
    exact hupSq hupF'
  refine ⟨hrFin, by grind, hrSq, fun B hB hBsq => ?_⟩
  have hb := hsBound B hB hBsq
  have h1 : (1 + 2 * u64) * ((1 + 4 * u64) * B + 4 * eta64) + 2 * eta64 ≤
      (1 + 8 * u64) * B + 8 * eta64 := by
    have hu2 : 8 * u64 * u64 ≤ 2 * u64 := by
      have := Rat.mul_le_mul_of_nonneg_right (by grind : 8 * u64 ≤ 2) (Rat.le_of_lt u64_pos); grind
    have huE : 8 * u64 * eta64 ≤ 2 * eta64 := by
      have := Rat.mul_le_mul_of_nonneg_right (by grind : 8 * u64 ≤ 2) (Rat.le_of_lt eta64_pos)
      grind
    have hmB := Rat.mul_le_mul_of_nonneg_right hu2 hB
    grind
  have hm := Rat.mul_le_mul_of_nonneg_left hb (by have := u64_pos; grind : 0 ≤ 1 + 2 * u64)
  dsimp only [r] at hrStep ⊢; grind

/-- Square-root-free product bound: from `0 ≤ a, 0 ≤ b`, `a² ≤ A`, `b² ≤ B`, and `A * B ≤ C²`
(`0 ≤ C`), deduce `a * b ≤ C`. -/
public theorem mul_le_of_sq_bounds {a b A B C : Rat}
    (_ha : 0 ≤ a) (_hb : 0 ≤ b) (hC : 0 ≤ C)
    (haSq : ratSq a ≤ A) (hbSq : ratSq b ≤ B) (hAB : A * B ≤ ratSq C) :
    a * b ≤ C := by
  have hprodSq : ratSq (a * b) ≤ ratSq C := by
    have h1 : ratSq (a * b) = ratSq a * ratSq b := by unfold ratSq; grind
    have hAnn : 0 ≤ A := Rat.le_trans (ratSq_nonneg a) haSq
    have h2 := Rat.mul_le_mul_of_nonneg_right haSq (ratSq_nonneg b)
    have h3 := Rat.mul_le_mul_of_nonneg_left hbSq hAnn
    grind
  by_cases hle : a * b ≤ C
  · exact hle
  · exfalso
    have hlt : C < a * b := by grind
    have hgt : ratSq C < ratSq (a * b) := by
      unfold ratSq
      have := rat_mul_pos (by grind : 0 < a * b - C) (by grind : 0 < a * b + C)
      grind
    grind

end

/-! ## 3. Computable Outward-Rounding Error Floors & Dual-Gap Iteration Bounds (`<= std3`) -/

namespace BwenBoxRegime

variable {n p : Nat} {B : BwenProblem n p} (R : BwenBoxRegime B)

/-- Upper bound `n * M_r²` on `‖B.res β‖₂²`. -/
@[expose] public def M_fit : Rat := (n : Rat) * ratSq R.M_r

/-- Upper bound `p * (M_lam * M_β + M_ρ * M_β²)` on the regularizer sum. -/
@[expose] public def M_reg : Rat :=
  (p : Rat) * (R.M_lam * R.M_β + R.M_ρ * ratSq R.M_β)

/-- Upper bound `n * M_X * M_rHat` on `|X_jᵀ θ̂|` for `|θ̂_i| ≤ M_rHat`. -/
@[expose] public def M_dual_v : Rat := (n : Rat) * R.M_X * R.M_rHat

/-- Upper bound `n * (M_y * M_rHat + M_rHat²)` on `|⟨y, θ̂⟩| + ‖θ̂‖₂²`. -/
@[expose] public def M_dfit : Rat := (n : Rat) * (R.M_y * R.M_rHat + ratSq R.M_rHat)

/-- Upper bound on `∑_j |conjCoord j (X_jᵀ θ̂)|`. -/
@[expose] public def M_conj : Rat :=
  (p : Rat) * (R.M_β * (R.M_dual_v + R.M_lam) + R.M_ρ * ratSq R.M_β)

/-- Entry-bound Frobenius squared upper bound `n * p * M_X² ≥ B.frobSq`. -/
@[expose] public def F_X2 : Rat := (n : Rat) * (p : Rat) * ratSq R.M_X

/-- Residual refresh perturbation squared `n * δ_r0² ≥ ‖θ̂ - B.res β‖₂²`. -/
@[expose] public def δ_res2 : Rat := (n : Rat) * ratSq R.δ_r0

/-- Computable outward-rounding overhead of `bwen_primal_upper` (`P_hi - B.obj β ≤ E_primal_hi`). -/
@[expose] public def E_primal_hi : Rat :=
  512 * ((n : Rat) + (p : Rat) + 1) * u64 * (R.M_fit + R.M_reg) +
  512 * ((n : Rat) * (p : Rat) + (n : Rat) + (p : Rat) + 1) * (R.M_r + R.M_ρ + 1) * eta64

/-- Per-coordinate dual correlation enclosure half-width in `bwen_group_conj_hi`
(valid for BOTH `iv_dot_f64` AND the `iv_dot_and_norm_f64` + `iv_norm_enclose_pair` fast path!). -/
@[expose] public def δ_dual_v : Rat :=
  64 * (n : Rat) * (n : Rat) * u64 * R.M_X * R.M_rHat +
  128 * (n : Rat) * (n : Rat) * u64 * (R.M_X + R.M_rHat + 1) * pow2Z (-537) +
  64 * (n : Rat) * eta64

/-- Per-coordinate conjugate rounding overhead of `bwen_coord_conj_hi_p`. -/
@[expose] public def δ_conj : Rat :=
  4 * R.M_β * R.δ_dual_v +
  128 * u64 * (R.M_β * (R.M_dual_v + R.M_lam) + R.M_ρ * ratSq R.M_β) +
  128 * (R.M_β + R.M_ρ + 1) * eta64 + 128 * pow2Z (-870)

/-- Computable outward-rounding overhead of `bwen_dual_lower` (`B.dualObj θ̂ - D_lo ≤ E_dual_lo`).
-/
@[expose] public def E_dual_lo : Rat :=
  128 * ((n : Rat) + 1) * u64 * R.M_dfit +
  2 * (p : Rat) * R.δ_conj +
  64 * ((p : Rat) + 1) * u64 * R.M_conj +
  128 * ((n : Rat) + (p : Rat) + 1) * eta64

/-- Regime A (`ρMin > 0`) primal-to-dual amplification factor `3 + 2 F_X2 / ρMin`. -/
@[expose] public def C_dual_rho : Rat := 3 + 2 * R.F_X2 / R.ρMin

/-- Regime A (`ρMin > 0`) residual-perturbation dual-gap overhead `(1 + F_X2 / ρMin) * δ_res2`. -/
@[expose] public def E_res_rho : Rat := (1 + R.F_X2 / R.ρMin) * R.δ_res2

/-- Regime A (`ρMin > 0`) total IEEE-754 outward-rounded certificate tolerance floor. -/
@[expose] public def E_cert_rho : Rat :=
  (1 + 4 * u64) * (R.E_res_rho + R.E_primal_hi + R.E_dual_lo) + 4 * eta64

/-- Regime A (`ρMin > 0`) primal suboptimality target guaranteeing `f64_sub_hi P_hi D_lo ≤ tol`. -/
@[expose] public def primalTargetRho (tol : Rat) : Rat :=
  (tol - R.E_cert_rho) / ((1 + 4 * u64) * R.C_dual_rho)

/-- Regime B (`ρ = 0`, finite box) base outward-rounding certificate floor. -/
@[expose] public def E_cert_box_base : Rat :=
  (1 + 4 * u64) * (R.E_primal_hi + R.E_dual_lo) + 4 * eta64

/-- Regime B (`ρ = 0`, finite box) exact dual-gap margin `η = (tol - E_cert_box_base) / (1 + 4 u)`.
-/
@[expose] public def dualMarginBox (tol : Rat) : Rat :=
  (tol - R.E_cert_box_base) / (1 + 4 * u64)

/-- Regime B (`ρ = 0`, finite box) primal suboptimality target guaranteeing
`f64_sub_hi P_hi D_lo ≤ tol`! -/
@[expose] public def primalTargetBox (tol : Rat) : Rat :=
  let η := R.dualMarginBox tol
  (η / 2 - (1 + R.D_box2 * R.F_X2 / η) * R.δ_res2) /
    (3 + 2 * R.D_box2 * R.F_X2 / η)

/-- **Computable A Priori Dual-Gap Iteration Bound (Regime A, `ρMin > 0`, `<= std3`):**
Running `≥ bwenDualGapIterBoundRho R H0 tol` covering cycles guarantees BOTH primal suboptimality
`≤ primalTargetRho tol` AND outward-rounded certificate acceptance `f64_sub_hi P_hi D_lo ≤ tol`! -/
@[expose] public def bwenDualGapIterBoundRho (H0 tol : Rat) : Nat :=
  bwenCodeIterBound p R.ρMin R.L R.E_cyc H0 (R.primalTargetRho tol)

/-- **Computable A Priori Dual-Gap Iteration Bound (Regime B, `ρ = 0` finite box, `<= std3`):**
Running `≥ bwenDualGapIterBoundBox R H0 tol` covering cycles guarantees BOTH primal suboptimality
`≤ primalTargetBox tol` AND outward-rounded certificate acceptance `f64_sub_hi P_hi D_lo ≤ tol`! -/
@[expose] public def bwenDualGapIterBoundBox (H0 tol : Rat) : Nat :=
  bwenCodeIterBoundRho0 R H0 (R.primalTargetBox tol)

/-- Positive-ridge no-underflow guard for `bwen_half_conj_hi`: every coordinate ridge is either
exact `0` or at least `2^{-200}` (automatically satisfied when `2^{-200} ≤ ρMin` or `∀ j, rho j =
0`). -/
@[expose] public def RhoWellSeparated {n p : Nat} {B : BwenProblem n p}
    (_R : BwenBoxRegime B) : Prop :=
  ∀ j : Fin p, B.rho j = 0 ∨ pow2Z (-200) ≤ B.rho j

public section

theorem M_fit_nonneg : 0 ≤ R.M_fit :=
  Rat.mul_nonneg Rat.natCast_nonneg (ratSq_nonneg R.M_r)

theorem M_reg_nonneg : 0 ≤ R.M_reg := by
  unfold M_reg
  have h1 := Rat.mul_nonneg R.hMlam R.hMβ
  have h2 := Rat.mul_nonneg R.hMρ (ratSq_nonneg R.M_β)
  exact Rat.mul_nonneg Rat.natCast_nonneg (by grind)

theorem M_dual_v_nonneg : 0 ≤ R.M_dual_v :=
  Rat.mul_nonneg (Rat.mul_nonneg Rat.natCast_nonneg R.hMX) R.M_rHat_nonneg

theorem M_dfit_nonneg : 0 ≤ R.M_dfit := by
  unfold M_dfit
  have h1 := Rat.mul_nonneg R.hMy R.M_rHat_nonneg
  have h2 := ratSq_nonneg R.M_rHat
  exact Rat.mul_nonneg Rat.natCast_nonneg (by grind)

theorem M_conj_nonneg : 0 ≤ R.M_conj := by
  unfold M_conj
  have h1 := Rat.mul_nonneg R.hMβ
    (by have := R.M_dual_v_nonneg; have := R.hMlam; grind : 0 ≤ R.M_dual_v + R.M_lam)
  have h2 := Rat.mul_nonneg R.hMρ (ratSq_nonneg R.M_β)
  exact Rat.mul_nonneg Rat.natCast_nonneg
    (by grind : 0 ≤ R.M_β * (R.M_dual_v + R.M_lam) + R.M_ρ * ratSq R.M_β)

theorem F_X2_nonneg : 0 ≤ R.F_X2 :=
  Rat.mul_nonneg (Rat.mul_nonneg Rat.natCast_nonneg Rat.natCast_nonneg) (ratSq_nonneg R.M_X)

theorem frobSq_le_F_X2 : B.frobSq ≤ R.F_X2 :=
  B.frobSq_le_of_entry_bound R.hX

theorem δ_res2_nonneg : 0 ≤ R.δ_res2 :=
  Rat.mul_nonneg Rat.natCast_nonneg (ratSq_nonneg R.δ_r0)

theorem E_primal_hi_nonneg : 0 ≤ R.E_primal_hi := by
  unfold E_primal_hi
  have hn := Rat.natCast_nonneg (a := n); have hp := Rat.natCast_nonneg (a := p)
  have hnp := Rat.mul_nonneg hn hp
  have h1 : 0 ≤ 512 * ((n : Rat) + (p : Rat) + 1) := by grind
  have h1' : 0 ≤ 512 * ((n : Rat) * (p : Rat) + (n : Rat) + (p : Rat) + 1) := by grind
  have h2 := Rat.mul_nonneg (Rat.mul_nonneg h1 (Rat.le_of_lt u64_pos))
    (by have := R.M_fit_nonneg; have := R.M_reg_nonneg; grind : 0 ≤ R.M_fit + R.M_reg)
  have h3 := Rat.mul_nonneg (Rat.mul_nonneg h1'
    (by have := R.M_r_nonneg; have := R.hMρ; grind : 0 ≤ R.M_r + R.M_ρ + 1))
    (Rat.le_of_lt eta64_pos)
  grind

theorem δ_dual_v_nonneg : 0 ≤ R.δ_dual_v := by
  unfold δ_dual_v
  have hn := Rat.natCast_nonneg (a := n)
  have h1 := Rat.mul_nonneg (Rat.mul_nonneg (Rat.mul_nonneg
    (Rat.mul_nonneg (by decide : (0 : Rat) ≤ 64) hn) hn) (Rat.le_of_lt u64_pos))
    (Rat.mul_nonneg R.hMX R.M_rHat_nonneg)
  have h2 := Rat.mul_nonneg (Rat.mul_nonneg (Rat.mul_nonneg
    (Rat.mul_nonneg (by decide : (0 : Rat) ≤ 128) hn) hn) (Rat.le_of_lt u64_pos))
    (Rat.mul_nonneg (by have := R.hMX; have := R.M_rHat_nonneg; grind : 0 ≤ R.M_X + R.M_rHat + 1)
      (Rat.le_of_lt (pow2Z_pos (-537))))
  have h3 := Rat.mul_nonneg (Rat.mul_nonneg (by decide : (0 : Rat) ≤ 64) hn)
    (Rat.le_of_lt eta64_pos)
  have heq1 : 64 * (n : Rat) * (n : Rat) * u64 * R.M_X * R.M_rHat =
      64 * (n : Rat) * (n : Rat) * u64 * (R.M_X * R.M_rHat) := by grind
  have heq2 : 128 * (n : Rat) * (n : Rat) * u64 * (R.M_X + R.M_rHat + 1) * pow2Z (-537) =
      128 * (n : Rat) * (n : Rat) * u64 * ((R.M_X + R.M_rHat + 1) * pow2Z (-537)) := by grind
  grind

theorem δ_conj_nonneg : 0 ≤ R.δ_conj := by
  unfold δ_conj
  have h1 := Rat.mul_nonneg (by have := R.hMβ; grind : 0 ≤ 4 * R.M_β) R.δ_dual_v_nonneg
  have h2a := Rat.mul_nonneg R.hMβ
    (by have := R.M_dual_v_nonneg; have := R.hMlam; grind : 0 ≤ R.M_dual_v + R.M_lam)
  have h2b := Rat.mul_nonneg R.hMρ (ratSq_nonneg R.M_β)
  have h2 := Rat.mul_nonneg (Rat.mul_nonneg (by decide : (0 : Rat) ≤ 128) (Rat.le_of_lt u64_pos))
    (by grind : 0 ≤ R.M_β * (R.M_dual_v + R.M_lam) + R.M_ρ * ratSq R.M_β)
  have h3 := Rat.mul_nonneg (by have := R.hMβ; have := R.hMρ; grind : 0 ≤ 128 * (R.M_β + R.M_ρ + 1))
    (Rat.le_of_lt eta64_pos)
  have h4 := pow2Z_pos (-870)
  grind

theorem E_dual_lo_nonneg : 0 ≤ R.E_dual_lo := by
  unfold E_dual_lo
  have hn := Rat.natCast_nonneg (a := n); have hp := Rat.natCast_nonneg (a := p)
  have h1 := Rat.mul_nonneg (Rat.mul_nonneg (by grind : 0 ≤ 128 * ((n : Rat) + 1))
    (Rat.le_of_lt u64_pos)) R.M_dfit_nonneg
  have h2 := Rat.mul_nonneg (by grind : 0 ≤ 2 * (p : Rat)) R.δ_conj_nonneg
  have h3 := Rat.mul_nonneg (Rat.mul_nonneg (by grind : 0 ≤ 64 * ((p : Rat) + 1))
    (Rat.le_of_lt u64_pos)) R.M_conj_nonneg
  have h4 := Rat.mul_nonneg (by grind : 0 ≤ 128 * ((n : Rat) + (p : Rat) + 1))
    (Rat.le_of_lt eta64_pos)
  grind

theorem C_dual_rho_pos (hρ : 0 < R.ρMin) : 0 < R.C_dual_rho := by
  unfold C_dual_rho
  have h1 := rat_div_nonneg (by have := R.F_X2_nonneg; grind : 0 ≤ 2 * R.F_X2) hρ
  grind

theorem E_cert_rho_pos (hρ : 0 < R.ρMin) : 0 < R.E_cert_rho := by
  unfold E_cert_rho E_res_rho
  have h1 : 0 ≤ (1 + R.F_X2 / R.ρMin) * R.δ_res2 :=
    Rat.mul_nonneg (by have := rat_div_nonneg R.F_X2_nonneg hρ; grind) R.δ_res2_nonneg
  have h2 := Rat.mul_nonneg (by have := u64_pos; grind : 0 ≤ 1 + 4 * u64)
    (by have := R.E_primal_hi_nonneg; have := R.E_dual_lo_nonneg; grind :
      0 ≤ (1 + R.F_X2 / R.ρMin) * R.δ_res2 + R.E_primal_hi + R.E_dual_lo)
  have h3 := eta64_pos
  grind

theorem E_cert_box_base_pos : 0 < R.E_cert_box_base := by
  unfold E_cert_box_base
  have h1 := Rat.mul_nonneg (by have := u64_pos; grind : 0 ≤ 1 + 4 * u64)
    (by have := R.E_primal_hi_nonneg; have := R.E_dual_lo_nonneg; grind :
      0 ≤ R.E_primal_hi + R.E_dual_lo)
  have h2 := eta64_pos
  grind

/-- **Pure Outward-Rounded Certificate Bridge (Regime A, `ρMin > 0`, `<= std3`):**
Once `β` is box-feasible with primal suboptimality `B.obj β - B.obj β* ≤ R.primalTargetRho tol`,
`θ̂` is within `R.δ_r0` per coordinate of `B.res β`, and `P_hi`, `D_lo`, `gap_hi` satisfy the
outward-rounding envelopes, then `gap_hi` is guaranteed nonnegative and `≤ tol`! -/
public theorem dual_gap_cert_of_primal_err_rho
    (hρ : 0 < R.ρMin) {βstar β : RVec p} {θ : RVec n} {P_hi D_lo gap_hi tol : Rat}
    (hstar : B.BoxFeas βstar) (hmin : ∀ γ, B.BoxFeas γ → B.obj βstar ≤ B.obj γ)
    (hβ : B.BoxFeas β)
    (hPrim : B.obj β - B.obj βstar ≤ R.primalTargetRho tol)
    (hθ : ∀ i : Fin n, (θ i - B.res β i).abs ≤ R.δ_r0)
    (hPhiLo : B.obj β ≤ P_hi) (hPhiHi : P_hi ≤ B.obj β + R.E_primal_hi)
    (hDloHi : D_lo ≤ B.dualObj θ) (hDloLo : B.dualObj θ - R.E_dual_lo ≤ D_lo)
    (hGapLo : P_hi - D_lo ≤ gap_hi)
    (hGapHi : gap_hi ≤ (P_hi - D_lo) + 4 * u64 * (P_hi - D_lo).abs + 4 * eta64) :
    0 ≤ gap_hi ∧ gap_hi ≤ tol := by
  have hweak := B.bwen_weak_duality hβ θ
  have hdiffNN : 0 ≤ P_hi - D_lo := by grind
  rw [rat_abs_eq (P_hi - D_lo), ite_eq_left hdiffNN] at hGapHi
  have hresSq : normSq (vecSub θ (B.res β)) ≤ R.δ_res2 := by
    unfold normSq vecSub δ_res2
    rw [← finSum_const (n := n)]
    refine finSum_le fun i => rat_sq_le_sq_of_abs_le ?_
    rw [rat_abs_eq R.δ_r0, ite_eq_left R.δ_r0_nonneg]; exact hθ i
  have hdg := B.dualGap_le_of_primal_err_rho hρ R.hrhoLo hstar hmin hβ θ
  have hfx := R.frobSq_le_F_X2
  have hPrimNN : 0 ≤ B.obj β - B.obj βstar := by have := hmin β hβ; grind
  have hfxDiv : B.frobSq / R.ρMin ≤ R.F_X2 / R.ρMin := rat_div_le_div_of_nonneg_right hfx hρ
  have hterm1 : (3 + 2 * B.frobSq / R.ρMin) * (B.obj β - B.obj βstar) ≤
      R.C_dual_rho * (B.obj β - B.obj βstar) := by
    unfold C_dual_rho
    exact Rat.mul_le_mul_of_nonneg_right (by grind) hPrimNN
  have hterm2 : (1 + B.frobSq / R.ρMin) * normSq (vecSub θ (B.res β)) ≤ R.E_res_rho := by
    unfold E_res_rho
    have h1 :=
      Rat.mul_le_mul_of_nonneg_right (by grind : 1 + B.frobSq / R.ρMin ≤ 1 + R.F_X2 / R.ρMin)
      (normSq_nonneg (vecSub θ (B.res β)))
    have h2 := Rat.mul_le_mul_of_nonneg_left hresSq
      (by have := rat_div_nonneg R.F_X2_nonneg hρ; grind : 0 ≤ 1 + R.F_X2 / R.ρMin)
    grind
  have hdgBd : B.dualGap β θ ≤ R.C_dual_rho * R.primalTargetRho tol + R.E_res_rho := by
    have hm := Rat.mul_le_mul_of_nonneg_left hPrim (Rat.le_of_lt (R.C_dual_rho_pos hρ))
    grind
  have h14u : 0 < 1 + 4 * u64 := by have := u64_pos; grind
  have hdiffBd : P_hi - D_lo ≤ R.C_dual_rho * R.primalTargetRho tol + R.E_res_rho +
      R.E_primal_hi + R.E_dual_lo := by
    unfold BwenProblem.dualGap at hdgBd; grind
  have hmul := Rat.mul_le_mul_of_nonneg_left hdiffBd (Rat.le_of_lt h14u)
  have hcancel : (1 + 4 * u64) * (R.C_dual_rho * R.primalTargetRho tol) = tol - R.E_cert_rho := by
    unfold primalTargetRho
    have hne1 : 1 + 4 * u64 ≠ 0 := by grind
    have hne2 : R.C_dual_rho ≠ 0 := by have := R.C_dual_rho_pos hρ; grind
    grind
  unfold E_cert_rho at hcancel
  exact ⟨by grind, by grind⟩

/-- **Pure Outward-Rounded Certificate Bridge (Regime B, `ρ = 0` finite box, `<= std3`):**
Once `β` is box-feasible with primal suboptimality `B.obj β - B.obj β* ≤ R.primalTargetBox tol`,
`θ̂` is within `R.δ_r0` per coordinate of `B.res β`, and `tol > R.E_cert_box_base`, then
`gap_hi` is guaranteed nonnegative and `≤ tol`! -/
public theorem dual_gap_cert_of_primal_err_box
    {βstar β : RVec p} {θ : RVec n} {P_hi D_lo gap_hi tol : Rat}
    (hTolBase : R.E_cert_box_base < tol)
    (hstar : B.BoxFeas βstar) (hmin : ∀ γ, B.BoxFeas γ → B.obj βstar ≤ B.obj γ)
    (hβ : B.BoxFeas β)
    (hPrim : B.obj β - B.obj βstar ≤ R.primalTargetBox tol)
    (hθ : ∀ i : Fin n, (θ i - B.res β i).abs ≤ R.δ_r0)
    (hPhiLo : B.obj β ≤ P_hi) (hPhiHi : P_hi ≤ B.obj β + R.E_primal_hi)
    (hDloHi : D_lo ≤ B.dualObj θ) (hDloLo : B.dualObj θ - R.E_dual_lo ≤ D_lo)
    (hGapLo : P_hi - D_lo ≤ gap_hi)
    (hGapHi : gap_hi ≤ (P_hi - D_lo) + 4 * u64 * (P_hi - D_lo).abs + 4 * eta64) :
    0 ≤ gap_hi ∧ gap_hi ≤ tol := by
  have hweak := B.bwen_weak_duality hβ θ
  have hdiffNN : 0 ≤ P_hi - D_lo := by grind
  rw [rat_abs_eq (P_hi - D_lo), ite_eq_left hdiffNN] at hGapHi
  have h14u : 0 < 1 + 4 * u64 := by have := u64_pos; grind
  let η := R.dualMarginBox tol
  have hηPos : 0 < η := rat_div_pos (by grind) h14u
  have hresSq : normSq (vecSub θ (B.res β)) ≤ R.δ_res2 := by
    unfold normSq vecSub δ_res2
    rw [← finSum_const (n := n)]
    refine finSum_le fun i => rat_sq_le_sq_of_abs_le ?_
    rw [rat_abs_eq R.δ_r0, ite_eq_left R.δ_r0_nonneg]; exact hθ i
  have hdg := B.dualGap_le_of_primal_err_box hstar hmin hβ θ hηPos
  have hfx := R.frobSq_le_F_X2
  have hDboxEq : B.boxDiamSq = R.D_box2 := rfl
  have hPrimNN : 0 ≤ B.obj β - B.obj βstar := by have := hmin β hβ; grind
  have hdfLe : B.boxDiamSq * B.frobSq / η ≤ R.D_box2 * R.F_X2 / η := by
    rw [hDboxEq]
    exact rat_div_le_div_of_nonneg_right
      (Rat.mul_le_mul_of_nonneg_left hfx B.boxDiamSq_nonneg) hηPos
  have hCboxPos : 0 < 3 + 2 * R.D_box2 * R.F_X2 / η := by
    have := rat_div_nonneg (Rat.mul_nonneg B.boxDiamSq_nonneg R.F_X2_nonneg) hηPos
    rw [hDboxEq] at this; grind
  have hterm1 : (3 + 2 * B.boxDiamSq * B.frobSq / η) * (B.obj β - B.obj βstar) ≤
      (3 + 2 * R.D_box2 * R.F_X2 / η) * R.primalTargetBox tol := by
    have h1 := Rat.mul_le_mul_of_nonneg_right (by grind :
      3 + 2 * B.boxDiamSq * B.frobSq / η ≤ 3 + 2 * R.D_box2 * R.F_X2 / η) hPrimNN
    have h2 := Rat.mul_le_mul_of_nonneg_left hPrim (Rat.le_of_lt hCboxPos)
    grind
  have hterm2 : (1 + B.boxDiamSq * B.frobSq / η) * normSq (vecSub θ (B.res β)) ≤
      (1 + R.D_box2 * R.F_X2 / η) * R.δ_res2 := by
    have h1 := Rat.mul_le_mul_of_nonneg_right (by grind :
      1 + B.boxDiamSq * B.frobSq / η ≤
        1 + R.D_box2 * R.F_X2 / η) (normSq_nonneg (vecSub θ (B.res β)))
    have h2 := Rat.mul_le_mul_of_nonneg_left hresSq
      (by have := rat_div_nonneg (Rat.mul_nonneg B.boxDiamSq_nonneg R.F_X2_nonneg) hηPos
          rw [hDboxEq] at this; grind : 0 ≤ 1 + R.D_box2 * R.F_X2 / η)
    grind
  have hcancel : (3 + 2 * R.D_box2 * R.F_X2 / η) * R.primalTargetBox tol =
      η / 2 - (1 + R.D_box2 * R.F_X2 / η) * R.δ_res2 := by
    unfold primalTargetBox
    dsimp only [η]
    have hne : 3 + 2 * R.D_box2 * R.F_X2 / R.dualMarginBox tol ≠ 0 := by grind
    grind
  have hdgLe : B.dualGap β θ ≤ η := by grind
  have hdiffBd : P_hi - D_lo ≤ η + R.E_primal_hi + R.E_dual_lo := by
    unfold BwenProblem.dualGap at hdgLe; grind
  have hmul := Rat.mul_le_mul_of_nonneg_left hdiffBd (Rat.le_of_lt h14u)
  have hηCancel : (1 + 4 * u64) * η = tol - R.E_cert_box_base := by
    dsimp only [η]; unfold dualMarginBox
    have hne : 1 + 4 * u64 ≠ 0 := by grind
    grind
  unfold E_cert_box_base at hηCancel
  exact ⟨by grind, by grind⟩

end

end BwenBoxRegime

#assert_std3 BwenProblem.stationary_of_global_min
#assert_std3 BwenProblem.conjCoord_lipschitz
#assert_std3 BwenProblem.dualGap_le_of_primal_err_rho
#assert_std3 BwenProblem.dualGap_res_le_of_primal_err_rho
#assert_std3 BwenProblem.dualGap_le_of_primal_err_box
#assert_std3 ivNextUp_of_nearest_bound
#assert_std3 ivNextDn_of_nearest_bound
#assert_std3 ivNextUp_sqrt_bound
#assert_std3 BwenBoxRegime.dual_gap_cert_of_primal_err_rho
#assert_std3 BwenBoxRegime.dual_gap_cert_of_primal_err_box

end LeanQbe.T.Examples.NumOpt.Spec
