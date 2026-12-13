/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.NumOpt.Spec.Convex.Tier2BlockBase
import Init.Grind

/-!
# `NumOpt.Spec.Tier2BlockConvergence`: Disjoint-Block Perturbed CD Contraction (`<= std3`)

Zero-Mathlib (`Init`/`Rat` only, `<= std3`) finite-precision convergence theory generalizing
`BwenConvergence.perturbed_ccd_cycle_contraction` (`ρMin > 0`) to arbitrary disjoint Tier-2
blocks (`BWEN`, `ELITIST`, `GROUP_SGL`):
1. Exact rational Group-SGL proximal-gradient & bisection theory (`sglRatBisect`,
   `sgl_virtual_target_quadratic_excess`, `sgl_majorization_quad`, `sgl_zeroX_quadratic_excess`,
   `sgl_unb_closedForm_close_to_bisect`, `sgl_singleton_quadratic_excess`).
2. Per-block suboptimality lower bounds (`sgl_block_subgrad_lower`, `elitist_block_subgrad_lower`).
3. Static a priori regime (`Tier2BlockRegime`) and computable iteration bound (`codeIterBound`).
4. Master perturbed disjoint-block CD contraction (`perturbed_tier2_block_cycle_contraction`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.NumOpt.Spec

public section

namespace UnifiedProb

/-! ## 4. Exact Rational Group-SGL Proximal-Gradient & Bisection Theory (Zero `Real.sqrt`!) -/

/-- Exact scalar-prox coordinate map `x_j(t)` for a `GROUP_SGL` block at radius `t > 0`. -/
@[expose] public def sglProxCoord (P : UnifiedProb) (g : Fin P.effNg) (Lg : Rat)
    (β : RVec P.p) (j : Fin P.p) (t : Rat) : Rat :=
  let z := Lg * β j + P.corr β j
  optClamp (P.lo j) (P.hi j)
    (ratSoftAsym (P.lamPos j) (P.lamNeg j) z / (Lg + P.rho j + P.gWeight g / t))

/-- Exact `t = +∞` (`w_g = 0`) proximal-gradient coordinate `x_∞, j`. -/
@[expose] public def sglProxInfCoord (P : UnifiedProb) (Lg : Rat)
    (β : RVec P.p) (j : Fin P.p) : Rat :=
  let z := Lg * β j + P.corr β j
  optClamp (P.lo j) (P.hi j)
    (ratSoftAsym (P.lamPos j) (P.lamNeg j) z / (Lg + P.rho j))

/-- Squared Euclidean norm `‖x(t)‖₂²` on block `g`. -/
@[expose] public def sglProxNormSq (P : UnifiedProb) (g : Fin P.effNg) (Lg : Rat)
    (β : RVec P.p) (t : Rat) : Rat :=
  rangeSum (P.g0 g) (P.g1 g) (fun j => ratSq (P.sglProxCoord g Lg β j t))

/-- Pure-`Rat` `k`-step exact rational bisection on `‖x(t)‖₂² = t²` over `[0, T0]`. -/
@[expose] public def sglRatBisect (P : UnifiedProb) (g : Fin P.effNg) (Lg : Rat)
    (β : RVec P.p) (T0 : Rat) : Nat → Rat × Rat
  | 0 => (0, T0)
  | k + 1 =>
    let (a, b) := sglRatBisect P g Lg β T0 k
    let m := (a + b) / 2
    if ratSq m < P.sglProxNormSq g Lg β m then (m, b) else (a, m)

theorem optClamp_mono_of_same_sign {lo hi : Option Rat} {u1 u2 : Rat}
    (hbox : optBoundLe lo hi = true)
    (hsign : (0 ≤ u1 ∧ u1 ≤ u2) ∨ (u2 ≤ u1 ∧ u1 ≤ 0)) :
    (optClamp lo hi u1).abs ≤ (optClamp lo hi u2).abs := by
  rcases hsign with ⟨hu0, hu12⟩ | ⟨hu21, hu0⟩
  · cases lo with
    | none =>
      cases hi with
      | none =>
        unfold optClamp; rw [rat_abs_eq, rat_abs_eq]; split <;> split <;> grind
      | some h =>
        unfold optClamp; dsimp only
        by_cases h1 : h < u1 <;> by_cases h2 : h < u2 <;> simp only [h1, h2, ↓reduceIte]
        · exact Rat.le_refl
        · grind
        · rw [rat_abs_eq u1, rat_abs_eq h]; split <;> split <;> grind
        · rw [rat_abs_eq u1, rat_abs_eq u2]; split <;> split <;> grind
    | some l =>
      cases hi with
      | none =>
        unfold optClamp; dsimp only
        by_cases h1 : u1 < l <;> by_cases h2 : u2 < l <;> simp only [h1, h2, ↓reduceIte]
        · exact Rat.le_refl
        · rw [rat_abs_eq l, rat_abs_eq u2]; split <;> split <;> grind
        · grind
        · rw [rat_abs_eq u1, rat_abs_eq u2]; split <;> split <;> grind
      | some h =>
        have hlh : l ≤ h := of_decide_eq_true hbox
        unfold optClamp; dsimp only
        by_cases h1l : u1 < l <;> by_cases h2l : u2 < l <;> simp only [h1l, h2l, ↓reduceIte]
        · have hnh : ¬(h < l) := by grind
          simp only [hnh, ↓reduceIte]; exact Rat.le_refl
        · have hnh : ¬(h < l) := by grind
          simp only [hnh, ↓reduceIte]
          by_cases h2h : h < u2 <;> simp only [h2h, ↓reduceIte]
          · rw [rat_abs_eq l, rat_abs_eq h]; split <;> split <;> grind
          · rw [rat_abs_eq l, rat_abs_eq u2]; split <;> split <;> grind
        · grind
        · by_cases h1h : h < u1 <;> by_cases h2h : h < u2 <;> simp only [h1h, h2h, ↓reduceIte]
          · exact Rat.le_refl
          · grind
          · rw [rat_abs_eq u1, rat_abs_eq h]; split <;> split <;> grind
          · rw [rat_abs_eq u1, rat_abs_eq u2]; split <;> split <;> grind
  · cases lo with
    | none =>
      cases hi with
      | none =>
        unfold optClamp; rw [rat_abs_eq, rat_abs_eq]; split <;> split <;> grind
      | some h =>
        unfold optClamp; dsimp only
        by_cases h1 : h < u1 <;> by_cases h2 : h < u2 <;> simp only [h1, h2, ↓reduceIte]
        · exact Rat.le_refl
        · rw [rat_abs_eq h, rat_abs_eq u2]; split <;> split <;> grind
        · grind
        · rw [rat_abs_eq u1, rat_abs_eq u2]; split <;> split <;> grind
    | some l =>
      cases hi with
      | none =>
        unfold optClamp; dsimp only
        by_cases h1 : u1 < l <;> by_cases h2 : u2 < l <;> simp only [h1, h2, ↓reduceIte]
        · exact Rat.le_refl
        · grind
        · rw [rat_abs_eq u1, rat_abs_eq l]; split <;> split <;> grind
        · rw [rat_abs_eq u1, rat_abs_eq u2]; split <;> split <;> grind
      | some h =>
        have hlh : l ≤ h := of_decide_eq_true hbox
        unfold optClamp; dsimp only
        by_cases h1l : u1 < l <;> by_cases h2l : u2 < l <;> simp only [h1l, h2l, ↓reduceIte]
        · have hnh : ¬(h < l) := by grind
          simp only [hnh, ↓reduceIte]; exact Rat.le_refl
        · grind
        · have hnh : ¬(h < l) := by grind
          simp only [hnh, ↓reduceIte]
          by_cases h1h : h < u1 <;> simp only [h1h, ↓reduceIte]
          · rw [rat_abs_eq h, rat_abs_eq l]; split <;> split <;> grind
          · rw [rat_abs_eq u1, rat_abs_eq l]; split <;> split <;> grind
        · by_cases h1h : h < u1 <;> by_cases h2h : h < u2 <;> simp only [h1h, h2h, ↓reduceIte]
          · exact Rat.le_refl
          · rw [rat_abs_eq h, rat_abs_eq u2]; split <;> split <;> grind
          · grind
          · rw [rat_abs_eq u1, rat_abs_eq u2]; split <;> split <;> grind

theorem optClamp_abs_le_scale {lo hi : Option Rat} {u1 u2 κ : Rat}
    (hbox : optBoundLe lo hi = true) (hκ : 1 ≤ κ)
    (hsign : (0 ≤ u1 ∧ u1 ≤ u2 ∧ u2 ≤ κ * u1) ∨ (κ * u1 ≤ u2 ∧ u2 ≤ u1 ∧ u1 ≤ 0)) :
    (optClamp lo hi u2).abs ≤ κ * (optClamp lo hi u1).abs := by
  have hκ0 : 0 ≤ κ := by grind
  have hm : ∀ x : Rat, 0 ≤ x → x ≤ κ * x := fun x hx => by
    have := Rat.mul_le_mul_of_nonneg_right hκ hx; grind
  rcases hsign with ⟨hu0, hu12, huκ⟩ | ⟨huκ, hu21, hu0⟩
  · cases lo with
    | none =>
      cases hi with
      | none =>
        unfold optClamp; rw [rat_abs_eq, rat_abs_eq]; split <;> split <;> grind
      | some h =>
        unfold optClamp; dsimp only
        by_cases h1 : h < u1 <;> by_cases h2 : h < u2 <;> simp only [h1, h2, ↓reduceIte]
        · exact hm h.abs (rat_abs_nonneg h)
        · grind
        · have : 0 ≤ h := by grind
          rw [rat_abs_eq h, rat_abs_eq u1]; simp [this, hu0]; grind
        · rw [rat_abs_eq u2, rat_abs_eq u1]; simp [show 0 ≤ u2 by grind, hu0]; exact huκ
    | some l =>
      cases hi with
      | none =>
        unfold optClamp; dsimp only
        by_cases h1 : u1 < l <;> by_cases h2 : u2 < l <;> simp only [h1, h2, ↓reduceIte]
        · exact hm l.abs (rat_abs_nonneg l)
        · have hl0 : 0 < l := by grind
          have hu20 : 0 ≤ u2 := by grind
          rw [rat_abs_eq u2, rat_abs_eq l]; simp [hu20, Rat.le_of_lt hl0]
          have := Rat.mul_le_mul_of_nonneg_left (show u1 ≤ l by grind) hκ0; grind
        · grind
        · rw [rat_abs_eq u2, rat_abs_eq u1]; simp [show 0 ≤ u2 by grind, hu0]; exact huκ
      | some h =>
        have hlh : l ≤ h := of_decide_eq_true hbox
        unfold optClamp; dsimp only
        by_cases h1l : u1 < l <;> by_cases h2l : u2 < l <;> simp only [h1l, h2l, ↓reduceIte]
        · have hnh : ¬(h < l) := by grind
          simp only [hnh, ↓reduceIte]; exact hm l.abs (rat_abs_nonneg l)
        · have hnh : ¬(h < l) := by grind
          simp only [hnh, ↓reduceIte]
          have hl0 : 0 < l := by grind
          by_cases h2h : h < u2
          · simp only [h2h, ↓reduceIte]
            rw [rat_abs_eq h, rat_abs_eq l]; simp [show 0 ≤ h by grind, Rat.le_of_lt hl0]
            have := Rat.mul_le_mul_of_nonneg_left (show u1 ≤ l by grind) hκ0; grind
          · simp only [h2h, ↓reduceIte]
            rw [rat_abs_eq u2, rat_abs_eq l]; simp [show 0 ≤ u2 by grind, Rat.le_of_lt hl0]
            have := Rat.mul_le_mul_of_nonneg_left (show u1 ≤ l by grind) hκ0; grind
        · grind
        · by_cases h1h : h < u1 <;> by_cases h2h : h < u2 <;> simp only [h1h, h2h, ↓reduceIte]
          · exact hm h.abs (rat_abs_nonneg h)
          · grind
          · rw [rat_abs_eq h, rat_abs_eq u1]; simp [show 0 ≤ h by grind, hu0]; grind
          · rw [rat_abs_eq u2, rat_abs_eq u1]; simp [show 0 ≤ u2 by grind, hu0]; exact huκ
  · -- Negative mirror (`κ * u1 ≤ u2 ≤ u1 ≤ 0`)
    cases lo with
    | none =>
      cases hi with
      | none =>
        unfold optClamp; rw [rat_abs_eq u2, rat_abs_eq u1]
        have hu1neg : -u1 ≥ 0 := by grind
        have hku1 : κ * u1 ≤ u1 := by
          have := Rat.mul_le_mul_of_nonneg_right hκ hu1neg; grind
        split <;> split <;> grind
      | some h =>
        unfold optClamp; dsimp only
        by_cases h1 : h < u1 <;> by_cases h2 : h < u2 <;> simp only [h1, h2, ↓reduceIte]
        · exact hm h.abs (rat_abs_nonneg h)
        · have hh0 : h < 0 := by grind
          rw [rat_abs_eq u2, rat_abs_eq h]
          have h2n : ¬(0 ≤ u2) := by grind
          have hhn : ¬(0 ≤ h) := by grind
          simp only [h2n, hhn, ↓reduceIte]
          have := Rat.mul_le_mul_of_nonneg_left (show -u1 ≤ -h by grind) hκ0; grind
        · grind
        · rw [rat_abs_eq u2, rat_abs_eq u1]; split <;> split <;> grind
    | some l =>
      cases hi with
      | none =>
        unfold optClamp; dsimp only
        by_cases h1 : u1 < l <;> by_cases h2 : u2 < l <;> simp only [h1, h2, ↓reduceIte]
        · exact hm l.abs (rat_abs_nonneg l)
        · grind
        · have hl0 : l ≤ 0 := by grind
          rw [rat_abs_eq l, rat_abs_eq u1]; split <;> split <;> grind
        · rw [rat_abs_eq u2, rat_abs_eq u1]; split <;> split <;> grind
      | some h =>
        have hlh : l ≤ h := of_decide_eq_true hbox
        unfold optClamp; dsimp only
        by_cases h1l : u1 < l <;> by_cases h2l : u2 < l <;> simp only [h1l, h2l, ↓reduceIte]
        · have hnh : ¬(h < l) := by grind
          simp only [hnh, ↓reduceIte]; exact hm l.abs (rat_abs_nonneg l)
        · grind
        · have hnh : ¬(h < l) := by grind
          simp only [hnh, ↓reduceIte]
          by_cases h1h : h < u1
          · simp only [h1h, ↓reduceIte]
            have hhn : ¬(0 ≤ h) := by grind
            have hln : ¬(0 ≤ l) := by grind
            rw [rat_abs_eq l, rat_abs_eq h]; simp only [hln, hhn, ↓reduceIte]
            have := Rat.mul_le_mul_of_nonneg_left (show -u1 ≤ -h by grind) hκ0; grind
          · simp only [h1h, ↓reduceIte]
            rw [rat_abs_eq l, rat_abs_eq u1]; split <;> split <;> grind
        · by_cases h1h : h < u1 <;> by_cases h2h : h < u2 <;> simp only [h1h, h2h, ↓reduceIte]
          · exact hm h.abs (rat_abs_nonneg h)
          · have hhn : ¬(0 ≤ h) := by grind
            have h2n : ¬(0 ≤ u2) := by grind
            rw [rat_abs_eq u2, rat_abs_eq h]; simp only [h2n, hhn, ↓reduceIte]
            have := Rat.mul_le_mul_of_nonneg_left (show -u1 ≤ -h by grind) hκ0; grind
          · grind
          · rw [rat_abs_eq u2, rat_abs_eq u1]; split <;> split <;> grind

/-- Monotonicity of `|sglProxCoord|` in `t > 0` across ALL boxes. -/
public theorem sglProxCoord_mono_abs (P : UnifiedProb) (g : Fin P.effNg) {Lg t1 t2 : Rat}
    (_hLg : 0 ≤ Lg) (hApos : ∀ j : Fin P.p, 0 < Lg + P.rho j)
    (ht1 : 0 < t1) (h12 : t1 ≤ t2) (β : RVec P.p) (j : Fin P.p) :
    (P.sglProxCoord g Lg β j t1).abs ≤ (P.sglProxCoord g Lg β j t2).abs := by
  have ht2 : 0 < t2 := by grind
  have hgw := P.hgWeight g
  let d1 := Lg + P.rho j + P.gWeight g / t1
  let d2 := Lg + P.rho j + P.gWeight g / t2
  have hd2 : 0 < d2 := by have := hApos j; have := rat_div_nonneg hgw ht2; grind
  have hd21 : d2 ≤ d1 := by
    have hinv := rat_one_div_le_one_div ht1 h12
    have hm := Rat.mul_le_mul_of_nonneg_left hinv hgw
    have he1 : P.gWeight g * (1 / t2) = P.gWeight g / t2 := by grind
    have he2 : P.gWeight g * (1 / t1) = P.gWeight g / t1 := by grind
    dsimp only [d1, d2]; grind
  have hd1 : 0 < d1 := by grind
  have hinvD := rat_one_div_le_one_div hd2 hd21
  let s := ratSoftAsym (P.lamPos j) (P.lamNeg j) (Lg * β j + P.corr β j)
  unfold sglProxCoord; dsimp only
  refine optClamp_mono_of_same_sign (P.hbox j) ?_
  by_cases hs : 0 ≤ s
  · left
    have h1 := rat_div_nonneg hs hd1
    have h2 := Rat.mul_le_mul_of_nonneg_left hinvD hs
    have he1 : s * (1 / d1) = s / d1 := by grind
    have he2 : s * (1 / d2) = s / d2 := by grind
    dsimp only [s, d1, d2] at h1 h2 he1 he2 ⊢; grind
  · right
    have hs' : 0 ≤ -s := by grind
    have h1 := rat_div_nonneg hs' hd1
    have h2 := Rat.mul_le_mul_of_nonneg_left hinvD hs'
    have he1 : (-s) * (1 / d1) = -(s / d1) := by grind
    have he2 : (-s) * (1 / d2) = -(s / d2) := by grind
    dsimp only [s, d1, d2] at h1 h2 he1 he2 ⊢; grind

public theorem sglProxNormSq_mono (P : UnifiedProb) (g : Fin P.effNg) {Lg t1 t2 : Rat}
    (hLg : 0 ≤ Lg) (hApos : ∀ j : Fin P.p, 0 < Lg + P.rho j)
    (ht1 : 0 < t1) (h12 : t1 ≤ t2) (β : RVec P.p) :
    P.sglProxNormSq g Lg β t1 ≤ P.sglProxNormSq g Lg β t2 :=
  rangeSum_le fun j _ _ => rat_sq_le_sq_of_abs_le (P.sglProxCoord_mono_abs g hLg hApos ht1 h12 β j)

public theorem sglProxCoord_abs_le_inf (P : UnifiedProb) (g : Fin P.effNg) {Lg t : Rat}
    (hApos : ∀ j : Fin P.p, 0 < Lg + P.rho j) (ht : 0 < t) (β : RVec P.p) (j : Fin P.p) :
    (P.sglProxCoord g Lg β j t).abs ≤ (P.sglProxInfCoord Lg β j).abs := by
  have hgw := P.hgWeight g
  let d1 := Lg + P.rho j + P.gWeight g / t
  let d2 := Lg + P.rho j
  have hd2 : 0 < d2 := hApos j
  have hd21 : d2 ≤ d1 := by have := rat_div_nonneg hgw ht; dsimp only [d1, d2]; grind
  have hd1 : 0 < d1 := by grind
  have hinvD := rat_one_div_le_one_div hd2 hd21
  let s := ratSoftAsym (P.lamPos j) (P.lamNeg j) (Lg * β j + P.corr β j)
  unfold sglProxCoord sglProxInfCoord; dsimp only
  refine optClamp_mono_of_same_sign (P.hbox j) ?_
  by_cases hs : 0 ≤ s
  · left
    have h1 := rat_div_nonneg hs hd1
    have h2 := Rat.mul_le_mul_of_nonneg_left hinvD hs
    have he1 : s * (1 / d1) = s / d1 := by grind
    have he2 : s * (1 / d2) = s / d2 := by grind
    dsimp only [s, d1, d2] at h1 h2 he1 he2 ⊢; grind
  · right
    have hs' : 0 ≤ -s := by grind
    have h1 := rat_div_nonneg hs' hd1
    have h2 := Rat.mul_le_mul_of_nonneg_left hinvD hs'
    have he1 : (-s) * (1 / d1) = -(s / d1) := by grind
    have he2 : (-s) * (1 / d2) = -(s / d2) := by grind
    dsimp only [s, d1, d2] at h1 h2 he1 he2 ⊢; grind

/-- **Universal Sublinearity of `x_j(t)` Across ALL Boxes (`<= std3`):**
For `0 < t1 ≤ t2` and `0 < A_min ≤ Lg + rho j`:
`|x_j(t2)| ≤ ((t2 / t1) * ((A_min * t1 + gw) / (A_min * t2 + gw))) * |x_j(t1)|`! -/
public theorem sglProxCoord_sublinear (P : UnifiedProb) (g : Fin P.effNg) {Lg A_min t1 t2 : Rat}
    (hApos : 0 < A_min) (hALe : ∀ j : Fin P.p, A_min ≤ Lg + P.rho j)
    (ht1 : 0 < t1) (h12 : t1 ≤ t2) (β : RVec P.p) (j : Fin P.p) :
    let κ := (t2 / t1) * ((A_min * t1 + P.gWeight g) / (A_min * t2 + P.gWeight g))
    (P.sglProxCoord g Lg β j t2).abs ≤ κ * (P.sglProxCoord g Lg β j t1).abs := by
  intro κ
  have ht2 : 0 < t2 := by grind
  have hgw := P.hgWeight g
  let A := Lg + P.rho j
  have hAA : A_min ≤ A := hALe j
  have hA : 0 < A := by grind
  let d1 := A + P.gWeight g / t1
  let d2 := A + P.gWeight g / t2
  have hd2 : 0 < d2 := by have := rat_div_nonneg hgw ht2; dsimp only [d2]; grind
  have hd21 : d2 ≤ d1 := by
    have hinv := rat_one_div_le_one_div ht1 h12
    have hm := Rat.mul_le_mul_of_nonneg_left hinv hgw
    have he1 : P.gWeight g * (1 / t2) = P.gWeight g / t2 := by grind
    have he2 : P.gWeight g * (1 / t1) = P.gWeight g / t1 := by grind
    dsimp only [d1, d2]; grind
  have hd1 : 0 < d1 := by grind
  have hden1 : 0 < A * t1 + P.gWeight g := by have := rat_mul_pos hA ht1; grind
  have hden2 : 0 < A * t2 + P.gWeight g := by have := rat_mul_pos hA ht2; grind
  have hdenM1 : 0 < A_min * t1 + P.gWeight g := by have := rat_mul_pos hApos ht1; grind
  have hdenM2 : 0 < A_min * t2 + P.gWeight g := by have := rat_mul_pos hApos ht2; grind
  have hκGe1 : 1 ≤ κ := by
    dsimp only [κ]
    have hnum : t1 * (A_min * t2 + P.gWeight g) ≤ t2 * (A_min * t1 + P.gWeight g) := by
      have hm := Rat.mul_le_mul_of_nonneg_left (by grind : 0 ≤ t2 - t1) hgw; grind
    have hpos := rat_mul_pos ht1 hdenM2
    have hdiv := rat_div_le_div_of_nonneg_right hnum hpos
    have hne1 : t1 ≠ 0 := by grind
    have hne2 : A_min * t2 + P.gWeight g ≠ 0 := by grind
    have hL : t1 * (A_min * t2 + P.gWeight g) / (t1 * (A_min * t2 + P.gWeight g)) = 1 := by grind
    have hR : t2 * (A_min * t1 + P.gWeight g) / (t1 * (A_min * t2 + P.gWeight g)) =
        (t2 / t1) * ((A_min * t1 + P.gWeight g) / (A_min * t2 + P.gWeight g)) := by grind
    rw [hL, hR] at hdiv; exact hdiv
  have hratio : d1 / d2 ≤ κ := by
    have hd12 : d1 / d2 = (t2 / t1) * ((A * t1 + P.gWeight g) / (A * t2 + P.gWeight g)) := by
      dsimp only [d1, d2]
      have : t1 ≠ 0 := by grind
      have : t2 ≠ 0 := by grind
      have : A + P.gWeight g / t2 ≠ 0 := by grind
      have : A * t2 + P.gWeight g ≠ 0 := by grind
      grind
    rw [hd12]; dsimp only [κ]
    refine Rat.mul_le_mul_of_nonneg_left ?_ (rat_div_nonneg (Rat.le_of_lt ht2) ht1)
    rw [rat_div_le_iff hden2]
    have hcross : (A * t1 + P.gWeight g) * (A_min * t2 + P.gWeight g) ≤
        (A_min * t1 + P.gWeight g) * (A * t2 + P.gWeight g) := by
      have hm := Rat.mul_nonneg (Rat.mul_nonneg hgw (by grind : 0 ≤ A - A_min))
        (by grind : 0 ≤ t2 - t1)
      grind
    have hdiv := rat_div_le_div_of_nonneg_right hcross hdenM2
    have : A_min * t2 + P.gWeight g ≠ 0 := by grind
    have hL : (A * t1 + P.gWeight g) * (A_min * t2 + P.gWeight g) /
        (A_min * t2 + P.gWeight g) = A * t1 + P.gWeight g := by grind
    have hR : (A_min * t1 + P.gWeight g) * (A * t2 + P.gWeight g) /
        (A_min * t2 + P.gWeight g) =
        (A_min * t1 + P.gWeight g) / (A_min * t2 + P.gWeight g) * (A * t2 + P.gWeight g) := by
      grind
    rw [hL, hR] at hdiv; exact hdiv
  let s := ratSoftAsym (P.lamPos j) (P.lamNeg j) (Lg * β j + P.corr β j)
  unfold sglProxCoord; dsimp only
  refine optClamp_abs_le_scale (P.hbox j) hκGe1 ?_
  have hinvD := rat_one_div_le_one_div hd2 hd21
  have h1d2_le : 1 / d2 ≤ κ * (1 / d1) := by
    have hm := Rat.mul_le_mul_of_nonneg_right hratio
      (rat_div_nonneg (by decide : (0 : Rat) ≤ 1) hd1)
    have : d1 ≠ 0 := by grind
    have : d2 ≠ 0 := by grind
    have hL : d1 / d2 * (1 / d1) = 1 / d2 := by grind
    rwa [hL] at hm
  by_cases hs : 0 ≤ s
  · left
    have h1 := rat_div_nonneg hs hd1
    have h2 := Rat.mul_le_mul_of_nonneg_left hinvD hs
    have h3 := Rat.mul_le_mul_of_nonneg_left h1d2_le hs
    have he1 : s * (1 / d1) = s / d1 := by grind
    have he2 : s * (1 / d2) = s / d2 := by grind
    have he3 : s * (κ * (1 / d1)) = κ * (s / d1) := by grind
    dsimp only [s, d1, d2, A] at h1 h2 h3 he1 he2 he3 ⊢; grind
  · right
    have hs' : 0 ≤ -s := by grind
    have h1 := rat_div_nonneg hs' hd1
    have h2 := Rat.mul_le_mul_of_nonneg_left hinvD hs'
    have h3 := Rat.mul_le_mul_of_nonneg_left h1d2_le hs'
    have he1 : (-s) * (1 / d1) = -(s / d1) := by grind
    have he2 : (-s) * (1 / d2) = -(s / d2) := by grind
    have he3 : (-s) * (κ * (1 / d1)) = -(κ * (s / d1)) := by grind
    dsimp only [s, d1, d2, A] at h1 h2 h3 he1 he2 he3 ⊢; grind

public theorem sglProxNormSq_sublinear (P : UnifiedProb) (g : Fin P.effNg) {Lg A_min t1 t2 : Rat}
    (hApos : 0 < A_min) (hALe : ∀ j : Fin P.p, A_min ≤ Lg + P.rho j)
    (ht1 : 0 < t1) (h12 : t1 ≤ t2) (β : RVec P.p) :
    let κ := (t2 / t1) * ((A_min * t1 + P.gWeight g) / (A_min * t2 + P.gWeight g))
    P.sglProxNormSq g Lg β t2 ≤ ratSq κ * P.sglProxNormSq g Lg β t1 := by
  intro κ
  have ht2 : 0 < t2 := by grind
  have hgw := P.hgWeight g
  have hκ0 : 0 ≤ κ := Rat.mul_nonneg (rat_div_nonneg (Rat.le_of_lt ht2) ht1)
    (rat_div_nonneg (by have := rat_mul_pos hApos ht1; grind)
      (by have := rat_mul_pos hApos ht2; grind))
  unfold sglProxNormSq rangeSum; rw [← finSum_mul_left]
  refine finSum_le fun j => ?_
  by_cases hr : P.g0 g ≤ j.val ∧ j.val < P.g1 g
  · simp only [hr, and_self, ↓reduceIte]
    have hsub := P.sglProxCoord_sublinear g hApos hALe ht1 h12 β j
    have hsq := rat_sq_le_sq_of_abs_le (a := P.sglProxCoord g Lg β j t2)
      (b := κ * (P.sglProxCoord g Lg β j t1).abs)
      (by rw [rat_abs_eq (κ * _), ite_eq_left (Rat.mul_nonneg hκ0 (rat_abs_nonneg _))]; exact hsub)
    have hEq : ratSq (κ * (P.sglProxCoord g Lg β j t1).abs) =
        ratSq κ * ratSq (P.sglProxCoord g Lg β j t1) := by
      have h1 := rat_abs_sq (P.sglProxCoord g Lg β j t1); unfold ratSq at h1 ⊢; grind
    rwa [hEq] at hsq
  · simp only [hr, ↓reduceIte]; grind

/-- **Global Zero-Singularity Lipschitzness of `sglProxCoord` in `t > 0` (`<= std3`):** -/
public theorem sglProxCoord_lipschitz (P : UnifiedProb) (g : Fin P.effNg) {Lg t1 t2 : Rat}
    (hLg : 0 ≤ Lg) (hgw : 0 < P.gWeight g) (ht1 : 0 < t1) (ht2 : 0 < t2)
    (β : RVec P.p) (j : Fin P.p) :
    let s := ratSoftAsym (P.lamPos j) (P.lamNeg j) (Lg * β j + P.corr β j)
    (P.sglProxCoord g Lg β j t2 - P.sglProxCoord g Lg β j t1).abs ≤
      (s.abs / P.gWeight g) * (t2 - t1).abs := by
  intro s
  let A := Lg + P.rho j
  have hA0 : 0 ≤ A := by have := P.hrho j; dsimp only [A]; grind
  have hden1 : 0 < A * t1 + P.gWeight g := by have := Rat.mul_nonneg hA0 (Rat.le_of_lt ht1); grind
  have hden2 : 0 < A * t2 + P.gWeight g := by have := Rat.mul_nonneg hA0 (Rat.le_of_lt ht2); grind
  unfold sglProxCoord
  refine Rat.le_trans (optClamp_nonexpansive (P.hbox j) _ _) ?_
  have heq : s / (A + P.gWeight g / t2) - s / (A + P.gWeight g / t1) =
      (s * P.gWeight g * (t2 - t1)) / ((A * t2 + P.gWeight g) * (A * t1 + P.gWeight g)) := by
    have ht1ne : t1 ≠ 0 := by grind
    have ht2ne : t2 ≠ 0 := by grind
    have h1 : s / (A + P.gWeight g / t2) = (s * t2) / (A * t2 + P.gWeight g) := by
      have : A + P.gWeight g / t2 ≠ 0 := by have := rat_div_pos hgw ht2; grind
      have : A * t2 + P.gWeight g ≠ 0 := by grind
      grind
    have h2 : s / (A + P.gWeight g / t1) = (s * t1) / (A * t1 + P.gWeight g) := by
      have : A + P.gWeight g / t1 ≠ 0 := by have := rat_div_pos hgw ht1; grind
      have : A * t1 + P.gWeight g ≠ 0 := by grind
      grind
    rw [h1, h2]
    let d1 := A * t1 + P.gWeight g
    let d2 := A * t2 + P.gWeight g
    have hd1ne : d1 ≠ 0 := by dsimp only [d1]; grind
    have hd2ne : d2 ≠ 0 := by dsimp only [d2]; grind
    have hmul : (s * t2 / d2 - s * t1 / d1) * (d2 * d1) = s * P.gWeight g * (t2 - t1) := by
      have hc1 : s * t2 / d2 * (d2 * d1) = s * t2 * d1 := by grind
      have hc2 : s * t1 / d1 * (d2 * d1) = s * t1 * d2 := by grind
      have hd12 : (s * t2 / d2 - s * t1 / d1) * (d2 * d1) =
          s * t2 / d2 * (d2 * d1) - s * t1 / d1 * (d2 * d1) := by grind
      rw [hd12, hc1, hc2]; dsimp only [d1, d2]; grind
    have hdiv := congrArg (· / (d2 * d1)) hmul
    have hprodNe : d2 * d1 ≠ 0 := by grind
    have hL : (s * t2 / d2 - s * t1 / d1) * (d2 * d1) / (d2 * d1) =
        s * t2 / d2 - s * t1 / d1 := by grind
    rwa [hL] at hdiv
  change (s / (A + P.gWeight g / t2) - s / (A + P.gWeight g / t1)).abs ≤ _
  rw [heq]
  have hprodPos := rat_mul_pos hden2 hden1
  have habsDiv : ((s * P.gWeight g * (t2 - t1)) /
      ((A * t2 + P.gWeight g) * (A * t1 + P.gWeight g))).abs =
      (s.abs * P.gWeight g * (t2 - t1).abs) /
        ((A * t2 + P.gWeight g) * (A * t1 + P.gWeight g)) := by
    have hpa : ((A * t2 + P.gWeight g) * (A * t1 + P.gWeight g)).abs =
        (A * t2 + P.gWeight g) * (A * t1 + P.gWeight g) := by
      rw [rat_abs_eq, ite_eq_left (Rat.le_of_lt hprodPos)]
    have hga : (P.gWeight g).abs = P.gWeight g := by rw [rat_abs_eq, ite_eq_left (Rat.le_of_lt hgw)]
    have hm := rat_abs_mul ((s * P.gWeight g * (t2 - t1)) /
        ((A * t2 + P.gWeight g) * (A * t1 + P.gWeight g)))
      ((A * t2 + P.gWeight g) * (A * t1 + P.gWeight g))
    have hne : (A * t2 + P.gWeight g) * (A * t1 + P.gWeight g) ≠ 0 := by grind
    rw [hpa, show (s * P.gWeight g * (t2 - t1)) /
        ((A * t2 + P.gWeight g) * (A * t1 + P.gWeight g)) *
        ((A * t2 + P.gWeight g) * (A * t1 + P.gWeight g)) =
        s * P.gWeight g * (t2 - t1) by grind, rat_abs_mul, rat_abs_mul, hga] at hm
    grind
  rw [habsDiv]
  have hdenGe : ratSq (P.gWeight g) ≤ (A * t2 + P.gWeight g) * (A * t1 + P.gWeight g) := by
    have h1 : P.gWeight g ≤ A * t2 + P.gWeight g := by
      have := Rat.mul_nonneg hA0 (Rat.le_of_lt ht2); grind
    have h2 : P.gWeight g ≤ A * t1 + P.gWeight g := by
      have := Rat.mul_nonneg hA0 (Rat.le_of_lt ht1); grind
    have hm := Rat.mul_le_mul_of_nonneg_right h1 (Rat.le_of_lt hgw)
    have hm2 := Rat.mul_le_mul_of_nonneg_left h2 (Rat.le_of_lt hden2)
    unfold ratSq; grind
  have hinv := rat_one_div_le_one_div (rat_mul_pos hgw hgw) hdenGe
  have hm := Rat.mul_le_mul_of_nonneg_left hinv
    (Rat.mul_nonneg (Rat.mul_nonneg (rat_abs_nonneg s) (Rat.le_of_lt hgw))
      (rat_abs_nonneg (t2 - t1)))
  have : P.gWeight g ≠ 0 := by grind
  have : (A * t2 + P.gWeight g) * (A * t1 + P.gWeight g) ≠ 0 := by grind
  unfold ratSq at hm; grind

/-- Exact invariants of `k`-step pure-`Rat` bisection `sglRatBisect`. -/
public theorem sglRatBisect_inv (P : UnifiedProb) (g : Fin P.effNg) {Lg T0 : Rat} (β : RVec P.p)
    (hT0 : 0 < T0) (hTop : P.sglProxNormSq g Lg β T0 ≤ ratSq T0) (k : Nat) :
    let (a, b) := P.sglRatBisect g Lg β T0 k
    0 ≤ a ∧ a < b ∧ b ≤ T0 ∧ b - a = T0 / pow2Nat k ∧
    P.sglProxNormSq g Lg β b ≤ ratSq b ∧
    (0 < a → ratSq a < P.sglProxNormSq g Lg β a) := by
  induction k with
  | zero =>
    unfold sglRatBisect pow2Nat
    refine ⟨by decide, hT0, Rat.le_refl, by grind, hTop, fun h => by grind⟩
  | succ k ih =>
    unfold sglRatBisect
    dsimp only at ih ⊢
    rcases ih with ⟨ha0, hab, hbT0, hdiff, hbOk, haOk⟩
    let a := (P.sglRatBisect g Lg β T0 k).1
    let b := (P.sglRatBisect g Lg β T0 k).2
    let m := (a + b) / 2
    have h2pos := pow2Nat_pos k
    have hpowS : pow2Nat (k + 1) = 2 * pow2Nat k := rfl
    have hhalf : (b - a) / 2 = T0 / pow2Nat (k + 1) := by
      rw [hdiff, hpowS]; have : pow2Nat k ≠ 0 := by grind
      grind
    by_cases hgt : ratSq m < P.sglProxNormSq g Lg β m
    · rw [ite_eq_left hgt]
      refine ⟨by grind, by grind, hbT0, by dsimp only [m]; grind, hbOk, fun _ => hgt⟩
    · rw [ite_eq_right hgt]
      refine ⟨ha0, by grind, by grind, by dsimp only [m]; grind, by grind, haOk⟩

/-- **Master Pure-`Rat` SGL Virtual Target Optimality Theorem (`<= std3`, Zero `Real.sqrt`!):**
For ANY exact rational bisection bracket `(a, b)` with `0 ≤ a < b`, `‖x(b)‖₂² ≤ b²`, and
`0 < a → a² < ‖x(a)‖₂²`, setting `w_j = x_j(b)` on block `g` and `s_w = b` achieves the EXACT
quadratic excess inequality with slack `≤ 2 * gw * (b - a)` (NO `1/b` division singularity!). -/
public theorem sgl_virtual_target_quadratic_excess (P : UnifiedProb) (g : Fin P.effNg)
    {Lg a b : Rat} (hkind : P.gKind g = .groupSgl)
    (hLg : 0 ≤ Lg) (hApos : ∀ j : Fin P.p, 0 < Lg + P.rho j)
    (ha0 : 0 ≤ a) (hab : a < b)
    (β : RVec P.p)
    (hbOk : P.sglProxNormSq g Lg β b ≤ ratSq b)
    (haOk : 0 < a → ratSq a < P.sglProxNormSq g Lg β a)
    {y : RVec P.p} {sy : Rat}
    (hyBox : P.BoxFeas y) (hsy0 : 0 ≤ sy) (hsy : P.blockNormSq g y ≤ ratSq sy) :
    let w := P.setBlock g β (fun j => P.sglProxCoord g Lg β j b)
    let Q := fun (v : RVec P.p) (sv : Rat) =>
      (Lg / 2) * rangeSum (P.g0 g) (P.g1 g) (fun j => ratSq (v j - β j)) -
      rangeSum (P.g0 g) (P.g1 g) (fun j => P.corr β j * (v j - β j)) +
      P.blockPen g v sv
    Q y sy - Q w b ≥
      (Lg / 2) * rangeSum (P.g0 g) (P.g1 g) (fun j => ratSq (y j - w j)) +
      rangeSum (P.g0 g) (P.g1 g) (fun j => (P.rho j / 2) * ratSq (y j - w j)) -
      2 * P.gWeight g * (b - a) := by
  intro w Q
  have hbPos : 0 < b := by grind
  have hgw := P.hgWeight g
  -- Step 1: Coordinatewise 1D optimality at `d_j = Lg + rho j + gw / b`
  have hcoord : ∀ j : Fin P.p, P.g0 g ≤ j.val → j.val < P.g1 g →
      ((Lg / 2) * ratSq (y j - β j) - P.corr β j * (y j - β j) + P.penCoord j (y j)) -
      ((Lg / 2) * ratSq (w j - β j) - P.corr β j * (w j - β j) + P.penCoord j (w j)) +
      (P.gWeight g / b) * (w j * (y j - w j)) ≥
      ((Lg + P.rho j) / 2) * ratSq (y j - w j) := fun j hj0 hj1 => by
    have hdPos : 0 < Lg + P.rho j + P.gWeight g / b := by
      have := hApos j; have := rat_div_nonneg hgw hbPos; grind
    have hlam : 0 ≤ P.lamPos j + P.lamNeg j := by have := P.hlamPos j; have := P.hlamNeg j; grind
    have hex := scalar_optClamped_soft_excess hdPos hlam (P.hbox j) (hyBox j)
      (g := Lg * β j + P.corr β j)
    have hwj : w j = optClamp (P.lo j) (P.hi j)
        (ratSoftAsym (P.lamPos j) (P.lamNeg j) (Lg * β j + P.corr β j) /
          (Lg + P.rho j + P.gWeight g / b)) := by
      dsimp only [w]; unfold setBlock; simp only [hj0, hj1, and_self, ↓reduceIte]; rfl
    rw [← hwj] at hex
    unfold penCoord
    unfold ratSq at hex ⊢
    grind
  -- Step 2: Sum coordinatewise inequalities over block `g`
  have hsum :
      ((Lg / 2) * rangeSum (P.g0 g) (P.g1 g) (fun j => ratSq (y j - β j)) -
       rangeSum (P.g0 g) (P.g1 g) (fun j => P.corr β j * (y j - β j)) +
       rangeSum (P.g0 g) (P.g1 g) (fun j => P.penCoord j (y j))) -
      ((Lg / 2) * rangeSum (P.g0 g) (P.g1 g) (fun j => ratSq (w j - β j)) -
       rangeSum (P.g0 g) (P.g1 g) (fun j => P.corr β j * (w j - β j)) +
       rangeSum (P.g0 g) (P.g1 g) (fun j => P.penCoord j (w j))) +
      (P.gWeight g / b) * rangeSum (P.g0 g) (P.g1 g) (fun j => w j * (y j - w j)) ≥
      (Lg / 2) * rangeSum (P.g0 g) (P.g1 g) (fun j => ratSq (y j - w j)) +
      rangeSum (P.g0 g) (P.g1 g) (fun j => (P.rho j / 2) * ratSq (y j - w j)) := by
    have h1 := rangeSum_le hcoord
    unfold rangeSum at h1 ⊢
    have hL : finSum (fun j => if P.g0 g ≤ j.val ∧ j.val < P.g1 g then
          ((Lg / 2) * ratSq (y j - β j) - P.corr β j * (y j - β j) + P.penCoord j (y j)) -
          ((Lg / 2) * ratSq (w j - β j) - P.corr β j * (w j - β j) + P.penCoord j (w j)) +
          (P.gWeight g / b) * (w j * (y j - w j)) else 0) =
        ((Lg / 2) *
          finSum (fun j => if P.g0 g ≤ j.val ∧ j.val < P.g1 g then ratSq (y j - β j) else 0) -
         finSum (fun j => if P.g0 g ≤ j.val ∧ j.val < P.g1 g then P.corr β j * (y j - β j) else 0) +
         finSum (fun j => if P.g0 g ≤ j.val ∧ j.val < P.g1 g then P.penCoord j (y j) else 0)) -
        ((Lg / 2) *
          finSum (fun j => if P.g0 g ≤ j.val ∧ j.val < P.g1 g then ratSq (w j - β j) else 0) -
         finSum (fun j => if P.g0 g ≤ j.val ∧ j.val < P.g1 g then P.corr β j * (w j - β j) else 0) +
         finSum (fun j => if P.g0 g ≤ j.val ∧ j.val < P.g1 g then P.penCoord j (w j) else 0)) +
        (P.gWeight g / b) *
          finSum (fun j => if P.g0 g ≤ j.val ∧ j.val < P.g1 g then w j * (y j - w j) else 0) := by
      simp only [← finSum_mul_left, ← finSum_add, ← finSum_sub]
      refine finSum_congr fun j => ?_
      by_cases hr : P.g0 g ≤ j.val ∧ j.val < P.g1 g <;> simp only [hr, ↓reduceIte] <;> grind
    have hR : finSum (fun j => if P.g0 g ≤ j.val ∧ j.val < P.g1 g then
          ((Lg + P.rho j) / 2) * ratSq (y j - w j) else 0) =
        (Lg / 2) *
          finSum (fun j => if P.g0 g ≤ j.val ∧ j.val < P.g1 g then ratSq (y j - w j) else 0) +
        finSum (fun j => if P.g0 g ≤ j.val ∧ j.val < P.g1 g then
          (P.rho j / 2) * ratSq (y j - w j) else 0) := by
      rw [← finSum_mul_left, ← finSum_add]
      refine finSum_congr fun j => ?_
      by_cases hr : P.g0 g ≤ j.val ∧ j.val < P.g1 g <;> simp only [hr, ↓reduceIte] <;> grind
    rw [hL, hR] at h1; exact h1
  -- Step 3: Cauchy-Schwarz on `(gw / b) * ⟨w, y - w⟩ ≤ gw * (sy - b) + 2 * gw * (b - a)`!
  have hwNormEq : P.blockNormSq g w = P.sglProxNormSq g Lg β b := by
    unfold blockNormSq sglProxNormSq
    refine rangeSum_congr fun j hj0 hj1 => ?_
    dsimp only [w]; unfold setBlock; simp [hj0, hj1]
  have hcsTerm : (P.gWeight g / b) * rangeSum (P.g0 g) (P.g1 g) (fun j => w j * (y j - w j)) ≤
      P.gWeight g * sy - P.gWeight g * b + 2 * P.gWeight g * (b - a) := by
    have hg01 : P.g0 g ≤ P.g1 g := Nat.le_of_lt (P.hgPtrMono g)
    have hg1p : P.g1 g ≤ P.p := P.g1_le_p g
    let ws := sliceVec (P.g0 g) (P.g1 g) hg1p w
    let ys := sliceVec (P.g0 g) (P.g1 g) hg1p y
    have hcs := cauchy_schwarz_sq ws ys
    have hnw : normSq ws ≤ ratSq b := by
      rw [show normSq ws = P.blockNormSq g w from
        finSum_slice_eq_rangeSum hg01 hg1p (fun j => ratSq (w j)), hwNormEq]; exact hbOk
    have hny : normSq ys ≤ ratSq sy := by
      rwa [show normSq ys = P.blockNormSq g y from
        finSum_slice_eq_rangeSum hg01 hg1p (fun j => ratSq (y j))]
    have hdotSq : ratSq (dot ws ys) ≤ ratSq (b * sy) := by
      have h1 := Rat.mul_le_mul_of_nonneg_right hnw (normSq_nonneg ys)
      have h2 := Rat.mul_le_mul_of_nonneg_left hny (ratSq_nonneg b)
      have h3 : ratSq b * ratSq sy = ratSq (b * sy) := by unfold ratSq; grind
      grind
    have hdotLe : rangeSum (P.g0 g) (P.g1 g) (fun j => w j * y j) ≤ b * sy := by
      rw [← finSum_slice_eq_rangeSum hg01 hg1p (fun j => w j * y j)]
      exact Rat.le_trans (rat_le_abs _)
        (rat_abs_le_of_sq_le (Rat.mul_nonneg (Rat.le_of_lt hbPos) hsy0) hdotSq)
    have hgap : ratSq b - P.blockNormSq g w ≤ 2 * b * (b - a) := by
      rw [hwNormEq]
      by_cases haP : 0 < a
      · have haLt := haOk haP
        have hmono := P.sglProxNormSq_mono g hLg hApos haP (Rat.le_of_lt hab) β
        have hsq : ratSq b - ratSq a ≤ 2 * b * (b - a) := by
          have : 0 ≤ (b - a) * (b - a) := ratSq_nonneg (b - a)
          unfold ratSq; grind
        grind
      · have haZ : a = 0 := by grind
        have hnn : 0 ≤ P.sglProxNormSq g Lg β b :=
          rangeSum_nonneg fun j _ _ => ratSq_nonneg _
        have hsq : ratSq b ≤ 2 * b * b := by have := ratSq_nonneg b; unfold ratSq at this ⊢; grind
        rw [haZ]; grind
    have hsplit : rangeSum (P.g0 g) (P.g1 g) (fun j => w j * (y j - w j)) =
        rangeSum (P.g0 g) (P.g1 g) (fun j => w j * y j) - P.blockNormSq g w := by
      unfold blockNormSq rangeSum ratSq; rw [← finSum_sub]
      refine finSum_congr fun j => ?_
      by_cases hr : P.g0 g ≤ j.val ∧ j.val < P.g1 g <;> simp only [hr, ↓reduceIte] <;> grind
    rw [hsplit]
    have hnum : rangeSum (P.g0 g) (P.g1 g) (fun j => w j * y j) - P.blockNormSq g w ≤
        b * sy - ratSq b + 2 * b * (b - a) := by grind
    have hm := Rat.mul_le_mul_of_nonneg_left hnum (rat_div_nonneg hgw hbPos)
    have hbNe : b ≠ 0 := by grind
    have hEqR : (P.gWeight g / b) * (b * sy - ratSq b + 2 * b * (b - a)) =
        P.gWeight g * sy - P.gWeight g * b + 2 * P.gWeight g * (b - a) := by
      unfold ratSq; grind
    rwa [hEqR] at hm
  dsimp only [Q]; unfold blockPen; rw [hkind]; grind

/-- Frobenius majorization on block `g`: `‖X(γ - β)‖₂² ≤ Lg * blockNormSq g (γ - β)` whenever
`∑_{j ∈ g} ‖X_j‖₂² ≤ Lg` and `γ` agrees with `β` outside block `g`. -/
public theorem sgl_majorization_quad (P : UnifiedProb) (g : Fin P.effNg) {Lg : Rat}
    (hLg : rangeSum (P.g0 g) (P.g1 g) (fun j => P.colSq j) ≤ Lg)
    {γ β : RVec P.p}
    (hOut : ∀ j : Fin P.p, ¬(P.g0 g ≤ j.val ∧ j.val < P.g1 g) → γ j = β j) :
    normSq (vecSub (P.matVec γ) (P.matVec β)) ≤ Lg * P.blockNormSq g (vecSub γ β) := by
  have hg01 : P.g0 g ≤ P.g1 g := Nat.le_of_lt (P.hgPtrMono g)
  have hg1p : P.g1 g ≤ P.p := P.g1_le_p g
  have hrow : ∀ i : Fin P.n,
      ratSq (P.matVec γ i - P.matVec β i) ≤
        rangeSum (P.g0 g) (P.g1 g) (fun j => ratSq (P.X i j)) * P.blockNormSq g (vecSub γ β) := by
    intro i
    have hdiff : P.matVec γ i - P.matVec β i =
        finSum (fun t : Fin (P.g1 g - P.g0 g) =>
          P.X i ⟨P.g0 g + t.val, by omega⟩ * (γ ⟨P.g0 g + t.val, by omega⟩ -
            β ⟨P.g0 g + t.val, by omega⟩)) := by
      rw [finSum_slice_eq_rangeSum hg01 hg1p (fun j => P.X i j * (γ j - β j))]
      unfold matVec rangeSum; rw [← finSum_sub]
      refine finSum_congr fun j => ?_
      by_cases hr : P.g0 g ≤ j.val ∧ j.val < P.g1 g
      · simp only [hr, and_self, ↓reduceIte]; grind
      · simp only [hr, ↓reduceIte, hOut j hr]; grind
    rw [hdiff]
    have hcs := cauchy_schwarz_sq
      (fun t : Fin (P.g1 g - P.g0 g) => P.X i ⟨P.g0 g + t.val, by omega⟩)
      (fun t : Fin (P.g1 g - P.g0 g) => γ ⟨P.g0 g + t.val, by omega⟩ - β ⟨P.g0 g + t.val, by omega⟩)
    have h1 : normSq (fun t : Fin (P.g1 g - P.g0 g) => P.X i ⟨P.g0 g + t.val, by omega⟩) =
        rangeSum (P.g0 g) (P.g1 g) (fun j => ratSq (P.X i j)) :=
      finSum_slice_eq_rangeSum hg01 hg1p (fun j => ratSq (P.X i j))
    have h2 : normSq (fun t : Fin (P.g1 g - P.g0 g) =>
          γ ⟨P.g0 g + t.val, by omega⟩ - β ⟨P.g0 g + t.val, by omega⟩) =
        P.blockNormSq g (vecSub γ β) :=
      finSum_slice_eq_rangeSum hg01 hg1p (fun j => ratSq (γ j - β j))
    unfold dot at hcs; rw [h1, h2] at hcs; exact hcs
  have hsum : normSq (vecSub (P.matVec γ) (P.matVec β)) ≤
      finSum (fun i : Fin P.n => rangeSum (P.g0 g) (P.g1 g) (fun j => ratSq (P.X i j))) *
        P.blockNormSq g (vecSub γ β) := by
    have hmul : finSum (fun i : Fin P.n => rangeSum (P.g0 g) (P.g1 g) (fun j => ratSq (P.X i j))) *
          P.blockNormSq g (vecSub γ β) =
        finSum (fun i : Fin P.n =>
          rangeSum (P.g0 g) (P.g1 g) (fun j => ratSq (P.X i j)) *
            P.blockNormSq g (vecSub γ β)) := by
      have hcomm : finSum (fun i : Fin P.n =>
            rangeSum (P.g0 g) (P.g1 g) (fun j => ratSq (P.X i j))) *
            P.blockNormSq g (vecSub γ β) =
          P.blockNormSq g (vecSub γ β) *
            finSum (fun i : Fin P.n => rangeSum (P.g0 g) (P.g1 g) (fun j => ratSq (P.X i j))) := by
        grind
      rw [hcomm, ← finSum_mul_left]
      exact finSum_congr fun i => by grind
    rw [hmul]; exact finSum_le hrow
  have hswap : finSum (fun i : Fin P.n => rangeSum (P.g0 g) (P.g1 g) (fun j => ratSq (P.X i j))) =
      rangeSum (P.g0 g) (P.g1 g) (fun j => P.colSq j) := by
    unfold rangeSum colSq normSq col; rw [finSum_swap]
    refine finSum_congr fun j => ?_
    by_cases hr : P.g0 g ≤ j.val ∧ j.val < P.g1 g
    · simp only [hr]; rfl
    · simp only [hr, ↓reduceIte, finSum_zero]
  rw [hswap] at hsum
  have hnn : 0 ≤ P.blockNormSq g (vecSub γ β) := rangeSum_nonneg fun j _ _ => ratSq_nonneg _
  exact Rat.le_trans hsum (Rat.mul_le_mul_of_nonneg_right hLg hnn)

/-- Exact `k`-step rational square-root bracket `(lo, hi)` with `lo² ≤ a ≤ hi²` and
`hi - lo = T0 / 2^k` (zero `Real.sqrt`!). -/
@[expose] public def ratSqrtBracket (a T0 : Rat) : Nat → Rat × Rat
  | 0 => (0, T0)
  | k + 1 =>
    let (lo, hi) := ratSqrtBracket a T0 k
    let m := (lo + hi) / 2
    if ratSq m < a then (m, hi) else (lo, m)

public theorem ratSqrtBracket_inv {a T0 : Rat} (ha : 0 ≤ a) (hT0 : 0 ≤ T0) (hTop : a ≤ ratSq T0)
    (k : Nat) :
    let (lo, hi) := ratSqrtBracket a T0 k
    0 ≤ lo ∧ lo ≤ hi ∧ hi ≤ T0 ∧ hi - lo = T0 / pow2Nat k ∧
    ratSq lo ≤ a ∧ a ≤ ratSq hi := by
  induction k with
  | zero =>
    unfold ratSqrtBracket pow2Nat ratSq
    refine ⟨by decide, hT0, Rat.le_refl, by grind, by grind, hTop⟩
  | succ k ih =>
    unfold ratSqrtBracket
    dsimp only at ih ⊢
    rcases ih with ⟨hlo0, hlohi, hhiT0, hdiff, hloSq, hhiSq⟩
    let lo := (ratSqrtBracket a T0 k).1
    let hi := (ratSqrtBracket a T0 k).2
    let m := (lo + hi) / 2
    have h2pos := pow2Nat_pos k
    have hpowS : pow2Nat (k + 1) = 2 * pow2Nat k := rfl
    have hhalf : (hi - lo) / 2 = T0 / pow2Nat (k + 1) := by
      rw [hdiff, hpowS]; have : pow2Nat k ≠ 0 := by grind
      grind
    by_cases hlt : ratSq m < a
    · rw [ite_eq_left hlt]
      refine ⟨by dsimp only [m]; grind, by dsimp only [m]; grind, hhiT0,
        by dsimp only [m]; grind, Rat.le_of_lt hlt, hhiSq⟩
    · rw [ite_eq_right hlt]
      refine ⟨hlo0, by dsimp only [m]; grind, by dsimp only [m]; grind,
        by dsimp only [m]; grind, hloSq, by grind⟩

/-- Exact SGL optimality when `X_g = 0` (`Lg = 0`): `w_j = optClamp lo hi 0` with rational
norm bound `sw = (ratSqrtBracket (blockNormSq g w) (blockL1 g w) k).2` and slack
`≤ gw * blockL1 g w / 2^k`! -/
public theorem sgl_zeroX_quadratic_excess (P : UnifiedProb) (g : Fin P.effNg)
    (hkind : P.gKind g = .groupSgl) (hX0 : ∀ i : Fin P.n, ∀ j : Fin P.p,
      P.g0 g ≤ j.val → j.val < P.g1 g → P.X i j = 0)
    (β : RVec P.p) (k : Nat) {y : RVec P.p} {sy : Rat}
    (hyBox : P.BoxFeas y) (hsy0 : 0 ≤ sy) (hsy : P.blockNormSq g y ≤ ratSq sy) :
    let w := P.setBlock g β (optZeroClamp P)
    let sw := (ratSqrtBracket (P.blockNormSq g w) (P.blockL1 g w) k).2
    0 ≤ sw ∧ P.blockNormSq g w ≤ ratSq sw ∧
    (P.blockPen g y sy - P.blockPen g w sw -
      rangeSum (P.g0 g) (P.g1 g) (fun j => P.corr β j * (y j - w j)) ≥
      rangeSum (P.g0 g) (P.g1 g) (fun j => (P.rho j / 2) * ratSq (y j - w j)) -
        P.gWeight g * (P.blockL1 g w / pow2Nat k)) := by
  intro w sw
  have hcorr0 : ∀ j : Fin P.p, P.g0 g ≤ j.val → j.val < P.g1 g → P.corr β j = 0 := fun j h0 h1 => by
    unfold corr dot col
    rw [finSum_congr (g := fun _ => (0 : Rat)) (fun i => by rw [hX0 i j h0 h1]; grind), finSum_zero]
  have hcorrSum0 : rangeSum (P.g0 g) (P.g1 g) (fun j => P.corr β j * (y j - w j)) = 0 := by
    unfold rangeSum
    rw [finSum_congr (g := fun _ => (0 : Rat)) (fun j => by
      by_cases hr : P.g0 g ≤ j.val ∧ j.val < P.g1 g
      · simp only [hr, hcorr0 j hr.1 hr.2]; grind
      · simp [hr]), finSum_zero]
  have hcoord : ∀ j : Fin P.p, P.g0 g ≤ j.val → j.val < P.g1 g →
      P.penCoord j (y j) - P.penCoord j (w j) ≥ (P.rho j / 2) * ratSq (y j - w j) ∧
      (w j).abs ≤ (y j).abs := fun j hj0 hj1 => by
    have hwj : w j = optClamp (P.lo j) (P.hi j) 0 := by
      dsimp only [w]; unfold setBlock optZeroClamp; simp [hj0, hj1]
    have hsat := hyBox j
    have hlp := P.hlamPos j; have hln := P.hlamNeg j; have hrh := P.hrho j
    rw [hwj]; cases hlo : P.lo j with
    | none =>
      cases hhi : P.hi j with
      | none =>
        have hw0 : optClamp none none 0 = 0 := rfl
        rw [hw0]; unfold penCoord ratPosPart ratNegPart ratSq
        have := Rat.mul_nonneg hlp (show 0 ≤ (if 0 ≤ y j then y j else 0) by split <;> grind)
        have := Rat.mul_nonneg hln (show 0 ≤ (if y j ≤ 0 then -y j else 0) by split <;> grind)
        refine ⟨by simp; grind, by simp⟩
      | some h =>
        rw [hhi] at hsat; unfold hiSat at hsat; unfold optClamp; dsimp only
        by_cases hh : h < 0
        · simp only [hh, ↓reduceIte]
          have hyh : y j ≤ h := hsat.2
          have h2 : 0 ≤ h * (y j - h) := by
            have := Rat.mul_nonneg (by grind : 0 ≤ -h) (by grind : 0 ≤ -(y j - h)); grind
          have h3 : 0 ≤ P.rho j * (h * (y j - h)) := Rat.mul_nonneg hrh h2
          unfold penCoord ratPosPart ratNegPart ratSq
          have h4 := Rat.mul_nonneg hln (by grind : 0 ≤ h - y j)
          refine ⟨by
            simp only [show ¬(0 ≤ y j) by grind, show y j ≤ 0 by grind,
              show ¬(0 ≤ h) by grind, show h ≤ 0 by grind, ↓reduceIte]; grind, ?_⟩
          rw [rat_abs_eq h, rat_abs_eq (y j)]
          simp only [show ¬(0 ≤ h) by grind, show ¬(0 ≤ y j) by grind, ↓reduceIte]; grind
        · simp only [hh, ↓reduceIte]
          unfold penCoord ratPosPart ratNegPart ratSq
          have := Rat.mul_nonneg hlp (show 0 ≤ (if 0 ≤ y j then y j else 0) by split <;> grind)
          have := Rat.mul_nonneg hln (show 0 ≤ (if y j ≤ 0 then -y j else 0) by split <;> grind)
          refine ⟨by simp; grind, by simp⟩
    | some l =>
      rw [hlo] at hsat; unfold loSat at hsat
      cases hhi : P.hi j with
      | none =>
        unfold optClamp; dsimp only
        by_cases hl : 0 < l
        · simp only [hl, ↓reduceIte]
          have hyl : l ≤ y j := hsat.1
          have h2 : 0 ≤ l * (y j - l) := Rat.mul_nonneg (by grind) (by grind)
          have h3 : 0 ≤ P.rho j * (l * (y j - l)) := Rat.mul_nonneg hrh h2
          unfold penCoord ratPosPart ratNegPart ratSq
          have h4 := Rat.mul_nonneg hlp (by grind : 0 ≤ y j - l)
          refine ⟨by
            simp only [show 0 ≤ y j by grind, show ¬(y j ≤ 0) by grind,
              show 0 ≤ l by grind, show ¬(l ≤ 0) by grind, ↓reduceIte]; grind, ?_⟩
          rw [rat_abs_eq l, rat_abs_eq (y j)]
          simp only [show 0 ≤ l by grind, show 0 ≤ y j by grind, ↓reduceIte]; grind
        · simp only [hl, ↓reduceIte]
          unfold penCoord ratPosPart ratNegPart ratSq
          have := Rat.mul_nonneg hlp (show 0 ≤ (if 0 ≤ y j then y j else 0) by split <;> grind)
          have := Rat.mul_nonneg hln (show 0 ≤ (if y j ≤ 0 then -y j else 0) by split <;> grind)
          refine ⟨by simp; grind, by simp⟩
      | some h =>
        rw [hhi] at hsat; unfold hiSat at hsat
        have hlh : l ≤ h := by
          have := P.hbox j; rw [hlo, hhi] at this; exact of_decide_eq_true this
        unfold optClamp; dsimp only
        by_cases hl : 0 < l
        · have hnh : ¬(h < l) := by grind
          simp only [hl, hnh, ↓reduceIte]
          have h2 : 0 ≤ l * (y j - l) := Rat.mul_nonneg (by grind) (by grind)
          have h3 : 0 ≤ P.rho j * (l * (y j - l)) := Rat.mul_nonneg hrh h2
          unfold penCoord ratPosPart ratNegPart ratSq
          have h4 := Rat.mul_nonneg hlp (by grind : 0 ≤ y j - l)
          refine ⟨by
            simp only [show 0 ≤ y j by grind, show ¬(y j ≤ 0) by grind,
              show 0 ≤ l by grind, show ¬(l ≤ 0) by grind, ↓reduceIte]; grind, ?_⟩
          rw [rat_abs_eq l, rat_abs_eq (y j)]
          simp only [show 0 ≤ l by grind, show 0 ≤ y j by grind, ↓reduceIte]; grind
        · by_cases hh : h < 0
          · simp only [hl, hh, ↓reduceIte]
            have h2 : 0 ≤ h * (y j - h) := by
              have := Rat.mul_nonneg (by grind : 0 ≤ -h) (by grind : 0 ≤ -(y j - h)); grind
            have h3 : 0 ≤ P.rho j * (h * (y j - h)) := Rat.mul_nonneg hrh h2
            unfold penCoord ratPosPart ratNegPart ratSq
            have h4 := Rat.mul_nonneg hln (by grind : 0 ≤ h - y j)
            refine ⟨by
              simp only [show ¬(0 ≤ y j) by grind, show y j ≤ 0 by grind,
                show ¬(0 ≤ h) by grind, show h ≤ 0 by grind, ↓reduceIte]; grind, ?_⟩
            rw [rat_abs_eq h, rat_abs_eq (y j)]
            simp only [show ¬(0 ≤ h) by grind, show ¬(0 ≤ y j) by grind, ↓reduceIte]; grind
          · simp only [hl, hh, ↓reduceIte]
            unfold penCoord ratPosPart ratNegPart ratSq
            have := Rat.mul_nonneg hlp (show 0 ≤ (if 0 ≤ y j then y j else 0) by split <;> grind)
            have := Rat.mul_nonneg hln (show 0 ≤ (if y j ≤ 0 then -y j else 0) by split <;> grind)
            refine ⟨by simp; grind, by simp⟩
  have hbn_nn : 0 ≤ P.blockNormSq g w := rangeSum_nonneg fun j _ _ => ratSq_nonneg _
  have hbl1_nn : 0 ≤ P.blockL1 g w := rangeSum_nonneg fun j _ _ => rat_abs_nonneg _
  have hbr := ratSqrtBracket_inv hbn_nn hbl1_nn (P.blockNormSq_le_blockL1_sq g w) k
  rcases hbr with ⟨hlo0, hlohi, _, hdiff, hloSq, hhiSq⟩
  refine ⟨by grind, hhiSq, ?_⟩
  have hbn_le : P.blockNormSq g w ≤ P.blockNormSq g y :=
    rangeSum_le fun j h0 h1 => rat_sq_le_sq_of_abs_le (hcoord j h0 h1).2
  have hloLeSy : (ratSqrtBracket (P.blockNormSq g w) (P.blockL1 g w) k).1 ≤ sy :=
    rat_le_of_sq_le hlo0 hsy0 (Rat.le_trans hloSq (Rat.le_trans hbn_le hsy))
  have hswLe : sw - sy ≤ P.blockL1 g w / pow2Nat k := by dsimp only [sw]; grind
  have hgwTerm := Rat.mul_le_mul_of_nonneg_left hswLe (P.hgWeight g)
  have hpenSum : rangeSum (P.g0 g) (P.g1 g) (fun j => P.penCoord j (y j)) -
      rangeSum (P.g0 g) (P.g1 g) (fun j => P.penCoord j (w j)) ≥
      rangeSum (P.g0 g) (P.g1 g) (fun j => (P.rho j / 2) * ratSq (y j - w j)) := by
    unfold rangeSum; rw [← finSum_sub]
    refine finSum_le fun j => ?_
    by_cases hr : P.g0 g ≤ j.val ∧ j.val < P.g1 g
    · simp only [hr, and_self, ↓reduceIte]; exact (hcoord j hr.1 hr.2).1
    · simp only [hr, ↓reduceIte]; grind
  rw [hcorrSum0]; unfold blockPen; rw [hkind]; grind

/-- **Exact Closed-Form Unconstrained Uniform-`ρ` Group-SGL Target Equivalence (`<= std3`):**
When `lo = none, hi = none, rho j = rho0 > 0` on block `g`, the closed-form group soft-thresholding
`x_j = max(0, 1 - gw / ‖s‖₂) * s_j / (Lg + rho0)` matches `sglProxCoord P g Lg β j b` for any
rational bisection bracket `(a, b)`! -/
public theorem sgl_unb_closedForm_close_to_bisect (P : UnifiedProb) (g : Fin P.effNg)
    {Lg rho0 a b sNorm : Rat}
    (hLg : 0 ≤ Lg) (hρ0 : 0 < rho0) (hgw : 0 < P.gWeight g)
    (hUnb : ∀ j : Fin P.p, P.g0 g ≤ j.val → j.val < P.g1 g →
      P.lo j = none ∧ P.hi j = none ∧ P.rho j = rho0)
    (ha0 : 0 ≤ a) (hab : a < b)
    (β : RVec P.p)
    (hbOk : P.sglProxNormSq g Lg β b ≤ ratSq b)
    (haOk : 0 < a → ratSq a < P.sglProxNormSq g Lg β a)
    (hsNorm0 : 0 ≤ sNorm)
    (hsNormSq : ratSq sNorm =
      rangeSum (P.g0 g) (P.g1 g) (fun j =>
        ratSq (ratSoftAsym (P.lamPos j) (P.lamNeg j) (Lg * β j + P.corr β j)))) :
    let tEx := if P.gWeight g < sNorm then (sNorm - P.gWeight g) / (Lg + rho0) else 0
    (b - tEx).abs ≤ b - a := by
  intro tEx
  have hA : 0 < Lg + rho0 := by grind
  have hFormula : ∀ t : Rat, 0 < t →
      P.sglProxNormSq g Lg β t = ratSq (sNorm / (Lg + rho0 + P.gWeight g / t)) := fun t ht => by
    have hdPos : 0 < Lg + rho0 + P.gWeight g / t := by
      have := rat_div_pos hgw ht; grind
    unfold sglProxNormSq
    have hc : rangeSum (P.g0 g) (P.g1 g) (fun j => ratSq (P.sglProxCoord g Lg β j t)) =
        (1 / ratSq (Lg + rho0 + P.gWeight g / t)) *
          rangeSum (P.g0 g) (P.g1 g) (fun j =>
            ratSq (ratSoftAsym (P.lamPos j) (P.lamNeg j) (Lg * β j + P.corr β j))) := by
      unfold rangeSum; rw [← finSum_mul_left]
      refine finSum_congr fun j => ?_
      by_cases hr : P.g0 g ≤ j.val ∧ j.val < P.g1 g
      · simp only [hr]
        have ⟨hlo, hhi, hrh⟩ := hUnb j hr.1 hr.2
        unfold sglProxCoord; rw [hlo, hhi, hrh]; unfold optClamp; dsimp only
        unfold ratSq; have : Lg + rho0 + P.gWeight g / t ≠ 0 := by grind
        grind
      · simp only [hr, ↓reduceIte]; grind
    rw [hc, ← hsNormSq]; unfold ratSq
    have : Lg + rho0 + P.gWeight g / t ≠ 0 := by grind
    grind
  have hbPos : 0 < b := by grind
  have hble : sNorm / (Lg + rho0 + P.gWeight g / b) ≤ b := by
    have h1 := hFormula b hbPos ▸ hbOk
    exact rat_le_of_sq_le (rat_div_nonneg hsNorm0 (by have := rat_div_pos hgw hbPos; grind))
      (Rat.le_of_lt hbPos) h1
  have hbGe : tEx ≤ b := by
    dsimp only [tEx]; split
    · have hden : 0 < Lg + rho0 + P.gWeight g / b := by have := rat_div_pos hgw hbPos; grind
      rw [rat_div_le_iff hden] at hble
      have hne : b ≠ 0 := by grind
      have halg : b * (Lg + rho0 + P.gWeight g / b) = b * (Lg + rho0) + P.gWeight g := by grind
      rw [halg] at hble
      rw [rat_div_le_iff hA]; grind
    · exact Rat.le_of_lt hbPos
  have haLe : a ≤ tEx := by
    by_cases haP : 0 < a
    · have haGt := hFormula a haP ▸ haOk haP
      have hden : 0 < Lg + rho0 + P.gWeight g / a := by have := rat_div_pos hgw haP; grind
      have hlt : a < sNorm / (Lg + rho0 + P.gWeight g / a) := by
        by_cases hge : a < sNorm / (Lg + rho0 + P.gWeight g / a)
        · exact hge
        · exfalso
          have hle := rat_sq_le_sq_of_abs_le (a := sNorm / (Lg + rho0 + P.gWeight g / a)) (b := a)
            (by rw [rat_abs_eq, rat_abs_eq, ite_eq_left (rat_div_nonneg hsNorm0 hden),
                  ite_eq_left (Rat.le_of_lt haP)]; grind)
          grind
      have hne : a ≠ 0 := by grind
      have hmul := Rat.mul_lt_mul_of_pos_right hlt hden
      have hR : sNorm / (Lg + rho0 + P.gWeight g / a) * (Lg + rho0 + P.gWeight g / a) = sNorm := by
        have : Lg + rho0 + P.gWeight g / a ≠ 0 := by grind
        grind
      have hL : a * (Lg + rho0 + P.gWeight g / a) = a * (Lg + rho0) + P.gWeight g := by grind
      rw [hL, hR] at hmul
      have hsGt : P.gWeight g < sNorm := by have := rat_mul_pos haP hA; grind
      dsimp only [tEx]; rw [ite_eq_left hsGt, rat_le_div_iff hA]; grind
    · have haZ : a = 0 := by grind
      rw [haZ]; dsimp only [tEx]; split
      · exact rat_div_nonneg (by grind) hA
      · exact Rat.le_refl
  rw [rat_abs_eq]; split <;> grind

/-- **Singleton SGL (`|g| = 1`) Exact 1D Quadratic Excess (`<= std3`):** -/
public theorem sgl_singleton_quadratic_excess (P : UnifiedProb) (g : Fin P.effNg)
    (hkind : P.gKind g = .groupSgl) {j0 : Fin P.p}
    (hg0 : P.g0 g = j0.val) (hg1 : P.g1 g = j0.val + 1)
    (hcurv : 0 < P.colSq j0 + P.rho j0) (β : RVec P.p) (s : Fin P.effNg → Rat)
    {z : Rat} (hz : loSat (P.lo j0) z ∧ hiSat (P.hi j0) z) :
    let gw := P.gWeight g
    let a := P.colSq j0 + P.rho j0
    let c := P.colSq j0 * β j0 + P.corr β j0
    let t := optClamp (P.lo j0) (P.hi j0)
      (ratSoftAsym (P.lamPos j0 + gw) (P.lamNeg j0 + gw) c / a)
    P.unifiedObj (setCoord β j0 z) (P.setNorm s g z.abs) -
    P.unifiedObj (setCoord β j0 t) (P.setNorm s g t.abs) ≥
      (a / 2) * ratSq (z - t) := by
  intro gw a c t
  have hlam : 0 ≤ (P.lamPos j0 + gw) + (P.lamNeg j0 + gw) := by
    have := P.hlamPos j0; have := P.hlamNeg j0; have := P.hgWeight g; grind
  have hex := scalar_optClamped_soft_excess hcurv hlam (P.hbox j0) hz (g := c)
  have hresDiff : ∀ x : Rat, normSq (P.res (setCoord β j0 x)) - normSq (P.res β) =
      P.colSq j0 * ratSq (x - β j0) - 2 * (x - β j0) * P.corr β j0 := fun x => by
    unfold normSq colSq corr dot col ratSq; rw [← finSum_sub]
    have hc : finSum (fun i => P.res (setCoord β j0 x) i * P.res (setCoord β j0 x) i -
          P.res β i * P.res β i) =
        finSum (fun i => ((x - β j0) * (x - β j0)) * (P.X i j0 * P.X i j0) +
          (-2 * (x - β j0)) * (P.X i j0 * P.res β i)) :=
      finSum_congr fun i => by rw [P.res_setCoord]; grind
    rw [hc, finSum_add, finSum_mul_left, finSum_mul_left]; unfold normSq ratSq; grind
  have hpenDiff : ∀ x : Rat,
      finSum (fun g' : Fin P.effNg => P.blockPen g' (setCoord β j0 x) (P.setNorm s g x.abs g')) -
      finSum (fun g' : Fin P.effNg => P.blockPen g' β (s g')) =
      (P.penCoord j0 x + gw * x.abs) - (P.penCoord j0 (β j0) + gw * s g) := fun x => by
    rw [← finSum_sub]
    have hsing : ∀ f : Fin P.p → Rat, rangeSum (P.g0 g) (P.g1 g) f = f j0 := fun f => by
      unfold rangeSum
      have hc : finSum (fun k : Fin P.p => if P.g0 g ≤ k.val ∧ k.val < P.g1 g then f k else 0) =
          finSum (fun k : Fin P.p => if k = j0 then f j0 else 0) :=
        finSum_congr fun k => by
          by_cases hkj : k = j0
          · subst hkj; simp [hg0, hg1]
          · have hne : k.val ≠ j0.val := fun hv => hkj (Fin.ext hv)
            have hnot : ¬(P.g0 g ≤ k.val ∧ k.val < P.g1 g) := by rw [hg0, hg1]; omega
            simp [hkj, hnot]
      rw [hc, finSum_ite_eq]
    have hc : finSum (fun g' : Fin P.effNg =>
        P.blockPen g' (setCoord β j0 x) (P.setNorm s g x.abs g') - P.blockPen g' β (s g')) =
        finSum (fun g' : Fin P.effNg =>
          if g' = g then (P.penCoord j0 x + gw * x.abs) - (P.penCoord j0 (β j0) + gw * s g)
          else 0) :=
      finSum_congr fun g' => by
        by_cases hgg : g' = g
        · subst hgg; simp only [↓reduceIte]; unfold blockPen setNorm
          rw [hkind, hsing (fun k => P.penCoord k (setCoord β j0 x k)),
            hsing (fun k => P.penCoord k (β k))]
          simp only [↓reduceIte, setCoord]; rfl
        · simp only [hgg, ↓reduceIte]; unfold setNorm; simp only [hgg, ↓reduceIte]
          have hdisj : ∀ k : Fin P.p, P.g0 g' ≤ k.val → k.val < P.g1 g' →
              setCoord β j0 x k = β k := fun k hk0 hk1 => by
            have hkj : k ≠ j0 := by
              intro heq; subst heq
              have hle : ∀ u v : Fin (P.effNg + 1), u.val ≤ v.val → P.gPtr u ≤ P.gPtr v :=
                fun _ _ hab => fin_mono_of_adj P.gPtr (fun r => Nat.le_of_lt (P.hgPtrMono r)) hab
              have hne : g'.val ≠ g.val := fun hv => hgg (Fin.ext hv)
              unfold g0 at hk0 hg0; unfold g1 at hk1 hg1
              rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
              · have := hle g'.succ g.castSucc (by simp; omega); omega
              · have := hle g.succ g'.castSucc (by simp; omega); omega
            unfold setCoord; simp [hkj]
          rw [P.blockPen_congr g' hdisj]; grind
    rw [hc, finSum_ite_eq]
  have h1 := hresDiff z; have h2 := hresDiff t
  have h3 := hpenDiff z; have h4 := hpenDiff t
  have hdiffObj : P.unifiedObj (setCoord β j0 z) (P.setNorm s g z.abs) -
      P.unifiedObj (setCoord β j0 t) (P.setNorm s g t.abs) =
      (1 / 2) * ((normSq (P.res (setCoord β j0 z)) - normSq (P.res β)) -
        (normSq (P.res (setCoord β j0 t)) - normSq (P.res β))) +
      ((P.penCoord j0 z + gw * z.abs) - (P.penCoord j0 t + gw * t.abs)) := by
    unfold unifiedObj; grind
  rw [hdiffObj, h1, h2]
  have habsZ := rat_posPart_add_negPart z
  have habsT := rat_posPart_add_negPart t
  have hEq : (1 / 2) * ((P.colSq j0 * ratSq (z - β j0) - 2 * (z - β j0) * P.corr β j0) -
        (P.colSq j0 * ratSq (t - β j0) - 2 * (t - β j0) * P.corr β j0)) +
      ((P.penCoord j0 z + gw * z.abs) - (P.penCoord j0 t + gw * t.abs)) =
      ((a / 2) * ratSq z - c * z + (P.lamPos j0 + gw) * ratPosPart z +
        (P.lamNeg j0 + gw) * ratNegPart z) -
      ((a / 2) * ratSq t - c * t + (P.lamPos j0 + gw) * ratPosPart t +
        (P.lamNeg j0 + gw) * ratNegPart t) := by
    dsimp only [a, c, gw]; unfold penCoord ratSq; grind
  rw [hEq]; exact hex

/-- **Block-Local Objective Lipschitz Excess for `GROUP_SGL` (`<= std3`):** -/
public theorem sgl_block_obj_lipschitz_excess (P : UnifiedProb) (g : Fin P.effNg)
    {M_X M_y M_β M_lam M_ρ M_w Lg eT : Rat}
    (hMX : 0 ≤ M_X) (hMy : 0 ≤ M_y) (hMβ : 0 ≤ M_β) (hMlam : 0 ≤ M_lam)
    (hMρ : 0 ≤ M_ρ) (hMw : 0 ≤ M_w) (heT : 0 ≤ eT)
    (hX : ∀ i j, (P.X i j).abs ≤ M_X) (hy : ∀ i, (P.y i).abs ≤ M_y)
    (hlam : ∀ j, P.lamPos j ≤ M_lam ∧ P.lamNeg j ≤ M_lam)
    (hrho : ∀ j, P.rho j ≤ M_ρ) (hgw : P.gWeight g ≤ M_w)
    (hLg : rangeSum (P.g0 g) (P.g1 g) (fun j => P.colSq j) ≤ Lg)
    {γ w : RVec P.p} {sγ sw : Fin P.effNg → Rat}
    (hOut : ∀ j : Fin P.p, ¬(P.g0 g ≤ j.val ∧ j.val < P.g1 g) → γ j = w j)
    (hsOut : ∀ g' : Fin P.effNg, g' ≠ g → sγ g' = sw g')
    (hw : ∀ j, (w j).abs ≤ M_β) (herr : ∀ j, (γ j - w j).abs ≤ eT)
    (hsDiff : P.gKind g = .groupSgl → sγ g - sw g ≤ P.blockL1 g (vecSub γ w)) :
    let sz : Rat := ((P.g1 g - P.g0 g : Nat) : Rat)
    let M_r := M_y + (P.p : Rat) * M_X * M_β
    let G_1 := (P.n : Rat) * M_X * M_r + M_lam + M_ρ * M_β + M_w * ((P.p : Rat) * M_β + 1)
    P.unifiedObj γ sγ - P.unifiedObj w sw ≤
      (sz * (Lg + M_ρ + (P.p : Rat) * M_w) / 2) * ratSq eT + sz * G_1 * eT := by
  intro sz M_r G_1
  have hexp := P.unifiedObj_sub_expansion γ w sγ sw
  have hmv := P.sgl_majorization_quad g hLg hOut
  have hbn_le : P.blockNormSq g (vecSub γ w) ≤ sz * ratSq eT := by
    unfold blockNormSq vecSub; rw [← P.rangeSum_const_eq_size g (ratSq eT)]
    refine rangeSum_le fun j _ _ => rat_sq_le_sq_of_abs_le ?_
    rw [rat_abs_eq eT, ite_eq_left heT]; exact herr j
  have hLgNN : 0 ≤ Lg :=
    Rat.le_trans (rangeSum_nonneg fun j _ _ => normSq_nonneg _) hLg
  have hmv2 : (1 / 2) * normSq (vecSub (P.matVec γ) (P.matVec w)) ≤ (sz * Lg / 2) * ratSq eT := by
    have h1 := Rat.mul_le_mul_of_nonneg_left hbn_le hLgNN
    have h2 := Rat.mul_le_mul_of_nonneg_left (Rat.le_trans hmv h1)
      (rat_div_nonneg (by decide : (0 : Rat) ≤ 1) (by decide : (0 : Rat) < 2))
    grind
  have hsum_single : finSum (fun g' : Fin P.effNg =>
        P.blockPen g' γ (sγ g') - P.blockPen g' w (sw g') -
          rangeSum (P.g0 g') (P.g1 g') (fun j => P.corr w j * (γ j - w j))) =
      P.blockPen g γ (sγ g) - P.blockPen g w (sw g) -
        rangeSum (P.g0 g) (P.g1 g) (fun j => P.corr w j * (γ j - w j)) := by
    have hc : finSum (fun g' : Fin P.effNg =>
          P.blockPen g' γ (sγ g') - P.blockPen g' w (sw g') -
            rangeSum (P.g0 g') (P.g1 g') (fun j => P.corr w j * (γ j - w j))) =
        finSum (fun g' : Fin P.effNg =>
          if g' = g then P.blockPen g γ (sγ g) - P.blockPen g w (sw g) -
            rangeSum (P.g0 g) (P.g1 g) (fun j => P.corr w j * (γ j - w j)) else 0) :=
      finSum_congr fun g' => by
        by_cases hgg : g' = g
        · subst hgg; simp
        · simp only [hgg, ↓reduceIte]
          have hdisj : ∀ k : Fin P.p, P.g0 g' ≤ k.val → k.val < P.g1 g' → γ k = w k := by
            intro k hk0 hk1
            refine hOut k ?_
            intro hr
            have hle : ∀ u v : Fin (P.effNg + 1), u.val ≤ v.val → P.gPtr u ≤ P.gPtr v :=
              fun _ _ hab => fin_mono_of_adj P.gPtr (fun r => Nat.le_of_lt (P.hgPtrMono r)) hab
            have hne : g'.val ≠ g.val := fun hv => hgg (Fin.ext hv)
            unfold g0 at hk0; unfold g1 at hk1; unfold g0 g1 at hr
            rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
            · have := hle g'.succ g.castSucc (by simp; omega); omega
            · have := hle g.succ g'.castSucc (by simp; omega); omega
          rw [P.blockPen_congr g' hdisj, hsOut g' hgg]
          have hcorr0 : rangeSum (P.g0 g') (P.g1 g') (fun j => P.corr w j * (γ j - w j)) = 0 := by
            unfold rangeSum
            rw [finSum_congr (g := fun _ => (0 : Rat)) (fun k => by
              by_cases hr : P.g0 g' ≤ k.val ∧ k.val < P.g1 g'
              · simp only [hr, hdisj k hr.1 hr.2]; grind
              · simp [hr]), finSum_zero]
          rw [hcorr0]; grind
    rw [hc, finSum_ite_eq]
  -- Reuse the exact same single-block bound as in `unifiedObj_sub_le_of_coord_err`:
  have hszNN : 0 ≤ sz := Rat.natCast_nonneg
  have hszLeP : sz ≤ (P.p : Rat) := Rat.natCast_le_natCast.mpr (P.blockSize_le_p g)
  have hL1err : P.blockL1 g (vecSub γ w) ≤ sz * eT := by
    unfold blockL1 vecSub; rw [← P.rangeSum_const_eq_size g eT]
    exact rangeSum_le fun j _ _ => herr j
  have hbase_le : rangeSum (P.g0 g) (P.g1 g) (fun j => P.penCoord j (γ j)) -
      rangeSum (P.g0 g) (P.g1 g) (fun j => P.penCoord j (w j)) -
      rangeSum (P.g0 g) (P.g1 g) (fun j => P.corr w j * (γ j - w j)) ≤
      sz * ((M_ρ / 2) * ratSq eT + ((P.n : Rat) * M_X * M_r + M_lam + M_ρ * M_β) * eT) := by
    rw [← P.rangeSum_const_eq_size g]
    unfold rangeSum; rw [← finSum_sub, ← finSum_sub]
    refine finSum_le fun j => ?_
    by_cases hr : P.g0 g ≤ j.val ∧ j.val < P.g1 g
    · simp only [hr, and_self, ↓reduceIte]
      have hcorr_le : -(P.corr w j * (γ j - w j)) ≤ ((P.n : Rat) * M_X * M_r) * eT := by
        have h1 := rat_le_abs (-(P.corr w j * (γ j - w j)))
        rw [rat_abs_neg, rat_abs_mul] at h1
        have hc := P.corr_abs_le_of_bounds hMX hMy hMβ hX hy hw j
        have hm1 := Rat.mul_le_mul_of_nonneg_right hc (rat_abs_nonneg (γ j - w j))
        have hMrNN : 0 ≤ M_r := by
          dsimp only [M_r]
          have := Rat.mul_nonneg (Rat.mul_nonneg (Rat.natCast_nonneg (a := P.p)) hMX) hMβ; grind
        have hm2 := Rat.mul_le_mul_of_nonneg_left (herr j)
          (Rat.mul_nonneg (Rat.mul_nonneg (Rat.natCast_nonneg (a := P.n)) hMX) hMrNN)
        dsimp only [M_r] at hm1 ⊢; grind
      have hl1 : (P.lamPos j * ratPosPart (γ j) + P.lamNeg j * ratNegPart (γ j)) -
          (P.lamPos j * ratPosPart (w j) + P.lamNeg j * ratNegPart (w j)) ≤ M_lam * eT := by
        have h1 := l1_asym_sub_le' (P.hlamPos j) (hlam j).1 (P.hlamNeg j) (hlam j).2
          (z := γ j) (t := w j)
        have h2 := Rat.mul_le_mul_of_nonneg_left (herr j) hMlam; grind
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
        have hm4 := Rat.mul_le_mul_of_nonneg_left (herr j) (Rat.mul_nonneg hMρ hMβ); grind
      have hpen_decomp : P.penCoord j (γ j) - P.penCoord j (w j) =
          ((P.lamPos j * ratPosPart (γ j) + P.lamNeg j * ratNegPart (γ j)) -
           (P.lamPos j * ratPosPart (w j) + P.lamNeg j * ratNegPart (w j))) +
          (P.rho j / 2) * ratSq (γ j - w j) + P.rho j * w j * (γ j - w j) := by
        unfold penCoord ratSq; grind
      rw [hpen_decomp]; grind
    · simp only [hr, ↓reduceIte]; grind
  have hMwP_nn : 0 ≤ sz * ((((P.p : Rat) * M_w) / 2) * ratSq eT) :=
    Rat.mul_nonneg hszNN (Rat.mul_nonneg (rat_div_nonneg
      (Rat.mul_nonneg Rat.natCast_nonneg hMw) (by decide)) (ratSq_nonneg eT))
  have hMwL_nn : 0 ≤ sz * ((M_w * ((P.p : Rat) * M_β + 1)) * eT) :=
    Rat.mul_nonneg hszNN (Rat.mul_nonneg (Rat.mul_nonneg hMw
      (by have := Rat.mul_nonneg (Rat.natCast_nonneg (a := P.p)) hMβ; grind)) heT)
  have hpenG : P.blockPen g γ (sγ g) - P.blockPen g w (sw g) -
      rangeSum (P.g0 g) (P.g1 g) (fun j => P.corr w j * (γ j - w j)) ≤
      sz * (((M_ρ + (P.p : Rat) * M_w) / 2) * ratSq eT + G_1 * eT) := by
    unfold blockPen; cases hk : P.gKind g
    · dsimp only [G_1, sz] at hbase_le hMwP_nn hMwL_nn ⊢; grind
    · have hdL1 : (P.blockL1 g γ - P.blockL1 g w).abs ≤ sz * eT := by
        have h1 : P.blockL1 g γ - P.blockL1 g w =
            rangeSum (P.g0 g) (P.g1 g) (fun j => (γ j).abs - (w j).abs) := by
          unfold blockL1 rangeSum; rw [← finSum_sub]
          exact finSum_congr fun j => by split <;> grind
        rw [h1]
        have h2 : (rangeSum (P.g0 g) (P.g1 g) (fun j => (γ j).abs - (w j).abs)).abs ≤
            P.blockL1 g (vecSub γ w) := by
          unfold rangeSum blockL1 vecSub
          refine Rat.le_trans (finSum_abs_le_l1 _) (finSum_le fun j => ?_)
          by_cases hr : P.g0 g ≤ j.val ∧ j.val < P.g1 g
          · simp only [hr, and_self, ↓reduceIte]; exact rat_abs_sub_abs_le (γ j) (w j)
          · simp only [hr, ↓reduceIte]; decide
        exact Rat.le_trans h2 hL1err
      have hwL1 : P.blockL1 g w ≤ sz * M_β := by
        unfold blockL1; rw [← P.rangeSum_const_eq_size g M_β]
        exact rangeSum_le fun j _ _ => hw j
      have hwL1_nn : 0 ≤ P.blockL1 g w := rangeSum_nonneg fun j _ _ => rat_abs_nonneg _
      have hsq_d : ratSq (P.blockL1 g γ - P.blockL1 g w) ≤ ratSq (sz * eT) := by
        refine rat_sq_le_sq_of_abs_le ?_
        rw [rat_abs_eq (sz * eT), ite_eq_left (Rat.mul_nonneg hszNN heT)]; exact hdL1
      have hq_el : (P.gWeight g / 2) * ratSq (P.blockL1 g γ - P.blockL1 g w) ≤
          sz * ((((P.p : Rat) * M_w) / 2) * ratSq eT) := by
        have h1 := Rat.mul_le_mul_of_nonneg_right
          (rat_div_le_div_of_nonneg_right hgw (by decide : (0 : Rat) < 2))
          (ratSq_nonneg (P.blockL1 g γ - P.blockL1 g w))
        have h2 := Rat.mul_le_mul_of_nonneg_left hsq_d
          (rat_div_nonneg hMw (by decide : (0 : Rat) < 2))
        have h3 : (M_w / 2) * ratSq (sz * eT) = (sz * (sz * M_w) / 2) * ratSq eT := by
          unfold ratSq; grind
        have h4 := Rat.mul_le_mul_of_nonneg_right
          (Rat.mul_le_mul_of_nonneg_left hszLeP hszNN) hMw
        have h5 := Rat.mul_le_mul_of_nonneg_right
          (rat_div_le_div_of_nonneg_right h4 (by decide : (0 : Rat) < 2)) (ratSq_nonneg eT)
        grind
      have hl_el : P.gWeight g * P.blockL1 g w * (P.blockL1 g γ - P.blockL1 g w) ≤
          sz * (M_w * ((P.p : Rat) * M_β + 1) * eT) := by
        have h1 := Rat.mul_le_mul_of_nonneg_left
          (Rat.le_trans (rat_le_abs _) hdL1) (Rat.mul_nonneg (P.hgWeight g) hwL1_nn)
        have h2 := Rat.mul_le_mul_of_nonneg_right hgw hwL1_nn
        have h3 := Rat.mul_le_mul_of_nonneg_left hwL1 hMw
        have h4 := Rat.mul_le_mul_of_nonneg_right (Rat.le_trans h2 h3) (Rat.mul_nonneg hszNN heT)
        have h5 : M_w * (sz * M_β) * (sz * eT) = sz * (M_w * (sz * M_β) * eT) := by grind
        have h6 : M_w * (sz * M_β) ≤ M_w * ((P.p : Rat) * M_β + 1) := by
          have := Rat.mul_le_mul_of_nonneg_right hszLeP hMβ
          exact Rat.mul_le_mul_of_nonneg_left (by grind) hMw
        have h7 := Rat.mul_le_mul_of_nonneg_left (Rat.mul_le_mul_of_nonneg_right h6 heT) hszNN
        grind
      have hexpand : (P.gWeight g / 2) * ratSq (P.blockL1 g γ) -
          (P.gWeight g / 2) * ratSq (P.blockL1 g w) =
          (P.gWeight g / 2) * ratSq (P.blockL1 g γ - P.blockL1 g w) +
          P.gWeight g * P.blockL1 g w * (P.blockL1 g γ - P.blockL1 g w) := by
        unfold ratSq; grind
      change (rangeSum (P.g0 g) (P.g1 g) (fun j => P.penCoord j (γ j)) +
          (P.gWeight g / 2) * ratSq (P.blockL1 g γ)) -
        (rangeSum (P.g0 g) (P.g1 g) (fun j => P.penCoord j (w j)) +
          (P.gWeight g / 2) * ratSq (P.blockL1 g w)) -
        rangeSum (P.g0 g) (P.g1 g) (fun j => P.corr w j * (γ j - w j)) ≤ _
      dsimp only [G_1, sz] at hbase_le hq_el hl_el ⊢; grind
    · have hs1 := Rat.mul_le_mul_of_nonneg_left (Rat.le_trans (hsDiff hk) hL1err) (P.hgWeight g)
      have hs2 := Rat.mul_le_mul_of_nonneg_right hgw (Rat.mul_nonneg hszNN heT)
      have hs3 : M_w * (sz * eT) ≤ sz * (M_w * ((P.p : Rat) * M_β + 1) * eT) := by
        have h1 : 0 ≤ M_w * ((P.p : Rat) * M_β) * eT :=
          Rat.mul_nonneg (Rat.mul_nonneg hMw (Rat.mul_nonneg Rat.natCast_nonneg hMβ)) heT
        have h2 := Rat.mul_nonneg hszNN h1; grind
      dsimp only [G_1, sz] at hbase_le hMwP_nn hs1 hs2 hs3 ⊢; grind
  rw [hsum_single] at hexp; grind

/-! ## 5. Per-Block Suboptimality & Path-Descent Discharges (`<= std3`) -/

/-- Exact disjoint-block Pythagorean helper for `normSq (vecSub final β_g) ≤ D_cyc`. -/
public theorem normSq_final_sub_blockState_le (P : UnifiedProb)
    (βSeq : Fin (P.effNg + 1) → RVec P.p)
    (hLoc : ∀ (g : Fin P.effNg) (j : Fin P.p),
      ¬(P.g0 g ≤ j.val ∧ j.val < P.g1 g) → βSeq g.succ j = βSeq g.castSucc j)
    (g : Fin P.effNg) :
    let β0 := βSeq ⟨0, Nat.zero_lt_succ _⟩
    let βFinal := βSeq ⟨P.effNg, Nat.lt_succ_self _⟩
    normSq (vecSub βFinal (βSeq g.castSucc)) ≤ normSq (vecSub βFinal β0) := by
  intro β0 βFinal
  have hle : ∀ a b : Fin (P.effNg + 1), a.val ≤ b.val → P.gPtr a ≤ P.gPtr b :=
    fun _ _ hab => fin_mono_of_adj P.gPtr (fun t => Nat.le_of_lt (P.hgPtrMono t)) hab
  unfold normSq vecSub
  refine finSum_le fun j => ?_
  by_cases hlt : j.val < P.g0 g
  · -- Coordinate `j` belongs to a block `< g`, so `βSeq g.castSucc j = βFinal j`!
    have hPost : ∀ d : Nat, (hd : g.val + d ≤ P.effNg) →
        βSeq ⟨g.val + d, by omega⟩ j = βSeq g.castSucc j := by
      intro d hd
      induction d with
      | zero => rfl
      | succ d ih =>
        have hkLt : g.val + d < P.effNg := by omega
        have hnot : ¬(P.g0 ⟨g.val + d, hkLt⟩ ≤ j.val ∧ j.val < P.g1 ⟨g.val + d, hkLt⟩) := by
          intro h; unfold g0 at h hlt
          have h1 := hle g.castSucc (⟨g.val + d, hkLt⟩ : Fin P.effNg).castSucc (by simp)
          omega
        rw [show (⟨g.val + (d + 1), by omega⟩ : Fin (P.effNg + 1)) =
              (⟨g.val + d, hkLt⟩ : Fin P.effNg).succ from Fin.ext (by dsimp; omega),
          hLoc ⟨g.val + d, hkLt⟩ j hnot]
        exact ih (by omega)
    have hfin := hPost (P.effNg - g.val) (by omega)
    have heq : (⟨g.val + (P.effNg - g.val), by omega⟩ : Fin (P.effNg + 1)) =
        ⟨P.effNg, Nat.lt_succ_self _⟩ := Fin.ext (by dsimp; omega)
    rw [heq] at hfin
    have h0 : ratSq (βFinal j - βSeq g.castSucc j) = 0 := by
      dsimp only [βFinal]; rw [hfin]; unfold ratSq; grind
    rw [h0]; exact ratSq_nonneg _
  · -- Coordinate `j` belongs to a block `≥ g`, so `βSeq g.castSucc j = β0 j`!
    have hPre : ∀ k : Nat, (hk : k ≤ g.val) → βSeq ⟨k, by omega⟩ j = β0 j := by
      intro k hk
      induction k with
      | zero => rfl
      | succ k ih =>
        have hkLt : k < P.effNg := by omega
        have hnot : ¬(P.g0 ⟨k, hkLt⟩ ≤ j.val ∧ j.val < P.g1 ⟨k, hkLt⟩) := by
          intro h; unfold g0 at hlt; unfold g1 at h
          have h1 := hle (⟨k, hkLt⟩ : Fin P.effNg).succ g.castSucc (by simp; omega)
          omega
        rw [show (⟨k + 1, by omega⟩ : Fin (P.effNg + 1)) = (⟨k, hkLt⟩ : Fin P.effNg).succ from rfl,
          hLoc ⟨k, hkLt⟩ j hnot]
        exact ih (by omega)
    have hEq : βSeq g.castSucc j = β0 j := hPre g.val (Nat.le_refl _)
    rw [hEq]; exact Rat.le_refl

/-- **SGL Block Suboptimality Lower Bound (`<= std3`):**
Transforms `sgl_virtual_target_quadratic_excess` (or `sgl_zeroX_quadratic_excess`) on block `g`
into the canonical `hBlockOpt` summand via Young's inequality! -/
public theorem sgl_block_subgrad_lower (P : UnifiedProb) (g : Fin P.effNg)
    {ρMin L_corr Lg D_cyc ε_virt : Rat}
    (hρ : 0 < ρMin) (hρLe : ∀ j : Fin P.p, ρMin ≤ P.rho j)
    (hLip : P.CorrelationLipschitz L_corr) (_hLg0 : 0 ≤ Lg)
    {β_g β_next βFinal w : RVec P.p} {sw_g : Rat}
    (hOutG : ∀ j : Fin P.p, P.g0 g ≤ j.val → j.val < P.g1 g → β_next j = βFinal j)
    (hβgDist : normSq (vecSub βFinal β_g) ≤ D_cyc)
    {βstar : RVec P.p} {sStar : Fin P.effNg → Rat}
    (hQuad :
      (Lg / 2) * rangeSum (P.g0 g) (P.g1 g) (fun j => ratSq (βstar j - β_g j)) -
      rangeSum (P.g0 g) (P.g1 g) (fun j => P.corr β_g j * (βstar j - β_g j)) +
      P.blockPen g βstar (sStar g) -
      ((Lg / 2) * rangeSum (P.g0 g) (P.g1 g) (fun j => ratSq (w j - β_g j)) -
       rangeSum (P.g0 g) (P.g1 g) (fun j => P.corr β_g j * (w j - β_g j)) +
       P.blockPen g w sw_g) ≥
      (Lg / 2) * rangeSum (P.g0 g) (P.g1 g) (fun j => ratSq (βstar j - w j)) +
      rangeSum (P.g0 g) (P.g1 g) (fun j => (P.rho j / 2) * ratSq (βstar j - w j)) - ε_virt) :
    let Δ2 := normSq (vecSub βFinal w)
    let sz : Rat := ((P.g1 g - P.g0 g : Nat) : Rat)
    P.blockPen g βstar (sStar g) - P.blockPen g w sw_g -
      rangeSum (P.g0 g) (P.g1 g) (fun j => P.corr w j * (βstar j - w j)) ≥
      -(1 / (2 * ρMin)) *
        ((4 * sz * ratSq L_corr) * (D_cyc + 2 * Δ2) +
         (4 * ratSq Lg) * (P.blockNormSq g (vecSub β_next β_g) +
           2 * P.blockNormSq g (vecSub βFinal w))) - ε_virt := by
  intro Δ2 sz
  have hrearr : P.blockPen g βstar (sStar g) - P.blockPen g w sw_g -
      rangeSum (P.g0 g) (P.g1 g) (fun j => P.corr w j * (βstar j - w j)) ≥
      rangeSum (P.g0 g) (P.g1 g) (fun j =>
        (P.corr β_g j - P.corr w j - Lg * (w j - β_g j)) * (βstar j - w j) +
        (P.rho j / 2) * ratSq (βstar j - w j)) - ε_virt := by
    have hsplit :
        (Lg / 2) * rangeSum (P.g0 g) (P.g1 g) (fun j => ratSq (βstar j - β_g j)) -
        (Lg / 2) * rangeSum (P.g0 g) (P.g1 g) (fun j => ratSq (w j - β_g j)) -
        (Lg / 2) * rangeSum (P.g0 g) (P.g1 g) (fun j => ratSq (βstar j - w j)) =
        rangeSum (P.g0 g) (P.g1 g) (fun j => Lg * (w j - β_g j) * (βstar j - w j)) := by
      unfold rangeSum; simp only [← finSum_mul_left, ← finSum_sub]
      refine finSum_congr fun j => ?_
      by_cases hr : P.g0 g ≤ j.val ∧ j.val < P.g1 g
      · simp only [hr]; unfold ratSq; grind
      · simp only [hr, ↓reduceIte]; grind
    have hcomb : rangeSum (P.g0 g) (P.g1 g) (fun j =>
          (P.corr β_g j - P.corr w j - Lg * (w j - β_g j)) * (βstar j - w j) +
          (P.rho j / 2) * ratSq (βstar j - w j)) =
        rangeSum (P.g0 g) (P.g1 g) (fun j => P.corr β_g j * (βstar j - β_g j)) -
        rangeSum (P.g0 g) (P.g1 g) (fun j => P.corr β_g j * (w j - β_g j)) -
        rangeSum (P.g0 g) (P.g1 g) (fun j => P.corr w j * (βstar j - w j)) -
        rangeSum (P.g0 g) (P.g1 g) (fun j => Lg * (w j - β_g j) * (βstar j - w j)) +
        rangeSum (P.g0 g) (P.g1 g) (fun j => (P.rho j / 2) * ratSq (βstar j - w j)) := by
      unfold rangeSum; simp only [← finSum_add, ← finSum_sub]
      refine finSum_congr fun j => ?_
      by_cases hr : P.g0 g ≤ j.val ∧ j.val < P.g1 g
      · simp only [hr]; grind
      · simp only [hr, ↓reduceIte]; grind
    rw [hcomb, ← hsplit]; grind
  -- Young's inequality on each coordinate `j ∈ g`:
  have hyoung : rangeSum (P.g0 g) (P.g1 g) (fun j =>
        (P.corr β_g j - P.corr w j - Lg * (w j - β_g j)) * (βstar j - w j) +
        (P.rho j / 2) * ratSq (βstar j - w j)) ≥
      -(1 / (2 * ρMin)) * rangeSum (P.g0 g) (P.g1 g) (fun j =>
        ratSq (P.corr β_g j - P.corr w j - Lg * (w j - β_g j))) := by
    unfold rangeSum; rw [← finSum_mul_left]
    refine finSum_le fun j => ?_
    by_cases hr : P.g0 g ≤ j.val ∧ j.val < P.g1 g
    · simp only [hr, and_self, ↓reduceIte]
      let r := P.corr β_g j - P.corr w j - Lg * (w j - β_g j)
      let d := βstar j - w j
      have hρj : (ρMin / 2) * ratSq d ≤ (P.rho j / 2) * ratSq d :=
        Rat.mul_le_mul_of_nonneg_right
          (rat_div_le_div_of_nonneg_right (hρLe j) (by decide : (0 : Rat) < 2)) (ratSq_nonneg _)
      have hsq := rat_div_nonneg (ratSq_nonneg (r + ρMin * d)) (by grind : 0 < 2 * ρMin)
      have halg : ratSq (r + ρMin * d) / (2 * ρMin) =
          (1 / (2 * ρMin)) * ratSq r + r * d + (ρMin / 2) * ratSq d := by
        unfold ratSq; have : ρMin ≠ 0 := by grind
        grind
      dsimp only [r, d] at hρj halg ⊢; grind
    · simp only [hr, ↓reduceIte]; grind
  -- Bound `∑_{j ∈ g} r_j²`:
  have htri_bw : normSq (vecSub β_g w) ≤ 2 * D_cyc + 2 * Δ2 := by
    have h1 : normSq (vecSub β_g w) ≤ 2 * normSq (vecSub βFinal β_g) + 2 * Δ2 := by
      dsimp only [Δ2]; unfold normSq vecSub
      rw [← finSum_mul_left, ← finSum_mul_left, ← finSum_add]
      refine finSum_le fun k => ?_
      have hsq := rat_sq_add_le_two_mul (β_g k - βFinal k) (βFinal k - w k)
      have h2 : β_g k - βFinal k + (βFinal k - w k) = β_g k - w k := by grind
      have h3 : ratSq (β_g k - βFinal k) = ratSq (βFinal k - β_g k) := by unfold ratSq; grind
      rw [h2, h3] at hsq; exact hsq
    grind
  have hsum_r2 : rangeSum (P.g0 g) (P.g1 g) (fun j =>
        ratSq (P.corr β_g j - P.corr w j - Lg * (w j - β_g j))) ≤
      (4 * sz * ratSq L_corr) * (D_cyc + 2 * Δ2) +
      (4 * ratSq Lg) * (P.blockNormSq g (vecSub β_next β_g) +
        2 * P.blockNormSq g (vecSub βFinal w)) := by
    have hsplit_r : ∀ j : Fin P.p, P.g0 g ≤ j.val → j.val < P.g1 g →
        ratSq (P.corr β_g j - P.corr w j - Lg * (w j - β_g j)) ≤
          2 * (ratSq L_corr * (2 * D_cyc + 2 * Δ2)) +
          (4 * ratSq Lg) *
            (ratSq (β_next j - β_g j) + 2 * ratSq (βFinal j - w j)) := fun j h0 h1 => by
      have hsq := rat_sq_add_le_two_mul (P.corr β_g j - P.corr w j) (-(Lg * (w j - β_g j)))
      have hsub : P.corr β_g j - P.corr w j + -(Lg * (w j - β_g j)) =
          P.corr β_g j - P.corr w j - Lg * (w j - β_g j) := by grind
      rw [hsub, show ratSq (-(Lg * (w j - β_g j))) = ratSq Lg * ratSq (w j - β_g j) by
        unfold ratSq; grind] at hsq
      have hlip := Rat.le_trans (hLip β_g w j)
        (Rat.mul_le_mul_of_nonneg_left htri_bw (ratSq_nonneg L_corr))
      have hwb : ratSq (w j - β_g j) ≤
          2 * ratSq (β_next j - β_g j) + 2 * ratSq (βFinal j - w j) := by
        have h2 := rat_sq_add_le_two_mul (w j - βFinal j) (βFinal j - β_g j)
        have h3 : w j - βFinal j + (βFinal j - β_g j) = w j - β_g j := by grind
        have h4 : ratSq (w j - βFinal j) = ratSq (βFinal j - w j) := by unfold ratSq; grind
        rw [h3, h4] at h2
        have h5 : βFinal j = β_next j := (hOutG j h0 h1).symm
        grind
      have hlg_m := Rat.mul_le_mul_of_nonneg_left hwb (ratSq_nonneg Lg)
      have hnn := ratSq_nonneg (βFinal j - w j)
      have hlg_nn := ratSq_nonneg Lg
      have h2le4 := Rat.mul_nonneg hlg_nn hnn
      grind
    have hsum1 := rangeSum_le hsplit_r
    have hsumR : rangeSum (P.g0 g) (P.g1 g) (fun j =>
          2 * (ratSq L_corr * (2 * D_cyc + 2 * Δ2)) +
          (4 * ratSq Lg) * (ratSq (β_next j - β_g j) + 2 * ratSq (βFinal j - w j))) =
        sz * (2 * (ratSq L_corr * (2 * D_cyc + 2 * Δ2))) +
        (4 * ratSq Lg) * (P.blockNormSq g (vecSub β_next β_g) +
          2 * P.blockNormSq g (vecSub βFinal w)) := by
      rw [rangeSum_add, P.rangeSum_const_eq_size g]
      congr 1
      unfold blockNormSq vecSub rangeSum
      simp only [← finSum_mul_left, ← finSum_add]
      refine finSum_congr fun j => ?_
      by_cases hr : P.g0 g ≤ j.val ∧ j.val < P.g1 g
      · simp only [hr]; grind
      · simp only [hr, ↓reduceIte]; grind
    rw [hsumR] at hsum1
    have hΔnn : 0 ≤ Δ2 := normSq_nonneg _
    have hszL_nn : 0 ≤ 4 * sz * ratSq L_corr :=
      Rat.mul_nonneg (Rat.mul_nonneg (by decide) Rat.natCast_nonneg) (ratSq_nonneg L_corr)
    have hmono := Rat.mul_le_mul_of_nonneg_left (by grind : D_cyc + Δ2 ≤ D_cyc + 2 * Δ2) hszL_nn
    grind
  have hinv_nn : 0 ≤ 1 / (2 * ρMin) := rat_div_nonneg (by decide) (by grind)
  have hmul := Rat.mul_le_mul_of_nonneg_left hsum_r2 hinv_nn
  grind

/-- **Elitist / BWEN Block Suboptimality Lower Bound (`<= std3`):**
For a `.bwen` or `.elitist` block `g` updated coordinate-by-coordinate along duplicate-free
steps covering `[g0, g1)`, yields the canonical `hBlockOpt` summand! -/
public theorem elitist_block_subgrad_lower (P : UnifiedProb) (g : Fin P.effNg)
    (hkind : P.gKind g = .bwen ∨ P.gKind g = .elitist ∨ P.gWeight g = 0)
    {ρMin L_corr M_w D_cyc : Rat}
    (hρ : 0 < ρMin) (hρLe : ∀ j : Fin P.p, ρMin ≤ P.rho j)
    (hLip : P.CorrelationLipschitz L_corr) (hMw : P.elitistEffWeight g ≤ M_w)
    {βFinal w : RVec P.p} {sw_g : Rat}
    (hat : Fin P.p → RVec P.p)
    (hHatDist : ∀ j : Fin P.p, P.g0 g ≤ j.val → j.val < P.g1 g →
      normSq (vecSub βFinal (hat j)) ≤ ratSq (βFinal j - w j) + D_cyc)
    (hCoordSub : ∀ (j : Fin P.p) (z : Rat), P.g0 g ≤ j.val → j.val < P.g1 g →
      loSat (P.lo j) z ∧ hiSat (P.hi j) z →
      P.penCoord j z - P.penCoord j (w j) +
        P.elitistEffWeight g * P.blockL1 g (hat j) * (z.abs - (w j).abs) ≥
      P.corr (hat j) j * (z - w j) + (P.rho j / 2) * ratSq (z - w j))
    {βstar : RVec P.p} {sStar : Fin P.effNg → Rat} (hstar : P.BoxFeas βstar) :
    let Δ2 := normSq (vecSub βFinal w)
    let sz : Rat := ((P.g1 g - P.g0 g : Nat) : Rat)
    P.blockPen g βstar (sStar g) - P.blockPen g w sw_g -
      rangeSum (P.g0 g) (P.g1 g) (fun j => P.corr w j * (βstar j - w j)) ≥
      -(1 / (2 * ρMin)) *
        ((4 * sz * (ratSq L_corr + (P.p : Rat) * ratSq M_w)) * (D_cyc + 2 * Δ2)) := by
  intro Δ2 sz
  have hgwNN := P.elitistEffWeight_nonneg g
  have hpen_ge : P.blockPen g βstar (sStar g) - P.blockPen g w sw_g ≥
      rangeSum (P.g0 g) (P.g1 g) (fun j =>
        P.penCoord j (βstar j) - P.penCoord j (w j) +
        P.elitistEffWeight g * P.blockL1 g w * ((βstar j).abs - (w j).abs)) := by
    have hsplit : rangeSum (P.g0 g) (P.g1 g) (fun j =>
          P.penCoord j (βstar j) - P.penCoord j (w j) +
          P.elitistEffWeight g * P.blockL1 g w * ((βstar j).abs - (w j).abs)) =
        (rangeSum (P.g0 g) (P.g1 g) (fun j => P.penCoord j (βstar j)) -
         rangeSum (P.g0 g) (P.g1 g) (fun j => P.penCoord j (w j))) +
        P.elitistEffWeight g * P.blockL1 g w * (P.blockL1 g βstar - P.blockL1 g w) := by
      unfold blockL1 rangeSum
      simp only [← finSum_mul_left, ← finSum_add, ← finSum_sub]
      refine finSum_congr fun j => ?_
      by_cases hr : P.g0 g ≤ j.val ∧ j.val < P.g1 g <;> simp only [hr, ↓reduceIte] <;> grind
    rw [hsplit]
    rcases hkind with hkb | hke | hgw0
    · have hgwz : P.elitistEffWeight g = 0 := by unfold elitistEffWeight; simp [hkb]
      unfold blockPen; rw [hkb, hgwz]; grind
    · have hgwE : P.elitistEffWeight g = P.gWeight g := by unfold elitistEffWeight; simp [hke]
      unfold blockPen; rw [hke, hgwE]
      have hsq := Rat.mul_nonneg (rat_div_nonneg (P.hgWeight g) (by decide : (0 : Rat) < 2))
        (ratSq_nonneg (P.blockL1 g βstar - P.blockL1 g w))
      have halg : (P.gWeight g / 2) * ratSq (P.blockL1 g βstar) -
          (P.gWeight g / 2) * ratSq (P.blockL1 g w) =
          (P.gWeight g / 2) * ratSq (P.blockL1 g βstar - P.blockL1 g w) +
          P.gWeight g * P.blockL1 g w * (P.blockL1 g βstar - P.blockL1 g w) := by
        unfold ratSq; grind
      change (rangeSum _ _ _ + (P.gWeight g / 2) * ratSq (P.blockL1 g βstar)) -
        (rangeSum _ _ _ + (P.gWeight g / 2) * ratSq (P.blockL1 g w)) ≥ _
      grind
    · have hgwz : P.elitistEffWeight g = 0 := by
        unfold elitistEffWeight
        split
        · rfl
        · exact hgw0
      unfold blockPen; rw [hgwz]; cases P.gKind g <;> simp only [hgw0] <;> grind
  -- Coordinatewise Young's inequality:
  have hcoord : ∀ j : Fin P.p, P.g0 g ≤ j.val → j.val < P.g1 g →
      P.penCoord j (βstar j) - P.penCoord j (w j) +
        P.elitistEffWeight g * P.blockL1 g w * ((βstar j).abs - (w j).abs) -
        P.corr w j * (βstar j - w j) ≥
      -(1 / (2 * ρMin)) * (4 * (ratSq L_corr + (P.p : Rat) * ratSq M_w) * (D_cyc + 2 * Δ2)) := by
    intro j hj0 hj1
    have hsub := hCoordSub j (βstar j) hj0 hj1 (hstar j)
    let r1 := (P.corr (hat j) j - P.corr w j).abs
    let r2 := P.elitistEffWeight g * (P.blockL1 g (hat j) - P.blockL1 g w).abs
    let r := r1 + r2
    let d := (βstar j - w j).abs
    have hlin : (P.corr (hat j) j - P.corr w j) * (βstar j - w j) -
        P.elitistEffWeight g * (P.blockL1 g (hat j) - P.blockL1 g w) *
          ((βstar j).abs - (w j).abs) ≥ -(r * d) := by
      have h1 : -(r1 * d) ≤ (P.corr (hat j) j - P.corr w j) * (βstar j - w j) := by
        have ha := rat_neg_le_abs ((P.corr (hat j) j - P.corr w j) * (βstar j - w j))
        rw [rat_abs_mul] at ha; dsimp only [r1, d]; grind
      have h2 : P.elitistEffWeight g * (P.blockL1 g (hat j) - P.blockL1 g w) *
          ((βstar j).abs - (w j).abs) ≤ r2 * d := by
        have ha := rat_le_abs (P.elitistEffWeight g * (P.blockL1 g (hat j) - P.blockL1 g w) *
          ((βstar j).abs - (w j).abs))
        rw [rat_abs_mul, rat_abs_mul, rat_abs_eq (P.elitistEffWeight g), ite_eq_left hgwNN] at ha
        have hb := Rat.mul_le_mul_of_nonneg_left (rat_abs_sub_abs_le (βstar j) (w j))
          (Rat.mul_nonneg hgwNN (rat_abs_nonneg (P.blockL1 g (hat j) - P.blockL1 g w)))
        dsimp only [r2, d]; grind
      dsimp only [r]; grind
    have hyoung : -(1 / (2 * ρMin)) * ratSq r ≤ -(r * d) + (ρMin / 2) * ratSq d := by
      have hsq := rat_div_nonneg (ratSq_nonneg (r - ρMin * d)) (by grind : 0 < 2 * ρMin)
      have halg : ratSq (r - ρMin * d) / (2 * ρMin) =
          (1 / (2 * ρMin)) * ratSq r - r * d + (ρMin / 2) * ratSq d := by
        unfold ratSq; have : ρMin ≠ 0 := by grind
        grind
      grind
    have hρj : (ρMin / 2) * ratSq d ≤ (P.rho j / 2) * ratSq (βstar j - w j) := by
      rw [rat_abs_sq]
      exact Rat.mul_le_mul_of_nonneg_right
        (rat_div_le_div_of_nonneg_right (hρLe j) (by decide : (0 : Rat) < 2)) (ratSq_nonneg _)
    -- Bound `normSq (vecSub (hat j) w) ≤ 4 * Δ2 + 2 * D_cyc`:
    have hhw : normSq (vecSub (hat j) w) ≤ 2 * (D_cyc + 2 * Δ2) := by
      have htri : normSq (vecSub (hat j) w) ≤ 2 * normSq (vecSub βFinal (hat j)) + 2 * Δ2 := by
        dsimp only [Δ2]; unfold normSq vecSub
        rw [← finSum_mul_left, ← finSum_mul_left, ← finSum_add]
        refine finSum_le fun k => ?_
        have hsq := rat_sq_add_le_two_mul (hat j k - βFinal k) (βFinal k - w k)
        have h2 : hat j k - βFinal k + (βFinal k - w k) = hat j k - w k := by grind
        have h3 : ratSq (hat j k - βFinal k) = ratSq (βFinal k - hat j k) := by unfold ratSq; grind
        rw [h2, h3] at hsq; exact hsq
      have hsingle : ratSq (βFinal j - w j) ≤ Δ2 :=
        finSum_le_of_nonneg_single (fun k => ratSq_nonneg (βFinal k - w k)) j
      have hhd := hHatDist j hj0 hj1; grind
    have hr1Sq : ratSq r1 ≤ ratSq L_corr * (2 * (D_cyc + 2 * Δ2)) := by
      dsimp only [r1]; rw [rat_abs_sq]
      exact Rat.le_trans (hLip (hat j) w j)
        (Rat.mul_le_mul_of_nonneg_left hhw (ratSq_nonneg L_corr))
    have hr2Sq : ratSq r2 ≤ (P.p : Rat) * ratSq M_w * (2 * (D_cyc + 2 * Δ2)) := by
      have hL1diff : (P.blockL1 g (hat j) - P.blockL1 g w).abs ≤
          finSum (fun k : Fin P.p => (hat j k - w k).abs) := by
        have h1 : P.blockL1 g (hat j) - P.blockL1 g w =
            rangeSum (P.g0 g) (P.g1 g) (fun k => (hat j k).abs - (w k).abs) := by
          unfold blockL1 rangeSum; rw [← finSum_sub]
          exact finSum_congr fun k => by split <;> grind
        rw [h1]; unfold rangeSum
        refine Rat.le_trans (finSum_abs_le_l1 _) (finSum_le fun k => ?_)
        by_cases hr : P.g0 g ≤ k.val ∧ k.val < P.g1 g
        · simp only [hr, and_self, ↓reduceIte]; exact rat_abs_sub_abs_le (hat j k) (w k)
        · simp only [hr, ↓reduceIte]; exact Rat.le_trans (by decide) (rat_abs_nonneg _)
      have hL1Sq : ratSq (P.blockL1 g (hat j) - P.blockL1 g w) ≤
          (P.p : Rat) * normSq (vecSub (hat j) w) := by
        have h1 := rat_sq_le_sq_of_abs_le (a := P.blockL1 g (hat j) - P.blockL1 g w)
          (b := finSum (fun k : Fin P.p => (hat j k - w k).abs))
          (by rw [rat_abs_eq (finSum _),
                ite_eq_left (finSum_nonneg fun k => rat_abs_nonneg _)]; exact hL1diff)
        have h2 := finSum_sq_le_n_mul_sum_sq (fun k : Fin P.p => (hat j k - w k).abs)
        have h3 : normSq (fun k : Fin P.p => (hat j k - w k).abs) =
            normSq (vecSub (hat j) w) :=
          finSum_congr fun k => rat_abs_sq _
        rw [h3] at h2; exact Rat.le_trans h1 h2
      have hgwSq : ratSq (P.elitistEffWeight g) ≤ ratSq M_w := by
        refine rat_sq_le_sq_of_abs_le ?_
        have hMw0 : 0 ≤ M_w := Rat.le_trans hgwNN hMw
        rw [rat_abs_eq, rat_abs_eq, ite_eq_left hgwNN, ite_eq_left hMw0]; exact hMw
      have hEq : ratSq r2 = ratSq (P.elitistEffWeight g) *
          ratSq (P.blockL1 g (hat j) - P.blockL1 g w) := by
        dsimp only [r2]; rw [show ratSq (P.elitistEffWeight g * _) =
          ratSq (P.elitistEffWeight g) * ratSq ((P.blockL1 g (hat j) - P.blockL1 g w).abs) by
          unfold ratSq; grind, rat_abs_sq]
      rw [hEq]
      have h1 := Rat.mul_le_mul_of_nonneg_right hgwSq
        (ratSq_nonneg (P.blockL1 g (hat j) - P.blockL1 g w))
      have h2 := Rat.mul_le_mul_of_nonneg_left
        (Rat.le_trans hL1Sq (Rat.mul_le_mul_of_nonneg_left hhw Rat.natCast_nonneg))
        (ratSq_nonneg M_w)
      grind
    have hrSq : ratSq r ≤ 4 * (ratSq L_corr + (P.p : Rat) * ratSq M_w) * (D_cyc + 2 * Δ2) := by
      have h1 := rat_sq_add_le_two_mul r1 r2; dsimp only [r]; grind
    have hmul := Rat.mul_le_mul_of_nonneg_left hrSq
      (rat_div_nonneg (by decide : (0 : Rat) ≤ 1) (by grind : 0 < 2 * ρMin))
    grind
  have hsum := rangeSum_le hcoord
  rw [P.rangeSum_const_eq_size g] at hsum
  have hL : rangeSum (P.g0 g) (P.g1 g) (fun j =>
        P.penCoord j (βstar j) - P.penCoord j (w j) +
        P.elitistEffWeight g * P.blockL1 g w * ((βstar j).abs - (w j).abs) -
        P.corr w j * (βstar j - w j)) =
      rangeSum (P.g0 g) (P.g1 g) (fun j =>
        P.penCoord j (βstar j) - P.penCoord j (w j) +
        P.elitistEffWeight g * P.blockL1 g w * ((βstar j).abs - (w j).abs)) -
      rangeSum (P.g0 g) (P.g1 g) (fun j => P.corr w j * (βstar j - w j)) := by
    unfold rangeSum; rw [← finSum_sub]
    refine finSum_congr fun j => ?_
    by_cases hr : P.g0 g ≤ j.val ∧ j.val < P.g1 g <;> simp only [hr, ↓reduceIte] <;> grind
  rw [hL] at hsum
  dsimp only [sz] at hsum ⊢; grind

end UnifiedProb

/-! ## 6. Static A Priori Regime (`Tier2BlockRegime`) & Computable Iteration Bound -/

/-- Exact a priori Tier-2 block-cycle contraction ratio `c` and factor `q = c / (1 + c)`. -/
@[expose] public def tier2CycleRatioC (C_blk ρMin : Rat) : Rat :=
  (2 * C_blk) / ratSq ρMin

@[expose] public def tier2CycleFactorQ (C_blk ρMin : Rat) : Rat :=
  let c := tier2CycleRatioC C_blk ρMin
  c / (1 + c)

/-- Static a priori strong-convexity, magnitude, and no-overflow regime for arbitrary Tier-2
`UnifiedProb` (`BWEN` + `ELITIST` + `GROUP_SGL`, finite box OR unconstrained!). -/
public structure Tier2BlockRegime (P : UnifiedProb) where
  M_X : Rat
  M_y : Rat
  M_β : Rat
  M_lam : Rat
  M_ρ : Rat
  M_w : Rat
  wMin : Rat
  ρMin : Rat
  L_corr : Rat
  L_max : Rat
  hMX : 0 ≤ M_X
  hMy : 0 ≤ M_y
  hMβ : 0 ≤ M_β
  hMlam : 0 ≤ M_lam
  hMρ : 0 ≤ M_ρ
  hMw : 0 ≤ M_w
  hwMinPos : 0 < wMin
  hρMinPos : 0 < ρMin
  hLmaxPos : 0 < L_max
  hX : ∀ i j, (P.X i j).abs ≤ M_X
  hy : ∀ i, (P.y i).abs ≤ M_y
  hlam : ∀ j, P.lamPos j ≤ M_lam ∧ P.lamNeg j ≤ M_lam
  hrhoHi : ∀ j, P.rho j ≤ M_ρ
  hrhoLo : ∀ j, ρMin ≤ P.rho j
  hgwHi : ∀ g, P.gWeight g ≤ M_w
  hgwLo : ∀ g, P.gKind g = .groupSgl → 0 < P.gWeight g → wMin ≤ P.gWeight g
  hLip : P.CorrelationLipschitz L_corr
  hLmaxGe : 64 * (P.n : Rat) * (P.p : Rat) * ratSq M_X + 66 * (P.p : Rat) ≤ L_max
  /-- A priori no-overflow envelope (`> 150` bits below `ivMaxFinP > 2^1023`). -/
  hNoOverflow :
    M_X ≤ pow2Z 100 ∧ M_y ≤ pow2Z 100 ∧ M_β ≤ pow2Z 100 ∧
    M_lam ≤ pow2Z 100 ∧ M_ρ ≤ pow2Z 100 ∧ M_w ≤ pow2Z 100 ∧
    pow2Z (-50) ≤ ρMin ∧ pow2Z (-50) ≤ wMin ∧
    L_max ≤ pow2Z 300 ∧
    (2 * (P.n : Rat) * (P.n : Rat) * u64 * ratSq M_X + 2 * (P.n : Rat) * eta64 ≤ ρMin / 2)

namespace Tier2BlockRegime

variable {P : UnifiedProb} (R : Tier2BlockRegime P)

@[expose] public def M_r : Rat := R.M_y + (P.p : Rat) * R.M_X * R.M_β

@[expose] public def c_max : Rat := (P.n : Rat) * ratSq R.M_X + R.M_ρ + R.M_w

@[expose] public def M_g : Rat :=
  (P.n : Rat) * ratSq R.M_X * R.M_β + (P.n : Rat) * R.M_X * R.M_r

@[expose] public def M_z : Rat :=
  R.L_max * R.M_β + (P.n : Rat) * R.M_X * R.M_r

@[expose] public def G_1 : Rat :=
  (P.n : Rat) * R.M_X * R.M_r + R.M_lam + R.M_ρ * R.M_β + R.M_w * ((P.p : Rat) * R.M_β + 1)

@[expose] public def δ_r0 : Rat := 2 * (P.p : Rat) * u64 * R.M_r + 2 * (P.p : Rat) * eta64

@[expose] public def δ_rMax : Rat := 12 * (P.p : Rat) * u64 * R.M_r + 6 * (P.p : Rat) * eta64

@[expose] public def M_rHat : Rat := R.M_r + R.δ_rMax

@[expose] public def δ_col : Rat :=
  2 * (P.n : Rat) * (P.n : Rat) * u64 * ratSq R.M_X + 2 * (P.n : Rat) * eta64

@[expose] public def δ_dot : Rat :=
  2 * (P.n : Rat) * (P.n : Rat) * u64 * R.M_X * R.M_rHat + 2 * (P.n : Rat) * eta64

@[expose] public def δ_drift : Rat := (P.n : Rat) * R.M_X * R.δ_rMax

@[expose] public def δ_diag : Rat :=
  (1 + u64) * R.δ_col * R.M_β + u64 * (P.n : Rat) * ratSq R.M_X * R.M_β + eta64

@[expose] public def δ_c : Rat :=
  (1 + u64) * (R.δ_dot + R.δ_drift + R.δ_diag) + u64 * R.M_g

@[expose] public def δ_a_elit : Rat :=
  (1 + u64) * ((1 + u64) * R.δ_col + u64 * R.c_max) + u64 * (R.c_max + R.δ_col)

/-- Drift bound for `s_g` across at most `p` coordinates in `bwen_vsolv_update_group_elitist`. -/
@[expose] public def δ_sg : Rat :=
  16 * (P.p : Rat) * (P.p : Rat) * u64 * R.M_β + 8 * (P.p : Rat) * eta64

@[expose] public def δ_lam_elit : Rat :=
  (1 + u64) * (R.M_w * R.δ_sg + u64 * R.M_w * ((P.p : Rat) * R.M_β + R.δ_sg) + eta64) +
  u64 * (R.M_lam + R.M_w * (P.p : Rat) * R.M_β)

/-- Per-coordinate rounding accuracy of `bwen_vsolv_update_group_elitist` (and singleton SGL). -/
@[expose] public def ε_elit : Rat :=
  ((2 + u64) * u64 * (R.M_g + R.δ_c) + R.δ_c + R.δ_lam_elit + u64 * (R.M_lam + R.M_w)) /
    (R.ρMin / 2) +
  (R.M_g * R.δ_a_elit) / ((R.ρMin / 2) * R.ρMin) + eta64

@[expose] public def δ_z : Rat :=
  (1 + u64) * (R.δ_dot + R.δ_drift + u64 * R.L_max * R.M_β + eta64) + u64 * R.M_z

/-- Upper bound on exact SGL group radius `T0 = p * (M_z / ρMin + M_β) + 1`. -/
@[expose] public def T0_sgl : Rat :=
  (P.p : Rat) * (R.M_z / R.ρMin + R.M_β) + 1

/-- Relative evaluation error of `bwen_vsolv_sgl_bisect_t` for `t ≥ 2^-400`. -/
@[expose] public def γ_sgl_rel : Rat :=
  (4 * (P.p : Rat) * (R.δ_z + 16 * u64 * (R.M_z + R.δ_z) + pow2Z 400 * (8 * eta64))) / R.wMin +
  16 * (P.p : Rat) * u64

/-- Per-coordinate accuracy of `bwen_vsolv_update_group_sgl` (both closed-form & 52-step bisect). -/
@[expose] public def ε_sgl : Rat :=
  R.ε_elit +
  (R.M_z / R.wMin) *
    ((6 * u64 * R.T0_sgl + 4 * eta64) + (R.T0_sgl / pow2Nat 100) +
     (R.T0_sgl + R.M_w / R.ρMin) * R.γ_sgl_rel) +
  R.T0_sgl * R.γ_sgl_rel +
  (R.δ_z + 16 * u64 * (R.M_z + R.δ_z)) / R.ρMin +
  pow2Z (-330)

/-- Unified per-coordinate accuracy across all 3 Tier-2 block kinds. -/
@[expose] public def ε_blk : Rat := R.ε_sgl

/-- Exact rational virtual-target bisection slack across all `effNg ≤ p` blocks (`k = 100`). -/
@[expose] public def E_virt : Rat :=
  (P.p : Rat) * (2 * R.M_w * (R.T0_sgl / pow2Nat 100))

@[expose] public def Δ2_bd : Rat := (P.p : Rat) * ratSq R.ε_blk

@[expose] public def E_step_blk : Rat :=
  ((R.L_max + R.M_ρ + (P.p : Rat) * R.M_w) / 2) * ratSq R.ε_blk + R.G_1 * R.ε_blk

@[expose] public def E_path : Rat :=
  (P.p : Rat) * ((4 / R.ρMin) * R.E_step_blk + 2 * ratSq R.ε_blk) + (4 / R.ρMin) * R.E_virt

@[expose] public def E_w : Rat :=
  ((P.p : Rat) * ((P.n : Rat) * (P.p : Rat) * ratSq R.M_X + R.M_ρ + (P.p : Rat) * R.M_w) / 2) *
    ratSq R.ε_blk +
  (P.p : Rat) * R.G_1 * R.ε_blk

@[expose] public def C_glob : Rat :=
  4 * (P.p : Rat) * (ratSq R.L_corr + (P.p : Rat) * ratSq R.M_w)

@[expose] public def C_loc : Rat := 4 * ratSq R.L_max

@[expose] public def C_blk : Rat := R.C_glob + R.C_loc

@[expose] public def q_blk : Rat := tier2CycleFactorQ R.C_blk R.ρMin

@[expose] public def E_cyc : Rat :=
  (R.E_w + R.E_virt + (R.C_blk / (2 * R.ρMin)) * (R.E_path + 2 * R.Δ2_bd)) /
    (1 + tier2CycleRatioC R.C_blk R.ρMin)

/-- Computable a priori Tier-2 block-CD iteration bound `K(tol) : Nat` (`<= std3`). -/
@[expose] public def codeIterBound (H0 tol : Rat) : Nat :=
  let c := tier2CycleRatioC R.C_blk R.ρMin
  let margin := tol - R.E_cyc / (1 - R.q_blk)
  if margin ≤ 0 || H0 ≤ margin then 0
  else max 1 (ratCeilNat (c * (H0 / margin)))

public theorem M_r_nonneg : 0 ≤ R.M_r := by
  unfold M_r
  have := Rat.mul_nonneg (Rat.mul_nonneg (Rat.natCast_nonneg (a := P.p)) R.hMX) R.hMβ
  have := R.hMy; grind

public theorem c_max_nonneg : 0 ≤ R.c_max := by
  unfold c_max
  have := Rat.mul_nonneg (Rat.natCast_nonneg (a := P.n)) (ratSq_nonneg R.M_X)
  have := R.hMρ; have := R.hMw; grind

public theorem M_g_nonneg : 0 ≤ R.M_g := by
  unfold M_g
  have := Rat.mul_nonneg (Rat.mul_nonneg (Rat.natCast_nonneg (a := P.n)) (ratSq_nonneg R.M_X)) R.hMβ
  have := Rat.mul_nonneg (Rat.mul_nonneg (Rat.natCast_nonneg (a := P.n)) R.hMX) R.M_r_nonneg
  grind

public theorem M_z_nonneg : 0 ≤ R.M_z := by
  unfold M_z
  have := Rat.mul_nonneg (Rat.le_of_lt R.hLmaxPos) R.hMβ
  have := Rat.mul_nonneg (Rat.mul_nonneg (Rat.natCast_nonneg (a := P.n)) R.hMX) R.M_r_nonneg
  grind

public theorem G_1_nonneg : 0 ≤ R.G_1 := by
  unfold G_1
  have h1 := Rat.mul_nonneg (Rat.mul_nonneg (Rat.natCast_nonneg (a := P.n)) R.hMX) R.M_r_nonneg
  have h2 := Rat.mul_nonneg R.hMρ R.hMβ
  have h3a : 0 ≤ (P.p : Rat) * R.M_β + 1 := by
    have := Rat.mul_nonneg (Rat.natCast_nonneg (a := P.p)) R.hMβ; grind
  have h3 := Rat.mul_nonneg R.hMw h3a
  have := R.hMlam; grind

public theorem C_blk_nonneg : 0 ≤ R.C_blk := by
  unfold C_blk C_glob C_loc
  have hinner : 0 ≤ ratSq R.L_corr + (P.p : Rat) * ratSq R.M_w := by
    have := ratSq_nonneg R.L_corr
    have := Rat.mul_nonneg (Rat.natCast_nonneg (a := P.p)) (ratSq_nonneg R.M_w); grind
  have h1 := Rat.mul_nonneg
    (Rat.mul_nonneg (by decide : (0 : Rat) ≤ 4) (Rat.natCast_nonneg (a := P.p))) hinner
  have h2 := Rat.mul_nonneg (by decide : (0 : Rat) ≤ 4) (ratSq_nonneg R.L_max)
  grind

public theorem q_blk_bounds : 0 ≤ R.q_blk ∧ R.q_blk < 1 := by
  unfold q_blk tier2CycleFactorQ tier2CycleRatioC
  have hcNN : 0 ≤ (2 * R.C_blk) / ratSq R.ρMin :=
    rat_div_nonneg (by have := R.C_blk_nonneg; grind) (rat_mul_pos R.hρMinPos R.hρMinPos)
  have h1c : 0 < 1 + (2 * R.C_blk) / ratSq R.ρMin := by grind
  refine ⟨rat_div_nonneg hcNN h1c, ?_⟩
  let c := (2 * R.C_blk) / ratSq R.ρMin
  have hdiv := rat_div_le_div_of_nonneg_right (show c ≤ 1 + c by grind) h1c
  have hne : c / (1 + c) ≠ 1 := fun h => by have := congrArg (· * (1 + c)) h; grind
  have h1 : (1 + c) / (1 + c) = 1 := by grind
  rw [h1] at hdiv; grind

public theorem δ_r0_nonneg : 0 ≤ R.δ_r0 := by
  unfold δ_r0
  have h1 := Rat.mul_nonneg (Rat.mul_nonneg (Rat.mul_nonneg (by decide : (0 : Rat) ≤ 2)
    (Rat.natCast_nonneg (a := P.p))) (Rat.le_of_lt u64_pos)) R.M_r_nonneg
  have h2 := Rat.mul_nonneg (Rat.mul_nonneg (by decide : (0 : Rat) ≤ 2)
    (Rat.natCast_nonneg (a := P.p))) (Rat.le_of_lt eta64_pos)
  grind

public theorem δ_rMax_nonneg : 0 ≤ R.δ_rMax := by
  unfold δ_rMax
  have h1 := Rat.mul_nonneg (Rat.mul_nonneg (Rat.mul_nonneg (by decide : (0 : Rat) ≤ 12)
    (Rat.natCast_nonneg (a := P.p))) (Rat.le_of_lt u64_pos)) R.M_r_nonneg
  have h2 := Rat.mul_nonneg (Rat.mul_nonneg (by decide : (0 : Rat) ≤ 6)
    (Rat.natCast_nonneg (a := P.p))) (Rat.le_of_lt eta64_pos)
  grind

public theorem M_rHat_nonneg : 0 ≤ R.M_rHat := by
  unfold M_rHat; have := R.M_r_nonneg; have := R.δ_rMax_nonneg; grind

public theorem δ_col_nonneg : 0 ≤ R.δ_col := by
  unfold δ_col
  have h1 := Rat.mul_nonneg (Rat.mul_nonneg (Rat.mul_nonneg (Rat.mul_nonneg
    (by decide : (0 : Rat) ≤ 2) (Rat.natCast_nonneg (a := P.n)))
    (Rat.natCast_nonneg (a := P.n))) (Rat.le_of_lt u64_pos)) (ratSq_nonneg R.M_X)
  have h2 := Rat.mul_nonneg (Rat.mul_nonneg (by decide : (0 : Rat) ≤ 2)
    (Rat.natCast_nonneg (a := P.n))) (Rat.le_of_lt eta64_pos)
  grind

public theorem δ_dot_nonneg : 0 ≤ R.δ_dot := by
  unfold δ_dot
  have h1 := Rat.mul_nonneg (Rat.mul_nonneg (Rat.mul_nonneg (Rat.mul_nonneg (Rat.mul_nonneg
    (by decide : (0 : Rat) ≤ 2) (Rat.natCast_nonneg (a := P.n)))
    (Rat.natCast_nonneg (a := P.n))) (Rat.le_of_lt u64_pos)) R.hMX) R.M_rHat_nonneg
  have h2 := Rat.mul_nonneg (Rat.mul_nonneg (by decide : (0 : Rat) ≤ 2)
    (Rat.natCast_nonneg (a := P.n))) (Rat.le_of_lt eta64_pos)
  grind

public theorem δ_drift_nonneg : 0 ≤ R.δ_drift :=
  Rat.mul_nonneg (Rat.mul_nonneg (Rat.natCast_nonneg (a := P.n)) R.hMX) R.δ_rMax_nonneg

public theorem δ_diag_nonneg : 0 ≤ R.δ_diag := by
  unfold δ_diag
  have h1 := Rat.mul_nonneg (Rat.mul_nonneg (by have := u64_pos; grind : 0 ≤ 1 + u64)
    R.δ_col_nonneg) R.hMβ
  have h2 := Rat.mul_nonneg (Rat.mul_nonneg (Rat.mul_nonneg (Rat.le_of_lt u64_pos)
    (Rat.natCast_nonneg (a := P.n))) (ratSq_nonneg R.M_X)) R.hMβ
  have := eta64_pos; grind

public theorem δ_c_nonneg : 0 ≤ R.δ_c := by
  unfold δ_c
  have ha : 0 ≤ R.δ_dot + R.δ_drift + R.δ_diag := by
    have := R.δ_dot_nonneg; have := R.δ_drift_nonneg; have := R.δ_diag_nonneg; grind
  have h1 := Rat.mul_nonneg (by have := u64_pos; grind : 0 ≤ 1 + u64) ha
  have h2 := Rat.mul_nonneg (Rat.le_of_lt u64_pos) R.M_g_nonneg
  grind

public theorem δ_a_elit_nonneg : 0 ≤ R.δ_a_elit := by
  unfold δ_a_elit
  have h1u : 0 ≤ 1 + u64 := by have := u64_pos; grind
  have ha : 0 ≤ (1 + u64) * R.δ_col + u64 * R.c_max := by
    have := Rat.mul_nonneg h1u R.δ_col_nonneg
    have := Rat.mul_nonneg (Rat.le_of_lt u64_pos) R.c_max_nonneg; grind
  have hb : 0 ≤ R.c_max + R.δ_col := by
    have := R.c_max_nonneg; have := R.δ_col_nonneg; grind
  have h1 := Rat.mul_nonneg h1u ha
  have h2 := Rat.mul_nonneg (Rat.le_of_lt u64_pos) hb
  grind

public theorem δ_sg_nonneg : 0 ≤ R.δ_sg := by
  unfold δ_sg
  have h1 := Rat.mul_nonneg (Rat.mul_nonneg (Rat.mul_nonneg (Rat.mul_nonneg
    (by decide : (0 : Rat) ≤ 16) (Rat.natCast_nonneg (a := P.p)))
    (Rat.natCast_nonneg (a := P.p))) (Rat.le_of_lt u64_pos)) R.hMβ
  have h2 := Rat.mul_nonneg (Rat.mul_nonneg (by decide : (0 : Rat) ≤ 8)
    (Rat.natCast_nonneg (a := P.p))) (Rat.le_of_lt eta64_pos)
  grind

public theorem δ_lam_elit_nonneg : 0 ≤ R.δ_lam_elit := by
  unfold δ_lam_elit
  have h1u : 0 ≤ 1 + u64 := by have := u64_pos; grind
  have ha0 : 0 ≤ (P.p : Rat) * R.M_β + R.δ_sg := by
    have := Rat.mul_nonneg (Rat.natCast_nonneg (a := P.p)) R.hMβ
    have := R.δ_sg_nonneg; grind
  have ha : 0 ≤ R.M_w * R.δ_sg + u64 * R.M_w * ((P.p : Rat) * R.M_β + R.δ_sg) + eta64 := by
    have := Rat.mul_nonneg R.hMw R.δ_sg_nonneg
    have := Rat.mul_nonneg (Rat.mul_nonneg (Rat.le_of_lt u64_pos) R.hMw) ha0
    have := eta64_pos; grind
  have hb : 0 ≤ R.M_lam + R.M_w * (P.p : Rat) * R.M_β := by
    have := R.hMlam
    have := Rat.mul_nonneg (Rat.mul_nonneg R.hMw (Rat.natCast_nonneg (a := P.p))) R.hMβ; grind
  have h1 := Rat.mul_nonneg h1u ha
  have h2 := Rat.mul_nonneg (Rat.le_of_lt u64_pos) hb
  grind

public theorem ε_elit_nonneg : 0 ≤ R.ε_elit := by
  unfold ε_elit
  have hρ2 : 0 < R.ρMin / 2 := rat_div_pos R.hρMinPos (by decide)
  have hmgc : 0 ≤ R.M_g + R.δ_c := by have := R.M_g_nonneg; have := R.δ_c_nonneg; grind
  have hlw : 0 ≤ R.M_lam + R.M_w := by have := R.hMlam; have := R.hMw; grind
  have hnum1 : 0 ≤ (2 + u64) * u64 * (R.M_g + R.δ_c) + R.δ_c + R.δ_lam_elit +
      u64 * (R.M_lam + R.M_w) := by
    have := Rat.mul_nonneg (Rat.mul_nonneg (by have := u64_pos; grind : 0 ≤ 2 + u64)
      (Rat.le_of_lt u64_pos)) hmgc
    have := R.δ_c_nonneg; have := R.δ_lam_elit_nonneg
    have := Rat.mul_nonneg (Rat.le_of_lt u64_pos) hlw
    grind
  have h1 := rat_div_nonneg hnum1 hρ2
  have h2 := rat_div_nonneg (Rat.mul_nonneg R.M_g_nonneg R.δ_a_elit_nonneg)
    (rat_mul_pos hρ2 R.hρMinPos)
  have := eta64_pos; grind

public theorem δ_z_nonneg : 0 ≤ R.δ_z := by
  unfold δ_z
  have h1u : 0 ≤ 1 + u64 := by have := u64_pos; grind
  have ha : 0 ≤ R.δ_dot + R.δ_drift + u64 * R.L_max * R.M_β + eta64 := by
    have := R.δ_dot_nonneg; have := R.δ_drift_nonneg
    have := Rat.mul_nonneg (Rat.mul_nonneg (Rat.le_of_lt u64_pos) (Rat.le_of_lt R.hLmaxPos)) R.hMβ
    have := eta64_pos; grind
  have h1 := Rat.mul_nonneg h1u ha
  have h2 := Rat.mul_nonneg (Rat.le_of_lt u64_pos) R.M_z_nonneg
  grind

public theorem T0_sgl_pos : 0 < R.T0_sgl := by
  unfold T0_sgl
  have ha : 0 ≤ R.M_z / R.ρMin + R.M_β := by
    have := rat_div_nonneg R.M_z_nonneg R.hρMinPos; have := R.hMβ; grind
  have h1 := Rat.mul_nonneg (Rat.natCast_nonneg (a := P.p)) ha
  grind

public theorem γ_sgl_rel_nonneg : 0 ≤ R.γ_sgl_rel := by
  unfold γ_sgl_rel
  have hinner : 0 ≤ R.δ_z + 16 * u64 * (R.M_z + R.δ_z) + pow2Z 400 * (8 * eta64) := by
    have := R.δ_z_nonneg
    have := Rat.mul_nonneg (Rat.mul_nonneg (by decide : (0 : Rat) ≤ 16) (Rat.le_of_lt u64_pos))
      (by have := R.M_z_nonneg; grind : 0 ≤ R.M_z + R.δ_z)
    have := Rat.mul_nonneg (Rat.le_of_lt (pow2Z_pos 400))
      (by have := eta64_pos; grind : 0 ≤ 8 * eta64)
    grind
  have h1 := rat_div_nonneg (Rat.mul_nonneg
    (Rat.mul_nonneg (by decide : (0 : Rat) ≤ 4) (Rat.natCast_nonneg (a := P.p))) hinner) R.hwMinPos
  have h2 := Rat.mul_nonneg (Rat.mul_nonneg (by decide : (0 : Rat) ≤ 16)
    (Rat.natCast_nonneg (a := P.p))) (Rat.le_of_lt u64_pos)
  grind

public theorem ε_sgl_nonneg : 0 ≤ R.ε_sgl := by
  unfold ε_sgl
  have h1 := R.ε_elit_nonneg
  have h2b : 0 ≤ R.T0_sgl + R.M_w / R.ρMin := by
    have := R.T0_sgl_pos; have := rat_div_nonneg R.hMw R.hρMinPos; grind
  have h2a : 0 ≤ (6 * u64 * R.T0_sgl + 4 * eta64) + R.T0_sgl / pow2Nat 100 +
      (R.T0_sgl + R.M_w / R.ρMin) * R.γ_sgl_rel := by
    have := Rat.mul_nonneg (Rat.mul_nonneg (by decide : (0 : Rat) ≤ 6) (Rat.le_of_lt u64_pos))
      (Rat.le_of_lt R.T0_sgl_pos)
    have := eta64_pos
    have := rat_div_nonneg (Rat.le_of_lt R.T0_sgl_pos) (pow2Nat_pos 100)
    have := Rat.mul_nonneg h2b R.γ_sgl_rel_nonneg
    grind
  have h2 := Rat.mul_nonneg (rat_div_nonneg R.M_z_nonneg R.hwMinPos) h2a
  have h3 := Rat.mul_nonneg (Rat.le_of_lt R.T0_sgl_pos) R.γ_sgl_rel_nonneg
  have h4a : 0 ≤ R.δ_z + 16 * u64 * (R.M_z + R.δ_z) := by
    have := R.δ_z_nonneg
    have := Rat.mul_nonneg (Rat.mul_nonneg (by decide : (0 : Rat) ≤ 16) (Rat.le_of_lt u64_pos))
      (by have := R.M_z_nonneg; grind : 0 ≤ R.M_z + R.δ_z)
    grind
  have h4 := rat_div_nonneg h4a R.hρMinPos
  have := pow2Z_pos (-330); grind

public theorem ε_blk_nonneg : 0 ≤ R.ε_blk := R.ε_sgl_nonneg

public theorem E_virt_nonneg : 0 ≤ R.E_virt := by
  unfold E_virt
  exact Rat.mul_nonneg (Rat.natCast_nonneg (a := P.p)) (Rat.mul_nonneg
    (Rat.mul_nonneg (by decide : (0 : Rat) ≤ 2) R.hMw)
    (rat_div_nonneg (Rat.le_of_lt R.T0_sgl_pos) (pow2Nat_pos 100)))

public theorem Δ2_bd_nonneg : 0 ≤ R.Δ2_bd :=
  Rat.mul_nonneg (Rat.natCast_nonneg (a := P.p)) (ratSq_nonneg R.ε_blk)

public theorem E_step_blk_nonneg : 0 ≤ R.E_step_blk := by
  unfold E_step_blk
  have hnum : 0 ≤ R.L_max + R.M_ρ + (P.p : Rat) * R.M_w := by
    have := R.hLmaxPos; have := R.hMρ
    have := Rat.mul_nonneg (Rat.natCast_nonneg (a := P.p)) R.hMw; grind
  have h1 := Rat.mul_nonneg (rat_div_nonneg hnum (by decide : (0 : Rat) < 2)) (ratSq_nonneg R.ε_blk)
  have h2 := Rat.mul_nonneg R.G_1_nonneg R.ε_blk_nonneg
  grind

public theorem E_path_nonneg : 0 ≤ R.E_path := by
  unfold E_path
  have hinner : 0 ≤ 4 / R.ρMin * R.E_step_blk + 2 * ratSq R.ε_blk := by
    have := Rat.mul_nonneg (rat_div_nonneg (by decide : (0 : Rat) ≤ 4) R.hρMinPos)
      R.E_step_blk_nonneg
    have := Rat.mul_nonneg (by decide : (0 : Rat) ≤ 2) (ratSq_nonneg R.ε_blk); grind
  have h1 := Rat.mul_nonneg (Rat.natCast_nonneg (a := P.p)) hinner
  have h2 := Rat.mul_nonneg (rat_div_nonneg (by decide : (0 : Rat) ≤ 4) R.hρMinPos) R.E_virt_nonneg
  grind

public theorem E_w_nonneg : 0 ≤ R.E_w := by
  unfold E_w
  have hinner : 0 ≤ (P.n : Rat) * (P.p : Rat) * ratSq R.M_X + R.M_ρ + (P.p : Rat) * R.M_w := by
    have := Rat.mul_nonneg (Rat.mul_nonneg (Rat.natCast_nonneg (a := P.n))
      (Rat.natCast_nonneg (a := P.p))) (ratSq_nonneg R.M_X)
    have := R.hMρ
    have := Rat.mul_nonneg (Rat.natCast_nonneg (a := P.p)) R.hMw; grind
  have h1 := Rat.mul_nonneg
    (rat_div_nonneg (Rat.mul_nonneg (Rat.natCast_nonneg (a := P.p)) hinner)
      (by decide : (0 : Rat) < 2))
    (ratSq_nonneg R.ε_blk)
  have h2 := Rat.mul_nonneg (Rat.mul_nonneg (Rat.natCast_nonneg (a := P.p)) R.G_1_nonneg)
    R.ε_blk_nonneg
  grind

public theorem E_cyc_nonneg : 0 ≤ R.E_cyc := by
  unfold E_cyc tier2CycleRatioC
  have hcNN : 0 ≤ (2 * R.C_blk) / ratSq R.ρMin :=
    rat_div_nonneg (by have := R.C_blk_nonneg; grind) (rat_mul_pos R.hρMinPos R.hρMinPos)
  have hnum : 0 ≤ R.E_w + R.E_virt + (R.C_blk / (2 * R.ρMin)) * (R.E_path + 2 * R.Δ2_bd) := by
    have h2ρ : 0 < 2 * R.ρMin := by have := R.hρMinPos; grind
    have hp2 : 0 ≤ R.E_path + 2 * R.Δ2_bd := by
      have := R.E_path_nonneg; have := R.Δ2_bd_nonneg; grind
    have h1 := Rat.mul_nonneg (rat_div_nonneg R.C_blk_nonneg h2ρ) hp2
    have := R.E_w_nonneg; have := R.E_virt_nonneg; grind
  exact rat_div_nonneg hnum (by grind)

/-- Direct hitting-time consequence of `R.codeIterBound H0 tol` for `contractive_floor_step`. -/
public theorem codeIterBound_hit {H0 tol : Rat} {K : Nat}
    (hH0nn : 0 ≤ H0)
    (hFloor : R.E_cyc / (1 - R.q_blk) < tol)
    (hK : R.codeIterBound H0 tol ≤ K) :
    ratPow R.q_blk K * H0 + R.E_cyc / (1 - R.q_blk) ≤ tol := by
  let c := tier2CycleRatioC R.C_blk R.ρMin
  have hcNN : 0 ≤ c := rat_div_nonneg (by have := R.C_blk_nonneg; grind)
    (rat_mul_pos R.hρMinPos R.hρMinPos)
  have h1cPos : 0 < 1 + c := by grind
  have ⟨hq0, hq1⟩ := R.q_blk_bounds
  have hMarginPos : 0 < tol - R.E_cyc / (1 - R.q_blk) := by grind
  by_cases hSmall : H0 ≤ tol - R.E_cyc / (1 - R.q_blk)
  · have hqLe1 := ratPow_le_one hq0 (Rat.le_of_lt hq1) K
    have h2 := Rat.mul_le_mul_of_nonneg_right hqLe1 hH0nn; grind
  · have hK' : (if (tol - R.E_cyc / (1 - R.q_blk) ≤ 0 || H0 ≤ tol - R.E_cyc / (1 - R.q_blk))
        then 0 else max 1 (ratCeilNat (c * (H0 / (tol - R.E_cyc / (1 - R.q_blk)))))) ≤ K := hK
    have hnot1 : ¬(tol - R.E_cyc / (1 - R.q_blk) ≤ 0) := by grind
    simp only [hnot1, hSmall, decide_false, Bool.or_false, Bool.false_eq_true, ↓reduceIte] at hK'
    by_cases hc0 : c = 0
    · have hqZ : R.q_blk = 0 := by
        change c / (1 + c) = 0; rw [hc0]; grind
      cases K with
      | zero => omega
      | succ k =>
        rw [ratPow_succ, hqZ]
        have : (0 : Rat) * ratPow 0 k * H0 = 0 := by grind
        grind
    · have hcPos : 0 < c := by grind
      have hqPos : 0 < R.q_blk := rat_div_pos hcPos h1cPos
      have hBern := ratPow_le_inv_bernoulli hqPos hq1 K
      have h1q_q : (1 - R.q_blk) / R.q_blk = 1 / c := by
        change (1 - c / (1 + c)) / (c / (1 + c)) = 1 / c
        have : 1 + c ≠ 0 := by grind
        have : c ≠ 0 := by grind
        grind
      rw [h1q_q] at hBern
      have hK_ge : c * (H0 / (tol - R.E_cyc / (1 - R.q_blk))) ≤ (K : Rat) :=
        Rat.le_trans (rat_le_ratCeilNat _)
          (Rat.natCast_le_natCast.mpr (Nat.le_trans (Nat.le_max_right _ _) hK'))
      have hdenGe : H0 / (tol - R.E_cyc / (1 - R.q_blk)) ≤ 1 + (K : Rat) * (1 / c) := by
        have h1 := rat_div_le_div_of_nonneg_right hK_ge hcPos
        have heq1 : c * (H0 / (tol - R.E_cyc / (1 - R.q_blk))) / c =
            H0 / (tol - R.E_cyc / (1 - R.q_blk)) := by
          have : c ≠ 0 := by grind
          grind
        have heq2 : (K : Rat) / c = (K : Rat) * (1 / c) := by grind
        rw [heq1, heq2] at h1; grind
      have hinv := rat_one_div_le_one_div (rat_div_pos (by grind) hMarginPos) hdenGe
      have hinvEq : 1 / (H0 / (tol - R.E_cyc / (1 - R.q_blk))) =
          (tol - R.E_cyc / (1 - R.q_blk)) / H0 := by
        have : H0 ≠ 0 := by grind
        have : tol - R.E_cyc / (1 - R.q_blk) ≠ 0 := by grind
        grind
      rw [hinvEq] at hinv
      have hqK : ratPow R.q_blk K ≤ (tol - R.E_cyc / (1 - R.q_blk)) / H0 := Rat.le_trans hBern hinv
      have hmul := Rat.mul_le_mul_of_nonneg_right hqK hH0nn
      have hcancel : (tol - R.E_cyc / (1 - R.q_blk)) / H0 * H0 =
          tol - R.E_cyc / (1 - R.q_blk) := by
        have : H0 ≠ 0 := by grind
        grind
      rw [hcancel] at hmul; grind

end Tier2BlockRegime

/-! ## 7. Master Perturbed Disjoint-Block CD Geometric Contraction (`<= std3`) -/

namespace UnifiedProb

/-- **MAIN THEOREM — Perturbed Disjoint-Block CD Geometric Contraction (`<= std3`):**
For ANY `UnifiedProb` `P` with `0 < ρMin`, `∀ j, ρMin ≤ P.rho j`, disjoint block trajectory
`βSeq : Fin (P.effNg + 1) → RVec P.p`, `sSeq : Fin (P.effNg + 1) → (Fin P.effNg → Rat)` with
`βSeq 0 = β0`, `βSeq effNg = βFinal`, virtual target `(w, sw)`, and per-block:
- Suboptimality lower bound (`hBlockOpt`)
- Path descent bound (`hBlockDesc`)
- Objective transfer `P.unifiedObj βFinal sFinal - P.unifiedObj w sw ≤ E_w`,
establishes the **non-accumulating geometric contraction with constant floor**:
`P.unifiedObj βFinal sFinal - P.unifiedObj β* s* ≤
  q * (P.unifiedObj β0 s0 - P.unifiedObj β* s*) + E_cyc`! -/
public theorem perturbed_tier2_block_cycle_contraction (P : UnifiedProb)
    {ρMin C_glob C_loc E_w E_virt E_path : Rat}
    (hρ : 0 < ρMin) (hCglob : 0 ≤ C_glob) (hCloc : 0 ≤ C_loc)
    (βSeq : Fin (P.effNg + 1) → RVec P.p)
    (sSeq : Fin (P.effNg + 1) → (Fin P.effNg → Rat))
    (w : RVec P.p) (sw : Fin P.effNg → Rat)
    {βstar : RVec P.p} {sStar : Fin P.effNg → Rat}
    (_hstar : P.BoxFeas βstar) (_hsStar : P.NormBounds βstar sStar)
    (hLoc : ∀ (g : Fin P.effNg) (j : Fin P.p),
      ¬(P.g0 g ≤ j.val ∧ j.val < P.g1 g) → βSeq g.succ j = βSeq g.castSucc j)
    (hEw : P.unifiedObj (βSeq ⟨P.effNg, Nat.lt_succ_self _⟩)
        (sSeq ⟨P.effNg, Nat.lt_succ_self _⟩) - P.unifiedObj w sw ≤ E_w)
    (hBlockOpt :
      let βFinal := βSeq ⟨P.effNg, Nat.lt_succ_self _⟩
      let D_cyc := normSq (vecSub βFinal (βSeq ⟨0, Nat.zero_lt_succ _⟩))
      let Δ2 := normSq (vecSub βFinal w)
      finSum (fun g : Fin P.effNg =>
        P.blockPen g βstar (sStar g) - P.blockPen g w (sw g) -
          rangeSum (P.g0 g) (P.g1 g) (fun j => P.corr w j * (βstar j - w j))) ≥
        -(1 / (2 * ρMin)) *
          (C_glob * (D_cyc + 2 * Δ2) +
           C_loc * (finSum (fun g : Fin P.effNg =>
              P.blockNormSq g (vecSub (βSeq g.succ) (βSeq g.castSucc))) +
            2 * finSum (fun g : Fin P.effNg => P.blockNormSq g (vecSub βFinal w)))) -
          E_virt)
    (hBlockDesc :
      finSum (fun g : Fin P.effNg =>
        P.blockNormSq g (vecSub (βSeq g.succ) (βSeq g.castSucc))) ≤
      (4 / ρMin) *
        (P.unifiedObj (βSeq ⟨0, Nat.zero_lt_succ _⟩) (sSeq ⟨0, Nat.zero_lt_succ _⟩) -
         P.unifiedObj (βSeq ⟨P.effNg, Nat.lt_succ_self _⟩)
           (sSeq ⟨P.effNg, Nat.lt_succ_self _⟩)) + E_path) :
    let β0 := βSeq ⟨0, Nat.zero_lt_succ _⟩
    let s0 := sSeq ⟨0, Nat.zero_lt_succ _⟩
    let βFinal := βSeq ⟨P.effNg, Nat.lt_succ_self _⟩
    let sFinal := sSeq ⟨P.effNg, Nat.lt_succ_self _⟩
    let Δ2 := normSq (vecSub βFinal w)
    let C_blk := C_glob + C_loc
    let c := tier2CycleRatioC C_blk ρMin
    let q := tier2CycleFactorQ C_blk ρMin
    let E_cyc := (E_w + E_virt + (C_blk / (2 * ρMin)) * (E_path + 2 * Δ2)) / (1 + c)
    P.unifiedObj βFinal sFinal - P.unifiedObj βstar sStar ≤
      q * (P.unifiedObj β0 s0 - P.unifiedObj βstar sStar) + E_cyc := by
  intro β0 s0 βFinal sFinal Δ2 C_blk c q E_cyc
  -- Exact disjoint-block Pythagorean identity:
  -- `∑_g blockNormSq g (βSeq g.succ - βSeq g.castSucc) = normSq (βFinal - β0)`
  have hAgreeBefore : ∀ (g : Fin P.effNg) (j : Fin P.p), P.g0 g ≤ j.val → j.val < P.g1 g →
      βSeq g.castSucc j = β0 j ∧ βSeq g.succ j = βFinal j := by
    intro g j hj0 hj1
    have hle : ∀ a b : Fin (P.effNg + 1), a.val ≤ b.val → P.gPtr a ≤ P.gPtr b :=
      fun _ _ hab => fin_mono_of_adj P.gPtr (fun t => Nat.le_of_lt (P.hgPtrMono t)) hab
    have hPre : ∀ k : Nat, (hk : k ≤ g.val) → βSeq ⟨k, by omega⟩ j = β0 j := by
      intro k hk
      induction k with
      | zero => rfl
      | succ k ih =>
        have hkLt : k < P.effNg := by omega
        have hnot : ¬(P.g0 ⟨k, hkLt⟩ ≤ j.val ∧ j.val < P.g1 ⟨k, hkLt⟩) := by
          intro h; unfold g0 at hj0; unfold g1 at h
          have h1 := hle (⟨k, hkLt⟩ : Fin P.effNg).succ g.castSucc (by simp; omega)
          omega
        rw [show (⟨k + 1, by omega⟩ : Fin (P.effNg + 1)) = (⟨k, hkLt⟩ : Fin P.effNg).succ from rfl,
          hLoc ⟨k, hkLt⟩ j hnot]
        exact ih (by omega)
    have hPost : ∀ d : Nat, (hd : g.val + 1 + d ≤ P.effNg) →
        βSeq ⟨g.val + 1 + d, by omega⟩ j = βSeq g.succ j := by
      intro d hd
      induction d with
      | zero => rfl
      | succ d ih =>
        have hkLt : g.val + 1 + d < P.effNg := by omega
        have hnot : ¬(P.g0 ⟨g.val + 1 + d, hkLt⟩ ≤ j.val ∧ j.val < P.g1 ⟨g.val + 1 + d, hkLt⟩) := by
          intro h; unfold g1 at hj1; unfold g0 at h
          have h1 := hle g.succ (⟨g.val + 1 + d, hkLt⟩ : Fin P.effNg).castSucc (by simp)
          omega
        rw [show (⟨g.val + 1 + (d + 1), by omega⟩ : Fin (P.effNg + 1)) =
              (⟨g.val + 1 + d, hkLt⟩ : Fin P.effNg).succ from Fin.ext (by dsimp; omega),
          hLoc ⟨g.val + 1 + d, hkLt⟩ j hnot]
        exact ih (by omega)
    refine ⟨hPre g.val (Nat.le_refl _), ?_⟩
    have hlast := hPost (P.effNg - (g.val + 1)) (by omega)
    have heq : (⟨g.val + 1 + (P.effNg - (g.val + 1)), by omega⟩ : Fin (P.effNg + 1)) =
        ⟨P.effNg, Nat.lt_succ_self _⟩ := Fin.ext (by dsimp; omega)
    rw [heq] at hlast
    exact hlast.symm
  have hPyth : finSum (fun g : Fin P.effNg =>
        P.blockNormSq g (vecSub (βSeq g.succ) (βSeq g.castSucc))) =
      normSq (vecSub βFinal β0) := by
    have hcongr : finSum (fun g : Fin P.effNg =>
          P.blockNormSq g (vecSub (βSeq g.succ) (βSeq g.castSucc))) =
        finSum (fun g : Fin P.effNg =>
          rangeSum (P.gPtr g.castSucc) (P.gPtr g.succ) (fun j => ratSq (βFinal j - β0 j))) :=
      finSum_congr fun g => rangeSum_congr fun j hj0 hj1 => by
        have ⟨h1, h2⟩ := hAgreeBefore g j hj0 hj1
        unfold vecSub; rw [h1, h2]
    rw [hcongr, finSum_rangeSum_partition P.gPtr P.hgPtr0 P.hgPtrLast P.hgPtrMono]; rfl
  have hΔ2Part : finSum (fun g : Fin P.effNg => P.blockNormSq g (vecSub βFinal w)) = Δ2 := by
    change finSum (fun g : Fin P.effNg =>
      rangeSum (P.gPtr g.castSucc) (P.gPtr g.succ) (fun j => ratSq (vecSub βFinal w j))) = Δ2
    rw [finSum_rangeSum_partition P.gPtr P.hgPtr0 P.hgPtrLast P.hgPtrMono]; rfl
  have hexp := P.unifiedObj_sub_expansion βstar w sStar sw
  have hmat_nn : 0 ≤ (1 / 2) * normSq (vecSub (P.matVec βstar) (P.matVec w)) :=
    Rat.mul_nonneg (rat_div_nonneg (by decide) (by decide)) (normSq_nonneg _)
  dsimp only [β0, βFinal, Δ2] at hBlockOpt hBlockDesc hPyth hΔ2Part ⊢
  rw [hPyth, hΔ2Part] at hBlockOpt
  rw [hPyth] at hBlockDesc
  have hCblkNN : 0 ≤ C_blk := by dsimp only [C_blk]; grind
  have hvg : P.unifiedObj w sw - P.unifiedObj βstar sStar ≤
      (C_blk / (2 * ρMin)) * (normSq (vecSub βFinal β0) + 2 * Δ2) + E_virt := by
    have hcomb : (1 / (2 * ρMin)) *
        (C_glob * (normSq (vecSub βFinal β0) + 2 * Δ2) +
         C_loc * (normSq (vecSub βFinal β0) + 2 * Δ2)) =
        (C_blk / (2 * ρMin)) * (normSq (vecSub βFinal β0) + 2 * Δ2) := by
      dsimp only [C_blk]; have : ρMin ≠ 0 := by grind
      grind
    grind
  have hcoefNN : 0 ≤ C_blk / (2 * ρMin) := rat_div_nonneg hCblkNN (by grind)
  have hpathMul := Rat.mul_le_mul_of_nonneg_left
    (show normSq (vecSub βFinal β0) + 2 * Δ2 ≤
      (4 / ρMin) * (P.unifiedObj β0 s0 - P.unifiedObj βFinal sFinal) + (E_path + 2 * Δ2) by grind)
    hcoefNN
  have hce : (C_blk / (2 * ρMin)) * (4 / ρMin) = c := by
    dsimp only [c, tier2CycleRatioC]; unfold ratSq; have : ρMin ≠ 0 := by grind
    grind
  have hdist : (C_blk / (2 * ρMin)) *
      ((4 / ρMin) * (P.unifiedObj β0 s0 - P.unifiedObj βFinal sFinal) + (E_path + 2 * Δ2)) =
      c * ((P.unifiedObj β0 s0 - P.unifiedObj βstar sStar) -
           (P.unifiedObj βFinal sFinal - P.unifiedObj βstar sStar)) +
      (C_blk / (2 * ρMin)) * (E_path + 2 * Δ2) := by
    calc (C_blk / (2 * ρMin)) *
          ((4 / ρMin) * (P.unifiedObj β0 s0 - P.unifiedObj βFinal sFinal) + (E_path + 2 * Δ2))
        = ((C_blk / (2 * ρMin)) * (4 / ρMin)) *
            (P.unifiedObj β0 s0 - P.unifiedObj βFinal sFinal) +
            (C_blk / (2 * ρMin)) * (E_path + 2 * Δ2) := by grind
      _ = c * (P.unifiedObj β0 s0 - P.unifiedObj βFinal sFinal) +
            (C_blk / (2 * ρMin)) * (E_path + 2 * Δ2) := by rw [hce]
      _ = _ := by grind
  rw [hdist] at hpathMul
  have hcNN : 0 ≤ c := rat_div_nonneg (by grind) (rat_mul_pos hρ hρ)
  have h1c : 0 < 1 + c := by grind
  have hrearr : (1 + c) * (P.unifiedObj βFinal sFinal - P.unifiedObj βstar sStar) ≤
      c * (P.unifiedObj β0 s0 - P.unifiedObj βstar sStar) +
      (E_w + E_virt + (C_blk / (2 * ρMin)) * (E_path + 2 * Δ2)) := by grind
  have hdiv := rat_div_le_div_of_nonneg_right hrearr h1c
  have hne : 1 + c ≠ 0 := by grind
  have hl : (1 + c) * (P.unifiedObj βFinal sFinal - P.unifiedObj βstar sStar) / (1 + c) =
      P.unifiedObj βFinal sFinal - P.unifiedObj βstar sStar := by grind
  have hr : (c * (P.unifiedObj β0 s0 - P.unifiedObj βstar sStar) +
      (E_w + E_virt + (C_blk / (2 * ρMin)) * (E_path + 2 * Δ2))) / (1 + c) =
      q * (P.unifiedObj β0 s0 - P.unifiedObj βstar sStar) + E_cyc := by
    dsimp only [q, tier2CycleFactorQ, E_cyc]; grind
  rw [hl, hr] at hdiv; exact hdiv

end UnifiedProb

end

end LeanQbe.T.Examples.NumOpt.Spec
