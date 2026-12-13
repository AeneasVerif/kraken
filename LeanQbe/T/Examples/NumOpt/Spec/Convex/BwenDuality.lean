/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.NumOpt.Spec.RatKit
import Init.Grind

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
    have hmul : finSum (fun j => P.X i j * β j) * θ i =
        θ i * finSum (fun j => P.X i j * β j) := by grind
    rw [hmul, ← finSum_mul_left]
    exact finSum_congr fun j => by grind
  rw [h1, finSum_swap]
  refine finSum_congr fun j => ?_
  unfold dot
  rw [← finSum_mul_left]
  exact finSum_congr fun i => by grind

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
        · simp [hkj]; grind
    rw [hc, finSum_ite_eq]
  grind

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
      finSum_congr fun i => by rw [P.res_setCoord]; grind
    rw [hc, finSum_add, finSum_mul_left, finSum_mul_left]
    unfold normSq ratSq; grind
  have hpen : finSum (fun k => P.penCoord k (setCoord β j z k)) -
      finSum (fun k => P.penCoord k (β k)) = P.penCoord j z - P.penCoord j (β j) := by
    rw [← finSum_sub]
    have hc : finSum (fun k => P.penCoord k (setCoord β j z k) - P.penCoord k (β k)) =
        finSum (fun k => if k = j then P.penCoord j z - P.penCoord j (β j) else 0) :=
      finSum_congr fun k => by
        unfold setCoord
        by_cases hkj : k = j
        · subst hkj; simp
        · simp [hkj]; grind
    rw [hc, finSum_ite_eq]
  grind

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
  -- Let s ∈ [-ln, lp] be the exact ℓ₁ subgradient at the unconstrained minimizer u = soft(g)/d,
  -- and if t is clamped at lo (resp. hi), the unconstrained minimizer lies ≤ lo (resp. ≥ hi)
  -- so the normal-cone term `(d * t - g + s) * (z - t) ≥ 0` holds!
  let u := ratSoftAsym lp ln g / d
  -- Show `∃ s ∈ [-ln, lp]` matching `lp * pos(t) + ln * neg(t)` with `(d * t - g + s)*(z - t) ≥ 0`.
  have hsub : ∃ s : Rat, -ln ≤ s ∧ s ≤ lp ∧
      (∀ w : Rat, lp * ratPosPart w + ln * ratNegPart w ≥ s * w) ∧
      (lp * ratPosPart t + ln * ratNegPart t = s * t) ∧
      0 ≤ (d * t - g + s) * (z - t) := by
    have hlin : ∀ s : Rat, -ln ≤ s → s ≤ lp →
        ∀ w : Rat, lp * ratPosPart w + ln * ratNegPart w ≥ s * w := by
      intro s hs1 hs2 w
      unfold ratPosPart ratNegPart
      by_cases hw : 0 ≤ w
      · have hw' : w ≤ 0 → w = 0 := by grind
        by_cases hw0 : w ≤ 0
        · have : w = 0 := hw' hw0; subst this; grind
        · simp only [hw, hw0, ↓reduceIte]
          have hm := Rat.mul_le_mul_of_nonneg_right hs2 hw; grind
      · have hw' : w ≤ 0 := by grind
        simp only [hw, hw', ↓reduceIte]
        have hnw : 0 ≤ -w := by grind
        have hm := Rat.mul_le_mul_of_nonneg_right (by grind : -s ≤ ln) hnw; grind
    -- Pick s according to the sign of `t` (with `s = g - d*t` when `t = 0` and unclamped):
    have hu_eq : d * u = ratSoftAsym lp ln g := by dsimp only [u]; grind
    by_cases htpos : 0 < t
    · refine ⟨lp, by grind, Rat.le_refl, hlin lp (by grind) Rat.le_refl, ?_, ?_⟩
      · unfold ratPosPart ratNegPart
        have h1 : 0 ≤ t := by grind
        have h2 : ¬(t ≤ 0) := by grind
        simp [h1, h2]; grind
      · -- Since t > 0, check clamping cases for t = clamp lo hi u:
        have ht_def : t = ratClamp lo hi u := rfl
        unfold ratClamp at ht_def
        by_cases h1 : u < lo
        · -- Clamped at lo > 0, so z ≥ lo = t and u < t, hence d*t > d*u = soft(g) ≥ g - lp
          have hteq : t = lo := by simp [h1] at ht_def; exact ht_def
          have hdu : g - lp ≤ d * u := by
            rw [hu_eq]; unfold ratSoftAsym
            by_cases ha : lp < g
            · simp [ha]
            · by_cases hb : g < -ln
              · simp [ha, hb]; grind
              · simp [ha, hb]; grind
          have hdt : d * u < d * t := by
            have := rat_mul_pos hd (by grind : 0 < t - u); grind
          exact Rat.mul_nonneg (by grind) (by grind)
        · by_cases h2 : hi < u
          · -- Clamped at hi > 0, so z ≤ hi = t and u > hi = t > 0 => g > lp, d*u = g - lp
            have hteq : t = hi := by simp [h1, h2] at ht_def; exact ht_def
            have hu_pos : 0 < u := by grind
            have hdu_pos : 0 < d * u := rat_mul_pos hd hu_pos
            have hglp : lp < g := by
              rw [hu_eq] at hdu_pos; unfold ratSoftAsym at hdu_pos
              split at hdu_pos
              · assumption
              · split at hdu_pos <;> grind
            have hdu : d * u = g - lp := by rw [hu_eq]; unfold ratSoftAsym; simp [hglp]
            have hdt : d * t < d * u := by
              have := rat_mul_pos hd (by grind : 0 < u - t); grind
            have hneg1 : 0 ≤ -(d * t - g + lp) := by grind
            have hneg2 : 0 ≤ -(z - t) := by grind
            have hm := Rat.mul_nonneg hneg1 hneg2
            have heq : (-(d * t - g + lp)) * (-(z - t)) = (d * t - g + lp) * (z - t) := by grind
            rwa [heq] at hm
          · -- Unclamped: t = u > 0 => g > lp and d*t = g - lp
            have hteq : t = u := by simp [h1, h2] at ht_def; exact ht_def
            have hdu_pos : 0 < d * u := rat_mul_pos hd (by grind : 0 < u)
            have hglp : lp < g := by
              rw [hu_eq] at hdu_pos; unfold ratSoftAsym at hdu_pos
              split at hdu_pos
              · assumption
              · split at hdu_pos <;> grind
            have hdt : d * t = g - lp := by rw [hteq, hu_eq]; unfold ratSoftAsym; simp [hglp]
            have hz0 : d * t - g + lp = 0 := by grind
            rw [hz0]; grind
    · by_cases htneg : t < 0
      · refine ⟨-ln, Rat.le_refl, by grind, hlin (-ln) Rat.le_refl (by grind), ?_, ?_⟩
        · unfold ratPosPart ratNegPart
          have h1 : ¬(0 ≤ t) := by grind
          have h2 : t ≤ 0 := by grind
          simp [h1, h2]; grind
        · have ht_def : t = ratClamp lo hi u := rfl
          unfold ratClamp at ht_def
          by_cases h1 : u < lo
          · -- Clamped at lo = t < 0, so u < t < 0 => g < -ln, d*u = g + ln, z ≥ lo = t
            have hteq : t = lo := by simp [h1] at ht_def; exact ht_def
            have hdu_neg : d * u < 0 := by
              have := rat_mul_pos hd (by grind : 0 < -u); grind
            have hgln : g < -ln := by
              rw [hu_eq] at hdu_neg; unfold ratSoftAsym at hdu_neg
              split at hdu_neg
              · grind
              · split at hdu_neg <;> grind
            have hdu : d * u = g + ln := by
              rw [hu_eq]; unfold ratSoftAsym
              have hnot : ¬(lp < g) := by grind
              simp [hnot, hgln]
            have hdt : d * u < d * t := by
              have := rat_mul_pos hd (by grind : 0 < t - u); grind
            exact Rat.mul_nonneg (by grind) (by grind)
          · by_cases h2 : hi < u
            · -- Clamped at hi = t < 0, so z ≤ hi = t and u > t, d*t < d*u = soft(g) ≤ g + ln
              have hteq : t = hi := by simp [h1, h2] at ht_def; exact ht_def
              have hdu : d * u ≤ g + ln := by
                rw [hu_eq]; unfold ratSoftAsym
                by_cases ha : lp < g
                · simp [ha]; grind
                · by_cases hb : g < -ln
                  · simp [ha, hb]
                  · simp [ha, hb]; grind
              have hdt : d * t < d * u := by
                have := rat_mul_pos hd (by grind : 0 < u - t); grind
              have hm := Rat.mul_nonneg (by grind : 0 ≤ -(d * t - g + -ln))
                (by grind : 0 ≤ -(z - t))
              have heq : (-(d * t - g + -ln)) * (-(z - t)) = (d * t - g + -ln) * (z - t) := by grind
              rwa [heq] at hm
            · -- Unclamped: t = u < 0 => g < -ln and d*t = g + ln
              have hteq : t = u := by simp [h1, h2] at ht_def; exact ht_def
              have hdu_neg : d * u < 0 := by
                have := rat_mul_pos hd (by grind : 0 < -u); grind
              have hgln : g < -ln := by
                rw [hu_eq] at hdu_neg; unfold ratSoftAsym at hdu_neg
                split at hdu_neg
                · grind
                · split at hdu_neg <;> grind
              have hdt : d * t = g + ln := by
                rw [hteq, hu_eq]; unfold ratSoftAsym
                have hnot : ¬(lp < g) := by grind
                simp [hnot, hgln]
              have hz0 : d * t - g + -ln = 0 := by grind
              rw [hz0]; grind
      · -- Case t = 0
        have ht0 : t = 0 := by grind
        have hpen0 : lp * ratPosPart t + ln * ratNegPart t = 0 := by
          rw [ht0]; unfold ratPosPart ratNegPart; simp; grind
        have ht_def : t = ratClamp lo hi u := rfl
        unfold ratClamp at ht_def
        by_cases h1 : u < lo
        · -- Clamped at lo = t = 0 => u < 0 => g < -ln, z ≥ 0; pick s = -ln
          have hlo0 : lo = 0 := by simp [h1] at ht_def; grind
          have hdu_neg : d * u < 0 := by
            have := rat_mul_pos hd (by grind : 0 < -u); grind
          have hgln : g < -ln := by
            rw [hu_eq] at hdu_neg; unfold ratSoftAsym at hdu_neg
            split at hdu_neg
            · grind
            · split at hdu_neg <;> grind
          refine ⟨-ln, Rat.le_refl, by grind, hlin (-ln) Rat.le_refl (by grind),
            by rw [hpen0, ht0]; grind, ?_⟩
          rw [ht0]; exact Rat.mul_nonneg (by grind) (by grind)
        · by_cases h2 : hi < u
          · -- Clamped at hi = t = 0 => u > 0 => g > lp, z ≤ 0; pick s = lp
            have hhi0 : hi = 0 := by simp [h1, h2] at ht_def; grind
            have hdu_pos : 0 < d * u := rat_mul_pos hd (by grind : 0 < u)
            have hglp : lp < g := by
              rw [hu_eq] at hdu_pos; unfold ratSoftAsym at hdu_pos
              split at hdu_pos
              · assumption
              · split at hdu_pos <;> grind
            refine ⟨lp, by grind, Rat.le_refl, hlin lp (by grind) Rat.le_refl,
              by rw [hpen0, ht0]; grind, ?_⟩
            rw [ht0]
            have hm := Rat.mul_nonneg (by grind : 0 ≤ -(d * 0 - g + lp)) (by grind : 0 ≤ -(z - 0))
            have heq : (-(d * 0 - g + lp)) * (-(z - 0)) = (d * 0 - g + lp) * (z - 0) := by grind
            rwa [heq] at hm
          · -- Unclamped: u = t = 0 => -ln ≤ g ≤ lp; pick s = g!
            have hu0 : u = 0 := by simp [h1, h2] at ht_def; grind
            have hdu0 : ratSoftAsym lp ln g = 0 := by rw [← hu_eq, hu0]; grind
            have hg_bnd : -ln ≤ g ∧ g ≤ lp := by
              unfold ratSoftAsym at hdu0
              split at hdu0
              · grind
              · split at hdu0 <;> grind
            refine ⟨g, hg_bnd.1, hg_bnd.2, hlin g hg_bnd.1 hg_bnd.2, by rw [hpen0, ht0]; grind, ?_⟩
            rw [ht0]; have hz0 : d * 0 - g + g = 0 := by grind
            rw [hz0]; grind
  rcases hsub with ⟨s, _, _, hpen_ge, hpen_eq, hnc⟩
  have hz_pen := hpen_ge z
  have halg :
      ((d / 2) * ratSq z - g * z + s * z) - ((d / 2) * ratSq t - g * t + s * t) =
      (d / 2) * ratSq (z - t) + (d * t - g + s) * (z - t) := by
    unfold ratSq; grind
  grind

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
  have hdiff : P.obj (setCoord β j z) - P.obj (setCoord β j t) =
      ((P.curv j / 2) * ratSq z - g * z + P.lamPos j * ratPosPart z + P.lamNeg j * ratNegPart z) -
      ((P.curv j / 2) * ratSq t - g * t + P.lamPos j * ratPosPart t +
        P.lamNeg j * ratNegPart t) := by
    unfold curv penCoord ratSq at h1 h2
    unfold curv ratSq
    dsimp only [g, t] at h1 h2 ⊢; grind
  rw [hdiff]
  exact scalar_clamped_soft_excess (P.curv_pos j) (P.hlam j) (P.hbox j) hz

public theorem coordTarget_is_coord_min (β : RVec n) (j : Fin n) {z : Rat}
    (hz : P.lo j ≤ z ∧ z ≤ P.hi j) :
    P.obj (setCoord β j (P.coordTarget β j)) ≤ P.obj (setCoord β j z) := by
  have hex := P.coord_quadratic_excess β j hz
  have hnn : 0 ≤ (P.curv j / 2) * ratSq (z - P.coordTarget β j) :=
    Rat.mul_nonneg (rat_div_nonneg (Rat.le_of_lt (P.curv_pos j)) (by decide)) (ratSq_nonneg _)
  grind

public theorem coordGain_ge_half_quad {β : RVec n} (hβ : P.BoxFeas β) (j : Fin n) :
    P.coordGain β j ≥ (P.curv j / 2) * ratSq (P.coordTarget β j - β j) := by
  have hset : setCoord β j (β j) = β := by
    funext i; unfold setCoord; split <;> simp_all
  have hex := P.coord_quadratic_excess β j (hβ j)
  rw [hset] at hex
  have hsq : ratSq (β j - P.coordTarget β j) = ratSq (P.coordTarget β j - β j) := by
    unfold ratSq; grind
  unfold coordGain; rw [← hsq]; exact hex

public theorem coordGain_nonneg {β : RVec n} (hβ : P.BoxFeas β) (j : Fin n) :
    0 ≤ P.coordGain β j := by
  have h := P.coordGain_ge_half_quad hβ j
  have hnn : 0 ≤ (P.curv j / 2) * ratSq (P.coordTarget β j - β j) :=
    Rat.mul_nonneg (rat_div_nonneg (Rat.le_of_lt (P.curv_pos j)) (by decide)) (ratSq_nonneg _)
  grind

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
      Rat.mul_nonneg (rat_div_nonneg (Rat.le_of_lt hrho) (by decide)) (ratSq_nonneg _)
    unfold penCoord at hex ⊢; grind
  · have hrho0 : P.rho j = 0 := by have := P.hrho j; grind
    simp only [hrho, ↓reduceIte]
    have hval : ∀ w : Rat, v * w - P.penCoord j w =
        if 0 ≤ w then (v - P.lamPos j) * w else (v + P.lamNeg j) * w := by
      intro w; unfold penCoord ratPosPart ratNegPart
      rw [hrho0]
      by_cases hw : 0 ≤ w
      · by_cases hw0 : w ≤ 0
        · have : w = 0 := by grind
          subst this; simp [ratSq]; grind
        · simp [hw, hw0]; grind
      · have hw' : w ≤ 0 := by grind
        simp [hw, hw']; grind
    have hpiece : ∀ a b w : Rat, a ≤ w → w ≤ b →
        (∀ x, a ≤ x → x ≤ b → (0 ≤ x ∨ x ≤ 0)) →
        (0 ≤ a ∨ b ≤ 0) →
        v * w - P.penCoord j w ≤
          if (v * a - P.penCoord j a) ≤ (v * b - P.penCoord j b)
          then (v * b - P.penCoord j b) else (v * a - P.penCoord j a) := by
      intro a b w haw hwb _ hside
      rcases hside with ha0 | hb0
      · have hw0 : 0 ≤ w := by grind
        have hb0' : 0 ≤ b := by grind
        rw [hval a, hval b, hval w]
        simp only [ha0, hw0, hb0', ↓reduceIte]
        by_cases hslope : 0 ≤ v - P.lamPos j
        · have hm := Rat.mul_le_mul_of_nonneg_left hwb hslope
          split <;> grind
        · have hm := Rat.mul_le_mul_of_nonneg_left haw (by grind : 0 ≤ -(v - P.lamPos j))
          split <;> grind
      · have hw0 : w ≤ 0 := by grind
        have ha0' : a ≤ 0 := by grind
        have hlin : ∀ x : Rat, x ≤ 0 → v * x - P.penCoord j x = (v + P.lamNeg j) * x := by
          intro x hx; rw [hval x]
          by_cases hx0 : 0 ≤ x
          · have : x = 0 := by grind
            subst this; simp
          · simp [hx0]
        rw [hlin a ha0', hlin b hb0, hlin w hw0]
        by_cases hslope : 0 ≤ v + P.lamNeg j
        · have hm := Rat.mul_le_mul_of_nonneg_left hwb hslope
          split <;> grind
        · have hm := Rat.mul_le_mul_of_nonneg_left haw (by grind : 0 ≤ -(v + P.lamNeg j))
          split <;> grind
    by_cases h0in : P.lo j ≤ 0 ∧ 0 ≤ P.hi j
    · simp only [h0in]
      have hpen0 : v * 0 - P.penCoord j 0 = 0 := by
        unfold penCoord ratPosPart ratNegPart ratSq; rw [hrho0]; simp; grind
      have hmax3_0 : ∀ a b x : Rat,
          (x ≤ (if 0 ≤ b then b else 0)) →
          x ≤ (let m1 := if a ≤ b then b else a; if m1 ≤ 0 then 0 else m1) := by
        intro a b x hx
        by_cases h0b : 0 ≤ b <;> by_cases hab : a ≤ b <;>
          simp only [h0b, hab, ↓reduceIte] at hx ⊢ <;>
          first | exact hx | (split <;> grind)
      have hmax3_lo : ∀ a b x : Rat,
          (x ≤ (if a ≤ 0 then 0 else a)) →
          x ≤ (let m1 := if a ≤ b then b else a; if m1 ≤ 0 then 0 else m1) := by
        intro a b x hx
        by_cases ha0 : a ≤ 0 <;> by_cases hab : a ≤ b <;>
          simp only [ha0, hab, ↓reduceIte] at hx ⊢ <;>
          first | exact hx | (split <;> grind)
      by_cases hw : 0 ≤ z
      · have hp := hpiece 0 (P.hi j) z hw hz.2 (fun _ _ _ => Rat.le_total) (Or.inl Rat.le_refl)
        rw [hpen0] at hp
        have h1 := hmax3_0 (v * P.lo j - P.penCoord j (P.lo j))
          (v * P.hi j - P.penCoord j (P.hi j)) (v * z - P.penCoord j z) hp
        dsimp only at h1 ⊢; grind
      · have hp := hpiece (P.lo j) 0 z hz.1 (by grind) (fun _ _ _ => Rat.le_total)
          (Or.inr Rat.le_refl)
        rw [hpen0] at hp
        have h1 := hmax3_lo (v * P.lo j - P.penCoord j (P.lo j))
          (v * P.hi j - P.penCoord j (P.hi j)) (v * z - P.penCoord j z) hp
        dsimp only at h1 ⊢; grind
    · simp only [h0in, ↓reduceIte]
      have hside : 0 ≤ P.lo j ∨ P.hi j ≤ 0 := by
        have := P.hbox j; grind
      have hp := hpiece (P.lo j) (P.hi j) z hz.1 hz.2 (fun _ _ _ => Rat.le_total) hside
      grind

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
      exact finSum_congr fun i => by grind
    have hns : normSq (vecSub (P.res β) θ) = normSq (P.res β) - 2 * dot (P.res β) θ + normSq θ := by
      unfold normSq dot vecSub ratSq
      have h1 : finSum (fun i => (P.res β i - θ i) * (P.res β i - θ i)) =
          finSum (fun i => P.res β i * P.res β i + ((-2) * (P.res β i * θ i) + θ i * θ i)) :=
        finSum_congr fun i => by grind
      rw [h1, finSum_add, finSum_add, finSum_mul_left]; grind
    rw [hns, hdot]; grind
  rw [P.dot_matVec β θ] at hsq
  have hsum : finSum (fun j => P.penCoord j (β j)) + finSum (fun j => P.conjCoord j (P.xtVec θ j)) -
      finSum (fun j => β j * P.xtVec θ j) =
      finSum (fun j => P.penCoord j (β j) + P.conjCoord j (P.xtVec θ j) - β j * P.xtVec θ j) := by
    rw [← finSum_add, ← finSum_sub]
  grind

/-- **Unified Weak Fenchel Duality (`<= std3`):**
For EVERY box-feasible `β` and EVERY dual vector `θ : RVec m`, `D(θ) ≤ P(β)`. -/
public theorem bwen_weak_duality {β : RVec n} (hβ : P.BoxFeas β) (θ : RVec m) :
    P.dualObj θ ≤ P.obj β := by
  have hdec := P.dualGap_decomposition β θ
  have h1 : 0 ≤ (1 / 2) * normSq (vecSub (P.res β) θ) :=
    Rat.mul_nonneg (rat_div_nonneg (by decide) (by decide)) (normSq_nonneg _)
  have h2 : 0 ≤ finSum (fun j => P.penCoord j (β j) + P.conjCoord j (P.xtVec θ j) -
      β j * P.xtVec θ j) :=
    finSum_nonneg fun j => by
      have hf := P.penCoord_fenchel_ineq j (P.xtVec θ j) (hβ j); grind
  unfold dualGap at hdec; grind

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
    rw [finSum_congr (g := fun _ => (0 : Rat)) (fun i => by grind), finSum_zero]
  have hterm : ∀ j : Fin n,
      P.penCoord j (β j) + P.conjCoord j (P.xtVec (P.res β) j) - β j * P.xtVec (P.res β) j = 0 := by
    intro j
    have hge : 0 ≤ P.penCoord j (β j) + P.conjCoord j (P.xtVec (P.res β) j) -
        β j * P.xtVec (P.res β) j := by
      have := P.penCoord_fenchel_ineq j (P.xtVec (P.res β) j) (hβ j); grind
    -- Show conjCoord j (corr β j) ≤ β j * corr β j - penCoord j (β j):
    have hxt : P.xtVec (P.res β) j = P.corr β j := rfl
    rw [hxt]
    -- For ANY z ∈ [lo j, hi j], stationarity `coordTarget β j = β j` + `coord_quadratic_excess`
    -- implies `corr β j * z - penCoord j z ≤ corr β j * β j - penCoord j (β j)`!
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
        Rat.mul_nonneg (rat_div_nonneg (P.hrho j) (by decide)) (ratSq_nonneg _)
      unfold curv at hex; grind
    have hle : P.conjCoord j (P.corr β j) ≤ P.corr β j * β j - P.penCoord j (β j) := by
      unfold conjCoord
      split
      · exact hopt _ (ratClamp_mem (P.hbox j))
      · have hlo := hopt (P.lo j) ⟨Rat.le_refl, P.hbox j⟩
        have hhi := hopt (P.hi j) ⟨P.hbox j, Rat.le_refl⟩
        by_cases h0in : P.lo j ≤ 0 ∧ 0 ≤ P.hi j
        · have h0 := hopt 0 h0in
          have hpen0 : P.corr β j * 0 - P.penCoord j 0 = 0 := by
            unfold penCoord ratPosPart ratNegPart ratSq; simp; grind
          rw [hpen0] at h0
          simp only [h0in]
          split <;> split <;> grind
        · simp only [h0in, ↓reduceIte]
          split <;> grind
    grind
  have hsum0 : finSum (fun j => P.penCoord j (β j) + P.conjCoord j (P.xtVec (P.res β) j) -
      β j * P.xtVec (P.res β) j) = 0 := by
    rw [finSum_congr (g := fun _ => (0 : Rat)) hterm, finSum_zero]
  unfold dualGap at hdec
  rw [hres0, hsum0] at hdec; grind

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
      have := P.penCoord_fenchel_ineq j (P.xtVec θ j) (hstar j); grind
  have hle : P.dualGap βstar θ ≤ P.dualGap β θ := by
    unfold dualGap; have := hmin β hβ; grind
  grind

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
      have := P.penCoord_fenchel_ineq j (P.xtVec (P.res βstar) j) (hβ j); grind
  have hdual_le : P.dualObj θ ≤ P.dualObj (P.res βstar) := by
    rw [hstrong]; exact P.bwen_weak_duality hstar θ
  unfold dualGap at hdec ⊢; grind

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
  -- Show `|X_jᵀ res(β*) - X_jᵀ θ| < min(lamPos j - X_jᵀ θ, X_jᵀ θ + lamNeg j)` via Cauchy–Schwarz:
  have hsph := P.universal_dual_sphere (θ := θ) hstar hmin hβ
  have hcs := cauchy_schwarz_sq (P.col j) (vecSub (P.res βstar) θ)
  have hdiff_eq : dot (P.col j) (vecSub (P.res βstar) θ) = P.corr βstar j - P.xtVec θ j := by
    unfold corr xtVec dot vecSub
    rw [← finSum_sub]
    exact finSum_congr fun i => by grind
  rw [hdiff_eq] at hcs
  have hbd : ratSq (P.corr βstar j - P.xtVec θ j) ≤ 2 * G * P.colSq j := by
    have hcs' : ratSq (P.corr βstar j - P.xtVec θ j) ≤ P.colSq j * (2 * G) := by
      have hm := Rat.mul_le_mul_of_nonneg_left (by grind : normSq (vecSub (P.res βstar) θ) ≤ 2 * G)
        (normSq_nonneg (P.col j))
      unfold colSq at *; grind
    grind
  have hstrict_pos : P.corr βstar j < P.lamPos j := by
    by_cases h : P.corr βstar j < P.lamPos j
    · exact h
    · exfalso
      have habs : (P.lamPos j - P.xtVec θ j).abs ≤ (P.corr βstar j - P.xtVec θ j).abs := by
        rw [rat_abs_eq, rat_abs_eq]; split <;> split <;> grind
      have hsq := rat_sq_le_sq_of_abs_le habs
      grind
  have hstrict_neg : -P.lamNeg j < P.corr βstar j := by
    by_cases h : -P.lamNeg j < P.corr βstar j
    · exact h
    · exfalso
      have habs : (P.xtVec θ j + P.lamNeg j).abs ≤ (P.corr βstar j - P.xtVec θ j).abs := by
        rw [rat_abs_eq, rat_abs_eq]; split <;> split <;> grind
      have hsq := rat_sq_le_sq_of_abs_le habs
      grind
  -- Since βstar is a global minimizer, coordinate j is fixed by `coordTarget`:
  have hgain0 : P.coordGain βstar j = 0 := by
    have h1 := P.coordGain_nonneg hstar j
    have h2 : P.obj βstar ≤ P.obj (setCoord βstar j (P.coordTarget βstar j)) :=
      hmin _ (P.setCoord_boxFeas hstar j (P.coordTarget_boxFeas βstar j))
    unfold coordGain at h1 ⊢; grind
  have hfix : P.coordTarget βstar j = βstar j := by
    have hq := P.coordGain_ge_half_quad hstar j
    rw [hgain0] at hq
    have hcpos := P.curv_pos j
    have hsq0 : ratSq (P.coordTarget βstar j - βstar j) = 0 := by
      have hnn := ratSq_nonneg (P.coordTarget βstar j - βstar j)
      by_cases hz : ratSq (P.coordTarget βstar j - βstar j) = 0
      · exact hz
      · have hpos' : 0 < ratSq (P.coordTarget βstar j - βstar j) := by grind
        have hmul := rat_mul_pos (rat_div_pos hcpos (by decide : (0 : Rat) < 2)) hpos'; grind
    have := (ratSq_eq_zero_iff _).mp hsq0; grind
  -- Now βstar j = coordTarget βstar j = clamp(lo, hi, soft(colSq*β + corr)/curv).
  -- If βstar j > 0: since lo ≤ 0, clamp > 0 implies soft(colSq*β + corr) > 0, so
  -- colSq*β + corr > lamPos, and β ≤ (colSq*β + corr - lamPos)/(colSq + rho) =>
  -- (colSq + rho)*β ≤ colSq*β + corr - lamPos => rho*β ≤ corr - lamPos < 0, contradiction!
  by_cases hgt : 0 < βstar j
  · have hcl : 0 < ratClamp (P.lo j) (P.hi j) (ratSoftAsym (P.lamPos j) (P.lamNeg j)
        (P.colSq j * βstar j + P.corr βstar j) / P.curv j) := by
      change 0 < P.coordTarget βstar j; rw [hfix]; exact hgt
    have hu_pos : 0 < ratSoftAsym (P.lamPos j) (P.lamNeg j)
        (P.colSq j * βstar j + P.corr βstar j) / P.curv j := by
      unfold ratClamp at hcl; split at hcl
      · grind
      · split at hcl <;> grind
    have hle_u : βstar j ≤ ratSoftAsym (P.lamPos j) (P.lamNeg j)
        (P.colSq j * βstar j + P.corr βstar j) / P.curv j := by
      have hcl_eq : βstar j = ratClamp (P.lo j) (P.hi j) (ratSoftAsym (P.lamPos j) (P.lamNeg j)
          (P.colSq j * βstar j + P.corr βstar j) / P.curv j) := hfix.symm
      unfold ratClamp at hcl_eq; split at hcl_eq
      · grind
      · split at hcl_eq <;> grind
    have hs_pos : 0 < ratSoftAsym (P.lamPos j) (P.lamNeg j)
        (P.colSq j * βstar j + P.corr βstar j) := by
      have := rat_mul_pos hu_pos (P.curv_pos j)
      have heq : (ratSoftAsym (P.lamPos j) (P.lamNeg j)
          (P.colSq j * βstar j + P.corr βstar j) / P.curv j) * P.curv j =
          ratSoftAsym (P.lamPos j) (P.lamNeg j) (P.colSq j * βstar j + P.corr βstar j) := by
        have hne : P.curv j ≠ 0 := by have := P.curv_pos j; grind
        grind
      grind
    have hg_gt : P.lamPos j < P.colSq j * βstar j + P.corr βstar j := by
      unfold ratSoftAsym at hs_pos
      split at hs_pos
      · assumption
      · split at hs_pos <;> grind
    have hsoft_eq : ratSoftAsym (P.lamPos j) (P.lamNeg j)
        (P.colSq j * βstar j + P.corr βstar j) =
        P.colSq j * βstar j + P.corr βstar j - P.lamPos j := by
      unfold ratSoftAsym; simp [hg_gt]
    rw [hsoft_eq, rat_le_div_iff (P.curv_pos j)] at hle_u
    have hrho_b : 0 ≤ P.rho j * βstar j := Rat.mul_nonneg (P.hrho j) (Rat.le_of_lt hgt)
    unfold curv at hle_u; grind
  · by_cases hlt : βstar j < 0
    · have hcl : ratClamp (P.lo j) (P.hi j) (ratSoftAsym (P.lamPos j) (P.lamNeg j)
          (P.colSq j * βstar j + P.corr βstar j) / P.curv j) < 0 := by
        change P.coordTarget βstar j < 0; rw [hfix]; exact hlt
      have hu_neg : ratSoftAsym (P.lamPos j) (P.lamNeg j)
          (P.colSq j * βstar j + P.corr βstar j) / P.curv j < 0 := by
        unfold ratClamp at hcl; split at hcl
        · grind
        · split at hcl <;> grind
      have hge_u : ratSoftAsym (P.lamPos j) (P.lamNeg j)
          (P.colSq j * βstar j + P.corr βstar j) / P.curv j ≤ βstar j := by
        have hcl_eq : βstar j = ratClamp (P.lo j) (P.hi j) (ratSoftAsym (P.lamPos j) (P.lamNeg j)
            (P.colSq j * βstar j + P.corr βstar j) / P.curv j) := hfix.symm
        unfold ratClamp at hcl_eq; split at hcl_eq
        · grind
        · split at hcl_eq <;> grind
      have hs_neg : ratSoftAsym (P.lamPos j) (P.lamNeg j)
          (P.colSq j * βstar j + P.corr βstar j) < 0 := by
        have := rat_mul_pos (by grind : 0 < -(ratSoftAsym (P.lamPos j) (P.lamNeg j)
            (P.colSq j * βstar j + P.corr βstar j) / P.curv j)) (P.curv_pos j)
        have hne : P.curv j ≠ 0 := by have := P.curv_pos j; grind
        have heq : (-(ratSoftAsym (P.lamPos j) (P.lamNeg j)
            (P.colSq j * βstar j + P.corr βstar j) / P.curv j)) * P.curv j =
            -ratSoftAsym (P.lamPos j) (P.lamNeg j)
              (P.colSq j * βstar j + P.corr βstar j) := by grind
        grind
      have hg_lt : P.colSq j * βstar j + P.corr βstar j < -P.lamNeg j := by
        unfold ratSoftAsym at hs_neg
        split at hs_neg
        · grind
        · split at hs_neg <;> grind
      have hsoft_eq : ratSoftAsym (P.lamPos j) (P.lamNeg j)
          (P.colSq j * βstar j + P.corr βstar j) =
          P.colSq j * βstar j + P.corr βstar j + P.lamNeg j := by
        unfold ratSoftAsym
        have hnot : ¬(P.lamPos j < P.colSq j * βstar j + P.corr βstar j) := by
          have := P.hlam j; grind
        simp [hnot, hg_lt]
      rw [hsoft_eq, rat_div_le_iff (P.curv_pos j)] at hge_u
      have hrho_b : 0 ≤ P.rho j * (-βstar j) := Rat.mul_nonneg (P.hrho j) (by grind)
      unfold curv at hge_u; grind
    · grind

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
  have hsph := P.universal_dual_sphere (θ := θ) hstar hmin hβ
  have hcs := cauchy_schwarz_sq (P.col j) (vecSub (P.res βstar) θ)
  have hdiff_eq : dot (P.col j) (vecSub (P.res βstar) θ) = P.corr βstar j - P.xtVec θ j := by
    unfold corr xtVec dot vecSub; rw [← finSum_sub]; exact finSum_congr fun i => by grind
  rw [hdiff_eq] at hcs
  have hbd : ratSq (P.corr βstar j - P.xtVec θ j) ≤ 2 * G * P.colSq j := by
    have hm := Rat.mul_le_mul_of_nonneg_left (by grind : normSq (vecSub (P.res βstar) θ) ≤ 2 * G)
      (normSq_nonneg (P.col j))
    unfold colSq at *; grind
  have hcorr_gt : P.lamPos j + P.rho j * P.hi j < P.corr βstar j := by
    by_cases h : P.lamPos j + P.rho j * P.hi j < P.corr βstar j
    · exact h
    · exfalso
      have habs : (P.xtVec θ j - (P.lamPos j + P.rho j * P.hi j)).abs ≤
          (P.corr βstar j - P.xtVec θ j).abs := by
        rw [rat_abs_eq, rat_abs_eq]; split <;> split <;> grind
      have := rat_sq_le_sq_of_abs_le habs; grind
  -- Stationarity at βstar:
  have hgain0 : P.coordGain βstar j = 0 := by
    have h1 := P.coordGain_nonneg hstar j
    have h2 : P.obj βstar ≤ P.obj (setCoord βstar j (P.coordTarget βstar j)) :=
      hmin _ (P.setCoord_boxFeas hstar j (P.coordTarget_boxFeas βstar j))
    unfold coordGain at h1 ⊢; grind
  have hfix : P.coordTarget βstar j = βstar j := by
    have hq := P.coordGain_ge_half_quad hstar j; rw [hgain0] at hq
    have hsq0 : ratSq (P.coordTarget βstar j - βstar j) = 0 := by
      have hnn := ratSq_nonneg (P.coordTarget βstar j - βstar j)
      by_cases hz : ratSq (P.coordTarget βstar j - βstar j) = 0
      · exact hz
      · have hpos' : 0 < ratSq (P.coordTarget βstar j - βstar j) := by grind
        have hmul := rat_mul_pos
          (rat_div_pos (P.curv_pos j) (by decide : (0 : Rat) < 2)) hpos'; grind
    have := (ratSq_eq_zero_iff _).mp hsq0; grind
  by_cases hlt : βstar j < P.hi j
  · exfalso
    have hle_b : ratSoftAsym (P.lamPos j) (P.lamNeg j)
        (P.colSq j * βstar j + P.corr βstar j) / P.curv j ≤ βstar j := by
      have hcl_eq : βstar j = ratClamp (P.lo j) (P.hi j) (ratSoftAsym (P.lamPos j) (P.lamNeg j)
          (P.colSq j * βstar j + P.corr βstar j) / P.curv j) := hfix.symm
      unfold ratClamp at hcl_eq; split at hcl_eq
      · grind
      · split at hcl_eq <;> grind
    rw [rat_div_le_iff (P.curv_pos j)] at hle_b
    have hsoft_ge : P.colSq j * βstar j + P.corr βstar j - P.lamPos j ≤
        ratSoftAsym (P.lamPos j) (P.lamNeg j) (P.colSq j * βstar j + P.corr βstar j) := by
      unfold ratSoftAsym; have := P.hlam j
      split
      · exact Rat.le_refl
      · split <;> grind
    have hrho_le : P.rho j * βstar j ≤ P.rho j * P.hi j :=
      Rat.mul_le_mul_of_nonneg_left (Rat.le_of_lt hlt) (P.hrho j)
    unfold curv at hle_b; grind
  · have := (hstar j).2; grind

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
  have hsph := P.universal_dual_sphere (θ := θ) hstar hmin hβ
  have hcs := cauchy_schwarz_sq (P.col j) (vecSub (P.res βstar) θ)
  have hdiff_eq : dot (P.col j) (vecSub (P.res βstar) θ) = P.corr βstar j - P.xtVec θ j := by
    unfold corr xtVec dot vecSub; rw [← finSum_sub]; exact finSum_congr fun i => by grind
  rw [hdiff_eq] at hcs
  have hbd : ratSq (P.corr βstar j - P.xtVec θ j) ≤ 2 * G * P.colSq j := by
    have hm := Rat.mul_le_mul_of_nonneg_left (by grind : normSq (vecSub (P.res βstar) θ) ≤ 2 * G)
      (normSq_nonneg (P.col j))
    unfold colSq at *; grind
  have hcorr_lt : P.corr βstar j < -P.lamNeg j + P.rho j * P.lo j := by
    by_cases h : P.corr βstar j < -P.lamNeg j + P.rho j * P.lo j
    · exact h
    · exfalso
      have habs : ((-P.lamNeg j + P.rho j * P.lo j) - P.xtVec θ j).abs ≤
          (P.corr βstar j - P.xtVec θ j).abs := by
        rw [rat_abs_eq, rat_abs_eq]; split <;> split <;> grind
      have := rat_sq_le_sq_of_abs_le habs; grind
  have hgain0 : P.coordGain βstar j = 0 := by
    have h1 := P.coordGain_nonneg hstar j
    have h2 : P.obj βstar ≤ P.obj (setCoord βstar j (P.coordTarget βstar j)) :=
      hmin _ (P.setCoord_boxFeas hstar j (P.coordTarget_boxFeas βstar j))
    unfold coordGain at h1 ⊢; grind
  have hfix : P.coordTarget βstar j = βstar j := by
    have hq := P.coordGain_ge_half_quad hstar j; rw [hgain0] at hq
    have hsq0 : ratSq (P.coordTarget βstar j - βstar j) = 0 := by
      have hnn := ratSq_nonneg (P.coordTarget βstar j - βstar j)
      by_cases hz : ratSq (P.coordTarget βstar j - βstar j) = 0
      · exact hz
      · have hpos' : 0 < ratSq (P.coordTarget βstar j - βstar j) := by grind
        have hmul := rat_mul_pos
          (rat_div_pos (P.curv_pos j) (by decide : (0 : Rat) < 2)) hpos'; grind
    have := (ratSq_eq_zero_iff _).mp hsq0; grind
  by_cases hgt : P.lo j < βstar j
  · exfalso
    have hge_b : βstar j ≤ ratSoftAsym (P.lamPos j) (P.lamNeg j)
        (P.colSq j * βstar j + P.corr βstar j) / P.curv j := by
      have hcl_eq : βstar j = ratClamp (P.lo j) (P.hi j) (ratSoftAsym (P.lamPos j) (P.lamNeg j)
          (P.colSq j * βstar j + P.corr βstar j) / P.curv j) := hfix.symm
      unfold ratClamp at hcl_eq; split at hcl_eq
      · grind
      · split at hcl_eq <;> grind
    rw [rat_le_div_iff (P.curv_pos j)] at hge_b
    have hsoft_le : ratSoftAsym (P.lamPos j) (P.lamNeg j)
        (P.colSq j * βstar j + P.corr βstar j) ≤
        P.colSq j * βstar j + P.corr βstar j + P.lamNeg j := by
      unfold ratSoftAsym; have := P.hlam j
      split
      · grind
      · split <;> grind
    have hrho_le : P.rho j * P.lo j ≤ P.rho j * βstar j :=
      Rat.mul_le_mul_of_nonneg_left (Rat.le_of_lt hgt) (P.hrho j)
    unfold curv at hge_b; grind
  · have := (hstar j).1; grind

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
    have hm := Rat.mul_le_mul_of_nonneg_right (hM j) (rat_abs_nonneg (β j))
    grind
  have hsq := ratSq_nonneg (lamG * S - M)
  have h2l : 0 < 2 * lamG := by grind
  have hdiv := rat_div_nonneg hsq h2l
  have halg : ratSq (lamG * S - M) / (2 * lamG) =
      (lamG / 2) * ratSq S + ratSq M / (2 * lamG) - M * S := by
    unfold ratSq
    have hne : lamG ≠ 0 := by grind
    grind
  grind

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
  -- Coordinate-wise soft-threshold bound: `v_j * β_j - lam_j * |β_j| ≤ |u_j| * |β_j|`:
  have hcoord : ∀ j : Fin k, v j * β j - lam j * (β j).abs ≤ (u j).abs * (β j).abs := by
    intro j
    have h1 := rat_le_abs (v j * β j)
    rw [rat_abs_mul] at h1
    have hsub : (v j).abs - lam j ≤ (u j).abs := by
      dsimp only [u]; unfold ratSoft ratSoftAsym
      have hl := hlam j
      rw [rat_abs_eq]
      by_cases h1 : lam j < v j
      · simp only [h1, ↓reduceIte, rat_abs_eq]; split <;> split <;> grind
      · by_cases h2 : v j < -lam j
        · simp only [h1, h2, ↓reduceIte, rat_abs_eq]; split <;> split <;> grind
        · simp only [h1, h2, ↓reduceIte, rat_abs_eq]; split <;> grind
    have hm := Rat.mul_le_mul_of_nonneg_right hsub (rat_abs_nonneg (β j))
    grind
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
    finSum_nonneg fun j => Rat.mul_nonneg (rat_abs_nonneg _) (rat_abs_nonneg _)
  -- From `(dot |u| |β|)² ≤ normSq u * normSq β ≤ (wG + t)² * s²`, get `dot |u| |β| ≤ (wG + t) * s`:
  have hprod : ratSq (dot (fun j => (u j).abs) (fun j => (β j).abs)) ≤ ratSq ((wG + t) * s) := by
    have h1 := Rat.mul_le_mul_of_nonneg_right hdual (normSq_nonneg β)
    have h2 := Rat.mul_le_mul_of_nonneg_left hs (ratSq_nonneg (wG + t))
    have hsq : ratSq (wG + t) * ratSq s = ratSq ((wG + t) * s) := by unfold ratSq; grind
    grind
  have hlin : dot (fun j => (u j).abs) (fun j => (β j).abs) ≤ (wG + t) * s := by
    by_cases h : dot (fun j => (u j).abs) (fun j => (β j).abs) ≤ (wG + t) * s
    · exact h
    · exfalso
      have hwt : 0 ≤ (wG + t) * s := Rat.mul_nonneg (by grind) hs0
      have hgt : 0 < dot (fun j => (u j).abs) (fun j => (β j).abs) - (wG + t) * s := by grind
      have hsum : 0 < dot (fun j => (u j).abs) (fun j => (β j).abs) + (wG + t) * s := by grind
      have hmul := rat_mul_pos hgt hsum
      unfold ratSq at hprod; grind
  -- Bound `dot |u| |β| = wG * q + t * q` with `q = dot |u| |β| / (wG + t) ≤ min(s, ‖β‖)`:
  by_cases hr : 0 < rhoG
  · simp only [hr, ↓reduceIte]
    -- Use Cauchy–Schwarz directly: `t * dot |u| |β| / (wG + t)` satisfies
    -- `(dot |u| |β| - wG * s) ≤ t * ‖β‖`? Wait: if `dot |u| |β| ≤ wG * s`, then trivial!
    -- Otherwise `wG * s < dot |u| |β|`, and `(dot |u| |β|)² ≤ (wG + t)² * normSq β`, so
    -- if `wG + t = 0` then `dot |u| |β| = 0 ≤ wG * s`; else `dot |u| |β| / (wG + t) ≤ ‖β‖`,
    -- hence `t * (dot |u| |β| / (wG + t)) ≤ (rhoG / 2) * normSq β + t² / (2 * rhoG)`!
    -- Check: `dot |u| |β| = wG * (dot |u| |β| / (wG + t)) + t * (dot |u| |β| / (wG + t))`,
    -- and `(dot |u| |β| / (wG + t))² ≤ normSq β ≤ s²`, so `dot |u| |β| / (wG + t) ≤ s`!
    by_cases hwt0 : wG + t = 0
    · have ht_eq : t = 0 := by grind
      have hw_eq : wG = 0 := by grind
      have hd0 : dot (fun j => (u j).abs) (fun j => (β j).abs) = 0 := by
        rw [ht_eq, hw_eq] at hlin; grind
      have hnn1 : 0 ≤ (rhoG / 2) * normSq β :=
        Rat.mul_nonneg (rat_div_nonneg hrhoG (by decide)) (normSq_nonneg β)
      have hnn2 : 0 ≤ ratSq t / (2 * rhoG) := rat_div_nonneg (ratSq_nonneg t) (by grind)
      grind
    · have hwt_pos : 0 < wG + t := by grind
      let q := dot (fun j => (u j).abs) (fun j => (β j).abs) / (wG + t)
      have hq_nn : 0 ≤ q := rat_div_nonneg hdot_nn hwt_pos
      have hq_sq : ratSq q ≤ normSq β := by
        have h1 : ratSq (dot (fun j => (u j).abs) (fun j => (β j).abs)) ≤
            ratSq (wG + t) * normSq β := by
          have := Rat.mul_le_mul_of_nonneg_right hdual (normSq_nonneg β); grind
        have hpos2 : 0 < ratSq (wG + t) := rat_mul_pos hwt_pos hwt_pos
        have hqeq : ratSq q = ratSq (dot (fun j => (u j).abs) (fun j => (β j).abs)) /
            ratSq (wG + t) := by
          dsimp only [q]; unfold ratSq
          have hne : wG + t ≠ 0 := by grind
          grind
        rw [hqeq, rat_div_le_iff hpos2]; grind
      have hq_le_s : q ≤ s := by
        dsimp only [q]
        rw [rat_div_le_iff hwt_pos]
        have hcomm : s * (wG + t) = (wG + t) * s := by grind
        rw [hcomm]; exact hlin
      have hdot_eq : dot (fun j => (u j).abs) (fun j => (β j).abs) = wG * q + t * q := by
        dsimp only [q]; grind
      have hwg_le : wG * q ≤ wG * s := Rat.mul_le_mul_of_nonneg_left hq_le_s hwG
      have htq_le : t * q ≤ (rhoG / 2) * ratSq q + ratSq t / (2 * rhoG) := by
        have hsq := ratSq_nonneg (rhoG * q - t)
        have hdiv := rat_div_nonneg hsq (by grind : 0 < 2 * rhoG)
        have halg : ratSq (rhoG * q - t) / (2 * rhoG) =
            (rhoG / 2) * ratSq q + ratSq t / (2 * rhoG) - t * q := by
          unfold ratSq
          have hne : rhoG ≠ 0 := by grind
          grind
        grind
      have hrho_le : (rhoG / 2) * ratSq q ≤ (rhoG / 2) * normSq β :=
        Rat.mul_le_mul_of_nonneg_left hq_sq (rat_div_nonneg hrhoG (by decide))
      grind
  · have hr0 : rhoG = 0 := by grind
    have ht0' : t = 0 := hcompl hr0
    simp only [hr, ↓reduceIte]
    rw [ht0'] at hlin
    rw [hr0]
    grind

/-! ## 4. Unconditional Composite Dual-Gap Sphere & Sharp Residual/Primal Spheres -/

/-- Exact rational `t → 0+` limit lemma: if `(1 - t) * A ≤ B` for every `t ∈ (0, 1]` with `0 ≤ A`,
then `A ≤ B` (sharp factor with zero `sqrt` and zero Mathlib!). -/
private theorem rat_le_of_one_sub_mul_le {A B : Rat} (hA : 0 ≤ A)
    (ht : ∀ t : Rat, 0 < t → t ≤ 1 → (1 - t) * A ≤ B) : A ≤ B := by
  by_cases hle : A ≤ B
  · exact hle
  · exfalso
    have hδ : 0 < A - B := by grind
    have hApos : 0 < A + 1 := by grind
    let t0 : Rat := (A - B) / (2 * (A + 1))
    let t : Rat := if t0 ≤ 1 then t0 else 1
    have ht0pos : 0 < t0 := rat_div_pos hδ (by grind)
    have htpos : 0 < t := by dsimp only [t]; split <;> grind
    have htle1 : t ≤ 1 := by dsimp only [t]; split <;> grind
    have htle0 : t ≤ t0 := by dsimp only [t]; split <;> grind
    have hbound := ht t htpos htle1
    have hmul : t * A ≤ t0 * A := Rat.mul_le_mul_of_nonneg_right htle0 hA
    have ht0A : t0 * A < A - B := by
      have hmul2 : t0 * (2 * (A + 1)) = A - B := by
        dsimp only [t0]
        have hne : 2 * (A + 1) ≠ 0 := by grind
        grind
      have hposDiff : 0 < t0 * (2 * (A + 1) - A) := rat_mul_pos ht0pos (by grind)
      grind
    grind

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
      exact finSum_congr fun j => by grind
    rw [h1]; grind
  unfold normSq ratSq vecSub
  rw [← finSum_mul_left, ← finSum_mul_left, ← finSum_mul_left, ← finSum_add, ← finSum_sub]
  refine finSum_congr fun i => ?_
  rw [hres i]; grind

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
      rw [show finSum (fun j => X i j * β j) * θ i = θ i * finSum (fun j => X i j * β j) by grind,
        ← finSum_mul_left]
      exact finSum_congr fun j => by grind
    rw [h1, finSum_swap]
    refine finSum_congr fun j => ?_
    rw [← finSum_mul_left]
    exact finSum_congr fun i => by grind
  have hdot : dot res θ = dot y θ - dot (fun i => finSum fun j => X i j * β j) θ := by
    dsimp only [res]; unfold dot vecSub; rw [← finSum_sub]; exact finSum_congr fun i => by grind
  have hns : normSq (vecSub res θ) = normSq res - 2 * dot res θ + normSq θ := by
    unfold normSq dot vecSub ratSq
    have h1 : finSum (fun i => (res i - θ i) * (res i - θ i)) =
        finSum (fun i => res i * res i + ((-2) * (res i * θ i) + θ i * θ i)) :=
      finSum_congr fun i => by grind
    rw [h1, finSum_add, finSum_add, finSum_mul_left]; grind
  grind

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
  have hle := hmin β hβ
  grind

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
  have hAnn : 0 ≤ normSq (vecSub (res β) (res βstar)) + ρMin * normSq (vecSub β βstar) := by
    have h1 := normSq_nonneg (vecSub (res β) (res βstar))
    have h2 := Rat.mul_nonneg hρ (normSq_nonneg (vecSub β βstar))
    grind
  refine rat_le_of_one_sub_mul_le hAnn fun t ht0 ht1 => ?_
  let z : RVec n := fun j => (1 - t) * βstar j + t * β j
  have hopt := hmin z (hconvFeas t ht0 ht1)
  have hres := normSq_res_convex_comb X y βstar β t
  have hΩ := hconvΩ t ht0 ht1
  have hmul : t * ((1 - t) * (normSq (vecSub (res β) (res βstar)) +
      ρMin * normSq (vecSub β βstar))) ≤ t * (2 * gap) := by
    dsimp only [res, z] at hopt hres hΩ ⊢
    rw [hres] at hopt
    have hmul_gap : t * (2 * gap) =
        2 * (t * (((1 / 2) * normSq (vecSub y (fun i => finSum fun j => X i j * β j)) + Ω β) -
          ((1 / 2) * normSq (vecSub y (fun i => finSum fun j => X i j * βstar j)) + Ω βstar))) +
        2 * t * (gap -
          (((1 / 2) * normSq (vecSub y (fun i => finSum fun j => X i j * β j)) + Ω β) -
          ((1 / 2) * normSq (vecSub y (fun i => finSum fun j => X i j * βstar j)) +
            Ω βstar))) := by
      grind
    have hnonneg : 0 ≤ 2 * t * (gap -
        (((1 / 2) * normSq (vecSub y (fun i => finSum fun j => X i j * β j)) + Ω β) -
         ((1 / 2) * normSq (vecSub y (fun i => finSum fun j => X i j * βstar j)) + Ω βstar))) :=
      Rat.mul_nonneg (by grind) (by grind)
    grind
  have hpos : 0 < t := ht0
  by_cases hle : (1 - t) * (normSq (vecSub (res β) (res βstar)) +
      ρMin * normSq (vecSub β βstar)) ≤ 2 * gap
  · exact hle
  · exfalso
    have hgt : 0 < (1 - t) * (normSq (vecSub (res β) (res βstar)) +
        ρMin * normSq (vecSub β βstar)) - 2 * gap := by grind
    have := rat_mul_pos hpos hgt
    grind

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
    unfold ratPosPart ratNegPart
    rw [rat_abs_eq]
    by_cases hx : 0 ≤ x
    · by_cases hx0 : x ≤ 0
      · have : x = 0 := by grind
        subst this; simp
      · simp [hx, hx0]; grind
    · have hxle : x ≤ 0 := by grind
      simp [hx, hxle]; grind
  rw [hpart z, hpart a, hpart b]
  have h1mt : 0 ≤ 1 - t := by grind
  have htri : ((1 - t) * a + t * b).abs ≤ (1 - t) * a.abs + t * b.abs := by
    have ha : (1 - t) * a ≤ (1 - t) * a.abs := Rat.mul_le_mul_of_nonneg_left (rat_le_abs a) h1mt
    have hb : t * b ≤ t * b.abs := Rat.mul_le_mul_of_nonneg_left (rat_le_abs b) ht0
    have hna : -((1 - t) * a) ≤ (1 - t) * a.abs := by
      have := Rat.mul_le_mul_of_nonneg_left (by rw [rat_abs_eq]; split <;> grind : -a ≤ a.abs) h1mt
      grind
    have hnb : -(t * b) ≤ t * b.abs := by
      have := Rat.mul_le_mul_of_nonneg_left (by rw [rat_abs_eq]; split <;> grind : -b ≤ b.abs) ht0
      grind
    rw [rat_abs_eq]; split <;> grind
  have hcoeff : 0 ≤ (lp + ln) / 2 := rat_div_nonneg hlam (by decide)
  have hm := Rat.mul_le_mul_of_nonneg_left htri hcoeff
  dsimp only [z]; grind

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
    have hs := hstar j; have hb := hβ j; have h1mt : 0 ≤ 1 - t := by grind
    have hlo1 := Rat.mul_le_mul_of_nonneg_left hs.1 h1mt
    have hlo2 := Rat.mul_le_mul_of_nonneg_left hb.1 (Rat.le_of_lt ht0)
    have hhi1 := Rat.mul_le_mul_of_nonneg_left hs.2 h1mt
    have hhi2 := Rat.mul_le_mul_of_nonneg_left hb.2 (Rat.le_of_lt ht0)
    grind
  · intro t ht0 ht1
    unfold normSq vecSub
    rw [← finSum_mul_left, ← finSum_mul_left, ← finSum_mul_left, ← finSum_add, ← finSum_sub]
    refine finSum_le fun j => ?_
    unfold penCoord
    have hl1 := asym_l1_convex_rat (P.hlam j) (Rat.le_of_lt ht0) ht1 (a := βstar j) (b := β j)
    have hsq : ratSq ((1 - t) * βstar j + t * β j) =
        (1 - t) * ratSq (βstar j) + t * ratSq (β j) -
        t * (1 - t) * ratSq (β j - βstar j) := by unfold ratSq; grind
    have hrho_le : (ρMin / 2) * (t * (1 - t) * ratSq (β j - βstar j)) ≤
        (P.rho j / 2) * (t * (1 - t) * ratSq (β j - βstar j)) := by
      have hnn : 0 ≤ t * (1 - t) * ratSq (β j - βstar j) :=
        Rat.mul_nonneg (Rat.mul_nonneg (Rat.le_of_lt ht0) (by grind)) (ratSq_nonneg _)
      have hd : ρMin / 2 ≤ P.rho j / 2 := by have := hρLo j; grind
      exact Rat.mul_le_mul_of_nonneg_right hd hnn
    rw [hsq]; grind

end

end LeanQbe.T.Examples.NumOpt.Spec
