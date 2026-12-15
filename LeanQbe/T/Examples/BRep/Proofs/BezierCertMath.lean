/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.BRep.Ref.BezierCert
import Init.Data.Rat.Lemmas
import Init.Grind.Ordered.Rat
import Init.Grind
import Init.Omega
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Native.Std3Guard

/-!
# Pure Mathematical Soundness Theorems for Phase-2 `BezierCert`
  (`BRep/Proofs/BezierCertMath.lean`)

Zero-Mathlib (`<= std3`, `0` `sorry`) exact rational geometric soundness theorems backing
all `5` pure-GPR certificate checkers in `BRep/Src/BezierCert.lean`:
* `bezier_cert_convex_hull_sound`: general non-negative weighted rational Bézier convex-hull
  enclosure (plus `bezier_cubic_bernstein_convex_hull` for `n = 4` curves and
  `bezier_bicubic_bernstein_convex_hull` for `n = 16` degree-`(3,3)` patches like `R05b`).
* `de_casteljau_mid_eq_bernstein` & `de_casteljau_mid_exact`: exact equivalence of 3-level
  recursive homogeneous de Casteljau midpoint subdivision, cubic Bernstein `[1,3,3,1]/8`
  evaluation at `t = 1/2`, and `DeCasteljauMidGeom`.
* `bezier_c1_join_sound`: `BezierC1JoinGeom` implies exact rational `C^0` endpoint equality and
  strictly positive `G^1` tangent collinearity `C_b'(0) = κ · C_a'(1)` (`κ > 0`, `C_a'(1) ≠ 0`).
* `lathe_pinch_guard_sound` & `lathe_cubic_no_interior_pinch`: `R08` hourglass lathe soundness
  proving `LatheProfileRegular` guarantees strictly positive interior radius `r(t) > 0` on `(0, 1)`
  (even with endpoint poles `r_0 = 0` or `r_{n-1} = 0`), while `LatheProfilePinch` witnesses an
  exact interior pinch `r_i = 0`.
* `helix_rational_guard_fail_closed`: exact iff characterization of `R03` fail-closed
  transcendental constant-pitch circular helix rejection vs. algebraic sweeps.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.BRep.Proofs

open LeanQbe.T.Examples.BRep.Ref

/-! ## 1. Private `Rat` Positivity & Weighted-Sum Helpers -/

private theorem rat_intCast_pos {z : Int} (h : 0 < z) : (0 : Rat) < (z : Rat) := by
  have h1 : ((0 : Int) : Rat) < (z : Rat) := Rat.intCast_lt_intCast.mpr h
  simpa using h1

private theorem rat_intCast_nonneg {z : Int} (h : 0 ≤ z) : (0 : Rat) ≤ (z : Rat) := by
  have h1 : ((0 : Int) : Rat) ≤ (z : Rat) := Rat.intCast_le_intCast.mpr h
  simpa using h1

private theorem rat_intCast_ne_zero {z : Int} (h : z ≠ 0) : (z : Rat) ≠ 0 := by
  intro hz
  have : z = 0 := Rat.intCast_inj.mp (by simpa using hz)
  exact h this

private theorem rat_div_pos {a b : Rat} (ha : 0 < a) (hb : 0 < b) : 0 < a / b := by
  rw [Rat.div_def]
  exact Rat.mul_pos ha (Rat.inv_pos.mpr hb)

private theorem rat_div_nonneg {a b : Rat} (ha : 0 ≤ a) (hb : 0 < b) : 0 ≤ a / b := by
  rw [Rat.div_def]
  exact Rat.mul_nonneg ha (Rat.le_of_lt (Rat.inv_pos.mpr hb))

private theorem rat_mul_nonneg_left {a b c : Rat} (ha : 0 ≤ a) (hbc : b ≤ c) :
    a * b ≤ a * c := by
  have hdiff : 0 ≤ c - b := by grind
  have hm : 0 ≤ a * (c - b) := Rat.mul_nonneg ha hdiff
  grind

private theorem rat_le_div_of_mul_le {a b c : Rat} (hb : 0 < b) (h : a * b ≤ c) :
    a ≤ c / b := by
  have hinv : 0 < b⁻¹ := Rat.inv_pos.mpr hb
  have hm := rat_mul_nonneg_left (Rat.le_of_lt hinv) h
  have hne : b ≠ 0 := Rat.ne_of_gt hb
  have hcan : b⁻¹ * (a * b) = a := by grind
  rw [Rat.div_def]
  grind

private theorem rat_div_le_of_le_mul {a b c : Rat} (hb : 0 < b) (h : a ≤ c * b) :
    a / b ≤ c := by
  have hinv : 0 < b⁻¹ := Rat.inv_pos.mpr hb
  have hm := rat_mul_nonneg_left (Rat.le_of_lt hinv) h
  have hne : b ≠ 0 := Rat.ne_of_gt hb
  rw [Rat.div_def]
  grind

private theorem weightedSum_nonneg :
    ∀ (ws : List Int) (bs : List Rat),
      ws.length = bs.length →
      (∀ (i : Nat) (hi : i < ws.length), 0 < ws[i]'hi) →
      (∀ (i : Nat) (hi : i < bs.length), 0 ≤ bs[i]'hi) →
      0 ≤ bezierWeightedSum ws bs
  | [], [], _, _, _ => by simp [bezierWeightedSum]
  | w :: ws, b :: bs, hlen, hw, hb => by
      simp only [bezierWeightedSum]
      have hw0 : (0 : Rat) < (w : Rat) := rat_intCast_pos (hw 0 (by simp))
      have hb0 : 0 ≤ b := hb 0 (by simp)
      have hterm : 0 ≤ b * (w : Rat) := Rat.mul_nonneg hb0 (Rat.le_of_lt hw0)
      have hrest : 0 ≤ bezierWeightedSum ws bs :=
        weightedSum_nonneg ws bs (by simpa using hlen)
          (fun i hi => hw (i + 1) (by simpa using hi))
          (fun i hi => hb (i + 1) (by simpa using hi))
      grind
  | [], _ :: _, hlen, _, _ => by simp at hlen
  | _ :: _, [], hlen, _, _ => by simp at hlen

private theorem weightedSum_pos_of_exists :
    ∀ (ws : List Int) (bs : List Rat),
      ws.length = bs.length →
      (∀ (i : Nat) (hi : i < ws.length), 0 < ws[i]'hi) →
      (∀ (i : Nat) (hi : i < bs.length), 0 ≤ bs[i]'hi) →
      (∃ (j : Nat) (hj : j < bs.length), 0 < bs[j]'hj) →
      0 < bezierWeightedSum ws bs
  | [], [], _, _, _, ⟨_, hj, _⟩ => by simp at hj
  | w :: ws, b :: bs, hlen, hw, hb, ⟨j, hj, hpos⟩ => by
      simp only [bezierWeightedSum]
      have hw0 : (0 : Rat) < (w : Rat) := rat_intCast_pos (hw 0 (by simp))
      have hb0 : 0 ≤ b := hb 0 (by simp)
      cases j with
      | zero =>
        have hpos0 : 0 < b := by simpa using hpos
        have hterm : 0 < b * (w : Rat) := Rat.mul_pos hpos0 hw0
        have hrest : 0 ≤ bezierWeightedSum ws bs :=
          weightedSum_nonneg ws bs (by simpa using hlen)
            (fun i hi => hw (i + 1) (by simpa using hi))
            (fun i hi => hb (i + 1) (by simpa using hi))
        grind
      | succ k =>
        have hterm : 0 ≤ b * (w : Rat) := Rat.mul_nonneg hb0 (Rat.le_of_lt hw0)
        have hrest : 0 < bezierWeightedSum ws bs :=
          weightedSum_pos_of_exists ws bs (by simpa using hlen)
            (fun i hi => hw (i + 1) (by simpa using hi))
            (fun i hi => hb (i + 1) (by simpa using hi))
            ⟨k, by simpa using hj, by simpa using hpos⟩
        grind
  | [], _ :: _, hlen, _, _, _ => by simp at hlen
  | _ :: _, [], hlen, _, _, _ => by simp at hlen

private theorem weightedSum_axis_bounds (lo hi s : Int) :
    ∀ (vs ws : List Int) (bs : List Rat),
      vs.length = ws.length →
      ws.length = bs.length →
      (∀ (i : Nat) (hi' : i < bs.length), 0 ≤ bs[i]'hi') →
      (∀ (i : Nat) (h1 : i < vs.length) (h2 : i < ws.length),
        lo * ws[i]'h2 ≤ vs[i]'h1 * s ∧ vs[i]'h1 * s ≤ hi * ws[i]'h2) →
      (lo : Rat) * bezierWeightedSum ws bs ≤ bezierWeightedSum vs bs * (s : Rat) ∧
      bezierWeightedSum vs bs * (s : Rat) ≤ (hi : Rat) * bezierWeightedSum ws bs
  | [], [], [], _, _, _, _ => by simp [bezierWeightedSum]
  | v :: vs, w :: ws, b :: bs, hl1, hl2, hb, hbd => by
      simp only [bezierWeightedSum]
      have hb0 : 0 ≤ b := hb 0 (by simp)
      have h0 := hbd 0 (by simp) (by simp)
      have h0lo : (lo : Rat) * (w : Rat) ≤ (v : Rat) * (s : Rat) := by
        have h := Rat.intCast_le_intCast.mpr h0.1
        simpa [Rat.intCast_mul] using h
      have h0hi : (v : Rat) * (s : Rat) ≤ (hi : Rat) * (w : Rat) := by
        have h := Rat.intCast_le_intCast.mpr h0.2
        simpa [Rat.intCast_mul] using h
      have hmLo : b * ((lo : Rat) * (w : Rat)) ≤ b * ((v : Rat) * (s : Rat)) :=
        rat_mul_nonneg_left hb0 h0lo
      have hmHi : b * ((v : Rat) * (s : Rat)) ≤ b * ((hi : Rat) * (w : Rat)) :=
        rat_mul_nonneg_left hb0 h0hi
      have hrest := weightedSum_axis_bounds lo hi s vs ws bs (by simpa using hl1)
        (by simpa using hl2)
        (fun i hi' => hb (i + 1) (by simpa using hi'))
        (fun i h1 h2 => hbd (i + 1) (by simpa using h1) (by simpa using h2))
      constructor <;> grind
  | [], _ :: _, _, hl1, _, _, _ => by simp at hl1
  | _ :: _, [], _, hl1, _, _, _ => by simp at hl1
  | _ :: _, _ :: _, [], _, hl2, _, _ => by simp at hl2
  | [], [], _ :: _, _, hl2, _, _ => by simp at hl2

private theorem axis_enclosure_of_bounds {lo hi s : Int} {num den : Rat}
    (hs : 0 < s) (hden : 0 < den)
    (hlo : (lo : Rat) * den ≤ num * (s : Rat))
    (hhi : num * (s : Rat) ≤ (hi : Rat) * den) :
    (lo : Rat) / (s : Rat) ≤ num / den ∧ num / den ≤ (hi : Rat) / (s : Rat) := by
  have hsR : (0 : Rat) < (s : Rat) := rat_intCast_pos hs
  have hsNe : (s : Rat) ≠ 0 := Rat.ne_of_gt hsR
  have hdenNe : den ≠ 0 := Rat.ne_of_gt hden
  have hsdPos : 0 < (s : Rat) * den := Rat.mul_pos hsR hden
  constructor
  · have h1 : ((lo : Rat) / (s : Rat)) * den ≤ num := by
      have hmul : ((lo : Rat) / (s : Rat)) * den * (s : Rat) ≤ num * (s : Rat) := by
        have hsimp : ((lo : Rat) / (s : Rat)) * den * (s : Rat) = (lo : Rat) * den := by
          rw [Rat.div_def]; grind
        rw [hsimp]; exact hlo
      have hinv := rat_mul_nonneg_left (Rat.le_of_lt (Rat.inv_pos.mpr hsR)) hmul
      grind
    exact rat_le_div_of_mul_le hden h1
  · have h2 : num ≤ ((hi : Rat) / (s : Rat)) * den := by
      have hmul : num * (s : Rat) ≤ ((hi : Rat) / (s : Rat)) * den * (s : Rat) := by
        have hsimp : ((hi : Rat) / (s : Rat)) * den * (s : Rat) = (hi : Rat) * den := by
          rw [Rat.div_def]; grind
        rw [hsimp]; exact hhi
      have hinv := rat_mul_nonneg_left (Rat.le_of_lt (Rat.inv_pos.mpr hsR)) hmul
      grind
    exact rat_div_le_of_le_mul hden h2

/-! ## 2. Convex-Hull Soundness Theorems (`bezier_cert_convex_hull_sound`) -/

/-- Bounded certificate `CtrlNetBoxCertOk` implies pure geometric `CtrlNetBoxGeom`. -/
public theorem ctrlNetBoxGeom_of_certOk {pts : List RatCtrlPtModel} {box : BezierBox3Model}
    (h : CtrlNetBoxCertOk pts box) : CtrlNetBoxGeom pts box := by
  rcases h with ⟨hLen, ⟨hS, _⟩, hX, hY, hZ, hPts⟩
  exact ⟨hLen, by unfold inBezierWeight at hS; omega, hX, hY, hZ, fun i hi => (hPts i hi).2⟩

/-- **Exact Rational Bézier Convex-Hull Enclosure Theorem (`bezier_cert_convex_hull_sound`):**
If a rational control net `pts` satisfies `CtrlNetBoxGeom pts box`, then for ANY non-negative
rational basis weights `bs` (not all zero, e.g. cubic or bicubic Bernstein polynomials), the
rational Bézier denominator `∑ B_i w_i` is strictly positive and the evaluated rational point
`bezierEval3D pts bs` lies inside `[xmin/s, xmax/s] × [ymin/s, ymax/s] × [zmin/s, zmax/s]`! -/
public theorem bezier_cert_convex_hull_sound {pts : List RatCtrlPtModel} {box : BezierBox3Model}
    {bs : List Rat}
    (hGeom : CtrlNetBoxGeom pts box)
    (hLen : bs.length = pts.length)
    (hNonneg : ∀ (i : Nat) (hi : i < bs.length), 0 ≤ bs[i]'hi)
    (hExistsPos : ∃ (j : Nat) (hj : j < bs.length), 0 < bs[j]'hj) :
    0 < bezierDenom pts bs ∧
    (box.xmin : Rat) / (box.scaleDen : Rat) ≤ bezierEvalX pts bs ∧
    bezierEvalX pts bs ≤ (box.xmax : Rat) / (box.scaleDen : Rat) ∧
    (box.ymin : Rat) / (box.scaleDen : Rat) ≤ bezierEvalY pts bs ∧
    bezierEvalY pts bs ≤ (box.ymax : Rat) / (box.scaleDen : Rat) ∧
    (box.zmin : Rat) / (box.scaleDen : Rat) ≤ bezierEvalZ pts bs ∧
    bezierEvalZ pts bs ≤ (box.zmax : Rat) / (box.scaleDen : Rat) := by
  rcases hGeom with ⟨_, hS, _, _, _, hPts⟩
  have hDenPos : 0 < bezierDenom pts bs := by
    unfold bezierDenom
    refine weightedSum_pos_of_exists (pts.map RatCtrlPtModel.w) bs
      (by simp [hLen]) (fun i hi => ?_) hNonneg hExistsPos
    have hi' : i < pts.length := by simpa using hi
    simpa using (hPts i hi').1
  have hBx := weightedSum_axis_bounds box.xmin box.xmax box.scaleDen
    (pts.map RatCtrlPtModel.wx) (pts.map RatCtrlPtModel.w) bs
    (by simp) (by simp [hLen]) hNonneg fun i h1 h2 => by
      have hi' : i < pts.length := by simpa using h1
      have hp := hPts i hi'
      simpa using And.intro hp.2.2.1 hp.2.2.2.1
  have hBy := weightedSum_axis_bounds box.ymin box.ymax box.scaleDen
    (pts.map RatCtrlPtModel.wy) (pts.map RatCtrlPtModel.w) bs
    (by simp) (by simp [hLen]) hNonneg fun i h1 h2 => by
      have hi' : i < pts.length := by simpa using h1
      have hp := hPts i hi'
      simpa using And.intro hp.2.2.2.2.1 hp.2.2.2.2.2.1
  have hBz := weightedSum_axis_bounds box.zmin box.zmax box.scaleDen
    (pts.map RatCtrlPtModel.wz) (pts.map RatCtrlPtModel.w) bs
    (by simp) (by simp [hLen]) hNonneg fun i h1 h2 => by
      have hi' : i < pts.length := by simpa using h1
      have hp := hPts i hi'
      simpa using And.intro hp.2.2.2.2.2.2.1 hp.2.2.2.2.2.2.2
  have hEx := axis_enclosure_of_bounds hS hDenPos hBx.1 hBx.2
  have hEy := axis_enclosure_of_bounds hS hDenPos hBy.1 hBy.2
  have hEz := axis_enclosure_of_bounds hS hDenPos hBz.1 hBz.2
  exact ⟨hDenPos, hEx.1, hEx.2, hEy.1, hEy.2, hEz.1, hEz.2⟩

/-- Cubic Bernstein basis weights are non-negative on `[0, 1]`. -/
public theorem cubicBernstein_nonneg {t : Rat} (h0 : 0 ≤ t) (h1 : t ≤ 1) :
    ∀ (i : Nat) (hi : i < (cubicBernstein t).length), 0 ≤ (cubicBernstein t)[i]'hi := by
  intro i hi
  have hs : 0 ≤ (1 : Rat) - t := by grind
  unfold cubicBernstein at hi ⊢
  match i with
  | 0 =>
    change 0 ≤ (1 - t) * (1 - t) * (1 - t)
    exact Rat.mul_nonneg (Rat.mul_nonneg hs hs) hs
  | 1 =>
    change 0 ≤ 3 * (1 - t) * (1 - t) * t
    exact Rat.mul_nonneg (Rat.mul_nonneg (Rat.mul_nonneg (by decide) hs) hs) h0
  | 2 =>
    change 0 ≤ 3 * (1 - t) * t * t
    exact Rat.mul_nonneg (Rat.mul_nonneg (Rat.mul_nonneg (by decide) hs) h0) h0
  | 3 =>
    change 0 ≤ t * t * t
    exact Rat.mul_nonneg (Rat.mul_nonneg h0 h0) h0
  | n + 4 => simp at hi; omega

/-- Cubic Bernstein partition of unity: `∑_{k=0}^3 B_{3,k}(t) = 1`. -/
public theorem cubicBernstein_sum_one (t : Rat) :
    (cubicBernstein t).foldr (· + ·) 0 = 1 := by
  unfold cubicBernstein
  simp only [List.foldr_cons, List.foldr_nil]
  grind

/-- At least one cubic Bernstein weight is strictly positive on `[0, 1]`. -/
public theorem cubicBernstein_exists_pos {t : Rat} (h0 : 0 ≤ t) (h1 : t ≤ 1) :
    ∃ (j : Nat) (hj : j < (cubicBernstein t).length), 0 < (cubicBernstein t)[j]'hj := by
  by_cases ht0 : t = 0
  · subst ht0
    refine ⟨0, by simp [cubicBernstein], ?_⟩
    change (0 : Rat) < (1 - 0) * (1 - 0) * (1 - 0)
    grind
  · have htPos : 0 < t := by grind
    refine ⟨3, by simp [cubicBernstein], ?_⟩
    change 0 < t * t * t
    exact Rat.mul_pos (Rat.mul_pos htPos htPos) htPos

/-- All four cubic Bernstein weights are strictly positive on the open interval `(0, 1)`. -/
public theorem cubicBernstein_all_pos {t : Rat} (h0 : 0 < t) (h1 : t < 1) :
    ∀ (i : Nat) (hi : i < (cubicBernstein t).length), 0 < (cubicBernstein t)[i]'hi := by
  intro i hi
  have hs : 0 < (1 : Rat) - t := by grind
  unfold cubicBernstein at hi ⊢
  match i with
  | 0 =>
    change 0 < (1 - t) * (1 - t) * (1 - t)
    exact Rat.mul_pos (Rat.mul_pos hs hs) hs
  | 1 =>
    change 0 < 3 * (1 - t) * (1 - t) * t
    exact Rat.mul_pos (Rat.mul_pos (Rat.mul_pos (by decide) hs) hs) h0
  | 2 =>
    change 0 < 3 * (1 - t) * t * t
    exact Rat.mul_pos (Rat.mul_pos (Rat.mul_pos (by decide) hs) h0) h0
  | 3 =>
    change 0 < t * t * t
    exact Rat.mul_pos (Rat.mul_pos h0 h0) h0
  | n + 4 => simp at hi; omega

/-- Exact convex-hull enclosure for 4-point rational cubic Bézier curves on `t ∈ [0, 1]`. -/
public theorem bezier_cubic_bernstein_convex_hull {pts : List RatCtrlPtModel}
    {box : BezierBox3Model} {t : Rat}
    (hGeom : CtrlNetBoxGeom pts box) (h4 : pts.length = 4) (h0 : 0 ≤ t) (h1 : t ≤ 1) :
    0 < bezierDenom pts (cubicBernstein t) ∧
    (box.xmin : Rat) / (box.scaleDen : Rat) ≤ bezierEvalX pts (cubicBernstein t) ∧
    bezierEvalX pts (cubicBernstein t) ≤ (box.xmax : Rat) / (box.scaleDen : Rat) ∧
    (box.ymin : Rat) / (box.scaleDen : Rat) ≤ bezierEvalY pts (cubicBernstein t) ∧
    bezierEvalY pts (cubicBernstein t) ≤ (box.ymax : Rat) / (box.scaleDen : Rat) ∧
    (box.zmin : Rat) / (box.scaleDen : Rat) ≤ bezierEvalZ pts (cubicBernstein t) ∧
    bezierEvalZ pts (cubicBernstein t) ≤ (box.zmax : Rat) / (box.scaleDen : Rat) :=
  bezier_cert_convex_hull_sound hGeom (by simp [cubicBernstein, h4])
    (cubicBernstein_nonneg h0 h1) (cubicBernstein_exists_pos h0 h1)

/-- Degree-`(3,3)` bicubic tensor-product Bernstein basis has length `16`. -/
public theorem bicubicBernstein_length (u v : Rat) :
    (bicubicBernstein u v).length = 16 := by
  unfold bicubicBernstein cubicBernstein
  simp

private theorem bicubicBernstein_getElem (u v : Rat) (i : Nat)
    (hi : i < (bicubicBernstein u v).length) :
    ∃ (iu iv : Nat) (hu : iu < (cubicBernstein u).length) (hv : iv < (cubicBernstein v).length),
      (bicubicBernstein u v)[i]'hi = (cubicBernstein u)[iu]'hu * (cubicBernstein v)[iv]'hv := by
  have h16 : i < 16 := by rw [bicubicBernstein_length] at hi; exact hi
  refine ⟨i / 4, i % 4, by simp [cubicBernstein]; omega, by simp [cubicBernstein]; omega, ?_⟩
  have hcases : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨
      i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [bicubicBernstein, cubicBernstein]

/-- Degree-`(3,3)` bicubic Bernstein weights are non-negative on `[0, 1]²`. -/
public theorem bicubicBernstein_nonneg {u v : Rat}
    (hu0 : 0 ≤ u) (hu1 : u ≤ 1) (hv0 : 0 ≤ v) (hv1 : v ≤ 1) :
    ∀ (i : Nat) (hi : i < (bicubicBernstein u v).length),
      0 ≤ (bicubicBernstein u v)[i]'hi := by
  intro i hi
  rcases bicubicBernstein_getElem u v i hi with ⟨iu, iv, hu, hv, hEq⟩
  rw [hEq]
  exact Rat.mul_nonneg (cubicBernstein_nonneg hu0 hu1 iu hu)
    (cubicBernstein_nonneg hv0 hv1 iv hv)

/-- At least one degree-`(3,3)` bicubic Bernstein weight is strictly positive on `[0, 1]²`. -/
public theorem bicubicBernstein_exists_pos {u v : Rat}
    (hu0 : 0 ≤ u) (hu1 : u ≤ 1) (hv0 : 0 ≤ v) (hv1 : v ≤ 1) :
    ∃ (j : Nat) (hj : j < (bicubicBernstein u v).length),
      0 < (bicubicBernstein u v)[j]'hj := by
  rcases cubicBernstein_exists_pos hu0 hu1 with ⟨iu, hu, hpu⟩
  rcases cubicBernstein_exists_pos hv0 hv1 with ⟨iv, hv, hpv⟩
  have hiu4 : iu < 4 := by simpa [cubicBernstein] using hu
  have hiv4 : iv < 4 := by simpa [cubicBernstein] using hv
  have hj : 4 * iu + iv < (bicubicBernstein u v).length := by
    rw [bicubicBernstein_length]; omega
  refine ⟨4 * iu + iv, hj, ?_⟩
  rcases bicubicBernstein_getElem u v (4 * iu + iv) hj with ⟨iu', iv', hu', hv', hEq⟩
  have hdiv : (4 * iu + iv) / 4 = iu := by omega
  have hmod : (4 * iu + iv) % 4 = iv := by omega
  have hidx : (bicubicBernstein u v)[4 * iu + iv]'hj =
      (cubicBernstein u)[iu]'hu * (cubicBernstein v)[iv]'hv := by
    have hcasesU : iu = 0 ∨ iu = 1 ∨ iu = 2 ∨ iu = 3 := by omega
    have hcasesV : iv = 0 ∨ iv = 1 ∨ iv = 2 ∨ iv = 3 := by omega
    rcases hcasesU with rfl | rfl | rfl | rfl <;>
      rcases hcasesV with rfl | rfl | rfl | rfl <;>
      simp [bicubicBernstein, cubicBernstein]
  rw [hidx]
  exact Rat.mul_pos hpu hpv

/-- Exact convex-hull enclosure for 16-point degree-`(3,3)` rational tensor-product Bézier
patches (e.g., `R05b` helical gear twist) on `(u, v) ∈ [0, 1]²`. -/
public theorem bezier_bicubic_bernstein_convex_hull {pts : List RatCtrlPtModel}
    {box : BezierBox3Model} {u v : Rat}
    (hGeom : CtrlNetBoxGeom pts box) (h16 : pts.length = 16)
    (hu0 : 0 ≤ u) (hu1 : u ≤ 1) (hv0 : 0 ≤ v) (hv1 : v ≤ 1) :
    0 < bezierDenom pts (bicubicBernstein u v) ∧
    (box.xmin : Rat) / (box.scaleDen : Rat) ≤ bezierEvalX pts (bicubicBernstein u v) ∧
    bezierEvalX pts (bicubicBernstein u v) ≤ (box.xmax : Rat) / (box.scaleDen : Rat) ∧
    (box.ymin : Rat) / (box.scaleDen : Rat) ≤ bezierEvalY pts (bicubicBernstein u v) ∧
    bezierEvalY pts (bicubicBernstein u v) ≤ (box.ymax : Rat) / (box.scaleDen : Rat) ∧
    (box.zmin : Rat) / (box.scaleDen : Rat) ≤ bezierEvalZ pts (bicubicBernstein u v) ∧
    bezierEvalZ pts (bicubicBernstein u v) ≤ (box.zmax : Rat) / (box.scaleDen : Rat) :=
  bezier_cert_convex_hull_sound hGeom (by rw [bicubicBernstein_length, h16])
    (bicubicBernstein_nonneg hu0 hu1 hv0 hv1) (bicubicBernstein_exists_pos hu0 hu1 hv0 hv1)

/-! ## 3. Exact Midpoint de Casteljau Soundness Theorems (`de_casteljau_mid_exact`) -/

/-- Bounded certificate `DeCasteljauMidCertOk` implies pure geometric `DeCasteljauMidGeom`. -/
public theorem deCasteljauMidGeom_of_certOk {c0 c1 c2 c3 midPt : RatCtrlPtModel}
    (h : DeCasteljauMidCertOk c0 c1 c2 c3 midPt) :
    DeCasteljauMidGeom c0 c1 c2 c3 midPt :=
  h.2.2.2.2.2

/-- Exact algebraic equivalence between 3-level recursive homogeneous de Casteljau midpoint
subdivision at `t = 1/2` and cubic Bernstein `[1/8, 3/8, 3/8, 1/8]` evaluation in `ℚ³`. -/
public theorem de_casteljau_mid_eq_bernstein (c0 c1 c2 c3 : RatCtrlPtModel) :
    deCasteljauMidAffine c0 c1 c2 c3 =
      bezierEval3D [c0, c1, c2, c3] (cubicBernstein (1 / 2)) := by
  unfold deCasteljauMidAffine deCasteljauMidHomog homogLerpHalf homogOfCtrl
    bezierEval3D bezierEvalX bezierEvalY bezierEvalZ bezierNumX bezierNumY bezierNumZ
    bezierDenom cubicBernstein
  simp only [List.map_cons, List.map_nil, bezierWeightedSum]
  have hcoord : ∀ a b c d : Rat,
      (((a + b) / 2 + (b + c) / 2) / 2 + ((b + c) / 2 + (c + d) / 2) / 2) / 2 =
      (1 - (1 : Rat) / 2) * (1 - 1 / 2) * (1 - 1 / 2) * a +
        (3 * (1 - 1 / 2) * (1 - 1 / 2) * (1 / 2) * b +
          (3 * (1 - 1 / 2) * (1 / 2) * (1 / 2) * c +
            ((1 / 2) * (1 / 2) * (1 / 2) * d + 0))) := by
    intro a b c d; grind
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> (dsimp only; rw [hcoord, hcoord])

private theorem rat_div_eq_of_cross {a b c d : Int} (hb : 0 < b) (hd : 0 < d)
    (h : a * d = c * b) : (a : Rat) / (b : Rat) = (c : Rat) / (d : Rat) := by
  have hbR : (b : Rat) ≠ 0 := rat_intCast_ne_zero (by omega)
  have hdR : (d : Rat) ≠ 0 := rat_intCast_ne_zero (by omega)
  have hR : (a : Rat) * (d : Rat) = (c : Rat) * (b : Rat) := by
    have := congrArg (fun z : Int => (z : Rat)) h
    simpa [Rat.intCast_mul] using this
  rw [Rat.div_def, Rat.div_def]
  grind

/-- **Exact Midpoint de Casteljau Soundness Theorem (`de_casteljau_mid_exact`):**
`DeCasteljauMidGeom c0 c1 c2 c3 midPt` proves that `midPt` equals BOTH the recursive 3-level
homogeneous de Casteljau midpoint AND the exact rational cubic Bernstein midpoint `C(1/2)` in
`ℚ³`! -/
public theorem de_casteljau_mid_exact {c0 c1 c2 c3 midPt : RatCtrlPtModel}
    (h : DeCasteljauMidGeom c0 c1 c2 c3 midPt) :
    ratCtrlPtAffine midPt = deCasteljauMidAffine c0 c1 c2 c3 ∧
    ratCtrlPtAffine midPt = bezierEval3D [c0, c1, c2, c3] (cubicBernstein (1 / 2)) := by
  rcases h with ⟨hw0, hw1, hw2, hw3, hmw, hx, hy, hz⟩
  have hwSumPos : 0 < c0.w + 3 * c1.w + 3 * c2.w + c3.w := by omega
  have hEqDC : ratCtrlPtAffine midPt = deCasteljauMidAffine c0 c1 c2 c3 := by
    have hqx := rat_div_eq_of_cross hmw hwSumPos hx
    have hqy := rat_div_eq_of_cross hmw hwSumPos hy
    have hqz := rat_div_eq_of_cross hmw hwSumPos hz
    unfold ratCtrlPtAffine deCasteljauMidAffine deCasteljauMidHomog homogLerpHalf homogOfCtrl
    dsimp only
    have hwSumNe : ((c0.w + 3 * c1.w + 3 * c2.w + c3.w : Int) : Rat) ≠ 0 :=
      rat_intCast_ne_zero (by omega)
    have hmwNe : (midPt.w : Rat) ≠ 0 := rat_intCast_ne_zero (by omega)
    have hDenEq :
        ((((c0.w : Rat) + (c1.w : Rat)) / 2 + ((c1.w : Rat) + (c2.w : Rat)) / 2) / 2 +
         (((c1.w : Rat) + (c2.w : Rat)) / 2 + ((c2.w : Rat) + (c3.w : Rat)) / 2) / 2) / 2 =
        ((c0.w + 3 * c1.w + 3 * c2.w + c3.w : Int) : Rat) / 8 := by
      simp only [Rat.intCast_add, Rat.intCast_mul]; grind
    have hNumX :
        ((((c0.wx : Rat) + (c1.wx : Rat)) / 2 + ((c1.wx : Rat) + (c2.wx : Rat)) / 2) / 2 +
         (((c1.wx : Rat) + (c2.wx : Rat)) / 2 + ((c2.wx : Rat) + (c3.wx : Rat)) / 2) / 2) / 2 =
        ((c0.wx + 3 * c1.wx + 3 * c2.wx + c3.wx : Int) : Rat) / 8 := by
      simp only [Rat.intCast_add, Rat.intCast_mul]; grind
    have hNumY :
        ((((c0.wy : Rat) + (c1.wy : Rat)) / 2 + ((c1.wy : Rat) + (c2.wy : Rat)) / 2) / 2 +
         (((c1.wy : Rat) + (c2.wy : Rat)) / 2 + ((c2.wy : Rat) + (c3.wy : Rat)) / 2) / 2) / 2 =
        ((c0.wy + 3 * c1.wy + 3 * c2.wy + c3.wy : Int) : Rat) / 8 := by
      simp only [Rat.intCast_add, Rat.intCast_mul]; grind
    have hNumZ :
        ((((c0.wz : Rat) + (c1.wz : Rat)) / 2 + ((c1.wz : Rat) + (c2.wz : Rat)) / 2) / 2 +
         (((c1.wz : Rat) + (c2.wz : Rat)) / 2 + ((c2.wz : Rat) + (c3.wz : Rat)) / 2) / 2) / 2 =
        ((c0.wz + 3 * c1.wz + 3 * c2.wz + c3.wz : Int) : Rat) / 8 := by
      simp only [Rat.intCast_add, Rat.intCast_mul]; grind
    rw [hDenEq, hNumX, hNumY, hNumZ]
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · rw [hqx]; rw [Rat.div_def, Rat.div_def, Rat.div_def, Rat.div_def]; grind
    · rw [hqy]; rw [Rat.div_def, Rat.div_def, Rat.div_def, Rat.div_def]; grind
    · rw [hqz]; rw [Rat.div_def, Rat.div_def, Rat.div_def, Rat.div_def]; grind
  exact ⟨hEqDC, hEqDC.trans (de_casteljau_mid_eq_bernstein c0 c1 c2 c3)⟩

/-! ## 4. Rational `C^0` + `G^1` Cubic Join Soundness (`bezier_c1_join_sound`) -/

/-- Bounded certificate `BezierC1JoinCertOk` implies pure geometric `BezierC1JoinGeom`. -/
public theorem bezierC1JoinGeom_of_certOk {a2 a3 b0 b1 : RatCtrlPtModel}
    (h : BezierC1JoinCertOk a2 a3 b0 b1) : BezierC1JoinGeom a2 a3 b0 b1 :=
  h.2.2.2.2

private theorem g1_coord_eq {wa wb normSq dot ta tb : Rat}
    (hwa : wa ≠ 0) (hwb : wb ≠ 0) (hn : normSq ≠ 0)
    (hlag : normSq * tb = dot * ta) :
    (3 : Rat) / (wb * wb) * tb =
      ((wa * wa) / (wb * wb) * (dot / normSq)) * ((3 : Rat) / (wa * wa) * ta) := by
  have htb : tb = (dot / normSq) * ta := by
    rw [Rat.div_def]
    have := congrArg (normSq⁻¹ * ·) hlag
    grind
  rw [htb]
  simp only [Rat.div_def]
  grind

/-- **Exact Rational `C^0` + `G^1` Join Soundness Theorem (`bezier_c1_join_sound`):**
`BezierC1JoinGeom a2 a3 b0 b1` proves:
1. Exact rational `C^0` position closure `ratCtrlPtAffine a3 = ratCtrlPtAffine b0`, AND
2. Exact rational `G^1` positive tangent collinearity: `cubicDerivEndQ a2 a3 ≠ (0, 0, 0)` and
   there exists a strictly positive rational scale `κ > 0` such that
   `cubicDerivStartQ b0 b1 = κ • cubicDerivEndQ a2 a3`! -/
public theorem bezier_c1_join_sound {a2 a3 b0 b1 : RatCtrlPtModel}
    (h : BezierC1JoinGeom a2 a3 b0 b1) :
    ratCtrlPtAffine a3 = ratCtrlPtAffine b0 ∧
    ∃ (κ : Rat), 0 < κ ∧
      cubicDerivEndQ a2 a3 ≠ (0, 0, 0) ∧
      cubicDerivStartQ b0 b1 =
        (κ * (cubicDerivEndQ a2 a3).1,
         κ * (cubicDerivEndQ a2 a3).2.1,
         κ * (cubicDerivEndQ a2 a3).2.2) := by
  rcases h with ⟨ha2w, ha3w, hb0w, hb1w, hcx, hcy, hcz, hcrX, hcrY, hcrZ, hDot⟩
  have hC0 : ratCtrlPtAffine a3 = ratCtrlPtAffine b0 := by
    unfold ratCtrlPtAffine
    exact Prod.ext (rat_div_eq_of_cross ha3w hb0w hcx)
      (Prod.ext (rat_div_eq_of_cross ha3w hb0w hcy) (rat_div_eq_of_cross ha3w hb0w hcz))
  let tax : Int := a2.w * a3.wx - a3.w * a2.wx
  let tay : Int := a2.w * a3.wy - a3.w * a2.wy
  let taz : Int := a2.w * a3.wz - a3.w * a2.wz
  let tbx : Int := b0.w * b1.wx - b1.w * b0.wx
  let tby : Int := b0.w * b1.wy - b1.w * b0.wy
  let tbz : Int := b0.w * b1.wz - b1.w * b0.wz
  change tay * tbz - taz * tby = 0 at hcrX
  change taz * tbx - tax * tbz = 0 at hcrY
  change tax * tby - tay * tbx = 0 at hcrZ
  change 0 < tax * tbx + tay * tby + taz * tbz at hDot
  have hSqPos : ∀ z : Int, z ≠ 0 → 0 < z * z := by
    intro z hz
    by_cases hp : 0 < z
    · exact Int.mul_pos hp hp
    · have hn : 0 < -z := by omega
      have h := Int.mul_pos hn hn
      grind
  have hSqNn : ∀ z : Int, 0 ≤ z * z := by
    intro z
    by_cases hz : z = 0
    · subst hz; decide
    · exact Int.le_of_lt (hSqPos z hz)
  have hTaSqPos : 0 < tax * tax + tay * tay + taz * taz := by
    by_cases hx0 : tax = 0
    · by_cases hy0 : tay = 0
      · by_cases hz0 : taz = 0
        · simp [hx0, hy0, hz0] at hDot
        · have := hSqPos taz hz0
          simp [hx0, hy0]; exact this
      · have := hSqPos tay hy0
        have := hSqNn taz
        simp [hx0]; omega
    · have := hSqPos tax hx0
      have := hSqNn tay
      have := hSqNn taz
      omega
  let dotI : Int := tax * tbx + tay * tby + taz * tbz
  let normSqI : Int := tax * tax + tay * tay + taz * taz
  let lam : Rat := (dotI : Rat) / (normSqI : Rat)
  let κ : Rat := ((a3.w : Rat) * (a3.w : Rat)) / ((b0.w : Rat) * (b0.w : Rat)) * lam
  have ha2R : (0 : Rat) < (a2.w : Rat) := rat_intCast_pos ha2w
  have ha3R : (0 : Rat) < (a3.w : Rat) := rat_intCast_pos ha3w
  have hb0R : (0 : Rat) < (b0.w : Rat) := rat_intCast_pos hb0w
  have hb1R : (0 : Rat) < (b1.w : Rat) := rat_intCast_pos hb1w
  have hDotR : (0 : Rat) < (dotI : Rat) := rat_intCast_pos hDot
  have hNormR : (0 : Rat) < (normSqI : Rat) := rat_intCast_pos hTaSqPos
  have hLamPos : 0 < lam := rat_div_pos hDotR hNormR
  have hRatioPos : 0 < ((a3.w : Rat) * (a3.w : Rat)) / ((b0.w : Rat) * (b0.w : Rat)) :=
    rat_div_pos (Rat.mul_pos ha3R ha3R) (Rat.mul_pos hb0R hb0R)
  have hKappaPos : 0 < κ := Rat.mul_pos hRatioPos hLamPos
  have hLagX : normSqI * tbx = dotI * tax := by
    dsimp only [normSqI, dotI]; grind
  have hLagY : normSqI * tby = dotI * tay := by
    dsimp only [normSqI, dotI]; grind
  have hLagZ : normSqI * tbz = dotI * taz := by
    dsimp only [normSqI, dotI]; grind
  have hDerivEnd :
      cubicDerivEndQ a2 a3 =
        (3 / ((a3.w : Rat) * (a3.w : Rat)) * (tax : Rat),
         3 / ((a3.w : Rat) * (a3.w : Rat)) * (tay : Rat),
         3 / ((a3.w : Rat) * (a3.w : Rat)) * (taz : Rat)) := by
    unfold cubicDerivEndQ ratCtrlPtAffine
    have ha2Ne : (a2.w : Rat) ≠ 0 := Rat.ne_of_gt ha2R
    have ha3Ne : (a3.w : Rat) ≠ 0 := Rat.ne_of_gt ha3R
    dsimp only [tax, tay, taz]
    simp only [Rat.intCast_sub, Rat.intCast_mul]
    refine Prod.ext ?_ (Prod.ext ?_ ?_) <;>
      (rw [Rat.div_def, Rat.div_def, Rat.div_def, Rat.div_def]; grind)
  have hDerivStart :
      cubicDerivStartQ b0 b1 =
        (3 / ((b0.w : Rat) * (b0.w : Rat)) * (tbx : Rat),
         3 / ((b0.w : Rat) * (b0.w : Rat)) * (tby : Rat),
         3 / ((b0.w : Rat) * (b0.w : Rat)) * (tbz : Rat)) := by
    unfold cubicDerivStartQ ratCtrlPtAffine
    have hb0Ne : (b0.w : Rat) ≠ 0 := Rat.ne_of_gt hb0R
    have hb1Ne : (b1.w : Rat) ≠ 0 := Rat.ne_of_gt hb1R
    dsimp only [tbx, tby, tbz]
    simp only [Rat.intCast_sub, Rat.intCast_mul]
    refine Prod.ext ?_ (Prod.ext ?_ ?_) <;>
      (rw [Rat.div_def, Rat.div_def, Rat.div_def, Rat.div_def]; grind)
  have hEndNe : cubicDerivEndQ a2 a3 ≠ (0, 0, 0) := by
    rw [hDerivEnd]
    intro h0
    have h1 := congrArg Prod.fst h0
    have h2 := congrArg (fun p => p.2.1) h0
    have h3 := congrArg (fun p => p.2.2) h0
    dsimp only at h1 h2 h3
    have ha3Ne : (a3.w : Rat) ≠ 0 := Rat.ne_of_gt ha3R
    have hScaleNe : (3 : Rat) / ((a3.w : Rat) * (a3.w : Rat)) ≠ 0 := by
      rw [Rat.div_def]; grind
    have htx0 : (tax : Rat) = 0 := by grind
    have hty0 : (tay : Rat) = 0 := by grind
    have htz0 : (taz : Rat) = 0 := by grind
    have hix0 : tax = 0 := Rat.intCast_inj.mp (by simpa using htx0)
    have hiy0 : tay = 0 := Rat.intCast_inj.mp (by simpa using hty0)
    have hiz0 : taz = 0 := Rat.intCast_inj.mp (by simpa using htz0)
    simp [hix0, hiy0, hiz0] at hTaSqPos
  have hLagXR : (normSqI : Rat) * (tbx : Rat) = (dotI : Rat) * (tax : Rat) := by
    have := congrArg (fun z : Int => (z : Rat)) hLagX
    simpa [Rat.intCast_mul] using this
  have hLagYR : (normSqI : Rat) * (tby : Rat) = (dotI : Rat) * (tay : Rat) := by
    have := congrArg (fun z : Int => (z : Rat)) hLagY
    simpa [Rat.intCast_mul] using this
  have hLagZR : (normSqI : Rat) * (tbz : Rat) = (dotI : Rat) * (taz : Rat) := by
    have := congrArg (fun z : Int => (z : Rat)) hLagZ
    simpa [Rat.intCast_mul] using this
  have ha3Ne : (a3.w : Rat) ≠ 0 := Rat.ne_of_gt ha3R
  have hb0Ne : (b0.w : Rat) ≠ 0 := Rat.ne_of_gt hb0R
  have hNormNe : (normSqI : Rat) ≠ 0 := Rat.ne_of_gt hNormR
  have hG1 :
      cubicDerivStartQ b0 b1 =
        (κ * (cubicDerivEndQ a2 a3).1,
         κ * (cubicDerivEndQ a2 a3).2.1,
         κ * (cubicDerivEndQ a2 a3).2.2) := by
    rw [hDerivStart, hDerivEnd]
    dsimp only [κ, lam]
    exact Prod.ext (g1_coord_eq ha3Ne hb0Ne hNormNe hLagXR)
      (Prod.ext (g1_coord_eq ha3Ne hb0Ne hNormNe hLagYR)
        (g1_coord_eq ha3Ne hb0Ne hNormNe hLagZR))
  exact ⟨hC0, κ, hKappaPos, hEndNe, hG1⟩

/-! ## 5. `R08` Hourglass Lathe Pinch-Guard Soundness (`lathe_pinch_guard_sound`) -/

private theorem weightedSum_nonneg_int :
    ∀ (vs : List Int) (bs : List Rat),
      vs.length = bs.length →
      (∀ (i : Nat) (hi : i < vs.length), 0 ≤ vs[i]'hi) →
      (∀ (i : Nat) (hi : i < bs.length), 0 ≤ bs[i]'hi) →
      0 ≤ bezierWeightedSum vs bs
  | [], [], _, _, _ => by simp [bezierWeightedSum]
  | v :: vs, b :: bs, hlen, hv, hb => by
      simp only [bezierWeightedSum]
      have hv0 : (0 : Rat) ≤ (v : Rat) := rat_intCast_nonneg (hv 0 (by simp))
      have hb0 : 0 ≤ b := hb 0 (by simp)
      have hterm : 0 ≤ b * (v : Rat) := Rat.mul_nonneg hb0 hv0
      have hrest : 0 ≤ bezierWeightedSum vs bs :=
        weightedSum_nonneg_int vs bs (by simpa using hlen)
          (fun i hi => hv (i + 1) (by simpa using hi))
          (fun i hi => hb (i + 1) (by simpa using hi))
      grind
  | [], _ :: _, hlen, _, _ => by simp at hlen
  | _ :: _, [], hlen, _, _ => by simp at hlen

private theorem weightedSum_pos_at_index :
    ∀ (vs : List Int) (bs : List Rat),
      vs.length = bs.length →
      (∀ (i : Nat) (hi : i < vs.length), 0 ≤ vs[i]'hi) →
      (∀ (i : Nat) (hi : i < bs.length), 0 ≤ bs[i]'hi) →
      (∃ (j : Nat) (hj1 : j < vs.length) (hj2 : j < bs.length),
        0 < vs[j]'hj1 ∧ 0 < bs[j]'hj2) →
      0 < bezierWeightedSum vs bs
  | [], [], _, _, _, ⟨_, hj1, _, _⟩ => by simp at hj1
  | v :: vs, b :: bs, hlen, hv, hb, ⟨j, hj1, hj2, hvPos, hbPos⟩ => by
      simp only [bezierWeightedSum]
      have hv0 : (0 : Rat) ≤ (v : Rat) := rat_intCast_nonneg (hv 0 (by simp))
      have hb0 : 0 ≤ b := hb 0 (by simp)
      cases j with
      | zero =>
        have hvp : (0 : Rat) < (v : Rat) := rat_intCast_pos (by simpa using hvPos)
        have hbp : 0 < b := by simpa using hbPos
        have hterm : 0 < b * (v : Rat) := Rat.mul_pos hbp hvp
        have hrest : 0 ≤ bezierWeightedSum vs bs :=
          weightedSum_nonneg_int vs bs (by simpa using hlen)
            (fun i hi => hv (i + 1) (by simpa using hi))
            (fun i hi => hb (i + 1) (by simpa using hi))
        grind
      | succ k =>
        have hterm : 0 ≤ b * (v : Rat) := Rat.mul_nonneg hb0 hv0
        have hrest : 0 < bezierWeightedSum vs bs :=
          weightedSum_pos_at_index vs bs (by simpa using hlen)
            (fun i hi => hv (i + 1) (by simpa using hi))
            (fun i hi => hb (i + 1) (by simpa using hi))
            ⟨k, by simpa using hj1, by simpa using hj2, by simpa using hvPos, by simpa using hbPos⟩
        grind
  | [], _ :: _, hlen, _, _, _ => by simp at hlen
  | _ :: _, [], hlen, _, _, _ => by simp at hlen

/-- **Exact `R08` Hourglass Lathe Pinch-Guard Soundness Theorem (`lathe_pinch_guard_sound`):**
1. `LatheProfileRegular pts` (return code `1`) proves ALL control points have `w_i > 0` and
   `r_i = wx_i / w_i ≥ 0`, ALL interior control points `0 < i < n - 1` have strictly positive
   radius `r_i > 0`, AND for ANY strictly positive basis `bs` of length `pts.length` (e.g.,
   Bernstein polynomials of any degree `d ≥ 1` on `(0, 1)`, including `n = 2` linear and `n = 4`
   cubic meridians — ZERO `3 ≤ pts.length` restriction!), the rational meridian radius satisfies
   `r(t) > 0` (zero interior pinch!).
2. `LatheProfilePinch pts` (return code `2`) proves ALL control points have `w_i > 0` and
   `r_i ≥ 0`, AND there EXISTS an interior control point `0 < i < n - 1` with `r_i = 0`! -/
public theorem lathe_pinch_guard_sound (pts : List RatCtrlPtModel) :
    (LatheProfileRegular pts →
      (∀ (i : Nat) (hi : i < pts.length),
        0 < (pts[i]'hi).w ∧ 0 ≤ (ratCtrlPtAffine (pts[i]'hi)).1) ∧
      (∀ (i : Nat) (hi : i < pts.length),
        0 < i → i + 1 < pts.length → 0 < (ratCtrlPtAffine (pts[i]'hi)).1) ∧
      (∀ (bs : List Rat),
        bs.length = pts.length →
        (∀ (i : Nat) (hi : i < bs.length), 0 < bs[i]'hi) →
        0 < bezierDenom pts bs ∧ 0 < bezierEvalX pts bs)) ∧
    (LatheProfilePinch pts →
      (∀ (i : Nat) (hi : i < pts.length),
        0 < (pts[i]'hi).w ∧ 0 ≤ (ratCtrlPtAffine (pts[i]'hi)).1) ∧
      (∃ (i : Nat) (hi : i < pts.length),
        0 < i ∧ i + 1 < pts.length ∧ (ratCtrlPtAffine (pts[i]'hi)).1 = 0)) := by
  constructor
  · rintro ⟨⟨hGe2, hAll, hNonCol2⟩, hInt⟩
    refine ⟨fun i hi => ?_, fun i hi h0 h1 => ?_, fun bs hLen hBp => ?_⟩
    · rcases hAll i hi with ⟨hw, hr⟩
      have hwPos : 0 < (pts[i]'hi).w := by unfold inBezierWeight at hw; omega
      have hrNn : 0 ≤ (pts[i]'hi).wx := by unfold inLatheRadius at hr; omega
      exact ⟨hwPos, rat_div_nonneg (rat_intCast_nonneg hrNn) (rat_intCast_pos hwPos)⟩
    · rcases hAll i hi with ⟨hw, _⟩
      have hwPos : 0 < (pts[i]'hi).w := by unfold inBezierWeight at hw; omega
      have hrPos : 0 < (pts[i]'hi).wx := hInt i hi h0 h1
      exact rat_div_pos (rat_intCast_pos hrPos) (rat_intCast_pos hwPos)
    · have hBn : ∀ (i : Nat) (hi : i < bs.length), 0 ≤ bs[i]'hi :=
        fun i hi => Rat.le_of_lt (hBp i hi)
      have hExPosR : ∃ (j : Nat) (hj : j < pts.length), 0 < (pts[j]'hj).wx := by
        by_cases hEq2 : pts.length = 2
        · exact hNonCol2 hEq2
        · exact ⟨1, by omega, hInt 1 (by omega) (by omega) (by omega)⟩
      rcases hExPosR with ⟨j, hjP, hjRpos⟩
      have hjB : j < bs.length := by omega
      have hDenPos : 0 < bezierDenom pts bs := by
        unfold bezierDenom
        refine weightedSum_pos_of_exists (pts.map RatCtrlPtModel.w) bs
          (by simp [hLen]) (fun i hi => ?_) hBn ⟨j, hjB, hBp j hjB⟩
        have hi' : i < pts.length := by simpa using hi
        have hw := (hAll i hi').1
        simpa using (by unfold inBezierWeight at hw; omega : 0 < (pts[i]'hi').w)
      have hNumPos : 0 < bezierNumX pts bs := by
        unfold bezierNumX
        refine weightedSum_pos_at_index (pts.map RatCtrlPtModel.wx) bs
          (by simp [hLen]) (fun i hi => ?_) hBn
          ⟨j, by simpa using hjP, hjB, by simpa using hjRpos, hBp j hjB⟩
        have hi' : i < pts.length := by simpa using hi
        have hr := (hAll i hi').2
        simpa using (by unfold inLatheRadius at hr; omega : 0 ≤ (pts[i]'hi').wx)
      exact ⟨hDenPos, rat_div_pos hNumPos hDenPos⟩
  · rintro ⟨⟨_, hAll, _⟩, ⟨i, hi, h0, h1, hwx0⟩⟩
    refine ⟨fun k hk => ?_, ⟨i, hi, h0, h1, ?_⟩⟩
    · rcases hAll k hk with ⟨hw, hr⟩
      have hwPos : 0 < (pts[k]'hk).w := by unfold inBezierWeight at hw; omega
      have hrNn : 0 ≤ (pts[k]'hk).wx := by unfold inLatheRadius at hr; omega
      exact ⟨hwPos, rat_div_nonneg (rat_intCast_nonneg hrNn) (rat_intCast_pos hwPos)⟩
    · unfold ratCtrlPtAffine
      dsimp only
      rw [hwx0]; grind

/-- Both linear Bernstein weights `[1 - t, t]` are strictly positive on `(0, 1)`. -/
public theorem linearBernstein_all_pos {t : Rat} (h0 : 0 < t) (h1 : t < 1) :
    ∀ (i : Nat) (hi : i < (linearBernstein t).length), 0 < (linearBernstein t)[i]'hi := by
  intro i hi
  unfold linearBernstein at hi ⊢
  match i with
  | 0 => change 0 < (1 : Rat) - t; grind
  | 1 => exact h0
  | n + 2 => simp at hi; omega

/-- Corollary for 2-point linear meridians (`pts.length = 2`): `LatheProfileRegular pts`
guarantees strictly positive rational radius `r(t) > 0` for EVERY interior parameter `t ∈ (0, 1)`
(collapsed on-axis segments `r_0 = r_1 = 0` are rejected fail-closed with `0`)! -/
public theorem lathe_linear_no_interior_pinch {pts : List RatCtrlPtModel} {t : Rat}
    (hReg : LatheProfileRegular pts) (h2 : pts.length = 2) (h0 : 0 < t) (h1 : t < 1) :
    0 < bezierDenom pts (linearBernstein t) ∧ 0 < bezierEvalX pts (linearBernstein t) :=
  (lathe_pinch_guard_sound pts).1 hReg |>.2.2 (linearBernstein t)
    (by simp [linearBernstein, h2])
    (linearBernstein_all_pos h0 h1)

/-- Corollary for cubic Bézier meridians (`pts.length = 4`): `LatheProfileRegular pts` guarantees
strictly positive rational radius `r(t) > 0` for EVERY interior parameter `t ∈ (0, 1)` (even when
either endpoint is a valid pole `r_0 = 0` or `r_3 = 0`)! -/
public theorem lathe_cubic_no_interior_pinch {pts : List RatCtrlPtModel} {t : Rat}
    (hReg : LatheProfileRegular pts) (h4 : pts.length = 4) (h0 : 0 < t) (h1 : t < 1) :
    0 < bezierDenom pts (cubicBernstein t) ∧ 0 < bezierEvalX pts (cubicBernstein t) :=
  (lathe_pinch_guard_sound pts).1 hReg |>.2.2 (cubicBernstein t)
    (by simp [cubicBernstein, h4])
    (cubicBernstein_all_pos h0 h1)

/-! ## 6. `R03` Fail-Closed Transcendental Helix Gate (`helix_rational_guard_fail_closed`) -/

/-- **Exact `R03` Fail-Closed Transcendental Helix Gate Theorem
(`helix_rational_guard_fail_closed`):**
Exact dichotomy between transcendental constant-pitch circular helices (which MUST fail closed
with `0`) and algebraic admissible sweeps (pure revolve, pure extrude, on-axis, or exact rational
stereographic twist as in `R05b`). -/
public theorem helix_rational_guard_fail_closed (h : HelixGuardModel) :
    (IsTranscendentalHelix h ↔ ¬ IsAlgebraicAdmissible h) ∧
    (IsAlgebraicAdmissible h ↔ ¬ IsTranscendentalHelix h) ∧
    (h.pitchNz = 0 → IsAlgebraicAdmissible h) ∧
    (h.sweepNz = 0 → IsAlgebraicAdmissible h) ∧
    (h.radiusPos = 0 → IsAlgebraicAdmissible h) ∧
    (h.constPitch = 0 → IsAlgebraicAdmissible h) := by
  unfold IsTranscendentalHelix IsAlgebraicAdmissible
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · constructor
    · rintro ⟨h1, h2, h3, h4⟩ (h0 | h0 | h0 | h0) <;> contradiction
    · intro hnot
      exact ⟨fun h0 => hnot (Or.inl h0),
             fun h0 => hnot (Or.inr (Or.inl h0)),
             fun h0 => hnot (Or.inr (Or.inr (Or.inl h0))),
             fun h0 => hnot (Or.inr (Or.inr (Or.inr h0)))⟩
  · constructor
    · rintro (h0 | h0 | h0 | h0) ⟨h1, h2, h3, h4⟩ <;> contradiction
    · intro hnot
      by_cases h1 : h.sweepNz = 0
      · exact Or.inl h1
      · by_cases h2 : h.pitchNz = 0
        · exact Or.inr (Or.inl h2)
        · by_cases h3 : h.radiusPos = 0
          · exact Or.inr (Or.inr (Or.inl h3))
          · by_cases h4 : h.constPitch = 0
            · exact Or.inr (Or.inr (Or.inr h4))
            · exact absurd ⟨h1, h2, h3, h4⟩ hnot
  · intro h0; exact Or.inr (Or.inl h0)
  · intro h0; exact Or.inl h0
  · intro h0; exact Or.inr (Or.inr (Or.inl h0))
  · intro h0; exact Or.inr (Or.inr (Or.inr h0))

/-! ## 7. `<= std3` Compile-Time Axiom Guards -/

#assert_std3 ctrlNetBoxGeom_of_certOk
#assert_std3 bezier_cert_convex_hull_sound
#assert_std3 cubicBernstein_nonneg
#assert_std3 cubicBernstein_sum_one
#assert_std3 cubicBernstein_exists_pos
#assert_std3 cubicBernstein_all_pos
#assert_std3 bezier_cubic_bernstein_convex_hull
#assert_std3 bicubicBernstein_length
#assert_std3 bicubicBernstein_nonneg
#assert_std3 bicubicBernstein_exists_pos
#assert_std3 bezier_bicubic_bernstein_convex_hull
#assert_std3 deCasteljauMidGeom_of_certOk
#assert_std3 de_casteljau_mid_eq_bernstein
#assert_std3 de_casteljau_mid_exact
#assert_std3 bezierC1JoinGeom_of_certOk
#assert_std3 bezier_c1_join_sound
#assert_std3 lathe_pinch_guard_sound
#assert_std3 linearBernstein_all_pos
#assert_std3 lathe_linear_no_interior_pinch
#assert_std3 lathe_cubic_no_interior_pinch
#assert_std3 helix_rational_guard_fail_closed

end LeanQbe.T.Examples.BRep.Proofs
