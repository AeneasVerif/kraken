/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Clipper2.Ref.Core
public import LeanQbe.T.Examples.Clipper2.Ref.Offset
import Init.Omega


/-!
  LeanQbe.T.Examples.Clipper2.Proofs.OffsetMath: Machine-checked correctness proofs for
  `LeanQbe.T.Examples.Clipper2.Ref.Offset`.
  Proves:
  1. `doMiterQ_equidistant_both_lines`: exact miter vertex lies at signed distance `delta`
     from BOTH incident offset lines.
  2. `tangentChord_normSq_formula`, `tangentChord_dist_ge_R`, `tangentChord_le_R_plus_tol`:
     EVERY point on our tangent-circumscribed `DoRound` chord (Fix O2 / #1105) lies at
     distance `∈ [R, R + arcTol]` from the vertex (tangent at midpoint, never dipping inside `R`).
  3. `inscribedChord_midpoint_below_R`: proves original Clipper2's inscribed chord dips strictly
     inside circle `C(0, R)` whenever `s ≠ 0` (exact cause of Issue #1105).
  4. `concaveStripCorner_inside_next_disk`: proves the Concave Strip Containment Lemma
     showing edge strip corner `v1 + R*n0` has squared distance `< R²` from `v2` whenever
     `0 < L < 2*R*sin θ`, so Fix O2 mathematically prevents it from poking outside `DoRound(v2)`.
  5. `cleanHoleWinding_no_outer_leak` & `cleanHoleWinding_inside_outer_iff`: proves Fix O3 (#1110)
     makes it impossible for ANY shrinking or over-shrunk hole to create spurious solid artifacts
     outside the offset outer contour, while carving all holes faithfully inside it.
  6. `issue1110_uncleaned_leaks_fixed_clean`: concrete proof on Issue #1110's coordinates.
  7. `issue1087_zcbOrig_suppresses` & `zcbFixed_spec`: proves Fix O1 (#1087) never suppresses
     user `zCallback64_`, preserves `(ip.x, ip.y)`, and matches `zcbOrig` when no callback is set.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Clipper2.Proofs

open LeanQbe.T.Examples.Clipper2.Ref

public section

private theorem rat_sq_nonneg (a : Rat) : 0 ≤ a * a := by
  by_cases h : 0 ≤ a
  · exact Rat.mul_nonneg h h
  · have hlt : a < 0 := Rat.not_le.mp h
    have hneg : 0 ≤ -a := by
      have := (Rat.lt_iff_sub_pos a 0).mp hlt
      have heq : 0 - a = -a := by grind
      rw [heq] at this
      exact Rat.le_of_lt this
    have hmul := Rat.mul_nonneg hneg hneg
    have heq : (-a) * (-a) = a * a := by grind
    rwa [heq] at hmul

private theorem rat_sq_pos_of_ne_zero {a : Rat} (ha : a ≠ 0) : 0 < a * a := by
  have hge := rat_sq_nonneg a
  by_cases h0 : a * a = 0
  · exfalso
    rcases Rat.mul_eq_zero.mp h0 with h | h <;> exact ha h
  · exact Rat.not_le.mp fun hle => h0 (Rat.le_antisymm hle hge)

private theorem rat_div_cancel {a b : Rat} (hb : b ≠ 0) : (a / b) * b = a := by
  rw [Rat.div_def, Rat.mul_assoc, Rat.inv_mul_cancel _ hb, Rat.mul_one]

private theorem rat_mul_div_cancel {a b : Rat} (hb : b ≠ 0) : b * (a / b) = a := by
  rw [Rat.mul_comm, rat_div_cancel hb]

private theorem rat_le_of_mul_le_mul_pos {a b c : Rat} (hc : 0 < c) (h : a * c ≤ b * c) :
    a ≤ b := by
  by_cases hab : a ≤ b
  · exact hab
  · exfalso
    have hba : b < a := Rat.not_le.mp hab
    have hpos : 0 < (a - b) * c := Rat.mul_pos ((Rat.lt_iff_sub_pos b a).mp hba) hc
    have hsub : (a - b) * c = a * c - b * c := by grind
    rw [hsub] at hpos
    have hlt : b * c < a * c := (Rat.lt_iff_sub_pos (b * c) (a * c)).mpr hpos
    exact (Rat.not_lt.mpr h) hlt

private theorem rat_mul_le_mul_of_nonneg_right {a b c : Rat} (h : a ≤ b) (hc : 0 ≤ c) :
    a * c ≤ b * c := by
  have h1 : 0 ≤ b - a := (Rat.le_iff_sub_nonneg a b).mp h
  have h2 : 0 ≤ (b - a) * c := Rat.mul_nonneg h1 hc
  have heq : (b - a) * c = b * c - a * c := by grind
  rw [heq] at h2
  exact (Rat.le_iff_sub_nonneg (a * c) (b * c)).mpr h2

private theorem rat_mul_le_mul_of_nonneg_left {a b c : Rat} (h : a ≤ b) (hc : 0 ≤ c) :
    c * a ≤ c * b := by
  rw [Rat.mul_comm c a, Rat.mul_comm c b]
  exact rat_mul_le_mul_of_nonneg_right h hc

/--
  1. **Miter Equidistance Theorem**:
  For any two unit normals `nk, nj` (`|nk|² = |nj|² = 1`) not opposite (`nk · nj + 1 ≠ 0`),
  the miter point `M = doMiterQ v nk nj delta` satisfies `(M - v) · nk = delta` AND
  `(M - v) · nj = delta`.
-/
theorem doMiterQ_equidistant_both_lines (v nk nj : VecQ) (delta : Rat)
    (hnk : nk.normSq = 1) (hnj : nj.normSq = 1) (hno : nk.dot nj + 1 ≠ 0) :
    let M := doMiterQ v nk nj delta
    (M.sub v).dot nk = delta ∧ (M.sub v).dot nj = delta := by
  unfold doMiterQ VecQ.sub VecQ.add VecQ.scale VecQ.dot VecQ.normSq at *
  dsimp only
  constructor
  · have h1 :
        (v.x + delta / (nk.x * nj.x + nk.y * nj.y + 1) * (nk.x + nj.x) - v.x) * nk.x +
        (v.y + delta / (nk.x * nj.x + nk.y * nj.y + 1) * (nk.y + nj.y) - v.y) * nk.y =
        (delta / (nk.x * nj.x + nk.y * nj.y + 1)) *
        ((nk.x * nk.x + nk.y * nk.y) + (nk.x * nj.x + nk.y * nj.y)) := by grind
    rw [h1, hnk]
    have h2 : (1 : Rat) + (nk.x * nj.x + nk.y * nj.y) =
        nk.x * nj.x + nk.y * nj.y + 1 := by grind
    rw [h2]
    exact rat_div_cancel hno
  · have h1 :
        (v.x + delta / (nk.x * nj.x + nk.y * nj.y + 1) * (nk.x + nj.x) - v.x) * nj.x +
        (v.y + delta / (nk.x * nj.x + nk.y * nj.y + 1) * (nk.y + nj.y) - v.y) * nj.y =
        (delta / (nk.x * nj.x + nk.y * nj.y + 1)) *
        ((nj.x * nj.x + nj.y * nj.y) + (nk.x * nj.x + nk.y * nj.y)) := by grind
    rw [h1, hnj]
    have h2 : (1 : Rat) + (nk.x * nj.x + nk.y * nj.y) =
        nk.x * nj.x + nk.y * nj.y + 1 := by grind
    rw [h2]
    exact rat_div_cancel hno

/--
  2a. **Exact Norm-Squared Identity for Tangent-Circumscribed Chord (Fix O2 / #1105)**:
  For ANY unit bisector `u0`, radius `R`, half-angle `(c, s)` with `c ≠ 0`, and ANY parameter `t`:
    `|lerpQ P_- P_+ t|² = R² + ((2t - 1) * R * s / c)²`.
-/
theorem tangentChord_normSq_formula (u0 : VecQ) (R c s t : Rat)
    (hu : u0.normSq = 1) (hc : c ≠ 0) :
    (lerpQ (tangentChordLeft u0 R c s) (tangentChordRight u0 R c s) t).normSq =
      R * R + ((2 * t - 1) * R * s / c) * ((2 * t - 1) * R * s / c) := by
  unfold lerpQ tangentChordLeft tangentChordRight
    VecQ.add VecQ.sub VecQ.scale VecQ.perpCCW VecQ.normSq at *
  dsimp only
  -- Multiply both sides by c² ≠ 0 to clear denominators cleanly.
  have hc2 : c * c ≠ 0 := fun h => by rcases Rat.mul_eq_zero.mp h with h1 | h1 <;> exact hc h1
  have hrc : (R / c) * c = R := rat_div_cancel hc
  have hsc : ((2 * t - 1) * R * s / c) * c = (2 * t - 1) * R * s := rat_div_cancel hc
  let px := (1 - t) * (R / c * (c * u0.x - s * -u0.y)) +
            t * (R / c * (c * u0.x + s * -u0.y))
  let py := (1 - t) * (R / c * (c * u0.y - s * u0.x)) +
            t * (R / c * (c * u0.y + s * u0.x))
  change px * px + py * py =
      R * R + ((2 * t - 1) * R * s / c) * ((2 * t - 1) * R * s / c)
  have hL1 : px * c = R * c * u0.x - (2 * t - 1) * R * s * u0.y := by
    have ha : px * c =
        ((R / c) * c) * ((1 - t) * (c * u0.x - s * -u0.y) + t * (c * u0.x + s * -u0.y)) := by
      dsimp only [px]; grind
    rw [ha, hrc]; grind
  have hL2 : py * c = R * c * u0.y + (2 * t - 1) * R * s * u0.x := by
    have ha : py * c =
        ((R / c) * c) * ((1 - t) * (c * u0.y - s * u0.x) + t * (c * u0.y + s * u0.x)) := by
      dsimp only [py]; grind
    rw [ha, hrc]; grind
  have heq :
      (px * px + py * py) * (c * c) =
      (R * R + ((2 * t - 1) * R * s / c) * ((2 * t - 1) * R * s / c)) * (c * c) := by
    have hL : (px * px + py * py) * (c * c) = (px * c) * (px * c) + (py * c) * (py * c) := by
      grind
    rw [hL, hL1, hL2]
    have hR : (R * R + ((2 * t - 1) * R * s / c) * ((2 * t - 1) * R * s / c)) * (c * c) =
        R * R * (c * c) +
        (((2 * t - 1) * R * s / c) * c) * (((2 * t - 1) * R * s / c) * c) := by grind
    rw [hR, hsc]
    have hfact :
        (R * c * u0.x - (2 * t - 1) * R * s * u0.y) *
        (R * c * u0.x - (2 * t - 1) * R * s * u0.y) +
        (R * c * u0.y + (2 * t - 1) * R * s * u0.x) *
        (R * c * u0.y + (2 * t - 1) * R * s * u0.x) =
        (u0.x * u0.x + u0.y * u0.y) *
        (R * R * (c * c) + ((2 * t - 1) * R * s) * ((2 * t - 1) * R * s)) := by grind
    rw [hfact, hu]; grind
  have hdiff :
      (px * px + py * py -
       (R * R + ((2 * t - 1) * R * s / c) * ((2 * t - 1) * R * s / c))) * (c * c) = 0 := by
    grind
  rcases Rat.mul_eq_zero.mp hdiff with h0 | h0
  · grind
  · exact absurd h0 hc2

/--
  2b. **MAIN LOWER-BOUND THEOREM FOR FIX O2 (Issue #1105)**:
  EVERY point on the tangent-circumscribed chord (for ALL `t ∈ ℚ`) lies at squared distance `≥ R²`
  from the vertex (never dipping inside circle `C(0, R)`), with exact tangency `= R²` at `t = 1/2`.
-/
theorem tangentChord_dist_ge_R (u0 : VecQ) (R c s t : Rat)
    (hu : u0.normSq = 1) (hc : c ≠ 0) :
    R * R ≤ (lerpQ (tangentChordLeft u0 R c s) (tangentChordRight u0 R c s) t).normSq := by
  rw [tangentChord_normSq_formula u0 R c s t hu hc]
  have hnn := rat_sq_nonneg ((2 * t - 1) * R * s / c)
  have hsub : R * R + ((2 * t - 1) * R * s / c) * ((2 * t - 1) * R * s / c) - R * R =
      ((2 * t - 1) * R * s / c) * ((2 * t - 1) * R * s / c) := by grind
  exact (Rat.le_iff_sub_nonneg _ _).mpr (by rw [hsub]; exact hnn)

theorem tangentChord_midpoint_tangent (u0 : VecQ) (R c s : Rat)
    (hu : u0.normSq = 1) (hc : c ≠ 0) :
    (lerpQ (tangentChordLeft u0 R c s) (tangentChordRight u0 R c s) (1 / 2)).normSq = R * R := by
  rw [tangentChord_normSq_formula u0 R c s (1 / 2) hu hc]
  have hz : (2 * ((1 : Rat) / 2) - 1) = 0 := by
    rw [rat_mul_div_cancel (by decide)]; grind
  rw [hz]; grind

/--
  2c. **UPPER-BOUND TOLERANCE THEOREM FOR FIX O2**:
  Covers the uncapped continuous geometric regime (`steps_per_360 = PI / acos(R / (R + tol))`,
  prior to integer `Point64` rounding): when the half-step angle satisfies `c ≥ R / (R + tol)`
  (`R > 0`, `tol ≥ 0`, `c > 0`, `c² + s² = 1`), EVERY point `t ∈ [0, 1]` on the
  tangent-circumscribed chord lies within `[R, R + tol]`:
    `R² ≤ |Q(t)|² ≤ (R + tol)²`.
-/
theorem tangentChord_le_R_plus_tol (u0 : VecQ) (R tol c s t : Rat)
    (hu : u0.normSq = 1) (hcs : c * c + s * s = 1)
    (hR : 0 < R) (htol : 0 ≤ tol) (hc : 0 < c)
    (hstep : R / (R + tol) ≤ c) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    (lerpQ (tangentChordLeft u0 R c s) (tangentChordRight u0 R c s) t).normSq ≤
      (R + tol) * (R + tol) := by
  have hcne : c ≠ 0 := fun h => by rw [h] at hc; exact (Rat.not_lt.mpr Rat.le_refl) hc
  rw [tangentChord_normSq_formula u0 R c s t hu hcne]
  have hRt_pos : 0 < R + tol := by
    have hsum : 0 < (R - 0) + tol := by
      exact Rat.not_le.mp fun hle => by
        have h1 : R ≤ -tol := by
          have := (Rat.le_iff_sub_nonneg _ _).mp hle
          exact (Rat.le_iff_sub_nonneg _ _).mpr (by grind)
        have h2 : -tol ≤ 0 := (Rat.le_iff_sub_nonneg _ _).mpr (by grind)
        exact (Rat.not_lt.mpr (Rat.le_trans h1 h2)) hR
    have heq : (R - 0) + tol = R + tol := by grind
    rwa [heq] at hsum
  have hRt_ne : R + tol ≠ 0 := fun h => by
    rw [h] at hRt_pos; exact (Rat.not_lt.mpr Rat.le_refl) hRt_pos
  -- Step 1: (2t - 1)² ≤ 1 because 0 ≤ t ≤ 1 => 0 ≤ 4 * t * (1 - t) = 1 - (2t - 1)²
  have h2t_sq : (2 * t - 1) * (2 * t - 1) ≤ 1 := by
    have h1mt : 0 ≤ 1 - t := (Rat.le_iff_sub_nonneg t 1).mp ht1
    have hprod : 0 ≤ (4 : Rat) * t * (1 - t) :=
      Rat.mul_nonneg (Rat.mul_nonneg (by decide) ht0) h1mt
    have heq : 1 - (2 * t - 1) * (2 * t - 1) = (4 : Rat) * t * (1 - t) := by grind
    exact (Rat.le_iff_sub_nonneg _ _).mpr (by rw [heq]; exact hprod)
  -- Step 2: Therefore |Q(t)|² ≤ (R / c)² (since R² + (R*s/c)² = R²*(c²+s²)/c² = (R/c)²)
  have hc2_pos : 0 < c * c := Rat.mul_pos hc hc
  have hbound1 :
      R * R + ((2 * t - 1) * R * s / c) * ((2 * t - 1) * R * s / c) ≤ (R / c) * (R / c) := by
    apply rat_le_of_mul_le_mul_pos hc2_pos
    have hLHS :
        (R * R + ((2 * t - 1) * R * s / c) * ((2 * t - 1) * R * s / c)) * (c * c) =
        R * R * (c * c) + ((2 * t - 1) * (2 * t - 1)) * (R * R * (s * s)) := by
      have hsc : ((2 * t - 1) * R * s / c) * c = (2 * t - 1) * R * s := rat_div_cancel hcne
      have h1 : (((2 * t - 1) * R * s / c) * ((2 * t - 1) * R * s / c)) * (c * c) =
          (((2 * t - 1) * R * s / c) * c) * (((2 * t - 1) * R * s / c) * c) := by grind
      grind
    have hRHS : ((R / c) * (R / c)) * (c * c) =
        R * R * (c * c) + 1 * (R * R * (s * s)) := by
      have hrc : (R / c) * c = R := rat_div_cancel hcne
      have h1 : ((R / c) * (R / c)) * (c * c) = ((R / c) * c) * ((R / c) * c) := by grind
      rw [h1, hrc]
      have h2 : R * R * (c * c) + 1 * (R * R * (s * s)) = R * R * (c * c + s * s) := by grind
      rw [h2, hcs]; grind
    rw [hLHS, hRHS]
    have hRs_nn : 0 ≤ R * R * (s * s) := Rat.mul_nonneg (rat_sq_nonneg R) (rat_sq_nonneg s)
    have hmul := rat_mul_le_mul_of_nonneg_right h2t_sq hRs_nn
    exact (Rat.le_iff_sub_nonneg _ _).mpr (by
      have := (Rat.le_iff_sub_nonneg _ _).mp hmul; grind)
  -- Step 3: R / (R + tol) ≤ c implies R / c ≤ R + tol, hence (R / c)² ≤ (R + tol)².
  have hRc_le : R / c ≤ R + tol := by
    apply rat_le_of_mul_le_mul_pos hc
    rw [rat_div_cancel hcne]
    have hmul := rat_mul_le_mul_of_nonneg_right hstep (Rat.le_of_lt hRt_pos)
    rw [rat_div_cancel hRt_ne] at hmul
    rw [Rat.mul_comm (R + tol) c]
    exact hmul
  have hRc_nn : 0 ≤ R / c := by
    have h1 : 0 ≤ R / c * c := by rw [rat_div_cancel hcne]; exact Rat.le_of_lt hR
    exact rat_le_of_mul_le_mul_pos hc (by simpa using h1)
  have hbound2 : (R / c) * (R / c) ≤ (R + tol) * (R + tol) := by
    have h1 := rat_mul_le_mul_of_nonneg_right hRc_le hRc_nn
    have h2 := rat_mul_le_mul_of_nonneg_left hRc_le (Rat.le_of_lt hRt_pos)
    exact Rat.le_trans h1 h2
  exact Rat.le_trans hbound1 hbound2

/--
  3. **Original Clipper2 Defect Proof (Issue #1105)**:
  Original `DoRound`'s inscribed chord midpoint dips STRICTLY inside circle `C(0, R)` whenever
  `s ≠ 0` and `R ≠ 0`:
    `|midpoint(inscribed)|² = R² * c² < R²`.
-/
theorem inscribedChord_midpoint_below_R (u0 : VecQ) (R c s : Rat)
    (hu : u0.normSq = 1) (hcs : c * c + s * s = 1) (hR : R ≠ 0) (hs : s ≠ 0) :
    (lerpQ (inscribedChordLeft u0 R c s) (inscribedChordRight u0 R c s) (1 / 2)).normSq <
      R * R := by
  unfold lerpQ inscribedChordLeft inscribedChordRight
    VecQ.add VecQ.sub VecQ.scale VecQ.perpCCW VecQ.normSq at *
  dsimp only
  have h1 : (1 - (1 : Rat) / 2) * (R * (c * u0.x - s * -u0.y)) +
      (1 / 2) * (R * (c * u0.x + s * -u0.y)) = R * c * u0.x := by grind
  have h2 : (1 - (1 : Rat) / 2) * (R * (c * u0.y - s * u0.x)) +
      (1 / 2) * (R * (c * u0.y + s * u0.x)) = R * c * u0.y := by grind
  rw [h1, h2]
  have h3 : R * c * u0.x * (R * c * u0.x) + R * c * u0.y * (R * c * u0.y) =
      (u0.x * u0.x + u0.y * u0.y) * (R * R * (c * c)) := by grind
  rw [h3, hu]
  have hsub : R * R - 1 * (R * R * (c * c)) = (R * R) * (s * s) := by
    have : 1 - c * c = s * s := by grind
    grind
  have hpos : 0 < (R * R) * (s * s) :=
    Rat.mul_pos (rat_sq_pos_of_ne_zero hR) (rat_sq_pos_of_ne_zero hs)
  exact (Rat.lt_iff_sub_pos _ _).mpr (by rw [hsub]; exact hpos)

/--
  4. **Concave Strip Containment Lemma (Issue #1105)**:
  At a concave vertex `v1` with outgoing edge `v2 - v1 = L * t1` (`|t1|² = 1, L > 0`) and
  incoming outward unit normal `n0` (`|n0|² = 1`) satisfying `n0 · t1 = sinTheta` and
  `L < 2 * R * sinTheta`, the edge-0 offset strip corner `p_k = v1 + R * n0` lies STRICTLY
  inside the exact disk `D(v2, R)`:
    `|p_k - v2|² = R² - 2*R*L*sinTheta + L² < R²`.
  Combined with `tangentChord_dist_ge_R` (`|Q(t)|² ≥ R²`), this proves `p_k` can NEVER poke
  outside Fix O2's tangent-circumscribed `DoRound(v2)` arc.
-/
theorem concaveStripCorner_inside_next_disk (v1 n0 t1 : VecQ) (R L : Rat)
    (hn0 : n0.normSq = 1) (ht1 : t1.normSq = 1)
    (hLpos : 0 < L) (hshort : L < 2 * R * n0.dot t1) :
    let v2 := v1.add (t1.scale L)
    let pk := v1.add (n0.scale R)
    (pk.sub v2).normSq < R * R := by
  unfold VecQ.add VecQ.sub VecQ.scale VecQ.dot VecQ.normSq at *
  dsimp only
  have hexp :
      (v1.x + R * n0.x - (v1.x + L * t1.x)) * (v1.x + R * n0.x - (v1.x + L * t1.x)) +
      (v1.y + R * n0.y - (v1.y + L * t1.y)) * (v1.y + R * n0.y - (v1.y + L * t1.y)) =
      R * R * (n0.x * n0.x + n0.y * n0.y) - 2 * R * L * (n0.x * t1.x + n0.y * t1.y) +
      L * L * (t1.x * t1.x + t1.y * t1.y) := by grind
  rw [hexp, hn0, ht1]
  have hsub : R * R - (R * R * 1 - 2 * R * L * (n0.x * t1.x + n0.y * t1.y) + L * L * 1) =
      L * (2 * R * (n0.x * t1.x + n0.y * t1.y) - L) := by grind
  have hpos : 0 < L * (2 * R * (n0.x * t1.x + n0.y * t1.y) - L) :=
    Rat.mul_pos hLpos ((Rat.lt_iff_sub_pos L (2 * R * (n0.x * t1.x + n0.y * t1.y))).mp hshort)
  exact (Rat.lt_iff_sub_pos _ _).mpr (by rw [hsub]; exact hpos)

/-! ### 5. Hole-Cleaning Winding Safety Theorems (Fix O3 / Issue #1110) -/

private theorem foldl_cleanHole_bounds (isReversed : Bool) (ws : List Int) (init : Int) :
    (!isReversed = true →
      ws.foldl (fun acc w => acc + cleanHoleWinding isReversed w) init ≤ init) ∧
    (isReversed = true →
      init ≤ ws.foldl (fun acc w => acc + cleanHoleWinding isReversed w) init) := by
  induction ws generalizing init with
  | nil => simp
  | cons w rest ih =>
    simp only [List.foldl_cons]
    have hstep := ih (init + cleanHoleWinding isReversed w)
    constructor
    · intro hnr
      cases isReversed
      · have hcw : cleanHoleWinding false w ≤ 0 := by
          unfold cleanHoleWinding; simp only [Bool.not_false, ↓reduceIte]; split <;> omega
        have := hstep.1 rfl; omega
      · cases hnr
    · intro hr
      cases isReversed
      · cases hr
      · have hcw : 0 ≤ cleanHoleWinding true w := by
          unfold cleanHoleWinding
          simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
          split <;> omega
        have := hstep.2 rfl; omega

private theorem foldl_cleanHole_any_hit (isReversed : Bool) (ws : List Int) (init : Int)
    (w0 : Int) (hmem : w0 ∈ ws) (hhit : isInsideHole isReversed w0 = true) :
    (!isReversed = true →
      ws.foldl (fun acc w => acc + cleanHoleWinding isReversed w) init ≤ init - 1) ∧
    (isReversed = true →
      init + 1 ≤ ws.foldl (fun acc w => acc + cleanHoleWinding isReversed w) init) := by
  induction ws generalizing init with
  | nil => cases hmem
  | cons w rest ih =>
    simp only [List.foldl_cons]
    simp only [List.mem_cons] at hmem
    rcases hmem with rfl | hrest
    · have hbounds := foldl_cleanHole_bounds isReversed rest
        (init + cleanHoleWinding isReversed w0)
      constructor
      · intro hnr
        cases isReversed
        · have hcw : cleanHoleWinding false w0 = -1 := by
            unfold cleanHoleWinding; unfold isInsideHole at hhit
            simp at hhit ⊢; exact hhit
          have := hbounds.1 rfl; omega
        · cases hnr
      · intro hr
        cases isReversed
        · cases hr
        · have hcw : cleanHoleWinding true w0 = 1 := by
            unfold cleanHoleWinding; unfold isInsideHole at hhit
            simp at hhit ⊢; exact hhit
          have := hbounds.2 rfl; omega
    · have hrec := ih (init + cleanHoleWinding isReversed w) hrest
      constructor
      · intro hnr
        cases isReversed
        · have hcw : cleanHoleWinding false w ≤ 0 := by
            unfold cleanHoleWinding; simp only [Bool.not_false, ↓reduceIte]; split <;> omega
          have := hrec.1 rfl; omega
        · cases hnr
      · intro hr
        cases isReversed
        · cases hr
        · have hcw : 0 ≤ cleanHoleWinding true w := by
            unfold cleanHoleWinding
            simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
            split <;> omega
          have := hrec.2 rfl; omega

private theorem foldl_cleanHole_none_hit (isReversed : Bool) (ws : List Int) (init : Int)
    (hnone : ∀ w ∈ ws, isInsideHole isReversed w = false) :
    ws.foldl (fun acc w => acc + cleanHoleWinding isReversed w) init = init := by
  induction ws generalizing init with
  | nil => rfl
  | cons w rest ih =>
    simp only [List.foldl_cons]
    have hw : isInsideHole isReversed w = false := hnone w (List.mem_cons_self ..)
    have hcw : cleanHoleWinding isReversed w = 0 := by
      unfold cleanHoleWinding; unfold isInsideHole at hw
      cases isReversed <;> simp at hw ⊢ <;> exact hw
    rw [hcw, Int.add_zero]
    exact ih init (fun x hx => hnone x (List.mem_cons_of_mem w hx))

/--
  **MAIN WINDING SAFETY THEOREM FOR FIX O3 (Issue #1110)**:
  For ANY orientation (`isReversed`), ANY outer winding `wOuter`, and ANY list of raw hole
  windings `wHoles` (even with arbitrary opposite-sign backtrack loops `+1` or over-shrunk
  inversions):
  1. **Zero Spurious Artifacts Outside Outer Contour**: Whenever
     `isFilledOffset isReversed wOuter = false`, adding cleaned holes NEVER flips the point to
     filled: `isFilledOffset isReversed (wOuter + sumCleanedHoles isReversed wHoles) = false`.
  2. **Exact Hole Carving Inside Outer Contour**: Whenever `wOuter` is the unit interior winding
     (`+1` if `!isReversed`, `-1` if `isReversed`), the combined point is filled IF AND ONLY IF
     it lies outside ALL holes (`∀ w ∈ wHoles, isInsideHole isReversed w = false`).
-/
theorem cleanHoleWinding_no_outer_leak (isReversed : Bool) (wOuter : Int) (wHoles : List Int)
    (hout : isFilledOffset isReversed wOuter = false) :
    isFilledOffset isReversed (wOuter + sumCleanedHoles isReversed wHoles) = false := by
  unfold sumCleanedHoles
  have hb := foldl_cleanHole_bounds isReversed wHoles 0
  unfold isFilledOffset at hout ⊢
  cases isReversed
  · simp at hout ⊢; have := hb.1 rfl; omega
  · simp at hout ⊢; have := hb.2 rfl; omega

theorem cleanHoleWinding_inside_outer_iff (isReversed : Bool) (wHoles : List Int) :
    let wOuter : Int := if !isReversed then 1 else -1
    isFilledOffset isReversed (wOuter + sumCleanedHoles isReversed wHoles) = true ↔
      ∀ w ∈ wHoles, isInsideHole isReversed w = false := by
  dsimp only
  unfold sumCleanedHoles
  constructor
  · intro hfill w hmem
    cases hw : isInsideHole isReversed w
    · rfl
    · exfalso
      have hhit := foldl_cleanHole_any_hit isReversed wHoles 0 w hmem hw
      unfold isFilledOffset at hfill
      cases isReversed
      · simp at hfill; have := hhit.1 rfl; omega
      · simp at hfill; have := hhit.2 rfl; omega
  · intro hnone
    rw [foldl_cleanHole_none_hit isReversed wHoles 0 hnone, Int.add_zero]
    unfold isFilledOffset
    cases isReversed <;> decide

/--
  Concrete proof on Issue #1110 at point `(18000, -18000)` outside shrunk outer
  `[-17000, 17000]`, inside inner hole's `+1` backtrack corner `[12000, 20000] × [-20000, -12000]`.
-/
theorem issue1110_uncleaned_leaks_fixed_clean :
    let wOuter : Int := 0
    let wHoleBacktrack : Int := 1
    isFilledOffset false (wOuter + wHoleBacktrack) = true ∧
    isFilledOffset false (wOuter + sumCleanedHoles false [wHoleBacktrack]) = false := by
  decide

/-! ### 6. Z-Callback Non-Suppression Theorems (Fix O1 / Issue #1087) -/

/-- Original `ZCB` suppresses user callback on Issue #1087 (`bot1.z = bot2.z = 7`). -/
theorem issue1087_zcbOrig_suppresses :
    let p1 : Point64 := ⟨0, 0, 7⟩
    let p2 : Point64 := ⟨100, 0, 7⟩
    let ip : Point64 := ⟨20, 20, 0⟩
    let userCb := fun _ _ _ _ (p : Point64) => { p with z := 999 }
    (zcbOrig (some userCb) p1 p2 p1 p2 ip).z = 7 ∧
    (zcbFixed (some userCb) p1 p2 p1 p2 ip).z = 999 := by
  decide

/--
  Full specification of Fix O1 (`zcbFixed`):
  - `zcbDefault` preserves the 2D coordinates `(ip.x, ip.y)`;
  - when no user callback is registered (`none`), `zcbFixed` is bit-identical to `zcbOrig`;
  - when a user callback `some cb` is registered, `zcbFixed` ALWAYS invokes `cb` on the
    `zcbDefault`-prepopulated point.
-/
theorem zcbFixed_spec
    (userCb : Option (Point64 → Point64 → Point64 → Point64 → Point64 → Point64))
    (bot1 top1 bot2 top2 ip : Point64) :
    let ip' := zcbDefault bot1 top1 bot2 top2 ip
    ip'.x = ip.x ∧ ip'.y = ip.y ∧
    match userCb with
    | none => zcbFixed none bot1 top1 bot2 top2 ip = zcbOrig none bot1 top1 bot2 top2 ip
    | some cb => zcbFixed (some cb) bot1 top1 bot2 top2 ip = cb bot1 top1 bot2 top2 ip' := by
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · unfold zcbDefault; split <;> try split <;> try split
    all_goals rfl
  · unfold zcbDefault; split <;> try split <;> try split
    all_goals rfl
  · cases userCb with
    | none =>
      unfold zcbFixed zcbDefault zcbOrig
      split
      · rfl
      · split
        · rfl
        · split <;> rfl
    | some cb => rfl

end

end LeanQbe.T.Examples.Clipper2.Proofs
