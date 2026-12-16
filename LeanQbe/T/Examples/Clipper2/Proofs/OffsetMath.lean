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
  2. `inscribedChord_normSq_formula`, `inscribedChord_endpoints_on_circle`,
     `inscribedChord_dist_le_R`, `inscribedChord_dist_ge_R_minus_tol`: complete specification of
     Clipper2's intended inscribed `DoRound` chords — endpoints lie on `C(0, R)`, every point
     for `t ∈ [0, 1]` stays inside/on `C(0, R)`, and under `steps_per_360 = PI / acos(1 - tol/R)`
     every point lies in the `[R - tol, R]` radial envelope.
  3. `inscribedChord_midpoint_below_R` & `concaveStripCorner_inside_next_disk`: exact geometric
     characterization of Issue #1105 (the reflex strip corner lies at radius `r < R`, while the
     inscribed chord midpoint sits at `R * c ≥ R - tol`, so any protrusion `r - R * c < tol`
     lies strictly within the `[R - tol, R]` inscribed error envelope when `R - r < tol`, and
     disappears whenever `tol < R - r`).
  4. `cleanHoleWinding_no_outer_leak`, `cleanHoleWinding_inside_outer_iff`,
     `issue1110_uncleaned_leaks_fixed_clean`, `validInput_outerCoversHole_masks_positive_loop`,
     `bevelConstDelta_holeLoop_leaks_and_cleaned_safe`: complete winding safety for Fix O3
     (#1110 + constant-delta `Bevel`), showing why per-hole cleaning is redundant for
     constant-delta circumscribing joins (`Miter`/`Square`) on `ValidSimplePolygonWithHoles`
     yet still required for constant-delta `Bevel`.
  5. `issue1087_zcbOrig_suppresses`, `zcbFixed_spec`, `zcbFixed_invoked_on_coincident_xy`:
     proves Fix O1 (#1087) never suppresses `userCb` (even on coincident `(x, y)` input vertices
     with distinct `z`), preserves `(ip.x, ip.y)`, and matches `zcbOrig` when no callback is set.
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
  2a. **Exact Norm-Squared Identity for Clipper2 Inscribed `DoRound` Chord**:
  For ANY unit bisector `u0`, radius `R`, half-angle `(c, s)`, and ANY parameter `t`:
    `|lerpQ P_- P_+ t|² = R² * (c² + (2t - 1)² * s²)`.
-/
theorem inscribedChord_normSq_formula (u0 : VecQ) (R c s t : Rat)
    (hu : u0.normSq = 1) :
    (lerpQ (inscribedChordLeft u0 R c s) (inscribedChordRight u0 R c s) t).normSq =
      R * R * (c * c + (2 * t - 1) * (2 * t - 1) * (s * s)) := by
  unfold lerpQ inscribedChordLeft inscribedChordRight
    VecQ.add VecQ.sub VecQ.scale VecQ.perpCCW VecQ.normSq at *
  dsimp only
  have hfact :
      ((1 - t) * (R * (c * u0.x - s * -u0.y)) + t * (R * (c * u0.x + s * -u0.y))) *
      ((1 - t) * (R * (c * u0.x - s * -u0.y)) + t * (R * (c * u0.x + s * -u0.y))) +
      ((1 - t) * (R * (c * u0.y - s * u0.x)) + t * (R * (c * u0.y + s * u0.x))) *
      ((1 - t) * (R * (c * u0.y - s * u0.x)) + t * (R * (c * u0.y + s * u0.x))) =
      (u0.x * u0.x + u0.y * u0.y) *
      (R * R * (c * c + (2 * t - 1) * (2 * t - 1) * (s * s))) := by grind
  rw [hfact, hu, Rat.one_mul]

/--
  2b. **Inscribed Chord Endpoints Lie Exactly on `C(0, R)`**:
  At `t = 0` and `t = 1` (with `c² + s² = 1`), both endpoints of Clipper2's `DoRound` chord
  have exact squared radius `R²`.
-/
theorem inscribedChord_endpoints_on_circle (u0 : VecQ) (R c s : Rat)
    (hu : u0.normSq = 1) (hcs : c * c + s * s = 1) :
    (lerpQ (inscribedChordLeft u0 R c s) (inscribedChordRight u0 R c s) 0).normSq = R * R ∧
    (lerpQ (inscribedChordLeft u0 R c s) (inscribedChordRight u0 R c s) 1).normSq = R * R := by
  constructor
  · rw [inscribedChord_normSq_formula u0 R c s 0 hu]
    have h : c * c + (2 * (0 : Rat) - 1) * (2 * (0 : Rat) - 1) * (s * s) = c * c + s * s := by
      grind
    rw [h, hcs, Rat.mul_one]
  · rw [inscribedChord_normSq_formula u0 R c s 1 hu]
    have h : c * c + (2 * (1 : Rat) - 1) * (2 * (1 : Rat) - 1) * (s * s) = c * c + s * s := by
      grind
    rw [h, hcs, Rat.mul_one]

/--
  2c. **Inscribed Chord Upper-Bound Theorem**:
  For all `t ∈ [0, 1]` (with `c² + s² = 1`), EVERY point on Clipper2's inscribed `DoRound` chord
  stays inside or on circle `C(0, R)`:
    `|Q(t)|² ≤ R²`.
  (This is the intended inscribed-arc invariant relied on by downstream Clipper2 users.)
-/
theorem inscribedChord_dist_le_R (u0 : VecQ) (R c s t : Rat)
    (hu : u0.normSq = 1) (hcs : c * c + s * s = 1) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    (lerpQ (inscribedChordLeft u0 R c s) (inscribedChordRight u0 R c s) t).normSq ≤ R * R := by
  rw [inscribedChord_normSq_formula u0 R c s t hu]
  have h1mt : 0 ≤ 1 - t := (Rat.le_iff_sub_nonneg t 1).mp ht1
  have h4t : 0 ≤ (4 : Rat) * t * (1 - t) :=
    Rat.mul_nonneg (Rat.mul_nonneg (by decide) ht0) h1mt
  have hdiff :
      R * R - R * R * (c * c + (2 * t - 1) * (2 * t - 1) * (s * s)) =
      (R * R) * (((4 : Rat) * t * (1 - t)) * (s * s)) := by
    have : c * c = 1 - s * s := by grind
    grind
  have hnn : 0 ≤ (R * R) * (((4 : Rat) * t * (1 - t)) * (s * s)) :=
    Rat.mul_nonneg (rat_sq_nonneg R) (Rat.mul_nonneg h4t (rat_sq_nonneg s))
  exact (Rat.le_iff_sub_nonneg _ _).mpr (by rw [hdiff]; exact hnn)

/--
  2d. **Inscribed Chord Lower-Bound Tolerance Theorem (`steps_per_360` Rule)**:
  Under Clipper2's exact arc-step rule `steps_per_360 = PI / acos(1 - tol / R)` (i.e.
  `1 - tol / R ≤ c` with `0 < R` and `tol ≤ R`, covering `0 ≤ tol ≤ R`, `0 ≤ c`, `c² + s² = 1`,
  and all `t ∈ [0, 1]` — in fact all `t ∈ ℚ`), EVERY point on the inscribed `DoRound` chord
  satisfies:
    `(R - tol)² ≤ |Q(t)|²`.
  Combined with `inscribedChord_dist_le_R`, every chord stays strictly within the `[R - tol, R]`
  radial envelope.
-/
theorem inscribedChord_dist_ge_R_minus_tol (u0 : VecQ) (R tol c s t : Rat)
    (hu : u0.normSq = 1) (hR : 0 < R) (htolR : tol ≤ R) (hstep : 1 - tol / R ≤ c) :
    (R - tol) * (R - tol) ≤
      (lerpQ (inscribedChordLeft u0 R c s) (inscribedChordRight u0 R c s) t).normSq := by
  rw [inscribedChord_normSq_formula u0 R c s t hu]
  have hRne : R ≠ 0 := fun h => by
    rw [h] at hR; exact (Rat.not_lt.mpr Rat.le_refl) hR
  have hRnn : 0 ≤ R := Rat.le_of_lt hR
  have hmul := rat_mul_le_mul_of_nonneg_left hstep hRnn
  have hLHS : R * (1 - tol / R) = R - tol := by
    have h1 : R * (1 - tol / R) = R - R * (tol / R) := by grind
    rw [h1, rat_mul_div_cancel hRne]
  rw [hLHS] at hmul
  have hRmt_nn : 0 ≤ R - tol := (Rat.le_iff_sub_nonneg tol R).mp htolR
  have hRc_nn : 0 ≤ R * c := Rat.le_trans hRmt_nn hmul
  have hsq1 := rat_mul_le_mul_of_nonneg_right hmul hRmt_nn
  have hsq2 := rat_mul_le_mul_of_nonneg_left hmul hRc_nn
  have hsq : (R - tol) * (R - tol) ≤ R * R * (c * c) := by
    have htrans := Rat.le_trans hsq1 hsq2
    have heq : (R * c) * (R * c) = R * R * (c * c) := by grind
    rwa [heq] at htrans
  have hchord : R * R * (c * c) ≤
      R * R * (c * c + (2 * t - 1) * (2 * t - 1) * (s * s)) := by
    have hdiff :
        R * R * (c * c + (2 * t - 1) * (2 * t - 1) * (s * s)) - R * R * (c * c) =
        (R * R) * (((2 * t - 1) * (2 * t - 1)) * (s * s)) := by grind
    have hnn : 0 ≤ (R * R) * (((2 * t - 1) * (2 * t - 1)) * (s * s)) :=
      Rat.mul_nonneg (rat_sq_nonneg R)
        (Rat.mul_nonneg (rat_sq_nonneg (2 * t - 1)) (rat_sq_nonneg s))
    exact (Rat.le_iff_sub_nonneg _ _).mpr (by rw [hdiff]; exact hnn)
  exact Rat.le_trans hsq hchord

/--
  3. **Inscribed Chord Midpoint Sagitta (Issue #1105 Analysis)**:
  At midpoint `t = 1/2`, Clipper2's intended inscribed `DoRound` chord has squared radius
  `R² * c² < R²` whenever `s ≠ 0` and `R ≠ 0` (while `inscribedChord_dist_ge_R_minus_tol`
  guarantees `R * c ≥ R - tol`).
  Combined with `concaveStripCorner_inside_next_disk`, this explains Issue #1105: because the
  reflex strip corner lies at radius `r < R` while the inscribed chord midpoint lies at
  `R * c ≥ R - tol`, the strip corner protrudes by `r - R * c < tol` (strictly within the
  `[R - tol, R]` inscribed error envelope) whenever `R - r < tol`, and disappears whenever
  `tol < R - r`.
-/
theorem inscribedChord_midpoint_below_R (u0 : VecQ) (R c s : Rat)
    (hu : u0.normSq = 1) (hcs : c * c + s * s = 1) (hR : R ≠ 0) (hs : s ≠ 0) :
    (lerpQ (inscribedChordLeft u0 R c s) (inscribedChordRight u0 R c s) (1 / 2)).normSq <
      R * R := by
  rw [inscribedChord_normSq_formula u0 R c s (1 / 2) hu]
  have hz : (2 * ((1 : Rat) / 2) - 1) = 0 := by
    rw [rat_mul_div_cancel (by decide)]; grind
  rw [hz]
  have hsub : R * R - R * R * (c * c + 0 * 0 * (s * s)) = (R * R) * (s * s) := by
    have : 1 - c * c = s * s := by grind
    grind
  have hpos : 0 < (R * R) * (s * s) :=
    Rat.mul_pos (rat_sq_pos_of_ne_zero hR) (rat_sq_pos_of_ne_zero hs)
  exact (Rat.lt_iff_sub_pos _ _).mpr (by rw [hsub]; exact hpos)

/--
  4. **Concave Strip Containment Lemma (Issue #1105 Analysis)**:
  At a concave vertex `v1` with outgoing edge `v2 - v1 = L * t1` (`|t1|² = 1, L > 0`) and
  incoming outward unit normal `n0` (`|n0|² = 1`) satisfying `n0 · t1 = sinTheta` and
  `L < 2 * R * sinTheta`, the edge-0 offset strip corner `p_k = v1 + R * n0` lies STRICTLY
  inside the exact disk `D(v2, R)` at radius `r = |p_k - v2| < R`:
    `r² = |p_k - v2|² = R² - 2*R*L*sinTheta + L² < R²`.
  Against Clipper2's intended inscribed `DoRound(v2)` chords (whose midpoint sits at
  `R * c ≥ R - tol` by `inscribedChord_dist_ge_R_minus_tol`), the strip corner protrudes by at
  most `r - R * c < tol` (within the `[R - tol, R]` inscribed error envelope) whenever
  `R - r < tol`, and disappears completely whenever `tol < R - r` (since `r < R - tol ≤ R * c`).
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

/-! ### 5. Hole-Cleaning Winding Safety Theorems (Fix O3 / Issue #1110 + Bevel) -/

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
  **MAIN WINDING SAFETY THEOREM FOR FIX O3 (Issue #1110 + Bevel)**:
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

/--
  **Outer-Coverage Masking on Valid Clean Polygons (Fix O3 Gating — `R171-P1-1`)**:
  On a valid clean polygon with holes (`ValidSimplePolygonWithHoles`) under constant `delta > 0`
  with a **circumscribing** outer join (`Miter` or `Square`), the inflated outer contour covers
  the Minkowski `delta`-neighborhood of every interior hole (`wOuter = 1` whenever `wHoleRaw > 0`)
  and has unit winding `wOuter ∈ {0, 1}`.
  Under that coverage hypothesis, every positive backtrack loop (`wHoleRaw > 0`) is masked by
  `wOuter = 1`, so uncleaned and cleaned fill decisions agree for all `wHoleRaw : Int`.
  NOTE: Inscribed outer joins (`JoinType::Bevel` AND `JoinType::Round`, which dips up to
  `arc_tolerance` inside `C(v, R)`) do NOT satisfy `hCover` unconditionally — see
  `bevelConstDelta_holeLoop_leaks_and_cleaned_safe` and
  `roundConstDelta_holeLoop_protrudes_within_arcTol` below! In C++, Fix O3 cleans holes for
  `deltaCallback64_ || (join_type_ == Bevel && delta_ > 0)`, while constant-delta `Round` stays
  uncleaned for 0% overhead & `TestOffsettingStrayHoles` compatibility (staying inside the exact
  Minkowski sum `outer ⊕ B(0, R)`, protruding at most `arc_tolerance` past the inscribed chord).
-/
theorem validInput_outerCoversHole_masks_positive_loop
    (wOuter wHoleRaw : Int)
    (hOuter : wOuter = 0 ∨ wOuter = 1)
    (hCover : wHoleRaw > 0 → wOuter = 1) :
    isFilledOffset false (wOuter + wHoleRaw) =
      isFilledOffset false (wOuter + cleanHoleWinding false wHoleRaw) ∧
    (wHoleRaw > 0 →
      isFilledOffset false (wOuter + wHoleRaw) = true ∧
      isFilledOffset false (wOuter + cleanHoleWinding false wHoleRaw) = true) := by
  unfold isFilledOffset cleanHoleWinding
  simp only [Bool.not_false, ↓reduceIte]
  rcases hOuter with rfl | rfl
  · have hle : ¬ (wHoleRaw > 0) := fun h => by have := hCover h; omega
    constructor
    · split <;> simp <;> omega
    · intro hpos; exact absurd hpos hle
  · constructor
    · split <;> simp <;> omega
    · intro hpos
      have hnot : ¬ (wHoleRaw < 0) := by omega
      simp [hnot]
      omega

/--
  Multi-hole generalization of `validInput_outerCoversHole_masks_positive_loop` (`R171-P1-1`):
  when `wOuter ∈ {0, 1}` covers every hole's positive-winding loop (`∀ w ∈ wHoles, w > 0 →
  wOuter = 1`) and no two distinct holes simultaneously have `w < 0` and `w' > 0` at the same
  point (true for disjoint holes under constant `delta > 0`, where `B(v_i, delta)` is disjoint
  from shrunk `H_j`), uncleaned and cleaned totals give identical fill decisions at `wOuter = 0`.
-/
theorem validInput_outerCoversAllHoles_zero_outer_safe
    (wHoles : List Int)
    (hCover : ∀ w ∈ wHoles, ¬ (w > 0)) :
    isFilledOffset false (wHoles.foldl (· + ·) 0) = false ∧
    isFilledOffset false (sumCleanedHoles false wHoles) = false := by
  have hsum : ∀ (ws : List Int) (init : Int),
      (∀ w ∈ ws, ¬ (w > 0)) → init ≤ 0 → ws.foldl (· + ·) init ≤ 0 := by
    intro ws
    induction ws with
    | nil => intro init _ hi; exact hi
    | cons w rest ih =>
      intro init hc hi
      simp only [List.foldl_cons]
      have hw : ¬ (w > 0) := hc w (List.mem_cons_self ..)
      exact ih (init + w) (fun x hx => hc x (List.mem_cons_of_mem w hx)) (by omega)
  have h1 := hsum wHoles 0 hCover (by omega)
  have h2 := cleanHoleWinding_no_outer_leak false 0 wHoles (by decide)
  rw [Int.zero_add] at h2
  exact ⟨by unfold isFilledOffset; simp; omega, h2⟩

/--
  **Constant-Delta `Bevel` Non-Monotonicity Leak & Fix O3 Safety**:
  Concrete witness on a valid clean simple polygon with a strictly interior CW hole
  (`ValidSimplePolygonWithHoles outer [hole]`, `outer = [0, 100] × [0, 100]`,
  `hole = [(90, 99), (98, 99), (98, 93)]`) under CONSTANT `delta = 50 > 0` (no `deltaCallback64_`):
  - Because `JoinType::Bevel` cuts corner `(100, 100)` along `x + y = 250` instead of
    circumscribing disk `D((100, 100), 50)`, point `pt = (122, 134)` lies strictly inside
    `D((100, 100), 50)` (`22² + 34² = 1640 < 2500`) and inside `Miter(outer, 50)` (`wOuter = 1`),
    yet strictly OUTSIDE `Bevel(outer, 50)` (`wOuter = 0`).
  - Meanwhile, the exact 9-vertex Clipper2 concave-turn raw offset of `hole` extrudes hypotenuse
    `(98, 93) → (90, 99)` along normal `(3/5, 4/5)` by `delta = 50` (shift `(30, 40)`) into a
    `+1`-winding backtrack loop covering `pt` (`wHoleRaw = 1`).
  - Without hole cleaning, `Bevel` leaks a spurious solid artifact at `pt` (`true`);
    with Fix O3 hole cleaning (`cleanHoleWinding`), `pt` is cleanly excluded (`false`).
-/
theorem bevelConstDelta_holeLoop_leaks_and_cleaned_safe :
    let outer : Path64 := #[⟨0, 0, 0⟩, ⟨100, 0, 0⟩, ⟨100, 100, 0⟩, ⟨0, 100, 0⟩]
    let hole : Path64 := #[⟨90, 99, 0⟩, ⟨98, 99, 0⟩, ⟨98, 93, 0⟩]
    let outerBevel : Path64 :=
      #[⟨0, -50, 0⟩, ⟨100, -50, 0⟩, ⟨150, 0, 0⟩, ⟨150, 100, 0⟩,
        ⟨100, 150, 0⟩, ⟨0, 150, 0⟩, ⟨-50, 100, 0⟩, ⟨-50, 0, 0⟩]
    let outerMiter : Path64 :=
      #[⟨-50, -50, 0⟩, ⟨150, -50, 0⟩, ⟨150, 150, 0⟩, ⟨-50, 150, 0⟩]
    let holeRawOffset : Path64 :=
      #[⟨120, 139, 0⟩, ⟨90, 99, 0⟩, ⟨90, 49, 0⟩, ⟨98, 49, 0⟩, ⟨98, 99, 0⟩,
        ⟨48, 99, 0⟩, ⟨48, 93, 0⟩, ⟨98, 93, 0⟩, ⟨128, 133, 0⟩]
    let pt : Point64 := ⟨122, 134, 0⟩
    ValidSimplePolygonWithHoles outer [hole] ∧
    (pt.x - 100) * (pt.x - 100) + (pt.y - 100) * (pt.y - 100) < 50 * 50 ∧
    windingNumber64 pt outerMiter = 1 ∧
    windingNumber64 pt outerBevel = 0 ∧
    windingNumber64 pt holeRawOffset = 1 ∧
    isFilledOffset false (windingNumber64 pt outerBevel + windingNumber64 pt holeRawOffset) =
      true ∧
    isFilledOffset false
      (windingNumber64 pt outerBevel + sumCleanedHoles false [windingNumber64 pt holeRawOffset]) =
      false := by
  dsimp only
  refine ⟨?_, by decide, by decide, by decide, by decide, by decide, by decide⟩
  refine ⟨by decide, ?_⟩
  intro h hh
  simp only [List.mem_singleton] at hh
  subst hh
  refine ⟨by decide, by decide, ?_⟩
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl <;>
    (unfold pointInPolygon64; rw [findFirstNotY64]; decide)

/--
  **Constant-Delta Inscribed `Round` Hole Protrusion Witness (`R171-P1-1`)**:
  Concrete witness on a valid clean simple polygon (`outer = [0, 1000]²`, strictly interior CW
  hole `[(995, 999), (999, 999), (999, 996)]`) under constant `delta = 500`, `JoinType::Round`,
  `arc_tolerance = 40` (12-vertex inscribed rounded square `outerRound`):
  - Query `pt = (1297, 1397)` lies inside exact disk `D((1000, 1000), 500)` (`297² + 397² =
    245818 < 250000`, so within `outer ⊕ B(0, 500)`), yet strictly outside the discretized
    inscribed chord `(1354, 1354) → (1000, 1500)` (`windingNumber64 pt outerRound = 0`).
  - Meanwhile, the exact 9-vertex raw hole offset has `+1` winding at `pt`, so uncleaned
    `Round` marks `pt` filled (`true`, protruding `< arc_tolerance` past the inscribed chord),
    while `cleanHoleWinding` excludes `pt` (`false`).
-/
theorem roundConstDelta_holeLoop_protrudes_within_arcTol :
    let outer : Path64 := #[⟨0, 0, 0⟩, ⟨1000, 0, 0⟩, ⟨1000, 1000, 0⟩, ⟨0, 1000, 0⟩]
    let hole : Path64 := #[⟨995, 999, 0⟩, ⟨999, 999, 0⟩, ⟨999, 996, 0⟩]
    let outerRound : Path64 :=
      #[⟨0, -500, 0⟩, ⟨1000, -500, 0⟩, ⟨1354, -354, 0⟩, ⟨1500, 0, 0⟩,
        ⟨1500, 1000, 0⟩, ⟨1354, 1354, 0⟩, ⟨1000, 1500, 0⟩, ⟨0, 1500, 0⟩,
        ⟨-354, 1354, 0⟩, ⟨-500, 1000, 0⟩, ⟨-500, 0, 0⟩, ⟨-354, -354, 0⟩]
    let holeRawOffset : Path64 :=
      #[⟨1295, 1399, 0⟩, ⟨995, 999, 0⟩, ⟨995, 499, 0⟩, ⟨999, 499, 0⟩, ⟨999, 999, 0⟩,
        ⟨499, 999, 0⟩, ⟨499, 996, 0⟩, ⟨999, 996, 0⟩, ⟨1299, 1396, 0⟩]
    let pt : Point64 := ⟨1297, 1397, 0⟩
    ValidSimplePolygonWithHoles outer [hole] ∧
    (pt.x - 1000) * (pt.x - 1000) + (pt.y - 1000) * (pt.y - 1000) < 500 * 500 ∧
    windingNumber64 pt outerRound = 0 ∧
    windingNumber64 pt holeRawOffset = 1 ∧
    isFilledOffset false (windingNumber64 pt outerRound + windingNumber64 pt holeRawOffset) =
      true ∧
    isFilledOffset false
      (windingNumber64 pt outerRound + sumCleanedHoles false [windingNumber64 pt holeRawOffset]) =
      false := by
  dsimp only
  refine ⟨?_, by decide, by decide, by decide, by decide, by decide⟩
  refine ⟨by decide, ?_⟩
  intro h hh
  simp only [List.mem_singleton] at hh
  subst hh
  refine ⟨by decide, by decide, ?_⟩
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl <;>
    (unfold pointInPolygon64; rw [findFirstNotY64]; decide)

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

/--
  Coincident-XY Z-Callback Invocation (Fix O1 / Issue #1087):
  Even when the intersection point `ip` equals an input vertex in 2D `(x, y)`
  (`ip.eq2D bot1 = true`) and two coinciding input points share `(x, y)` (`bot1.eq2D bot2 = true`)
  while carrying arbitrary (possibly distinct!) `z` values, `zcbFixed` preserves `(ip.x, ip.y)`
  (so `ip'` still coincides in 2D with both `bot1` and `bot2`) and ALWAYS invokes `cb` with all
  four original endpoints `(bot1, top1, bot2, top2)` and `ip'`.
-/
theorem zcbFixed_invoked_on_coincident_xy
    (cb : Point64 → Point64 → Point64 → Point64 → Point64 → Point64)
    (bot1 top1 bot2 top2 ip : Point64)
    (hxy1 : ip.eq2D bot1 = true) (hxy2 : bot1.eq2D bot2 = true) :
    let ip' := zcbDefault bot1 top1 bot2 top2 ip
    ip'.eq2D bot1 = true ∧ ip'.eq2D bot2 = true ∧
    zcbFixed (some cb) bot1 top1 bot2 top2 ip = cb bot1 top1 bot2 top2 ip' := by
  have hspec := zcbFixed_spec (some cb) bot1 top1 bot2 top2 ip
  dsimp only at hspec ⊢
  rcases hspec with ⟨hx, hy, hcall⟩
  refine ⟨?_, ?_, hcall⟩
  · unfold Point64.eq2D at hxy1 ⊢
    rw [hx, hy]
    exact hxy1
  · unfold Point64.eq2D at hxy1 hxy2 ⊢
    simp only [Bool.and_eq_true, beq_iff_eq] at hxy1 hxy2 ⊢
    exact ⟨by rw [hx, hxy1.1, hxy2.1], by rw [hy, hxy1.2, hxy2.2]⟩

end

end LeanQbe.T.Examples.Clipper2.Proofs
