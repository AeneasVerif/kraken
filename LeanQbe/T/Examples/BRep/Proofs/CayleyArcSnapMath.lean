/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.BRep.Ref.ProfilesCert
public import LeanQbe.T.Examples.BRep.Proofs.ProfilesCertMath
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Native.Std3Guard
import Init.Omega
import Init.Data.Rat.Lemmas
import Init.Grind.Ordered.Rat

/-!
# Exact Cayley / Stereographic Rational Arc Snapping
  (`LeanQbe/T/Examples/BRep/Proofs/CayleyArcSnapMath.lean`)

100% `<= std3`, `0 sorry`, zero Mathlib pure mathematical soundness proofs backing
`brep_prof_snap_arc_cayley_f64`, `brep_prof_snap_arc_anchored_start_f64`, and
`brep_prof_snap_arc_f64` in `BRep/runtime/brep_profiles_extrude.inc`:

1. **Exact Circle & Pure-`Q` (`sf_d = 1`) Identities:**
   * `cayley_unit_circle`: `cayleyCos t ^ 2 + cayleySin t ^ 2 = 1` for ALL `t : Rat`.
   * `cayleyArcPt_on_circle` & `cayleyArcPtHalf_on_circle`:
     `(x(t) - cx)^2 + (y(t) - cy)^2 = R^2` for ALL `cx cy R t : Rat` and both half-planes,
     guaranteeing squarefree part `sf_d = 1` in pure `Q` (`deg = 1`, zero quadratic field blowup!).
   * `cayleyArc_anchored_start_on_circle`: exact anchor-preserving arc-to-arc sewing
     (`C = P0 + R*e(t0)`, `P1 = C + R*e(t1)` keeps `P0` bit-identical with
     `|P0-C|^2 = |P1-C|^2 = R^2`).

2. **Exact `Arc2DCertOk` Compatibility (`ProfilesCertMath.lean`):**
   * `cayley_pythagorean_triple`: exact cleared-denominator integer circle identity.
   * `mkCayleyArc2DCert_ok` & `cayley_arc_cert_exact_sound`: every bounded Cayley-snapped arc
     satisfies `Arc2DCertOk` and composes directly with `arc2d_exact_circle_sound`.

3. **Exact Lipschitz & Bounded-Deviation Accuracy:**
   * `cayley_chord_sq`: exact rational chord identity
     `||e(t1) - e(t0)||^2 = 4*(t1 - t0)^2 / ((1 + t0^2)*(1 + t1^2))`.
   * `cayley_lipschitz_sq` & `cayleyArcPt_deviation_sq`:
     `||P(t1) - P(t0)||^2 <= 4 * R^2 * (t1 - t0)^2` for ALL `t0, t1 : Rat`.
   * `cayleyArcPt_snap_component_bound`: combined center, radius, and half-angle tangent snap error
     bound `|x_snap - x_exact| <= ec + er + 2*|R|*et` (and identically for `y`).

4. **Injectivity & Sweep-Orientation Preservation:**
   * `cayley_injective` & `cayley_cross_identity` & `cayley_sweep_ccw_pos`:
     strict CCW orientation preservation across `t0 < t1` on `[-1, 1]`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.BRep.Proofs

open LeanQbe.T.Examples.BRep.Ref

@[expose] public section

/-! ## 1. Pure Rational Cayley / Stereographic Arc Definitions -/

/-- Stereographic denominator `1 + t^2` over `Rat` (strictly positive for all `t : Rat`). -/
def cayleyDen (t : Rat) : Rat := 1 + t * t

/-- Rational Cayley cosine `(1 - t^2) / (1 + t^2)`. -/
def cayleyCos (t : Rat) : Rat := (1 - t * t) / cayleyDen t

/-- Rational Cayley sine `(2 * t) / (1 + t^2)`. -/
def cayleySin (t : Rat) : Rat := (2 * t) / cayleyDen t

/-- Pole-free half-plane Cayley unit vector (`flip = false` for `dx >= 0`, `flip = true` for
`dx < 0`, matching `prof_cayley_unit_vec_f64` with `|t| <= 1` always!). -/
def cayleyUnitHalf (t : Rat) (flip : Bool) : Rat × Rat :=
  if flip then (-cayleyCos t, -cayleySin t) else (cayleyCos t, cayleySin t)

/-- Exact Cayley-snapped 2D circular arc point `P(t) = (cx + R*c(t), cy + R*s(t))`. -/
def cayleyArcPt (cx cy R t : Rat) : Rat × Rat :=
  (cx + R * cayleyCos t, cy + R * cayleySin t)

/-- Pole-free half-plane Cayley-snapped 2D circular arc point. -/
def cayleyArcPtHalf (cx cy R t : Rat) (flip : Bool) : Rat × Rat :=
  let e := cayleyUnitHalf t flip
  (cx + R * e.1, cy + R * e.2)

/-- Squared Euclidean distance in `Rat^2`. -/
def ratSqDist (p q : Rat × Rat) : Rat :=
  (p.1 - q.1) * (p.1 - q.1) + (p.2 - q.2) * (p.2 - q.2)

/-- Cleared-denominator integer `Arc2DCertModel` produced from Cayley center `(cx, cy)`,
radius `R`, and rational half-angle tangents `t0 = p0/q0`, `t1 = p1/q1`.
Scaled by common factor `D = (q0^2 + p0^2) * (q1^2 + p1^2)` so center and both endpoints
are exact integers satisfying `arcSqDist = (R * D)^2` identically. -/
def mkCayleyArc2DCert (cx cy R p0 q0 p1 q1 ccw : Int) : Arc2DCertModel :=
  let d0 := q0 * q0 + p0 * p0
  let d1 := q1 * q1 + p1 * p1
  let D  := d0 * d1
  { cx  := cx * D
    cy  := cy * D
    sx  := cx * D + R * (q0 * q0 - p0 * p0) * d1
    sy  := cy * D + R * (2 * p0 * q0) * d1
    ex  := cx * D + R * (q1 * q1 - p1 * p1) * d0
    ey  := cy * D + R * (2 * p1 * q1) * d0
    ccw := ccw
    pad := 0 }

end

/-! ## 2. Elementary `Rat` Positivity & Square Helpers -/

private theorem rat_sq_nonneg (x : Rat) : (0 : Rat) ≤ x * x := by
  by_cases hx : (0 : Rat) ≤ x
  · exact Rat.mul_nonneg hx hx
  · have hnx : (0 : Rat) ≤ -x := by grind
    have hmul : (0 : Rat) ≤ (-x) * (-x) := Rat.mul_nonneg hnx hnx
    have heq : (-x) * (-x) = x * x := by grind
    grind

private theorem rat_mul_pos_of_pos {a b : Rat} (ha : (0 : Rat) < a) (hb : (0 : Rat) < b) :
    (0 : Rat) < a * b := by
  have hnn : (0 : Rat) ≤ a * b := Rat.mul_nonneg (by grind) (by grind)
  have hne : a * b ≠ 0 := by
    intro h0
    rcases Rat.mul_eq_zero.mp h0 with h1 | h2 <;> grind
  grind

private theorem rat_div_nonneg {a b : Rat} (ha : (0 : Rat) ≤ a) (hb : (0 : Rat) < b) :
    (0 : Rat) ≤ a / b := by
  have hinv_nn : (0 : Rat) ≤ b⁻¹ := by
    by_cases hi : (0 : Rat) ≤ b⁻¹
    · exact hi
    · have hneg : (0 : Rat) ≤ -b⁻¹ := by grind
      have hp : (0 : Rat) ≤ b * (-b⁻¹) := Rat.mul_nonneg (by grind) hneg
      have hbn : b ≠ 0 := by grind
      have hmul : b * b⁻¹ = 1 := Rat.mul_inv_cancel b hbn
      have h1 : b * (-b⁻¹) = -1 := by grind
      grind
  rw [Rat.div_def]
  exact Rat.mul_nonneg ha hinv_nn

private theorem rat_div_le_of_ge_one {a d : Rat} (ha : (0 : Rat) ≤ a) (hd : (1 : Rat) ≤ d) :
    a / d ≤ a := by
  have hd_pos : (0 : Rat) < d := by grind
  have hd_ne : d ≠ 0 := by grind
  have hdiff : a - a / d = (a * (d - 1)) / d := by
    have h1 : (a - a / d) * d = a * (d - 1) := by
      have hc : (a / d) * d = a := by
        rw [Rat.div_def, Rat.mul_assoc, Rat.inv_mul_cancel d hd_ne, Rat.mul_one]
      grind
    have h2 : ((a - a / d) * d) / d = (a * (d - 1)) / d := congrArg (· / d) h1
    rw [Rat.div_def, Rat.mul_assoc, Rat.mul_inv_cancel d hd_ne, Rat.mul_one] at h2
    exact h2
  have hnum_nn : (0 : Rat) ≤ a * (d - 1) := Rat.mul_nonneg ha (by grind)
  have hq_nn : (0 : Rat) ≤ (a * (d - 1)) / d := rat_div_nonneg hnum_nn hd_pos
  grind

private theorem rat_abs_le_iff {x e : Rat} :
    (-e ≤ x ∧ x ≤ e) ↔ (x ≤ e ∧ -x ≤ e) := by
  grind

private theorem rat_sq_le_of_abs_le {x e : Rat} (h1 : -e ≤ x) (h2 : x ≤ e) :
    x * x ≤ e * e := by
  have hprod : (0 : Rat) ≤ (e - x) * (e + x) := Rat.mul_nonneg (by grind) (by grind)
  have hid : (e - x) * (e + x) = e * e - x * x := by grind
  grind

private theorem rat_abs_le_of_sq_le {x e : Rat} (he : (0 : Rat) ≤ e) (hsq : x * x ≤ e * e) :
    -e ≤ x ∧ x ≤ e := by
  constructor
  · by_cases h : -e ≤ x
    · exact h
    · have hgt : (0 : Rat) < (-e) - x := by grind
      have hpos : (0 : Rat) < ((-e) - x) * (e - x) :=
        rat_mul_pos_of_pos hgt (by grind)
      have hid : ((-e) - x) * (e - x) = x * x - e * e := by grind
      grind
  · by_cases h : x ≤ e
    · exact h
    · have hgt : (0 : Rat) < x - e := by grind
      have hpos : (0 : Rat) < (x - e) * (x + e) :=
        rat_mul_pos_of_pos hgt (by grind)
      have hid : (x - e) * (x + e) = x * x - e * e := by grind
      grind

private theorem rat_abs_mul_le {a b A B : Rat} (hA : (0 : Rat) ≤ A) (hB : (0 : Rat) ≤ B)
    (ha1 : -A ≤ a) (ha2 : a ≤ A) (hb1 : -B ≤ b) (hb2 : b ≤ B) :
    -(A * B) ≤ a * b ∧ a * b ≤ A * B := by
  have ha_sq := rat_sq_le_of_abs_le ha1 ha2
  have hb_sq := rat_sq_le_of_abs_le hb1 hb2
  have ha2_nn : (0 : Rat) ≤ a * a := rat_sq_nonneg a
  have hB2_nn : (0 : Rat) ≤ B * B := rat_sq_nonneg B
  have h1 : (a * a) * (b * b) ≤ (a * a) * (B * B) := by
    have hdiff : (0 : Rat) ≤ (a * a) * (B * B - b * b) := Rat.mul_nonneg ha2_nn (by grind)
    grind
  have h2 : (a * a) * (B * B) ≤ (A * A) * (B * B) := by
    have hdiff : (0 : Rat) ≤ (A * A - a * a) * (B * B) := Rat.mul_nonneg (by grind) hB2_nn
    grind
  have hsq : (a * b) * (a * b) ≤ (A * B) * (A * B) := by
    have he1 : (a * b) * (a * b) = (a * a) * (b * b) := by grind
    have he2 : (A * B) * (A * B) = (A * A) * (B * B) := by grind
    grind
  exact rat_abs_le_of_sq_le (Rat.mul_nonneg hA hB) hsq

/-! ## 3. Exact Circle & Pure-`Q` (`sf_d = 1`) Theorems -/

/-- The stereographic denominator `1 + t^2` is strictly `>= 1` (hence strictly positive). -/
public theorem cayleyDen_ge_one (t : Rat) : (1 : Rat) ≤ cayleyDen t := by
  unfold cayleyDen
  have hsq := rat_sq_nonneg t
  grind

/-- The stereographic denominator `1 + t^2` is strictly positive for all `t : Rat`. -/
public theorem cayleyDen_pos (t : Rat) : (0 : Rat) < cayleyDen t := by
  have h := cayleyDen_ge_one t
  grind

/-- The stereographic denominator `1 + t^2` is nonzero for all `t : Rat`. -/
public theorem cayleyDen_ne_zero (t : Rat) : cayleyDen t ≠ 0 := by
  have h := cayleyDen_pos t
  grind

/-- **Exact Unit Circle Identity (`cayley_unit_circle`):**
For ALL `t : Rat`, `((1 - t^2)/(1 + t^2))^2 + (2*t/(1 + t^2))^2 = 1` identically in `Q`. -/
public theorem cayley_unit_circle (t : Rat) :
    cayleyCos t * cayleyCos t + cayleySin t * cayleySin t = 1 := by
  unfold cayleyCos cayleySin
  have hd : cayleyDen t ≠ 0 := cayleyDen_ne_zero t
  have hmul :
      (cayleyCos t * cayleyCos t + cayleySin t * cayleySin t) * (cayleyDen t * cayleyDen t) =
      cayleyDen t * cayleyDen t := by
    unfold cayleyCos cayleySin
    have hc : ((1 - t * t) / cayleyDen t) * cayleyDen t = 1 - t * t := by
      rw [Rat.div_def, Rat.mul_assoc, Rat.inv_mul_cancel _ hd, Rat.mul_one]
    have hs : ((2 * t) / cayleyDen t) * cayleyDen t = 2 * t := by
      rw [Rat.div_def, Rat.mul_assoc, Rat.inv_mul_cancel _ hd, Rat.mul_one]
    have h1 :
        ((1 - t * t) / cayleyDen t) * ((1 - t * t) / cayleyDen t) *
          (cayleyDen t * cayleyDen t) =
        (1 - t * t) * (1 - t * t) := by
      calc ((1 - t * t) / cayleyDen t) * ((1 - t * t) / cayleyDen t) *
            (cayleyDen t * cayleyDen t)
          = (((1 - t * t) / cayleyDen t) * cayleyDen t) *
              (((1 - t * t) / cayleyDen t) * cayleyDen t) := by grind
        _ = (1 - t * t) * (1 - t * t) := by rw [hc]
    have h2 : ((2 * t) / cayleyDen t) * ((2 * t) / cayleyDen t) * (cayleyDen t * cayleyDen t) =
        (2 * t) * (2 * t) := by
      calc ((2 * t) / cayleyDen t) * ((2 * t) / cayleyDen t) * (cayleyDen t * cayleyDen t)
          = (((2 * t) / cayleyDen t) * cayleyDen t) *
              (((2 * t) / cayleyDen t) * cayleyDen t) := by grind
        _ = (2 * t) * (2 * t) := by rw [hs]
    have hpoly : (1 - t * t) * (1 - t * t) + (2 * t) * (2 * t) = cayleyDen t * cayleyDen t := by
      unfold cayleyDen; grind
    grind
  have hd2 : cayleyDen t * cayleyDen t ≠ 0 := by
    intro h0; rcases Rat.mul_eq_zero.mp h0 with h | h <;> exact hd h
  have hsub :
      (cayleyCos t * cayleyCos t + cayleySin t * cayleySin t - 1) *
        (cayleyDen t * cayleyDen t) = 0 := by
    unfold cayleyCos cayleySin at hmul ⊢; grind
  rcases Rat.mul_eq_zero.mp hsub with h | h
  · unfold cayleyCos cayleySin at h; grind
  · exact absurd h hd2

/-- Pole-free half-plane Cayley unit vector lies on the exact unit circle for both half-planes. -/
public theorem cayleyUnitHalf_on_unit_circle (t : Rat) (flip : Bool) :
    let e := cayleyUnitHalf t flip
    e.1 * e.1 + e.2 * e.2 = 1 := by
  have hu := cayley_unit_circle t
  cases flip <;> simp only [cayleyUnitHalf, Bool.false_eq_true, ↓reduceIte] <;> grind

/-- **Exact Circle Incidence (`cayleyArcPt_on_circle`):**
For ALL `cx cy R t : Rat`, the Cayley-snapped arc point `P(t)` satisfies
`(P(t).1 - cx)^2 + (P(t).2 - cy)^2 = R^2` — an exact rational square
(`sf_d = 1`, pure `Q`, `deg = 1`)! -/
public theorem cayleyArcPt_on_circle (cx cy R t : Rat) :
    ratSqDist (cayleyArcPt cx cy R t) (cx, cy) = R * R := by
  unfold ratSqDist cayleyArcPt
  have hu := cayley_unit_circle t
  have hfact :
      (cx + R * cayleyCos t - cx) * (cx + R * cayleyCos t - cx) +
      (cy + R * cayleySin t - cy) * (cy + R * cayleySin t - cy) =
      (R * R) * (cayleyCos t * cayleyCos t + cayleySin t * cayleySin t) := by grind
  rw [hfact, hu, Rat.mul_one]

/-- Pole-free half-plane Cayley arc point satisfies `(x - cx)^2 + (y - cy)^2 = R^2` in pure `Q`. -/
public theorem cayleyArcPtHalf_on_circle (cx cy R t : Rat) (flip : Bool) :
    ratSqDist (cayleyArcPtHalf cx cy R t flip) (cx, cy) = R * R := by
  unfold ratSqDist cayleyArcPtHalf
  have hu := cayleyUnitHalf_on_unit_circle t flip
  dsimp only at hu ⊢
  have hfact :
      (cx + R * (cayleyUnitHalf t flip).1 - cx) * (cx + R * (cayleyUnitHalf t flip).1 - cx) +
      (cy + R * (cayleyUnitHalf t flip).2 - cy) * (cy + R * (cayleyUnitHalf t flip).2 - cy) =
      (R * R) * ((cayleyUnitHalf t flip).1 * (cayleyUnitHalf t flip).1 +
                 (cayleyUnitHalf t flip).2 * (cayleyUnitHalf t flip).2) := by grind
  rw [hfact, hu, Rat.mul_one]

/-- **Exact Equidistance of Both Arc Endpoints (`cayleyArc_equidistant`):**
Any two Cayley-snapped endpoints `P0 = P(t0, f0)` and `P1 = P(t1, f1)` on circle `(cx, cy, R)`
have identical exact rational squared radius `R^2` (`sf_d = 1` in pure `Q`). -/
public theorem cayleyArc_equidistant (cx cy R t0 t1 : Rat) (f0 f1 : Bool) :
    ratSqDist (cayleyArcPtHalf cx cy R t0 f0) (cx, cy) =
      ratSqDist (cayleyArcPtHalf cx cy R t1 f1) (cx, cy) ∧
    ratSqDist (cayleyArcPtHalf cx cy R t0 f0) (cx, cy) = R * R := by
  rw [cayleyArcPtHalf_on_circle, cayleyArcPtHalf_on_circle]
  exact ⟨rfl, rfl⟩

/-- **Anchor-Preserving Arc-to-Arc Sewing Soundness (`cayleyArc_anchored_start_on_circle`):**
Models `brep_prof_snap_arc_anchored_start_f64`: keeping exact rational start `P0 = (p0x, p0y)`
untouched and placing `C = P0 + R*e0`, `P1 = C + R*e1` guarantees BOTH `|P0 - C|^2 = R^2`
and `|P1 - C|^2 = R^2` identically in pure `Q` (`sf_d = 1`)! -/
public theorem cayleyArc_anchored_start_on_circle (p0x p0y R t0 t1 : Rat) (f0 f1 : Bool) :
    let e0 := cayleyUnitHalf t0 f0
    let e1 := cayleyUnitHalf t1 f1
    let C  := (p0x + R * e0.1, p0y + R * e0.2)
    let P1 := (C.1 + R * e1.1, C.2 + R * e1.2)
    ratSqDist (p0x, p0y) C = R * R ∧ ratSqDist P1 C = R * R := by
  have hu0 := cayleyUnitHalf_on_unit_circle t0 f0
  have hu1 := cayleyUnitHalf_on_unit_circle t1 f1
  dsimp only [ratSqDist] at hu0 hu1 ⊢
  constructor
  · have h1 :
        (p0x - (p0x + R * (cayleyUnitHalf t0 f0).1)) *
          (p0x - (p0x + R * (cayleyUnitHalf t0 f0).1)) +
        (p0y - (p0y + R * (cayleyUnitHalf t0 f0).2)) *
          (p0y - (p0y + R * (cayleyUnitHalf t0 f0).2)) =
        (R * R) * ((cayleyUnitHalf t0 f0).1 * (cayleyUnitHalf t0 f0).1 +
                   (cayleyUnitHalf t0 f0).2 * (cayleyUnitHalf t0 f0).2) := by grind
    rw [h1, hu0, Rat.mul_one]
  · have h2 : (p0x + R * (cayleyUnitHalf t0 f0).1 + R * (cayleyUnitHalf t1 f1).1 -
          (p0x + R * (cayleyUnitHalf t0 f0).1)) *
        (p0x + R * (cayleyUnitHalf t0 f0).1 + R * (cayleyUnitHalf t1 f1).1 -
          (p0x + R * (cayleyUnitHalf t0 f0).1)) +
        (p0y + R * (cayleyUnitHalf t0 f0).2 + R * (cayleyUnitHalf t1 f1).2 -
          (p0y + R * (cayleyUnitHalf t0 f0).2)) *
        (p0y + R * (cayleyUnitHalf t0 f0).2 + R * (cayleyUnitHalf t1 f1).2 -
          (p0y + R * (cayleyUnitHalf t0 f0).2)) =
        (R * R) * ((cayleyUnitHalf t1 f1).1 * (cayleyUnitHalf t1 f1).1 +
                   (cayleyUnitHalf t1 f1).2 * (cayleyUnitHalf t1 f1).2) := by grind
    rw [h2, hu1, Rat.mul_one]

/-- Cardinal axis exactness: `t = 0` -> `(1, 0)`, `t = 1` -> `(0, 1)`, `t = -1` -> `(0, -1)`,
and `flip = true, t = 0` -> `(-1, 0)` (pole-free at `180 deg`!). -/
public theorem cayley_cardinals_exact :
    cayleyUnitHalf 0 false = (1, 0) ∧
    cayleyUnitHalf 1 false = (0, 1) ∧
    cayleyUnitHalf (-1) false = (0, -1) ∧
    cayleyUnitHalf 0 true = (-1, 0) := by
  have hc0 : cayleyCos 0 = 1 := by
    unfold cayleyCos cayleyDen
    have h1 : (1 : Rat) - 0 * 0 = 1 := by grind
    have h2 : (1 : Rat) + 0 * 0 = 1 := by grind
    rw [h1, h2, Rat.div_def, Rat.mul_inv_cancel _ (by decide)]
  have hs0 : cayleySin 0 = 0 := by
    unfold cayleySin cayleyDen
    have h1 : (2 : Rat) * 0 = 0 := by grind
    rw [h1, Rat.div_def, Rat.zero_mul]
  have hc1 : cayleyCos 1 = 0 := by
    unfold cayleyCos cayleyDen
    have h1 : (1 : Rat) - 1 * 1 = 0 := by grind
    rw [h1, Rat.div_def, Rat.zero_mul]
  have hs1 : cayleySin 1 = 1 := by
    unfold cayleySin cayleyDen
    have h1 : (2 : Rat) * 1 = 2 := by grind
    have h2 : (1 : Rat) + 1 * 1 = 2 := by grind
    rw [h1, h2, Rat.div_def, Rat.mul_inv_cancel _ (by decide)]
  have hcm1 : cayleyCos (-1) = 0 := by
    unfold cayleyCos cayleyDen
    have h1 : (1 : Rat) - (-1) * (-1) = 0 := by grind
    rw [h1, Rat.div_def, Rat.zero_mul]
  have hsm1 : cayleySin (-1) = -1 := by
    unfold cayleySin cayleyDen
    have h1 : (2 : Rat) * (-1) = -(2 : Rat) := by grind
    have h2 : (1 : Rat) + (-1) * (-1) = 2 := by grind
    rw [h1, h2, Rat.div_def, Rat.neg_mul, Rat.mul_inv_cancel _ (by decide)]
  simp only [cayleyUnitHalf, Bool.false_eq_true, ↓reduceIte, hc0, hs0, hc1, hs1, hcm1, hsm1]
  have hnz : -(0 : Rat) = 0 := by grind
  rw [hnz]
  exact ⟨trivial, trivial, trivial, rfl⟩

/-! ## 4. Exact `Arc2DCertOk` Compatibility with `ProfilesCertMath.lean` -/

/-- Cleared-denominator integer Pythagorean identity backing `mkCayleyArc2DCert`. -/
public theorem cayley_pythagorean_triple (p q : Int) :
    (q * q - p * p) * (q * q - p * p) + (2 * p * q) * (2 * p * q) =
      (q * q + p * p) * (q * q + p * p) := by
  grind

/-- **Exact `Arc2DCertOk` Compatibility Theorem (`mkCayleyArc2DCert_ok`):**
Any bounded cleared-denominator Cayley arc `(cx, cy, R, p0/q0, p1/q1)` with `R > 0`, `q0 > 0`,
`q1 > 0`, and `ccw ∈ {0, 1}` satisfies the exact `Arc2DCertOk` predicate verified by our live
x86-64 `BrepArc2DCert` checker! -/
public theorem mkCayleyArc2DCert_ok {cx cy R p0 q0 p1 q1 ccw : Int}
    (hR : 0 < R) (hq0 : 0 < q0) (hq1 : 0 < q1)
    (hccw0 : 0 ≤ ccw) (hccw1 : ccw ≤ 1)
    (hBnd : let a := mkCayleyArc2DCert cx cy R p0 q0 p1 q1 ccw
      arcCoordBounded a.cx ∧ arcCoordBounded a.cy ∧
      arcCoordBounded a.sx ∧ arcCoordBounded a.sy ∧
      arcCoordBounded a.ex ∧ arcCoordBounded a.ey) :
    Arc2DCertOk (mkCayleyArc2DCert cx cy R p0 q0 p1 q1 ccw) := by
  rcases hBnd with ⟨hcx, hcy, hsx, hsy, hex, hey⟩
  refine ⟨hcx, hcy, hsx, hsy, hex, hey, hccw0, hccw1, ?_, ?_⟩
  · unfold mkCayleyArc2DCert arcSqDist
    dsimp only
    have htrip0 := cayley_pythagorean_triple p0 q0
    have hsq :
        (cx * ((q0 * q0 + p0 * p0) * (q1 * q1 + p1 * p1)) +
            R * (q0 * q0 - p0 * p0) * (q1 * q1 + p1 * p1) -
            cx * ((q0 * q0 + p0 * p0) * (q1 * q1 + p1 * p1))) *
          (cx * ((q0 * q0 + p0 * p0) * (q1 * q1 + p1 * p1)) +
            R * (q0 * q0 - p0 * p0) * (q1 * q1 + p1 * p1) -
            cx * ((q0 * q0 + p0 * p0) * (q1 * q1 + p1 * p1))) +
        (cy * ((q0 * q0 + p0 * p0) * (q1 * q1 + p1 * p1)) +
            R * (2 * p0 * q0) * (q1 * q1 + p1 * p1) -
            cy * ((q0 * q0 + p0 * p0) * (q1 * q1 + p1 * p1))) *
          (cy * ((q0 * q0 + p0 * p0) * (q1 * q1 + p1 * p1)) +
            R * (2 * p0 * q0) * (q1 * q1 + p1 * p1) -
            cy * ((q0 * q0 + p0 * p0) * (q1 * q1 + p1 * p1))) =
        (R * ((q0 * q0 + p0 * p0) * (q1 * q1 + p1 * p1))) *
          (R * ((q0 * q0 + p0 * p0) * (q1 * q1 + p1 * p1))) := by grind
    rw [hsq]
    have hd0 : 0 < q0 * q0 + p0 * p0 := by
      have h1 : 0 < q0 * q0 := Int.mul_pos hq0 hq0
      have h2 : 0 ≤ p0 * p0 := by
        by_cases hp : 0 ≤ p0
        · exact Int.mul_nonneg hp hp
        · have : 0 ≤ -p0 := by omega
          have := Int.mul_nonneg this this
          rw [Int.neg_mul_neg] at this; exact this
      omega
    have hd1 : 0 < q1 * q1 + p1 * p1 := by
      have h1 : 0 < q1 * q1 := Int.mul_pos hq1 hq1
      have h2 : 0 ≤ p1 * p1 := by
        by_cases hp : 0 ≤ p1
        · exact Int.mul_nonneg hp hp
        · have : 0 ≤ -p1 := by omega
          have := Int.mul_nonneg this this
          rw [Int.neg_mul_neg] at this; exact this
      omega
    have hD : 0 < R * ((q0 * q0 + p0 * p0) * (q1 * q1 + p1 * p1)) :=
      Int.mul_pos hR (Int.mul_pos hd0 hd1)
    exact Int.mul_pos hD hD
  · unfold mkCayleyArc2DCert arcSqDist
    dsimp only
    have htrip0 := cayley_pythagorean_triple p0 q0
    have htrip1 := cayley_pythagorean_triple p1 q1
    grind

/-- **Composed Soundness with `ProfilesCertMath.arc2d_exact_circle_sound`:**
Every valid Cayley-snapped arc satisfies the full `ProfilesCertMath` circle-incidence and
perpendicular-bisector theorem with an exact integer square radius `r2 = (R * D)^2`! -/
public theorem cayley_arc_cert_exact_sound {cx cy R p0 q0 p1 q1 ccw : Int}
    (hR : 0 < R) (hq0 : 0 < q0) (hq1 : 0 < q1)
    (hccw0 : 0 ≤ ccw) (hccw1 : ccw ≤ 1)
    (hBnd : let a := mkCayleyArc2DCert cx cy R p0 q0 p1 q1 ccw
      arcCoordBounded a.cx ∧ arcCoordBounded a.cy ∧
      arcCoordBounded a.sx ∧ arcCoordBounded a.sy ∧
      arcCoordBounded a.ex ∧ arcCoordBounded a.ey) :
    let a := mkCayleyArc2DCert cx cy R p0 q0 p1 q1 ccw
    (∃ r2 : Int, 0 < r2 ∧
      (a.sx - a.cx) * (a.sx - a.cx) + (a.sy - a.cy) * (a.sy - a.cy) = r2 ∧
      (a.ex - a.cx) * (a.ex - a.cx) + (a.ey - a.cy) * (a.ey - a.cy) = r2) ∧
    (a.sx ≠ a.cx ∨ a.sy ≠ a.cy) ∧
    (a.ex ≠ a.cx ∨ a.ey ≠ a.cy) ∧
    (a.ccw = 0 ∨ a.ccw = 1) ∧
    2 * (a.cx * (a.ex - a.sx) + a.cy * (a.ey - a.sy)) =
      (a.ex * a.ex + a.ey * a.ey) - (a.sx * a.sx + a.sy * a.sy) :=
  arc2d_exact_circle_sound (mkCayleyArc2DCert_ok hR hq0 hq1 hccw0 hccw1 hBnd)

/-- Concrete non-90° Cayley arc witness (0° to 36.87°, `t0 = 0/1`, `t1 = 1/3`, `R = 10`) certified
by `Arc2DCertOk`. -/
public theorem cayley_non90_37deg_cert_ok :
    Arc2DCertOk (mkCayleyArc2DCert 0 0 10 0 1 1 3 1) := by
  apply mkCayleyArc2DCert_ok (by omega) (by omega) (by omega) (by omega) (by omega)
  unfold mkCayleyArc2DCert arcCoordBounded profArcCoordBound
  dsimp only
  omega

/-- Concrete non-90° Cayley arc witness (0° to 45.24°, `t0 = 0/1`, `t1 = 5/12`, `R = 10`) certified
by `Arc2DCertOk`. -/
public theorem cayley_non90_45deg_cert_ok :
    Arc2DCertOk (mkCayleyArc2DCert 0 0 10 0 1 5 12 1) := by
  apply mkCayleyArc2DCert_ok (by omega) (by omega) (by omega) (by omega) (by omega)
  unfold mkCayleyArc2DCert arcCoordBounded profArcCoordBound
  dsimp only
  omega

/-! ## 5. Exact Lipschitz & Bounded-Deviation Accuracy Theorems -/

/-- **Exact Rational Cayley Chord Identity (`cayley_chord_sq`):**
For ALL `t0, t1 : Rat`:
`||e(t1) - e(t0)||^2 = 4 * (t1 - t0)^2 / ((1 + t0^2) * (1 + t1^2))`. -/
public theorem cayley_chord_sq (t0 t1 : Rat) :
    ratSqDist (cayleyCos t1, cayleySin t1) (cayleyCos t0, cayleySin t0) =
      (4 * (t1 - t0) * (t1 - t0)) / (cayleyDen t0 * cayleyDen t1) := by
  unfold ratSqDist cayleyCos cayleySin
  have hd0 : cayleyDen t0 ≠ 0 := cayleyDen_ne_zero t0
  have hd1 : cayleyDen t1 ≠ 0 := cayleyDen_ne_zero t1
  have hdd : cayleyDen t0 * cayleyDen t1 ≠ 0 := by
    intro h0; rcases Rat.mul_eq_zero.mp h0 with h | h
    · exact hd0 h
    · exact hd1 h
  have hc0 : ((1 - t0 * t0) / cayleyDen t0) * cayleyDen t0 = 1 - t0 * t0 := by
    rw [Rat.div_def, Rat.mul_assoc, Rat.inv_mul_cancel _ hd0, Rat.mul_one]
  have hs0 : ((2 * t0) / cayleyDen t0) * cayleyDen t0 = 2 * t0 := by
    rw [Rat.div_def, Rat.mul_assoc, Rat.inv_mul_cancel _ hd0, Rat.mul_one]
  have hc1 : ((1 - t1 * t1) / cayleyDen t1) * cayleyDen t1 = 1 - t1 * t1 := by
    rw [Rat.div_def, Rat.mul_assoc, Rat.inv_mul_cancel _ hd1, Rat.mul_one]
  have hs1 : ((2 * t1) / cayleyDen t1) * cayleyDen t1 = 2 * t1 := by
    rw [Rat.div_def, Rat.mul_assoc, Rat.inv_mul_cancel _ hd1, Rat.mul_one]
  have hdx : (((1 - t1 * t1) / cayleyDen t1) - ((1 - t0 * t0) / cayleyDen t0)) *
      (cayleyDen t0 * cayleyDen t1) =
      (1 - t1 * t1) * cayleyDen t0 - (1 - t0 * t0) * cayleyDen t1 := by
    calc (((1 - t1 * t1) / cayleyDen t1) - ((1 - t0 * t0) / cayleyDen t0)) *
          (cayleyDen t0 * cayleyDen t1)
        = (((1 - t1 * t1) / cayleyDen t1) * cayleyDen t1) * cayleyDen t0 -
          (((1 - t0 * t0) / cayleyDen t0) * cayleyDen t0) * cayleyDen t1 := by grind
      _ = (1 - t1 * t1) * cayleyDen t0 - (1 - t0 * t0) * cayleyDen t1 := by rw [hc1, hc0]
  have hdy : (((2 * t1) / cayleyDen t1) - ((2 * t0) / cayleyDen t0)) *
      (cayleyDen t0 * cayleyDen t1) =
      (2 * t1) * cayleyDen t0 - (2 * t0) * cayleyDen t1 := by
    calc (((2 * t1) / cayleyDen t1) - ((2 * t0) / cayleyDen t0)) * (cayleyDen t0 * cayleyDen t1)
        = (((2 * t1) / cayleyDen t1) * cayleyDen t1) * cayleyDen t0 -
          (((2 * t0) / cayleyDen t0) * cayleyDen t0) * cayleyDen t1 := by grind
      _ = (2 * t1) * cayleyDen t0 - (2 * t0) * cayleyDen t1 := by rw [hs1, hs0]
  have hpoly :
      ((1 - t1 * t1) * cayleyDen t0 - (1 - t0 * t0) * cayleyDen t1) *
        ((1 - t1 * t1) * cayleyDen t0 - (1 - t0 * t0) * cayleyDen t1) +
      ((2 * t1) * cayleyDen t0 - (2 * t0) * cayleyDen t1) *
        ((2 * t1) * cayleyDen t0 - (2 * t0) * cayleyDen t1) =
      (4 * (t1 - t0) * (t1 - t0)) * (cayleyDen t0 * cayleyDen t1) := by
    unfold cayleyDen; grind
  dsimp only
  let dx := (1 - t1 * t1) / cayleyDen t1 - (1 - t0 * t0) / cayleyDen t0
  let dy := (2 * t1) / cayleyDen t1 - (2 * t0) / cayleyDen t0
  let D  := cayleyDen t0 * cayleyDen t1
  have hlhs : (dx * dx + dy * dy) * (D * D) = (4 * (t1 - t0) * (t1 - t0)) * D := by
    calc (dx * dx + dy * dy) * (D * D)
        = (dx * D) * (dx * D) + (dy * D) * (dy * D) := by grind
      _ = (4 * (t1 - t0) * (t1 - t0)) * D := by rw [hdx, hdy, hpoly]
  have hrhs : ((4 * (t1 - t0) * (t1 - t0)) / D) * (D * D) = (4 * (t1 - t0) * (t1 - t0)) * D := by
    have hc : ((4 * (t1 - t0) * (t1 - t0)) / D) * D = 4 * (t1 - t0) * (t1 - t0) := by
      rw [Rat.div_def, Rat.mul_assoc, Rat.inv_mul_cancel _ hdd, Rat.mul_one]
    calc ((4 * (t1 - t0) * (t1 - t0)) / D) * (D * D)
        = (((4 * (t1 - t0) * (t1 - t0)) / D) * D) * D := by grind
      _ = (4 * (t1 - t0) * (t1 - t0)) * D := by rw [hc]
  have hDD : D * D ≠ 0 := by
    intro h0; rcases Rat.mul_eq_zero.mp h0 with h | h <;> exact hdd h
  have hsub : (dx * dx + dy * dy - (4 * (t1 - t0) * (t1 - t0)) / D) * (D * D) = 0 := by grind
  rcases Rat.mul_eq_zero.mp hsub with h | h
  · exact show dx * dx + dy * dy = (4 * (t1 - t0) * (t1 - t0)) / D by grind
  · exact absurd h hDD

/-- **Global 2-Lipschitz Bound (`cayley_lipschitz_sq`):**
For ALL `t0, t1 : Rat`, `||e(t1) - e(t0)||^2 <= 4 * (t1 - t0)^2`. -/
public theorem cayley_lipschitz_sq (t0 t1 : Rat) :
    ratSqDist (cayleyCos t1, cayleySin t1) (cayleyCos t0, cayleySin t0) ≤
      4 * (t1 - t0) * (t1 - t0) := by
  rw [cayley_chord_sq]
  have ha : (0 : Rat) ≤ 4 * (t1 - t0) * (t1 - t0) := by
    have hsq := rat_sq_nonneg (t1 - t0)
    have h4 : (0 : Rat) ≤ 4 := by decide
    have := Rat.mul_nonneg h4 hsq
    grind
  have hd0 := cayleyDen_ge_one t0
  have hd1 := cayleyDen_ge_one t1
  have hprod : (1 : Rat) ≤ cayleyDen t0 * cayleyDen t1 := by
    have hnn := Rat.mul_nonneg (by grind : (0 : Rat) ≤ cayleyDen t0 - 1)
                               (by grind : (0 : Rat) ≤ cayleyDen t1 - 1)
    grind
  exact rat_div_le_of_ge_one ha hprod

/-- **Bounded-Deviation Arc Accuracy Theorem (`cayleyArcPt_deviation_sq`):**
For ANY circle `(cx, cy, R)` and ANY exact vs. snapped half-angle tangents `t_ex, t_q : Rat`:
`||P(t_q) - P(t_ex)||^2 <= 4 * R^2 * (t_q - t_ex)^2`! -/
public theorem cayleyArcPt_deviation_sq (cx cy R t_q t_ex : Rat) :
    ratSqDist (cayleyArcPt cx cy R t_q) (cayleyArcPt cx cy R t_ex) ≤
      4 * (R * R) * ((t_q - t_ex) * (t_q - t_ex)) := by
  have hlip := cayley_lipschitz_sq t_ex t_q
  unfold ratSqDist at hlip ⊢
  unfold cayleyArcPt
  dsimp only at hlip ⊢
  have hfact :
      (cx + R * cayleyCos t_q - (cx + R * cayleyCos t_ex)) *
        (cx + R * cayleyCos t_q - (cx + R * cayleyCos t_ex)) +
      (cy + R * cayleySin t_q - (cy + R * cayleySin t_ex)) *
        (cy + R * cayleySin t_q - (cy + R * cayleySin t_ex)) =
      (R * R) *
        ((cayleyCos t_q - cayleyCos t_ex) * (cayleyCos t_q - cayleyCos t_ex) +
         (cayleySin t_q - cayleySin t_ex) * (cayleySin t_q - cayleySin t_ex)) := by grind
  rw [hfact]
  have hR2 : (0 : Rat) ≤ R * R := rat_sq_nonneg R
  have hdiff : (0 : Rat) ≤ (R * R) *
      (4 * (t_q - t_ex) * (t_q - t_ex) -
        ((cayleyCos t_q - cayleyCos t_ex) * (cayleyCos t_q - cayleyCos t_ex) +
         (cayleySin t_q - cayleySin t_ex) * (cayleySin t_q - cayleySin t_ex))) :=
    Rat.mul_nonneg hR2 (by grind)
  grind

/-- **Combined `(cx, cy, R, t)` Componentwise Deviation Bound
(`cayleyArcPt_snap_component_bound`):**
If `|cx_q - cx| <= ec`, `|cy_q - cy| <= ec`, `|R_q - R| <= er`, and `|t_q - t_ex| <= et`
(with `0 <= R`, `0 <= ec, er, et`), then BOTH coordinates of the snapped arc point satisfy:
`|P_snap.x - P_exact.x| <= ec + er + 2 * R * et` and
`|P_snap.y - P_exact.y| <= ec + er + 2 * R * et`! -/
public theorem cayleyArcPt_snap_component_bound
    {cx cy R t_ex cx_q cy_q R_q t_q ec er et : Rat}
    (hR : (0 : Rat) ≤ R) (her : (0 : Rat) ≤ er) (het : (0 : Rat) ≤ et)
    (hcx1 : -ec ≤ cx_q - cx) (hcx2 : cx_q - cx ≤ ec)
    (hcy1 : -ec ≤ cy_q - cy) (hcy2 : cy_q - cy ≤ ec)
    (hR1  : -er ≤ R_q - R)   (hR2  : R_q - R ≤ er)
    (ht1  : -et ≤ t_q - t_ex) (ht2 : t_q - t_ex ≤ et) :
    let ps := cayleyArcPt cx_q cy_q R_q t_q
    let pe := cayleyArcPt cx cy R t_ex
    let err := ec + er + 2 * R * et
    (-err ≤ ps.1 - pe.1 ∧ ps.1 - pe.1 ≤ err) ∧
    (-err ≤ ps.2 - pe.2 ∧ ps.2 - pe.2 ≤ err) := by
  have hu := cayley_unit_circle t_q
  have hc_sq : cayleyCos t_q * cayleyCos t_q ≤ 1 * 1 := by
    have hsn := rat_sq_nonneg (cayleySin t_q); grind
  have hs_sq : cayleySin t_q * cayleySin t_q ≤ 1 * 1 := by
    have hcn := rat_sq_nonneg (cayleyCos t_q); grind
  have hc_b := rat_abs_le_of_sq_le (by decide : (0 : Rat) ≤ 1) hc_sq
  have hs_b := rat_abs_le_of_sq_le (by decide : (0 : Rat) ≤ 1) hs_sq
  have hdR_c := rat_abs_mul_le her (by decide : (0 : Rat) ≤ 1) hR1 hR2 hc_b.1 hc_b.2
  have hdR_s := rat_abs_mul_le her (by decide : (0 : Rat) ≤ 1) hR1 hR2 hs_b.1 hs_b.2
  have hlip := cayley_lipschitz_sq t_ex t_q
  unfold ratSqDist at hlip
  dsimp only at hlip
  have hdt_sq : (t_q - t_ex) * (t_q - t_ex) ≤ et * et := rat_sq_le_of_abs_le ht1 ht2
  have h2et_nn : (0 : Rat) ≤ 2 * et := by grind
  have hdc_sq : (cayleyCos t_q - cayleyCos t_ex) * (cayleyCos t_q - cayleyCos t_ex) ≤
      (2 * et) * (2 * et) := by
    have hsy_nn := rat_sq_nonneg (cayleySin t_q - cayleySin t_ex)
    grind
  have hds_sq : (cayleySin t_q - cayleySin t_ex) * (cayleySin t_q - cayleySin t_ex) ≤
      (2 * et) * (2 * et) := by
    have hcx_nn := rat_sq_nonneg (cayleyCos t_q - cayleyCos t_ex)
    grind
  have hdc_b := rat_abs_le_of_sq_le h2et_nn hdc_sq
  have hds_b := rat_abs_le_of_sq_le h2et_nn hds_sq
  have hRdc := rat_abs_mul_le (a := R) (A := R) hR h2et_nn (by grind) Rat.le_refl hdc_b.1 hdc_b.2
  have hRds := rat_abs_mul_le (a := R) (A := R) hR h2et_nn (by grind) Rat.le_refl hds_b.1 hds_b.2
  dsimp only [cayleyArcPt]
  have hx_split :
      (cx_q + R_q * cayleyCos t_q) - (cx + R * cayleyCos t_ex) =
      (cx_q - cx) + (R_q - R) * cayleyCos t_q + R * (cayleyCos t_q - cayleyCos t_ex) := by grind
  have hy_split :
      (cy_q + R_q * cayleySin t_q) - (cy + R * cayleySin t_ex) =
      (cy_q - cy) + (R_q - R) * cayleySin t_q + R * (cayleySin t_q - cayleySin t_ex) := by grind
  have h2R : R * (2 * et) = 2 * R * et := by grind
  grind

/-! ## 6. Injectivity & Strict CCW Sweep-Orientation Preservation -/

/-- **Injectivity of Cayley Parameterization (`cayley_injective`):**
Distinct rational half-angle tangents `t0 ≠ t1` map to distinct points on the unit circle. -/
public theorem cayley_injective {t0 t1 : Rat}
    (hc : cayleyCos t0 = cayleyCos t1) (hs : cayleySin t0 = cayleySin t1) :
    t0 = t1 := by
  have hch := cayley_chord_sq t0 t1
  unfold ratSqDist at hch
  dsimp only at hch
  rw [hc, hs] at hch
  have h0 : (4 * (t1 - t0) * (t1 - t0)) / (cayleyDen t0 * cayleyDen t1) = 0 := by grind
  have hd0 := cayleyDen_ne_zero t0
  have hd1 := cayleyDen_ne_zero t1
  have hdd : cayleyDen t0 * cayleyDen t1 ≠ 0 := by
    intro hm; rcases Rat.mul_eq_zero.mp hm with h | h
    · exact hd0 h
    · exact hd1 h
  have hnum : 4 * (t1 - t0) * (t1 - t0) = 0 := by
    have hmul := congrArg (· * (cayleyDen t0 * cayleyDen t1)) h0
    rw [Rat.div_def, Rat.mul_assoc, Rat.inv_mul_cancel _ hdd, Rat.mul_one, Rat.zero_mul] at hmul
    exact hmul
  rcases Rat.mul_eq_zero.mp hnum with h4t | ht
  · rcases Rat.mul_eq_zero.mp h4t with h4 | ht2
    · grind
    · grind
  · grind

/-- **Exact 2D Cross Product / Sine-Difference Identity (`cayley_cross_identity`):**
`e(t0) × e(t1) = 2 * (t1 - t0) * (1 + t0 * t1) / ((1 + t0^2) * (1 + t1^2))`. -/
public theorem cayley_cross_identity (t0 t1 : Rat) :
    cayleyCos t0 * cayleySin t1 - cayleySin t0 * cayleyCos t1 =
      (2 * (t1 - t0) * (1 + t0 * t1)) / (cayleyDen t0 * cayleyDen t1) := by
  unfold cayleyCos cayleySin
  have hd0 := cayleyDen_ne_zero t0
  have hd1 := cayleyDen_ne_zero t1
  have hdd : cayleyDen t0 * cayleyDen t1 ≠ 0 := by
    intro hm; rcases Rat.mul_eq_zero.mp hm with h | h
    · exact hd0 h
    · exact hd1 h
  have hc0 : ((1 - t0 * t0) / cayleyDen t0) * cayleyDen t0 = 1 - t0 * t0 := by
    rw [Rat.div_def, Rat.mul_assoc, Rat.inv_mul_cancel _ hd0, Rat.mul_one]
  have hs0 : ((2 * t0) / cayleyDen t0) * cayleyDen t0 = 2 * t0 := by
    rw [Rat.div_def, Rat.mul_assoc, Rat.inv_mul_cancel _ hd0, Rat.mul_one]
  have hc1 : ((1 - t1 * t1) / cayleyDen t1) * cayleyDen t1 = 1 - t1 * t1 := by
    rw [Rat.div_def, Rat.mul_assoc, Rat.inv_mul_cancel _ hd1, Rat.mul_one]
  have hs1 : ((2 * t1) / cayleyDen t1) * cayleyDen t1 = 2 * t1 := by
    rw [Rat.div_def, Rat.mul_assoc, Rat.inv_mul_cancel _ hd1, Rat.mul_one]
  let D := cayleyDen t0 * cayleyDen t1
  have hlhs : (((1 - t0 * t0) / cayleyDen t0) * ((2 * t1) / cayleyDen t1) -
               ((2 * t0) / cayleyDen t0) * ((1 - t1 * t1) / cayleyDen t1)) * D =
      2 * (t1 - t0) * (1 + t0 * t1) := by
    calc (((1 - t0 * t0) / cayleyDen t0) * ((2 * t1) / cayleyDen t1) -
          ((2 * t0) / cayleyDen t0) * ((1 - t1 * t1) / cayleyDen t1)) *
            (cayleyDen t0 * cayleyDen t1)
        = (((1 - t0 * t0) / cayleyDen t0) * cayleyDen t0) *
            (((2 * t1) / cayleyDen t1) * cayleyDen t1) -
          (((2 * t0) / cayleyDen t0) * cayleyDen t0) *
            (((1 - t1 * t1) / cayleyDen t1) * cayleyDen t1) := by grind
      _ = (1 - t0 * t0) * (2 * t1) - (2 * t0) * (1 - t1 * t1) := by rw [hc0, hs1, hs0, hc1]
      _ = 2 * (t1 - t0) * (1 + t0 * t1) := by grind
  have hrhs : ((2 * (t1 - t0) * (1 + t0 * t1)) / D) * D = 2 * (t1 - t0) * (1 + t0 * t1) := by
    rw [Rat.div_def, Rat.mul_assoc, Rat.inv_mul_cancel _ hdd, Rat.mul_one]
  have hsub : ((((1 - t0 * t0) / cayleyDen t0) * ((2 * t1) / cayleyDen t1) -
                ((2 * t0) / cayleyDen t0) * ((1 - t1 * t1) / cayleyDen t1)) -
               (2 * (t1 - t0) * (1 + t0 * t1)) / D) * D = 0 := by grind
  rcases Rat.mul_eq_zero.mp hsub with h | h
  · grind
  · exact absurd h hdd

/-- **Strict CCW Sweep-Order Preservation (`cayley_sweep_ccw_pos`):**
Whenever `t0 < t1` and `-1 < t0 * t1` (in particular for any non-antipodal pair in `[-1, 1]`),
`e(t0) × e(t1) > 0`, proving that monotone rational half-angle snapping preserves exact CCW
arc orientation! -/
public theorem cayley_sweep_ccw_pos {t0 t1 : Rat}
    (hlt : t0 < t1) (hnotAnti : -(1 : Rat) < t0 * t1) :
    (0 : Rat) < cayleyCos t0 * cayleySin t1 - cayleySin t0 * cayleyCos t1 := by
  rw [cayley_cross_identity]
  have hnum : (0 : Rat) < 2 * (t1 - t0) * (1 + t0 * t1) :=
    rat_mul_pos_of_pos (by grind) (by grind)
  have hden : (0 : Rat) < cayleyDen t0 * cayleyDen t1 :=
    rat_mul_pos_of_pos (cayleyDen_pos t0) (cayleyDen_pos t1)
  have hnn : (0 : Rat) ≤ (2 * (t1 - t0) * (1 + t0 * t1)) / (cayleyDen t0 * cayleyDen t1) :=
    rat_div_nonneg (by grind) hden
  have hne : (2 * (t1 - t0) * (1 + t0 * t1)) / (cayleyDen t0 * cayleyDen t1) ≠ 0 := by
    intro h0
    have hdd : cayleyDen t0 * cayleyDen t1 ≠ 0 := by grind
    have hm := congrArg (· * (cayleyDen t0 * cayleyDen t1)) h0
    rw [Rat.div_def, Rat.mul_assoc, Rat.inv_mul_cancel _ hdd, Rat.mul_one, Rat.zero_mul] at hm
    grind
  grind

/-! ## 7. Axiom Tier Certification (`<= std3`, `0 sorry`) -/

#assert_std3 cayleyDen_ge_one
#assert_std3 cayleyDen_pos
#assert_std3 cayleyDen_ne_zero
#assert_std3 cayley_unit_circle
#assert_std3 cayleyUnitHalf_on_unit_circle
#assert_std3 cayleyArcPt_on_circle
#assert_std3 cayleyArcPtHalf_on_circle
#assert_std3 cayleyArc_equidistant
#assert_std3 cayleyArc_anchored_start_on_circle
#assert_std3 cayley_cardinals_exact
#assert_std3 cayley_pythagorean_triple
#assert_std3 mkCayleyArc2DCert_ok
#assert_std3 cayley_arc_cert_exact_sound
#assert_std3 cayley_non90_37deg_cert_ok
#assert_std3 cayley_non90_45deg_cert_ok
#assert_std3 cayley_chord_sq
#assert_std3 cayley_lipschitz_sq
#assert_std3 cayleyArcPt_deviation_sq
#assert_std3 cayleyArcPt_snap_component_bound
#assert_std3 cayley_injective
#assert_std3 cayley_cross_identity
#assert_std3 cayley_sweep_ccw_pos

end LeanQbe.T.Examples.BRep.Proofs
