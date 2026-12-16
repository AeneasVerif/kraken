/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Flint.Ref.Real
public import LeanQbe.T.Examples.BRep.Ref.Set3
public import LeanQbe.T.Examples.BRep.Ref.Tier0
public import LeanQbe.T.Examples.BRep.Ref.Geom
public import LeanQbe.T.Examples.BRep.Ref.UvArrange
public import LeanQbe.T.Examples.BRep.Ref.ShellExport
public import LeanQbe.T.Examples.BRep.Spec.CertCheckV2
public import LeanQbe.T.Examples.BRep.Proofs.MasterSoundness
public import LeanQbe.T.Examples.BRep.Proofs.MasterBridgeRays
public import LeanQbe.T.Examples.BRep.Proofs.MasterBridgeBvh
public import LeanQbe.T.Examples.BRep.Proofs.MasterBridgeUv
import LeanQbe.T.Examples.BRep.Proofs.CRealBridge
import LeanQbe.T.Examples.BRep.Proofs.Set3Math
import LeanQbe.T.Examples.BRep.Proofs.Tier0Math
import LeanQbe.T.Examples.BRep.Proofs.UvArrangeMath
import LeanQbe.T.Examples.Flint.Proofs.RealAlgebra
import LeanQbe.T.Examples.Flint.Proofs.RealGrind
import Init.Data.Rat.Lemmas
import Init.Grind.Ordered.Rat
import Init.Grind
import Init.Omega
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Native.Std3Guard

/-!
# Shared Stereographic `(1, 1, 2)` Algebra, Ray Parity, & Curved UV Trimming Loops
  (`BRep/Proofs/CurvedBridgeStereo.lean`)

Zero-Mathlib (`<= std3`, `0` sorry, `0` ISA imports, `100%` `#assert_std3`) shared foundation
for curved witness-bridge discharges (`CurvedBridgeCyl`, `CurvedBridgeCylSphere`,
`CurvedBridgeTorus`):
* Exact pure-`ℚ` stereographic circle parametrization (`stereoCos`, `stereoSin`), quadrant
  surjectivity (zero `sqrt`), arc injectivity, and quadratic ray-crossing parity.
* Real curved UV-loop non-crossing proofs (`stereoCircle4Arcs_noCross`,
  `stereoConcentricHole_noCross`) populating `UvNoCrossCert.curvedDisjoint` + `CertifiedUvFaceSpec`.
* Shared polar/periodic watertightness topology checker (`polarSheetTopoCheck`,
  `sheetIsWatertight_of_polarCheck`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.BRep.Proofs

open LeanQbe.T.Examples.Flint.Ref
open LeanQbe.T.Examples.Flint.Proofs
open LeanQbe.T.Examples.BRep.Ref
open LeanQbe.T.Examples.BRep.Spec

/-! ## 1. Shared Stereographic `(1, 1, 2)` Algebra & Quadratic Ray-Crossing Parity -/

/-- Exact pure-rational stereographic cosine `(1 - t²) / (1 + t²)` on `CReal`. -/
@[expose] public noncomputable def stereoCos (t : CReal) : CReal :=
  ((1 : CReal) - t * t) / ((1 : CReal) + t * t)

/-- Exact pure-rational stereographic sine `2t / (1 + t²)` on `CReal`. -/
@[expose] public noncomputable def stereoSin (t : CReal) : CReal :=
  ((2 : CReal) * t) / ((1 : CReal) + t * t)

public theorem cReal_div_cancel_right {a b : CReal} (hb : b ≠ 0) : (a / b) * b = a := by
  rw [CReal.div_eq_mul_inv, CReal.mul_assoc, CReal.mul_comm b⁻¹ b,
    CReal.mul_inv_cancel hb, CReal.mul_one]

public theorem cReal_sq_le_sq_of_nonneg {a b : CReal} (ha : (0 : CReal) ≤ a) (hab : a ≤ b) :
    a * a ≤ b * b :=
  CReal.le_trans (CReal.mul_le_mul_of_nonneg_left hab ha)
    (CReal.mul_le_mul_of_nonneg_right hab (CReal.le_trans ha hab))

public theorem cReal_sq_lt_sq_of_nonneg {a b : CReal} (ha : (0 : CReal) ≤ a) (hab : a < b) :
    a * a < b * b := by
  have hb : (0 : CReal) < b := by grind
  have h1 : a * a ≤ a * b := CReal.mul_le_mul_of_nonneg_left hab.1 ha
  have h2 : a * b < b * b := CReal.mul_lt_mul_of_pos_right hab hb
  grind

public theorem cReal_le_of_sq_le_sq {a b : CReal} (hb : (0 : CReal) ≤ b) (hsq : a * a ≤ b * b) :
    -b ≤ a ∧ a ≤ b := by
  constructor
  · apply Classical.byContradiction; intro h
    have hlt : b < -a := by grind
    have hgt := cReal_sq_lt_sq_of_nonneg hb hlt
    have heq : (-a) * (-a) = a * a := by grind
    rw [heq] at hgt; grind
  · apply Classical.byContradiction; intro h
    have hlt : b < a := by grind
    have hgt := cReal_sq_lt_sq_of_nonneg hb hlt
    grind

public theorem cReal_lt_of_sq_lt_sq {a b : CReal} (hb : (0 : CReal) < b) (hsq : a * a < b * b) :
    -b < a ∧ a < b := by
  constructor
  · apply Classical.byContradiction; intro h
    have hle : b ≤ -a := by grind
    have hge := cReal_sq_le_sq_of_nonneg hb.1 hle
    have heq : (-a) * (-a) = a * a := by grind
    rw [heq] at hge; grind
  · apply Classical.byContradiction; intro h
    have hle : b ≤ a := by grind
    have hge := cReal_sq_le_sq_of_nonneg hb.1 hle
    grind

public theorem cSqrt_pos_of_pos_cb {x : CReal} (hx : (0 : CReal) < x) :
    (0 : CReal) < cSqrt x := by
  have hnn := cSqrt_nonneg x
  refine ⟨hnn, fun h0 => ?_⟩
  have hsq := cSqrt_mul_self hx.1
  rw [← h0, CReal.zero_mul] at hsq
  grind

public theorem cSqrt_sq_eq_self {x : CReal} (hx : (0 : CReal) ≤ x) :
    cSqrt (x * x) = x := by
  have hsq : cSqrt (x * x) * cSqrt (x * x) = x * x := cSqrt_mul_self (CReal.sq_nonneg x)
  have hfac : (cSqrt (x * x) - x) * (cSqrt (x * x) + x) = 0 := by grind
  have hnn := cSqrt_nonneg (x * x)
  rcases CReal.mul_eq_zero_iff.mp hfac with h1 | h2
  · grind
  · have hboth : cSqrt (x * x) = 0 ∧ x = 0 := by grind
    rw [hboth.1, hboth.2]

public theorem exists_min2_pos_cb {a b : CReal} (ha : (0 : CReal) < a) (hb : (0 : CReal) < b) :
    ∃ r : CReal, (0 : CReal) < r ∧ r ≤ a ∧ r ≤ b := by
  rcases CReal.le_total a b with h | h
  · exact ⟨a, ha, CReal.le_refl a, h⟩
  · exact ⟨b, hb, h, CReal.le_refl b⟩

public theorem ball_coord_bounds_cb {p q : Pt3} {r : CReal} (hr : (0 : CReal) < r)
    (hb : Ball p r q) :
    p.1 - r < q.1 ∧ q.1 < p.1 + r ∧
    p.2.1 - r < q.2.1 ∧ q.2.1 < p.2.1 + r ∧
    p.2.2 - r < q.2.2 ∧ q.2.2 < p.2.2 + r := by
  unfold Ball distSq at hb
  have hx0 := CReal.sq_nonneg (p.1 - q.1)
  have hy0 := CReal.sq_nonneg (p.2.1 - q.2.1)
  have hz0 := CReal.sq_nonneg (p.2.2 - q.2.2)
  have hx := cReal_lt_of_sq_lt_sq hr (by grind : (p.1 - q.1) * (p.1 - q.1) < r * r)
  have hy := cReal_lt_of_sq_lt_sq hr (by grind : (p.2.1 - q.2.1) * (p.2.1 - q.2.1) < r * r)
  have hz := cReal_lt_of_sq_lt_sq hr (by grind : (p.2.2 - q.2.2) * (p.2.2 - q.2.2) < r * r)
  grind

public theorem bernstein_2_0_cb (t : CReal) :
    bernstein 2 0 t = ((1 : CReal) - t) * ((1 : CReal) - t) := by
  unfold bernstein binomNat cPow
  change CReal.ofRat ((1 : Int) : Rat) * 1 * ((1 - t) * ((1 - t) * 1)) = _
  rw [Rat.intCast_one]; grind

public theorem bernstein_2_1_cb (t : CReal) :
    bernstein 2 1 t = (2 : CReal) * t * ((1 : CReal) - t) := by
  unfold bernstein binomNat cPow
  change CReal.ofRat ((2 : Int) : Rat) * (t * 1) * ((1 - t) * 1) = _
  rw [Rat.intCast_ofNat]; grind

public theorem bernstein_2_2_cb (t : CReal) : bernstein 2 2 t = t * t := by
  unfold bernstein binomNat cPow
  change CReal.ofRat ((1 : Int) : Rat) * (t * (t * 1)) * 1 = _
  rw [Rat.intCast_one]; grind

public theorem bernstein_1_0_cb (t : CReal) : bernstein 1 0 t = (1 : CReal) - t := by
  unfold bernstein binomNat cPow
  change CReal.ofRat ((1 : Int) : Rat) * 1 * ((1 - t) * 1) = _
  rw [Rat.intCast_one]; grind

public theorem bernstein_1_1_cb (t : CReal) : bernstein 1 1 t = t := by
  unfold bernstein binomNat cPow
  change CReal.ofRat ((1 : Int) : Rat) * (t * 1) * 1 = _
  rw [Rat.intCast_one]; grind

/-- Strictly positive stereographic denominator `1 + t² > 0`. -/
public theorem stereo_den_pos (t : CReal) : (0 : CReal) < (1 : CReal) + t * t := by
  have := CReal.sq_nonneg t; grind

/-- Exact unit circle identity `stereoCos(t)² + stereoSin(t)² = 1` over `CReal`. -/
public theorem stereo_unit_circle (t : CReal) :
    stereoCos t * stereoCos t + stereoSin t * stereoSin t = 1 := by
  unfold stereoCos stereoSin
  have hW : (0 : CReal) < (1 : CReal) + t * t := stereo_den_pos t
  have hcan : ((1 : CReal) + t * t) * ((1 : CReal) + t * t)⁻¹ = 1 :=
    CReal.mul_inv_cancel hW.2.symm
  rw [CReal.div_eq_mul_inv, CReal.div_eq_mul_inv]
  calc
    (1 - t * t) * (1 + t * t)⁻¹ * ((1 - t * t) * (1 + t * t)⁻¹) +
        (2 : CReal) * t * (1 + t * t)⁻¹ * ((2 : CReal) * t * (1 + t * t)⁻¹)
        = (((1 : CReal) + t * t) * ((1 : CReal) + t * t)⁻¹) *
            (((1 : CReal) + t * t) * ((1 : CReal) + t * t)⁻¹) := by grind
    _ = 1 := by rw [hcan]; grind

/-- On `[0, 1]`, `(stereoCos t, stereoSin t)` lies in the closed first quadrant `[0, 1]²`. -/
public theorem stereo_first_quadrant_bounds {t : CReal} (ht0 : (0 : CReal) ≤ t) (ht1 : t ≤ 1) :
    (0 : CReal) ≤ stereoCos t ∧ stereoCos t ≤ 1 ∧
    (0 : CReal) ≤ stereoSin t ∧ stereoSin t ≤ 1 := by
  have hW := stereo_den_pos t
  have ht2 : t * t ≤ 1 := by
    have := cReal_sq_le_sq_of_nonneg ht0 ht1; grind
  have ht2nn := CReal.sq_nonneg t
  have hsq1 := CReal.sq_nonneg (1 - t)
  unfold stereoCos stereoSin
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [cReal_le_div_iff hW]; grind
  · rw [cReal_div_le_iff hW]; grind
  · rw [cReal_le_div_iff hW]; grind
  · rw [cReal_div_le_iff hW]; grind

/-- **Zero-`sqrt` Stereographic First-Quadrant Surjectivity:** every `(x, y)` with `x ≥ 0, y ≥ 0`
and `x² + y² = R²` (`R > 0`) is hit by `t = y / (R + x) ∈ [0, 1]`! -/
public theorem stereo_first_quadrant_surj {R x y : CReal}
    (hR : (0 : CReal) < R) (hx : (0 : CReal) ≤ x) (hy : (0 : CReal) ≤ y)
    (heq : x * x + y * y = R * R) :
    ∃ t : CReal, (0 : CReal) ≤ t ∧ t ≤ 1 ∧
      R * stereoCos t = x ∧ R * stereoSin t = y := by
  have hRx : (0 : CReal) < R + x := by grind
  have hRxNe : R + x ≠ 0 := hRx.2.symm
  let t : CReal := y / (R + x)
  have ht0 : (0 : CReal) ≤ t := by
    dsimp only [t]; rw [cReal_le_div_iff hRx]; grind
  have hyLeR : y ≤ R := (cReal_le_of_sq_le_sq hR.1 (by have := CReal.sq_nonneg x; grind)).2
  have ht1 : t ≤ 1 := by
    dsimp only [t]; rw [cReal_div_le_iff hRx]; grind
  have hW := stereo_den_pos t
  have htMul : t * (R + x) = y := cReal_div_cancel_right hRxNe
  have hdenScale : (1 + t * t) * ((R + x) * (R + x)) = (2 : CReal) * R * (R + x) := by
    calc
      (1 + t * t) * ((R + x) * (R + x))
          = (R + x) * (R + x) + (t * (R + x)) * (t * (R + x)) := by grind
      _ = (R + x) * (R + x) + y * y := by rw [htMul]
      _ = (2 : CReal) * R * (R + x) := by grind
  have hnumCScale : (1 - t * t) * ((R + x) * (R + x)) = (2 : CReal) * x * (R + x) := by
    calc
      (1 - t * t) * ((R + x) * (R + x))
          = (R + x) * (R + x) - (t * (R + x)) * (t * (R + x)) := by grind
      _ = (R + x) * (R + x) - y * y := by rw [htMul]
      _ = (2 : CReal) * x * (R + x) := by grind
  have hnumSScale : ((2 : CReal) * t) * ((R + x) * (R + x)) = (2 : CReal) * y * (R + x) := by
    calc
      ((2 : CReal) * t) * ((R + x) * (R + x))
          = (2 : CReal) * (t * (R + x)) * (R + x) := by grind
      _ = (2 : CReal) * y * (R + x) := by rw [htMul]
  have hRx2Ne : (R + x) * (R + x) ≠ 0 := (cReal_mul_pos hRx hRx).2.symm
  have hCosEq : R * stereoCos t = x := by
    unfold stereoCos
    have hmul : (R * ((1 - t * t) / (1 + t * t)) - x) *
        ((1 + t * t) * ((R + x) * (R + x))) = 0 := by
      have hcan : ((1 - t * t) / (1 + t * t)) * (1 + t * t) = 1 - t * t :=
        cReal_div_cancel_right hW.2.symm
      calc
        (R * ((1 - t * t) / (1 + t * t)) - x) * ((1 + t * t) * ((R + x) * (R + x)))
            = R * (((1 - t * t) / (1 + t * t)) * (1 + t * t)) * ((R + x) * (R + x)) -
                x * ((1 + t * t) * ((R + x) * (R + x))) := by grind
        _ = R * ((1 - t * t) * ((R + x) * (R + x))) -
              x * ((1 + t * t) * ((R + x) * (R + x))) := by rw [hcan]; grind
        _ = R * ((2 : CReal) * x * (R + x)) - x * ((2 : CReal) * R * (R + x)) := by
              rw [hnumCScale, hdenScale]
        _ = 0 := by grind
    rcases CReal.mul_eq_zero_iff.mp hmul with h0 | h0
    · exact CReal.sub_eq_zero_iff.mp h0
    · exact absurd h0 (cReal_mul_pos hW (cReal_mul_pos hRx hRx)).2.symm
  have hSinEq : R * stereoSin t = y := by
    unfold stereoSin
    have hmul : (R * (((2 : CReal) * t) / (1 + t * t)) - y) *
        ((1 + t * t) * ((R + x) * (R + x))) = 0 := by
      have hcan : (((2 : CReal) * t) / (1 + t * t)) * (1 + t * t) = (2 : CReal) * t :=
        cReal_div_cancel_right hW.2.symm
      calc
        (R * (((2 : CReal) * t) / (1 + t * t)) - y) * ((1 + t * t) * ((R + x) * (R + x)))
            = R * ((((2 : CReal) * t) / (1 + t * t)) * (1 + t * t)) * ((R + x) * (R + x)) -
                y * ((1 + t * t) * ((R + x) * (R + x))) := by grind
        _ = R * (((2 : CReal) * t) * ((R + x) * (R + x))) -
              y * ((1 + t * t) * ((R + x) * (R + x))) := by rw [hcan]; grind
        _ = R * ((2 : CReal) * y * (R + x)) - y * ((2 : CReal) * R * (R + x)) := by
              rw [hnumSScale, hdenScale]
        _ = 0 := by grind
    rcases CReal.mul_eq_zero_iff.mp hmul with h0 | h0
    · exact CReal.sub_eq_zero_iff.mp h0
    · exact absurd h0 (cReal_mul_pos hW (cReal_mul_pos hRx hRx)).2.symm
  exact ⟨t, ht0, ht1, hCosEq, hSinEq⟩

/-- **Injectivity of Stereographic 90° Arc:** `t ↦ (stereoCos t, stereoSin t)` is injective on
`[0, 1]` (zero self-crossings!). -/
public theorem stereo_quadrant_inj {t1 t2 : CReal}
    (h10 : (0 : CReal) ≤ t1) (_h11 : t1 ≤ 1) (h20 : (0 : CReal) ≤ t2) (_h21 : t2 ≤ 1)
    (hc : stereoCos t1 = stereoCos t2) :
    t1 = t2 := by
  unfold stereoCos at hc
  have hW1 := stereo_den_pos t1
  have hW2 := stereo_den_pos t2
  have hcross : (1 - t1 * t1) * (1 + t2 * t2) = (1 - t2 * t2) * (1 + t1 * t1) := by
    have h1 := cReal_div_cancel_right (a := 1 - t1 * t1) hW1.2.symm
    have h2 := cReal_div_cancel_right (a := 1 - t2 * t2) hW2.2.symm
    calc
      (1 - t1 * t1) * (1 + t2 * t2)
          = ((1 - t1 * t1) / (1 + t1 * t1)) * (1 + t1 * t1) * (1 + t2 * t2) := by rw [h1]
      _ = ((1 - t2 * t2) / (1 + t2 * t2)) * (1 + t2 * t2) * (1 + t1 * t1) := by rw [hc]; grind
      _ = (1 - t2 * t2) * (1 + t1 * t1) := by rw [h2]
  have hsqEq : t1 * t1 = t2 * t2 := by grind
  have hfac : (t1 - t2) * (t1 + t2) = 0 := by grind
  rcases CReal.mul_eq_zero_iff.mp hfac with h0 | h0
  · grind
  · grind

/-- **Quadratic Ray-Crossing Parity — Inside Case (`C < 0`):** any convex quadratic ray polynomial
`Q(t) = A t² + 2 B t + C` with `A > 0` and `C < 0` has a **UNIQUE** positive root `t_+ > 0`, and
its derivative `2 A t_+ + 2 B > 0` is strictly transverse (odd crossing count = `1`)! -/
public theorem quadRay_inside_unique_hit {A B C : CReal}
    (hA : (0 : CReal) < A) (hC : C < 0) :
    ∃ t0 : CReal, (0 : CReal) < t0 ∧
      A * t0 * t0 + (2 : CReal) * B * t0 + C = 0 ∧
      (0 : CReal) < (2 : CReal) * A * t0 + (2 : CReal) * B ∧
      ∀ t : CReal, (0 : CReal) < t → A * t * t + (2 : CReal) * B * t + C = 0 → t = t0 := by
  let disc := B * B - A * C
  have hAC : A * C < 0 := by
    have := cReal_mul_pos hA (show (0 : CReal) < -C by grind); grind
  have hDiscPos : (0 : CReal) < disc := by
    dsimp only [disc]; have := CReal.sq_nonneg B; grind
  let s := cSqrt disc
  have hsPos : (0 : CReal) < s := cSqrt_pos_of_pos_cb hDiscPos
  have hsSq : s * s = disc := cSqrt_mul_self hDiscPos.1
  have hB_lt_s : B < s ∧ -B < s := by
    have hsq : B * B < s * s := by rw [hsSq]; dsimp only [disc]; grind
    have hb := cReal_lt_of_sq_lt_sq hsPos hsq
    exact ⟨hb.2, by grind⟩
  let t0 := (-B + s) / A
  have ht0Pos : (0 : CReal) < t0 := cReal_div_pos (by grind) hA
  have hAt0 : A * t0 = -B + s := by
    dsimp only [t0]; rw [CReal.mul_comm]; exact cReal_div_cancel_right hA.2.symm
  have hRoot : A * t0 * t0 + (2 : CReal) * B * t0 + C = 0 := by
    have hmul : A * (A * t0 * t0 + (2 : CReal) * B * t0 + C) = 0 := by
      calc
        A * (A * t0 * t0 + (2 : CReal) * B * t0 + C)
            = (A * t0 + B) * (A * t0 + B) - (B * B - A * C) := by grind
        _ = s * s - disc := by rw [hAt0]; dsimp only [disc]; grind
        _ = 0 := by rw [hsSq]; grind
    rcases CReal.mul_eq_zero_iff.mp hmul with h0 | h0
    · exact absurd h0 hA.2.symm
    · exact h0
  have hTrans : (0 : CReal) < (2 : CReal) * A * t0 + (2 : CReal) * B := by
    calc
      (0 : CReal) < (2 : CReal) * s := by grind
      _ = (2 : CReal) * (A * t0) + (2 : CReal) * B := by rw [hAt0]; grind
      _ = (2 : CReal) * A * t0 + (2 : CReal) * B := by grind
  refine ⟨t0, ht0Pos, hRoot, hTrans, fun t htPos hQ => ?_⟩
  have hAtSq : (A * t + B) * (A * t + B) = s * s := by
    rw [hsSq]; dsimp only [disc]
    have hmul : A * (A * t * t + (2 : CReal) * B * t + C) = 0 := by rw [hQ, CReal.mul_zero]
    grind
  have hfac : (A * t + B - s) * (A * t + B + s) = 0 := by grind
  have hAtPos : (0 : CReal) < A * t := cReal_mul_pos hA htPos
  rcases CReal.mul_eq_zero_iff.mp hfac with h1 | h2
  · have hAt : A * t = A * t0 := by rw [hAt0]; grind
    have hsub : A * (t - t0) = 0 := by grind
    rcases CReal.mul_eq_zero_iff.mp hsub with h0 | h0
    · exact absurd h0 hA.2.symm
    · exact CReal.sub_eq_zero_iff.mp h0
  · exfalso; grind

/-- **Quadratic Ray-Crossing Parity — Outside Miss Case (`C > 0`, `B² - AC < 0` or `B ≥ 0`):**
strictly `0` positive roots (even crossing count = `0`)! -/
public theorem quadRay_outside_zero_hits {A B C : CReal}
    (hA : (0 : CReal) < A) (hC : (0 : CReal) < C)
    (hMiss : B * B - A * C < 0 ∨ (0 : CReal) ≤ B) :
    ∀ t : CReal, (0 : CReal) ≤ t → (0 : CReal) < A * t * t + (2 : CReal) * B * t + C := by
  intro t ht
  rcases hMiss with hNegDisc | hBnn
  · have hmul : (0 : CReal) < A * (A * t * t + (2 : CReal) * B * t + C) := by
      have hsq := CReal.sq_nonneg (A * t + B)
      have hid : A * (A * t * t + (2 : CReal) * B * t + C) =
          (A * t + B) * (A * t + B) - (B * B - A * C) := by grind
      rw [hid]; grind
    apply Classical.byContradiction; intro hle
    have hnp : A * (A * t * t + (2 : CReal) * B * t + C) ≤ 0 := by
      have := CReal.mul_nonneg hA.1
        (show (0 : CReal) ≤ -(A * t * t + (2 : CReal) * B * t + C) by grind)
      grind
    grind
  · have h1 : (0 : CReal) ≤ A * (t * t) := CReal.mul_nonneg hA.1 (CReal.sq_nonneg t)
    have h2 : (0 : CReal) ≤ B * t := CReal.mul_nonneg hBnn ht
    grind

/-- **Quadratic Ray-Crossing Parity — Outside Secant Case (`C > 0`, `B < 0`, `B² - AC > 0`):**
exactly **2** distinct positive transverse roots `0 < t1 < t2` (even crossing count = `2`)! -/
public theorem quadRay_outside_two_hits {A B C : CReal}
    (hA : (0 : CReal) < A) (hC : (0 : CReal) < C) (hB : B < 0)
    (hDisc : (0 : CReal) < B * B - A * C) :
    ∃ t1 t2 : CReal, (0 : CReal) < t1 ∧ t1 < t2 ∧
      (∀ t : CReal, ((0 : CReal) < t ∧ A * t * t + (2 : CReal) * B * t + C = 0) ↔
        t = t1 ∨ t = t2) ∧
      (2 : CReal) * A * t1 + (2 : CReal) * B < 0 ∧
      (0 : CReal) < (2 : CReal) * A * t2 + (2 : CReal) * B := by
  let disc := B * B - A * C
  let s := cSqrt disc
  have hsPos : (0 : CReal) < s := cSqrt_pos_of_pos_cb hDisc
  have hsSq : s * s = disc := cSqrt_mul_self hDisc.1
  have hACpos : (0 : CReal) < A * C := cReal_mul_pos hA hC
  have hs_lt_negB : s < -B := by
    have hsq : s * s < (-B) * (-B) := by rw [hsSq]; dsimp only [disc]; grind
    exact (cReal_lt_of_sq_lt_sq (by grind : (0 : CReal) < -B) hsq).2
  let t1 := (-B - s) / A
  let t2 := (-B + s) / A
  have ht1Pos : (0 : CReal) < t1 := cReal_div_pos (by grind) hA
  have ht1_lt_t2 : t1 < t2 := by
    dsimp only [t1, t2]
    have hdiff : (-B + s) / A - (-B - s) / A = ((2 : CReal) * s) / A := by
      rw [CReal.div_eq_mul_inv, CReal.div_eq_mul_inv, CReal.div_eq_mul_inv]; grind
    have hpos := cReal_div_pos (show (0 : CReal) < (2 : CReal) * s by grind) hA
    grind
  have hAt1 : A * t1 = -B - s := by
    dsimp only [t1]; rw [CReal.mul_comm]; exact cReal_div_cancel_right hA.2.symm
  have hAt2 : A * t2 = -B + s := by
    dsimp only [t2]; rw [CReal.mul_comm]; exact cReal_div_cancel_right hA.2.symm
  have hR1 : A * t1 * t1 + (2 : CReal) * B * t1 + C = 0 := by
    have hmul : A * (A * t1 * t1 + (2 : CReal) * B * t1 + C) = 0 := by
      calc
        A * (A * t1 * t1 + (2 : CReal) * B * t1 + C)
            = (A * t1 + B) * (A * t1 + B) - disc := by dsimp only [disc]; grind
        _ = (-s) * (-s) - disc := by rw [hAt1]; grind
        _ = 0 := by
          have hneg : (-s) * (-s) = s * s := by grind
          rw [hneg, hsSq]; grind
    rcases CReal.mul_eq_zero_iff.mp hmul with h0 | h0
    · exact absurd h0 hA.2.symm
    · exact h0
  have hR2 : A * t2 * t2 + (2 : CReal) * B * t2 + C = 0 := by
    have hmul : A * (A * t2 * t2 + (2 : CReal) * B * t2 + C) = 0 := by
      calc
        A * (A * t2 * t2 + (2 : CReal) * B * t2 + C)
            = (A * t2 + B) * (A * t2 + B) - disc := by dsimp only [disc]; grind
        _ = s * s - disc := by rw [hAt2]; grind
        _ = 0 := by rw [hsSq]; grind
    rcases CReal.mul_eq_zero_iff.mp hmul with h0 | h0
    · exact absurd h0 hA.2.symm
    · exact h0
  refine ⟨t1, t2, ht1Pos, ht1_lt_t2, fun t => ⟨?_, ?_⟩, ?_, ?_⟩
  · rintro ⟨_, hQ⟩
    have hAtSq : (A * t + B) * (A * t + B) = s * s := by
      rw [hsSq]; dsimp only [disc]
      have hmul : A * (A * t * t + (2 : CReal) * B * t + C) = 0 := by rw [hQ, CReal.mul_zero]
      grind
    have hfac : (A * t + B + s) * (A * t + B - s) = 0 := by grind
    rcases CReal.mul_eq_zero_iff.mp hfac with h1 | h2
    · left
      have hsub : A * (t - t1) = 0 := by rw [CReal.mul_sub, hAt1]; grind
      rcases CReal.mul_eq_zero_iff.mp hsub with h0 | h0
      · exact absurd h0 hA.2.symm
      · exact CReal.sub_eq_zero_iff.mp h0
    · right
      have hsub : A * (t - t2) = 0 := by rw [CReal.mul_sub, hAt2]; grind
      rcases CReal.mul_eq_zero_iff.mp hsub with h0 | h0
      · exact absurd h0 hA.2.symm
      · exact CReal.sub_eq_zero_iff.mp h0
  · rintro (rfl | rfl)
    · exact ⟨ht1Pos, hR1⟩
    · exact ⟨by grind, hR2⟩
  · calc
      (2 : CReal) * A * t1 + (2 : CReal) * B
          = (2 : CReal) * (A * t1) + (2 : CReal) * B := by grind
      _ = -((2 : CReal) * s) := by rw [hAt1]; grind
      _ < 0 := by grind
  · calc
      (0 : CReal) < (2 : CReal) * s := by grind
      _ = (2 : CReal) * (A * t2) + (2 : CReal) * B := by rw [hAt2]; grind
      _ = (2 : CReal) * A * t2 + (2 : CReal) * B := by grind

/-! ## 2. Curved Stereographic UV Trimming-Loop Non-Crossing (`UvNoCrossCert.curvedDisjoint`) -/

/-- Exact 2D stereographic 90° circular arc point in quadrant `(sx, sy) ∈ {±1}²`. -/
@[expose] public noncomputable def stereoArcPt2 (R sx sy t : CReal) : CReal × CReal :=
  (sx * R * stereoCos t, sy * R * stereoSin t)

/-- Semantic non-crossing proposition for a 4-arc stereographic circular UV loop of radius `R`:
every quadrant arc is injective, opposite arcs are strictly disjoint, and adjacent arcs intersect
ONLY at their shared axis vertex! -/
@[expose] public def StereoCircle4NoCross (R : CReal) : Prop :=
  -- 1. All 4 quadrant arcs are injective on [0, 1] (no self-crossings)
  (∀ sx sy t1 t2 : CReal, (sx = 1 ∨ sx = -1) → (sy = 1 ∨ sy = -1) →
    (0 : CReal) ≤ t1 → t1 ≤ 1 → (0 : CReal) ≤ t2 → t2 ≤ 1 →
    stereoArcPt2 R sx sy t1 = stereoArcPt2 R sx sy t2 → t1 = t2) ∧
  -- 2. Opposite arcs are strictly disjoint
  (∀ t1 t2 : CReal, (0 : CReal) ≤ t1 → t1 ≤ 1 → (0 : CReal) ≤ t2 → t2 ≤ 1 →
    stereoArcPt2 R 1 1 t1 ≠ stereoArcPt2 R (-1) (-1) t2 ∧
    stereoArcPt2 R (-1) 1 t1 ≠ stereoArcPt2 R 1 (-1) t2) ∧
  -- 3. Adjacent arcs meet ONLY at their shared axis endpoint
  (∀ t1 t2 : CReal, (0 : CReal) ≤ t1 → t1 ≤ 1 → (0 : CReal) ≤ t2 → t2 ≤ 1 →
    (stereoArcPt2 R 1 1 t1 = stereoArcPt2 R (-1) 1 t2 → t1 = 1 ∧ t2 = 1) ∧
    (stereoArcPt2 R (-1) 1 t1 = stereoArcPt2 R (-1) (-1) t2 → t1 = 0 ∧ t2 = 0) ∧
    (stereoArcPt2 R (-1) (-1) t1 = stereoArcPt2 R 1 (-1) t2 → t1 = 1 ∧ t2 = 1) ∧
    (stereoArcPt2 R 1 (-1) t1 = stereoArcPt2 R 1 1 t2 → t1 = 0 ∧ t2 = 0))

/-- Semantic non-crossing proposition for a concentric annular curved UV trim face (`R_in < R_out`):
both outer and inner 4-arc circular loops satisfy `StereoCircle4NoCross`, and EVERY inner arc is
strictly disjoint from EVERY outer arc! -/
@[expose] public def StereoAnnulusNoCross (R_in R_out : CReal) : Prop :=
  StereoCircle4NoCross R_out ∧
  StereoCircle4NoCross R_in ∧
  ∀ sx1 sy1 sx2 sy2 t1 t2 : CReal,
    (sx1 = 1 ∨ sx1 = -1) → (sy1 = 1 ∨ sy1 = -1) →
    (sx2 = 1 ∨ sx2 = -1) → (sy2 = 1 ∨ sy2 = -1) →
    stereoArcPt2 R_in sx1 sy1 t1 ≠ stereoArcPt2 R_out sx2 sy2 t2

public theorem stereoArcPt2_normSq {R sx sy t : CReal}
    (hsx : sx = 1 ∨ sx = -1) (hsy : sy = 1 ∨ sy = -1) :
    let p := stereoArcPt2 R sx sy t
    p.1 * p.1 + p.2 * p.2 = R * R := by
  have hx2 : sx * sx = 1 := by rcases hsx with rfl | rfl <;> grind
  have hy2 : sy * sy = 1 := by rcases hsy with rfl | rfl <;> grind
  have hu := stereo_unit_circle t
  dsimp only [stereoArcPt2]
  calc
    sx * R * stereoCos t * (sx * R * stereoCos t) +
        sy * R * stereoSin t * (sy * R * stereoSin t)
        = (R * R) * ((sx * sx) * (stereoCos t * stereoCos t) +
            (sy * sy) * (stereoSin t * stereoSin t)) := by grind
    _ = (R * R) * (stereoCos t * stereoCos t + stereoSin t * stereoSin t) := by rw [hx2, hy2]; grind
    _ = R * R := by rw [hu]; grind

private theorem stereoCos_eq_zero_iff {t : CReal} (ht0 : (0 : CReal) ≤ t) :
    stereoCos t = 0 ↔ t = 1 := by
  unfold stereoCos
  have hW := stereo_den_pos t
  constructor
  · intro h
    have hmul : ((1 - t * t) / (1 + t * t)) * (1 + t * t) = 0 := by rw [h, CReal.zero_mul]
    rw [cReal_div_cancel_right hW.2.symm] at hmul
    have hfac : (1 - t) * (1 + t) = 0 := by grind
    rcases CReal.mul_eq_zero_iff.mp hfac with h1 | h2 <;> grind
  · intro h; subst h
    have hnum : (1 : CReal) - 1 * 1 = 0 := by grind
    rw [hnum, CReal.div_eq_mul_inv, CReal.zero_mul]

private theorem stereoSin_eq_zero_iff {t : CReal} :
    stereoSin t = 0 ↔ t = 0 := by
  unfold stereoSin
  have hW := stereo_den_pos t
  constructor
  · intro h
    have hmul : (((2 : CReal) * t) / (1 + t * t)) * (1 + t * t) = 0 := by rw [h, CReal.zero_mul]
    rw [cReal_div_cancel_right hW.2.symm] at hmul
    grind
  · intro h; subst h
    have hnum : (2 : CReal) * (0 : CReal) = 0 := by grind
    rw [hnum, CReal.div_eq_mul_inv, CReal.zero_mul]

/-- **Curved Circular 4-Arc UV Loop Non-Crossing Discharge (`<= std3`):** genuine geometric proof
of injectivity, opposite-arc strict disjointness, and adjacent-arc shared-endpoint intersection! -/
public theorem stereoCircle4Arcs_noCross {R : CReal} (hR : (0 : CReal) < R) :
    StereoCircle4NoCross R := by
  have hRne : R ≠ 0 := hR.2.symm
  refine ⟨?_, ?_, ?_⟩
  · intro sx sy t1 t2 hsx _ h10 h11 h20 h21 heq
    have hxEq : sx * R * stereoCos t1 = sx * R * stereoCos t2 := congrArg Prod.fst heq
    have hCosEq : stereoCos t1 = stereoCos t2 := by
      have hsub : (sx * R) * (stereoCos t1 - stereoCos t2) = 0 := by grind
      have hne : sx * R ≠ 0 := by rcases hsx with rfl | rfl <;> grind
      rcases CReal.mul_eq_zero_iff.mp hsub with h0 | h0
      · exact absurd h0 hne
      · exact CReal.sub_eq_zero_iff.mp h0
    exact stereo_quadrant_inj h10 h11 h20 h21 hCosEq
  · intro t1 t2 h10 h11 h20 h21
    have hb1 := stereo_first_quadrant_bounds h10 h11
    have hb2 := stereo_first_quadrant_bounds h20 h21
    constructor
    · intro heq
      have hx := congrArg Prod.fst heq
      have hy := congrArg Prod.snd heq
      dsimp only [stereoArcPt2] at hx hy
      have hc0 : stereoCos t1 = 0 := by
        have h1 : R * (stereoCos t1 + stereoCos t2) = 0 := by grind
        rcases CReal.mul_eq_zero_iff.mp h1 with h0 | h0
        · exact absurd h0 hRne
        · grind
      have hs0 : stereoSin t1 = 0 := by
        have h1 : R * (stereoSin t1 + stereoSin t2) = 0 := by grind
        rcases CReal.mul_eq_zero_iff.mp h1 with h0 | h0
        · exact absurd h0 hRne
        · grind
      have hu := stereo_unit_circle t1
      rw [hc0, hs0] at hu; grind
    · intro heq
      have hx := congrArg Prod.fst heq
      have hy := congrArg Prod.snd heq
      dsimp only [stereoArcPt2] at hx hy
      have hc0 : stereoCos t1 = 0 := by
        have h1 : R * (stereoCos t1 + stereoCos t2) = 0 := by grind
        rcases CReal.mul_eq_zero_iff.mp h1 with h0 | h0
        · exact absurd h0 hRne
        · grind
      have hs0 : stereoSin t1 = 0 := by
        have h1 : R * (stereoSin t1 + stereoSin t2) = 0 := by grind
        rcases CReal.mul_eq_zero_iff.mp h1 with h0 | h0
        · exact absurd h0 hRne
        · grind
      have hu := stereo_unit_circle t1
      rw [hc0, hs0] at hu; grind
  · intro t1 t2 h10 h11 h20 h21
    have hb1 := stereo_first_quadrant_bounds h10 h11
    have hb2 := stereo_first_quadrant_bounds h20 h21
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro heq
      have hx := congrArg Prod.fst heq; dsimp only [stereoArcPt2] at hx
      have h1 : R * (stereoCos t1 + stereoCos t2) = 0 := by grind
      rcases CReal.mul_eq_zero_iff.mp h1 with h0 | h0
      · exact absurd h0 hRne
      · exact ⟨(stereoCos_eq_zero_iff h10).mp (by grind),
               (stereoCos_eq_zero_iff h20).mp (by grind)⟩
    · intro heq
      have hy := congrArg Prod.snd heq; dsimp only [stereoArcPt2] at hy
      have h1 : R * (stereoSin t1 + stereoSin t2) = 0 := by grind
      rcases CReal.mul_eq_zero_iff.mp h1 with h0 | h0
      · exact absurd h0 hRne
      · exact ⟨stereoSin_eq_zero_iff.mp (by grind), stereoSin_eq_zero_iff.mp (by grind)⟩
    · intro heq
      have hx := congrArg Prod.fst heq; dsimp only [stereoArcPt2] at hx
      have h1 : R * (stereoCos t1 + stereoCos t2) = 0 := by grind
      rcases CReal.mul_eq_zero_iff.mp h1 with h0 | h0
      · exact absurd h0 hRne
      · exact ⟨(stereoCos_eq_zero_iff h10).mp (by grind),
               (stereoCos_eq_zero_iff h20).mp (by grind)⟩
    · intro heq
      have hy := congrArg Prod.snd heq; dsimp only [stereoArcPt2] at hy
      have h1 : R * (stereoSin t1 + stereoSin t2) = 0 := by grind
      rcases CReal.mul_eq_zero_iff.mp h1 with h0 | h0
      · exact absurd h0 hRne
      · exact ⟨stereoSin_eq_zero_iff.mp (by grind), stereoSin_eq_zero_iff.mp (by grind)⟩

/-- **Curved Annular UV Loop Non-Crossing Discharge (`<= std3`):** outer circle `R_out` and inner
circular hole `R_in < R_out` satisfy `StereoCircle4NoCross` individually and are strictly disjoint
across all 16 inner/outer arc pairs! -/
public theorem stereoConcentricHole_noCross {R_in R_out : CReal}
    (hIn : (0 : CReal) < R_in) (hLt : R_in < R_out) :
    StereoAnnulusNoCross R_in R_out := by
  have hOut : (0 : CReal) < R_out := by grind
  refine ⟨stereoCircle4Arcs_noCross hOut, stereoCircle4Arcs_noCross hIn,
    fun sx1 sy1 sx2 sy2 t1 t2 hsx1 hsy1 hsx2 hsy2 heq => ?_⟩
  have hn1 := stereoArcPt2_normSq (R := R_in) (t := t1) hsx1 hsy1
  have hn2 := stereoArcPt2_normSq (R := R_out) (t := t2) hsx2 hsy2
  rw [heq] at hn1
  have hsqLt := cReal_sq_lt_sq_of_nonneg hIn.1 hLt
  grind

/-- Build a curved quadric CW inner-hole loop (`flags = uvLoopCurvedFlag`, `enclosingLoop = 0`,
`edgeCnt ≥ 2`). -/
@[expose] public def mkCurvedHoleLoop (faceId firstHe edgeCnt : Nat) : UvLoopDescModel :=
  { faceId := faceId
    orient := uvLoopCwOrient
    enclosingLoop := 0
    firstHe := firstHe
    edgeCnt := edgeCnt
    flags := uvLoopCurvedFlag
    probeHe := firstHe
    minVert := 0 }

/-- **2-Loop Curved Annulus `FaceNestingValid` Discharge:** outer CCW 4-arc stereographic circle
(`firstHe = 0, edgeCnt = 4`) plus inner CW 4-arc circular hole (`firstHe = 4, edgeCnt = 4`,
`enclosingLoop = 0`, `faceHeCnt = 8`). -/
public theorem faceNestingValid_curved_annulus (faceId : Nat) :
    FaceNestingValid [mkCurvedOuterLoop faceId 4, mkCurvedHoleLoop faceId 4 4] faceId 8 := by
  have hMin : (if (1#32 &&& 1#32) ≠ 0#32 then 2 else 3) ≤ 4 := by decide
  refine ⟨by simp, by simp, by decide,
    by simp [uvLoopEdgeSum, mkCurvedOuterLoop, mkCurvedHoleLoop], ?_,
    0, by simp, rfl, rfl, ?_⟩
  · intro i hi
    simp only [List.length_cons, List.length_nil] at hi
    rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl
    · simp only [List.getElem_cons_zero, mkCurvedOuterLoop, List.take_zero, uvLoopEdgeSum,
        List.foldl_nil, UvLoopDescModel.minEdges, uvLoopCurvedFlag]
      exact ⟨trivial, hMin, trivial⟩
    · simp only [List.getElem_cons_succ, List.getElem_cons_zero, mkCurvedHoleLoop,
        List.take_succ_cons, List.take_zero, uvLoopEdgeSum, List.foldl_cons, List.foldl_nil,
        mkCurvedOuterLoop, UvLoopDescModel.minEdges, uvLoopCurvedFlag]
      exact ⟨trivial, hMin, trivial⟩
  · intro i hi hne
    simp only [List.length_cons, List.length_nil] at hi
    have hi1 : i = 1 := by omega
    subst hi1
    exact ⟨rfl, rfl⟩

/-- Certified `UvNoCrossCert.curvedDisjoint` backed by `stereoCircle4Arcs_noCross` (non-trivial
geometric non-crossing proof over `CReal`!). -/
@[expose] public noncomputable def mkCurvedCircleUvNoCrossCert
    (faceId : Nat) {R : CReal} (hR : (0 : CReal) < R) :
    UvNoCrossCert :=
  .curvedDisjoint [mkCurvedOuterLoop faceId 4]
    (fun l hl => by
      simp only [List.mem_singleton] at hl; subst hl
      change (if (1#32 &&& 1#32) ≠ 0#32 then 2 else 3) ≤ 4
      decide)
    (StereoCircle4NoCross R) (stereoCircle4Arcs_noCross hR)

/-- Certified 2-loop `UvNoCrossCert.curvedDisjoint` backed by `stereoConcentricHole_noCross` for
an annular face with BOTH an outer CCW 4-arc circle AND a concentric inner CW 4-arc hole! -/
@[expose] public noncomputable def mkCurvedAnnulusUvNoCrossCert (faceId : Nat) {R_in R_out : CReal}
    (hIn : (0 : CReal) < R_in) (hLt : R_in < R_out) : UvNoCrossCert :=
  .curvedDisjoint [mkCurvedOuterLoop faceId 4, mkCurvedHoleLoop faceId 4 4]
    (fun l hl => by
      have hMin : (if (1#32 &&& 1#32) ≠ 0#32 then 2 else 3) ≤ 4 := by decide
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
      rcases hl with rfl | rfl <;> exact hMin)
    (StereoAnnulusNoCross R_in R_out) (stereoConcentricHole_noCross hIn hLt)

/-- Build a `CertifiedUvFaceSpec` for a curved quadric/torus face backed by BOTH
`faceNestingValid_curved_two_arc` (`uvLoopsOk = 1`) AND a genuine `StereoCircle4NoCross` proof
(`noCrossOk = 1`). -/
@[expose] public noncomputable def mkCurvedCircleUvFaceSpec (originShell originFace inOther : Nat)
    (hShell : originShell ≤ 1) (hClass : inOther ≤ 3)
    {R : CReal} (hR : (0 : CReal) < R) : CertifiedUvFaceSpec :=
  { originShell := originShell
    originFace := originFace
    inOther := inOther
    loops := [mkCurvedOuterLoop originFace 4]
    faceHeCnt := 4
    hShell := hShell
    hClass := hClass
    hNesting := faceNestingValid_curved_two_arc originFace 4 (by decide) (by decide)
    noCrossCert := mkCurvedCircleUvNoCrossCert originFace hR }

/-- Build a 2-loop `CertifiedUvFaceSpec` for an annular curved cap face (`faceHeCnt = 8`:
4-arc CCW outer circle + 4-arc CW inner hole) backed by BOTH `faceNestingValid_curved_annulus`
AND `StereoAnnulusNoCross`! -/
@[expose] public noncomputable def mkCurvedAnnulusUvFaceSpec (originShell originFace inOther : Nat)
    (hShell : originShell ≤ 1) (hClass : inOther ≤ 3)
    {R_in R_out : CReal} (hIn : (0 : CReal) < R_in) (hLt : R_in < R_out) : CertifiedUvFaceSpec :=
  { originShell := originShell
    originFace := originFace
    inOther := inOther
    loops := [mkCurvedOuterLoop originFace 4, mkCurvedHoleLoop originFace 4 4]
    faceHeCnt := 8
    hShell := hShell
    hClass := hClass
    hNesting := faceNestingValid_curved_annulus originFace
    noCrossCert := mkCurvedAnnulusUvNoCrossCert originFace hIn hLt }


/-- 1D stereographic `(1, 1, 2)` weight table `(1, 1, 2)`. -/
@[expose] public noncomputable def stereoW : Nat → CReal
  | 0 => 1
  | 1 => 1
  | _ => 2

/-- 1D stereographic `(1, 1, 2)` cosine control coordinates `(1, 1, 0)`. -/
@[expose] public noncomputable def stereoCx : Nat → CReal
  | 0 => 1
  | 1 => 1
  | _ => 0

/-- 1D stereographic `(1, 1, 2)` sine control coordinates `(0, 1, 1)`. -/
@[expose] public noncomputable def stereoSy : Nat → CReal
  | 0 => 0
  | 1 => 1
  | _ => 1


/-! ## 3. Shared Polar / Periodic Watertightness Topology Checker -/

@[expose] public def polarSheetTopoCheck (hes : List HalfEdgeRef) (nV nE nF : Nat) : Bool :=
  let d : HalfEdgeRef := ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, false⟩
  let n := hes.length
  (List.range n).all fun i =>
    let h := hes.getD i d
    let hn := hes.getD h.next d
    let hp := hes.getD h.prev d
    let tw := hes.getD h.twin d
    decide (h.srcVert < nV) && decide (h.dstVert < nV) &&
    decide (h.topoEdge < nE) && decide (h.faceIdx < nF) &&
    decide (h.next < n) && decide (h.prev < n) &&
    decide (h.next ≠ i) && decide (h.prev ≠ i) &&
    decide (hn.prev = i) && decide (hp.next = i) &&
    decide (hn.srcVert = h.dstVert) && decide (hn.geomVertS = h.geomVertD) &&
    decide (hn.faceIdx = h.faceIdx) &&
    if h.isPoleEdge then
      decide (h.geomVertS = h.geomVertD)
    else
      decide (h.twin < n) && decide (h.twin ≠ i) &&
      decide (tw.isPoleEdge = false) && decide (tw.twin = i) &&
      decide (tw.srcVert = h.dstVert) && decide (tw.dstVert = h.srcVert) &&
      decide (tw.geomVertS = h.geomVertD) && decide (tw.geomVertD = h.geomVertS) &&
      decide (tw.topoEdge = h.topoEdge) && decide (tw.geomCurve = h.geomCurve) &&
      (List.range n).all fun j =>
        let hj := hes.getD j d
        if j = i ∨ j = h.twin ∨ hj.isPoleEdge then true
        else decide (hj.topoEdge ≠ h.topoEdge)

public theorem sheetIsWatertight_of_polarCheck {s : SheetRef}
    (hLenPos : 0 < s.halfEdges.length) (hLenMax : s.halfEdges.length ≤ 0x1FFFFFFF)
    (hV : 0 < s.numTopoVerts) (hE : 0 < s.numTopoEdges) (hF : 0 < s.faces.length)
    (hFilt : (s.halfEdges.filter fun h => !h.isPoleEdge).length = 2 * s.numTopoEdges)
    (hChk : polarSheetTopoCheck s.halfEdges s.numTopoVerts s.numTopoEdges s.faces.length = true)
    (hEulLe : s.eulerChar ≤ 2) (hEulEv : s.eulerChar % 2 = 0) :
    s.IsWatertight := by
  refine ⟨hLenPos, hLenMax, hV, hE, hF, hFilt, fun i hi => ?_, hEulLe, hEulEv⟩
  unfold polarSheetTopoCheck at hChk
  have hall := (List.all_eq_true.mp hChk) i (List.mem_range.mpr hi)
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hall
  rcases hall with
    ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩, h11⟩, h12⟩, h13⟩, hPole⟩
  refine ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, fun hp => ?_, fun hnp => ?_⟩
  · simp only [hp, ↓reduceIte, decide_eq_true_eq] at hPole; exact hPole
  · simp only [hnp, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq,
      List.all_eq_true, List.mem_range] at hPole
    rcases hPole with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h14, h15⟩, h16⟩, h17⟩, h18⟩, h19⟩, h20⟩, h21⟩, h22⟩, h23⟩, h24⟩
    refine ⟨h14, h15, h16, h17, h18, h19, h20, h21, h22, h23, fun j hj hji hjtw hjp => ?_⟩
    have hjj := h24 j hj
    simp only [hji, hjtw, hjp, Bool.false_eq_true, or_self, ↓reduceIte, decide_eq_true_eq] at hjj
    exact hjj

/-! ## 4. `<= std3` Compile-Time Axiom Guards (`100%` of Public Decls) -/

#assert_std3 stereoCos
#assert_std3 stereoSin
#assert_std3 cReal_div_cancel_right
#assert_std3 cReal_sq_le_sq_of_nonneg
#assert_std3 cReal_sq_lt_sq_of_nonneg
#assert_std3 cReal_le_of_sq_le_sq
#assert_std3 cReal_lt_of_sq_lt_sq
#assert_std3 cSqrt_pos_of_pos_cb
#assert_std3 cSqrt_sq_eq_self
#assert_std3 exists_min2_pos_cb
#assert_std3 ball_coord_bounds_cb
#assert_std3 bernstein_2_0_cb
#assert_std3 bernstein_2_1_cb
#assert_std3 bernstein_2_2_cb
#assert_std3 bernstein_1_0_cb
#assert_std3 bernstein_1_1_cb
#assert_std3 stereo_den_pos
#assert_std3 stereo_unit_circle
#assert_std3 stereo_first_quadrant_bounds
#assert_std3 stereo_first_quadrant_surj
#assert_std3 stereo_quadrant_inj
#assert_std3 quadRay_inside_unique_hit
#assert_std3 quadRay_outside_zero_hits
#assert_std3 quadRay_outside_two_hits
#assert_std3 stereoArcPt2
#assert_std3 StereoCircle4NoCross
#assert_std3 StereoAnnulusNoCross
#assert_std3 stereoArcPt2_normSq
#assert_std3 stereoCircle4Arcs_noCross
#assert_std3 stereoConcentricHole_noCross
#assert_std3 mkCurvedHoleLoop
#assert_std3 faceNestingValid_curved_annulus
#assert_std3 mkCurvedCircleUvNoCrossCert
#assert_std3 mkCurvedAnnulusUvNoCrossCert
#assert_std3 mkCurvedCircleUvFaceSpec
#assert_std3 mkCurvedAnnulusUvFaceSpec
#assert_std3 stereoW
#assert_std3 stereoCx
#assert_std3 stereoSy
#assert_std3 polarSheetTopoCheck
#assert_std3 sheetIsWatertight_of_polarCheck

end LeanQbe.T.Examples.BRep.Proofs
