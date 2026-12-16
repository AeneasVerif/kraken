/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.BRep.Proofs.CurvedBridgeStereo
public import LeanQbe.T.Examples.BRep.Proofs.CurvedBridgeCyl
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
# Curved Witness-Bridge Discharges: Cylinder (Re-exported) & 8-Octant Polar Sphere
  (`BRep/Proofs/CurvedBridgeCylSphere.lean`)

Zero-Mathlib (`<= std3`, `0` sorry, `0` ISA imports, `100%` `#assert_std3`) production module
publicly re-exporting `CurvedBridgeStereo` + `CurvedBridgeCyl` and discharging
`RaySamplesCoverSolids`, `hBvhModels`, `uv_loops_ok`, 32-half-edge polar `WatertightSheets`
(`V=6, E=12, F=8, χ=2`), stereographic octant pullback, and implicit-equation equivalence
(`GeomBoundary sphereBRepRef = Boundary SphereSolidSet3`) for exact 8-octant spheres.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.BRep.Proofs

open LeanQbe.T.Examples.Flint.Ref
open LeanQbe.T.Examples.Flint.Proofs
open LeanQbe.T.Examples.BRep.Ref
open LeanQbe.T.Examples.BRep.Spec

/-! ## 4. Exact Sphere (`(x - cx)² + (y - cy)² + (z - cz)² ≤ R²`) -/

/-- Closed Euclidean ball centered at `(cx, cy, cz)` of radius `R` in `ℝ³`. -/
@[expose] public def SphereSolidSet3 (cx cy cz R : CReal) : Set3 :=
  fun p => distSq (cx, cy, cz) p ≤ R * R

/-- Open Euclidean ball interior predicate. -/
@[expose] public def SphereSolidOpen (cx cy cz R : CReal) : Set3 :=
  fun p => distSq (cx, cy, cz) p < R * R

/-- Exact spherical boundary surface `distSq (cx, cy, cz) p = R²`. -/
@[expose] public def SphereSolidBnd (cx cy cz R : CReal) : Set3 :=
  fun p => distSq (cx, cy, cz) p = R * R

/-- Tight enclosing rational AABB `[cx-R, cx+R] × [cy-R, cy+R] × [cz-R, cz+R]`. -/
@[expose] public noncomputable def sphereBox3Rat (cx cy cz R : Rat) : Box3Rat :=
  { xmin := cx - R, xmax := cx + R
    ymin := cy - R, ymax := cy + R
    zmin := cz - R, zmax := cz + R }

/-- Pure-`ℚ` stereographic `(1, 1, 2) × (1, 1, 2)` bidegree-`(2, 2)` octant rational Bézier patch
on the sphere of radius `R` (zero `√2`, weights `∈ {1, 2, 4} > 0`!). -/
@[expose] public noncomputable def sphereOctantPatch
    (cx cy cz R sx sy sz : CReal) : RatBezierPatch :=
  { degU := 2
    degV := 2
    ctrl := fun i j =>
      { x := cx + sx * R * stereoCx i * stereoCx j
        y := cy + sy * R * stereoSy i * stereoCx j
        z := cz + sz * R * stereoSy j
        w := stereoW i * stereoW j } }

/-- Exact algebraic evaluation of `sphereOctantPatch` over `CReal`! -/
public theorem sphereOctantPatch_eval (cx cy cz R sx sy sz u v : CReal) :
    (sphereOctantPatch cx cy cz R sx sy sz).eval u v =
      (cx + sx * R * stereoCos u * stereoCos v,
       cy + sy * R * stereoSin u * stereoCos v,
       cz + sz * R * stereoSin v) := by
  have hWu := stereo_den_pos u
  have hWv := stereo_den_pos v
  have hWuv : (0 : CReal) < ((1 : CReal) + u * u) * ((1 : CReal) + v * v) := cReal_mul_pos hWu hWv
  have hcanU : ((1 : CReal) + u * u) * ((1 : CReal) + u * u)⁻¹ = 1 :=
    CReal.mul_inv_cancel hWu.2.symm
  have hcanV : ((1 : CReal) + v * v) * ((1 : CReal) + v * v)⁻¹ = 1 :=
    CReal.mul_inv_cancel hWv.2.symm
  have hcanUV : (((1 : CReal) + u * u) * ((1 : CReal) + v * v)) *
      (((1 : CReal) + u * u) * ((1 : CReal) + v * v))⁻¹ = 1 :=
    CReal.mul_inv_cancel hWuv.2.symm
  have hinvProd : (((1 : CReal) + u * u) * ((1 : CReal) + v * v))⁻¹ =
      ((1 : CReal) + u * u)⁻¹ * ((1 : CReal) + v * v)⁻¹ := by
    have hmul : (((1 : CReal) + u * u) * ((1 : CReal) + v * v)) *
        ((((1 : CReal) + u * u) * ((1 : CReal) + v * v))⁻¹ -
          ((1 : CReal) + u * u)⁻¹ * ((1 : CReal) + v * v)⁻¹) = 0 := by
      calc
        _ = (((1 : CReal) + u * u) * ((1 : CReal) + v * v)) *
              (((1 : CReal) + u * u) * ((1 : CReal) + v * v))⁻¹ -
            (((1 : CReal) + u * u) * ((1 : CReal) + u * u)⁻¹) *
              (((1 : CReal) + v * v) * ((1 : CReal) + v * v)⁻¹) := by grind
        _ = 0 := by rw [hcanUV, hcanU, hcanV]; grind
    rcases CReal.mul_eq_zero_iff.mp hmul with h0 | h0
    · exact absurd h0 hWuv.2.symm
    · exact CReal.sub_eq_zero_iff.mp h0
  simp only [RatBezierPatch.eval, RatBezierPatch.evalDen, RatBezierPatch.evalNumX,
    RatBezierPatch.evalNumY, RatBezierPatch.evalNumZ, sumUpTo, sphereOctantPatch,
    stereoW, stereoCx, stereoSy, Nat.zero_add, show (1 + 1 : Nat) = 2 from rfl,
    bernstein_2_0_cb, bernstein_2_1_cb, bernstein_2_2_cb]
  have hden :
      ((1 - u) * (1 - u) * ((1 - v) * (1 - v)) * (1 * 1) +
          (1 - u) * (1 - u) * (2 * v * (1 - v)) * (1 * 1) +
          (1 - u) * (1 - u) * (v * v) * (1 * 2)) +
        (2 * u * (1 - u) * ((1 - v) * (1 - v)) * (1 * 1) +
          2 * u * (1 - u) * (2 * v * (1 - v)) * (1 * 1) +
          2 * u * (1 - u) * (v * v) * (1 * 2)) +
        (u * u * ((1 - v) * (1 - v)) * (2 * 1) +
          u * u * (2 * v * (1 - v)) * (2 * 1) +
          u * u * (v * v) * (2 * 2)) =
      (1 + u * u) * (1 + v * v) := by grind
  rw [hden]
  have hnx :
      ((1 - u) * (1 - u) * ((1 - v) * (1 - v)) * (1 * 1) * (cx + sx * R * 1 * 1) +
          (1 - u) * (1 - u) * (2 * v * (1 - v)) * (1 * 1) * (cx + sx * R * 1 * 1) +
          (1 - u) * (1 - u) * (v * v) * (1 * 2) * (cx + sx * R * 1 * 0)) +
        (2 * u * (1 - u) * ((1 - v) * (1 - v)) * (1 * 1) * (cx + sx * R * 1 * 1) +
          2 * u * (1 - u) * (2 * v * (1 - v)) * (1 * 1) * (cx + sx * R * 1 * 1) +
          2 * u * (1 - u) * (v * v) * (1 * 2) * (cx + sx * R * 1 * 0)) +
        (u * u * ((1 - v) * (1 - v)) * (2 * 1) * (cx + sx * R * 0 * 1) +
          u * u * (2 * v * (1 - v)) * (2 * 1) * (cx + sx * R * 0 * 1) +
          u * u * (v * v) * (2 * 2) * (cx + sx * R * 0 * 0)) =
      cx * ((1 + u * u) * (1 + v * v)) + sx * R * (1 - u * u) * (1 - v * v) := by grind
  have hny :
      ((1 - u) * (1 - u) * ((1 - v) * (1 - v)) * (1 * 1) * (cy + sy * R * 0 * 1) +
          (1 - u) * (1 - u) * (2 * v * (1 - v)) * (1 * 1) * (cy + sy * R * 0 * 1) +
          (1 - u) * (1 - u) * (v * v) * (1 * 2) * (cy + sy * R * 0 * 0)) +
        (2 * u * (1 - u) * ((1 - v) * (1 - v)) * (1 * 1) * (cy + sy * R * 1 * 1) +
          2 * u * (1 - u) * (2 * v * (1 - v)) * (1 * 1) * (cy + sy * R * 1 * 1) +
          2 * u * (1 - u) * (v * v) * (1 * 2) * (cy + sy * R * 1 * 0)) +
        (u * u * ((1 - v) * (1 - v)) * (2 * 1) * (cy + sy * R * 1 * 1) +
          u * u * (2 * v * (1 - v)) * (2 * 1) * (cy + sy * R * 1 * 1) +
          u * u * (v * v) * (2 * 2) * (cy + sy * R * 1 * 0)) =
      cy * ((1 + u * u) * (1 + v * v)) + sy * R * ((2 : CReal) * u) * (1 - v * v) := by grind
  have hnz :
      ((1 - u) * (1 - u) * ((1 - v) * (1 - v)) * (1 * 1) * (cz + sz * R * 0) +
          (1 - u) * (1 - u) * (2 * v * (1 - v)) * (1 * 1) * (cz + sz * R * 1) +
          (1 - u) * (1 - u) * (v * v) * (1 * 2) * (cz + sz * R * 1)) +
        (2 * u * (1 - u) * ((1 - v) * (1 - v)) * (1 * 1) * (cz + sz * R * 0) +
          2 * u * (1 - u) * (2 * v * (1 - v)) * (1 * 1) * (cz + sz * R * 1) +
          2 * u * (1 - u) * (v * v) * (1 * 2) * (cz + sz * R * 1)) +
        (u * u * ((1 - v) * (1 - v)) * (2 * 1) * (cz + sz * R * 0) +
          u * u * (2 * v * (1 - v)) * (2 * 1) * (cz + sz * R * 1) +
          u * u * (v * v) * (2 * 2) * (cz + sz * R * 1)) =
      cz * ((1 + u * u) * (1 + v * v)) + sz * R * (1 + u * u) * ((2 : CReal) * v) := by grind
  rw [hnx, hny, hnz]
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · simp only [stereoCos]; rw [CReal.div_eq_mul_inv, CReal.div_eq_mul_inv, CReal.div_eq_mul_inv,
      hinvProd]
    calc
      (cx * ((1 + u * u) * (1 + v * v)) + sx * R * (1 - u * u) * (1 - v * v)) *
          ((1 + u * u)⁻¹ * (1 + v * v)⁻¹)
          = cx * (((1 + u * u) * (1 + u * u)⁻¹) * ((1 + v * v) * (1 + v * v)⁻¹)) +
              sx * R * ((1 - u * u) * (1 + u * u)⁻¹) * ((1 - v * v) * (1 + v * v)⁻¹) := by grind
      _ = cx + sx * R * ((1 - u * u) * (1 + u * u)⁻¹) * ((1 - v * v) * (1 + v * v)⁻¹) := by
            rw [hcanU, hcanV]; grind
  · simp only [stereoSin, stereoCos]; rw [CReal.div_eq_mul_inv, CReal.div_eq_mul_inv,
      CReal.div_eq_mul_inv, hinvProd]
    calc
      (cy * ((1 + u * u) * (1 + v * v)) + sy * R * ((2 : CReal) * u) * (1 - v * v)) *
          ((1 + u * u)⁻¹ * (1 + v * v)⁻¹)
          = cy * (((1 + u * u) * (1 + u * u)⁻¹) * ((1 + v * v) * (1 + v * v)⁻¹)) +
              sy * R * (((2 : CReal) * u) * (1 + u * u)⁻¹) *
                ((1 - v * v) * (1 + v * v)⁻¹) := by grind
      _ = cy + sy * R * (((2 : CReal) * u) * (1 + u * u)⁻¹) *
            ((1 - v * v) * (1 + v * v)⁻¹) := by rw [hcanU, hcanV]; grind
  · simp only [stereoSin]; rw [CReal.div_eq_mul_inv, CReal.div_eq_mul_inv, hinvProd]
    calc
      (cz * ((1 + u * u) * (1 + v * v)) + sz * R * (1 + u * u) * ((2 : CReal) * v)) *
          ((1 + u * u)⁻¹ * (1 + v * v)⁻¹)
          = cz * (((1 + u * u) * (1 + u * u)⁻¹) * ((1 + v * v) * (1 + v * v)⁻¹)) +
              sz * R * ((1 + u * u) * (1 + u * u)⁻¹) * (((2 : CReal) * v) * (1 + v * v)⁻¹) := by
            grind
      _ = cz + sz * R * (((2 : CReal) * v) * (1 + v * v)⁻¹) := by rw [hcanU, hcanV]; grind

/-- Every stereographic `(2, 2)` octant patch lies identically on `distSq (cx, cy, cz) p = R²`! -/
public theorem sphereOctantPatch_on_sphere {cx cy cz R sx sy sz : CReal}
    (hsx : sx = 1 ∨ sx = -1) (hsy : sy = 1 ∨ sy = -1) (hsz : sz = 1 ∨ sz = -1) (u v : CReal) :
    distSq (cx, cy, cz) ((sphereOctantPatch cx cy cz R sx sy sz).eval u v) = R * R := by
  rw [sphereOctantPatch_eval]
  unfold distSq; simp only
  have hx2 : sx * sx = 1 := by rcases hsx with rfl | rfl <;> grind
  have hy2 : sy * sy = 1 := by rcases hsy with rfl | rfl <;> grind
  have hz2 : sz * sz = 1 := by rcases hsz with rfl | rfl <;> grind
  have hu := stereo_unit_circle u
  have hv := stereo_unit_circle v
  calc
    (cx - (cx + sx * R * stereoCos u * stereoCos v)) *
        (cx - (cx + sx * R * stereoCos u * stereoCos v)) +
      (cy - (cy + sy * R * stereoSin u * stereoCos v)) *
        (cy - (cy + sy * R * stereoSin u * stereoCos v)) +
      (cz - (cz + sz * R * stereoSin v)) * (cz - (cz + sz * R * stereoSin v))
        = (R * R) * (((sx * sx) * (stereoCos u * stereoCos u) +
            (sy * sy) * (stereoSin u * stereoSin u)) * (stereoCos v * stereoCos v) +
            (sz * sz) * (stereoSin v * stereoSin v)) := by grind
    _ = (R * R) * ((stereoCos u * stereoCos u + stereoSin u * stereoSin u) *
          (stereoCos v * stereoCos v) + stereoSin v * stereoSin v) := by
          rw [hx2, hy2, hz2]; grind
    _ = (R * R) * (stereoCos v * stereoCos v + stereoSin v * stereoSin v) := by rw [hu]; grind
    _ = R * R := by rw [hv]; grind

/-- One trimmed octant face of a sphere. -/
@[expose] public noncomputable def sphereOctantFace
    (cx cy cz R sx sy sz : CReal) : TrimmedFaceRef :=
  { patch := sphereOctantPatch cx cy cz R sx sy sz
    implEval := fun p => distSq (cx, cy, cz) p - R * R
    inUvDom := fun _ _ => True
    outNormal := fun p => (p.1 - cx, p.2.1 - cy, p.2.2 - cz) }

/-- All 8 stereographic `(2, 2)` octant faces of a sphere. -/
@[expose] public noncomputable def sphereFaces (cx cy cz R : CReal) : List TrimmedFaceRef :=
  [ sphereOctantFace cx cy cz R 1 1 1
  , sphereOctantFace cx cy cz R (-1) 1 1
  , sphereOctantFace cx cy cz R (-1) (-1) 1
  , sphereOctantFace cx cy cz R 1 (-1) 1
  , sphereOctantFace cx cy cz R 1 1 (-1)
  , sphereOctantFace cx cy cz R (-1) 1 (-1)
  , sphereOctantFace cx cy cz R (-1) (-1) (-1)
  , sphereOctantFace cx cy cz R 1 (-1) (-1) ]

/-- Genuine 32-half-edge polar octahedron topology for an 8-octant stereographic sphere:
`V = 6` (4 equator + N/S poles), `E = 12` non-pole arcs, `F = 8` octants, `8` `isPoleEdge = true`
polar edges (one at each octant's `v = 1` pole collapse), `24 = 2*E` non-pole HEs, `χ = 2`! -/
@[expose] public def spherePolarHalfEdges : List HalfEdgeRef :=
  (List.range 4).flatMap (fun q =>
    let qn := (q + 1) % 4
    let qp := (q + 3) % 4
    let b := 4 * q
    [ ⟨q, qn, q, qn, q, q, q, 16 + b, b + 1, b + 3, false⟩
    , ⟨qn, 4, qn, 4, 4 + qn, 4 + qn, q, 4 * qn + 3, b + 2, b, false⟩
    , ⟨4, 4, 4, 4, 0, 0, q, 0, b + 3, b + 1, true⟩
    , ⟨4, q, 4, q, 4 + q, 4 + q, q, 4 * qp + 1, b, b + 2, false⟩ ]) ++
  (List.range 4).flatMap (fun q =>
    let qn := (q + 1) % 4
    let qp := (q + 3) % 4
    let b := 16 + 4 * q
    [ ⟨qn, q, qn, q, q, q, 4 + q, 4 * q, b + 1, b + 3, false⟩
    , ⟨q, 5, q, 5, 8 + q, 8 + q, 4 + q, 16 + 4 * qp + 3, b + 2, b, false⟩
    , ⟨5, 5, 5, 5, 0, 0, 4 + q, 0, b + 3, b + 1, true⟩
    , ⟨5, qn, 5, qn, 8 + qn, 8 + qn, 4 + q, 16 + 4 * qn + 1, b, b + 2, false⟩ ])


private theorem spherePolarCheck_eq_true :
    polarSheetTopoCheck spherePolarHalfEdges 6 12 8 = true := by decide

/-- Watertight 8-octant polar sphere sheet
(`V=6, E=12, F=8, 32 HEs [8 pole + 24 non-pole], χ=2`). -/
@[expose] public noncomputable def sphereSheet (cx cy cz R : CReal) : SheetRef :=
  { numTopoVerts := 6
    numTopoEdges := 12
    numInnerRings := 0
    halfEdges := spherePolarHalfEdges
    faces := sphereFaces cx cy cz R }

@[expose] public noncomputable def sphereVerts (cx cy cz R : CReal) : List Pt3 :=
  [ (cx + R, cy, cz), (cx, cy + R, cz), (cx - R, cy, cz), (cx, cy - R, cz)
  , (cx, cy, cz + R), (cx, cy, cz - R) ]

@[expose] public noncomputable def sphereBRepRef (cx cy cz R : CReal) : BRepRef :=
  { geomVerts := sphereVerts cx cy cz R
    sheets := [sphereSheet cx cy cz R] }

/-- **Sphere Polar Watertightness (`WatertightSheets`):** proves closed genus-0 2-manifold sheet
topology with 8 genuine `isPoleEdge = true` polar collapses (`V=6, E=12, F=8, χ=2`)! -/
public theorem sphereBRepRef_watertight (cx cy cz R : CReal) :
    WatertightSheets (sphereBRepRef cx cy cz R) := by
  intro s hs
  simp only [sphereBRepRef, List.mem_singleton] at hs; subst hs
  have hflen : (sphereSheet cx cy cz R).faces.length = 8 := rfl
  have heul : (sphereSheet cx cy cz R).eulerChar = 2 := by
    unfold SheetRef.eulerChar; rw [hflen]; rfl
  apply sheetIsWatertight_of_polarCheck
  · change 0 < spherePolarHalfEdges.length; decide
  · change spherePolarHalfEdges.length ≤ 0x1FFFFFFF; decide
  · change 0 < 6; decide
  · change 0 < 12; decide
  · rw [hflen]; decide
  · change (spherePolarHalfEdges.filter fun h => !h.isPoleEdge).length = 2 * 12; decide
  · rw [hflen]; exact spherePolarCheck_eq_true
  · rw [heul]; decide
  · rw [heul]; decide

/-- **Sphere Closedness (`IsClosed3`).** -/
public theorem sphereSolidSet3_isClosed3 {cx cy cz R : CReal} (hR : (0 : CReal) < R) :
    IsClosed3 (SphereSolidSet3 cx cy cz R) := by
  intro p hcl
  unfold SphereSolidSet3
  apply Classical.byContradiction; intro hgt
  let d := cSqrt (distSq (cx, cy, cz) p)
  have hd2Pos : (0 : CReal) < distSq (cx, cy, cz) p := by
    have := cReal_mul_pos hR hR; grind
  have hdPos : (0 : CReal) < d := cSqrt_pos_of_pos_cb hd2Pos
  have hdSq : d * d = distSq (cx, cy, cz) p := cSqrt_mul_self hd2Pos.1
  have hRltd : R < d := by
    apply Classical.byContradiction; intro hle
    have := cReal_sq_le_sq_of_nonneg hdPos.1 (by grind : d ≤ R); rw [hdSq] at this; grind
  let ε := (d - R) / (2 : CReal)
  have hεPos : (0 : CReal) < ε := cReal_half_pos (by grind)
  obtain ⟨q, hqBall, hqMem⟩ := hcl ε hεPos
  -- 3D Cauchy-Schwarz on u = q - c, v = p - q
  let α := cSqrt (distSq (cx, cy, cz) q)
  have hαnn := cSqrt_nonneg (distSq (cx, cy, cz) q)
  have hαSq : α * α = distSq (cx, cy, cz) q := cSqrt_mul_self (cReal_distSq_nonneg _ _)
  have hαLeR : α ≤ R := (cReal_le_of_sq_le_sq hR.1 (by rw [hαSq]; exact hqMem)).2
  let ux := q.1 - cx; let uy := q.2.1 - cy; let uz := q.2.2 - cz
  let vx := p.1 - q.1; let vy := p.2.1 - q.2.1; let vz := p.2.2 - q.2.2
  have hlag : (ux * vx + uy * vy + uz * vz) * (ux * vx + uy * vy + uz * vz) ≤
      (ux * ux + uy * uy + uz * uz) * (vx * vx + vy * vy + vz * vz) := by
    have h1 := CReal.sq_nonneg (ux * vy - uy * vx)
    have h2 := CReal.sq_nonneg (uy * vz - uz * vy)
    have h3 := CReal.sq_nonneg (uz * vx - ux * vz)
    grind
  have huEq : ux * ux + uy * uy + uz * uz = α * α := by
    rw [hαSq]; unfold distSq; dsimp only [ux, uy, uz]; grind
  have hvLt : vx * vx + vy * vy + vz * vz < ε * ε := by
    unfold Ball distSq at hqBall; dsimp only [vx, vy, vz]; grind
  have hdotSq : (ux * vx + uy * vy + uz * vz) * (ux * vx + uy * vy + uz * vz) ≤
      (R * ε) * (R * ε) := by
    have h1 : (α * α) * (vx * vx + vy * vy + vz * vz) ≤ (R * R) * (ε * ε) :=
      CReal.le_trans (CReal.mul_le_mul_of_nonneg_left hvLt.1 (CReal.sq_nonneg α))
        (CReal.mul_le_mul_of_nonneg_right (cReal_sq_le_sq_of_nonneg hαnn hαLeR) (CReal.sq_nonneg ε))
    rw [huEq] at hlag; grind
  have hdot : ux * vx + uy * vy + uz * vz ≤ R * ε :=
    (cReal_le_of_sq_le_sq (CReal.mul_nonneg hR.1 hεPos.1) hdotSq).2
  have hdLt : d * d < (R + ε) * (R + ε) := by
    rw [hdSq]
    have hexp : distSq (cx, cy, cz) p =
        (ux * ux + uy * uy + uz * uz) + (2 : CReal) * (ux * vx + uy * vy + uz * vz) +
        (vx * vx + vy * vy + vz * vz) := by
      unfold distSq; dsimp only [ux, uy, uz, vx, vy, vz]; grind
    rw [hexp, huEq]
    have hα2 : α * α ≤ R * R := cReal_sq_le_sq_of_nonneg hαnn hαLeR
    grind
  have hdLtRe := (cReal_lt_of_sq_lt_sq (by grind) hdLt).2
  dsimp only [ε] at hdLtRe; grind

/-- **Sphere Open Interior Characterization (`Interior (SphereSolidSet3) = SphereSolidOpen`).** -/
public theorem sphereSolidSet3_interior_eq {cx cy cz R : CReal} (hR : (0 : CReal) < R) :
    SetEq3 (Interior (SphereSolidSet3 cx cy cz R)) (SphereSolidOpen cx cy cz R) := by
  intro p
  constructor
  · rintro ⟨r, hr, hball⟩
    have hSelf : distSq (cx, cy, cz) p ≤ R * R := hball p (cReal_ball_self hr)
    refine ⟨hSelf, fun heq => ?_⟩
    let step := r / ((2 : CReal) * R)
    have hstepPos : (0 : CReal) < step := cReal_div_pos hr (by grind)
    let q : Pt3 := (p.1 + step * (p.1 - cx), p.2.1 + step * (p.2.1 - cy),
      p.2.2 + step * (p.2.2 - cz))
    have hstepR : step * R = r / (2 : CReal) := by
      dsimp only [step]
      have hcan := cReal_div_cancel_right (a := r) (show (2 : CReal) * R ≠ 0 by grind)
      have h2can := cReal_div_cancel_right (a := r) (show (2 : CReal) ≠ 0 by grind)
      grind
    have hsq : (r / (2 : CReal)) * (r / (2 : CReal)) < r * r := by
      have hlt : r / (2 : CReal) < r := by grind
      have h1 := CReal.mul_lt_mul_of_pos_right hlt (cReal_half_pos hr)
      have h2 := CReal.mul_lt_mul_of_pos_left hlt hr; grind
    have hqBall : Ball p r q := by
      unfold Ball
      have hd : distSq p q = (step * R) * (step * R) := by
        calc
          distSq p q = (step * step) * distSq (cx, cy, cz) p := by
            unfold distSq; dsimp only [q]; grind
          _ = (step * step) * (R * R) := by rw [heq]
          _ = (step * R) * (step * R) := by grind
      rw [hd, hstepR]; exact hsq
    have hqMem := hball q hqBall
    have hqDist : distSq (cx, cy, cz) q =
        ((1 : CReal) + step) * ((1 : CReal) + step) * (R * R) := by
      calc
        distSq (cx, cy, cz) q =
            ((1 : CReal) + step) * ((1 : CReal) + step) * distSq (cx, cy, cz) p := by
          unfold distSq; dsimp only [q]; grind
        _ = ((1 : CReal) + step) * ((1 : CReal) + step) * (R * R) := by rw [heq]
    rw [SphereSolidSet3, hqDist] at hqMem
    have h1s : (1 : CReal) < ((1 : CReal) + step) * ((1 : CReal) + step) := by
      have := CReal.sq_nonneg step; grind
    have hgt := CReal.mul_lt_mul_of_pos_right h1s (cReal_mul_pos hR hR)
    grind
  · intro hLt
    let d := cSqrt (distSq (cx, cy, cz) p)
    have hdnn := cSqrt_nonneg (distSq (cx, cy, cz) p)
    have hdSq : d * d = distSq (cx, cy, cz) p := cSqrt_mul_self (cReal_distSq_nonneg _ _)
    have hdLtR : d < R := (cReal_lt_of_sq_lt_sq hR (by rw [hdSq]; exact hLt)).2
    let r := R - d
    have hrPos : (0 : CReal) < r := by grind
    refine ⟨r, hrPos, fun q hqBall => ?_⟩
    let ux := p.1 - cx; let uy := p.2.1 - cy; let uz := p.2.2 - cz
    let vx := q.1 - p.1; let vy := q.2.1 - p.2.1; let vz := q.2.2 - p.2.2
    have hlag : (ux * vx + uy * vy + uz * vz) * (ux * vx + uy * vy + uz * vz) ≤
        (ux * ux + uy * uy + uz * uz) * (vx * vx + vy * vy + vz * vz) := by
      have h1 := CReal.sq_nonneg (ux * vy - uy * vx)
      have h2 := CReal.sq_nonneg (uy * vz - uz * vy)
      have h3 := CReal.sq_nonneg (uz * vx - ux * vz)
      grind
    have huEq : ux * ux + uy * uy + uz * uz = d * d := by
      rw [hdSq]; unfold distSq; dsimp only [ux, uy, uz]; grind
    have hvLt : vx * vx + vy * vy + vz * vz < r * r := by
      unfold Ball distSq at hqBall; dsimp only [vx, vy, vz]; grind
    have hdotSq : (ux * vx + uy * vy + uz * vz) * (ux * vx + uy * vy + uz * vz) ≤
        (d * r) * (d * r) := by
      rw [huEq] at hlag
      have h1 := CReal.mul_le_mul_of_nonneg_left hvLt.1 (CReal.sq_nonneg d)
      grind
    have hdot : ux * vx + uy * vy + uz * vz ≤ d * r :=
      (cReal_le_of_sq_le_sq (CReal.mul_nonneg hdnn hrPos.1) hdotSq).2
    have hexp : distSq (cx, cy, cz) q =
        (ux * ux + uy * uy + uz * uz) + (2 : CReal) * (ux * vx + uy * vy + uz * vz) +
        (vx * vx + vy * vy + vz * vz) := by
      unfold distSq; dsimp only [ux, uy, uz, vx, vy, vz]; grind
    unfold SphereSolidSet3; rw [hexp, huEq]
    have hsum : d + r = R := by dsimp only [r]; grind
    have hsqEq : (d + r) * (d + r) = R * R := by rw [hsum]
    grind

/-- **Sphere Regular-Closedness (`IsRegularClosed`).** -/
public theorem sphereSolidSet3_isRegularClosed {cx cy cz R : CReal} (hR : (0 : CReal) < R) :
    IsRegularClosed (SphereSolidSet3 cx cy cz R) := by
  intro p
  constructor
  · intro hp r hr
    let c : Pt3 := (cx, cy, cz)
    have hcOpen : SphereSolidOpen cx cy cz R c := by
      unfold SphereSolidOpen; rw [cReal_distSq_self]; exact cReal_mul_pos hR hR
    by_cases hpc : distSq p c = 0
    · have heq := cReal_distSq_eq_zero_iff.mp hpc
      exact ⟨c, by rw [heq]; exact cReal_ball_self hr,
        (sphereSolidSet3_interior_eq hR c).mpr hcOpen⟩
    · have hDpos : (0 : CReal) < distSq p c := ⟨cReal_distSq_nonneg p c, fun h => hpc h.symm⟩
      let D := distSq p c
      let t1 : CReal := (1 : CReal) / (2 : CReal)
      let t2 : CReal := (r * r) / ((2 : CReal) * D)
      have ht1 : (0 : CReal) < t1 := cReal_half_pos CReal.zero_lt_one
      have h2D : (0 : CReal) < (2 : CReal) * D := cReal_mul_pos (by grind) hDpos
      have ht2 : (0 : CReal) < t2 := cReal_div_pos (cReal_mul_pos hr hr) h2D
      obtain ⟨t, htPos, htle1, htle2⟩ := exists_min2_pos_cb ht1 ht2
      have htLt1 : t < 1 := by dsimp only [t1] at htle1; grind
      let q : Pt3 := ((1 - t) * p.1 + t * cx, (1 - t) * p.2.1 + t * cy, (1 - t) * p.2.2 + t * cz)
      have h1tPos : (0 : CReal) < 1 - t := by grind
      have hqOpen : SphereSolidOpen cx cy cz R q := by
        unfold SphereSolidOpen
        have hfac : distSq (cx, cy, cz) q = ((1 - t) * (1 - t)) * distSq (cx, cy, cz) p := by
          unfold distSq; dsimp only [q]; grind
        rw [hfac]
        have h1tSq : (1 - t) * (1 - t) < 1 := by
          have := cReal_sq_lt_sq_of_nonneg h1tPos.1 (by grind : 1 - t < 1); grind
        have h1 := CReal.mul_le_mul_of_nonneg_left hp (CReal.sq_nonneg (1 - t))
        have h2 := CReal.mul_lt_mul_of_pos_right h1tSq (cReal_mul_pos hR hR)
        grind
      have hqBall : Ball p r q := by
        unfold Ball
        have hdist : distSq p q = (t * t) * D := by
          dsimp only [D, q, c]; unfold distSq; simp only; grind
        rw [hdist]
        have htSqLe : t * t ≤ t := by
          have := CReal.mul_le_mul_of_nonneg_left htLt1.1 htPos.1; grind
        have h1 := CReal.mul_le_mul_of_nonneg_right (CReal.le_trans htSqLe htle2) hDpos.1
        have ht2D : t2 * D = (r * r) / (2 : CReal) := by
          dsimp only [t2]
          have hcan1 := cReal_div_cancel_right (a := r * r) h2D.2.symm
          have hcan2 := cReal_div_cancel_right (a := r * r) (show (2 : CReal) ≠ 0 by grind)
          have hmul : ((2 : CReal) * D) * ((r * r) / ((2 : CReal) * D) * D -
              (r * r) / (2 : CReal)) = 0 := by
            calc
              _ = ((r * r) / ((2 : CReal) * D) * ((2 : CReal) * D)) * D -
                    ((r * r) / (2 : CReal) * (2 : CReal)) * D := by grind
              _ = 0 := by rw [hcan1, hcan2]; grind
          rcases CReal.mul_eq_zero_iff.mp hmul with h0 | h0
          · exact absurd h0 h2D.2.symm
          · exact CReal.sub_eq_zero_iff.mp h0
        have hr2lt : (r * r) / (2 : CReal) < r * r := by
          have := cReal_mul_pos hr hr; grind
        rw [ht2D] at h1; grind
      exact ⟨q, hqBall, (sphereSolidSet3_interior_eq hR q).mpr hqOpen⟩
  · intro hp
    apply sphereSolidSet3_isClosed3 hR p
    intro r hr
    obtain ⟨q, hq, ⟨δ, hδ, hsub⟩⟩ := hp r hr
    exact ⟨q, hq, hsub q (cReal_ball_self hδ)⟩

/-- **Sphere Boundary Characterization (`Boundary (SphereSolidSet3) = SphereSolidBnd`).** -/
public theorem sphereSolidSet3_boundary_eq {cx cy cz R : CReal} (hR : (0 : CReal) < R) :
    SetEq3 (Boundary (SphereSolidSet3 cx cy cz R)) (SphereSolidBnd cx cy cz R) := by
  intro p
  constructor
  · rintro ⟨hclIn, hclOut⟩
    have hin : distSq (cx, cy, cz) p ≤ R * R := sphereSolidSet3_isClosed3 hR p hclIn
    apply Classical.byContradiction; intro hne
    obtain ⟨r, hr, hball⟩ := (sphereSolidSet3_interior_eq hR p).mpr ⟨hin, hne⟩
    obtain ⟨q, hq, hnq⟩ := hclOut r hr
    exact hnq (hball q hq)
  · intro hEq
    refine ⟨fun r hr => ⟨p, cReal_ball_self hr,
      by unfold SphereSolidSet3; rw [hEq]; exact CReal.le_refl _⟩,
      fun r hr => ?_⟩
    let step := r / ((2 : CReal) * R)
    have hstepPos : (0 : CReal) < step := cReal_div_pos hr (by grind)
    let q : Pt3 := (p.1 + step * (p.1 - cx), p.2.1 + step * (p.2.1 - cy),
      p.2.2 + step * (p.2.2 - cz))
    have hstepR : step * R = r / (2 : CReal) := by
      dsimp only [step]
      have hcan := cReal_div_cancel_right (a := r) (show (2 : CReal) * R ≠ 0 by grind)
      have h2can := cReal_div_cancel_right (a := r) (show (2 : CReal) ≠ 0 by grind)
      grind
    have hsq : (r / (2 : CReal)) * (r / (2 : CReal)) < r * r := by
      have hlt : r / (2 : CReal) < r := by grind
      have h1 := CReal.mul_lt_mul_of_pos_right hlt (cReal_half_pos hr)
      have h2 := CReal.mul_lt_mul_of_pos_left hlt hr; grind
    refine ⟨q, ?_, fun hqMem => ?_⟩
    · unfold Ball
      have hd : distSq p q = (step * R) * (step * R) := by
        calc
          distSq p q = (step * step) * distSq (cx, cy, cz) p := by
            unfold distSq; dsimp only [q]; grind
          _ = (step * step) * (R * R) := by rw [hEq]
          _ = (step * R) * (step * R) := by grind
      rw [hd, hstepR]; exact hsq
    · have hqDist : distSq (cx, cy, cz) q =
          ((1 : CReal) + step) * ((1 : CReal) + step) * (R * R) := by
        calc
          distSq (cx, cy, cz) q =
              ((1 : CReal) + step) * ((1 : CReal) + step) * distSq (cx, cy, cz) p := by
            unfold distSq; dsimp only [q]; grind
          _ = ((1 : CReal) + step) * ((1 : CReal) + step) * (R * R) := by rw [hEq]
      rw [SphereSolidSet3, hqDist] at hqMem
      have h1s : (1 : CReal) < ((1 : CReal) + step) * ((1 : CReal) + step) := by
        have := CReal.sq_nonneg step; grind
      have hgt := CReal.mul_lt_mul_of_pos_right h1s (cReal_mul_pos hR hR)
      grind

/-- **Exact Sphere 8-Octant Boundary Equivalence
(`GeomBoundary sphereBRepRef = Boundary SphereSolidSet3`).** -/
public theorem sphereBRepRef_geomBoundary_eq {cx cy cz R : CReal} (hR : (0 : CReal) < R) :
    SetEq3 (GeomBoundary (sphereBRepRef cx cy cz R)) (Boundary (SphereSolidSet3 cx cy cz R)) := by
  apply setEq3_trans _ (setEq3_symm (sphereSolidSet3_boundary_eq hR))
  intro p
  simp only [GeomBoundary, sphereBRepRef, sphereSheet, sphereFaces, exists_eq_left,
    List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp]
  unfold SphereSolidBnd
  constructor
  · rintro (⟨u, v, _, _, _, _, _, hev⟩ | ⟨u, v, _, _, _, _, _, hev⟩ |
            ⟨u, v, _, _, _, _, _, hev⟩ | ⟨u, v, _, _, _, _, _, hev⟩ |
            ⟨u, v, _, _, _, _, _, hev⟩ | ⟨u, v, _, _, _, _, _, hev⟩ |
            ⟨u, v, _, _, _, _, _, hev⟩ | ⟨u, v, _, _, _, _, _, hev⟩)
    · dsimp only [sphereOctantFace] at hev; rw [← hev]
      exact sphereOctantPatch_on_sphere (Or.inl rfl) (Or.inl rfl) (Or.inl rfl) u v
    · dsimp only [sphereOctantFace] at hev; rw [← hev]
      exact sphereOctantPatch_on_sphere (Or.inr rfl) (Or.inl rfl) (Or.inl rfl) u v
    · dsimp only [sphereOctantFace] at hev; rw [← hev]
      exact sphereOctantPatch_on_sphere (Or.inr rfl) (Or.inr rfl) (Or.inl rfl) u v
    · dsimp only [sphereOctantFace] at hev; rw [← hev]
      exact sphereOctantPatch_on_sphere (Or.inl rfl) (Or.inr rfl) (Or.inl rfl) u v
    · dsimp only [sphereOctantFace] at hev; rw [← hev]
      exact sphereOctantPatch_on_sphere (Or.inl rfl) (Or.inl rfl) (Or.inr rfl) u v
    · dsimp only [sphereOctantFace] at hev; rw [← hev]
      exact sphereOctantPatch_on_sphere (Or.inr rfl) (Or.inl rfl) (Or.inr rfl) u v
    · dsimp only [sphereOctantFace] at hev; rw [← hev]
      exact sphereOctantPatch_on_sphere (Or.inr rfl) (Or.inr rfl) (Or.inr rfl) u v
    · dsimp only [sphereOctantFace] at hev; rw [← hev]
      exact sphereOctantPatch_on_sphere (Or.inl rfl) (Or.inr rfl) (Or.inr rfl) u v
  · intro hDist
    let dx := p.1 - cx; let dy := p.2.1 - cy; let dz := p.2.2 - cz
    have hsum : dx * dx + dy * dy + dz * dz = R * R := by
      unfold distSq at hDist; dsimp only [dx, dy, dz]; grind
    let ρ := cSqrt (dx * dx + dy * dy)
    have hρnn : (0 : CReal) ≤ ρ := cSqrt_nonneg _
    have hρSq : ρ * ρ = dx * dx + dy * dy :=
      cSqrt_mul_self (CReal.add_nonneg (CReal.sq_nonneg dx) (CReal.sq_nonneg dy))
    have hρz : ρ * ρ + dz * dz = R * R := by rw [hρSq]; exact hsum
    -- Helper: given signs (sx, sy, sz) matching (dx, dy, dz), witness (u, v) ∈ [0, 1]²
    have hitOctant : ∀ (sx sy sz : CReal),
        (0 : CReal) ≤ sx * dx → (0 : CReal) ≤ sy * dy → (0 : CReal) ≤ sz * dz →
        (sx * sx = 1) → (sy * sy = 1) → (sz * sz = 1) →
        (sphereOctantFace cx cy cz R sx sy sz).PointSet p := by
      intro sx sy sz hxd hyd hzd hsx2 hsy2 hsz2
      obtain ⟨v, hv0, hv1, hcv, hsv⟩ :=
        stereo_first_quadrant_surj hR hρnn hzd (by
          have : (sz * dz) * (sz * dz) = (sz * sz) * (dz * dz) := by grind
          rw [this, hsz2]; grind)
      by_cases hρ0 : ρ = 0
      · have hdx0 : dx = 0 := by
          have h0 : dx * dx + dy * dy = 0 := by rw [← hρSq, hρ0, CReal.zero_mul]
          have hsq := CReal.sq_nonneg dx; have hsq2 := CReal.sq_nonneg dy
          have hx0 : dx * dx = 0 := by grind
          rcases CReal.mul_eq_zero_iff.mp hx0 with h | h <;> exact h
        have hdy0 : dy = 0 := by
          have h0 : dx * dx + dy * dy = 0 := by rw [← hρSq, hρ0, CReal.zero_mul]
          rw [hdx0] at h0
          have hy0 : dy * dy = 0 := by grind
          rcases CReal.mul_eq_zero_iff.mp hy0 with h | h <;> exact h
        have hcv0 : stereoCos v = 0 := by
          rw [hρ0] at hcv
          rcases CReal.mul_eq_zero_iff.mp hcv with h0 | h0
          · exact absurd h0 hR.2.symm
          · exact h0
        refine ⟨0, v, CReal.le_refl _, CReal.zero_lt_one.1, hv0, hv1, trivial, ?_⟩
        dsimp only [sphereOctantFace]; rw [sphereOctantPatch_eval, hcv0]
        refine Prod.ext ?_ (Prod.ext ?_ ?_)
        · dsimp only [dx] at hdx0; grind
        · dsimp only [dy] at hdy0; grind
        · have hzEq : sz * (R * stereoSin v) = dz := by
            rw [hsv]; calc sz * (sz * dz) = (sz * sz) * dz := by grind
              _ = dz := by rw [hsz2]; grind
          dsimp only [dz] at hzEq; grind
      · have hρPos : (0 : CReal) < ρ := ⟨hρnn, fun h => hρ0 h.symm⟩
        obtain ⟨u, hu0, hu1, hcu, hsu⟩ :=
          stereo_first_quadrant_surj hρPos hxd hyd (by
            have h1 : (sx * dx) * (sx * dx) = (sx * sx) * (dx * dx) := by grind
            have h2 : (sy * dy) * (sy * dy) = (sy * sy) * (dy * dy) := by grind
            rw [h1, h2, hsx2, hsy2]; grind)
        refine ⟨u, v, hu0, hu1, hv0, hv1, trivial, ?_⟩
        dsimp only [sphereOctantFace]; rw [sphereOctantPatch_eval]
        have hxEq : sx * R * stereoCos u * stereoCos v = dx := by
          calc
            sx * R * stereoCos u * stereoCos v = sx * ((R * stereoCos v) * stereoCos u) := by grind
            _ = sx * (ρ * stereoCos u) := by rw [hcv]
            _ = sx * (sx * dx) := by rw [hcu]
            _ = (sx * sx) * dx := by grind
            _ = dx := by rw [hsx2]; grind
        have hyEq : sy * R * stereoSin u * stereoCos v = dy := by
          calc
            sy * R * stereoSin u * stereoCos v = sy * ((R * stereoCos v) * stereoSin u) := by grind
            _ = sy * (ρ * stereoSin u) := by rw [hcv]
            _ = sy * (sy * dy) := by rw [hsu]
            _ = (sy * sy) * dy := by grind
            _ = dy := by rw [hsy2]; grind
        have hzEq : sz * R * stereoSin v = dz := by
          calc
            sz * R * stereoSin v = sz * (R * stereoSin v) := by grind
            _ = sz * (sz * dz) := by rw [hsv]
            _ = (sz * sz) * dz := by grind
            _ = dz := by rw [hsz2]; grind
        dsimp only [dx, dy, dz] at hxEq hyEq hzEq
        exact Prod.ext (by grind) (Prod.ext (by grind) (by grind))
    rcases CReal.le_total 0 dz with hzP | hzN <;>
      rcases CReal.le_total 0 dx with hxP | hxN <;>
      rcases CReal.le_total 0 dy with hyP | hyN
    · exact Or.inl
        (hitOctant 1 1 1 (by grind) (by grind) (by grind) (by grind) (by grind) (by grind))
    · exact Or.inr (Or.inr (Or.inr (Or.inl
        (hitOctant 1 (-1) 1 (by grind) (by grind) (by grind) (by grind) (by grind) (by grind)))))
    · exact Or.inr (Or.inl
        (hitOctant (-1) 1 1 (by grind) (by grind) (by grind) (by grind) (by grind) (by grind)))
    · exact Or.inr (Or.inr (Or.inl
        (hitOctant (-1) (-1) 1 (by grind) (by grind) (by grind)
          (by grind) (by grind) (by grind))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
        (hitOctant 1 1 (-1) (by grind) (by grind) (by grind)
          (by grind) (by grind) (by grind))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        (hitOctant 1 (-1) (-1) (by grind) (by grind) (by grind)
          (by grind) (by grind) (by grind))))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
        (hitOctant (-1) 1 (-1) (by grind) (by grind) (by grind)
          (by grind) (by grind) (by grind)))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
        (hitOctant (-1) (-1) (-1) (by grind) (by grind) (by grind)
          (by grind) (by grind) (by grind))))))))

/-- **Exact Sphere Control-Net AABB Enclosure (`CtrlInBox`):** all 8 octant `(2, 2)` patches have
strictly positive weights `{1, 2, 4}` and control nets inside `sphereBox3Rat cx cy cz R`! -/
public theorem sphereBRepRef_ctrlInBox {cx cy cz R : Rat} (hR : 0 < R) :
    let b := sphereBox3Rat cx cy cz R
    ∀ s ∈ (sphereBRepRef (CReal.ofRat cx) (CReal.ofRat cy) (CReal.ofRat cz)
        (CReal.ofRat R)).sheets,
      ∀ f ∈ s.faces, f.patch.PosWeights ∧ f.patch.CtrlInBox b := by
  intro b s hs f hf
  simp only [sphereBRepRef, List.mem_singleton] at hs; subst hs
  have hRR : (0 : CReal) < CReal.ofRat R := (CReal.ofRat_lt_iff 0 R).mpr hR
  have hxmin : CReal.ofRat b.xmin = CReal.ofRat cx - CReal.ofRat R := CReal.ofRat_sub cx R
  have hxmax : CReal.ofRat b.xmax = CReal.ofRat cx + CReal.ofRat R := CReal.ofRat_add cx R
  have hymin : CReal.ofRat b.ymin = CReal.ofRat cy - CReal.ofRat R := CReal.ofRat_sub cy R
  have hymax : CReal.ofRat b.ymax = CReal.ofRat cy + CReal.ofRat R := CReal.ofRat_add cy R
  have hzmin : CReal.ofRat b.zmin = CReal.ofRat cz - CReal.ofRat R := CReal.ofRat_sub cz R
  have hzmax : CReal.ofRat b.zmax = CReal.ofRat cz + CReal.ofRat R := CReal.ofRat_add cz R
  have hWpos : ∀ k : Nat, (0 : CReal) < stereoW k := fun k => by
    rcases k with _ | k'
    · exact CReal.zero_lt_one
    · rcases k' with _ | _
      · exact CReal.zero_lt_one
      · change (0 : CReal) < (2 : CReal); grind
  have hCx01 : ∀ k : Nat, stereoCx k = 0 ∨ stereoCx k = 1 := fun k => by
    rcases k with _ | k'
    · exact Or.inr rfl
    · rcases k' with _ | _
      · exact Or.inr rfl
      · exact Or.inl rfl
  have hSy01 : ∀ k : Nat, stereoSy k = 0 ∨ stereoSy k = 1 := fun k => by
    rcases k with _ | k'
    · exact Or.inl rfl
    · rcases k' with _ | _
      · exact Or.inr rfl
      · exact Or.inr rfl
  have hSignBound : ∀ (s a b : CReal), (s = 1 ∨ s = -1) →
      (a = 0 ∨ a = 1) → (b = 0 ∨ b = 1) →
      -(CReal.ofRat R) ≤ s * CReal.ofRat R * a * b ∧ s * CReal.ofRat R * a * b ≤ CReal.ofRat R := by
    intro s a b hs ha hb
    have hab : a * b = 0 ∨ a * b = 1 := by
      rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> grind
    rcases hs with rfl | rfl <;> rcases hab with h0 | h1
    · have : (1 : CReal) * CReal.ofRat R * a * b = 0 := by
        calc _ = CReal.ofRat R * (a * b) := by grind
          _ = 0 := by rw [h0]; grind
      rw [this]; grind
    · have : (1 : CReal) * CReal.ofRat R * a * b = CReal.ofRat R := by
        calc _ = CReal.ofRat R * (a * b) := by grind
          _ = CReal.ofRat R := by rw [h1]; grind
      rw [this]; grind
    · have : (-1 : CReal) * CReal.ofRat R * a * b = 0 := by
        calc _ = -(CReal.ofRat R * (a * b)) := by grind
          _ = 0 := by rw [h0]; grind
      rw [this]; grind
    · have : (-1 : CReal) * CReal.ofRat R * a * b = -(CReal.ofRat R) := by
        calc _ = -(CReal.ofRat R * (a * b)) := by grind
          _ = -(CReal.ofRat R) := by rw [h1]; grind
      rw [this]; grind
  have hOct : ∀ (sx sy sz : CReal), (sx = 1 ∨ sx = -1) → (sy = 1 ∨ sy = -1) → (sz = 1 ∨ sz = -1) →
      (sphereOctantFace (CReal.ofRat cx) (CReal.ofRat cy) (CReal.ofRat cz) (CReal.ofRat R)
        sx sy sz).patch.PosWeights ∧
      (sphereOctantFace (CReal.ofRat cx) (CReal.ofRat cy) (CReal.ofRat cz) (CReal.ofRat R)
        sx sy sz).patch.CtrlInBox b := by
    intro sx sy sz hsx hsy hsz
    refine ⟨fun i j _ _ => cReal_mul_pos (hWpos i) (hWpos j), fun i j _ _ => ?_⟩
    simp only [sphereOctantFace, sphereOctantPatch, InBox3,
      hxmin, hxmax, hymin, hymax, hzmin, hzmax]
    have hxB := hSignBound sx (stereoCx i) (stereoCx j) hsx (hCx01 i) (hCx01 j)
    have hyB := hSignBound sy (stereoSy i) (stereoCx j) hsy (hSy01 i) (hCx01 j)
    have hzB := hSignBound sz (stereoSy j) 1 hsz (hSy01 j) (Or.inr rfl)
    exact ⟨by grind, by grind, by grind, by grind, by grind, by grind⟩
  simp only [sphereSheet, sphereFaces, List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact hOct 1 1 1 (Or.inl rfl) (Or.inl rfl) (Or.inl rfl)
  · exact hOct (-1) 1 1 (Or.inr rfl) (Or.inl rfl) (Or.inl rfl)
  · exact hOct (-1) (-1) 1 (Or.inr rfl) (Or.inr rfl) (Or.inl rfl)
  · exact hOct 1 (-1) 1 (Or.inl rfl) (Or.inr rfl) (Or.inl rfl)
  · exact hOct 1 1 (-1) (Or.inl rfl) (Or.inl rfl) (Or.inr rfl)
  · exact hOct (-1) 1 (-1) (Or.inr rfl) (Or.inl rfl) (Or.inr rfl)
  · exact hOct (-1) (-1) (-1) (Or.inr rfl) (Or.inr rfl) (Or.inr rfl)
  · exact hOct 1 (-1) (-1) (Or.inl rfl) (Or.inr rfl) (Or.inr rfl)

/-- **Exact Sphere Point-Set AABB Enclosure.** -/
public theorem sphereSolidSet3_sub_box {cx cy cz R : Rat} (hR : 0 < R) :
    ∀ p : Pt3,
      SphereSolidSet3 (CReal.ofRat cx) (CReal.ofRat cy) (CReal.ofRat cz) (CReal.ofRat R) p →
      InBox3 p (sphereBox3Rat cx cy cz R) := by
  intro p hp
  have hRR : (0 : CReal) < CReal.ofRat R := (CReal.ofRat_lt_iff 0 R).mpr hR
  unfold SphereSolidSet3 distSq at hp
  have hdx := cReal_le_of_sq_le_sq hRR.1
    (show (CReal.ofRat cx - p.1) * (CReal.ofRat cx - p.1) ≤ CReal.ofRat R * CReal.ofRat R by
      have := CReal.sq_nonneg (CReal.ofRat cy - p.2.1)
      have := CReal.sq_nonneg (CReal.ofRat cz - p.2.2); grind)
  have hdy := cReal_le_of_sq_le_sq hRR.1
    (show (CReal.ofRat cy - p.2.1) * (CReal.ofRat cy - p.2.1) ≤ CReal.ofRat R * CReal.ofRat R by
      have := CReal.sq_nonneg (CReal.ofRat cx - p.1)
      have := CReal.sq_nonneg (CReal.ofRat cz - p.2.2); grind)
  have hdz := cReal_le_of_sq_le_sq hRR.1
    (show (CReal.ofRat cz - p.2.2) * (CReal.ofRat cz - p.2.2) ≤ CReal.ofRat R * CReal.ofRat R by
      have := CReal.sq_nonneg (CReal.ofRat cx - p.1)
      have := CReal.sq_nonneg (CReal.ofRat cy - p.2.1); grind)
  unfold InBox3 sphereBox3Rat
  rw [CReal.ofRat_sub, CReal.ofRat_add, CReal.ofRat_sub, CReal.ofRat_add,
      CReal.ofRat_sub, CReal.ofRat_add]
  exact ⟨by grind, by grind, by grind, by grind, by grind, by grind⟩

/-- 15-node multi-level binary AABB `BvhTree` covering all 8 stereographic octant faces. -/
@[expose] public noncomputable def sphereFaceBvhTree
    (cx cy cz R : CReal) (k : IvBox3Keys) : BvhTree :=
  match sphereFaces cx cy cz R with
  | f0 :: rest => bvhTreeOfFaceBoxes 0 (f0, k) (rest.map fun f => (f, k))
  | [] => .leaf k 0 (fun _ => False)

/-- **Sphere 15-Node `BvhTree.LeafSound` & `hRootEnc` Discharge via `bezier_convex_hull_sound`!** -/
public theorem sphereFaceBvhTree_sound {cx cy cz R : Rat} {k : IvBox3Keys}
    (hR : 0 < R) (hk : k.Wf)
    (hEncBox : k.toBox3Rat.xmin ≤ cx - R ∧ cx + R ≤ k.toBox3Rat.xmax ∧
               k.toBox3Rat.ymin ≤ cy - R ∧ cy + R ≤ k.toBox3Rat.ymax ∧
               k.toBox3Rat.zmin ≤ cz - R ∧ cz + R ≤ k.toBox3Rat.zmax) :
    let t := sphereFaceBvhTree (CReal.ofRat cx) (CReal.ofRat cy) (CReal.ofRat cz) (CReal.ofRat R) k
    t.LeafSound ∧ t.bbox = k ∧
    ∀ (ha : 0 < t.flatten.length) (p : Pt3),
      GeomBoundary (sphereBRepRef (CReal.ofRat cx) (CReal.ofRat cy) (CReal.ofRat cz)
        (CReal.ofRat R)) p →
      (t.flatten[0]'ha).pointSet p := by
  have hCtrlAll := sphereBRepRef_ctrlInBox (cx := cx) (cy := cy) (cz := cz) hR
    (sphereSheet (CReal.ofRat cx) (CReal.ofRat cy) (CReal.ofRat cz) (CReal.ofRat R))
    (by simp [sphereBRepRef])
  have hBoxLift : ∀ p : Pt3, InBox3 p (sphereBox3Rat cx cy cz R) → InBox3 p k.toBox3Rat := by
    intro p hp
    unfold InBox3 sphereBox3Rat at hp
    unfold InBox3
    exact ⟨CReal.le_trans ((CReal.ofRat_le_iff _ _).mpr hEncBox.1) hp.1,
           CReal.le_trans hp.2.1 ((CReal.ofRat_le_iff _ _).mpr hEncBox.2.1),
           CReal.le_trans ((CReal.ofRat_le_iff _ _).mpr hEncBox.2.2.1) hp.2.2.1,
           CReal.le_trans hp.2.2.2.1 ((CReal.ofRat_le_iff _ _).mpr hEncBox.2.2.2.1),
           CReal.le_trans ((CReal.ofRat_le_iff _ _).mpr hEncBox.2.2.2.2.1) hp.2.2.2.2.1,
           CReal.le_trans hp.2.2.2.2.2 ((CReal.ofRat_le_iff _ _).mpr hEncBox.2.2.2.2.2)⟩
  have hu : IvBox3Keys.union k k = k := by unfold IvBox3Keys.union; simp
  refine ⟨?_, ?_, ?_⟩
  · unfold sphereFaceBvhTree sphereFaces
    apply bvhTreeOfFaceBoxes_leafSound
    intro fb hfb
    simp only [List.mem_cons, List.mem_map] at hfb
    rcases hfb with rfl | ⟨f, hf, rfl⟩
    · have ⟨hP, hC⟩ := hCtrlAll (sphereOctantFace (CReal.ofRat cx) (CReal.ofRat cy)
          (CReal.ofRat cz) (CReal.ofRat R) 1 1 1) (by simp [sphereSheet, sphereFaces])
      exact ⟨hk, hP, fun i j hi hj => hBoxLift _ (hC i j hi hj)⟩
    · have ⟨hP, hC⟩ := hCtrlAll f (by
        simp only [sphereSheet, sphereFaces, List.mem_cons]
        exact Or.inr (by simpa only [List.mem_cons, List.not_mem_nil, or_false] using hf))
      exact ⟨hk, hP, fun i j hi hj => hBoxLift _ (hC i j hi hj)⟩
  · unfold sphereFaceBvhTree sphereFaces
    dsimp only [bvhTreeOfFaceBoxes, List.map, BvhTree.bbox]
    simp only [hu]
  · unfold sphereFaceBvhTree
    have hUnfold : ∃ f0 rest, sphereFaces (CReal.ofRat cx) (CReal.ofRat cy) (CReal.ofRat cz)
        (CReal.ofRat R) = f0 :: rest := by unfold sphereFaces; exact ⟨_, _, rfl⟩
    rcases hUnfold with ⟨f0, rest, hEq⟩
    rw [hEq]
    apply bvhTree_rootEnc_of_faces
    intro s hs f hf
    simp only [sphereBRepRef, List.mem_singleton] at hs; subst hs
    simp only [sphereSheet, hEq, List.mem_cons] at hf
    refine ⟨k, ?_⟩
    rcases hf with rfl | hrest
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (List.mem_map.mpr ⟨f, hrest, rfl⟩)

/-- **Exact Quadratic Ray-Sphere Crossing Parity (`<= std3`):**
1. Inside (`distSq c p < R²`): ANY nonzero ray direction `d ≠ 0` hits `∂Sphere` at a **UNIQUE**
   positive transverse parameter `t0 > 0` (odd parity = `1`).
2. Outside (`distSq c p > R²`): the outward radial ray `d = p - c` has **0** hits (parity `0`).
3. Outside secant `+X` chord (`p.1 < cx ∧ (p.2.1 - cy)² + (p.2.2 - cz)² < R²`): **2** distinct
   positive transverse hits `0 < t1 < t2` (even parity = `2 % 2 = 0`). -/
public theorem sphere_ray_crossing_parity {cx cy cz R : CReal} (hR : (0 : CReal) < R) (p : Pt3) :
    (SphereSolidOpen cx cy cz R p → ∀ d : Pt3, d ≠ (0, 0, 0) →
      ∃ t0 : CReal, (0 : CReal) < t0 ∧
        SphereSolidBnd cx cy cz R (p.1 + t0 * d.1, p.2.1 + t0 * d.2.1, p.2.2 + t0 * d.2.2) ∧
        ∀ t : CReal, (0 : CReal) < t →
          SphereSolidBnd cx cy cz R (p.1 + t * d.1, p.2.1 + t * d.2.1, p.2.2 + t * d.2.2) →
          t = t0) ∧
    (¬ SphereSolidSet3 cx cy cz R p →
      ∃ d : Pt3, d ≠ (0, 0, 0) ∧
        ∀ t : CReal, (0 : CReal) ≤ t →
          ¬ SphereSolidSet3 cx cy cz R (p.1 + t * d.1, p.2.1 + t * d.2.1, p.2.2 + t * d.2.2)) ∧
    (¬ SphereSolidSet3 cx cy cz R p →
      p.1 < cx → (p.2.1 - cy) * (p.2.1 - cy) + (p.2.2 - cz) * (p.2.2 - cz) < R * R →
      ∃ t1 t2 : CReal, (0 : CReal) < t1 ∧ t1 < t2 ∧
        ∀ t : CReal, ((0 : CReal) < t ∧ SphereSolidBnd cx cy cz R (p.1 + t, p.2.1, p.2.2)) ↔
          t = t1 ∨ t = t2) := by
  refine ⟨?_, ?_, ?_⟩
  · intro hOpen d hdNe
    let A := d.1 * d.1 + d.2.1 * d.2.1 + d.2.2 * d.2.2
    let B := (p.1 - cx) * d.1 + (p.2.1 - cy) * d.2.1 + (p.2.2 - cz) * d.2.2
    let C := distSq (cx, cy, cz) p - R * R
    have hApos : (0 : CReal) < A := by
      have hnn : (0 : CReal) ≤ A :=
        CReal.add_nonneg (CReal.add_nonneg (CReal.sq_nonneg _) (CReal.sq_nonneg _))
          (CReal.sq_nonneg _)
      refine ⟨hnn, fun h0 => hdNe ?_⟩
      have h1 : d.1 * d.1 = 0 := by
        have := CReal.sq_nonneg d.1; have := CReal.sq_nonneg d.2.1
        have := CReal.sq_nonneg d.2.2; grind
      have h2 : d.2.1 * d.2.1 = 0 := by
        have := CReal.sq_nonneg d.1; have := CReal.sq_nonneg d.2.1
        have := CReal.sq_nonneg d.2.2; grind
      have h3 : d.2.2 * d.2.2 = 0 := by
        have := CReal.sq_nonneg d.1; have := CReal.sq_nonneg d.2.1
        have := CReal.sq_nonneg d.2.2; grind
      have hx : d.1 = 0 := (CReal.mul_eq_zero_iff.mp h1).elim id id
      have hy : d.2.1 = 0 := (CReal.mul_eq_zero_iff.mp h2).elim id id
      have hz : d.2.2 = 0 := (CReal.mul_eq_zero_iff.mp h3).elim id id
      exact Prod.ext hx (Prod.ext hy hz)
    have hCneg : C < 0 := by dsimp only [C]; unfold SphereSolidOpen at hOpen; grind
    obtain ⟨t0, ht0Pos, hRoot, _, hUniq⟩ :=
      quadRay_inside_unique_hit (A := A) (B := B) (C := C) hApos hCneg
    have hPolyEq : ∀ t : CReal,
        distSq (cx, cy, cz) (p.1 + t * d.1, p.2.1 + t * d.2.1, p.2.2 + t * d.2.2) - R * R =
          A * t * t + (2 : CReal) * B * t + C := fun t => by
      dsimp only [A, B, C]; unfold distSq; grind
    refine ⟨t0, ht0Pos, ?_, fun t htPos hBnd => hUniq t htPos ?_⟩
    · unfold SphereSolidBnd
      rw [← hPolyEq t0] at hRoot
      exact CReal.sub_eq_zero_iff.mp hRoot
    · unfold SphereSolidBnd at hBnd
      rw [← hPolyEq t, hBnd, CReal.sub_self]
  · intro hOut
    have hGt : R * R < distSq (cx, cy, cz) p := by unfold SphereSolidSet3 at hOut; grind
    have hR2Pos := cReal_mul_pos hR hR
    refine ⟨(p.1 - cx, p.2.1 - cy, p.2.2 - cz), fun h => ?_, fun t ht hMem => ?_⟩
    · have hx : cx - p.1 = 0 := by have := congrArg Prod.fst h; grind
      have hy : cy - p.2.1 = 0 := by have := congrArg (fun q : Pt3 => q.2.1) h; grind
      have hz : cz - p.2.2 = 0 := by have := congrArg (fun q : Pt3 => q.2.2) h; grind
      unfold distSq at hGt; dsimp only at hGt; rw [hx, hy, hz] at hGt; grind
    · unfold SphereSolidSet3 at hMem
      have hfac : distSq (cx, cy, cz) (p.1 + t * (p.1 - cx), p.2.1 + t * (p.2.1 - cy),
          p.2.2 + t * (p.2.2 - cz)) = (1 + t) * (1 + t) * distSq (cx, cy, cz) p := by
        unfold distSq; grind
      rw [hfac] at hMem
      have h1t : (1 : CReal) ≤ (1 + t) * (1 + t) := by have := CReal.sq_nonneg t; grind
      have hmul := CReal.mul_le_mul_of_nonneg_right h1t (cReal_distSq_nonneg (cx, cy, cz) p)
      grind
  · intro hOut hxLt hyzLt
    have hCpos : (0 : CReal) < distSq (cx, cy, cz) p - R * R := by
      unfold SphereSolidSet3 at hOut; grind
    have hDisc : (0 : CReal) <
        (p.1 - cx) * (p.1 - cx) - (1 : CReal) * (distSq (cx, cy, cz) p - R * R) := by
      unfold distSq; grind
    obtain ⟨t1, t2, ht1, ht12, hIff, _, _⟩ :=
      quadRay_outside_two_hits (A := 1) (B := p.1 - cx) (C := distSq (cx, cy, cz) p - R * R)
        CReal.zero_lt_one hCpos (by grind) hDisc
    refine ⟨t1, t2, ht1, ht12, fun t => ?_⟩
    rw [← hIff t]
    have hEq : distSq (cx, cy, cz) (p.1 + t, p.2.1, p.2.2) - R * R =
        (1 : CReal) * t * t + (2 : CReal) * (p.1 - cx) * t + (distSq (cx, cy, cz) p - R * R) := by
      unfold distSq; grind
    unfold SphereSolidBnd
    constructor <;> (rintro ⟨htPos, h⟩; exact ⟨htPos, by grind⟩)

/-- **Flagship Sphere Corollary 1 (Disjoint Spheres — 0 Open Witness Bridges):**
For ANY two AABB-separated spheres enclosed by non-overlapping finite `IvBox3Keys` and ANY `op`,
discharges 15-node `BvhTree`, `hBvhModels`, `RaySamplesCoverSolids`, polar `WatertightSheets`,
`GeomBoundary = Boundary`, and `MasterSoundness.brep_disjoint_boolean_cert_sound_set3`! -/
public theorem sphere_disjoint_master_sound_set3 (op : BoolOp)
    {cxA cyA czA RA cxB cyB czB RB : Rat} {kA kB : IvBox3Keys}
    (hRA : 0 < RA) (hRB : 0 < RB) (hkA : kA.Wf) (hkB : kB.Wf)
    (hEncA : kA.toBox3Rat.xmin ≤ cxA - RA ∧ cxA + RA ≤ kA.toBox3Rat.xmax ∧
             kA.toBox3Rat.ymin ≤ cyA - RA ∧ cyA + RA ≤ kA.toBox3Rat.ymax ∧
             kA.toBox3Rat.zmin ≤ czA - RA ∧ czA + RA ≤ kA.toBox3Rat.zmax)
    (hEncB : kB.toBox3Rat.xmin ≤ cxB - RB ∧ cxB + RB ≤ kB.toBox3Rat.xmax ∧
             kB.toBox3Rat.ymin ≤ cyB - RB ∧ cyB + RB ≤ kB.toBox3Rat.ymax ∧
             kB.toBox3Rat.zmin ≤ czB - RB ∧ czB + RB ≤ kB.toBox3Rat.zmax)
    (hNoOv : IvBox3Keys.overlaps kA kB = false) :
    let SA := SphereSolidSet3 (CReal.ofRat cxA) (CReal.ofRat cyA) (CReal.ofRat czA) (CReal.ofRat RA)
    let SB := SphereSolidSet3 (CReal.ofRat cxB) (CReal.ofRat cyB) (CReal.ofRat czB) (CReal.ofRat RB)
    let BA := sphereBRepRef (CReal.ofRat cxA) (CReal.ofRat cyA) (CReal.ofRat czA) (CReal.ofRat RA)
    let BB := sphereBRepRef (CReal.ofRat cxB) (CReal.ofRat cyB) (CReal.ofRat czB) (CReal.ofRat RB)
    let SC : Set3 := match op with
      | .union => fun p => SA p ∨ SB p | .inter => fun _ => False | .diff => SA
    let BC : BRepRef := match op with
      | .union => { geomVerts := BA.geomVerts ++ BB.geomVerts, sheets := BA.sheets ++ BB.sheets }
      | .inter => { geomVerts := [], sheets := [] }
      | .diff  => BA
    let nodesA :=
      (sphereFaceBvhTree (CReal.ofRat cxA) (CReal.ofRat cyA) (CReal.ofRat czA)
        (CReal.ofRat RA) kA).flatten
    let nodesB :=
      (sphereFaceBvhTree (CReal.ofRat cxB) (CReal.ofRat cyB) (CReal.ofRat czB)
        (CReal.ofRat RB) kB).flatten
    BvhTreeCoverWf nodesA ∧ BvhTreeCoverWf nodesB ∧
    BvhNodesBoxSound nodesA ∧ BvhNodesBoxSound nodesB ∧
    BvhLeafDisjCert nodesA nodesB [mkRootLeafDisjointItem] ∧
    WatertightSheets BC ∧
    SetDisjoint3 (GeomBoundary BA) (GeomBoundary BB) ∧
    SetEq3 SC (RegOp op SA SB) := by
  intro SA SB BA BB SC BC nodesA nodesB
  have hRA_R : (0 : CReal) < CReal.ofRat RA := (CReal.ofRat_lt_iff 0 RA).mpr hRA
  have hRB_R : (0 : CReal) < CReal.ofRat RB := (CReal.ofRat_lt_iff 0 RB).mpr hRB
  have hRegA := sphereSolidSet3_isRegularClosed
    (cx := CReal.ofRat cxA) (cy := CReal.ofRat cyA) (cz := CReal.ofRat czA) hRA_R
  have hRegB := sphereSolidSet3_isRegularClosed
    (cx := CReal.ofRat cxB) (cy := CReal.ofRat cyB) (cz := CReal.ofRat czB) hRB_R
  have hRegC : IsRegularClosed SC := by
    cases op
    · exact isRegularClosed_union hRegA hRegB
    · exact isRegularClosed_empty
    · exact hRegA
  have hTopoC : WatertightSheets BC := by
    cases op
    · intro s hs; simp only [BC, List.mem_append] at hs
      rcases hs with h1 | h2
      · exact sphereBRepRef_watertight _ _ _ _ s h1
      · exact sphereBRepRef_watertight _ _ _ _ s h2
    · intro s hs; simp [BC] at hs
    · exact sphereBRepRef_watertight _ _ _ _
  have ⟨hLA, hBboxA, hRootEncA⟩ := sphereFaceBvhTree_sound hRA hkA hEncA
  have ⟨hLB, hBboxB, hRootEncB⟩ := sphereFaceBvhTree_sound hRB hkB hEncB
  let tA :=
    sphereFaceBvhTree (CReal.ofRat cxA) (CReal.ofRat cyA) (CReal.ofRat czA) (CReal.ofRat RA) kA
  let tB :=
    sphereFaceBvhTree (CReal.ofRat cxB) (CReal.ofRat cyB) (CReal.ofRat czB) (CReal.ofRat RB) kB
  have hWfA := bvhTree_flatten_coverWf tA
  have hWfB := bvhTree_flatten_coverWf tB
  have hSndA := bvhTree_flatten_boxSound hLA
  have hSndB := bvhTree_flatten_boxSound hLB
  have haPos := bvhTree_flatten_length_pos tA
  have hbPos := bvhTree_flatten_length_pos tB
  have hLeafDisj : BvhLeafDisjCert nodesA nodesB [mkRootLeafDisjointItem] := by
    apply bvhLeafDisjCert_of_ivBox3_no_overlap hSndA hSndB
    intro it hit; simp only [List.mem_singleton] at hit; rw [hit]
    refine ⟨haPos, hbPos, ?_⟩
    dsimp only [mkRootLeafDisjointItem, nodesA, nodesB, BvhTree.flatten]
    rw [(bvhTree_flattenAt_head tA 0 haPos).1, (bvhTree_flattenAt_head tB 0 hbPos).1,
      hBboxA, hBboxB]
    exact hNoOv
  have hRootDisj :=
    bvhRootDisj_of_coverSteps hWfA hWfB hLeafDisj (bvhCoverStepsValid_rootLeaf haPos hbPos)
  have hDisjSolids : SetDisjoint3 SA SB := by
    have hBoxDisj := ivbox3Keys_overlaps_false_sound kA kB hkA hkB hNoOv
    intro p hpA hpB
    have liftBox : ∀ (cx cy cz R : Rat) (k : IvBox3Keys),
        (k.toBox3Rat.xmin ≤ cx - R ∧ cx + R ≤ k.toBox3Rat.xmax ∧
         k.toBox3Rat.ymin ≤ cy - R ∧ cy + R ≤ k.toBox3Rat.ymax ∧
         k.toBox3Rat.zmin ≤ cz - R ∧ cz + R ≤ k.toBox3Rat.zmax) →
        InBox3 p (sphereBox3Rat cx cy cz R) → InBox3 p k.toBox3Rat := fun _ _ _ _ _ hE hI =>
      ⟨CReal.le_trans ((CReal.ofRat_le_iff _ _).mpr hE.1) hI.1,
       CReal.le_trans hI.2.1 ((CReal.ofRat_le_iff _ _).mpr hE.2.1),
       CReal.le_trans ((CReal.ofRat_le_iff _ _).mpr hE.2.2.1) hI.2.2.1,
       CReal.le_trans hI.2.2.2.1 ((CReal.ofRat_le_iff _ _).mpr hE.2.2.2.1),
       CReal.le_trans ((CReal.ofRat_le_iff _ _).mpr hE.2.2.2.2.1) hI.2.2.2.2.1,
       CReal.le_trans hI.2.2.2.2.2 ((CReal.ofRat_le_iff _ _).mpr hE.2.2.2.2.2)⟩
    exact hBoxDisj p (liftBox _ _ _ _ kA hEncA (sphereSolidSet3_sub_box hRA p hpA))
      (liftBox _ _ _ _ kB hEncB (sphereSolidSet3_sub_box hRB p hpB))
  have hCover : RaySamplesCoverSolids SA SB SC
      (fun p => GeomBoundary BA p ∨ GeomBoundary BB p) (canonicalRaySamples op) := by
    apply raySamplesCoverSolids_of_realized_table
    rintro a b c ⟨p, _, ha, hb, hc⟩
    have hcEq : c = regOpBitBool (boolOpCode op) a b := by
      have hDisjP := hDisjSolids p
      cases op <;> cases a <;> cases b <;> cases c <;>
        simp [SC, boolOpCode, regOpBitBool] at ha hb hc ⊢ <;> grind
    subst hcEq
    cases a <;> cases b
    · exact ⟨mkRaySample false false (regOpBitBool (boolOpCode op) false false) 0,
        by simp [canonicalRaySamples], mkRaySample_bits _ _ _ 0⟩
    · exact ⟨mkRaySample false true (regOpBitBool (boolOpCode op) false true) 2,
        by simp [canonicalRaySamples], mkRaySample_bits _ _ _ 2⟩
    · exact ⟨mkRaySample true false (regOpBitBool (boolOpCode op) true false) 1,
        by simp [canonicalRaySamples], mkRaySample_bits _ _ _ 1⟩
    · exact ⟨mkRaySample true true (regOpBitBool (boolOpCode op) true true) 3,
        by simp [canonicalRaySamples], mkRaySample_bits _ _ _ 3⟩
  have hLenC : BC.sheets.length = separatedPairSheetCountC op := by cases op <;> rfl
  have hSheetMap : DisjointSheetMapCertOk op (separatedPairSheetMap op)
      BA.sheets.length BB.sheets.length BC.sheets.length := by
    rw [hLenC]; exact disjointSheetMapCertOk_separatedPair op
  obtain ⟨hW, hD, hEq, _⟩ := brep_disjoint_boolean_cert_sound_set3
    hRegA hRegB hRegC
    (sphereBRepRef_geomBoundary_eq hRA_R) (sphereBRepRef_geomBoundary_eq hRB_R)
    hTopoC hRootDisj hRootEncA hRootEncB hSheetMap (raySamplesCertOk_canonical op) hCover
  exact ⟨hWfA, hWfB, hSndA, hSndB, hLeafDisj, hW, hD, hEq⟩

/-! ## 5. `<= std3` Compile-Time Axiom Guards (`100%` of Public Decls) -/

#assert_std3 SphereSolidSet3
#assert_std3 SphereSolidOpen
#assert_std3 SphereSolidBnd
#assert_std3 sphereBox3Rat
#assert_std3 sphereOctantPatch
#assert_std3 sphereOctantPatch_eval
#assert_std3 sphereOctantPatch_on_sphere
#assert_std3 sphereOctantFace
#assert_std3 sphereFaces
#assert_std3 spherePolarHalfEdges
#assert_std3 sphereSheet
#assert_std3 sphereVerts
#assert_std3 sphereBRepRef
#assert_std3 sphereBRepRef_watertight
#assert_std3 sphereSolidSet3_isClosed3
#assert_std3 sphereSolidSet3_interior_eq
#assert_std3 sphereSolidSet3_isRegularClosed
#assert_std3 sphereSolidSet3_boundary_eq
#assert_std3 sphereBRepRef_geomBoundary_eq
#assert_std3 sphereBRepRef_ctrlInBox
#assert_std3 sphereSolidSet3_sub_box
#assert_std3 sphereFaceBvhTree
#assert_std3 sphereFaceBvhTree_sound
#assert_std3 sphere_ray_crossing_parity
#assert_std3 sphere_disjoint_master_sound_set3

end LeanQbe.T.Examples.BRep.Proofs
