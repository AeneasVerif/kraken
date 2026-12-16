/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.BRep.Proofs.CurvedBridgeStereo
public import LeanQbe.T.Examples.BRep.Proofs.CurvedBridgeCyl
public import LeanQbe.T.Examples.BRep.Proofs.CurvedBridgeCylSphere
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
# Curved Witness-Bridge Discharges: Exact Degree-4 Genus-1 Torus
  (`BRep/Proofs/CurvedBridgeTorus.lean`)

Zero-Mathlib (`<= std3`, `0` sorry, `0` ISA imports, `100%` `#assert_std3`) production module
discharging polar quartic factorization, AABB + central-hole emptiness, 16-patch stereographic
quartic pullback, genus-1 `WatertightSheets` (`V=16, E=32, F=16, 64 HEs, χ=0`),
`GeomBoundary torusBRepRef = Boundary TorusSolidSet3`, 31-node `BvhTree` / `hBvhModels`,
quartic ray parity, and end-to-end `MasterSoundness` discharges for both AABB-separated tori
and a coaxial cylinder threaded through the torus central hole (overlapping AABBs!).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.BRep.Proofs

open LeanQbe.T.Examples.Flint.Ref
open LeanQbe.T.Examples.Flint.Proofs
open LeanQbe.T.Examples.BRep.Ref
open LeanQbe.T.Examples.BRep.Spec

/-! ## 5. Exact Degree-4 Quartic Torus (`(x² + y² + z² + R² - r²)² ≤ 4 R² (x² + y²)`) -/

/-- Exact degree-4 quartic implicit polynomial of a Z-axis torus centered at `(cx, cy, cz)` with
major radius `R` and minor tube radius `r` (`0 < r < R`). -/
@[expose] public noncomputable def torusQuartic (cx cy cz R r : CReal) (p : Pt3) : CReal :=
  let dx := p.1 - cx
  let dy := p.2.1 - cy
  let dz := p.2.2 - cz
  let s := dx * dx + dy * dy + dz * dz + R * R - r * r
  s * s - (4 : CReal) * R * R * (dx * dx + dy * dy)

/-- Closed solid torus `torusQuartic cx cy cz R r p ≤ 0` in `ℝ³`. -/
@[expose] public def TorusSolidSet3 (cx cy cz R r : CReal) : Set3 :=
  fun p => torusQuartic cx cy cz R r p ≤ 0

/-- Open interior of the solid torus `torusQuartic cx cy cz R r p < 0`. -/
@[expose] public def TorusSolidOpen (cx cy cz R r : CReal) : Set3 :=
  fun p => torusQuartic cx cy cz R r p < 0

/-- Exact degree-4 quartic torus boundary surface `torusQuartic cx cy cz R r p = 0`. -/
@[expose] public def TorusSolidBnd (cx cy cz R r : CReal) : Set3 :=
  fun p => torusQuartic cx cy cz R r p = 0

/-- Tight enclosing rational AABB `[cx-(R+r), cx+(R+r)] × [cy-(R+r), cy+(R+r)] × [cz-r, cz+r]`. -/
@[expose] public noncomputable def torusBox3Rat (cx cy cz R r : Rat) : Box3Rat :=
  { xmin := cx - (R + r), xmax := cx + (R + r)
    ymin := cy - (R + r), ymax := cy + (R + r)
    zmin := cz - r, zmax := cz + r }

/-- **Exact Polar Factorization of the Degree-4 Quartic Torus Polynomial:**
with `ρ = √((x - cx)² + (y - cy)²)`,
`torusQuartic cx cy cz R r p = ((ρ - R)² + (z - cz)² - r²) * ((ρ + R)² + (z - cz)² - r²)`! -/
public theorem torusQuartic_factor_polar (cx cy cz R r : CReal) (p : Pt3) :
    let dx := p.1 - cx
    let dy := p.2.1 - cy
    let dz := p.2.2 - cz
    let ρ := cSqrt (dx * dx + dy * dy)
    torusQuartic cx cy cz R r p =
      ((ρ - R) * (ρ - R) + dz * dz - r * r) * ((ρ + R) * (ρ + R) + dz * dz - r * r) := by
  intro dx dy dz ρ
  have hρSq : ρ * ρ = dx * dx + dy * dy :=
    cSqrt_mul_self (CReal.add_nonneg (CReal.sq_nonneg dx) (CReal.sq_nonneg dy))
  unfold torusQuartic; dsimp only [dx, dy, dz] at hρSq ⊢
  rw [← hρSq]; grind

private theorem torus_outer_factor_pos {R r ρ dz : CReal}
    (hr : (0 : CReal) < r) (hrR : r < R) (hρ : (0 : CReal) ≤ ρ) :
    (0 : CReal) < (ρ + R) * (ρ + R) + dz * dz - r * r := by
  have hRpos : (0 : CReal) < R := by grind
  have h1 : R * R ≤ (ρ + R) * (ρ + R) := cReal_sq_le_sq_of_nonneg hRpos.1 (by grind)
  have h2 : r * r < R * R := cReal_sq_lt_sq_of_nonneg hr.1 hrR
  have h3 := CReal.sq_nonneg dz
  grind

/-- **Polar-Sign Equivalence for the Degree-4 Quartic Torus:** since `(ρ + R)² + dz² - r² > 0`
strictly everywhere when `0 < r < R`, the degree-4 quartic has the EXACT same sign (`≤ 0`, `< 0`,
`= 0`) as the tube cross-section quadratic `(ρ - R)² + dz² - r²`! -/
public theorem torusQuartic_sign_iff_polar {cx cy cz R r : CReal}
    (hr : (0 : CReal) < r) (hrR : r < R) (p : Pt3) :
    let ρ := cSqrt ((p.1 - cx) * (p.1 - cx) + (p.2.1 - cy) * (p.2.1 - cy))
    let q := (ρ - R) * (ρ - R) + (p.2.2 - cz) * (p.2.2 - cz) - r * r
    (torusQuartic cx cy cz R r p ≤ 0 ↔ q ≤ 0) ∧
    (torusQuartic cx cy cz R r p < 0 ↔ q < 0) ∧
    (torusQuartic cx cy cz R r p = 0 ↔ q = 0) := by
  intro ρ q
  have hfac := torusQuartic_factor_polar cx cy cz R r p
  have hpos := torus_outer_factor_pos (dz := p.2.2 - cz) hr hrR
    (cSqrt_nonneg ((p.1 - cx) * (p.1 - cx) + (p.2.1 - cy) * (p.2.1 - cy)))
  let f2 := (ρ + R) * (ρ + R) + (p.2.2 - cz) * (p.2.2 - cz) - r * r
  change torusQuartic cx cy cz R r p = q * f2 at hfac
  change (0 : CReal) < f2 at hpos
  rw [hfac]
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · intro hle
    apply Classical.byContradiction; intro hgt
    have := cReal_mul_pos (show (0 : CReal) < q by grind) hpos; grind
  · intro hle
    have := CReal.mul_nonneg (show (0 : CReal) ≤ -q by grind) hpos.1; grind
  · intro hlt
    apply Classical.byContradiction; intro hge
    have := CReal.mul_nonneg (show (0 : CReal) ≤ q by grind) hpos.1; grind
  · intro hlt
    have := cReal_mul_pos (show (0 : CReal) < -q by grind) hpos; grind
  · intro h0
    rcases CReal.mul_eq_zero_iff.mp h0 with h | h
    · exact h
    · exact absurd h hpos.2.symm
  · intro h0; rw [h0, CReal.zero_mul]

/-- **Exact Torus AABB Enclosure & Central-Hole Emptiness:**
every point `p ∈ TorusSolidSet3 cx cy cz R r` (`0 < r < R`) lies strictly inside
`torusBox3Rat cx cy cz R r` AND strictly outside the open central donut cylinder of radius `R - r`
(`(R - r)² ≤ (p.1 - cx)² + (p.2.1 - cy)²`)! -/
public theorem torusSolidSet3_aabb_and_hole {cx cy cz R r : Rat}
    (hr : 0 < r) (hrR : r < R) (p : Pt3)
    (hp : TorusSolidSet3 (CReal.ofRat cx) (CReal.ofRat cy) (CReal.ofRat cz)
      (CReal.ofRat R) (CReal.ofRat r) p) :
    InBox3 p (torusBox3Rat cx cy cz R r) ∧
    (CReal.ofRat R - CReal.ofRat r) * (CReal.ofRat R - CReal.ofRat r) ≤
      (p.1 - CReal.ofRat cx) * (p.1 - CReal.ofRat cx) +
        (p.2.1 - CReal.ofRat cy) * (p.2.1 - CReal.ofRat cy) := by
  have hrC : (0 : CReal) < CReal.ofRat r := (CReal.ofRat_lt_iff 0 r).mpr hr
  have hrRC : CReal.ofRat r < CReal.ofRat R := (CReal.ofRat_lt_iff r R).mpr hrR
  let ρ := cSqrt ((p.1 - CReal.ofRat cx) * (p.1 - CReal.ofRat cx) +
    (p.2.1 - CReal.ofRat cy) * (p.2.1 - CReal.ofRat cy))
  have hρSq : ρ * ρ = (p.1 - CReal.ofRat cx) * (p.1 - CReal.ofRat cx) +
      (p.2.1 - CReal.ofRat cy) * (p.2.1 - CReal.ofRat cy) :=
    cSqrt_mul_self (CReal.add_nonneg (CReal.sq_nonneg _) (CReal.sq_nonneg _))
  have hpol : (ρ - CReal.ofRat R) * (ρ - CReal.ofRat R) +
      (p.2.2 - CReal.ofRat cz) * (p.2.2 - CReal.ofRat cz) - CReal.ofRat r * CReal.ofRat r ≤ 0 :=
    (torusQuartic_sign_iff_polar hrC hrRC p).1.mp hp
  have hdzB := cReal_le_of_sq_le_sq hrC.1
    (show (p.2.2 - CReal.ofRat cz) * (p.2.2 - CReal.ofRat cz) ≤ CReal.ofRat r * CReal.ofRat r by
      have := CReal.sq_nonneg (ρ - CReal.ofRat R); grind)
  have hρB := cReal_le_of_sq_le_sq hrC.1
    (show (ρ - CReal.ofRat R) * (ρ - CReal.ofRat R) ≤ CReal.ofRat r * CReal.ofRat r by
      have := CReal.sq_nonneg (p.2.2 - CReal.ofRat cz); grind)
  have hρLe : ρ ≤ CReal.ofRat R + CReal.ofRat r := by grind
  have hρGe : CReal.ofRat R - CReal.ofRat r ≤ ρ := by grind
  have hρ2Le : ρ * ρ ≤ (CReal.ofRat R + CReal.ofRat r) * (CReal.ofRat R + CReal.ofRat r) :=
    cReal_sq_le_sq_of_nonneg (cSqrt_nonneg _) hρLe
  have hρ2Ge : (CReal.ofRat R - CReal.ofRat r) * (CReal.ofRat R - CReal.ofRat r) ≤ ρ * ρ :=
    cReal_sq_le_sq_of_nonneg (by grind) hρGe
  have hdxB := cReal_le_of_sq_le_sq (show (0 : CReal) ≤ CReal.ofRat R + CReal.ofRat r by grind)
    (show (p.1 - CReal.ofRat cx) * (p.1 - CReal.ofRat cx) ≤
        (CReal.ofRat R + CReal.ofRat r) * (CReal.ofRat R + CReal.ofRat r) by
      rw [hρSq] at hρ2Le; have := CReal.sq_nonneg (p.2.1 - CReal.ofRat cy); grind)
  have hdyB := cReal_le_of_sq_le_sq (show (0 : CReal) ≤ CReal.ofRat R + CReal.ofRat r by grind)
    (show (p.2.1 - CReal.ofRat cy) * (p.2.1 - CReal.ofRat cy) ≤
        (CReal.ofRat R + CReal.ofRat r) * (CReal.ofRat R + CReal.ofRat r) by
      rw [hρSq] at hρ2Le; have := CReal.sq_nonneg (p.1 - CReal.ofRat cx); grind)
  refine ⟨?_, by rw [← hρSq]; exact hρ2Ge⟩
  unfold InBox3 torusBox3Rat
  rw [CReal.ofRat_sub, CReal.ofRat_add, CReal.ofRat_add, CReal.ofRat_sub, CReal.ofRat_add,
      CReal.ofRat_add, CReal.ofRat_sub, CReal.ofRat_add]
  exact ⟨by grind, by grind, by grind, by grind, by grind, by grind⟩

/-- Pure-`ℚ` stereographic `(1, 1, 2) × (1, 1, 2)` bidegree-`(2, 2)` rational Bézier patch on the
degree-4 quartic torus (`(sx, sy) ∈ {±1}²` major quadrant, `(sr, sz) ∈ {±1}²` minor tube quadrant;
weights `∈ {1, 2, 4} > 0`, ZERO `√2`!). -/
@[expose] public noncomputable def torusPatch (cx cy cz R r sx sy sr sz : CReal) : RatBezierPatch :=
  { degU := 2
    degV := 2
    ctrl := fun i j =>
      let ρj := R + sr * r * stereoCx j
      { x := cx + sx * stereoCx i * ρj
        y := cy + sy * stereoSy i * ρj
        z := cz + sz * r * stereoSy j
        w := stereoW i * stereoW j } }

/-- Exact closed-form evaluation of `torusPatch` over `CReal`! -/
public theorem torusPatch_eval (cx cy cz R r sx sy sr sz u v : CReal) :
    (torusPatch cx cy cz R r sx sy sr sz).eval u v =
      (cx + sx * (R + sr * r * stereoCos v) * stereoCos u,
       cy + sy * (R + sr * r * stereoCos v) * stereoSin u,
       cz + sz * r * stereoSin v) := by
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
    RatBezierPatch.evalNumY, RatBezierPatch.evalNumZ, sumUpTo, torusPatch,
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
      ((1 - u) * (1 - u) * ((1 - v) * (1 - v)) * (1 * 1) * (cx + sx * 1 * (R + sr * r * 1)) +
          (1 - u) * (1 - u) * (2 * v * (1 - v)) * (1 * 1) * (cx + sx * 1 * (R + sr * r * 1)) +
          (1 - u) * (1 - u) * (v * v) * (1 * 2) * (cx + sx * 1 * (R + sr * r * 0))) +
        (2 * u * (1 - u) * ((1 - v) * (1 - v)) * (1 * 1) * (cx + sx * 1 * (R + sr * r * 1)) +
          2 * u * (1 - u) * (2 * v * (1 - v)) * (1 * 1) * (cx + sx * 1 * (R + sr * r * 1)) +
          2 * u * (1 - u) * (v * v) * (1 * 2) * (cx + sx * 1 * (R + sr * r * 0))) +
        (u * u * ((1 - v) * (1 - v)) * (2 * 1) * (cx + sx * 0 * (R + sr * r * 1)) +
          u * u * (2 * v * (1 - v)) * (2 * 1) * (cx + sx * 0 * (R + sr * r * 1)) +
          u * u * (v * v) * (2 * 2) * (cx + sx * 0 * (R + sr * r * 0))) =
      cx * ((1 + u * u) * (1 + v * v)) +
        sx * (R * (1 + v * v) + sr * r * (1 - v * v)) * (1 - u * u) := by grind
  have hny :
      ((1 - u) * (1 - u) * ((1 - v) * (1 - v)) * (1 * 1) * (cy + sy * 0 * (R + sr * r * 1)) +
          (1 - u) * (1 - u) * (2 * v * (1 - v)) * (1 * 1) * (cy + sy * 0 * (R + sr * r * 1)) +
          (1 - u) * (1 - u) * (v * v) * (1 * 2) * (cy + sy * 0 * (R + sr * r * 0))) +
        (2 * u * (1 - u) * ((1 - v) * (1 - v)) * (1 * 1) * (cy + sy * 1 * (R + sr * r * 1)) +
          2 * u * (1 - u) * (2 * v * (1 - v)) * (1 * 1) * (cy + sy * 1 * (R + sr * r * 1)) +
          2 * u * (1 - u) * (v * v) * (1 * 2) * (cy + sy * 1 * (R + sr * r * 0))) +
        (u * u * ((1 - v) * (1 - v)) * (2 * 1) * (cy + sy * 1 * (R + sr * r * 1)) +
          u * u * (2 * v * (1 - v)) * (2 * 1) * (cy + sy * 1 * (R + sr * r * 1)) +
          u * u * (v * v) * (2 * 2) * (cy + sy * 1 * (R + sr * r * 0))) =
      cy * ((1 + u * u) * (1 + v * v)) +
        sy * (R * (1 + v * v) + sr * r * (1 - v * v)) * ((2 : CReal) * u) := by grind
  have hnz :
      ((1 - u) * (1 - u) * ((1 - v) * (1 - v)) * (1 * 1) * (cz + sz * r * 0) +
          (1 - u) * (1 - u) * (2 * v * (1 - v)) * (1 * 1) * (cz + sz * r * 1) +
          (1 - u) * (1 - u) * (v * v) * (1 * 2) * (cz + sz * r * 1)) +
        (2 * u * (1 - u) * ((1 - v) * (1 - v)) * (1 * 1) * (cz + sz * r * 0) +
          2 * u * (1 - u) * (2 * v * (1 - v)) * (1 * 1) * (cz + sz * r * 1) +
          2 * u * (1 - u) * (v * v) * (1 * 2) * (cz + sz * r * 1)) +
        (u * u * ((1 - v) * (1 - v)) * (2 * 1) * (cz + sz * r * 0) +
          u * u * (2 * v * (1 - v)) * (2 * 1) * (cz + sz * r * 1) +
          u * u * (v * v) * (2 * 2) * (cz + sz * r * 1)) =
      cz * ((1 + u * u) * (1 + v * v)) + sz * r * (1 + u * u) * ((2 : CReal) * v) := by grind
  rw [hnx, hny, hnz]
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · simp only [stereoCos]; rw [CReal.div_eq_mul_inv, CReal.div_eq_mul_inv, CReal.div_eq_mul_inv,
      hinvProd]
    calc
      (cx * ((1 + u * u) * (1 + v * v)) +
          sx * (R * (1 + v * v) + sr * r * (1 - v * v)) * (1 - u * u)) *
          ((1 + u * u)⁻¹ * (1 + v * v)⁻¹)
          = cx * (((1 + u * u) * (1 + u * u)⁻¹) * ((1 + v * v) * (1 + v * v)⁻¹)) +
              sx * (R * ((1 + v * v) * (1 + v * v)⁻¹) +
                sr * r * ((1 - v * v) * (1 + v * v)⁻¹)) * ((1 - u * u) * (1 + u * u)⁻¹) := by grind
      _ = cx + sx * (R + sr * r * ((1 - v * v) * (1 + v * v)⁻¹)) *
            ((1 - u * u) * (1 + u * u)⁻¹) := by rw [hcanU, hcanV]; grind
  · simp only [stereoSin, stereoCos]; rw [CReal.div_eq_mul_inv, CReal.div_eq_mul_inv,
      CReal.div_eq_mul_inv, hinvProd]
    calc
      (cy * ((1 + u * u) * (1 + v * v)) +
          sy * (R * (1 + v * v) + sr * r * (1 - v * v)) * ((2 : CReal) * u)) *
          ((1 + u * u)⁻¹ * (1 + v * v)⁻¹)
          = cy * (((1 + u * u) * (1 + u * u)⁻¹) * ((1 + v * v) * (1 + v * v)⁻¹)) +
              sy * (R * ((1 + v * v) * (1 + v * v)⁻¹) +
                sr * r * ((1 - v * v) * (1 + v * v)⁻¹)) *
                (((2 : CReal) * u) * (1 + u * u)⁻¹) := by grind
      _ = cy + sy * (R + sr * r * ((1 - v * v) * (1 + v * v)⁻¹)) *
            (((2 : CReal) * u) * (1 + u * u)⁻¹) := by rw [hcanU, hcanV]; grind
  · simp only [stereoSin]; rw [CReal.div_eq_mul_inv, CReal.div_eq_mul_inv, hinvProd]
    calc
      (cz * ((1 + u * u) * (1 + v * v)) + sz * r * (1 + u * u) * ((2 : CReal) * v)) *
          ((1 + u * u)⁻¹ * (1 + v * v)⁻¹)
          = cz * (((1 + u * u) * (1 + u * u)⁻¹) * ((1 + v * v) * (1 + v * v)⁻¹)) +
              sz * r * ((1 + u * u) * (1 + u * u)⁻¹) * (((2 : CReal) * v) * (1 + v * v)⁻¹) := by
            grind
      _ = cz + sz * r * (((2 : CReal) * v) * (1 + v * v)⁻¹) := by rw [hcanU, hcanV]; grind

/-- **Exact Degree-4 Implicitization of `torusPatch`:** EVERY point on EVERY stereographic
`(2, 2)` torus patch satisfies `torusQuartic cx cy cz R r p = 0` identically! -/
public theorem torusPatch_on_quartic {cx cy cz R r sx sy sr sz : CReal}
    (hsx : sx = 1 ∨ sx = -1) (hsy : sy = 1 ∨ sy = -1)
    (hsr : sr = 1 ∨ sr = -1) (hsz : sz = 1 ∨ sz = -1) (u v : CReal) :
    torusQuartic cx cy cz R r ((torusPatch cx cy cz R r sx sy sr sz).eval u v) = 0 := by
  rw [torusPatch_eval]
  unfold torusQuartic; simp only
  have hx2 : sx * sx = 1 := by rcases hsx with rfl | rfl <;> grind
  have hy2 : sy * sy = 1 := by rcases hsy with rfl | rfl <;> grind
  have hr2 : sr * sr = 1 := by rcases hsr with rfl | rfl <;> grind
  have hz2 : sz * sz = 1 := by rcases hsz with rfl | rfl <;> grind
  have hu := stereo_unit_circle u
  have hv := stereo_unit_circle v
  let ρv := R + sr * r * stereoCos v
  have hxy : (cx + sx * ρv * stereoCos u - cx) * (cx + sx * ρv * stereoCos u - cx) +
      (cy + sy * ρv * stereoSin u - cy) * (cy + sy * ρv * stereoSin u - cy) = ρv * ρv := by
    calc
      _ = (ρv * ρv) * ((sx * sx) * (stereoCos u * stereoCos u) +
            (sy * sy) * (stereoSin u * stereoSin u)) := by grind
      _ = (ρv * ρv) * (stereoCos u * stereoCos u + stereoSin u * stereoSin u) := by
            rw [hx2, hy2]; grind
      _ = ρv * ρv := by rw [hu]; grind
  have hzsq : (cz + sz * r * stereoSin v - cz) * (cz + sz * r * stereoSin v - cz) =
      r * r * (stereoSin v * stereoSin v) := by
    calc
      _ = (sz * sz) * (r * r) * (stereoSin v * stereoSin v) := by grind
      _ = r * r * (stereoSin v * stereoSin v) := by rw [hz2]; grind
  rw [hxy, hzsq]
  have hsEq : ρv * ρv + r * r * (stereoSin v * stereoSin v) + R * R - r * r =
      (2 : CReal) * R * ρv := by
    dsimp only [ρv]
    calc
      (R + sr * r * stereoCos v) * (R + sr * r * stereoCos v) +
          r * r * (stereoSin v * stereoSin v) + R * R - r * r
          = (2 : CReal) * R * (R + sr * r * stereoCos v) +
              (r * r) * ((sr * sr) * (stereoCos v * stereoCos v) +
                stereoSin v * stereoSin v - 1) := by grind
      _ = (2 : CReal) * R * (R + sr * r * stereoCos v) +
            (r * r) * (stereoCos v * stereoCos v + stereoSin v * stereoSin v - 1) := by
            rw [hr2]; grind
      _ = (2 : CReal) * R * (R + sr * r * stereoCos v) := by rw [hv]; grind
  rw [hsEq]; grind

/-- Exact polynomial outward normal of the quartic torus (`∇ torusQuartic / 4`, zero `sqrt`):
points outward (`+X`) at the outer equator `ρ = R + r` and away from the solid into the central
hole (`-X`) at the inner equator `ρ = R - r`! -/
@[expose] public noncomputable def torusQuarticOutNormal
    (cx cy cz R r : CReal) (p : Pt3) : Pt3 :=
  let dx := p.1 - cx
  let dy := p.2.1 - cy
  let dz := p.2.2 - cz
  let s := dx * dx + dy * dy + dz * dz + R * R - r * r
  ((s - (2 : CReal) * R * R) * dx, (s - (2 : CReal) * R * R) * dy, s * dz)

/-- **Torus Outward-Normal Equator Sign Verification:** proves `torusQuarticOutNormal` points
strictly outward (`> 0` in X) at the outer equator `(cx + R + r, cy, cz)` and strictly into the
central hole (`< 0` in X, i.e., away from the torus solid) at the inner equator
`(cx + R - r, cy, cz)` whenever `0 < r < R`. -/
public theorem torusQuarticOutNormal_equator_signs {cx cy cz R r : CReal}
    (hr : (0 : CReal) < r) (hrR : r < R) :
    (0 : CReal) < (torusQuarticOutNormal cx cy cz R r (cx + R + r, cy, cz)).1 ∧
    (torusQuarticOutNormal cx cy cz R r (cx + R - r, cy, cz)).1 < (0 : CReal) := by
  have hR : (0 : CReal) < R := by grind
  have hRr : (0 : CReal) < R + r := by grind
  have hRmr : (0 : CReal) < R - r := by grind
  have h2Rr : (0 : CReal) < (2 : CReal) * R * r :=
    cReal_mul_pos (cReal_mul_pos (by grind) hR) hr
  constructor
  · have hEq : (torusQuarticOutNormal cx cy cz R r (cx + R + r, cy, cz)).1 =
        ((2 : CReal) * R * r) * (R + r) := by
      unfold torusQuarticOutNormal; simp only; grind
    rw [hEq]; exact cReal_mul_pos h2Rr hRr
  · have hEq : (torusQuarticOutNormal cx cy cz R r (cx + R - r, cy, cz)).1 =
        -(((2 : CReal) * R * r) * (R - r)) := by
      unfold torusQuarticOutNormal; simp only; grind
    rw [hEq]
    have hpos := cReal_mul_pos h2Rr hRmr
    grind

/-- One trimmed bidegree-`(2, 2)` torus face patch with exact quartic-gradient outward normal. -/
@[expose] public noncomputable def torusFace (cx cy cz R r sx sy sr sz : CReal) : TrimmedFaceRef :=
  { patch := torusPatch cx cy cz R r sx sy sr sz
    implEval := torusQuartic cx cy cz R r
    inUvDom := fun _ _ => True
    outNormal := torusQuarticOutNormal cx cy cz R r }

/-- All 16 stereographic `(2, 2)` faces covering a full genus-1 torus (4 major × 4 minor). -/
@[expose] public noncomputable def torusFaces (cx cy cz R r : CReal) : List TrimmedFaceRef :=
  let quadSigns : List (CReal × CReal) := [(1, 1), (-1, 1), (-1, -1), (1, -1)]
  quadSigns.flatMap fun (sx, sy) =>
    quadSigns.map fun (sr, sz) => torusFace cx cy cz R r sx sy sr sz

/-- Genuine 64-half-edge genus-1 periodic `4 × 4` quad topology (`V=16, E=32, F=16, χ=0`)! -/
@[expose] public def torus16HalfEdges : List HalfEdgeRef :=
  (List.range 4).flatMap fun a =>
    (List.range 4).flatMap fun b =>
      let an := (a + 1) % 4
      let ap := (a + 3) % 4
      let bn := (b + 1) % 4
      let bp := (b + 3) % 4
      let f := 4 * a + b
      let base := 4 * f
      let v00 := 4 * a + b
      let v10 := 4 * an + b
      let v11 := 4 * an + bn
      let v01 := 4 * a + bn
      let hBot := 4 * a + b
      let hTop := 4 * a + bn
      let vLft := 16 + 4 * a + b
      let vRgt := 16 + 4 * an + b
      [ ⟨v00, v10, v00, v10, hBot, hBot, f, 4 * (4 * a + bp) + 2, base + 1, base + 3, false⟩
      , ⟨v10, v11, v10, v11, vRgt, vRgt, f, 4 * (4 * an + b) + 3, base + 2, base + 0, false⟩
      , ⟨v11, v01, v11, v01, hTop, hTop, f, 4 * (4 * a + bn) + 0, base + 3, base + 1, false⟩
      , ⟨v01, v00, v01, v00, vLft, vLft, f, 4 * (4 * ap + b) + 1, base + 0, base + 2, false⟩ ]

private theorem torus16Check_eq_true :
    polarSheetTopoCheck torus16HalfEdges 16 32 16 = true := by decide

/-- Genus-1 watertight 16-face torus sheet (`V=16, E=32, F=16, 64 HEs, χ = 0`). -/
@[expose] public noncomputable def torusSheet (cx cy cz R r : CReal) : SheetRef :=
  { numTopoVerts := 16
    numTopoEdges := 32
    numInnerRings := 0
    halfEdges := torus16HalfEdges
    faces := torusFaces cx cy cz R r }

/-- Canonical `4 × 4` torus grid vertices (`v = 4 * a + b` matching `torus16HalfEdges`:
major azimuth `a ∈ {0,1,2,3}` × minor poloidal `b ∈ {0,1,2,3}`). -/
@[expose] public noncomputable def torusVerts (cx cy cz R r : CReal) : List Pt3 :=
  let dirs : List (CReal × CReal) := [(1, 0), (0, 1), (-1, 0), (0, -1)]
  dirs.flatMap fun (cθ, sθ) =>
    dirs.map fun (cφ, sφ) =>
      let ρ := R + r * cφ
      (cx + ρ * cθ, cy + ρ * sθ, cz + r * sφ)

@[expose] public noncomputable def torusBRepRef (cx cy cz R r : CReal) : BRepRef :=
  { geomVerts := torusVerts cx cy cz R r
    sheets := [torusSheet cx cy cz R r] }

/-- **Torus Genus-1 Watertightness (`WatertightSheets` with `eulerChar = 0`)!** -/
public theorem torusBRepRef_watertight (cx cy cz R r : CReal) :
    WatertightSheets (torusBRepRef cx cy cz R r) ∧
    (torusSheet cx cy cz R r).eulerChar = 0 := by
  have hflen : (torusSheet cx cy cz R r).faces.length = 16 := rfl
  have heul : (torusSheet cx cy cz R r).eulerChar = 0 := by
    unfold SheetRef.eulerChar; rw [hflen]; rfl
  refine ⟨fun s hs => ?_, heul⟩
  simp only [torusBRepRef, List.mem_singleton] at hs; subst hs
  apply sheetIsWatertight_of_polarCheck
  · change 0 < torus16HalfEdges.length; decide
  · change torus16HalfEdges.length ≤ 0x1FFFFFFF; decide
  · change 0 < 16; decide
  · change 0 < 32; decide
  · rw [hflen]; decide
  · change (torus16HalfEdges.filter fun h => !h.isPoleEdge).length = 2 * 32; decide
  · rw [hflen]; exact torus16Check_eq_true
  · rw [heul]; decide
  · rw [heul]; decide

/-- **Torus Closedness (`IsClosed3`).** -/
public theorem torusSolidSet3_isClosed3 {cx cy cz R r : CReal}
    (hr : (0 : CReal) < r) (hrR : r < R) :
    IsClosed3 (TorusSolidSet3 cx cy cz R r) := by
  intro p hcl
  apply (torusQuartic_sign_iff_polar hr hrR p).1.mpr
  apply Classical.byContradiction; intro hgt
  let dx := p.1 - cx; let dy := p.2.1 - cy; let dz := p.2.2 - cz
  let ρ := cSqrt (dx * dx + dy * dy)
  have hρnn : (0 : CReal) ≤ ρ := cSqrt_nonneg _
  have hρSq : ρ * ρ = dx * dx + dy * dy :=
    cSqrt_mul_self (CReal.add_nonneg (CReal.sq_nonneg dx) (CReal.sq_nonneg dy))
  let d2 := (ρ - R) * (ρ - R) + dz * dz
  have hd2Pos : (0 : CReal) < d2 := by dsimp only [d2]; have := cReal_mul_pos hr hr; grind
  let d := cSqrt d2
  have hdPos : (0 : CReal) < d := cSqrt_pos_of_pos_cb hd2Pos
  have hdSq : d * d = d2 := cSqrt_mul_self hd2Pos.1
  have hrLtd : r < d := by
    apply Classical.byContradiction; intro hle
    have := cReal_sq_le_sq_of_nonneg hdPos.1 (by grind : d ≤ r)
    rw [hdSq] at this; dsimp only [d2] at this; grind
  let ε := (d - r) / (2 : CReal)
  have hεPos : (0 : CReal) < ε := cReal_half_pos (by grind)
  obtain ⟨q, hqBall, hqMem⟩ := hcl ε hεPos
  let qdx := q.1 - cx; let qdy := q.2.1 - cy; let qdz := q.2.2 - cz
  let ρq := cSqrt (qdx * qdx + qdy * qdy)
  have hρqnn : (0 : CReal) ≤ ρq := cSqrt_nonneg _
  have hρqSq : ρq * ρq = qdx * qdx + qdy * qdy :=
    cSqrt_mul_self (CReal.add_nonneg (CReal.sq_nonneg qdx) (CReal.sq_nonneg qdy))
  have hqPol : (ρq - R) * (ρq - R) + qdz * qdz ≤ r * r := by
    have := (torusQuartic_sign_iff_polar hr hrR q).1.mp hqMem; grind
  -- Triangle inequality in 2D radial norm: |ρ - ρq|² + (dz - qdz)² ≤ distSq p q < ε²
  have h2dIneq : (ρ - ρq) * (ρ - ρq) ≤ (dx - qdx) * (dx - qdx) + (dy - qdy) * (dy - qdy) := by
    have hcs : (dx * qdx + dy * qdy) * (dx * qdx + dy * qdy) ≤ (ρ * ρq) * (ρ * ρq) := by
      have hlag := CReal.sq_nonneg (dx * qdy - dy * qdx)
      have hprod : (dx * dx + dy * dy) * (qdx * qdx + qdy * qdy) = (ρ * ρq) * (ρ * ρq) := by
        rw [← hρSq, ← hρqSq]; grind
      grind
    have hdot : dx * qdx + dy * qdy ≤ ρ * ρq :=
      (cReal_le_of_sq_le_sq (CReal.mul_nonneg hρnn hρqnn) hcs).2
    have h1 : (dx - qdx) * (dx - qdx) + (dy - qdy) * (dy - qdy) =
        ρ * ρ + ρq * ρq - (2 : CReal) * (dx * qdx + dy * qdy) := by
      rw [hρSq, hρqSq]; grind
    rw [h1]; grind
  have hTubeDistLt : (ρ - ρq) * (ρ - ρq) + (dz - qdz) * (dz - qdz) < ε * ε := by
    unfold Ball distSq at hqBall; dsimp only [dx, dy, dz, qdx, qdy, qdz] at h2dIneq ⊢; grind
  -- 2D triangle inequality in (ρ - R, dz) plane: d < r + ε, contradicting ε = (d - r)/2
  let α := cSqrt ((ρq - R) * (ρq - R) + qdz * qdz)
  have hαnn : (0 : CReal) ≤ α := cSqrt_nonneg _
  have hαSq : α * α = (ρq - R) * (ρq - R) + qdz * qdz :=
    cSqrt_mul_self (CReal.add_nonneg (CReal.sq_nonneg _) (CReal.sq_nonneg _))
  have hαLer : α ≤ r := (cReal_le_of_sq_le_sq hr.1 (by rw [hαSq]; exact hqPol)).2
  have hcs2 : ((ρq - R) * (ρ - ρq) + qdz * (dz - qdz)) *
      ((ρq - R) * (ρ - ρq) + qdz * (dz - qdz)) ≤ (r * ε) * (r * ε) := by
    have hlag := CReal.sq_nonneg ((ρq - R) * (dz - qdz) - qdz * (ρ - ρq))
    have h1 : (α * α) * ((ρ - ρq) * (ρ - ρq) + (dz - qdz) * (dz - qdz)) ≤ (r * r) * (ε * ε) :=
      CReal.le_trans (CReal.mul_le_mul_of_nonneg_left hTubeDistLt.1 (CReal.sq_nonneg α))
        (CReal.mul_le_mul_of_nonneg_right (cReal_sq_le_sq_of_nonneg hαnn hαLer) (CReal.sq_nonneg ε))
    rw [hαSq] at h1; grind
  have hdot2 : (ρq - R) * (ρ - ρq) + qdz * (dz - qdz) ≤ r * ε :=
    (cReal_le_of_sq_le_sq (CReal.mul_nonneg hr.1 hεPos.1) hcs2).2
  have hdLt : d * d < (r + ε) * (r + ε) := by
    rw [hdSq]; dsimp only [d2]
    have hexp : (ρ - R) * (ρ - R) + dz * dz =
        ((ρq - R) * (ρq - R) + qdz * qdz) +
        (2 : CReal) * ((ρq - R) * (ρ - ρq) + qdz * (dz - qdz)) +
        ((ρ - ρq) * (ρ - ρq) + (dz - qdz) * (dz - qdz)) := by grind
    rw [hexp]; grind
  have hdLtre := (cReal_lt_of_sq_lt_sq (by grind) hdLt).2
  dsimp only [ε] at hdLtre; grind

/-- **Torus Open Interior Characterization (`Interior (TorusSolidSet3) = TorusSolidOpen`).** -/
public theorem torusSolidSet3_interior_eq {cx cy cz R r : CReal}
    (hr : (0 : CReal) < r) (hrR : r < R) :
    SetEq3 (Interior (TorusSolidSet3 cx cy cz R r)) (TorusSolidOpen cx cy cz R r) := by
  intro p
  let dx := p.1 - cx; let dy := p.2.1 - cy; let dz := p.2.2 - cz
  let ρ := cSqrt (dx * dx + dy * dy)
  have hρnn : (0 : CReal) ≤ ρ := cSqrt_nonneg _
  have hρSq : ρ * ρ = dx * dx + dy * dy :=
    cSqrt_mul_self (CReal.add_nonneg (CReal.sq_nonneg dx) (CReal.sq_nonneg dy))
  constructor
  · rintro ⟨δ, hδ, hball⟩
    have hSelf := (torusQuartic_sign_iff_polar hr hrR p).1.mp (hball p (cReal_ball_self hδ))
    apply (torusQuartic_sign_iff_polar hr hrR p).2.1.mpr
    refine ⟨hSelf, fun heq => ?_⟩
    -- Push radially outward in the tube cross-section by δ/2 along (ρ - R, dz) / r
    have hρGe : R - r ≤ ρ := by
      have h := cReal_le_of_sq_le_sq hr.1 (show (ρ - R) * (ρ - R) ≤ r * r by
        have := CReal.sq_nonneg dz; grind)
      grind
    have hρPos : (0 : CReal) < ρ := by grind
    let step := δ / ((2 : CReal) * r)
    have hstepPos : (0 : CReal) < step := cReal_div_pos hδ (by grind)
    have hstepR : step * r = δ / (2 : CReal) := by
      dsimp only [step]
      have hcan := cReal_div_cancel_right (a := δ) (show (2 : CReal) * r ≠ 0 by grind)
      have h2can := cReal_div_cancel_right (a := δ) (show (2 : CReal) ≠ 0 by grind)
      grind
    have hsq : (δ / (2 : CReal)) * (δ / (2 : CReal)) < δ * δ := by
      have hlt : δ / (2 : CReal) < δ := by grind
      have h1 := CReal.mul_lt_mul_of_pos_right hlt (cReal_half_pos hδ)
      have h2 := CReal.mul_lt_mul_of_pos_left hlt hδ; grind
    -- Wait: choose step' := min(step, (R - r)/(2 * r)) so new radial coordinate ρ' > 0!
    let lam1 := δ / ((2 : CReal) * r)
    let lam2 := (R - r) / ((2 : CReal) * r)
    have hlam1 : (0 : CReal) < lam1 := hstepPos
    have hlam2 : (0 : CReal) < lam2 := cReal_div_pos (by grind) (by grind)
    obtain ⟨lam, hlamPos, hlamLe1, hlamLe2⟩ := exists_min2_pos_cb hlam1 hlam2
    let ρ' := ρ + lam * (ρ - R)
    have hρ'Pos : (0 : CReal) < ρ' := by
      dsimp only [ρ']
      have h1 : lam * r ≤ (R - r) / (2 : CReal) := by
        have hle := CReal.mul_le_mul_of_nonneg_right hlamLe2 hr.1
        have hcan : lam2 * r = (R - r) / (2 : CReal) := by
          dsimp only [lam2]
          have h1 := cReal_div_cancel_right (a := R - r) (show (2 : CReal) * r ≠ 0 by grind)
          have h2 := cReal_div_cancel_right (a := R - r) (show (2 : CReal) ≠ 0 by grind)
          grind
        rwa [hcan] at hle
      have hρB := cReal_le_of_sq_le_sq hr.1 (show (ρ - R) * (ρ - R) ≤ r * r by
        have := CReal.sq_nonneg dz; grind)
      have h2 : -(lam * r) ≤ lam * (ρ - R) := by
        have := CReal.mul_le_mul_of_nonneg_left hρB.1 hlamPos.1; grind
      grind
    let q : Pt3 := (cx + (ρ' / ρ) * dx, cy + (ρ' / ρ) * dy, cz + (1 + lam) * dz)
    have hcanρ := cReal_div_cancel_right (a := ρ') hρPos.2.symm
    have hqBall : Ball p δ q := by
      unfold Ball
      have hdxq : p.1 - q.1 = -(lam * (ρ - R) / ρ) * dx := by
        dsimp only [q, ρ', dx]
        have h1 : ρ' / ρ - 1 = lam * (ρ - R) / ρ := by
          dsimp only [ρ']; rw [CReal.div_eq_mul_inv, CReal.div_eq_mul_inv]
          have hcan := CReal.mul_inv_cancel hρPos.2.symm; grind
        grind
      have hdyq : p.2.1 - q.2.1 = -(lam * (ρ - R) / ρ) * dy := by
        dsimp only [q, ρ', dy]
        have h1 : ρ' / ρ - 1 = lam * (ρ - R) / ρ := by
          dsimp only [ρ']; rw [CReal.div_eq_mul_inv, CReal.div_eq_mul_inv]
          have hcan := CReal.mul_inv_cancel hρPos.2.symm; grind
        grind
      have hdist : distSq p q = (lam * r) * (lam * r) := by
        unfold distSq; rw [hdxq, hdyq]
        have hdzq : p.2.2 - q.2.2 = -(lam * dz) := by dsimp only [q, dz]; grind
        rw [hdzq]
        have hcanL := cReal_div_cancel_right (a := lam * (ρ - R)) hρPos.2.symm
        calc
          -(lam * (ρ - R) / ρ) * dx * (-(lam * (ρ - R) / ρ) * dx) +
              -(lam * (ρ - R) / ρ) * dy * (-(lam * (ρ - R) / ρ) * dy) +
              -(lam * dz) * -(lam * dz)
              = (lam * (ρ - R) / ρ) * (lam * (ρ - R) / ρ) * (dx * dx + dy * dy) +
                  (lam * dz) * (lam * dz) := by grind
          _ = ((lam * (ρ - R) / ρ) * ρ) * ((lam * (ρ - R) / ρ) * ρ) +
                (lam * dz) * (lam * dz) := by rw [← hρSq]; grind
          _ = (lam * (ρ - R)) * (lam * (ρ - R)) + (lam * dz) * (lam * dz) := by rw [hcanL]
          _ = (lam * lam) * ((ρ - R) * (ρ - R) + dz * dz) := by grind
          _ = (lam * lam) * (r * r) := by
                have hrr : (ρ - R) * (ρ - R) + dz * dz = r * r := by grind
                rw [hrr]
          _ = (lam * r) * (lam * r) := by grind
      rw [hdist]
      have hlamr : lam * r ≤ δ / (2 : CReal) := by
        have := CReal.mul_le_mul_of_nonneg_right hlamLe1 hr.1
        dsimp only [lam1] at this; rwa [hstepR] at this
      have hsqLe := cReal_sq_le_sq_of_nonneg (CReal.mul_nonneg hlamPos.1 hr.1) hlamr
      grind
    have hqPol := (torusQuartic_sign_iff_polar hr hrR q).1.mp (hball q hqBall)
    have hqρ : cSqrt ((q.1 - cx) * (q.1 - cx) + (q.2.1 - cy) * (q.2.1 - cy)) = ρ' := by
      have hqSq : (q.1 - cx) * (q.1 - cx) + (q.2.1 - cy) * (q.2.1 - cy) = ρ' * ρ' := by
        dsimp only [q]
        calc
          (cx + ρ' / ρ * dx - cx) * (cx + ρ' / ρ * dx - cx) +
              (cy + ρ' / ρ * dy - cy) * (cy + ρ' / ρ * dy - cy)
              = (ρ' / ρ) * (ρ' / ρ) * (dx * dx + dy * dy) := by grind
          _ = ((ρ' / ρ) * ρ) * ((ρ' / ρ) * ρ) := by rw [← hρSq]; grind
          _ = ρ' * ρ' := by rw [hcanρ]
      rw [hqSq]; exact cSqrt_sq_eq_self hρ'Pos.1
    rw [hqρ] at hqPol
    have hqExp : (ρ' - R) * (ρ' - R) + (q.2.2 - cz) * (q.2.2 - cz) =
        ((1 + lam) * (1 + lam)) * (r * r) := by
      have h1 : ρ' - R = (1 + lam) * (ρ - R) := by dsimp only [ρ']; grind
      have h2 : q.2.2 - cz = (1 + lam) * dz := by dsimp only [q]; grind
      rw [h1, h2]
      have h3 : (ρ - R) * (ρ - R) + dz * dz = r * r := by grind
      calc
        _ = ((1 + lam) * (1 + lam)) * ((ρ - R) * (ρ - R) + dz * dz) := by grind
        _ = ((1 + lam) * (1 + lam)) * (r * r) := by rw [h3]
    have h1l : (1 : CReal) < (1 + lam) * (1 + lam) := by have := CReal.sq_nonneg lam; grind
    have hgt := CReal.mul_lt_mul_of_pos_right h1l (cReal_mul_pos hr hr)
    grind
  · intro hOpen
    have hpolLt := (torusQuartic_sign_iff_polar hr hrR p).2.1.mp hOpen
    let d := cSqrt ((ρ - R) * (ρ - R) + dz * dz)
    have hdnn : (0 : CReal) ≤ d := cSqrt_nonneg _
    have hdSq : d * d = (ρ - R) * (ρ - R) + dz * dz :=
      cSqrt_mul_self (CReal.add_nonneg (CReal.sq_nonneg _) (CReal.sq_nonneg _))
    have hdLtr : d < r := (cReal_lt_of_sq_lt_sq hr (by rw [hdSq]; grind)).2
    let δ := r - d
    have hδPos : (0 : CReal) < δ := by grind
    refine ⟨δ, hδPos, fun q hqBall => ?_⟩
    apply (torusQuartic_sign_iff_polar hr hrR q).1.mpr
    let qdx := q.1 - cx; let qdy := q.2.1 - cy; let qdz := q.2.2 - cz
    let ρq := cSqrt (qdx * qdx + qdy * qdy)
    have hρqnn : (0 : CReal) ≤ ρq := cSqrt_nonneg _
    have hρqSq : ρq * ρq = qdx * qdx + qdy * qdy :=
      cSqrt_mul_self (CReal.add_nonneg (CReal.sq_nonneg qdx) (CReal.sq_nonneg qdy))
    have h2dIneq : (ρq - ρ) * (ρq - ρ) ≤ (qdx - dx) * (qdx - dx) + (qdy - dy) * (qdy - dy) := by
      have hcs : (dx * qdx + dy * qdy) * (dx * qdx + dy * qdy) ≤ (ρ * ρq) * (ρ * ρq) := by
        have hlag := CReal.sq_nonneg (dx * qdy - dy * qdx)
        have hprod : (dx * dx + dy * dy) * (qdx * qdx + qdy * qdy) = (ρ * ρq) * (ρ * ρq) := by
          rw [← hρSq, ← hρqSq]; grind
        grind
      have hdot : dx * qdx + dy * qdy ≤ ρ * ρq :=
        (cReal_le_of_sq_le_sq (CReal.mul_nonneg hρnn hρqnn) hcs).2
      have h1 : (qdx - dx) * (qdx - dx) + (qdy - dy) * (qdy - dy) =
          ρ * ρ + ρq * ρq - (2 : CReal) * (dx * qdx + dy * qdy) := by
        rw [hρSq, hρqSq]; grind
      rw [h1]; grind
    have hTubeLt : (ρq - ρ) * (ρq - ρ) + (qdz - dz) * (qdz - dz) < δ * δ := by
      unfold Ball distSq at hqBall; dsimp only [dx, dy, dz, qdx, qdy, qdz] at h2dIneq ⊢; grind
    have hcs2 : ((ρ - R) * (ρq - ρ) + dz * (qdz - dz)) *
        ((ρ - R) * (ρq - ρ) + dz * (qdz - dz)) ≤ (d * δ) * (d * δ) := by
      have hlag := CReal.sq_nonneg ((ρ - R) * (qdz - dz) - dz * (ρq - ρ))
      have h1 : (d * d) * ((ρq - ρ) * (ρq - ρ) + (qdz - dz) * (qdz - dz)) ≤ (d * d) * (δ * δ) :=
        CReal.mul_le_mul_of_nonneg_left hTubeLt.1 (CReal.sq_nonneg d)
      have h2 : ((ρ - R) * (ρ - R) + dz * dz) *
          ((ρq - ρ) * (ρq - ρ) + (qdz - dz) * (qdz - dz)) ≤ (d * d) * (δ * δ) := by
        rw [← hdSq]; exact h1
      grind
    have hdot2 : (ρ - R) * (ρq - ρ) + dz * (qdz - dz) ≤ d * δ :=
      (cReal_le_of_sq_le_sq (CReal.mul_nonneg hdnn hδPos.1) hcs2).2
    have hexp : (ρq - R) * (ρq - R) + qdz * qdz =
        ((ρ - R) * (ρ - R) + dz * dz) + (2 : CReal) * ((ρ - R) * (ρq - ρ) + dz * (qdz - dz)) +
        ((ρq - ρ) * (ρq - ρ) + (qdz - dz) * (qdz - dz)) := by grind
    have hsum : d + δ = r := by dsimp only [δ]; grind
    have hsqEq : (d + δ) * (d + δ) = r * r := by rw [hsum]
    change (ρq - R) * (ρq - R) + qdz * qdz - r * r ≤ 0
    rw [hexp, ← hdSq]; grind

/-- **Torus Regular-Closedness (`IsRegularClosed`).** -/
public theorem torusSolidSet3_isRegularClosed {cx cy cz R r : CReal}
    (hr : (0 : CReal) < r) (hrR : r < R) :
    IsRegularClosed (TorusSolidSet3 cx cy cz R r) := by
  intro p
  constructor
  · intro hp ε hε
    let dx := p.1 - cx; let dy := p.2.1 - cy; let dz := p.2.2 - cz
    let ρ := cSqrt (dx * dx + dy * dy)
    have hρSq : ρ * ρ = dx * dx + dy * dy :=
      cSqrt_mul_self (CReal.add_nonneg (CReal.sq_nonneg dx) (CReal.sq_nonneg dy))
    have hpol := (torusQuartic_sign_iff_polar hr hrR p).1.mp hp
    have hρGe : R - r ≤ ρ := by
      have h := cReal_le_of_sq_le_sq hr.1 (show (ρ - R) * (ρ - R) ≤ r * r by
        have := CReal.sq_nonneg dz; grind)
      grind
    have hρPos : (0 : CReal) < ρ := by grind
    let cTube : Pt3 := (cx + (R / ρ) * dx, cy + (R / ρ) * dy, cz)
    have hcanR := cReal_div_cancel_right (a := R) hρPos.2.symm
    have hcOpen : TorusSolidOpen cx cy cz R r cTube := by
      apply (torusQuartic_sign_iff_polar hr hrR cTube).2.1.mpr
      have hcρ :
          cSqrt ((cTube.1 - cx) * (cTube.1 - cx) + (cTube.2.1 - cy) * (cTube.2.1 - cy)) = R := by
        have hsq :
            (cTube.1 - cx) * (cTube.1 - cx) + (cTube.2.1 - cy) * (cTube.2.1 - cy) = R * R := by
          dsimp only [cTube]
          calc
            (cx + R / ρ * dx - cx) * (cx + R / ρ * dx - cx) +
                (cy + R / ρ * dy - cy) * (cy + R / ρ * dy - cy)
                = (R / ρ) * (R / ρ) * (dx * dx + dy * dy) := by grind
            _ = ((R / ρ) * ρ) * ((R / ρ) * ρ) := by rw [← hρSq]; grind
            _ = R * R := by rw [hcanR]
        rw [hsq]; exact cSqrt_sq_eq_self (by grind)
      rw [hcρ]; dsimp only [cTube]; have := cReal_mul_pos hr hr; grind
    by_cases hpc : distSq p cTube = 0
    · have heq := cReal_distSq_eq_zero_iff.mp hpc
      exact ⟨cTube, by rw [heq]; exact cReal_ball_self hε,
        (torusSolidSet3_interior_eq hr hrR cTube).mpr hcOpen⟩
    · have hDpos : (0 : CReal) < distSq p cTube :=
        ⟨cReal_distSq_nonneg p cTube, fun h => hpc h.symm⟩
      let D := distSq p cTube
      let t1 : CReal := (1 : CReal) / (2 : CReal)
      let t2 : CReal := (ε * ε) / ((2 : CReal) * D)
      have ht1 : (0 : CReal) < t1 := cReal_half_pos CReal.zero_lt_one
      have h2D : (0 : CReal) < (2 : CReal) * D := cReal_mul_pos (by grind) hDpos
      have ht2 : (0 : CReal) < t2 := cReal_div_pos (cReal_mul_pos hε hε) h2D
      obtain ⟨t, htPos, htle1, htle2⟩ := exists_min2_pos_cb ht1 ht2
      have htLt1 : t < 1 := by dsimp only [t1] at htle1; grind
      let q : Pt3 := ((1 - t) * p.1 + t * cTube.1, (1 - t) * p.2.1 + t * cTube.2.1,
        (1 - t) * p.2.2 + t * cz)
      let ρq := (1 - t) * ρ + t * R
      have h1tPos : (0 : CReal) < 1 - t := by grind
      have hρqPos : (0 : CReal) < ρq := by
        dsimp only [ρq]
        have h1 := cReal_mul_pos h1tPos hρPos
        have h2 := cReal_mul_pos htPos (show (0 : CReal) < R by grind); grind
      have hqρ : cSqrt ((q.1 - cx) * (q.1 - cx) + (q.2.1 - cy) * (q.2.1 - cy)) = ρq := by
        have hsq : (q.1 - cx) * (q.1 - cx) + (q.2.1 - cy) * (q.2.1 - cy) = ρq * ρq := by
          dsimp only [q, cTube, ρq]
          have h1 : (1 - t) * p.1 + t * (cx + R / ρ * dx) - cx = ((1 - t) + t * (R / ρ)) * dx := by
            dsimp only [dx]; grind
          have h2 : (1 - t) * p.2.1 + t * (cy + R / ρ * dy) - cy =
              ((1 - t) + t * (R / ρ)) * dy := by
            dsimp only [dy]; grind
          rw [h1, h2]
          calc
            _ = (((1 - t) + t * (R / ρ)) * ((1 - t) + t * (R / ρ))) *
                  (dx * dx + dy * dy) := by grind
            _ = (((1 - t) + t * (R / ρ)) * ρ) * (((1 - t) + t * (R / ρ)) * ρ) := by
              rw [← hρSq]; grind
            _ = ((1 - t) * ρ + t * R) * ((1 - t) * ρ + t * R) := by
                  have hs : ((1 - t) + t * (R / ρ)) * ρ = (1 - t) * ρ + t * R := by
                    calc
                      _ = (1 - t) * ρ + t * ((R / ρ) * ρ) := by grind
                      _ = (1 - t) * ρ + t * R := by rw [hcanR]
                  rw [hs]
        rw [hsq]; exact cSqrt_sq_eq_self hρqPos.1
      have hqOpen : TorusSolidOpen cx cy cz R r q := by
        apply (torusQuartic_sign_iff_polar hr hrR q).2.1.mpr
        rw [hqρ]
        have hfac : (ρq - R) * (ρq - R) + (q.2.2 - cz) * (q.2.2 - cz) =
            ((1 - t) * (1 - t)) * ((ρ - R) * (ρ - R) + dz * dz) := by
          dsimp only [ρq, q, dz]; grind
        rw [hfac]
        have h1tSq : (1 - t) * (1 - t) < 1 := by
          have := cReal_sq_lt_sq_of_nonneg h1tPos.1 (by grind : 1 - t < 1); grind
        have h1 := CReal.mul_le_mul_of_nonneg_left
          (show (ρ - R) * (ρ - R) + dz * dz ≤ r * r by grind)
          (CReal.sq_nonneg (1 - t))
        have h2 := CReal.mul_lt_mul_of_pos_right h1tSq (cReal_mul_pos hr hr)
        grind
      have hqBall : Ball p ε q := by
        unfold Ball
        have hdist : distSq p q = (t * t) * D := by
          dsimp only [D, q, cTube]; unfold distSq; simp only; grind
        rw [hdist]
        have htSqLe : t * t ≤ t := by
          have := CReal.mul_le_mul_of_nonneg_left htLt1.1 htPos.1; grind
        have h1 := CReal.mul_le_mul_of_nonneg_right (CReal.le_trans htSqLe htle2) hDpos.1
        have ht2D : t2 * D = (ε * ε) / (2 : CReal) := by
          dsimp only [t2]
          have hcan1 := cReal_div_cancel_right (a := ε * ε) h2D.2.symm
          have hcan2 := cReal_div_cancel_right (a := ε * ε) (show (2 : CReal) ≠ 0 by grind)
          have hmul : ((2 : CReal) * D) * ((ε * ε) / ((2 : CReal) * D) * D -
              (ε * ε) / (2 : CReal)) = 0 := by
            calc
              _ = ((ε * ε) / ((2 : CReal) * D) * ((2 : CReal) * D)) * D -
                    ((ε * ε) / (2 : CReal) * (2 : CReal)) * D := by grind
              _ = 0 := by rw [hcan1, hcan2]; grind
          rcases CReal.mul_eq_zero_iff.mp hmul with h0 | h0
          · exact absurd h0 h2D.2.symm
          · exact CReal.sub_eq_zero_iff.mp h0
        have hε2lt : (ε * ε) / (2 : CReal) < ε * ε := by
          have := cReal_mul_pos hε hε; grind
        rw [ht2D] at h1; grind
      exact ⟨q, hqBall, (torusSolidSet3_interior_eq hr hrR q).mpr hqOpen⟩
  · intro hp
    apply torusSolidSet3_isClosed3 hr hrR p
    intro ε hε
    obtain ⟨q, hq, ⟨δ, hδ, hsub⟩⟩ := hp ε hε
    exact ⟨q, hq, hsub q (cReal_ball_self hδ)⟩

/-- **Torus Boundary Characterization (`Boundary (TorusSolidSet3) = TorusSolidBnd`).** -/
public theorem torusSolidSet3_boundary_eq {cx cy cz R r : CReal}
    (hr : (0 : CReal) < r) (hrR : r < R) :
    SetEq3 (Boundary (TorusSolidSet3 cx cy cz R r)) (TorusSolidBnd cx cy cz R r) := by
  intro p
  constructor
  · rintro ⟨hclIn, hclOut⟩
    have hin : torusQuartic cx cy cz R r p ≤ 0 := torusSolidSet3_isClosed3 hr hrR p hclIn
    apply Classical.byContradiction; intro hne
    obtain ⟨ε, hε, hball⟩ := (torusSolidSet3_interior_eq hr hrR p).mpr ⟨hin, hne⟩
    obtain ⟨q, hq, hnq⟩ := hclOut ε hε
    exact hnq (hball q hq)
  · intro hEq
    refine ⟨fun ε hε => ⟨p, cReal_ball_self hε,
      by unfold TorusSolidSet3; rw [hEq]; exact CReal.le_refl _⟩,
      fun ε hε => ?_⟩
    -- Use interior_eq contrapositive! If all q ∈ Ball p ε were in TorusSolidSet3, then p ∈ Interior
    apply Classical.byContradiction; intro hAll
    have hInt : Interior (TorusSolidSet3 cx cy cz R r) p :=
      ⟨ε, hε, fun q hq => Classical.byContradiction fun hnq => hAll ⟨q, hq, hnq⟩⟩
    have hLt : torusQuartic cx cy cz R r p < 0 := (torusSolidSet3_interior_eq hr hrR p).mp hInt
    rw [hEq] at hLt; exact hLt.2 rfl

/-- **Exact Torus 16-Patch Boundary Equivalence
(`GeomBoundary torusBRepRef = Boundary TorusSolidSet3`).** -/
public theorem torusBRepRef_geomBoundary_eq {cx cy cz R r : CReal}
    (hr : (0 : CReal) < r) (hrR : r < R) :
    SetEq3 (GeomBoundary (torusBRepRef cx cy cz R r)) (Boundary (TorusSolidSet3 cx cy cz R r)) := by
  apply setEq3_trans _ (setEq3_symm (torusSolidSet3_boundary_eq hr hrR))
  intro p
  constructor
  · rintro ⟨s, hs, f, hf, u, v, _, _, _, _, _, hev⟩
    simp only [torusBRepRef, List.mem_singleton] at hs; subst hs
    simp only [torusSheet, torusFaces, List.mem_flatMap, List.mem_map] at hf
    rcases hf with ⟨⟨sx, sy⟩, hsxy, ⟨sr, sz⟩, hsrsz, rfl⟩
    dsimp only [torusFace] at hev; rw [← hev]
    have hsx : sx = 1 ∨ sx = -1 := by simp at hsxy; rcases hsxy with h | h | h | h <;> simp [h]
    have hsy : sy = 1 ∨ sy = -1 := by simp at hsxy; rcases hsxy with h | h | h | h <;> simp [h]
    have hsr : sr = 1 ∨ sr = -1 := by simp at hsrsz; rcases hsrsz with h | h | h | h <;> simp [h]
    have hsz : sz = 1 ∨ sz = -1 := by simp at hsrsz; rcases hsrsz with h | h | h | h <;> simp [h]
    exact torusPatch_on_quartic hsx hsy hsr hsz u v
  · intro hBnd
    let dx := p.1 - cx; let dy := p.2.1 - cy; let dz := p.2.2 - cz
    let ρ := cSqrt (dx * dx + dy * dy)
    have hρSq : ρ * ρ = dx * dx + dy * dy :=
      cSqrt_mul_self (CReal.add_nonneg (CReal.sq_nonneg dx) (CReal.sq_nonneg dy))
    have hpol : (ρ - R) * (ρ - R) + dz * dz = r * r := by
      have := (torusQuartic_sign_iff_polar hr hrR p).2.2.mp hBnd; grind
    have hρGe : R - r ≤ ρ := by
      have h := cReal_le_of_sq_le_sq hr.1 (show (ρ - R) * (ρ - R) ≤ r * r by
        have := CReal.sq_nonneg dz; grind)
      grind
    have hρPos : (0 : CReal) < ρ := by grind
    have chooseSign : ∀ x : CReal, ∃ s : CReal, (s = 1 ∨ s = -1) ∧ (0 : CReal) ≤ s * x := fun x =>
      (CReal.le_total 0 x).elim (fun h => ⟨1, Or.inl rfl, by grind⟩)
        (fun h => ⟨-1, Or.inr rfl, by grind⟩)
    obtain ⟨sx, hsx, hxd⟩ := chooseSign dx
    obtain ⟨sy, hsy, hyd⟩ := chooseSign dy
    obtain ⟨sr, hsr, hrd⟩ := chooseSign (ρ - R)
    obtain ⟨sz, hsz, hzd⟩ := chooseSign dz
    have hsx2 : sx * sx = 1 := by rcases hsx with rfl | rfl <;> grind
    have hsy2 : sy * sy = 1 := by rcases hsy with rfl | rfl <;> grind
    have hsr2 : sr * sr = 1 := by rcases hsr with rfl | rfl <;> grind
    have hsz2 : sz * sz = 1 := by rcases hsz with rfl | rfl <;> grind
    obtain ⟨u, hu0, hu1, hcu, hsu⟩ := stereo_first_quadrant_surj hρPos hxd hyd (by
      have h1 : (sx * dx) * (sx * dx) = (sx * sx) * (dx * dx) := by grind
      have h2 : (sy * dy) * (sy * dy) = (sy * sy) * (dy * dy) := by grind
      rw [h1, h2, hsx2, hsy2]; grind)
    obtain ⟨v, hv0, hv1, hcv, hsv⟩ := stereo_first_quadrant_surj hr hrd hzd (by
      have h1 : (sr * (ρ - R)) * (sr * (ρ - R)) = (sr * sr) * ((ρ - R) * (ρ - R)) := by grind
      have h2 : (sz * dz) * (sz * dz) = (sz * sz) * (dz * dz) := by grind
      rw [h1, h2, hsr2, hsz2]; grind)
    refine ⟨torusSheet cx cy cz R r, by simp [torusBRepRef],
      torusFace cx cy cz R r sx sy sr sz, ?_, u, v, hu0, hu1, hv0, hv1, trivial, ?_⟩
    · simp only [torusSheet, torusFaces, List.mem_flatMap, List.mem_map]
      refine ⟨(sx, sy), ?_, (sr, sz), ?_, rfl⟩
      · rcases hsx with rfl | rfl <;> rcases hsy with rfl | rfl <;> simp
      · rcases hsr with rfl | rfl <;> rcases hsz with rfl | rfl <;> simp
    · dsimp only [torusFace]; rw [torusPatch_eval]
      have hρv : R + sr * r * stereoCos v = ρ := by
        calc
          R + sr * r * stereoCos v = R + sr * (r * stereoCos v) := by grind
          _ = R + sr * (sr * (ρ - R)) := by rw [hcv]
          _ = R + (sr * sr) * (ρ - R) := by grind
          _ = ρ := by rw [hsr2]; grind
      rw [hρv]
      have hxEq : sx * ρ * stereoCos u = dx := by
        calc
          sx * ρ * stereoCos u = sx * (ρ * stereoCos u) := by grind
          _ = sx * (sx * dx) := by rw [hcu]
          _ = (sx * sx) * dx := by grind
          _ = dx := by rw [hsx2]; grind
      have hyEq : sy * ρ * stereoSin u = dy := by
        calc
          sy * ρ * stereoSin u = sy * (ρ * stereoSin u) := by grind
          _ = sy * (sy * dy) := by rw [hsu]
          _ = (sy * sy) * dy := by grind
          _ = dy := by rw [hsy2]; grind
      have hzEq : sz * r * stereoSin v = dz := by
        calc
          sz * r * stereoSin v = sz * (r * stereoSin v) := by grind
          _ = sz * (sz * dz) := by rw [hsv]
          _ = (sz * sz) * dz := by grind
          _ = dz := by rw [hsz2]; grind
      dsimp only [dx, dy, dz] at hxEq hyEq hzEq
      exact Prod.ext (by grind) (Prod.ext (by grind) (by grind))

/-- **Exact Torus Control-Net AABB Enclosure (`CtrlInBox`):** all 16 bidegree-`(2, 2)` patches have
strictly positive weights `{1, 2, 4}` and control nets inside `torusBox3Rat cx cy cz R r`! -/
public theorem torusBRepRef_ctrlInBox {cx cy cz R r : Rat} (hr : 0 < r) (hrR : r < R) :
    let b := torusBox3Rat cx cy cz R r
    ∀ s ∈ (torusBRepRef (CReal.ofRat cx) (CReal.ofRat cy) (CReal.ofRat cz)
        (CReal.ofRat R) (CReal.ofRat r)).sheets,
      ∀ f ∈ s.faces, f.patch.PosWeights ∧ f.patch.CtrlInBox b := by
  intro b s hs f hf
  simp only [torusBRepRef, List.mem_singleton] at hs; subst hs
  simp only [torusSheet, torusFaces, List.mem_flatMap, List.mem_map] at hf
  rcases hf with ⟨⟨sx, sy⟩, hsxy, ⟨sr, sz⟩, hsrsz, rfl⟩
  have hsx : sx = 1 ∨ sx = -1 := by simp at hsxy; rcases hsxy with h | h | h | h <;> simp [h]
  have hsy : sy = 1 ∨ sy = -1 := by simp at hsxy; rcases hsxy with h | h | h | h <;> simp [h]
  have hsr : sr = 1 ∨ sr = -1 := by simp at hsrsz; rcases hsrsz with h | h | h | h <;> simp [h]
  have hsz : sz = 1 ∨ sz = -1 := by simp at hsrsz; rcases hsrsz with h | h | h | h <;> simp [h]
  have hrC : (0 : CReal) < CReal.ofRat r := (CReal.ofRat_lt_iff 0 r).mpr hr
  have hrRC : CReal.ofRat r < CReal.ofRat R := (CReal.ofRat_lt_iff r R).mpr hrR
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
  refine ⟨fun i j _ _ => cReal_mul_pos (hWpos i) (hWpos j), fun i j _ _ => ?_⟩
  simp only [torusFace, torusPatch, InBox3, b, torusBox3Rat]
  rw [CReal.ofRat_sub, CReal.ofRat_add, CReal.ofRat_add, CReal.ofRat_sub, CReal.ofRat_add,
      CReal.ofRat_add, CReal.ofRat_sub, CReal.ofRat_add]
  have hρj : (0 : CReal) ≤ CReal.ofRat R + sr * CReal.ofRat r * stereoCx j ∧
      CReal.ofRat R + sr * CReal.ofRat r * stereoCx j ≤ CReal.ofRat R + CReal.ofRat r := by
    rcases hsr with rfl | rfl <;> rcases hCx01 j with hj | hj <;> (rw [hj]; grind)
  have hScale : ∀ (sg a v : CReal), (sg = 1 ∨ sg = -1) → (a = 0 ∨ a = 1) →
      (0 : CReal) ≤ v → v ≤ CReal.ofRat R + CReal.ofRat r →
      -(CReal.ofRat R + CReal.ofRat r) ≤ sg * a * v ∧
        sg * a * v ≤ CReal.ofRat R + CReal.ofRat r := by
    intro sg a v hsg ha hv0 hv1
    rcases hsg with rfl | rfl <;> rcases ha with rfl | rfl <;> grind
  have hxB := hScale sx (stereoCx i) _ hsx (hCx01 i) hρj.1 hρj.2
  have hyB := hScale sy (stereoSy i) _ hsy (hSy01 i) hρj.1 hρj.2
  have hzB : -(CReal.ofRat r) ≤ sz * CReal.ofRat r * stereoSy j ∧
      sz * CReal.ofRat r * stereoSy j ≤ CReal.ofRat r := by
    rcases hsz with rfl | rfl <;> rcases hSy01 j with hj | hj <;> (rw [hj]; grind)
  exact ⟨by grind, by grind, by grind, by grind, by grind, by grind⟩

/-- 31-node multi-level binary AABB `BvhTree` covering all 16 stereographic `(2, 2)` faces of a
genus-1 torus! -/
@[expose] public noncomputable def torusFaceBvhTree
    (cx cy cz R r : CReal) (k : IvBox3Keys) : BvhTree :=
  match torusFaces cx cy cz R r with
  | f0 :: rest => bvhTreeOfFaceBoxes 0 (f0, k) (rest.map fun f => (f, k))
  | [] => .leaf k 0 (fun _ => False)

/-- **Torus 31-Node `BvhTree.LeafSound` & `hRootEnc` Discharge via `bezier_convex_hull_sound`!** -/
public theorem torusFaceBvhTree_sound {cx cy cz R r : Rat} {k : IvBox3Keys}
    (hr : 0 < r) (hrR : r < R) (hk : k.Wf)
    (hEncBox : k.toBox3Rat.xmin ≤ cx - (R + r) ∧ cx + (R + r) ≤ k.toBox3Rat.xmax ∧
               k.toBox3Rat.ymin ≤ cy - (R + r) ∧ cy + (R + r) ≤ k.toBox3Rat.ymax ∧
               k.toBox3Rat.zmin ≤ cz - r ∧ cz + r ≤ k.toBox3Rat.zmax) :
    let t := torusFaceBvhTree (CReal.ofRat cx) (CReal.ofRat cy) (CReal.ofRat cz)
      (CReal.ofRat R) (CReal.ofRat r) k
    t.LeafSound ∧ t.bbox = k ∧
    ∀ (ha : 0 < t.flatten.length) (p : Pt3),
      GeomBoundary (torusBRepRef (CReal.ofRat cx) (CReal.ofRat cy) (CReal.ofRat cz)
        (CReal.ofRat R) (CReal.ofRat r)) p →
      (t.flatten[0]'ha).pointSet p := by
  have hCtrlAll := torusBRepRef_ctrlInBox (cx := cx) (cy := cy) (cz := cz) hr hrR
    (torusSheet (CReal.ofRat cx) (CReal.ofRat cy) (CReal.ofRat cz) (CReal.ofRat R) (CReal.ofRat r))
    (by simp [torusBRepRef])
  have hBoxLift : ∀ p : Pt3, InBox3 p (torusBox3Rat cx cy cz R r) → InBox3 p k.toBox3Rat := by
    intro p hp
    unfold InBox3 torusBox3Rat at hp
    unfold InBox3
    exact ⟨CReal.le_trans ((CReal.ofRat_le_iff _ _).mpr hEncBox.1) hp.1,
           CReal.le_trans hp.2.1 ((CReal.ofRat_le_iff _ _).mpr hEncBox.2.1),
           CReal.le_trans ((CReal.ofRat_le_iff _ _).mpr hEncBox.2.2.1) hp.2.2.1,
           CReal.le_trans hp.2.2.2.1 ((CReal.ofRat_le_iff _ _).mpr hEncBox.2.2.2.1),
           CReal.le_trans ((CReal.ofRat_le_iff _ _).mpr hEncBox.2.2.2.2.1) hp.2.2.2.2.1,
           CReal.le_trans hp.2.2.2.2.2 ((CReal.ofRat_le_iff _ _).mpr hEncBox.2.2.2.2.2)⟩
  have hu : IvBox3Keys.union k k = k := by unfold IvBox3Keys.union; simp
  have hUnfold : ∃ f0 rest, torusFaces (CReal.ofRat cx) (CReal.ofRat cy) (CReal.ofRat cz)
      (CReal.ofRat R) (CReal.ofRat r) = f0 :: rest := by
    unfold torusFaces; exact ⟨_, _, rfl⟩
  rcases hUnfold with ⟨f0, rest, hEq⟩
  refine ⟨?_, ?_, ?_⟩
  · unfold torusFaceBvhTree; rw [hEq]
    apply bvhTreeOfFaceBoxes_leafSound
    intro fb hfb
    simp only [List.mem_cons, List.mem_map] at hfb
    rcases hfb with rfl | ⟨f, hf, rfl⟩
    · have ⟨hP, hC⟩ := hCtrlAll f0 (by simp [torusSheet, hEq])
      exact ⟨hk, hP, fun i j hi hj => hBoxLift _ (hC i j hi hj)⟩
    · have ⟨hP, hC⟩ := hCtrlAll f (by simp [torusSheet, hEq, hf])
      exact ⟨hk, hP, fun i j hi hj => hBoxLift _ (hC i j hi hj)⟩
  · unfold torusFaceBvhTree; rw [hEq]
    have hBboxConst : ∀ (idx : Nat) (hd : TrimmedFaceRef) (tl : List TrimmedFaceRef),
        (bvhTreeOfFaceBoxes idx (hd, k) (tl.map fun f => (f, k))).bbox = k := by
      intro idx hd tl
      induction tl generalizing idx hd with
      | nil => rfl
      | cons nxt rs ih =>
        simp only [List.map_cons, bvhTreeOfFaceBoxes, BvhTree.bbox, ih (idx + 1) nxt, hu]
    exact hBboxConst 0 f0 rest
  · unfold torusFaceBvhTree; rw [hEq]
    apply bvhTree_rootEnc_of_faces
    intro s hs f hf
    simp only [torusBRepRef, List.mem_singleton] at hs; subst hs
    simp only [torusSheet, hEq, List.mem_cons] at hf
    refine ⟨k, ?_⟩
    rcases hf with rfl | hrest
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (List.mem_map.mpr ⟨f, hrest, rfl⟩)

/-- **Exact Degree-4 Quartic Ray-Torus Parity & 4-Root Horizontal Chord (`<= std3`):**
1. **Inside (`torusQuartic < 0`):** the vertical `+Z` ray `(p.1, p.2.1, p.2.2 + t)` has a
   **UNIQUE** positive root `t0 > 0` of the degree-4 quartic `torusQuartic = 0` (odd parity = `1`).
2. **Outside Miss (`(ρ - R)² > r²`):** the vertical `+Z` ray has **0** roots of the degree-4
   quartic for ALL `t ∈ ℝ` (even parity = `0`).
3. **Outside Secant (`(ρ - R)² < r²`, `p.2.2 < cz`, outside torus):** the vertical `+Z` ray has
   exactly **2** distinct positive roots `0 < t1 < t2` of the degree-4 quartic (even parity = `2`).
4. **4-Root Horizontal `+X` Chord:** along `(cx + t, cy, cz)`, the degree-4 quartic factors
   identically as `(t - (R+r))(t - (R-r))(t + (R-r))(t + (R+r))` with 4 distinct real roots! -/
public theorem torus_quartic_ray_parity {cx cy cz R r : CReal}
    (hr : (0 : CReal) < r) (hrR : r < R) (p : Pt3) :
    let ρ := cSqrt ((p.1 - cx) * (p.1 - cx) + (p.2.1 - cy) * (p.2.1 - cy))
    (TorusSolidOpen cx cy cz R r p →
      ∃ t0 : CReal, (0 : CReal) < t0 ∧
        TorusSolidBnd cx cy cz R r (p.1, p.2.1, p.2.2 + t0) ∧
        ∀ t : CReal, (0 : CReal) < t →
          TorusSolidBnd cx cy cz R r (p.1, p.2.1, p.2.2 + t) → t = t0) ∧
    (r * r < (ρ - R) * (ρ - R) →
      ∀ t : CReal, (0 : CReal) < torusQuartic cx cy cz R r (p.1, p.2.1, p.2.2 + t)) ∧
    (¬ TorusSolidSet3 cx cy cz R r p → p.2.2 < cz → (ρ - R) * (ρ - R) < r * r →
      ∃ t1 t2 : CReal, (0 : CReal) < t1 ∧ t1 < t2 ∧
        ∀ t : CReal, ((0 : CReal) < t ∧ TorusSolidBnd cx cy cz R r (p.1, p.2.1, p.2.2 + t)) ↔
          t = t1 ∨ t = t2) ∧
    (∀ t : CReal, torusQuartic cx cy cz R r (cx + t, cy, cz) =
      (t - (R + r)) * (t - (R - r)) * (t + (R - r)) * (t + (R + r))) := by
  intro ρ
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro hOpen
    have hCneg : (ρ - R) * (ρ - R) + (p.2.2 - cz) * (p.2.2 - cz) - r * r < 0 :=
      (torusQuartic_sign_iff_polar hr hrR p).2.1.mp hOpen
    obtain ⟨t0, ht0Pos, hRoot, _, hUniq⟩ :=
      quadRay_inside_unique_hit (A := 1) (B := p.2.2 - cz)
        (C := (ρ - R) * (ρ - R) + (p.2.2 - cz) * (p.2.2 - cz) - r * r)
        CReal.zero_lt_one hCneg
    refine ⟨t0, ht0Pos, ?_, fun t htPos hBnd => ?_⟩
    · apply (torusQuartic_sign_iff_polar hr hrR (p.1, p.2.1, p.2.2 + t0)).2.2.mpr
      dsimp only; change (ρ - R) * (ρ - R) + (p.2.2 + t0 - cz) * (p.2.2 + t0 - cz) - r * r = 0
      grind
    · have h0 := (torusQuartic_sign_iff_polar hr hrR (p.1, p.2.1, p.2.2 + t)).2.2.mp hBnd
      dsimp only at h0
      exact hUniq t htPos (by grind)
  · intro hMiss t
    rw [torusQuartic_factor_polar]
    have hpos2 := torus_outer_factor_pos (dz := p.2.2 + t - cz) hr hrR
      (cSqrt_nonneg ((p.1 - cx) * (p.1 - cx) + (p.2.1 - cy) * (p.2.1 - cy)))
    have hpos1 : (0 : CReal) < (ρ - R) * (ρ - R) + (p.2.2 + t - cz) * (p.2.2 + t - cz) - r * r := by
      have := CReal.sq_nonneg (p.2.2 + t - cz); grind
    exact cReal_mul_pos hpos1 hpos2
  · intro hOut hzLt hInTube
    have hCpos : (0 : CReal) < (ρ - R) * (ρ - R) + (p.2.2 - cz) * (p.2.2 - cz) - r * r := by
      have hnot := mt (torusQuartic_sign_iff_polar hr hrR p).1.mpr hOut
      grind
    obtain ⟨t1, t2, ht1, ht12, hIff, _, _⟩ :=
      quadRay_outside_two_hits (A := 1) (B := p.2.2 - cz)
        (C := (ρ - R) * (ρ - R) + (p.2.2 - cz) * (p.2.2 - cz) - r * r)
        CReal.zero_lt_one hCpos (by grind) (by grind)
    refine ⟨t1, t2, ht1, ht12, fun t => ?_⟩
    rw [← hIff t]
    have heq := (torusQuartic_sign_iff_polar (cx := cx) (cy := cy) (cz := cz)
      hr hrR (p.1, p.2.1, p.2.2 + t)).2.2
    dsimp only at heq
    unfold TorusSolidBnd
    rw [heq]
    constructor <;> (rintro ⟨htPos, h⟩; exact ⟨htPos, by grind⟩)
  · intro t; unfold torusQuartic; simp only; grind

/-- **Flagship Torus Corollary 1 (AABB-Separated Genus-1 Tori — 0 Open Witness Bridges):**
For ANY two AABB-separated genus-1 tori enclosed by non-overlapping finite `IvBox3Keys` and ANY
`op : BoolOp`, unconditionally discharges:
- 31-node multi-level `BvhTree` (`BvhTreeCoverWf`, `BvhNodesBoxSound`, `BvhLeafDisjCert` /
  `hBvhModels`, `hRootEncA`, `hRootEncB`),
- `RaySamplesCoverSolids` + `RaySamplesCertOk`,
- Genus-1 `WatertightSheets` (`χ = 0`), `IsRegularClosed`, `GeomBoundary = Boundary`, AND
- `MasterSoundness.brep_disjoint_boolean_cert_sound_set3`! -/
public theorem torus_separated_bvh_master_sound_set3 (op : BoolOp)
    {cxA cyA czA RA rA cxB cyB czB RB rB : Rat} {kA kB : IvBox3Keys}
    (hrA : 0 < rA) (hrRA : rA < RA) (hrB : 0 < rB) (hrRB : rB < RB)
    (hkA : kA.Wf) (hkB : kB.Wf)
    (hEncA : kA.toBox3Rat.xmin ≤ cxA - (RA + rA) ∧ cxA + (RA + rA) ≤ kA.toBox3Rat.xmax ∧
             kA.toBox3Rat.ymin ≤ cyA - (RA + rA) ∧ cyA + (RA + rA) ≤ kA.toBox3Rat.ymax ∧
             kA.toBox3Rat.zmin ≤ czA - rA ∧ czA + rA ≤ kA.toBox3Rat.zmax)
    (hEncB : kB.toBox3Rat.xmin ≤ cxB - (RB + rB) ∧ cxB + (RB + rB) ≤ kB.toBox3Rat.xmax ∧
             kB.toBox3Rat.ymin ≤ cyB - (RB + rB) ∧ cyB + (RB + rB) ≤ kB.toBox3Rat.ymax ∧
             kB.toBox3Rat.zmin ≤ czB - rB ∧ czB + rB ≤ kB.toBox3Rat.zmax)
    (hNoOv : IvBox3Keys.overlaps kA kB = false) :
    let SA := TorusSolidSet3 (CReal.ofRat cxA) (CReal.ofRat cyA) (CReal.ofRat czA)
      (CReal.ofRat RA) (CReal.ofRat rA)
    let SB := TorusSolidSet3 (CReal.ofRat cxB) (CReal.ofRat cyB) (CReal.ofRat czB)
      (CReal.ofRat RB) (CReal.ofRat rB)
    let BA := torusBRepRef (CReal.ofRat cxA) (CReal.ofRat cyA) (CReal.ofRat czA)
      (CReal.ofRat RA) (CReal.ofRat rA)
    let BB := torusBRepRef (CReal.ofRat cxB) (CReal.ofRat cyB) (CReal.ofRat czB)
      (CReal.ofRat RB) (CReal.ofRat rB)
    let SC : Set3 := match op with
      | .union => fun p => SA p ∨ SB p | .inter => fun _ => False | .diff => SA
    let BC : BRepRef := match op with
      | .union => { geomVerts := BA.geomVerts ++ BB.geomVerts, sheets := BA.sheets ++ BB.sheets }
      | .inter => { geomVerts := [], sheets := [] }
      | .diff  => BA
    let nodesA := (torusFaceBvhTree (CReal.ofRat cxA) (CReal.ofRat cyA) (CReal.ofRat czA)
      (CReal.ofRat RA) (CReal.ofRat rA) kA).flatten
    let nodesB := (torusFaceBvhTree (CReal.ofRat cxB) (CReal.ofRat cyB) (CReal.ofRat czB)
      (CReal.ofRat RB) (CReal.ofRat rB) kB).flatten
    BvhTreeCoverWf nodesA ∧ BvhTreeCoverWf nodesB ∧
    BvhNodesBoxSound nodesA ∧ BvhNodesBoxSound nodesB ∧
    BvhLeafDisjCert nodesA nodesB [mkRootLeafDisjointItem] ∧
    WatertightSheets BC ∧
    SetDisjoint3 (GeomBoundary BA) (GeomBoundary BB) ∧
    SetEq3 SC (RegOp op SA SB) := by
  intro SA SB BA BB SC BC nodesA nodesB
  have hrAC : (0 : CReal) < CReal.ofRat rA := (CReal.ofRat_lt_iff 0 rA).mpr hrA
  have hrRAC : CReal.ofRat rA < CReal.ofRat RA := (CReal.ofRat_lt_iff rA RA).mpr hrRA
  have hrBC : (0 : CReal) < CReal.ofRat rB := (CReal.ofRat_lt_iff 0 rB).mpr hrB
  have hrRBC : CReal.ofRat rB < CReal.ofRat RB := (CReal.ofRat_lt_iff rB RB).mpr hrRB
  have hRegA := torusSolidSet3_isRegularClosed
    (cx := CReal.ofRat cxA) (cy := CReal.ofRat cyA) (cz := CReal.ofRat czA) hrAC hrRAC
  have hRegB := torusSolidSet3_isRegularClosed
    (cx := CReal.ofRat cxB) (cy := CReal.ofRat cyB) (cz := CReal.ofRat czB) hrBC hrRBC
  have hRegC : IsRegularClosed SC := by
    cases op
    · exact isRegularClosed_union hRegA hRegB
    · exact isRegularClosed_empty
    · exact hRegA
  have hTopoC : WatertightSheets BC := by
    cases op
    · intro s hs; simp only [BC, List.mem_append] at hs
      rcases hs with h1 | h2
      · exact (torusBRepRef_watertight _ _ _ _ _).1 s h1
      · exact (torusBRepRef_watertight _ _ _ _ _).1 s h2
    · intro s hs; simp [BC] at hs
    · exact (torusBRepRef_watertight _ _ _ _ _).1
  have ⟨hLA, hBboxA, hRootEncA⟩ := torusFaceBvhTree_sound hrA hrRA hkA hEncA
  have ⟨hLB, hBboxB, hRootEncB⟩ := torusFaceBvhTree_sound hrB hrRB hkB hEncB
  let tA := torusFaceBvhTree (CReal.ofRat cxA) (CReal.ofRat cyA) (CReal.ofRat czA)
    (CReal.ofRat RA) (CReal.ofRat rA) kA
  let tB := torusFaceBvhTree (CReal.ofRat cxB) (CReal.ofRat cyB) (CReal.ofRat czB)
    (CReal.ofRat RB) (CReal.ofRat rB) kB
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
    have liftBox : ∀ (cx cy cz R r : Rat) (k : IvBox3Keys),
        (k.toBox3Rat.xmin ≤ cx - (R + r) ∧ cx + (R + r) ≤ k.toBox3Rat.xmax ∧
         k.toBox3Rat.ymin ≤ cy - (R + r) ∧ cy + (R + r) ≤ k.toBox3Rat.ymax ∧
         k.toBox3Rat.zmin ≤ cz - r ∧ cz + r ≤ k.toBox3Rat.zmax) →
        InBox3 p (torusBox3Rat cx cy cz R r) → InBox3 p k.toBox3Rat := fun _ _ _ _ _ _ hE hI =>
      ⟨CReal.le_trans ((CReal.ofRat_le_iff _ _).mpr hE.1) hI.1,
       CReal.le_trans hI.2.1 ((CReal.ofRat_le_iff _ _).mpr hE.2.1),
       CReal.le_trans ((CReal.ofRat_le_iff _ _).mpr hE.2.2.1) hI.2.2.1,
       CReal.le_trans hI.2.2.2.1 ((CReal.ofRat_le_iff _ _).mpr hE.2.2.2.1),
       CReal.le_trans ((CReal.ofRat_le_iff _ _).mpr hE.2.2.2.2.1) hI.2.2.2.2.1,
       CReal.le_trans hI.2.2.2.2.2 ((CReal.ofRat_le_iff _ _).mpr hE.2.2.2.2.2)⟩
    exact hBoxDisj p (liftBox _ _ _ _ _ kA hEncA (torusSolidSet3_aabb_and_hole hrA hrRA p hpA).1)
      (liftBox _ _ _ _ _ kB hEncB (torusSolidSet3_aabb_and_hole hrB hrRB p hpB).1)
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
    (torusBRepRef_geomBoundary_eq hrAC hrRAC) (torusBRepRef_geomBoundary_eq hrBC hrRBC)
    hTopoC hRootDisj hRootEncA hRootEncB hSheetMap (raySamplesCertOk_canonical op) hCover
  exact ⟨hWfA, hWfB, hSndA, hSndB, hLeafDisj, hW, hD, hEq⟩

/-- **Flagship Torus Corollary 2 (Overlapping-AABB Cylinder Threaded Through Torus Central Hole!):**
Even though the enclosing AABBs of torus `(R, r)` and coaxial cylinder `(R_cyl < R - r, z0 < z1)`
**STRICTLY OVERLAP**, the degree-4 quartic central-hole bound `(R - r)² ≤ x² + y²` proves global
disjointness `SetDisjoint3 Torus Cyl` and unconditionally discharges `MasterSoundness` (combining
genus-1 torus `χ = 0` + genus-0 cylinder `χ = 2` + curved `UvNoCrossCert.curvedDisjoint`)! -/
public theorem torus_hole_cylinder_disjoint_master_sound_set3 (op : BoolOp)
    {R r R_cyl z0 z1 : Rat}
    (hr : 0 < r) (hrR : r < R) (hRcPos : 0 < R_cyl) (hClear : R_cyl < R - r) (hz : z0 < z1) :
    let SA := TorusSolidSet3 0 0 0 (CReal.ofRat R) (CReal.ofRat r)
    let SB := CylSolidSet3 0 0 (CReal.ofRat R_cyl) (CReal.ofRat z0) (CReal.ofRat z1)
    let BA := torusBRepRef 0 0 0 (CReal.ofRat R) (CReal.ofRat r)
    let BB := cylBRepRef 0 0 (CReal.ofRat R_cyl) (CReal.ofRat z0) (CReal.ofRat z1)
    let SC : Set3 := match op with
      | .union => fun p => SA p ∨ SB p | .inter => fun _ => False | .diff => SA
    let BC : BRepRef := match op with
      | .union => { geomVerts := BA.geomVerts ++ BB.geomVerts, sheets := BA.sheets ++ BB.sheets }
      | .inter => { geomVerts := [], sheets := [] }
      | .diff  => BA
    WatertightSheets BC ∧
    SetDisjoint3 (GeomBoundary BA) (GeomBoundary BB) ∧
    SetEq3 SC (RegOp op SA SB) ∧
    (mkCurvedAnnulusUvNoCrossCert 0 ((CReal.ofRat_lt_iff 0 R_cyl).mpr hRcPos)
      ((CReal.ofRat_lt_iff R_cyl (R - r)).mpr hClear)).Holds := by
  intro SA SB BA BB SC BC
  have hrC : (0 : CReal) < CReal.ofRat r := (CReal.ofRat_lt_iff 0 r).mpr hr
  have hrRC : CReal.ofRat r < CReal.ofRat R := (CReal.ofRat_lt_iff r R).mpr hrR
  have hRcC : (0 : CReal) < CReal.ofRat R_cyl := (CReal.ofRat_lt_iff 0 R_cyl).mpr hRcPos
  have hClC : CReal.ofRat R_cyl < CReal.ofRat R - CReal.ofRat r := by
    rw [← CReal.ofRat_sub]; exact (CReal.ofRat_lt_iff R_cyl (R - r)).mpr hClear
  have hzC : CReal.ofRat z0 < CReal.ofRat z1 := (CReal.ofRat_lt_iff z0 z1).mpr hz
  have hRegA := torusSolidSet3_isRegularClosed (cx := 0) (cy := 0) (cz := 0) hrC hrRC
  have hRegB := cylSolidSet3_isRegularClosed (cx := 0) (cy := 0) hRcC hzC
  have hRegC : IsRegularClosed SC := by
    cases op
    · exact isRegularClosed_union hRegA hRegB
    · exact isRegularClosed_empty
    · exact hRegA
  have hTopoC : WatertightSheets BC := by
    cases op
    · intro s hs; simp only [BC, List.mem_append] at hs
      rcases hs with h1 | h2
      · exact (torusBRepRef_watertight _ _ _ _ _).1 s h1
      · exact cylBRepRef_watertight _ _ _ _ _ s h2
    · intro s hs; simp [BC] at hs
    · exact (torusBRepRef_watertight _ _ _ _ _).1
  have hDisjSolids : SetDisjoint3 SA SB := by
    intro p hpA hpB
    have hHole := (torusSolidSet3_aabb_and_hole (cx := 0) (cy := 0) (cz := 0) hr hrR p hpA).2
    have hCyl := hpB.1
    have hsqLt := cReal_sq_lt_sq_of_nonneg hRcC.1 hClC
    change (CReal.ofRat R - CReal.ofRat r) * (CReal.ofRat R - CReal.ofRat r) ≤
      (p.1 - 0) * (p.1 - 0) + (p.2.1 - 0) * (p.2.1 - 0) at hHole
    grind
  let dummyKey : IvBox3Keys := ⟨f64Key0, f64Key0, f64Key0, f64Key0, f64Key0, f64Key0⟩
  let nodesA := mkSingletonBvh dummyKey SA
  let nodesB := mkSingletonBvh dummyKey SB
  have hRootDisj : ∃ (ha : 0 < nodesA.length) (hb : 0 < nodesB.length),
      SetDisjoint3 (nodesA[0]'ha).pointSet (nodesB[0]'hb).pointSet :=
    ⟨by simp [nodesA, mkSingletonBvh], by simp [nodesB, mkSingletonBvh], hDisjSolids⟩
  have hRootEncA :
      ∀ (ha : 0 < nodesA.length) (p : Pt3), GeomBoundary BA p → (nodesA[0]'ha).pointSet p :=
    mkSingletonBvh_rootEnc fun p hp => by
      have hbnd := (torusBRepRef_geomBoundary_eq hrC hrRC p).mp hp
      exact torusSolidSet3_isClosed3 hrC hrRC p hbnd.1
  have hRootEncB :
      ∀ (hb : 0 < nodesB.length) (p : Pt3), GeomBoundary BB p → (nodesB[0]'hb).pointSet p :=
    mkSingletonBvh_rootEnc fun p hp => by
      have hbnd := (cylBRepRef_geomBoundary_eq hRcC hzC p).mp hp
      exact cylSolidSet3_isClosed3 hRcC p hbnd.1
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
    (torusBRepRef_geomBoundary_eq hrC hrRC) (cylBRepRef_geomBoundary_eq hRcC hzC)
    hTopoC hRootDisj hRootEncA hRootEncB hSheetMap (raySamplesCertOk_canonical op) hCover
  exact ⟨hW, hD, hEq, uvNoCrossCert_holds _⟩

/-! ## 6. `<= std3` Compile-Time Axiom Guards (`100%` of Public Decls) -/

#assert_std3 torusQuartic
#assert_std3 TorusSolidSet3
#assert_std3 TorusSolidOpen
#assert_std3 TorusSolidBnd
#assert_std3 torusBox3Rat
#assert_std3 torusQuartic_factor_polar
#assert_std3 torusQuartic_sign_iff_polar
#assert_std3 torusSolidSet3_aabb_and_hole
#assert_std3 torusPatch
#assert_std3 torusPatch_eval
#assert_std3 torusPatch_on_quartic
#assert_std3 torusQuarticOutNormal
#assert_std3 torusQuarticOutNormal_equator_signs
#assert_std3 torusFace
#assert_std3 torusFaces
#assert_std3 torus16HalfEdges
#assert_std3 torusSheet
#assert_std3 torusVerts
#assert_std3 torusBRepRef
#assert_std3 torusBRepRef_watertight
#assert_std3 torusSolidSet3_isClosed3
#assert_std3 torusSolidSet3_interior_eq
#assert_std3 torusSolidSet3_isRegularClosed
#assert_std3 torusSolidSet3_boundary_eq
#assert_std3 torusBRepRef_geomBoundary_eq
#assert_std3 torusBRepRef_ctrlInBox
#assert_std3 torusFaceBvhTree
#assert_std3 torusFaceBvhTree_sound
#assert_std3 torus_quartic_ray_parity
#assert_std3 torus_separated_bvh_master_sound_set3
#assert_std3 torus_hole_cylinder_disjoint_master_sound_set3

end LeanQbe.T.Examples.BRep.Proofs
