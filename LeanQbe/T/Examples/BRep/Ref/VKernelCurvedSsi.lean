/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Flint.Ref.Real
public import LeanQbe.T.Examples.BRep.Ref.Set3
public import LeanQbe.T.Examples.BRep.Ref.Dcel2D
public import LeanQbe.T.Examples.BRep.Ref.VKernelAlg

/-!
# Pure Mathematical Reference Model for Stage V3 Curved Analytic SSI & 2D Algebraic DCEL Producer
  (`BRep/Ref/VKernelCurvedSsi.lean`)

Zero-Mathlib, `[P-Ref]`-pure mathematical definitions (`0` theorems/lemmas, `0` C0/Spec/Proof/ISA
imports, `100%` `@[expose]`, all `CReal`/`Rat` value definitions marked `noncomputable def`,
`vkSsi*`/`VkSsi*`-prefixed for `[M7]` FQN uniqueness) for Stage V3 (`NativeBRepVKernelCurvedSsi`):
1. Exact 3D analytic surface models over `{Plane, Cylinder, Cone, Sphere, Torus}` with integer
   right-handed orthonormal frames (`U·U = V·V = W·W = s²`, `det(U, V, W) = s³`, zero `sqrt`),
   exact implicit equations `vkSsiImplicitReal`, rational stereographic / `(1,1,2)` / `(1,1,2)²`
   chart parametrizations `vkSsiChartPtReal`, and exact cleared bivariate SSI intersection
   polynomial `vkSsiProjectEvalReal` across all `25` ordered (`15` unordered) pairs.
2. Exact critical-event / critical-slab fiber decomposition models (`VkSsiCritEventModel`,
   `VkSsiCritSlabModel`, `VkSsiBranchSampleModel`, `VkSsiArcModel`) and smooth non-crossing
   monotone branch semantics (`vkSsiSlabSafe`, `vkSsiBranchesStrictlyOrdered`).
3. Exact 2D algebraic DCEL arrangement producer models (`VkSsiVert2Model`, `vkSsiAngleLt`,
   `vkSsiRightAngleLt`, `vkSsiVerticalRayJump`, `VkSsiArrangementWitness`) bridging directly to
   `Dcel2D.Dcel2DAllOk` & exact planar Euler-Poincaré `V - E + F = 1 + C`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.BRep.Ref

open LeanQbe.T.Examples.Flint.Ref

@[expose] public section

/-! ## 1. Bounds, Tags, & Analytic Surface Models (Plane/Cylinder/Cone/Sphere/Torus) -/

def vkSsiMaxCoord : Int := 65536
def vkSsiMaxCoordNat : Nat := 65536
def vkSsiMaxTan : Int := 1048576
def vkSsiMaxVerts : Nat := 4096
def vkSsiMaxArcs : Nat := 8192
def vkSsiMaxEvents : Nat := 4096

def vkSsiSurfPlane : Nat := 0
def vkSsiSurfCylinder : Nat := 1
def vkSsiSurfCone : Nat := 2
def vkSsiSurfSphere : Nat := 3
def vkSsiSurfTorus : Nat := 4

def vkSsiClassEmpty : Nat := 0
def vkSsiClassCoincident : Nat := 1
def vkSsiClassConic : Nat := 2
def vkSsiClassQuartic : Nat := 3
def vkSsiClassHigherAlg : Nat := 4

def vkSsiArcActiveFlag : Nat := 1
def vkSsiArcConicFlag : Nat := 2

/-- Pure model of 128-byte LP64 `BrepVkSsiSurf`. -/
structure VkSsiSurfModel where
  surfId     : Nat
  kind       : Nat
  frameScale : Nat
  cx         : Int
  cy         : Int
  cz         : Int
  ux         : Int
  uy         : Int
  uz         : Int
  vx         : Int
  vy         : Int
  vz         : Int
  wx         : Int
  wy         : Int
  wz         : Int
  r1         : Int
  r2         : Int
  deriving DecidableEq, Repr, Inhabited

/-- Exact `i64` coordinate bound `|v| ≤ 2^16 = 65536` (zero overflow on frame products & det). -/
def vkSsiCoordOk (v : Int) : Prop :=
  -vkSsiMaxCoord ≤ v ∧ v ≤ vkSsiMaxCoord

/-- Exact tangent/curvature bound `|v| ≤ 2^20 = 1048576` (matching `Dcel2D.dcel2dTangentBound`). -/
def vkSsiTanOk (v : Int) : Prop :=
  -vkSsiMaxTan ≤ v ∧ v ≤ vkSsiMaxTan

/-- Exact 3D integer dot product. -/
def vkSsiDot3 (a1 a2 a3 b1 b2 b3 : Int) : Int :=
  a1 * b1 + a2 * b2 + a3 * b3

/-- Exact 3×3 integer determinant `(U × V) · W`. -/
def vkSsiDet3 (ux uy uz vx vy vz wx wy wz : Int) : Int :=
  (uy * vz - uz * vy) * wx + (uz * vx - ux * vz) * wy + (ux * vy - uy * vx) * wz

/-- Exact validity predicate for `BrepVkSsiSurf`: valid kind, bounded coords/radii, exact integer
right-handed orthonormal frame (`U·U = V·V = W·W = s²`, pairwise orthogonal, `det = s³`), and
non-degenerate surface parameters (`R > 0` for cyl/sphere, `r1, r2 > 0` for cone, `0 < r2 < r1`
for non-spindle torus). -/
def VkSsiSurfValid (s : VkSsiSurfModel) : Prop :=
  s.surfId < 2 ^ 32 ∧
  s.kind ≤ vkSsiSurfTorus ∧
  1 ≤ s.frameScale ∧ s.frameScale ≤ vkSsiMaxCoordNat ∧
  vkSsiCoordOk s.cx ∧ vkSsiCoordOk s.cy ∧ vkSsiCoordOk s.cz ∧
  vkSsiCoordOk s.ux ∧ vkSsiCoordOk s.uy ∧ vkSsiCoordOk s.uz ∧
  vkSsiCoordOk s.vx ∧ vkSsiCoordOk s.vy ∧ vkSsiCoordOk s.vz ∧
  vkSsiCoordOk s.wx ∧ vkSsiCoordOk s.wy ∧ vkSsiCoordOk s.wz ∧
  vkSsiCoordOk s.r1 ∧ vkSsiCoordOk s.r2 ∧
  let sc : Int := (s.frameScale : Int)
  vkSsiDot3 s.ux s.uy s.uz s.ux s.uy s.uz = sc * sc ∧
  vkSsiDot3 s.vx s.vy s.vz s.vx s.vy s.vz = sc * sc ∧
  vkSsiDot3 s.wx s.wy s.wz s.wx s.wy s.wz = sc * sc ∧
  vkSsiDot3 s.ux s.uy s.uz s.vx s.vy s.vz = 0 ∧
  vkSsiDot3 s.vx s.vy s.vz s.wx s.wy s.wz = 0 ∧
  vkSsiDot3 s.wx s.wy s.wz s.ux s.uy s.uz = 0 ∧
  vkSsiDet3 s.ux s.uy s.uz s.vx s.vy s.vz s.wx s.wy s.wz = sc * sc * sc ∧
  ((s.kind = vkSsiSurfCylinder ∨ s.kind = vkSsiSurfSphere) → 0 < s.r1) ∧
  (s.kind = vkSsiSurfCone → 0 < s.r1 ∧ 0 < s.r2) ∧
  (s.kind = vkSsiSurfTorus → 0 < s.r2 ∧ s.r2 < s.r1)

/-- Embed an exact `Int` into `CReal`. -/
noncomputable def vkSsiIntReal (z : Int) : CReal :=
  CReal.ofRat (z : Rat)

/-- Local orthonormal coordinates `(ξ, η, ζ)` of `p : Pt3` relative to analytic surface `s`. -/
noncomputable def vkSsiLocalCoords (s : VkSsiSurfModel) (p : Pt3) : CReal × CReal × CReal :=
  let sc := vkSsiIntReal (s.frameScale : Int)
  let dx := p.1 - vkSsiIntReal s.cx
  let dy := p.2.1 - vkSsiIntReal s.cy
  let dz := p.2.2 - vkSsiIntReal s.cz
  let xi := (dx * vkSsiIntReal s.ux + dy * vkSsiIntReal s.uy + dz * vkSsiIntReal s.uz) / sc
  let eta := (dx * vkSsiIntReal s.vx + dy * vkSsiIntReal s.vy + dz * vkSsiIntReal s.vz) / sc
  let zeta := (dx * vkSsiIntReal s.wx + dy * vkSsiIntReal s.wy + dz * vkSsiIntReal s.wz) / sc
  (xi, eta, zeta)

/-- Exact implicit surface equation `F_S(p)` over `CReal³` for all `5` analytic surface kinds. -/
noncomputable def vkSsiImplicitReal (s : VkSsiSurfModel) (p : Pt3) : CReal :=
  let (xi, eta, zeta) := vkSsiLocalCoords s p
  let r1 := vkSsiIntReal s.r1
  let r2 := vkSsiIntReal s.r2
  if s.kind = vkSsiSurfPlane then
    zeta
  else if s.kind = vkSsiSurfCylinder then
    xi * xi + eta * eta - r1 * r1
  else if s.kind = vkSsiSurfCone then
    r2 * r2 * (xi * xi + eta * eta) - r1 * r1 * (zeta * zeta)
  else if s.kind = vkSsiSurfSphere then
    xi * xi + eta * eta + zeta * zeta - r1 * r1
  else
    let q := xi * xi + eta * eta + zeta * zeta + r1 * r1 - r2 * r2
    q * q - (4 : CReal) * r1 * r1 * (xi * xi + eta * eta)

/-- Implicit polynomial degree `deg(S)` in `(X, Y, Z)` (`1` plane, `2` quadric, `4` torus). -/
def vkSsiSurfImplicitDeg (kind : Nat) : Nat :=
  if kind = vkSsiSurfPlane then 1
  else if kind = vkSsiSurfTorus then 4
  else 2

/-! ## 2. Exact Rational Stereographic / Quadratic Chart Parametrizations & SSI Pullback -/

/-- Local-frame homogeneous rational chart coordinates `(a1, a2, a3, w0)` for `s` at `(u, v)`:
- Plane: `(u, v, 0, 1)`
- Cylinder `(1,1,2)`: `(R(1-u²), 2Ru, v(1+u²), 1+u²)`
- Cone `(1,1,2)`: `(r1*v*(1-u²), 2*r1*v*u, r2*v*(1+u²), 1+u²)`
- Sphere `(1,1,2)` 2D stereographic: `(2Ru, 2Rv, R(1-u²-v²), 1+u²+v²)`
- Torus `(1,1,2) × (1,1,2)`: `((R(1+v²)+r(1-v²))(1-u²), (R(1+v²)+r(1-v²))(2u), 2rv(1+u²),
  (1+u²)(1+v²))`. -/
noncomputable def vkSsiLocalChartHom (s : VkSsiSurfModel) (u v : CReal) :
    CReal × CReal × CReal × CReal :=
  let r1 := vkSsiIntReal s.r1
  let r2 := vkSsiIntReal s.r2
  let one : CReal := (1 : CReal)
  let two : CReal := (2 : CReal)
  if s.kind = vkSsiSurfPlane then
    (u, v, (0 : CReal), one)
  else if s.kind = vkSsiSurfCylinder then
    (r1 * (one - u * u), r1 * (two * u), v * (one + u * u), one + u * u)
  else if s.kind = vkSsiSurfCone then
    (r1 * v * (one - u * u), r1 * v * (two * u), r2 * v * (one + u * u), one + u * u)
  else if s.kind = vkSsiSurfSphere then
    (r1 * (two * u), r1 * (two * v), r1 * (one - u * u - v * v), one + u * u + v * v)
  else
    let rho := r1 * (one + v * v) + r2 * (one - v * v)
    (rho * (one - u * u), rho * (two * u), r2 * (two * v) * (one + u * u),
      (one + u * u) * (one + v * v))

/-- Global homogeneous polynomial chart `(X(u,v), Y(u,v), Z(u,v), W(u,v))` over `CReal` with
strictly positive denominator `W(u,v) = s.frameScale * w0(u,v) > 0`. -/
noncomputable def vkSsiChartHomReal (s : VkSsiSurfModel) (u v : CReal) :
    CReal × CReal × CReal × CReal :=
  let (a1, a2, a3, w0) := vkSsiLocalChartHom s u v
  let sc := vkSsiIntReal (s.frameScale : Int)
  let W := sc * w0
  let X := vkSsiIntReal s.cx * W + a1 * vkSsiIntReal s.ux +
           a2 * vkSsiIntReal s.vx + a3 * vkSsiIntReal s.wx
  let Y := vkSsiIntReal s.cy * W + a1 * vkSsiIntReal s.uy +
           a2 * vkSsiIntReal s.vy + a3 * vkSsiIntReal s.wy
  let Z := vkSsiIntReal s.cz * W + a1 * vkSsiIntReal s.uz +
           a2 * vkSsiIntReal s.vz + a3 * vkSsiIntReal s.wz
  (X, Y, Z, W)

/-- Exact 3D point `S_a(u, v) = (X/W, Y/W, Z/W) ∈ CReal³` on analytic surface `s`. -/
noncomputable def vkSsiChartPtReal (s : VkSsiSurfModel) (u v : CReal) : Pt3 :=
  let (X, Y, Z, W) := vkSsiChartHomReal s u v
  (X / W, Y / W, Z / W)

/-- Exact cleared bivariate SSI implicit polynomial `F_{a,b}(u, v) = s_b^d · W(u,v)^d ·
F_{S_b}(S_a(u,v)) ∈ ℤ[u, v]` evaluated at `(u, v) ∈ CReal²` for ANY ordered pair `(sa, sb)` from
`{Plane, Cylinder, Cone, Sphere, Torus}²`. -/
noncomputable def vkSsiProjectEvalReal (sa sb : VkSsiSurfModel) (u v : CReal) : CReal :=
  let (X, Y, Z, W) := vkSsiChartHomReal sa u v
  let dx := X - vkSsiIntReal sb.cx * W
  let dy := Y - vkSsiIntReal sb.cy * W
  let dz := Z - vkSsiIntReal sb.cz * W
  let L1 := dx * vkSsiIntReal sb.ux + dy * vkSsiIntReal sb.uy + dz * vkSsiIntReal sb.uz
  let L2 := dx * vkSsiIntReal sb.vx + dy * vkSsiIntReal sb.vy + dz * vkSsiIntReal sb.vz
  let L3 := dx * vkSsiIntReal sb.wx + dy * vkSsiIntReal sb.wy + dz * vkSsiIntReal sb.wz
  let scb := vkSsiIntReal (sb.frameScale : Int)
  let r1 := vkSsiIntReal sb.r1
  let r2 := vkSsiIntReal sb.r2
  if sb.kind = vkSsiSurfPlane then
    L3
  else if sb.kind = vkSsiSurfCylinder then
    let sr := scb * r1
    L1 * L1 + L2 * L2 - sr * sr * (W * W)
  else if sb.kind = vkSsiSurfCone then
    r2 * r2 * (L1 * L1 + L2 * L2) - r1 * r1 * (L3 * L3)
  else if sb.kind = vkSsiSurfSphere then
    let sr := scb * r1
    L1 * L1 + L2 * L2 + L3 * L3 - sr * sr * (W * W)
  else
    let q := L1 * L1 + L2 * L2 + L3 * L3 + scb * scb * (r1 * r1 - r2 * r2) * (W * W)
    let sr := scb * r1
    q * q - (4 : CReal) * (sr * sr) * (W * W) * (L1 * L1 + L2 * L2)

/-- Exact algebraic SSI curve class derived from trimmed bivariate degrees `(lenU, lenV)`. -/
def vkSsiClassifyCurve (lenU lenV : Nat) : Nat :=
  if lenU = 0 ∨ lenV = 0 then vkSsiClassCoincident
  else
    let du := lenU - 1
    let dv := lenV - 1
    let bideg := if du ≤ dv then dv else du
    if bideg = 0 then vkSsiClassEmpty
    else if bideg ≤ 2 then vkSsiClassConic
    else if bideg ≤ 4 then vkSsiClassQuartic
    else vkSsiClassHigherAlg

/-- Exact projection metadata flags derived from trimmed bivariate degrees `(lenU, lenV)`:
`0` for empty/coincident, `2` (`NON_CONSTANT`) for linear, `3` (`IS_CURVED | NON_CONSTANT`)
for bidegree `≥ 2`. -/
def vkSsiProjFlags (lenU lenV : Nat) : Nat :=
  if lenU = 0 ∨ lenV = 0 then 0
  else
    let du := lenU - 1
    let dv := lenV - 1
    let bideg := if du ≤ dv then dv else du
    if bideg = 0 then 0
    else if bideg = 1 then 2
    else 3

/-- Exact trimmed `u`-degree stored in `BrepVkSsiProjResult.deg_u`. -/
def vkSsiProjDegU (lenU lenV : Nat) : Nat :=
  if lenU = 0 ∨ lenV = 0 then 0 else lenU - 1

/-- Exact trimmed `v`-degree stored in `BrepVkSsiProjResult.deg_v`. -/
def vkSsiProjDegV (lenU lenV : Nat) : Nat :=
  if lenU = 0 ∨ lenV = 0 then 0 else lenV - 1

/-- Pure coefficient lookup `c_{j, i}` (row `j` = `v`-power, col `i` = `u`-power) of a
`VkAlgPoly2`. -/
def vkSsiPoly2Coeff (f : VkAlgPoly2) (j i : Nat) : Int :=
  (f.getD j []).getD i 0

/-- Decode a flat `v`-major `13 × strideU` `VkAlgNumModel` grid inside `limbs` into a
`lenV × lenU` `VkAlgPoly2`. -/
def vkSsiGridToPoly2 (limbs : List Nat) (lenU lenV strideU : Nat)
    (grid : List VkAlgNumModel) : VkAlgPoly2 :=
  (List.range lenV).map fun j =>
    (List.range lenU).map fun i =>
      vkAlgNumVal limbs (grid.getD (j * strideU + i) default)

/-- Canonical trimmed bivariate polynomial predicate: exact `lenV × lenU` shape with no zero
highest `u`-column or highest `v`-row (and `lenU = 0 ↔ lenV = 0`). -/
def VkSsiPoly2Trimmed (lenU lenV : Nat) (f : VkAlgPoly2) : Prop :=
  f.length = lenV ∧
  (∀ row ∈ f, row.length = lenU) ∧
  (lenU = 0 ↔ lenV = 0) ∧
  (0 < lenU → ∃ j, j < lenV ∧ vkSsiPoly2Coeff f j (lenU - 1) ≠ 0) ∧
  (0 < lenV → ∃ i, i < lenU ∧ vkSsiPoly2Coeff f (lenV - 1) i ≠ 0)

/-- Shifted local-frame linear forms `(L1, L2, L3)` of `sb` evaluated on homogeneous coordinates
`(X, Y, Z, W) ∈ CReal⁴`. -/
noncomputable def vkSsiEvalLocalLinReal (sb : VkSsiSurfModel) (X Y Z W : CReal) :
    CReal × CReal × CReal :=
  let dx := X - vkSsiIntReal sb.cx * W
  let dy := Y - vkSsiIntReal sb.cy * W
  let dz := Z - vkSsiIntReal sb.cz * W
  let L1 := dx * vkSsiIntReal sb.ux + dy * vkSsiIntReal sb.uy + dz * vkSsiIntReal sb.uz
  let L2 := dx * vkSsiIntReal sb.vx + dy * vkSsiIntReal sb.vy + dz * vkSsiIntReal sb.vz
  let L3 := dx * vkSsiIntReal sb.wx + dy * vkSsiIntReal sb.wy + dz * vkSsiIntReal sb.wz
  (L1, L2, L3)

/-- Cleared implicit surface polynomial of `sb` evaluated on arbitrary homogeneous coordinates
`(X, Y, Z, W) ∈ CReal⁴` (equals `vkSsiProjectEvalReal sa sb u v` on `vkSsiChartHomReal sa u v`). -/
noncomputable def vkSsiEvalImplicitOfHomReal (sb : VkSsiSurfModel) (X Y Z W : CReal) : CReal :=
  let (L1, L2, L3) := vkSsiEvalLocalLinReal sb X Y Z W
  let scb := vkSsiIntReal (sb.frameScale : Int)
  let r1 := vkSsiIntReal sb.r1
  let r2 := vkSsiIntReal sb.r2
  if sb.kind = vkSsiSurfPlane then
    L3
  else if sb.kind = vkSsiSurfCylinder then
    let sr := scb * r1
    L1 * L1 + L2 * L2 - sr * sr * (W * W)
  else if sb.kind = vkSsiSurfCone then
    r2 * r2 * (L1 * L1 + L2 * L2) - r1 * r1 * (L3 * L3)
  else if sb.kind = vkSsiSurfSphere then
    let sr := scb * r1
    L1 * L1 + L2 * L2 + L3 * L3 - sr * sr * (W * W)
  else
    let q := L1 * L1 + L2 * L2 + L3 * L3 + scb * scb * (r1 * r1 - r2 * r2) * (W * W)
    let sr := scb * r1
    q * q - (4 : CReal) * (sr * sr) * (W * W) * (L1 * L1 + L2 * L2)

/-- Pure model of 32-byte LP64 `BrepVkSsiProjResult`. -/
structure VkSsiProjResultModel where
  curveClass : Nat
  degU       : Nat
  degV       : Nat
  flags      : Nat
  deriving DecidableEq, Repr, Inhabited

/-- Pure projection result metadata derived from trimmed `(lenU, lenV)`. -/
def vkSsiProjResultOfDims (lenU lenV : Nat) : VkSsiProjResultModel :=
  ⟨vkSsiClassifyCurve lenU lenV, vkSsiProjDegU lenU lenV,
   vkSsiProjDegV lenU lenV, vkSsiProjFlags lenU lenV⟩

/-! ## 2b. Exact Homogeneous Partial Derivative & 2nd-Order Curvature-Jet Models -/

/-- Pure model of 32-byte LP64 `BrepVkSsiPt2Rat`. -/
structure VkSsiPt2RatModel where
  uNum : Int
  uDen : Nat
  vNum : Int
  vDen : Nat
  deriving DecidableEq, Repr, Inhabited

/-- Pure model of 64-byte LP64 `BrepVkSsiJetOut`. -/
structure VkSsiJetOutModel where
  fSgn    : Int
  fuSgn   : Int
  fvSgn   : Int
  monoSgn : Int
  tanX    : Int
  tanY    : Int
  curvSgn : Int
  flags   : Nat
  deriving DecidableEq, Repr, Inhabited

/-- Falling factorial factor `k! / (k - ord)!` for derivative orders `ord ∈ {0, 1, 2}`. -/
def vkSsiFallFact (k ord : Nat) : Nat :=
  if ord = 1 then k
  else if ord = 2 then k * (k - 1)
  else 1

/-- Iterated `u`-partial derivative `∂^{ou} F / ∂u^{ou}` of a `VkAlgPoly2`. -/
def vkSsiPoly2DerivUN : Nat → VkAlgPoly2 → VkAlgPoly2
  | 0, f => f
  | k + 1, f => vkAlgPoly2DerivU (vkSsiPoly2DerivUN k f)

/-- Iterated `v`-partial derivative `∂^{ov} F / ∂v^{ov}` of a `VkAlgPoly2`. -/
def vkSsiPoly2DerivVN : Nat → VkAlgPoly2 → VkAlgPoly2
  | 0, f => f
  | k + 1, f => vkAlgPoly2DerivV (vkSsiPoly2DerivVN k f)

/-- Mixed formal partial derivative `∂^{ou + ov} F / ∂u^{ou} ∂v^{ov}` of a `VkAlgPoly2`. -/
def vkSsiPoly2Partial (f : VkAlgPoly2) (ou ov : Nat) : VkAlgPoly2 :=
  vkSsiPoly2DerivUN ou (vkSsiPoly2DerivVN ov f)

/-- Inner homogeneous Horner loop over `i = lenU - 1 .. ou` for row `j`. -/
noncomputable def vkSsiEvalDerivHomRow (f : VkAlgPoly2) (lenU : Nat) (un ud : Int)
    (ou ov j : Nat) : Nat → Int × Int
  | 0 => (0, 1)
  | k + 1 =>
    let i := lenU - 1 - k
    let (acc, upow) := vkSsiEvalDerivHomRow f lenU un ud ou ov j k
    let c := vkSsiPoly2Coeff f j i
    let term := c * ((vkSsiFallFact i ou * vkSsiFallFact j ov : Nat) : Int) * upow
    (acc * un + term, upow * ud)

/-- Outer homogeneous Horner loop over `j = lenV - 1 .. ov`. -/
noncomputable def vkSsiEvalDerivHomOuter (f : VkAlgPoly2) (lenU lenV : Nat) (un ud vn vd : Int)
    (ou ov : Nat) : Nat → Int × Int
  | 0 => (0, 1)
  | k + 1 =>
    let j := lenV - 1 - k
    let (acc, vpow) := vkSsiEvalDerivHomOuter f lenU lenV un ud vn vd ou ov k
    let rowVal := (vkSsiEvalDerivHomRow f lenU un ud ou ov j (lenU - ou)).1
    (acc * vn + rowVal * vpow, vpow * vd)

/-- Exact scaled homogeneous partial derivative value
`u_d^{lenU - 1} * v_d^{lenV - 1} * (∂^{ou+ov} F / ∂u^{ou} ∂v^{ov})(u_n/u_d, v_n/v_d) ∈ ℤ`. -/
noncomputable def vkSsiEvalDerivHomInt (f : VkAlgPoly2) (lenU lenV : Nat) (un ud vn vd : Int)
    (ou ov : Nat) : Int :=
  if lenU ≤ ou ∨ lenV ≤ ov then 0
  else
    let raw := (vkSsiEvalDerivHomOuter f lenU lenV un ud vn vd ou ov (lenV - ov)).1
    raw * (ud ^ ou) * (vd ^ ov)

/-- Exact integer monotonicity sign `-sgn(df_du) * sgn(df_dv) ∈ {-1, 0, +1}`. -/
def vkSsiMonoSign (dfDu dfDv : Int) : Int :=
  -(vkAlgIntSign dfDu * vkAlgIntSign dfDv)

/-- Exact pure mathematical 2nd-order derivative & GCD-reduced curvature-jet evaluator matching
`brep_vkssi_eval_poly2_jet`. -/
noncomputable def vkSsiEvalPoly2JetRef (f : VkAlgPoly2) (lenU lenV : Nat)
    (pt : VkSsiPt2RatModel) : VkSsiJetOutModel :=
  let un := pt.uNum
  let ud : Int := (pt.uDen : Int)
  let vn := pt.vNum
  let vd : Int := (pt.vDen : Int)
  let f0  := vkSsiEvalDerivHomInt f lenU lenV un ud vn vd 0 0
  let fu  := vkSsiEvalDerivHomInt f lenU lenV un ud vn vd 1 0
  let fv  := vkSsiEvalDerivHomInt f lenU lenV un ud vn vd 0 1
  let fuu := vkSsiEvalDerivHomInt f lenU lenV un ud vn vd 2 0
  let fuv := vkSsiEvalDerivHomInt f lenU lenV un ud vn vd 1 1
  let fvv := vkSsiEvalDerivHomInt f lenU lenV un ud vn vd 0 2
  let fs  := vkAlgIntSign f0
  let fus := vkAlgIntSign fu
  let fvs := vkAlgIntSign fv
  let mono := vkSsiMonoSign fu fv
  let curvNum := -(fuu * fv * fv - 2 * fuv * fu * fv + fvv * fu * fu)
  let csgn := vkAlgIntSign curvNum * fvs
  let g := Nat.gcd fv.natAbs fu.natAbs
  let tx : Int := if fv = 0 then 0 else ((fv.natAbs / g : Nat) : Int)
  let ty : Int := if fv = 0 then 0 else mono * ((fu.natAbs / g : Nat) : Int)
  let fl : Nat := (if fs = 0 then 1 else 0) + (if fvs ≠ 0 then 2 else 0)
  ⟨fs, fus, fvs, mono, tx, ty, csgn, fl⟩

/-! ## 3. Exact Critical/Singular Fiber Decomposition & Monotone `VkSsiArc` Models -/

/-- Exact rational comparison `n1 / d1 < n2 / d2` for positive denominators `d1, d2 > 0`. -/
def vkSsiRatLt (n1 : Int) (d1 : Nat) (n2 : Int) (d2 : Nat) : Prop :=
  n1 * (d2 : Int) < n2 * (d1 : Int)

/-- Pure model of 32-byte LP64 `BrepVkSsiCritEvent`. -/
structure VkSsiCritEventModel where
  eventIdx : Nat
  uNum     : Int
  uDen     : Nat
  critKind : Nat
  deriving DecidableEq, Repr, Inhabited

/-- Pure model of 64-byte LP64 `BrepVkSsiCritSlab`. -/
structure VkSsiCritSlabModel where
  slabId      : Nat
  uLoIdx      : Nat
  uHiIdx      : Nat
  branchFirst : Nat
  branchCnt   : Nat
  lcVSgn      : Int
  discVSgn    : Int
  flags       : Nat
  deriving DecidableEq, Repr, Inhabited

/-- Pure model of 128-byte LP64 `BrepVkSsiBranchSample`. -/
structure VkSsiBranchSampleModel where
  curveId    : Nat
  slabId     : Nat
  branchRank : Nat
  vLoId      : Nat
  vHiId      : Nat
  vMidNum    : Int
  vMidDen    : Nat
  dfDu       : Int
  dfDv       : Int
  tanLoX     : Int
  tanLoY     : Int
  curvLo     : Int
  tanHiX     : Int
  tanHiY     : Int
  curvHi     : Int
  flags      : Nat
  deriving DecidableEq, Repr, Inhabited

/-- Pure model of 128-byte LP64 `BrepVkSsiArc`. -/
structure VkSsiArcModel where
  curveId    : Nat
  uLoIdx     : Nat
  uHiIdx     : Nat
  branchRank : Nat
  vLoId      : Nat
  vHiId      : Nat
  orient     : Int
  tanX       : Int
  tanY       : Int
  curvK      : Int
  tanHiX     : Int
  tanHiY     : Int
  curvHiK    : Int
  vMidNum    : Int
  vMidDen    : Nat
  flags      : Nat
  deriving DecidableEq, Repr, Inhabited

/-- Continuous real function `v : (u0, u1) → CReal` satisfying IVT on every closed subinterval. -/
def VkSsiContBranchOn (u0 u1 : CReal) (v : CReal → CReal) : Prop :=
  ∀ a b : CReal, u0 < a → a < b → b < u1 →
    ∀ y : CReal, (v a < y ∧ y < v b) ∨ (v b < y ∧ y < v a) →
      ∃ c : CReal, a < c ∧ c < b ∧ v c = y

/-- Pairwise curve non-crossing predicate on open slab `(u0, u1)` (`Res_v(F, G)(u) ≠ 0`). -/
def VkSsiSlabPairDisjoint (f g : VkAlgPoly2) (u0 u1 : CReal) : Prop :=
  ∀ u v : CReal, u0 < u → u < u1 →
    ¬ (vkAlgEvalPoly2Real f u v = (0 : CReal) ∧ vkAlgEvalPoly2Real g u v = (0 : CReal))

/-- Continuous branch of `F(u, v) = 0` on open slab `(u0, u1)` with non-crossing uniqueness. -/
def VkSsiCurveBranchOn (f : VkAlgPoly2) (u0 u1 : CReal) (v : CReal → CReal) : Prop :=
  VkSsiContBranchOn u0 u1 v ∧
  ∀ u : CReal, u0 < u → u < u1 → vkAlgEvalPoly2Real f u (v u) = (0 : CReal)

/-- Pure projection of a validated `VkSsiBranchSampleModel` to `VkSsiArcModel`. -/
def vkSsiSampleToArc (s : VkSsiBranchSampleModel) (uLoIdx uHiIdx : Nat) : VkSsiArcModel :=
  { curveId    := s.curveId
    uLoIdx     := uLoIdx
    uHiIdx     := uHiIdx
    branchRank := s.branchRank
    vLoId      := s.vLoId
    vHiId      := s.vHiId
    orient     := vkSsiMonoSign s.dfDu s.dfDv
    tanX       := s.tanLoX
    tanY       := s.tanLoY
    curvK      := s.curvLo
    tanHiX     := s.tanHiX
    tanHiY     := s.tanHiY
    curvHiK    := s.curvHi
    vMidNum    := s.vMidNum
    vMidDen    := s.vMidDen
    flags      := s.flags ||| vkSsiArcActiveFlag }

/-- Exact validity predicate for one fiber branch sample `cur` relative to previous sample `prev`
on slab `s`, branch rank `b`, and vertex count `nv` (matches `brep_vkssi_emit_one_arc`). -/
def VkSsiSampleValid (cur prev : VkSsiBranchSampleModel) (s b nv : Nat) : Prop :=
  cur.slabId = s ∧
  cur.branchRank = b ∧
  cur.vLoId < nv ∧ cur.vHiId < nv ∧ cur.vLoId ≠ cur.vHiId ∧
  1 ≤ cur.vMidDen ∧ cur.vMidDen ≤ vkSsiMaxCoordNat ∧ vkSsiCoordOk cur.vMidNum ∧
  (0 < b → vkSsiRatLt prev.vMidNum prev.vMidDen cur.vMidNum cur.vMidDen) ∧
  cur.dfDv ≠ 0 ∧ vkSsiTanOk cur.dfDu ∧ vkSsiTanOk cur.dfDv ∧
  dcel2dTangentBounded cur.tanLoX cur.tanLoY cur.curvLo ∧
  dcel2dTangentBounded cur.tanHiX cur.tanHiY cur.curvHi

/-- Exact validity predicate for the full critical-slab decomposition input bundle
(`evs`, `sls`, `smps`, `nv`) matching `brep_vkssi_decompose_monotone_arcs`. -/
def VkSsiDecompInValid (evs : List VkSsiCritEventModel) (sls : List VkSsiCritSlabModel)
    (smps : List VkSsiBranchSampleModel) (nv : Nat) : Prop :=
  2 ≤ evs.length ∧ evs.length ≤ vkSsiMaxEvents ∧
  sls.length = evs.length - 1 ∧
  2 ≤ nv ∧ nv ≤ vkSsiMaxVerts ∧
  smps.length ≤ vkSsiMaxArcs ∧
  (∀ (e : Nat) (he : e < evs.length),
    let ev := evs[e]'he
    ev.eventIdx = e ∧ 1 ≤ ev.uDen ∧ ev.uDen ≤ vkSsiMaxCoordNat ∧ vkSsiCoordOk ev.uNum ∧
    (0 < e →
      let evPrev := evs.getD (e - 1) default
      vkSsiRatLt evPrev.uNum evPrev.uDen ev.uNum ev.uDen)) ∧
  (∀ (s : Nat) (hs : s < sls.length),
    let sl := sls[s]'hs
    sl.slabId = s ∧ sl.uLoIdx = s ∧ sl.uHiIdx = s + 1 ∧
    (sl.lcVSgn = 1 ∨ sl.lcVSgn = -1) ∧
    (sl.discVSgn = 1 ∨ sl.discVSgn = -1) ∧
    sl.branchFirst = (sls.take s).foldl (fun acc x => acc + x.branchCnt) 0 ∧
    sl.branchFirst + sl.branchCnt ≤ smps.length ∧
    ∀ b, b < sl.branchCnt →
      let idx := sl.branchFirst + b
      let cur := smps.getD idx default
      let prev := if 0 < b then smps.getD (idx - 1) default else cur
      VkSsiSampleValid cur prev s b nv) ∧
  sls.foldl (fun acc x => acc + x.branchCnt) 0 = smps.length

/-- Pure functional projection of validated branch samples into emitted monotone `VkSsiArcModel`s
matching `brep_vkssi_decompose_monotone_arcs`. -/
def vkSsiDecomposeMonotoneArcs (smps : List VkSsiBranchSampleModel) : List VkSsiArcModel :=
  smps.map fun smp => vkSsiSampleToArc smp smp.slabId (smp.slabId + 1)

/-! ## 4. Exact 2D Algebraic DCEL Arrangement Producer & Vertical-Ray Hole Nesting Models -/

/-- Bounded iterative union-find lookup step matching `brep_vkssi_uf_find`. -/
def vkSsiUfFindAux (parent : List Nat) (nv : Nat) : Nat → Nat → Nat
  | 0, cur => cur
  | fuel + 1, cur =>
    let p := parent.getD cur nv
    if p = cur ∨ nv ≤ p then cur
    else vkSsiUfFindAux parent nv fuel p

/-- Exact functional union-find root matching `brep_vkssi_uf_find(parent, x, nv)`. -/
def vkSsiUfRoot (parent : List Nat) (nv x : Nat) : Nat :=
  if nv ≤ x then 0 else vkSsiUfFindAux parent nv nv x

/-- Well-founded min-root union-find forest (`parent[i] ≤ i < nv`), guaranteeing every chain
strictly descends to a fixed-point root `parent[r] = r` in `< nv` steps. -/
def VkSsiUfForest (parent : List Nat) (nv : Nat) : Prop :=
  nv ≤ parent.length ∧
  ∀ i, i < nv → parent.getD i nv ≤ i

/-- Pure model of 64-byte LP64 `BrepVkSsiVert2`. -/
structure VkSsiVert2Model where
  vertId    : Nat
  uEventIdx : Nat
  uNum      : Int
  uDen      : Nat
  vNum      : Int
  vDen      : Nat
  flags     : Nat
  pad       : Nat := 0
  deriving DecidableEq, Repr, Inhabited

/-- Exact rational lexicographical order `(u1, v1) < (u2, v2)` on `VkSsiVert2Model`. -/
def vkSsiVertLexLt (a b : VkSsiVert2Model) : Prop :=
  vkSsiRatLt a.uNum a.uDen b.uNum b.uDen ∨
  (a.uNum * (b.uDen : Int) = b.uNum * (a.uDen : Int) ∧
    vkSsiRatLt a.vNum a.vDen b.vNum b.vDen)

/-- Exact half-plane rank (`0` for `[0, π)`, `1` for `[π, 2π)`), matching `dcel2dHalfPlane`. -/
def vkSsiHalfPlane (tx ty : Int) : Nat :=
  if 0 < ty ∨ (ty = 0 ∧ 0 < tx) then 0 else 1

/-- Exact strict CCW cyclic angle + signed curvature comparator (matches `dcel2dAngleLt`). -/
def vkSsiAngleLt (tx1 ty1 k1 tx2 ty2 k2 : Int) : Prop :=
  let h1 := vkSsiHalfPlane tx1 ty1
  let h2 := vkSsiHalfPlane tx2 ty2
  h1 < h2 ∨
  (h1 = h2 ∧
    (0 < tx1 * ty2 - ty1 * tx2 ∨
     (tx1 * ty2 - ty1 * tx2 = 0 ∧ k1 < k2)))

/-- Exact right-half-plane rank (`0` for `(0, -)` down `-π/2`, `1` for `tx > 0`, `2` for
`(0, +)` up `+π/2`) for exact extreme-vertex CCW/CW orientation (zero floating-point shoelace!). -/
def vkSsiRightRank (tx ty : Int) : Nat :=
  if tx = 0 ∧ ty < 0 then 0
  else if 0 < tx then 1
  else 2

/-- Exact strict `[-π/2, +π/2]` right-half-plane angle + signed curvature comparator at the
lexicographically leftmost vertex of a closed 2D algebraic cycle. -/
def vkSsiRightAngleLt (tx1 ty1 k1 tx2 ty2 k2 : Int) : Prop :=
  let r1 := vkSsiRightRank tx1 ty1
  let r2 := vkSsiRightRank tx2 ty2
  r1 < r2 ∨
  (r1 = r2 ∧
    (0 < tx1 * ty2 - ty1 * tx2 ∨
     (tx1 * ty2 - ty1 * tx2 = 0 ∧ k1 < k2)))

/-- Exact vertical-ray fiber entry on slab `s`: one non-vertical arc crossing `u = u_mid(s)` at
strict vertical ordinate `vNum / vDen` with downward-facing half-edge cycle `downCyc`,
`downOrient ∈ {0, 1}`, `downFaceId`, and upward-facing half-edge cycle `upCyc`. -/
structure VkSsiFiberArcEntry where
  arcId      : Nat
  vNum       : Int
  vDen       : Nat
  downCyc    : Nat
  downOrient : Nat
  downFaceId : Nat
  upCyc      : Nat
  deriving DecidableEq, Repr, Inhabited

/-- Strictly vertically sorted fiber list `v_0 < v_1 < ... < v_{k-1}` on slab `s`. -/
def VkSsiFiberSorted : List VkSsiFiberArcEntry → Prop
  | [] => True
  | [a] => 0 < a.vDen
  | a :: b :: rest =>
    0 < a.vDen ∧ vkSsiRatLt a.vNum a.vDen b.vNum b.vDen ∧ VkSsiFiberSorted (b :: rest)

/-- Pure fuel-bounded vertical-ray upward jump over a strictly sorted slab fiber:
starts immediately above rank `idx` (on CW cycle `c`) and climbs to the first strictly-above
downward-facing CCW boundary (`downOrient = 1 -> some downFaceId`), jumping cleanly over any
intervening sibling CW hole/island cycles (`downOrient = 0`), returning `none` (`UNBOUNDED`)
if the ray escapes to `+∞`. -/
def vkSsiVerticalRayJump (fiber : List VkSsiFiberArcEntry)
    (topRankOfCyc : Nat → Nat) : Nat → Nat → Option Nat
  | 0, _ => none
  | fuel + 1, idx =>
    match fiber[idx + 1]? with
    | none => none
    | some e =>
      if e.downOrient = 1 then some e.downFaceId
      else
        let topIdx := topRankOfCyc e.downCyc
        let nextIdx := if idx + 1 ≤ topIdx then topIdx else idx + 1
        vkSsiVerticalRayJump fiber topRankOfCyc fuel nextIdx

/-- Exact even-odd vertical-ray crossing parity count of a closed CCW loop `L` (represented by
its sorted set of fiber arc ranks `loopRanks`) strictly above rank `idx`. -/
def vkSsiLoopRayCrossCount (loopRanks : List Nat) (idx : Nat) : Nat :=
  (loopRanks.filter fun r => idx < r).length

/-- Exact branch-rank point-in-loop predicate (zero floating-point tolerances!): a point at
vertical rank `idx` on slab fiber `u = u_mid(s)` lies inside loop `L` iff the upward vertical
ray crosses `L` an odd number of times. -/
def vkSsiPointInLoopByRank (loopRanks : List Nat) (idx : Nat) : Prop :=
  vkSsiLoopRayCrossCount loopRanks idx % 2 = 1

/-- Pure combinatorial witness for an arranged 2D algebraic DCEL constructed from monotone arcs:
captures the exact post-construction invariants produced by `brep_vkssi_arrange_uv_dcel`
(twin involution, contiguous CCW vertex stars, exact `prev[e_k] = twin[e_{k+1}]` & `next[prev[e]]
= e` bijection, canonical ascending `rep_he` cycles with strictly increasing bounded `face_id`,
vertical-ray hole binding, and planar Euler-Poincaré `V - E + F = 1 + C`). -/
structure VkSsiArrangedDcel where
  eu     : Dcel2DEulerModel
  hes    : List Dcel2DHeModel
  cycles : List Dcel2DCycleModel
  stars  : List Dcel2DStarEntryModel
  faces  : List Dcel2DMergeEntryModel
  op     : Nat
  deriving DecidableEq, Repr, Inhabited

/-- Stage-2 single-vertex CCW star slice ordered strictly by `vkSsiAngleLt`. -/
def VkSsiVertexStarOk (hes : List Dcel2DHeModel) (stars : List Dcel2DStarEntryModel)
    (pos deg v : Nat) : Prop :=
  0 < deg ∧ pos + deg ≤ stars.length ∧
  ∀ (k : Nat), k < deg →
    let st := stars.getD (pos + k) default
    st.vertId = v ∧ st.starFirst = pos ∧ st.starDeg = deg ∧
    dcel2dTangentBounded st.tx st.ty st.kappa ∧
    st.heId < hes.length ∧
    (hes.getD st.heId default).vFrom = v ∧
    (0 < k →
      let st0 := stars.getD pos default
      let stPrev := stars.getD (pos + k - 1) default
      st.heId ≠ st0.heId ∧
        vkSsiAngleLt stPrev.tx stPrev.ty stPrev.kappa st.tx st.ty st.kappa) ∧
    let nxtIdx := if k + 1 < deg then pos + k + 1 else pos
    let nxtHe := (stars.getD nxtIdx default).heId
    nxtHe < hes.length ∧
    (hes.getD st.heId default).prev = (hes.getD nxtHe default).twin

/-- Stage-2 vertex-star partition covering vertices `0 .. nVerts - 1` using `vkSsiAngleLt`. -/
def VkSsiStarPartitionFrom (hes : List Dcel2DHeModel) (stars : List Dcel2DStarEntryModel)
    (nVerts : Nat) : Nat → Nat → Nat → Prop
  | 0, pos, v => pos = stars.length ∧ v = nVerts
  | fuel + 1, pos, v =>
    if hpos : pos < stars.length then
      v < nVerts ∧
      let deg := (stars[pos]'hpos).starDeg
      VkSsiVertexStarOk hes stars pos deg v ∧
      VkSsiStarPartitionFrom hes stars nVerts fuel (pos + deg) (v + 1)
    else pos = stars.length ∧ v = nVerts

/-- Stage-1/2 star-wired twin witness: records Stage-1 twin involution and Stage-2 cyclic star
bijection `succ`/`succInv` with wiring `prev[e] = twin[succ[e]]` and `next[e] = succInv[twin[e]]`
(without assuming `next[prev[e]] = e` or `prev[next[e]] = e`). -/
def VkSsiStarWiredTwinsOk (hes : List Dcel2DHeModel) (nVerts nFaces : Nat) : Prop :=
  0 < hes.length ∧ hes.length ≤ dcel2dMaxCount ∧ hes.length % 2 = 0 ∧
  0 < nVerts ∧ nVerts ≤ dcel2dMaxCount ∧
  0 < nFaces ∧ nFaces ≤ dcel2dMaxCount ∧
  ∃ (succ succInv : Nat → Nat),
    (∀ e < hes.length, succ e < hes.length) ∧
    (∀ e < hes.length, succInv e < hes.length) ∧
    (∀ e < hes.length, succInv (succ e) = e) ∧
    (∀ e < hes.length, succ (succInv e) = e) ∧
    ∀ (e : Nat) (he : e < hes.length),
      let h := hes[e]'he
      h.vFrom < nVerts ∧ h.vTo < nVerts ∧ h.vFrom ≠ h.vTo ∧ h.faceId < nFaces ∧
      (h.flags &&& dcel2dHeActiveFlag) ≠ 0#32 ∧
      ∃ (htw : h.twin < hes.length) (hnx : h.next < hes.length) (hpr : h.prev < hes.length),
        let tw := hes[h.twin]'htw
        let nx := hes[h.next]'hnx
        let pr := hes[h.prev]'hpr
        h.twin ≠ e ∧ tw.twin = e ∧ tw.vFrom = h.vTo ∧ tw.vTo = h.vFrom ∧
        tw.curveId = h.curveId ∧
        (tw.flags &&& 11#32) = (h.flags &&& 11#32) ∧
        h.prev = (hes.getD (succ e) default).twin ∧
        h.next = succInv h.twin ∧
        h.next ≠ e ∧ h.prev ≠ e ∧
        nx.vFrom = h.vTo ∧ nx.faceId = h.faceId ∧ pr.faceId = h.faceId

/-- Stage-level witness for an arranged 2D algebraic DCEL: combines Stage-1/2 star-wired twins
(`VkSsiStarWiredTwinsOk`, deriving `next`/`prev` inverses via
`vkSsi_star_wiring_next_prev_bijection`) and `vkSsiAngleLt`-sorted vertex stars
(`VkSsiStarPartitionFrom`, bridging to `Dcel2DCyclicOrderOk` via
`vkSsiAngleLt_iff_dcel2dAngleLt`) with Stages 3–4 cycle/face/Euler invariants. -/
def VkSsiConstructedOk (d : VkSsiArrangedDcel) : Prop :=
  d.op ≤ 2 ∧
  0 < d.eu.nVerts ∧ d.eu.nVerts ≤ dcel2dMaxCount ∧
  0 < d.eu.nHe ∧ d.eu.nHe ≤ dcel2dMaxCount ∧ d.eu.nHe % 2 = 0 ∧
  0 < d.eu.nFaces ∧ d.eu.nFaces ≤ dcel2dMaxCount ∧
  0 < d.eu.nComponents ∧ d.eu.nComponents ≤ d.eu.nVerts ∧
  d.hes.length = d.eu.nHe ∧
  d.stars.length = d.eu.nHe ∧
  d.cycles.length = d.eu.nCycles ∧
  d.faces.length = d.eu.nFaces ∧
  d.eu.nVerts + d.eu.nFaces = 1 + d.eu.nComponents + d.eu.nHe / 2 ∧
  d.eu.nCycles = (d.eu.nFaces - 1) + d.eu.nComponents ∧
  VkSsiStarWiredTwinsOk d.hes d.eu.nVerts d.eu.nFaces ∧
  Dcel2DCyclesOk d.hes d.cycles d.eu.nFaces d.eu.nComponents ∧
  VkSsiStarPartitionFrom d.hes d.stars d.eu.nVerts d.hes.length 0 0 ∧
  Dcel2DCoplanarMergeOk d.faces d.hes d.op ∧
  Dcel2DFaceCyclesOk d.cycles d.faces ∧
  dcel2dCountOrient d.cycles 1 = d.eu.nFaces - 1 ∧
  dcel2dCountOrient d.cycles 0 = d.eu.nComponents

/-- Computable `Bool` strict rational comparison `n1 / d1 < n2 / d2`. -/
def vkSsiRatLtB (n1 : Int) (d1 : Nat) (n2 : Int) (d2 : Nat) : Bool :=
  decide (n1 * (d2 : Int) < n2 * (d1 : Int))

/-- Computable `Bool` strict right-half-plane comparator matching `vkSsiRightAngleLt`. -/
def vkSsiRightAngleLtB (tx1 ty1 k1 tx2 ty2 k2 : Int) : Bool :=
  let r1 := vkSsiRightRank tx1 ty1
  let r2 := vkSsiRightRank tx2 ty2
  decide (r1 < r2 ∨ (r1 = r2 ∧ (0 < tx1 * ty2 - ty1 * tx2 ∨
    (tx1 * ty2 - ty1 * tx2 = 0 ∧ k1 < k2))))

/-- Exact vertex validity predicate checked by `brep_vkssi_dcel_init_twins`. -/
def VkSsiVert2Valid (v : VkSsiVert2Model) (idx : Nat) : Prop :=
  v.vertId = idx ∧
  1 ≤ v.uDen ∧ v.uDen ≤ vkSsiMaxCoordNat ∧
  1 ≤ v.vDen ∧ v.vDen ≤ vkSsiMaxCoordNat ∧
  vkSsiCoordOk v.uNum ∧ vkSsiCoordOk v.vNum

/-- Exact arc geometric validity predicate checked by `brep_vkssi_dcel_init_twins`. -/
def VkSsiArcGeomValid (verts : List VkSsiVert2Model) (a : VkSsiArcModel) : Prop :=
  a.vLoId < verts.length ∧ a.vHiId < verts.length ∧ a.vLoId ≠ a.vHiId ∧
  a.uLoIdx ≤ a.uHiIdx ∧
  let vlo := verts.getD a.vLoId default
  let vhi := verts.getD a.vHiId default
  vlo.uEventIdx = a.uLoIdx ∧ vhi.uEventIdx = a.uHiIdx ∧
  (a.uLoIdx < a.uHiIdx →
    vkSsiRatLt vlo.uNum vlo.uDen vhi.uNum vhi.uDen ∧
    (a.orient ≠ 0 → a.uHiIdx = a.uLoIdx + 1) ∧
    1 ≤ a.vMidDen ∧ a.vMidDen ≤ vkSsiMaxCoordNat ∧ vkSsiCoordOk a.vMidNum) ∧
  (a.uLoIdx = a.uHiIdx →
    vlo.uNum * (vhi.uDen : Int) = vhi.uNum * (vlo.uDen : Int) ∧
    vlo.vNum * (vhi.vDen : Int) ≠ vhi.vNum * (vlo.vDen : Int)) ∧
  dcel2dTangentBounded a.tanX a.tanY a.curvK ∧
  dcel2dTangentBounded a.tanHiX a.tanHiY a.curvHiK

/-- Outgoing tangent+curvature jet `(tx, ty, kappa)` of half-edge `e` from `arcs`. -/
def vkSsiArcHeJet (arcs : List VkSsiArcModel) (e : Nat) : Int × Int × Int :=
  let a := arcs.getD (e / 2) default
  if e % 2 = 0 then (a.tanX, a.tanY, a.curvK) else (a.tanHiX, a.tanHiY, a.curvHiK)

/-- Fuel-bounded extreme-vertex CCW/CW orientation check along a cycle starting at `cur`
(`0 = CW`, `1 = CCW`, `2 = out-of-bounds error`), matching `brep_vkssi_dcel_cycle_is_ccw`. -/
def vkSsiCycleIsCcwAux (hes : List Dcel2DHeModel) (arcs : List VkSsiArcModel)
    (vMin nHe : Nat) : Nat → Nat → Nat → Nat
  | 0, _, isCcw => isCcw
  | steps + 1, cur, isCcw =>
    if cur ≥ nHe then 2
    else
      let h := hes.getD cur default
      if h.vFrom = vMin then
        let pr := h.prev
        if pr ≥ nHe then 2
        else
          let twp := (hes.getD pr default).twin
          if twp ≥ nHe then 2
          else
            let (txo, tyo, kpo) := vkSsiArcHeJet arcs cur
            let (txi, tyi, kpi) := vkSsiArcHeJet arcs twp
            let isCcw' := if vkSsiRightAngleLtB txo tyo kpo txi tyi kpi then isCcw else 0
            vkSsiCycleIsCcwAux hes arcs vMin nHe steps h.next isCcw'
      else
        vkSsiCycleIsCcwAux hes arcs vMin nHe steps h.next isCcw

/-- Exact extreme-vertex CCW/CW orientation check matching `brep_vkssi_dcel_cycle_is_ccw`. -/
def vkSsiCycleIsCcwRef (hes : List Dcel2DHeModel) (arcs : List VkSsiArcModel)
    (start clen vMin nHe : Nat) : Nat :=
  vkSsiCycleIsCcwAux hes arcs vMin nHe clen start 1

/-- Find the first non-vertical arc belonging to cycle `c` (`heCyc[2a] = c ∨ heCyc[2a+1] = c`). -/
def vkSsiRayFindSeedAux (arcs : List VkSsiArcModel) (heCyc : List Nat) (c : Nat) :
    Nat → Option Nat
  | 0 => none
  | k + 1 =>
    match vkSsiRayFindSeedAux arcs heCyc c k with
    | some s => some s
    | none =>
      let a := arcs.getD k default
      if a.uLoIdx < a.uHiIdx ∧ (heCyc.getD (2 * k) 0 = c ∨ heCyc.getD (2 * k + 1) 0 = c)
      then some k else none

/-- Find `(highestArc, lowestArc)` of cycle `c` crossing `slab` among `arcs[0..k-1]`. -/
def vkSsiRayExtremesAux (arcs : List VkSsiArcModel) (heCyc : List Nat) (slab c : Nat) :
    Nat → Nat → Nat → Nat × Nat
  | 0, curA, minA => (curA, minA)
  | k + 1, curA, minA =>
    let (cA, mA) := vkSsiRayExtremesAux arcs heCyc slab c k curA minA
    let a := arcs.getD k default
    if a.uLoIdx ≤ slab ∧ slab < a.uHiIdx ∧
       (heCyc.getD (2 * k) 0 = c ∨ heCyc.getD (2 * k + 1) 0 = c) then
      let ac := arcs.getD cA default
      let am := arcs.getD mA default
      let cA' := if vkSsiRatLtB ac.vMidNum ac.vMidDen a.vMidNum a.vMidDen then k else cA
      let mA' := if vkSsiRatLtB a.vMidNum a.vMidDen am.vMidNum am.vMidDen then k else mA
      (cA', mA')
    else (cA, mA)

/-- Scan `arcs[0..k-1]` on `slab` for the unique lowest arc strictly above `curA` (`none` = tie
error, `some none` = unbounded, `some (some bestA)` = next arc strictly above `curA`). -/
def vkSsiRayNextAboveAux (arcs : List VkSsiArcModel) (slab curA minA : Nat) :
    Nat → Option (Option Nat)
  | 0 => some none
  | k + 1 =>
    match vkSsiRayNextAboveAux arcs slab curA minA k with
    | none => none
    | some bestOpt =>
      let a := arcs.getD k default
      if a.uLoIdx ≤ slab ∧ slab < a.uHiIdx then
        let ac := arcs.getD curA default
        let am := arcs.getD minA default
        let nextBest : Option (Option Nat) :=
          if vkSsiRatLtB ac.vMidNum ac.vMidDen a.vMidNum a.vMidDen then
            match bestOpt with
            | none => some (some k)
            | some bA =>
              let ab := arcs.getD bA default
              if vkSsiRatLtB a.vMidNum a.vMidDen ab.vMidNum ab.vMidDen then some (some k)
              else if !vkSsiRatLtB ab.vMidNum ab.vMidDen a.vMidNum a.vMidDen then none
              else some (some bA)
          else
            if k ≠ curA ∧ !vkSsiRatLtB a.vMidNum a.vMidDen ac.vMidNum ac.vMidDen then none
            else some bestOpt
        match nextBest with
        | none => none
        | some bo =>
          if k ≠ minA ∧ !vkSsiRatLtB a.vMidNum a.vMidDen am.vMidNum am.vMidDen ∧
             !vkSsiRatLtB am.vMidNum am.vMidDen a.vMidNum a.vMidDen then none
          else some bo
      else some bestOpt

/-- Find the highest arc of cycle `cUp` on `slab` starting from `initA`. -/
def vkSsiRayTopOfCycAux (arcs : List VkSsiArcModel) (heCyc : List Nat)
    (slab cUp initA : Nat) : Nat → Nat
  | 0 => initA
  | k + 1 =>
    let cA := vkSsiRayTopOfCycAux arcs heCyc slab cUp initA k
    let a := arcs.getD k default
    if a.uLoIdx ≤ slab ∧ slab < a.uHiIdx ∧
       (heCyc.getD (2 * k) 0 = cUp ∨ heCyc.getD (2 * k + 1) 0 = cUp) then
      let ac := arcs.getD cA default
      if vkSsiRatLtB ac.vMidNum ac.vMidDen a.vMidNum a.vMidDen then k else cA
    else cA

/-- Fuel-bounded upward vertical-ray climb step matching `brep_vkssi_dcel_ray_climb_cw`. -/
def vkSsiRayClimbStep (arcs : List VkSsiArcModel) (cycles : List Dcel2DCycleModel)
    (heCyc : List Nat) (slab minA : Nat) : Nat → Nat → Option Nat
  | 0, _ => none
  | fuel + 1, curA =>
    match vkSsiRayNextAboveAux arcs slab curA minA arcs.length with
    | none => none
    | some none => some 0
    | some (some bestA) =>
      let cUp := heCyc.getD (2 * bestA + 1) cycles.length
      if hUp : cUp < cycles.length then
        if (cycles[cUp]'hUp).orient = 1 then some (cycles[cUp]'hUp).faceId
        else
          let nextA := vkSsiRayTopOfCycAux arcs heCyc slab cUp bestA arcs.length
          vkSsiRayClimbStep arcs cycles heCyc slab minA fuel nextA
      else none

/-- Exact functional vertical-ray hole-enclosure climb matching `brep_vkssi_dcel_ray_climb_cw`
(`none` = error `0xFFFFFFFFFFFFFFFF`, `some 0` = unbounded face `0`, `some fid` = enclosing
CCW face `fid`). -/
def vkSsiRayClimbCwRef (arcs : List VkSsiArcModel) (c : Nat)
    (cycles : List Dcel2DCycleModel) (heCyc : List Nat) : Option Nat :=
  match vkSsiRayFindSeedAux arcs heCyc c arcs.length with
  | none => none
  | some seedA =>
    let slab := (arcs.getD seedA default).uLoIdx
    let (curA, minA) := vkSsiRayExtremesAux arcs heCyc slab c arcs.length seedA seedA
    vkSsiRayClimbStep arcs cycles heCyc slab minA arcs.length curA

/-- Half-edge flags emitted by `dcel_init_twins` for arc `a`: `ACTIVE | (CONIC if bit 1 set)`. -/
def vkSsiInitHeFlags (a : VkSsiArcModel) : BitVec 32 :=
  if (BitVec.ofNat 64 a.flags &&& 2#64) ≠ 0#64 then
    dcel2dHeActiveFlag ||| dcel2dHeConicFlag
  else dcel2dHeActiveFlag

/-- Initial forward half-edge `2 * idx` emitted by `dcel_init_twins`. -/
def vkSsiInitHeFwd (a : VkSsiArcModel) (idx : Nat) : Dcel2DHeModel :=
  ⟨a.vLoId, a.vHiId, 2 * idx + 1, 0, 0, 0, a.curveId % 2 ^ 32, vkSsiInitHeFlags a⟩

/-- Initial backward twin half-edge `2 * idx + 1` emitted by `dcel_init_twins`. -/
def vkSsiInitHeBwd (a : VkSsiArcModel) (idx : Nat) : Dcel2DHeModel :=
  ⟨a.vHiId, a.vLoId, 2 * idx, 0, 0, 0, a.curveId % 2 ^ 32, vkSsiInitHeFlags a⟩

/-- Exact initial twin half-edge list of length `2 * arcs.length` emitted by `dcel_init_twins`. -/
def vkSsiInitHes (arcs : List VkSsiArcModel) : List Dcel2DHeModel :=
  (List.range arcs.length).flatMap fun a =>
    let arc := arcs.getD a default
    [vkSsiInitHeFwd arc a, vkSsiInitHeBwd arc a]

/-- Exact outgoing half-edge count at vertex `v` induced by `arcs`. -/
def vkSsiVertDegOfArcs (arcs : List VkSsiArcModel) (v : Nat) : Nat :=
  arcs.foldl (fun acc a =>
    acc + (if a.vLoId = v then 1 else 0) + (if a.vHiId = v then 1 else 0)) 0

/-- Single min-root union-find merge step on `parent` over `[0, nv)`. -/
noncomputable def vkSsiUfUnion (parent : List Nat) (nv u v : Nat) : List Nat :=
  let ru := vkSsiUfRoot parent nv u
  let rv := vkSsiUfRoot parent nv v
  if ru = rv then parent
  else if ru < rv then parent.set rv ru
  else parent.set ru rv

/-- Exact union-find forest produced by folding all `arcs` over `[0, nv)`. -/
noncomputable def vkSsiUfOfArcs (nv : Nat) (arcs : List VkSsiArcModel) : List Nat :=
  arcs.foldl (fun uf a => vkSsiUfUnion uf nv a.vLoId a.vHiId) (List.range nv)

/-- Single step of dense component-ID assignment matching `dcel_build_twins_stars`. -/
noncomputable def vkSsiDenseCompStep (uf : List Nat) (nv : Nat)
    (st : List Nat × Nat) (v : Nat) : List Nat × Nat :=
  let (cm, nc) := st
  let r := vkSsiUfRoot uf nv v
  let (cm', nc') := if cm.getD r 0 = nv then (cm.set r nc, nc + 1) else (cm, nc)
  (cm'.set v (cm'.getD r 0), nc')

/-- Exact `(compMap, nComponents)` dense component assignment from `uf` over `[0, nv)`. -/
noncomputable def vkSsiCompMapOfUf (uf : List Nat) (nv : Nat) : List Nat × Nat :=
  (List.range nv).foldl (vkSsiDenseCompStep uf nv) (List.replicate nv nv, 0)

/-- Exact `(compMap, nComponents)` induced by `arcs` over `[0, nv)`. -/
noncomputable def vkSsiCompMapOfArcs (nv : Nat) (arcs : List VkSsiArcModel) : List Nat × Nat :=
  vkSsiCompMapOfUf (vkSsiUfOfArcs nv arcs) nv

/-- Stage-1a postcondition predicate for `brep_vkssi_dcel_init_twins`. -/
def VkSsiStage1TwinsOk (verts : List VkSsiVert2Model) (arcs : List VkSsiArcModel)
    (hes : List Dcel2DHeModel) (deg uf compMap : List Nat) : Prop :=
  2 ≤ verts.length ∧ verts.length ≤ vkSsiMaxVerts ∧
  2 ≤ arcs.length ∧ arcs.length ≤ vkSsiMaxArcs ∧
  (∀ (v : Nat) (hv : v < verts.length), VkSsiVert2Valid (verts[v]'hv) v) ∧
  (∀ (a : Nat) (ha : a < arcs.length), VkSsiArcGeomValid verts (arcs[a]'ha)) ∧
  hes = vkSsiInitHes arcs ∧
  deg.length = verts.length ∧
  (∀ v, v < verts.length → deg.getD v 0 = vkSsiVertDegOfArcs arcs v) ∧
  uf.length = verts.length ∧ VkSsiUfForest uf verts.length ∧
  uf = vkSsiUfOfArcs verts.length arcs ∧
  (∀ (a : Nat) (ha : a < arcs.length),
    vkSsiUfRoot uf verts.length (arcs[a]'ha).vLoId =
      vkSsiUfRoot uf verts.length (arcs[a]'ha).vHiId) ∧
  compMap.length = verts.length ∧
  (∀ v, v < verts.length → compMap.getD v 0 = verts.length)

/-- Stage-1 unwired twin half-edge invariant (before `dcel_sort_wire_stars` sets `next`/`prev`). -/
def VkSsiUnwiredTwinsOk (hes : List Dcel2DHeModel) (nv : Nat) : Prop :=
  4 ≤ hes.length ∧ hes.length ≤ 2 * vkSsiMaxArcs ∧ hes.length % 2 = 0 ∧
  2 ≤ nv ∧ nv ≤ vkSsiMaxVerts ∧
  ∀ (e : Nat) (he : e < hes.length),
    let h := hes[e]'he
    h.vFrom < nv ∧ h.vTo < nv ∧ h.vFrom ≠ h.vTo ∧ h.faceId = 0 ∧
    (h.flags &&& dcel2dHeActiveFlag) ≠ 0#32 ∧
    (h.flags &&& 12#32) = 0#32 ∧
    ∃ htw : h.twin < hes.length,
      let tw := hes[h.twin]'htw
      h.twin ≠ e ∧ tw.twin = e ∧ tw.vFrom = h.vTo ∧ tw.vTo = h.vFrom ∧
      tw.curveId = h.curveId ∧
      (tw.flags &&& 11#32) = (h.flags &&& 11#32)

/-- Unsorted vertex-star slice bijection predicate emitted by `dcel_build_twins_stars` and
consumed by `dcel_sort_wire_stars`. -/
def VkSsiPreStarsOk (hes : List Dcel2DHeModel) (stars : List Dcel2DStarEntryModel)
    (vertOff vertDeg : List Nat) (nv : Nat) : Prop :=
  2 ≤ nv ∧ nv ≤ vkSsiMaxVerts ∧
  4 ≤ hes.length ∧ hes.length ≤ 2 * vkSsiMaxArcs ∧ hes.length % 2 = 0 ∧
  stars.length = hes.length ∧ vertOff.length = nv ∧ vertDeg.length = nv ∧
  (∀ v, v < nv →
    let pos := vertOff.getD v 0
    let deg := vertDeg.getD v 0
    0 < deg ∧ pos + deg ≤ hes.length ∧
    (v = 0 → pos = 0) ∧
    (v + 1 < nv → vertOff.getD (v + 1) 0 = pos + deg) ∧
    (v + 1 = nv → pos + deg = hes.length) ∧
    ∀ k, k < deg →
      let st := stars.getD (pos + k) default
      st.vertId = v ∧ st.starFirst = pos ∧ st.starDeg = deg ∧
      st.heId < hes.length ∧ (hes.getD st.heId default).vFrom = v ∧
      dcel2dTangentBounded st.tx st.ty st.kappa ∧ st.pad = 0) ∧
  ∃ hePos : Nat → Nat,
    (∀ e, e < hes.length → hePos e < stars.length ∧
      (stars.getD (hePos e) default).heId = e) ∧
    (∀ idx, idx < stars.length → hePos (stars.getD idx default).heId = idx)

/-- Every star entry carries the exact outgoing `(tx, ty, kappa)` jet from `vkSsiArcHeJet arcs`. -/
def VkSsiStarsMatchArcJets (arcs : List VkSsiArcModel)
    (stars : List Dcel2DStarEntryModel) : Prop :=
  ∀ (idx : Nat) (hidx : idx < stars.length),
    let st := stars[idx]'hidx
    (st.tx, st.ty, st.kappa) = vkSsiArcHeJet arcs st.heId

/-- Stage-3 postcondition predicate emitted by `dcel_extract_cycles` and consumed by
`dcel_bind_holes`: exact canonical ascending `repHe` cycle partition, CCW outer painting, and
disjoint `heCyc` orbit membership. -/
def VkSsiStage3CyclesOk (hes : List Dcel2DHeModel) (cycles : List Dcel2DCycleModel)
    (heCyc : List Nat) (nv nCcw nComp : Nat) : Prop :=
  2 ≤ nv ∧ nv ≤ vkSsiMaxVerts ∧
  4 ≤ hes.length ∧ hes.length ≤ 2 * vkSsiMaxArcs ∧ hes.length % 2 = 0 ∧
  heCyc.length = hes.length ∧
  0 < cycles.length ∧ cycles.length ≤ dcel2dMaxCount ∧
  nCcw < dcel2dMaxCount ∧
  0 < nComp ∧ nComp ≤ nv ∧
  VkSsiStarWiredTwinsOk hes nv (nCcw + 1) ∧
  (∀ (e : Nat) (he : e < hes.length),
    ((hes[e]'he).flags &&& dcel2dHeMergedSeamFlag) = 0#32) ∧
  dcel2dCycleLenSum cycles = hes.length ∧
  dcel2dCountOrient cycles 1 = nCcw ∧
  (∀ (e : Nat) (he : e < hes.length),
    ∃ hc : heCyc.getD e cycles.length < cycles.length,
      let cyc := cycles[heCyc.getD e cycles.length]'hc
      (hes[e]'he).faceId = cyc.faceId ∧
      ∃ s < cyc.cycleLen, dcel2dNextIter hes s cyc.repHe = e) ∧
  (∀ (c : Nat) (hc : c < cycles.length),
    let cyc := cycles[c]'hc
    cyc.orient ≤ 1 ∧ cyc.compId < nComp ∧
    cyc.heOffset = dcel2dCycleLenSum (cycles.take c) ∧
    (cyc.flags &&& dcel2dCycUnboundedFlag) = 0#32 ∧
    (cyc.orient = 1 → 1 ≤ cyc.faceId ∧ cyc.faceId ≤ nCcw ∧ cyc.enclosedFace = cyc.faceId) ∧
    (cyc.orient = 0 → cyc.faceId = 0 ∧ cyc.enclosedFace = 0) ∧
    Dcel2DOneCycleOk hes cyc ∧
    (∀ s, s < cyc.cycleLen →
      heCyc.getD (dcel2dNextIter hes s cyc.repHe) cycles.length = c)) ∧
  (∀ (c : Nat) (hc : c + 1 < cycles.length),
    (cycles[c]'(Nat.lt_of_succ_lt hc)).repHe < (cycles[c + 1]'hc).repHe) ∧
  (∀ (c1 c2 : Nat) (h1 : c1 < cycles.length) (h2 : c2 < cycles.length),
    c1 < c2 → (cycles[c1]'h1).orient = 1 → (cycles[c2]'h2).orient = 1 →
    (cycles[c1]'h1).faceId < (cycles[c2]'h2).faceId)

/-- Exact face-merge table entry `f` emitted by `dcel_bind_holes` (`f = 0` unbounded, `f > 0`
bounded kept face in `in_a`). -/
def vkSsiArrangeFaceEntry (surfId32 f : Nat) : Dcel2DMergeEntryModel :=
  if f = 0 then ⟨0, 0, 0, 0, 0, 1, surfId32, 0⟩
  else ⟨f, 1, 0, 1, f, 0, surfId32, 0⟩

/-- Exact face-merge table of length `nFaces` emitted by `dcel_bind_holes`. -/
def vkSsiArrangeFaces (surfId32 nFaces : Nat) : List Dcel2DMergeEntryModel :=
  (List.range nFaces).map (vkSsiArrangeFaceEntry surfId32)

end

end LeanQbe.T.Examples.BRep.Ref
