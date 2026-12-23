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

/-! ## 3. Exact Critical/Singular Fiber Decomposition & Monotone `VkSsiArc` Models -/

/-- Exact rational comparison `n1 / d1 < n2 / d2` for positive denominators `d1, d2 > 0`. -/
def vkSsiRatLt (n1 : Int) (d1 : Nat) (n2 : Int) (d2 : Nat) : Prop :=
  n1 * (d2 : Int) < n2 * (d1 : Int)

/-- Exact integer monotonicity sign `-sgn(df_du) * sgn(df_dv) ∈ {-1, 0, +1}`. -/
def vkSsiMonoSign (dfDu dfDv : Int) : Int :=
  -(vkAlgIntSign dfDu * vkAlgIntSign dfDv)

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

/-! ## 4. Exact 2D Algebraic DCEL Arrangement Producer & Vertical-Ray Hole Nesting Models -/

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

end

end LeanQbe.T.Examples.BRep.Ref
