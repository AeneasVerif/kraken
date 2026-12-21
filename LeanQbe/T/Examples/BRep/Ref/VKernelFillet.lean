/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Flint.Ref.Real
public import LeanQbe.T.Examples.BRep.Ref.Set3
public import LeanQbe.T.Examples.BRep.Ref.SuperpowersSet3

/-!
# Pure Mathematical Reference Model for Stage V5b Exact Analytic Rolling-Ball Fillet &
  Spherical-Corner Rounding Producer (`BRep/Ref/VKernelFillet.lean`)

Zero-Mathlib, `[P-Ref]`-pure mathematical definitions (`0` theorems/lemmas, `0` C0/Spec/Proof/ISA
imports, `100%` `@[expose]`, all `CReal`/`Rat` value defs marked `noncomputable def`) backing
`NativeBRepVKernelFillet`:
1. Exact integer-scaled bounds (`|coord, r| <= 2^16`, `|n|, norm_s <= 128`, `|d| <= 2^24`),
   Pythagorean/unit-normal plane model (`VkFilletPlaneModel`), and box model (`VkFilletBoxModel`).
2. Exact zero-`sqrt` rolling-ball plane–plane cylindrical fillet (`vkFilletComputePlanePlaneCyl`),
   coaxial plane–cylinder non-spindle toroidal fillet (`vkFilletComputePlaneCylTorus`), and
   3-plane Cramer spherical corner blend (`vkFilletCompute3PlaneSphere`) with `G^1` certificates.
3. Exact watertight closed 2-manifold B-Rep shell models (`VkFilletVertModel`,
   `VkFilletSurfModel`, `VkFilletFaceModel`, `VkFilletHeModel`, `VkFilletCountsModel`) and
   canonical sequential builders for:
   - Complete 26-face rounded box `Box(b) ⊕ B_r^2` (`24 V, 48 E, 26 F, 96 HE, χ = 2`),
   - 7-face single-edge filleted box (`10 V, 15 E, 7 F, 30 HE, χ = 2`),
   - 18-face 4-top-edge + 4-corner-sphere flat-bottom rounded box (`20 V, 36 E, 18 F, 72 HE`).
4. Exact `CReal³` (`Set3`) semantics for `G^1` normal continuity across plane–plane cylinders,
   quartic plane–cylinder tori, 3-plane corner spheres, and the exact boundary equivalence
   `vkFilletRboxBoundarySet3 b = ∂(MinkDilateSet3 (BoxSet3 b.toBox3Rat) r)`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.BRep.Ref

open LeanQbe.T.Examples.Flint.Ref

@[expose] public section

/-! ## 1. Overflow-Safe Bounds & Surface/Curve Kind Tags -/

/-- Exact symmetric coordinate and fillet radius bound `2^16 = 65,536`. -/
def vkFilletCoordBound : Int := 65536

/-- Exact symmetric extended coordinate bound `2^17 = 131,072` (for dilated box SDF queries). -/
def vkFilletExtCoordBound : Int := 131072

/-- Exact symmetric integer normal & Pythagorean norm bound `128`. -/
def vkFilletNormBound : Int := 128

/-- Exact symmetric plane RHS bound `2^24 = 16,777,216`. -/
def vkFilletPlaneDBound : Int := 16777216

/-- Maximum half-edge count validated by `brep_vkfillet_check_shell_watertight`. -/
def vkFilletMaxHes : Nat := 4096

/-- Surface kind tags matching `brep_vkernel_fillet_types.h`. -/
def vkFilletSurfPlane  : Nat := 1
def vkFilletSurfCyl    : Nat := 2
def vkFilletSurfSphere : Nat := 4
def vkFilletSurfTorus  : Nat := 5

/-- Half-edge curve kind flags (`0 = LINE`, `1 = CIRCLE_ARC_90`). -/
def vkFilletHeLine : Nat := 0
def vkFilletHeArc  : Nat := 1

/-- Mode tags for `VkFilletBoxModel`. -/
def vkFilletModeRoundedBox : Nat := 0
def vkFilletModeFillet1    : Nat := 1
def vkFilletModeFillet4Top : Nat := 2

/-- Coordinate guard `|v| ≤ 2^16`. -/
def vkFilletInCoord (v : Int) : Prop :=
  -vkFilletCoordBound ≤ v ∧ v ≤ vkFilletCoordBound

/-- Extended coordinate guard `|v| ≤ 2^17`. -/
def vkFilletInExtCoord (v : Int) : Prop :=
  -vkFilletExtCoordBound ≤ v ∧ v ≤ vkFilletExtCoordBound

/-- Positive fillet/cylinder radius guard `1 ≤ r ≤ 2^16`. -/
def vkFilletValidRadius (r : Int) : Prop :=
  1 ≤ r ∧ r ≤ vkFilletCoordBound

/-- Convexity / orientation sign guard `s ∈ {-1, +1}`. -/
def vkFilletValidSign (s : Int) : Prop :=
  s = 1 ∨ s = -1

/-! ## 2. Exact Integer Plane, Cylinder, Torus, & Sphere Fillet Models -/

/-- 64-byte LP64 `BrepVkFilletPlane`: plane `nx*x + ny*y + nz*z = d` with exact Pythagorean/unit
Euclidean norm `normS > 0` (`nx² + ny² + nz² = normS²`). -/
structure VkFilletPlaneModel where
  nx    : Int
  ny    : Int
  nz    : Int
  normS : Int
  d     : Int
  pad0  : Nat := 0
  pad1  : Nat := 0
  pad2  : Nat := 0
  deriving DecidableEq, Repr, Inhabited

/-- Exact validity predicate checked by `brep_vkfillet_check_plane`. -/
def VkFilletPlaneModel.Valid (p : VkFilletPlaneModel) : Prop :=
  -vkFilletNormBound ≤ p.nx ∧ p.nx ≤ vkFilletNormBound ∧
  -vkFilletNormBound ≤ p.ny ∧ p.ny ≤ vkFilletNormBound ∧
  -vkFilletNormBound ≤ p.nz ∧ p.nz ≤ vkFilletNormBound ∧
  1 ≤ p.normS ∧ p.normS ≤ vkFilletNormBound ∧
  p.nx * p.nx + p.ny * p.ny + p.nz * p.nz = p.normS * p.normS ∧
  -vkFilletPlaneDBound ≤ p.d ∧ p.d ≤ vkFilletPlaneDBound

/-- 144-byte LP64 `BrepVkFilletCylOut`: exact rolling-ball cylinder spine + `G^1` tangency lines. -/
structure VkFilletCylOutModel where
  surfKind : Nat
  orient   : Int
  radius   : Int
  denom    : Int
  c0x      : Int
  c0y      : Int
  c0z      : Int
  ax       : Int
  ay       : Int
  az       : Int
  t1x      : Int
  t1y      : Int
  t1z      : Int
  t1Denom  : Int
  t2x      : Int
  t2y      : Int
  t2z      : Int
  t2Denom  : Int
  deriving DecidableEq, Repr, Inhabited

/-- Cross product axis `n1 × n2` of two `VkFilletPlaneModel` normals. -/
def vkFilletPlaneCross (p1 p2 : VkFilletPlaneModel) : Int × Int × Int :=
  ( p1.ny * p2.nz - p1.nz * p2.ny
  , p1.nz * p2.nx - p1.nx * p2.nz
  , p1.nx * p2.ny - p1.ny * p2.nx )

/-- Exact rolling-ball cylinder fillet computation from `(p1, p2, r, convex)`. -/
def vkFilletComputePlanePlaneCyl (p1 p2 : VkFilletPlaneModel) (r convex : Int) :
    VkFilletCylOutModel :=
  let ax := p1.ny * p2.nz - p1.nz * p2.ny
  let ay := p1.nz * p2.nx - p1.nx * p2.nz
  let az := p1.nx * p2.ny - p1.ny * p2.nx
  let denom := ax * ax + ay * ay + az * az
  let e1 := p1.d - convex * r * p1.normS
  let e2 := p2.d - convex * r * p2.normS
  let ux := e1 * p2.nx - e2 * p1.nx
  let uy := e1 * p2.ny - e2 * p1.ny
  let uz := e1 * p2.nz - e2 * p1.nz
  let c0x := uy * az - uz * ay
  let c0y := uz * ax - ux * az
  let c0z := ux * ay - uy * ax
  let k1 := convex * r * denom
  let t1x := p1.normS * c0x + k1 * p1.nx
  let t1y := p1.normS * c0y + k1 * p1.ny
  let t1z := p1.normS * c0z + k1 * p1.nz
  let t2x := p2.normS * c0x + k1 * p2.nx
  let t2y := p2.normS * c0y + k1 * p2.ny
  let t2z := p2.normS * c0z + k1 * p2.nz
  { surfKind := vkFilletSurfCyl
    orient := convex, radius := r, denom := denom
    c0x := c0x, c0y := c0y, c0z := c0z
    ax := ax, ay := ay, az := az
    t1x := t1x, t1y := t1y, t1z := t1z, t1Denom := denom * p1.normS
    t2x := t2x, t2y := t2y, t2z := t2z, t2Denom := denom * p2.normS }

/-- Precondition for `brep_vkfillet_plane_plane_cyl` (non-parallel planes, valid `r`, `±1`). -/
def VkFilletPlanePlaneCylValid (p1 p2 : VkFilletPlaneModel) (r convex : Int) : Prop :=
  let (ax, ay, az) := vkFilletPlaneCross p1 p2
  p1.Valid ∧ p2.Valid ∧ vkFilletValidRadius r ∧ vkFilletValidSign convex ∧
  0 < ax * ax + ay * ay + az * az

/-- Certificate predicate checked by `brep_vkfillet_check_cyl_g1_cert`. -/
def VkFilletCylG1CertOk (p1 p2 : VkFilletPlaneModel) (c : VkFilletCylOutModel) : Prop :=
  VkFilletPlanePlaneCylValid p1 p2 c.radius c.orient ∧
  c = vkFilletComputePlanePlaneCyl p1 p2 c.radius c.orient

/-- 64-byte LP64 `BrepVkFilletTorusIn`: coaxial plane `z = z0` & cylinder `(cx, cy, rCyl)`. -/
structure VkFilletTorusInModel where
  z0      : Int
  planeNz : Int
  cx      : Int
  cy      : Int
  rCyl    : Int
  cylOut  : Int
  radius  : Int
  convex  : Int
  deriving DecidableEq, Repr, Inhabited

/-- 128-byte LP64 `BrepVkFilletTorusOut`: exact non-spindle toroidal fillet & 2 contact rings. -/
structure VkFilletTorusOutModel where
  surfKind   : Nat
  orient     : Int
  cx         : Int
  cy         : Int
  cz         : Int
  rMaj       : Int
  rMin       : Int
  ring1Z     : Int
  ring1Rho   : Int
  ring2Z     : Int
  ring2Rho   : Int
  planeNz    : Int
  cylOut     : Int
  nonSpindle : Nat
  pad0       : Nat := 0
  pad1       : Nat := 0
  deriving DecidableEq, Repr, Inhabited

/-- Exact coaxial plane–cylinder toroidal fillet computation. -/
def vkFilletComputePlaneCylTorus (inp : VkFilletTorusInModel) : VkFilletTorusOutModel :=
  let cz := inp.z0 - inp.convex * inp.planeNz * inp.radius
  let rMaj := inp.rCyl - inp.convex * inp.cylOut * inp.radius
  { surfKind := vkFilletSurfTorus
    orient := inp.convex
    cx := inp.cx, cy := inp.cy, cz := cz
    rMaj := rMaj, rMin := inp.radius
    ring1Z := inp.z0, ring1Rho := rMaj
    ring2Z := cz, ring2Rho := inp.rCyl
    planeNz := inp.planeNz, cylOut := inp.cylOut
    nonSpindle := 1 }

/-- Precondition for `brep_vkfillet_plane_cyl_torus` (strictly non-spindle: `R_maj > r > 0`). -/
def VkFilletTorusInValid (inp : VkFilletTorusInModel) : Prop :=
  vkFilletInCoord inp.z0 ∧ vkFilletInCoord inp.cx ∧ vkFilletInCoord inp.cy ∧
  vkFilletValidRadius inp.rCyl ∧ vkFilletValidRadius inp.radius ∧
  vkFilletValidSign inp.planeNz ∧ vkFilletValidSign inp.cylOut ∧ vkFilletValidSign inp.convex ∧
  inp.radius < inp.rCyl - inp.convex * inp.cylOut * inp.radius

/-- Certificate predicate checked by `brep_vkfillet_check_torus_g1_cert`. -/
def VkFilletTorusG1CertOk (inp : VkFilletTorusInModel) (t : VkFilletTorusOutModel) : Prop :=
  VkFilletTorusInValid inp ∧
  t.surfKind = vkFilletSurfTorus ∧
  t.orient = inp.convex ∧
  t.cx = inp.cx ∧ t.cy = inp.cy ∧
  t.cz = inp.z0 - inp.convex * inp.planeNz * inp.radius ∧
  t.rMaj = inp.rCyl - inp.convex * inp.cylOut * inp.radius ∧
  t.rMin = inp.radius ∧
  t.ring1Z = inp.z0 ∧ t.ring1Rho = t.rMaj ∧
  t.ring2Z = t.cz ∧ t.ring2Rho = inp.rCyl ∧
  t.planeNz = inp.planeNz ∧ t.cylOut = inp.cylOut ∧
  t.nonSpindle = 1

/-- 192-byte LP64 `BrepVkFilletSphereOut`: exact 3-plane Cramer spherical corner blend. -/
structure VkFilletSphereOutModel where
  surfKind : Nat
  orient   : Int
  radius   : Int
  denom    : Int
  cx       : Int
  cy       : Int
  cz       : Int
  p1x      : Int
  p1y      : Int
  p1z      : Int
  p1Denom  : Int
  p2x      : Int
  p2y      : Int
  p2z      : Int
  p2Denom  : Int
  p3x      : Int
  p3y      : Int
  p3z      : Int
  p3Denom  : Int
  detRaw   : Int
  pad0     : Nat := 0
  pad1     : Nat := 0
  pad2     : Nat := 0
  pad3     : Nat := 0
  deriving DecidableEq, Repr, Inhabited

/-- Exact `3×3` determinant `n1 · (n2 × n3)` of three plane normals. -/
def vkFillet3PlaneDet (p1 p2 p3 : VkFilletPlaneModel) : Int :=
  p1.nx * (p2.ny * p3.nz - p2.nz * p3.ny) +
  p1.ny * (p2.nz * p3.nx - p2.nx * p3.nz) +
  p1.nz * (p2.nx * p3.ny - p2.ny * p3.nx)

/-- Exact 3-plane rolling-ball corner sphere computation via Cramer's rule (`denom = |det| > 0`). -/
def vkFilletCompute3PlaneSphere (p1 p2 p3 : VkFilletPlaneModel) (r convex : Int) :
    VkFilletSphereOutModel :=
  let w1x := p2.ny * p3.nz - p2.nz * p3.ny
  let w1y := p2.nz * p3.nx - p2.nx * p3.nz
  let w1z := p2.nx * p3.ny - p2.ny * p3.nx
  let w2x := p3.ny * p1.nz - p3.nz * p1.ny
  let w2y := p3.nz * p1.nx - p3.nx * p1.nz
  let w2z := p3.nx * p1.ny - p3.ny * p1.nx
  let w3x := p1.ny * p2.nz - p1.nz * p2.ny
  let w3y := p1.nz * p2.nx - p1.nx * p2.nz
  let w3z := p1.nx * p2.ny - p1.ny * p2.nx
  let det := p1.nx * w1x + p1.ny * w1y + p1.nz * w1z
  let e1 := p1.d - convex * r * p1.normS
  let e2 := p2.d - convex * r * p2.normS
  let e3 := p3.d - convex * r * p3.normS
  let rx := e1 * w1x + e2 * w2x + e3 * w3x
  let ry := e1 * w1y + e2 * w2y + e3 * w3y
  let rz := e1 * w1z + e2 * w2z + e3 * w3z
  let denom := if det < 0 then -det else det
  let cx := if det < 0 then -rx else rx
  let cy := if det < 0 then -ry else ry
  let cz := if det < 0 then -rz else rz
  let k := convex * r * denom
  { surfKind := vkFilletSurfSphere
    orient := convex, radius := r, denom := denom
    cx := cx, cy := cy, cz := cz
    p1x := p1.normS * cx + k * p1.nx
    p1y := p1.normS * cy + k * p1.ny
    p1z := p1.normS * cz + k * p1.nz
    p1Denom := denom * p1.normS
    p2x := p2.normS * cx + k * p2.nx
    p2y := p2.normS * cy + k * p2.ny
    p2z := p2.normS * cz + k * p2.nz
    p2Denom := denom * p2.normS
    p3x := p3.normS * cx + k * p3.nx
    p3y := p3.normS * cy + k * p3.ny
    p3z := p3.normS * cz + k * p3.nz
    p3Denom := denom * p3.normS
    detRaw := det }

/-- Precondition for `brep_vkfillet_3plane_sphere` (`det(n1, n2, n3) ≠ 0`). -/
def VkFillet3PlaneSphereValid (p1 p2 p3 : VkFilletPlaneModel) (r convex : Int) : Prop :=
  p1.Valid ∧ p2.Valid ∧ p3.Valid ∧ vkFilletValidRadius r ∧ vkFilletValidSign convex ∧
  vkFillet3PlaneDet p1 p2 p3 ≠ 0

/-- Certificate predicate checked by `brep_vkfillet_check_sphere_g1_cert`. -/
def VkFilletSphereG1CertOk (p1 p2 p3 : VkFilletPlaneModel) (s : VkFilletSphereOutModel) : Prop :=
  VkFillet3PlaneSphereValid p1 p2 p3 s.radius s.orient ∧
  let ref := vkFilletCompute3PlaneSphere p1 p2 p3 s.radius s.orient
  s.surfKind = ref.surfKind ∧ s.denom = ref.denom ∧ s.detRaw = ref.detRaw ∧
  s.cx = ref.cx ∧ s.cy = ref.cy ∧ s.cz = ref.cz ∧
  s.p1x = ref.p1x ∧ s.p1y = ref.p1y ∧ s.p1z = ref.p1z ∧ s.p1Denom = ref.p1Denom ∧
  s.p2x = ref.p2x ∧ s.p2y = ref.p2y ∧ s.p2z = ref.p2z ∧ s.p2Denom = ref.p2Denom ∧
  s.p3x = ref.p3x ∧ s.p3y = ref.p3y ∧ s.p3z = ref.p3z ∧ s.p3Denom = ref.p3Denom

/-! ## 3. Box Model, Rounded-Box SDF Classifier, & Flat B-Rep Shell Records -/

/-- 64-byte LP64 `BrepVkFilletBox`: axis-aligned box `[x0,x1]×[y0,y1]×[z0,z1]`, radius `r`, mode. -/
structure VkFilletBoxModel where
  x0   : Int
  x1   : Int
  y0   : Int
  y1   : Int
  z0   : Int
  z1   : Int
  r    : Int
  mode : Nat
  deriving DecidableEq, Repr, Inhabited

/-- Exact validity predicate checked by `brep_vkfillet_check_box`. -/
def VkFilletBoxModel.Valid (b : VkFilletBoxModel) : Prop :=
  vkFilletInCoord b.x0 ∧ vkFilletInCoord b.x1 ∧
  vkFilletInCoord b.y0 ∧ vkFilletInCoord b.y1 ∧
  vkFilletInCoord b.z0 ∧ vkFilletInCoord b.z1 ∧
  b.x0 < b.x1 ∧ b.y0 < b.y1 ∧ b.z0 < b.z1 ∧
  vkFilletValidRadius b.r ∧
  b.mode ≤ 2 ∧
  (b.mode ≠ 0 → 2 * b.r < b.x1 - b.x0 ∧ 2 * b.r < b.y1 - b.y0 ∧ 2 * b.r < b.z1 - b.z0)

/-- Embed `VkFilletBoxModel` into an exact rational `Box3Rat`. -/
noncomputable def VkFilletBoxModel.toBox3Rat (b : VkFilletBoxModel) : Box3Rat :=
  { xmin := (b.x0 : Rat), xmax := (b.x1 : Rat)
    ymin := (b.y0 : Rat), ymax := (b.y1 : Rat)
    zmin := (b.z0 : Rat), zmax := (b.z1 : Rat) }

/-- Exact 1D integer clamping onto `[lo, hi]`. -/
def vkFilletClampInt (v lo hi : Int) : Int :=
  if v < lo then lo else if hi < v then hi else v

/-- Exact zero-`sqrt` signed-distance sign of integer point `(px, py, pz)` against `Box(b) ⊕ B_r^2`:
returns `-1` (strictly inside), `0` (on boundary), or `+1` (strictly outside). -/
def vkFilletEvalRoundedBoxSdfSign (b : VkFilletBoxModel) (px py pz : Int) : Int :=
  let qx := vkFilletClampInt px b.x0 b.x1
  let qy := vkFilletClampInt py b.y0 b.y1
  let qz := vkFilletClampInt pz b.z0 b.z1
  let dx := px - qx
  let dy := py - qy
  let dz := pz - qz
  let d2 := dx * dx + dy * dy + dz * dz
  let r2 := b.r * b.r
  if d2 < r2 then -1 else if d2 == r2 then 0 else 1

/-- 32-byte LP64 `BrepVkFilletVert`. -/
structure VkFilletVertModel where
  x   : Int
  y   : Int
  z   : Int
  pad : Nat := 0
  deriving DecidableEq, Repr, Inhabited

/-- 128-byte LP64 `BrepVkFilletSurf`. -/
structure VkFilletSurfModel where
  kind   : Nat
  orient : Int
  ox     : Int
  oy     : Int
  oz     : Int
  ax     : Int
  ay     : Int
  az     : Int
  rx     : Int
  ry     : Int
  rz     : Int
  rMaj   : Int
  rMin   : Int
  spanLo : Int
  spanHi : Int
  tag    : Nat
  deriving DecidableEq, Repr, Inhabited

/-- 32-byte LP64 `BrepVkFilletFace`. -/
structure VkFilletFaceModel where
  surfId  : Nat
  firstHe : Nat
  nHes    : Nat
  tag     : Nat
  deriving DecidableEq, Repr, Inhabited

/-- 64-byte LP64 `BrepVkFilletHe`. -/
structure VkFilletHeModel where
  v0     : Nat
  v1     : Nat
  twin   : Nat
  next   : Nat
  prev   : Nat
  face   : Nat
  flags  : Nat
  edgeId : Nat
  deriving DecidableEq, Repr, Inhabited

/-- 64-byte LP64 `BrepVkFilletCounts`. -/
structure VkFilletCountsModel where
  nVerts   : Nat
  nSurfs   : Nat
  nFaces   : Nat
  nEdges   : Nat
  nHes     : Nat
  euler    : Int
  nCyls    : Nat
  nSpheres : Nat
  deriving DecidableEq, Repr, Inhabited

/-- One `next`-pointer step in a half-edge table (identity if out of bounds). -/
def vkFilletHeStep (hes : List VkFilletHeModel) (cur : Nat) : Nat :=
  match hes[cur]? with
  | some e => e.next
  | none => cur

/-- `k`-step `next`-pointer walk starting from `start` (`vkFilletHeWalk hes start 0 = start`). -/
def vkFilletHeWalk (hes : List VkFilletHeModel) (start : Nat) : Nat → Nat
  | 0 => start
  | k + 1 => vkFilletHeStep hes (vkFilletHeWalk hes start k)

/-- Sum of `nHes` across a list of face records. -/
def vkFilletFaceSumHes (faces : List VkFilletFaceModel) : Nat :=
  faces.foldl (fun acc fc => acc + fc.nHes) 0

/-- Closed genus-0 2-manifold watertightness & Euler `χ = 2` predicate checked by
`brep_vkfillet_check_shell_watertight` (fixed-point-free non-slit twin involution,
`next`/`prev` mutual bijection, primitive single-cycle face loops with `nHes ≥ 3`,
and exact partition `∑_f nHes = nHes`). -/
def VkFilletShellWatertight (faces : List VkFilletFaceModel) (hes : List VkFilletHeModel)
    (cnt : VkFilletCountsModel) : Prop :=
  4 ≤ cnt.nVerts ∧ 4 ≤ cnt.nSurfs ∧ 4 ≤ cnt.nFaces ∧ 6 ≤ cnt.nEdges ∧
  cnt.nFaces = faces.length ∧
  cnt.nHes = hes.length ∧
  cnt.nHes = 2 * cnt.nEdges ∧
  cnt.nHes ≤ vkFilletMaxHes ∧
  cnt.nSurfs ≤ vkFilletMaxHes ∧
  cnt.euler = (cnt.nVerts : Int) - (cnt.nEdges : Int) + (cnt.nFaces : Int) ∧
  cnt.euler = 2 ∧
  vkFilletFaceSumHes faces = cnt.nHes ∧
  (∀ (f : Nat) (hf : f < faces.length),
    let fc := faces[f]'hf
    fc.surfId < cnt.nSurfs ∧ 3 ≤ fc.nHes ∧ fc.firstHe < cnt.nHes ∧
    vkFilletHeWalk hes fc.firstHe fc.nHes = fc.firstHe ∧
    (∀ (k : Nat), k < fc.nHes →
      let cur := vkFilletHeWalk hes fc.firstHe k
      (0 < k → cur ≠ fc.firstHe) ∧
      ∃ (hc : cur < hes.length), (hes[cur]'hc).face = f)) ∧
  (∀ (h : Nat) (hh : h < hes.length),
    let e := hes[h]'hh
    e.v0 < cnt.nVerts ∧ e.v1 < cnt.nVerts ∧ e.v0 ≠ e.v1 ∧
    e.twin < hes.length ∧ e.twin ≠ h ∧
    e.next < hes.length ∧ e.prev < hes.length ∧
    e.face < cnt.nFaces ∧ e.edgeId < cnt.nEdges ∧ e.flags ≤ 1 ∧
    (∃ (ht : e.twin < hes.length),
      let te := hes[e.twin]'ht
      te.twin = h ∧ te.v0 = e.v1 ∧ te.v1 = e.v0 ∧
      te.edgeId = e.edgeId ∧ te.flags = e.flags ∧ te.face ≠ e.face) ∧
    (∃ (hn : e.next < hes.length),
      let ne := hes[e.next]'hn
      ne.prev = h ∧ ne.v0 = e.v1 ∧ ne.face = e.face) ∧
    (∃ (hp : e.prev < hes.length),
      let pe := hes[e.prev]'hp
      pe.next = h ∧ pe.face = e.face))

/-! ## 4. Exact Canonical B-Rep Builders: Rounded Box (26F), Fillet-1 (7F), & Fillet-4Top (18F) -/

/-- Three corner vertices `(vX, vY, vZ)` at corner `c = 4*iz + 2*iy + ix` of rounded box `b`. -/
def vkFilletRboxCornerVerts (b : VkFilletBoxModel) (c : Nat) : List VkFilletVertModel :=
  let ix : Int := (c % 2 : Nat)
  let iy : Int := ((c / 2) % 2 : Nat)
  let iz : Int := ((c / 4) % 2 : Nat)
  let bx := b.x0 + ix * (b.x1 - b.x0)
  let by_ := b.y0 + iy * (b.y1 - b.y0)
  let bz := b.z0 + iz * (b.z1 - b.z0)
  let sx := (2 * ix - 1) * b.r
  let sy := (2 * iy - 1) * b.r
  let sz := (2 * iz - 1) * b.r
  [ ⟨bx + sx, by_, bz, 0⟩
  , ⟨bx, by_ + sy, bz, 0⟩
  , ⟨bx, by_, bz + sz, 0⟩ ]

/-- All 24 vertices of the complete rounded box `Box(b) ⊕ B_r^2` (`c = 0..7`, 3 verts/corner). -/
def vkFilletRboxVerts (b : VkFilletBoxModel) : List VkFilletVertModel :=
  (List.range 8).flatMap (vkFilletRboxCornerVerts b)

/-- Six shifted outward planar surfaces (`0..5`: `-Z, +Z, -Y, +Y, -X, +X`) of rounded box `b`. -/
def vkFilletRboxPlaneSurfs (b : VkFilletBoxModel) : List VkFilletSurfModel :=
  [ ⟨vkFilletSurfPlane, 1, b.x0,       b.y0,       b.z0 - b.r,  0,  0, -1, 1, 0, 0, 0, 0, 0, 0, 0⟩
  , ⟨vkFilletSurfPlane, 1, b.x0,       b.y0,       b.z1 + b.r,  0,  0,  1, 1, 0, 0, 0, 0, 0, 0, 0⟩
  , ⟨vkFilletSurfPlane, 1, b.x0,       b.y0 - b.r, b.z0,        0, -1,  0, 1, 0, 0, 0, 0, 0, 0, 0⟩
  , ⟨vkFilletSurfPlane, 1, b.x0,       b.y1 + b.r, b.z0,        0,  1,  0, 1, 0, 0, 0, 0, 0, 0, 0⟩
  , ⟨vkFilletSurfPlane, 1, b.x0 - b.r, b.y0,       b.z0,       -1,  0,  0, 0, 1, 0, 0, 0, 0, 0, 0⟩
  , ⟨vkFilletSurfPlane, 1, b.x1 + b.r, b.y0,       b.z0,        1,  0,  0, 0, 1, 0, 0, 0, 0, 0, 0⟩ ]

/-- Four Z-axis quarter-cylinder surfaces (`q = 0..3`) of rounded box `b`. -/
def vkFilletRboxZCylSurf (b : VkFilletBoxModel) (q : Nat) : VkFilletSurfModel :=
  let ix : Int := (q % 2 : Nat)
  let iy : Int := ((q / 2) % 2 : Nat)
  ⟨vkFilletSurfCyl, 1,
    b.x0 + ix * (b.x1 - b.x0), b.y0 + iy * (b.y1 - b.y0), b.z0,
    0, 0, 1, 1, 0, 0, b.r, 0, b.z0, b.z1, 1⟩

/-- Four X-axis quarter-cylinder surfaces (`q = 0..3`) of rounded box `b`. -/
def vkFilletRboxXCylSurf (b : VkFilletBoxModel) (q : Nat) : VkFilletSurfModel :=
  let iy : Int := (q % 2 : Nat)
  let iz : Int := ((q / 2) % 2 : Nat)
  ⟨vkFilletSurfCyl, 1,
    b.x0, b.y0 + iy * (b.y1 - b.y0), b.z0 + iz * (b.z1 - b.z0),
    1, 0, 0, 0, 1, 0, b.r, 0, b.x0, b.x1, 1⟩

/-- Four Y-axis quarter-cylinder surfaces (`q = 0..3`) of rounded box `b`. -/
def vkFilletRboxYCylSurf (b : VkFilletBoxModel) (q : Nat) : VkFilletSurfModel :=
  let ix : Int := (q % 2 : Nat)
  let iz : Int := ((q / 2) % 2 : Nat)
  ⟨vkFilletSurfCyl, 1,
    b.x0 + ix * (b.x1 - b.x0), b.y0, b.z0 + iz * (b.z1 - b.z0),
    0, 1, 0, 0, 0, 1, b.r, 0, b.y0, b.y1, 1⟩

/-- Eight octant-sphere surfaces (`c = 0..7`) of rounded box `b`. -/
def vkFilletRboxSphereSurf (b : VkFilletBoxModel) (c : Nat) : VkFilletSurfModel :=
  let ix : Int := (c % 2 : Nat)
  let iy : Int := ((c / 2) % 2 : Nat)
  let iz : Int := ((c / 4) % 2 : Nat)
  ⟨vkFilletSurfSphere, 1,
    b.x0 + ix * (b.x1 - b.x0), b.y0 + iy * (b.y1 - b.y0), b.z0 + iz * (b.z1 - b.z0),
    0, 0, 1, 1, 0, 0, b.r, 0, 0, 0, 2⟩

/-- All 26 analytic surfaces of the complete rounded box (`6` planes + `12` cyls + `8` spheres). -/
def vkFilletRboxSurfs (b : VkFilletBoxModel) : List VkFilletSurfModel :=
  vkFilletRboxPlaneSurfs b ++
  (List.range 4).map (vkFilletRboxZCylSurf b) ++
  (List.range 4).map (vkFilletRboxXCylSurf b) ++
  (List.range 4).map (vkFilletRboxYCylSurf b) ++
  (List.range 8).map (vkFilletRboxSphereSurf b)

/-- All 26 face records of the complete rounded box (`18` 4-HE loops + `8` 3-HE sphere loops). -/
def vkFilletRboxFaces : List VkFilletFaceModel :=
  (List.range 18).map (fun f => ⟨f, 4 * f, 4, if f < 6 then 0 else 1⟩) ++
  (List.range 8).map (fun c => ⟨18 + c, 72 + 3 * c, 3, 2⟩)

/-- Helper: 4 sequential HEs of a quad face `f` starting at `base`. -/
def vkFilletMkQuadHes (base f : Nat)
    (e0 e1 e2 e3 : Nat × Nat × Nat × Nat × Nat) : List VkFilletHeModel :=
  [ ⟨e0.1, e0.2.1, e0.2.2.1, base + 1, base + 3, f, e0.2.2.2.1, e0.2.2.2.2⟩
  , ⟨e1.1, e1.2.1, e1.2.2.1, base + 2, base + 0, f, e1.2.2.2.1, e1.2.2.2.2⟩
  , ⟨e2.1, e2.2.1, e2.2.2.1, base + 3, base + 1, f, e2.2.2.2.1, e2.2.2.2.2⟩
  , ⟨e3.1, e3.2.1, e3.2.2.1, base + 0, base + 2, f, e3.2.2.2.1, e3.2.2.2.2⟩ ]

/-- Helper: 3 sequential HEs of a triangle face `f` starting at `base`. -/
def vkFilletMkTriHes (base f : Nat)
    (e0 e1 e2 : Nat × Nat × Nat × Nat × Nat) : List VkFilletHeModel :=
  [ ⟨e0.1, e0.2.1, e0.2.2.1, base + 1, base + 2, f, e0.2.2.2.1, e0.2.2.2.2⟩
  , ⟨e1.1, e1.2.1, e1.2.2.1, base + 2, base + 0, f, e1.2.2.2.1, e1.2.2.2.2⟩
  , ⟨e2.1, e2.2.1, e2.2.2.1, base + 0, base + 1, f, e2.2.2.2.1, e2.2.2.2.2⟩ ]

/-- 24 planar face half-edges (`0..23`) of the complete rounded box. -/
def vkFilletRboxPlaneHes : List VkFilletHeModel :=
  vkFilletMkQuadHes 0  0 (2,8,59,0,16) (8,11,47,0,10) (11,5,61,0,18) (5,2,41,0,8) ++
  vkFilletMkQuadHes 4  1 (14,17,51,0,12) (17,23,71,0,22) (23,20,53,0,14) (20,14,65,0,20) ++
  vkFilletMkQuadHes 8  2 (1,4,43,0,9) (4,16,31,0,2) (16,13,49,0,13) (13,1,25,0,0) ++
  vkFilletMkQuadHes 12 3 (7,19,35,0,4) (19,22,55,0,15) (22,10,37,0,6) (10,7,45,0,11) ++
  vkFilletMkQuadHes 16 4 (0,12,27,0,1) (12,18,67,0,21) (18,6,33,0,5) (6,0,57,0,17) ++
  vkFilletMkQuadHes 20 5 (3,9,63,0,19) (9,21,39,0,7) (21,15,69,0,23) (15,3,29,0,3)

/-- 4 HEs of Z-cylinder `q ∈ 0..3` (face `6+q`, HEs `24+4*q..27+4*q`). -/
def vkFilletRboxZCylHes (q : Nat) : List VkFilletHeModel :=
  let ix := q % 2
  let iy := q / 2
  let c0 := q
  let c1 := q + 4
  let b := 24 + 4 * q
  let f := 6 + q
  let twY := if iy == 0 then (if ix == 0 then 11 else 9) else (if ix == 0 then 12 else 14)
  let twX := if ix == 0 then (if iy == 0 then 16 else 18) else (if iy == 0 then 23 else 21)
  let par0 := (ix + iy) % 2
  let sp0 := 72 + 3 * c0 + (if par0 == 1 then 0 else 2)
  let sp1 := 72 + 3 * c1 + (if par0 == 0 then 0 else 2)
  if par0 == 0 then
    vkFilletMkQuadHes b f
      (3*c0, 3*c0+1, sp0, 1, 24+3*c0) (3*c0+1, 3*c1+1, twY, 0, 2*q)
      (3*c1+1, 3*c1, sp1, 1, 24+3*c1) (3*c1, 3*c0, twX, 0, 2*q+1)
  else
    vkFilletMkQuadHes b f
      (3*c0+1, 3*c0, sp0, 1, 24+3*c0) (3*c0, 3*c1, twX, 0, 2*q+1)
      (3*c1, 3*c1+1, sp1, 1, 24+3*c1) (3*c1+1, 3*c0+1, twY, 0, 2*q)

/-- 4 HEs of X-cylinder `q ∈ 0..3` (face `10+q`, HEs `40+4*q..43+4*q`). -/
def vkFilletRboxXCylHes (q : Nat) : List VkFilletHeModel :=
  let iy := q % 2
  let iz := q / 2
  let c0 := 4 * iz + 2 * iy
  let c1 := c0 + 1
  let b := 40 + 4 * q
  let f := 10 + q
  let twZ := if iz == 0 then (if iy == 0 then 3 else 1) else (if iy == 0 then 4 else 6)
  let twY := if iy == 0 then (if iz == 0 then 8 else 10) else (if iz == 0 then 15 else 13)
  let sp0 := 72 + 3 * c0 + 1
  let sp1 := 72 + 3 * c1 + 1
  if (iy + iz) % 2 == 0 then
    vkFilletMkQuadHes b f
      (3*c0+1, 3*c0+2, sp0, 1, 24+3*c0+1) (3*c0+2, 3*c1+2, twZ, 0, 8+2*q)
      (3*c1+2, 3*c1+1, sp1, 1, 24+3*c1+1) (3*c1+1, 3*c0+1, twY, 0, 8+2*q+1)
  else
    vkFilletMkQuadHes b f
      (3*c0+2, 3*c0+1, sp0, 1, 24+3*c0+1) (3*c0+1, 3*c1+1, twY, 0, 8+2*q+1)
      (3*c1+1, 3*c1+2, sp1, 1, 24+3*c1+1) (3*c1+2, 3*c0+2, twZ, 0, 8+2*q)

/-- 4 HEs of Y-cylinder `q ∈ 0..3` (face `14+q`, HEs `56+4*q..59+4*q`). -/
def vkFilletRboxYCylHes (q : Nat) : List VkFilletHeModel :=
  let ix := q % 2
  let iz := q / 2
  let c0 := 4 * iz + ix
  let c1 := c0 + 2
  let b := 56 + 4 * q
  let f := 14 + q
  let twZ := if iz == 0 then (if ix == 0 then 0 else 2) else (if ix == 0 then 7 else 5)
  let twX := if ix == 0 then (if iz == 0 then 19 else 17) else (if iz == 0 then 20 else 22)
  let par0 := (ix + iz) % 2
  let sp0 := 72 + 3 * c0 + (if par0 == 1 then 2 else 0)
  let sp1 := 72 + 3 * c1 + (if par0 == 0 then 2 else 0)
  if par0 == 0 then
    vkFilletMkQuadHes b f
      (3*c0+2, 3*c0, sp0, 1, 24+3*c0+2) (3*c0, 3*c1, twX, 0, 16+2*q+1)
      (3*c1, 3*c1+2, sp1, 1, 24+3*c1+2) (3*c1+2, 3*c0+2, twZ, 0, 16+2*q)
  else
    vkFilletMkQuadHes b f
      (3*c0, 3*c0+2, sp0, 1, 24+3*c0+2) (3*c0+2, 3*c1+2, twZ, 0, 16+2*q)
      (3*c1+2, 3*c1, sp1, 1, 24+3*c1+2) (3*c1, 3*c0, twX, 0, 16+2*q+1)

/-- 3 HEs of octant-sphere `c ∈ 0..7` (face `18+c`, HEs `72+3*c..74+3*c`). -/
def vkFilletRboxSphereHes (c : Nat) : List VkFilletHeModel :=
  let ix := c % 2
  let iy := (c / 2) % 2
  let iz := c / 4
  let qz := 2 * iy + ix
  let qx := 2 * iz + iy
  let qy := 2 * iz + ix
  let twXY := 24 + 4 * qz + 2 * iz
  let twYZ := 40 + 4 * qx + 2 * ix
  let twZX := 56 + 4 * qy + 2 * iy
  let b := 72 + 3 * c
  let f := 18 + c
  if (ix + iy + iz) % 2 == 1 then
    vkFilletMkTriHes b f
      (3*c, 3*c+1, twXY, 1, 24+3*c)
      (3*c+1, 3*c+2, twYZ, 1, 24+3*c+1)
      (3*c+2, 3*c, twZX, 1, 24+3*c+2)
  else
    vkFilletMkTriHes b f
      (3*c, 3*c+2, twZX, 1, 24+3*c+2)
      (3*c+2, 3*c+1, twYZ, 1, 24+3*c+1)
      (3*c+1, 3*c, twXY, 1, 24+3*c)

/-- All 96 half-edges of the complete 26-face rounded box. -/
def vkFilletRboxHes : List VkFilletHeModel :=
  vkFilletRboxPlaneHes ++
  (List.range 4).flatMap vkFilletRboxZCylHes ++
  (List.range 4).flatMap vkFilletRboxXCylHes ++
  (List.range 4).flatMap vkFilletRboxYCylHes ++
  (List.range 8).flatMap vkFilletRboxSphereHes

/-- Canonical counts for the complete 26-face rounded box (`V=24, E=48, F=26, χ=2`). -/
def vkFilletRboxCounts : VkFilletCountsModel :=
  ⟨24, 26, 26, 48, 96, 2, 12, 8⟩

/-- All 10 vertices of the 7-face single-edge filleted box (`mode = 1`, `(+X, +Z)` edge). -/
def vkFilletFbox1Verts (b : VkFilletBoxModel) : List VkFilletVertModel :=
  [ ⟨b.x0, b.y0, b.z0, 0⟩,       ⟨b.x1, b.y0, b.z0, 0⟩
  , ⟨b.x1, b.y1, b.z0, 0⟩,       ⟨b.x0, b.y1, b.z0, 0⟩
  , ⟨b.x0, b.y0, b.z1, 0⟩,       ⟨b.x0, b.y1, b.z1, 0⟩
  , ⟨b.x1 - b.r, b.y0, b.z1, 0⟩, ⟨b.x1 - b.r, b.y1, b.z1, 0⟩
  , ⟨b.x1, b.y0, b.z1 - b.r, 0⟩, ⟨b.x1, b.y1, b.z1 - b.r, 0⟩ ]

/-- All 7 surfaces of the single-edge filleted box (`6` planes + `1` Y-axis quarter-cylinder). -/
def vkFilletFbox1Surfs (b : VkFilletBoxModel) : List VkFilletSurfModel :=
  [ ⟨vkFilletSurfPlane, 1, b.x0, b.y0, b.z0,  0,  0, -1, 1, 0, 0, 0, 0, 0, 0, 0⟩
  , ⟨vkFilletSurfPlane, 1, b.x0, b.y0, b.z1,  0,  0,  1, 1, 0, 0, 0, 0, 0, 0, 0⟩
  , ⟨vkFilletSurfPlane, 1, b.x0, b.y0, b.z0,  0, -1,  0, 1, 0, 0, 0, 0, 0, 0, 0⟩
  , ⟨vkFilletSurfPlane, 1, b.x0, b.y1, b.z0,  0,  1,  0, 1, 0, 0, 0, 0, 0, 0, 0⟩
  , ⟨vkFilletSurfPlane, 1, b.x0, b.y0, b.z0, -1,  0,  0, 0, 1, 0, 0, 0, 0, 0, 0⟩
  , ⟨vkFilletSurfPlane, 1, b.x1, b.y0, b.z0,  1,  0,  0, 0, 1, 0, 0, 0, 0, 0, 0⟩
  , ⟨vkFilletSurfCyl,   1, b.x1 - b.r, b.y0, b.z1 - b.r, 0, 1, 0, 0, 0, 1, b.r, 0, b.y0, b.y1, 1⟩ ]

/-- All 7 face records of the single-edge filleted box. -/
def vkFilletFbox1Faces : List VkFilletFaceModel :=
  [ ⟨0, 0, 4, 0⟩, ⟨1, 4, 4, 0⟩, ⟨2, 8, 5, 0⟩, ⟨3, 13, 5, 0⟩
  , ⟨4, 18, 4, 0⟩, ⟨5, 22, 4, 0⟩, ⟨6, 26, 4, 1⟩ ]

/-- All 30 half-edges of the 7-face single-edge filleted box. -/
def vkFilletFbox1Hes : List VkFilletHeModel :=
  vkFilletMkQuadHes 0 0 (0,3,21,0,0) (3,2,17,0,1) (2,1,22,0,2) (1,0,8,0,3) ++
  vkFilletMkQuadHes 4 1 (4,6,11,0,4) (6,7,29,0,5) (7,5,14,0,6) (5,4,19,0,7) ++
  [ ⟨0,1,3,9,12,2,0,3⟩, ⟨1,8,25,10,8,2,0,8⟩, ⟨8,6,26,11,9,2,1,9⟩,
    ⟨6,4,4,12,10,2,0,4⟩, ⟨4,0,18,8,11,2,0,10⟩
  , ⟨3,5,20,14,17,3,0,11⟩, ⟨5,7,6,15,13,3,0,6⟩, ⟨7,9,28,16,14,3,1,12⟩,
    ⟨9,2,23,17,15,3,0,13⟩, ⟨2,3,1,13,16,3,0,1⟩ ] ++
  vkFilletMkQuadHes 18 4 (0,4,12,0,10) (4,5,7,0,7) (5,3,13,0,11) (3,0,0,0,0) ++
  vkFilletMkQuadHes 22 5 (1,2,2,0,2) (2,9,16,0,13) (9,8,27,0,14) (8,1,9,0,8) ++
  vkFilletMkQuadHes 26 6 (6,8,10,1,9) (8,9,24,0,14) (9,7,15,1,12) (7,6,5,0,5)

/-- Canonical counts for the 7-face single-edge filleted box (`V=10, E=15, F=7, χ=2`). -/
def vkFilletFbox1Counts : VkFilletCountsModel :=
  ⟨10, 7, 7, 15, 30, 2, 1, 0⟩

/-- All 20 vertices of the 18-face 4-top-edge + 4-corner-sphere filleted box (`mode = 2`). -/
def vkFilletFbox4Verts (b : VkFilletBoxModel) : List VkFilletVertModel :=
  let ax0 := b.x0 + b.r; let ax1 := b.x1 - b.r
  let ay0 := b.y0 + b.r; let ay1 := b.y1 - b.r
  let az1 := b.z1 - b.r
  (List.range 4).flatMap (fun q =>
    let ix : Int := (q % 2 : Nat); let iy : Int := (q / 2 : Nat)
    [ ⟨b.x0 + ix * (b.x1 - b.x0), ay0 + iy * (ay1 - ay0), b.z0, 0⟩
    , ⟨ax0 + ix * (ax1 - ax0), b.y0 + iy * (b.y1 - b.y0), b.z0, 0⟩ ]) ++
  (List.range 4).flatMap (fun q =>
    let ix : Int := (q % 2 : Nat); let iy : Int := (q / 2 : Nat)
    [ ⟨b.x0 + ix * (b.x1 - b.x0), ay0 + iy * (ay1 - ay0), az1, 0⟩
    , ⟨ax0 + ix * (ax1 - ax0), b.y0 + iy * (b.y1 - b.y0), az1, 0⟩ ]) ++
  (List.range 4).map (fun q =>
    let ix : Int := (q % 2 : Nat); let iy : Int := (q / 2 : Nat)
    ⟨ax0 + ix * (ax1 - ax0), ay0 + iy * (ay1 - ay0), b.z1, 0⟩)

/-- All 18 surfaces of the 4-top-edge + 4-corner-sphere filleted box (`mode = 2`). -/
def vkFilletFbox4Surfs (b : VkFilletBoxModel) : List VkFilletSurfModel :=
  let ax0 := b.x0 + b.r; let ax1 := b.x1 - b.r
  let ay0 := b.y0 + b.r; let ay1 := b.y1 - b.r
  let az1 := b.z1 - b.r
  [ ⟨vkFilletSurfPlane, 1, b.x0, b.y0, b.z0,  0,  0, -1, 1, 0, 0, 0, 0, 0, 0, 0⟩
  , ⟨vkFilletSurfPlane, 1, b.x0, b.y0, b.z1,  0,  0,  1, 1, 0, 0, 0, 0, 0, 0, 0⟩
  , ⟨vkFilletSurfPlane, 1, b.x0, b.y0, b.z0,  0, -1,  0, 1, 0, 0, 0, 0, 0, 0, 0⟩
  , ⟨vkFilletSurfPlane, 1, b.x0, b.y1, b.z0,  0,  1,  0, 1, 0, 0, 0, 0, 0, 0, 0⟩
  , ⟨vkFilletSurfPlane, 1, b.x0, b.y0, b.z0, -1,  0,  0, 0, 1, 0, 0, 0, 0, 0, 0⟩
  , ⟨vkFilletSurfPlane, 1, b.x1, b.y0, b.z0,  1,  0,  0, 0, 1, 0, 0, 0, 0, 0, 0⟩ ] ++
  (List.range 4).map (fun q =>
    let ix : Int := (q % 2 : Nat); let iy : Int := (q / 2 : Nat)
    ⟨vkFilletSurfCyl, 1, ax0 + ix * (ax1 - ax0), ay0 + iy * (ay1 - ay0), b.z0,
      0, 0, 1, 1, 0, 0, b.r, 0, b.z0, az1, 1⟩) ++
  [ ⟨vkFilletSurfCyl, 1, ax0, ay0, az1, 1, 0, 0, 0, 1, 0, b.r, 0, ax0, ax1, 1⟩
  , ⟨vkFilletSurfCyl, 1, ax0, ay1, az1, 1, 0, 0, 0, 1, 0, b.r, 0, ax0, ax1, 1⟩
  , ⟨vkFilletSurfCyl, 1, ax0, ay0, az1, 0, 1, 0, 0, 0, 1, b.r, 0, ay0, ay1, 1⟩
  , ⟨vkFilletSurfCyl, 1, ax1, ay0, az1, 0, 1, 0, 0, 0, 1, b.r, 0, ay0, ay1, 1⟩ ] ++
  (List.range 4).map (fun q =>
    let ix : Int := (q % 2 : Nat); let iy : Int := (q / 2 : Nat)
    ⟨vkFilletSurfSphere, 1, ax0 + ix * (ax1 - ax0), ay0 + iy * (ay1 - ay0), az1,
      0, 0, 1, 1, 0, 0, b.r, 0, 0, 0, 2⟩)

/-- All 18 face records of the 4-top-edge + 4-corner-sphere filleted box (`mode = 2`). -/
def vkFilletFbox4Faces : List VkFilletFaceModel :=
  [⟨0, 0, 8, 0⟩] ++
  (List.range 13).map (fun k => ⟨1 + k, 8 + 4 * k, 4, if k < 5 then 0 else 1⟩) ++
  (List.range 4).map (fun q => ⟨14 + q, 60 + 3 * q, 3, 2⟩)

/-- All 72 half-edges of the 18-face 4-top-edge + 4-corner-sphere filleted box (`mode = 2`). -/
def vkFilletFbox4Hes : List VkFilletHeModel :=
  [ ⟨0,4,23,1,7,0,0,0⟩, ⟨4,5,36,2,0,0,1,1⟩, ⟨5,7,19,3,1,0,0,2⟩, ⟨7,6,40,4,2,0,1,3⟩
  , ⟨6,2,24,5,3,0,0,4⟩, ⟨2,3,32,6,4,0,1,5⟩, ⟨3,1,12,7,5,0,0,6⟩, ⟨1,0,28,0,6,0,1,7⟩ ] ++
  vkFilletMkQuadHes 8  1 (16,17,47,0,8) (17,19,59,0,9) (19,18,49,0,10) (18,16,53,0,11) ++
  vkFilletMkQuadHes 12 2 (1,3,6,0,6) (3,11,35,0,12) (11,9,45,0,13) (9,1,29,0,14) ++
  vkFilletMkQuadHes 16 3 (5,13,39,0,15) (13,15,51,0,16) (15,7,41,0,17) (7,5,2,0,2) ++
  vkFilletMkQuadHes 20 4 (0,8,31,0,18) (8,12,55,0,19) (12,4,37,0,20) (4,0,0,0,0) ++
  vkFilletMkQuadHes 24 5 (2,6,4,0,4) (6,14,43,0,21) (14,10,57,0,22) (10,2,33,0,23) ++
  vkFilletMkQuadHes 28 6 (0,1,7,1,7) (1,9,15,0,14) (9,8,60,1,24) (8,0,20,0,18) ++
  vkFilletMkQuadHes 32 7 (3,2,5,1,5) (2,10,27,0,23) (10,11,65,1,25) (11,3,13,0,12) ++
  vkFilletMkQuadHes 36 8 (5,4,1,1,1) (4,12,22,0,20) (12,13,68,1,26) (13,5,16,0,15) ++
  vkFilletMkQuadHes 40 9 (6,7,3,1,3) (7,15,18,0,17) (15,14,69,1,27) (14,6,25,0,21) ++
  vkFilletMkQuadHes 44 10 (16,9,61,1,28) (9,11,14,0,13) (11,17,64,1,29) (17,16,8,0,8) ++
  vkFilletMkQuadHes 48 11 (13,18,67,1,30) (18,19,10,0,10) (19,15,70,1,31) (15,13,17,0,16) ++
  vkFilletMkQuadHes 52 12 (8,16,62,1,32) (16,18,11,0,11) (18,12,66,1,33) (12,8,21,0,19) ++
  vkFilletMkQuadHes 56 13 (17,10,63,1,34) (10,14,26,0,22) (14,19,71,1,35) (19,17,9,0,9) ++
  vkFilletMkTriHes  60 14 (8,9,30,1,24) (9,16,44,1,28) (16,8,52,1,32) ++
  vkFilletMkTriHes  63 15 (10,17,56,1,34) (17,11,46,1,29) (11,10,34,1,25) ++
  vkFilletMkTriHes  66 16 (12,18,54,1,33) (18,13,48,1,30) (13,12,38,1,26) ++
  vkFilletMkTriHes  69 17 (14,15,42,1,27) (15,19,50,1,31) (19,14,58,1,35)

/-- Canonical counts for the 18-face 4-top-edge + 4-corner-sphere filleted box (`χ=2`). -/
def vkFilletFbox4Counts : VkFilletCountsModel :=
  ⟨20, 18, 18, 36, 72, 2, 8, 4⟩

/-! ## 5. Exact `CReal³` (`Set3`) Semantics for `G^1` Tangency & Minkowski Rounded Box -/

/-- Exact `CReal` embedding of an integer. -/
noncomputable def vkFilletRealOfInt (z : Int) : CReal :=
  CReal.ofRat (z : Rat)

/-- Exact `CReal³` embedding of an integer vector `(x, y, z)`. -/
noncomputable def vkFilletPt3OfInt (x y z : Int) : Pt3Real :=
  (vkFilletRealOfInt x, vkFilletRealOfInt y, vkFilletRealOfInt z)

/-- Exact `CReal³` normal vector of `VkFilletPlaneModel`. -/
noncomputable def vkFilletPlaneNormalReal (p : VkFilletPlaneModel) : Pt3Real :=
  vkFilletPt3OfInt p.nx p.ny p.nz

/-- Exact unit outward normal `n / s` of `VkFilletPlaneModel` in `CReal³`. -/
noncomputable def vkFilletPlaneUnitNormalReal (p : VkFilletPlaneModel) : Pt3Real :=
  pt3Scale ((1 : CReal) / vkFilletRealOfInt p.normS) (vkFilletPlaneNormalReal p)

/-- Exact `CReal` plane RHS `d` of `VkFilletPlaneModel`. -/
noncomputable def vkFilletPlaneDReal (p : VkFilletPlaneModel) : CReal :=
  vkFilletRealOfInt p.d

/-- Exact `CReal³` spine anchor point `c0 = (c0x, c0y, c0z) / denom` of `VkFilletCylOutModel`. -/
noncomputable def vkFilletCylSpinePtReal (c : VkFilletCylOutModel) : Pt3Real :=
  pt3Scale ((1 : CReal) / vkFilletRealOfInt c.denom) (vkFilletPt3OfInt c.c0x c.c0y c.c0z)

/-- Exact `CReal³` axis direction `(ax, ay, az)` of `VkFilletCylOutModel`. -/
noncomputable def vkFilletCylAxisReal (c : VkFilletCylOutModel) : Pt3Real :=
  vkFilletPt3OfInt c.ax c.ay c.az

/-- Parametric point `c0 + t • axis` along the rolling-ball cylinder spine line. -/
noncomputable def vkFilletCylSpineLineReal (c : VkFilletCylOutModel) (t : CReal) : Pt3Real :=
  pt3Add (vkFilletCylSpinePtReal c) (pt3Scale t (vkFilletCylAxisReal c))

/-- Parametric point along tangency contact line 1 (`T1(t) = (t1 / t1Denom) + t • axis`). -/
noncomputable def vkFilletCylTangency1LineReal (c : VkFilletCylOutModel) (t : CReal) : Pt3Real :=
  pt3Add (pt3Scale ((1 : CReal) / vkFilletRealOfInt c.t1Denom) (vkFilletPt3OfInt c.t1x c.t1y c.t1z))
    (pt3Scale t (vkFilletCylAxisReal c))

/-- Parametric point along tangency contact line 2 (`T2(t) = (t2 / t2Denom) + t • axis`). -/
noncomputable def vkFilletCylTangency2LineReal (c : VkFilletCylOutModel) (t : CReal) : Pt3Real :=
  pt3Add (pt3Scale ((1 : CReal) / vkFilletRealOfInt c.t2Denom) (vkFilletPt3OfInt c.t2x c.t2y c.t2z))
    (pt3Scale t (vkFilletCylAxisReal c))

/-- Exact degree-4 implicit torus polynomial `F_torus(p)` in `CReal`. -/
noncomputable def vkFilletTorusPolyReal (tor : VkFilletTorusOutModel) (p : Pt3Real) : CReal :=
  let dx := p.1 - vkFilletRealOfInt tor.cx
  let dy := p.2.1 - vkFilletRealOfInt tor.cy
  let dz := p.2.2 - vkFilletRealOfInt tor.cz
  let rho2 := dx * dx + dy * dy
  let R := vkFilletRealOfInt tor.rMaj
  let r := vkFilletRealOfInt tor.rMin
  let S := rho2 + dz * dz + R * R - r * r
  S * S - (4 : CReal) * (R * R) * rho2

/-- Exact polynomial gradient `∇F_torus(p)` in `CReal³`. -/
noncomputable def vkFilletTorusGradReal (tor : VkFilletTorusOutModel) (p : Pt3Real) : Pt3Real :=
  let dx := p.1 - vkFilletRealOfInt tor.cx
  let dy := p.2.1 - vkFilletRealOfInt tor.cy
  let dz := p.2.2 - vkFilletRealOfInt tor.cz
  let rho2 := dx * dx + dy * dy
  let R := vkFilletRealOfInt tor.rMaj
  let r := vkFilletRealOfInt tor.rMin
  let S := rho2 + dz * dz + R * R - r * r
  ( (4 : CReal) * dx * (S - (2 : CReal) * (R * R))
  , (4 : CReal) * dy * (S - (2 : CReal) * (R * R))
  , (4 : CReal) * dz * S )

/-- Predicate that `p` lies on Torus Contact Ring 1 (plane ring: `z = ring1Z`, `ρ² = ring1Rho²`). -/
def VkFilletTorusOnRing1 (tor : VkFilletTorusOutModel) (p : Pt3Real) : Prop :=
  let dx := p.1 - vkFilletRealOfInt tor.cx
  let dy := p.2.1 - vkFilletRealOfInt tor.cy
  p.2.2 = vkFilletRealOfInt tor.ring1Z ∧
  dx * dx + dy * dy = vkFilletRealOfInt tor.ring1Rho * vkFilletRealOfInt tor.ring1Rho

/-- Predicate that `p` lies on Torus Contact Ring 2 (cyl ring: `z = ring2Z`, `ρ² = ring2Rho²`). -/
def VkFilletTorusOnRing2 (tor : VkFilletTorusOutModel) (p : Pt3Real) : Prop :=
  let dx := p.1 - vkFilletRealOfInt tor.cx
  let dy := p.2.1 - vkFilletRealOfInt tor.cy
  p.2.2 = vkFilletRealOfInt tor.ring2Z ∧
  dx * dx + dy * dy = vkFilletRealOfInt tor.ring2Rho * vkFilletRealOfInt tor.ring2Rho

/-- Exact `CReal³` center `c_sph = (cx, cy, cz) / denom` of `VkFilletSphereOutModel`. -/
noncomputable def vkFilletSphereCenterReal (s : VkFilletSphereOutModel) : Pt3Real :=
  pt3Scale ((1 : CReal) / vkFilletRealOfInt s.denom) (vkFilletPt3OfInt s.cx s.cy s.cz)

/-- Exact `CReal³` tangency contact point `P_i` (`i ∈ {1, 2, 3}`) of `VkFilletSphereOutModel`. -/
noncomputable def vkFilletSphereContactPtReal (s : VkFilletSphereOutModel) : Nat → Pt3Real
  | 1 => pt3Scale ((1 : CReal) / vkFilletRealOfInt s.p1Denom) (vkFilletPt3OfInt s.p1x s.p1y s.p1z)
  | 2 => pt3Scale ((1 : CReal) / vkFilletRealOfInt s.p2Denom) (vkFilletPt3OfInt s.p2x s.p2y s.p2z)
  | _ => pt3Scale ((1 : CReal) / vkFilletRealOfInt s.p3Denom) (vkFilletPt3OfInt s.p3x s.p3y s.p3z)

/-- Exact 1D `CReal` clamping onto `[lo, hi]`. -/
noncomputable def vkFilletClampReal (v lo hi : CReal) : CReal :=
  open Classical in
  if v ≤ lo then lo else if hi ≤ v then hi else v

/-- Exact nearest-point projection of `p` onto `BoxSet3 b.toBox3Rat` in `CReal³`. -/
noncomputable def vkFilletBoxNearestReal (b : VkFilletBoxModel) (p : Pt3Real) : Pt3Real :=
  ( vkFilletClampReal p.1 (vkFilletRealOfInt b.x0) (vkFilletRealOfInt b.x1)
  , vkFilletClampReal p.2.1 (vkFilletRealOfInt b.y0) (vkFilletRealOfInt b.y1)
  , vkFilletClampReal p.2.2 (vkFilletRealOfInt b.z0) (vkFilletRealOfInt b.z1) )

/-- Exact `CReal³` point-set of face `f ∈ 0..25` of the 26-face rounded box `Box(b) ⊕ B_r^2`:
- `0..5`: 6 shifted planar rectangles (`-Z, +Z, -Y, +Y, -X, +X`)
- `6..9`: 4 Z-axis quarter-cylinders (`q = f - 6`)
- `10..13`: 4 X-axis quarter-cylinders (`q = f - 10`)
- `14..17`: 4 Y-axis quarter-cylinders (`q = f - 14`)
- `18..25`: 8 corner octant-spheres (`c = f - 18`) -/
def vkFilletRboxFacePatchSet3 (b : VkFilletBoxModel) (f : Nat) : Set3 :=
  let x0 := vkFilletRealOfInt b.x0; let x1 := vkFilletRealOfInt b.x1
  let y0 := vkFilletRealOfInt b.y0; let y1 := vkFilletRealOfInt b.y1
  let z0 := vkFilletRealOfInt b.z0; let z1 := vkFilletRealOfInt b.z1
  let r := vkFilletRealOfInt b.r
  fun p =>
    if f = 0 then x0 ≤ p.1 ∧ p.1 ≤ x1 ∧ y0 ≤ p.2.1 ∧ p.2.1 ≤ y1 ∧ p.2.2 = z0 - r
    else if f = 1 then x0 ≤ p.1 ∧ p.1 ≤ x1 ∧ y0 ≤ p.2.1 ∧ p.2.1 ≤ y1 ∧ p.2.2 = z1 + r
    else if f = 2 then x0 ≤ p.1 ∧ p.1 ≤ x1 ∧ p.2.1 = y0 - r ∧ z0 ≤ p.2.2 ∧ p.2.2 ≤ z1
    else if f = 3 then x0 ≤ p.1 ∧ p.1 ≤ x1 ∧ p.2.1 = y1 + r ∧ z0 ≤ p.2.2 ∧ p.2.2 ≤ z1
    else if f = 4 then p.1 = x0 - r ∧ y0 ≤ p.2.1 ∧ p.2.1 ≤ y1 ∧ z0 ≤ p.2.2 ∧ p.2.2 ≤ z1
    else if f = 5 then p.1 = x1 + r ∧ y0 ≤ p.2.1 ∧ p.2.1 ≤ y1 ∧ z0 ≤ p.2.2 ∧ p.2.2 ≤ z1
    else if f < 10 then
      let q := f - 6; let ix := q % 2; let iy := q / 2
      let cx := if ix = 0 then x0 else x1
      let cy := if iy = 0 then y0 else y1
      (if ix = 0 then p.1 ≤ x0 else x1 ≤ p.1) ∧
      (if iy = 0 then p.2.1 ≤ y0 else y1 ≤ p.2.1) ∧
      z0 ≤ p.2.2 ∧ p.2.2 ≤ z1 ∧
      (p.1 - cx) * (p.1 - cx) + (p.2.1 - cy) * (p.2.1 - cy) = r * r
    else if f < 14 then
      let q := f - 10; let iy := q % 2; let iz := q / 2
      let cy := if iy = 0 then y0 else y1
      let cz := if iz = 0 then z0 else z1
      x0 ≤ p.1 ∧ p.1 ≤ x1 ∧
      (if iy = 0 then p.2.1 ≤ y0 else y1 ≤ p.2.1) ∧
      (if iz = 0 then p.2.2 ≤ z0 else z1 ≤ p.2.2) ∧
      (p.2.1 - cy) * (p.2.1 - cy) + (p.2.2 - cz) * (p.2.2 - cz) = r * r
    else if f < 18 then
      let q := f - 14; let ix := q % 2; let iz := q / 2
      let cx := if ix = 0 then x0 else x1
      let cz := if iz = 0 then z0 else z1
      (if ix = 0 then p.1 ≤ x0 else x1 ≤ p.1) ∧
      y0 ≤ p.2.1 ∧ p.2.1 ≤ y1 ∧
      (if iz = 0 then p.2.2 ≤ z0 else z1 ≤ p.2.2) ∧
      (p.1 - cx) * (p.1 - cx) + (p.2.2 - cz) * (p.2.2 - cz) = r * r
    else if f < 26 then
      let c := f - 18; let ix := c % 2; let iy := (c / 2) % 2; let iz := c / 4
      let cx := if ix = 0 then x0 else x1
      let cy := if iy = 0 then y0 else y1
      let cz := if iz = 0 then z0 else z1
      (if ix = 0 then p.1 ≤ x0 else x1 ≤ p.1) ∧
      (if iy = 0 then p.2.1 ≤ y0 else y1 ≤ p.2.1) ∧
      (if iz = 0 then p.2.2 ≤ z0 else z1 ≤ p.2.2) ∧
      distSq p (cx, cy, cz) = r * r
    else False

/-- Union of all 26 analytic faces of the rounded box `Box(b) ⊕ B_r^2` in `CReal³`. -/
def vkFilletRboxBoundarySet3 (b : VkFilletBoxModel) : Set3 :=
  fun p => ∃ f : Nat, f < 26 ∧ vkFilletRboxFacePatchSet3 b f p

end

end LeanQbe.T.Examples.BRep.Ref
