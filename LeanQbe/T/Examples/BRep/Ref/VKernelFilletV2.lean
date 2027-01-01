/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Flint.Ref.Real
public import LeanQbe.T.Examples.BRep.Ref.Set3
public import LeanQbe.T.Examples.BRep.Ref.VKernelFillet

/-!
# Pure Mathematical Reference Model for Track B V2 General Curved Chamfer, Countersink,
  & Rolling-Ball Fillet Kernel (`BRep/Ref/VKernelFilletV2.lean`)

Zero-Mathlib, `[P-Ref]`-pure mathematical definitions (`0` theorems/lemmas, `0` C0/Spec/Proof/ISA
imports, `100%` `@[expose]`, all `CReal`/`Rat` value defs marked `noncomputable def`, all public
decls prefixed `vkFillet*` / `VkFillet*`) backing the 5 new v2 exports + 2 internal helpers of
`NativeBRepVKernelFillet`:
1. `vkFilletCheckQNorm` (`||n||² = q * s²`, supporting Pythagorean `q = 1` AND exact 60°/120°
   `q = 2` AND tetrahedral `q = 3`).
2. `VkFilletFrameModel` (exact right-handed orthonormal 3D frame `(U, V, W)`, scale `s ∈ [1,128]`).
3. `vkFilletComputeDihedralChamfer`: general-angle dihedral planar edge chamfer (symmetric or
   asymmetric `(d1, d2)`).
4. `vkFilletComputeCountersink`: circular-hole & boss conical countersink (`Plane ∩ Cylinder →
   CONICAL_SURFACE`) in arbitrary 3D orthonormal frame.
5. `vkFilletComputeDihedralCyl`: general-angle dihedral cylindrical rolling-ball fillet with `G^1`
   certificate.
6. `vkFilletComputePlaneCylTorus`: arbitrary-frame circular-edge plane–cylinder toroidal fillet
   (`TOROIDAL_SURFACE`) with dual-ring `G^1` tangency.
7. `vkFilletComputeCornerSphereGeneral`: general 3-plane corner spherical blend (`SPHERICAL`)
   equidistant from all 3 planes and tangent to all 3 adjacent cylindrical blends.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.BRep.Ref

open LeanQbe.T.Examples.Flint.Ref

@[expose] public section

/-! ## 1. V2 Constants, Scaled Normals, & Orthonormal Frame Model -/

/-- Surface kind tag `3` for `CONICAL_SURFACE` in `VKernelFillet` v2. -/
def vkFilletSurfCone : Nat := 3

/-- V2 coordinate / radius bound `2^14 = 16,384`. -/
def vkFilletV2CoordBound : Int := 16384

/-- V2 chamfer distance / denominator bound `1024`. -/
def vkFilletV2DistMax : Int := 1024

/-- V2 shared square-free norm factor bound `q ∈ [1, 16]`. -/
def vkFilletV2QMax : Int := 16

/-- V2 maximum torus major radius `32,768`. -/
def vkFilletV2RMajMax : Int := 32768

/-- V2 coordinate guard `|v| ≤ 16384`. -/
def vkFilletV2InCoord (v : Int) : Prop :=
  -vkFilletV2CoordBound ≤ v ∧ v ≤ vkFilletV2CoordBound

/-- V2 positive radius guard `1 ≤ r ≤ 16384`. -/
def vkFilletV2ValidRadius (r : Int) : Prop :=
  1 ≤ r ∧ r ≤ vkFilletV2CoordBound

/-- V2 positive chamfer distance/denominator guard `1 ≤ d ≤ 1024`. -/
def vkFilletV2ValidDist (d : Int) : Prop :=
  1 ≤ d ∧ d ≤ vkFilletV2DistMax

/-- V2 scaled-normal validity checked by `brep_vkfillet_check_qnorm`:
`|nx|, |ny|, |nz| ≤ 128`, `1 ≤ s ≤ 128`, `1 ≤ q ≤ 16`, `nx² + ny² + nz² = q * s²`. -/
def VkFilletQNormValid (nx ny nz s q : Int) : Prop :=
  -vkFilletNormBound ≤ nx ∧ nx ≤ vkFilletNormBound ∧
  -vkFilletNormBound ≤ ny ∧ ny ≤ vkFilletNormBound ∧
  -vkFilletNormBound ≤ nz ∧ nz ≤ vkFilletNormBound ∧
  1 ≤ s ∧ s ≤ vkFilletNormBound ∧
  1 ≤ q ∧ q ≤ vkFilletV2QMax ∧
  nx * nx + ny * ny + nz * nz = q * s * s

/-- 80-byte LP64 `BrepVkFilletFrame`: right-handed orthonormal 3D frame `(U, V, W)` of scale `s`. -/
structure VkFilletFrameModel where
  frameScale : Nat
  ux         : Int
  uy         : Int
  uz         : Int
  vx         : Int
  vy         : Int
  vz         : Int
  wx         : Int
  wy         : Int
  wz         : Int
  deriving DecidableEq, Repr, Inhabited

/-- Exact validity predicate checked by `brep_vkfillet_check_frame`. -/
def VkFilletFrameModel.Valid (fr : VkFilletFrameModel) : Prop :=
  1 ≤ fr.frameScale ∧ fr.frameScale ≤ 128 ∧
  -vkFilletNormBound ≤ fr.ux ∧ fr.ux ≤ vkFilletNormBound ∧
  -vkFilletNormBound ≤ fr.uy ∧ fr.uy ≤ vkFilletNormBound ∧
  -vkFilletNormBound ≤ fr.uz ∧ fr.uz ≤ vkFilletNormBound ∧
  -vkFilletNormBound ≤ fr.vx ∧ fr.vx ≤ vkFilletNormBound ∧
  -vkFilletNormBound ≤ fr.vy ∧ fr.vy ≤ vkFilletNormBound ∧
  -vkFilletNormBound ≤ fr.vz ∧ fr.vz ≤ vkFilletNormBound ∧
  -vkFilletNormBound ≤ fr.wx ∧ fr.wx ≤ vkFilletNormBound ∧
  -vkFilletNormBound ≤ fr.wy ∧ fr.wy ≤ vkFilletNormBound ∧
  -vkFilletNormBound ≤ fr.wz ∧ fr.wz ≤ vkFilletNormBound ∧
  let sc : Int := (fr.frameScale : Int)
  let s2 : Int := sc * sc
  fr.ux * fr.ux + fr.uy * fr.uy + fr.uz * fr.uz = s2 ∧
  fr.vx * fr.vx + fr.vy * fr.vy + fr.vz * fr.vz = s2 ∧
  fr.wx * fr.wx + fr.wy * fr.wy + fr.wz * fr.wz = s2 ∧
  fr.ux * fr.vx + fr.uy * fr.vy + fr.uz * fr.vz = 0 ∧
  fr.vx * fr.wx + fr.vy * fr.wy + fr.vz * fr.wz = 0 ∧
  fr.wx * fr.ux + fr.wy * fr.uy + fr.wz * fr.uz = 0 ∧
  (fr.uy * fr.vz - fr.uz * fr.vy) * fr.wx +
    (fr.uz * fr.vx - fr.ux * fr.vz) * fr.wy +
    (fr.ux * fr.vy - fr.uy * fr.vx) * fr.wz = s2 * sc

/-- Derived plane sign `ps ∈ {-1, +1}` from dot product `W_p · W`. -/
def vkFilletPlaneSgnOfDot (fr : VkFilletFrameModel) (wpx wpy wpz : Int) : Int :=
  if wpx * fr.wx + wpy * fr.wy + wpz * fr.wz < 0 then -1 else 1

/-! ## 2. Export 13: General Dihedral Planar Edge Chamfer -/

/-- 128-byte LP64 `BrepVkFilletDihedralChamferIn`. -/
structure VkFilletDihedralChamferInModel where
  p0x    : Int
  p0y    : Int
  p0z    : Int
  n1x    : Int
  n1y    : Int
  n1z    : Int
  s1     : Int
  n2x    : Int
  n2y    : Int
  n2z    : Int
  s2     : Int
  normQ  : Int
  d1Num  : Int
  d2Num  : Int
  den    : Int
  convex : Int
  deriving DecidableEq, Repr, Inhabited

/-- 192-byte LP64 `BrepVkFilletDihedralChamferOut`. -/
structure VkFilletDihedralChamferOutModel where
  surfKind     : Nat
  orient       : Int
  ax           : Int
  ay           : Int
  az           : Int
  crossSq      : Int
  nbx          : Int
  nby          : Int
  nbz          : Int
  dBevelNum    : Int
  dBevelDen    : Int
  clearanceNum : Int
  q1x          : Int
  q1y          : Int
  q1z          : Int
  q2x          : Int
  q2y          : Int
  q2z          : Int
  qDen         : Int
  cpx          : Int
  cpy          : Int
  cpz          : Int
  cpDen        : Int
  certOk       : Nat
  deriving DecidableEq, Repr, Inhabited

/-- Validity precondition for `brep_vkfillet_chamfer_dihedral_plane`. -/
def VkFilletDihedralChamferInValid (inp : VkFilletDihedralChamferInModel) : Prop :=
  let ax := inp.n1y * inp.n2z - inp.n1z * inp.n2y
  let ay := inp.n1z * inp.n2x - inp.n1x * inp.n2z
  let az := inp.n1x * inp.n2y - inp.n1y * inp.n2x
  vkFilletV2InCoord inp.p0x ∧ vkFilletV2InCoord inp.p0y ∧ vkFilletV2InCoord inp.p0z ∧
  VkFilletQNormValid inp.n1x inp.n1y inp.n1z inp.s1 inp.normQ ∧
  VkFilletQNormValid inp.n2x inp.n2y inp.n2z inp.s2 inp.normQ ∧
  vkFilletV2ValidDist inp.d1Num ∧ vkFilletV2ValidDist inp.d2Num ∧
  vkFilletV2ValidDist inp.den ∧ vkFilletValidSign inp.convex ∧
  0 < ax * ax + ay * ay + az * az

/-- Exact integer computation of `brep_vkfillet_chamfer_dihedral_plane`. -/
def vkFilletComputeDihedralChamfer (inp : VkFilletDihedralChamferInModel) :
    VkFilletDihedralChamferOutModel :=
  let ax := inp.n1y * inp.n2z - inp.n1z * inp.n2y
  let ay := inp.n1z * inp.n2x - inp.n1x * inp.n2z
  let az := inp.n1x * inp.n2y - inp.n1y * inp.n2x
  let csq := ax * ax + ay * ay + az * az
  let dot12 := inp.n1x * inp.n2x + inp.n1y * inp.n2y + inp.n1z * inp.n2z
  let n1sq := inp.normQ * inp.s1 * inp.s1
  let n2sq := inp.normQ * inp.s2 * inp.s2
  let v1x := n1sq * inp.n2x - dot12 * inp.n1x
  let v1y := n1sq * inp.n2y - dot12 * inp.n1y
  let v1z := n1sq * inp.n2z - dot12 * inp.n1z
  let v2x := n2sq * inp.n1x - dot12 * inp.n2x
  let v2y := n2sq * inp.n1y - dot12 * inp.n2y
  let v2z := n2sq * inp.n1z - dot12 * inp.n2z
  let qden := inp.den * csq
  let k1 := inp.convex * inp.d1Num * inp.normQ * inp.s2
  let k2 := inp.convex * inp.d2Num * inp.normQ * inp.s1
  let q1x := qden * inp.p0x - k1 * v1x
  let q1y := qden * inp.p0y - k1 * v1y
  let q1z := qden * inp.p0z - k1 * v1z
  let q2x := qden * inp.p0x - k2 * v2x
  let q2y := qden * inp.p0y - k2 * v2y
  let q2z := qden * inp.p0z - k2 * v2z
  let w1 := inp.d1Num * inp.s2
  let w2 := inp.d2Num * inp.s1
  let nbx := w2 * inp.n2x + w1 * inp.n1x
  let nby := w2 * inp.n2y + w1 * inp.n1y
  let nbz := w2 * inp.n2z + w1 * inp.n1z
  let clr := inp.normQ * inp.d1Num * inp.d2Num * inp.s1 * inp.s2
  let dbNum := inp.den * (nbx * inp.p0x + nby * inp.p0y + nbz * inp.p0z) - inp.convex * clr
  { surfKind := vkFilletSurfPlane
    orient := inp.convex
    ax := ax, ay := ay, az := az, crossSq := csq
    nbx := nbx, nby := nby, nbz := nbz
    dBevelNum := dbNum, dBevelDen := inp.den, clearanceNum := clr
    q1x := q1x, q1y := q1y, q1z := q1z
    q2x := q2x, q2y := q2y, q2z := q2z, qDen := qden
    cpx := q1x + q2x, cpy := q1y + q2y, cpz := q1z + q2z, cpDen := qden + qden
    certOk := 1 }

/-! ## 3. Export 14: Circular-Hole & Boss Conical Countersink (`CONICAL_SURFACE`) -/

/-- 112-byte LP64 `BrepVkFilletCountersinkIn`. -/
structure VkFilletCountersinkInModel where
  ccx    : Int
  ccy    : Int
  ccz    : Int
  rCyl   : Int
  cylOut : Int
  cpx    : Int
  cpy    : Int
  cpz    : Int
  wpx    : Int
  wpy    : Int
  wpz    : Int
  dAx    : Int
  dRad   : Int
  surfId : Nat
  deriving DecidableEq, Repr, Inhabited

/-- 240-byte LP64 `BrepVkFilletCountersinkOut`. -/
structure VkFilletCountersinkOutModel where
  surfKind   : Nat
  surfId     : Nat
  frameScale : Nat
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
  apexXNum   : Int
  apexYNum   : Int
  apexZNum   : Int
  apexDen    : Int
  o0XNum     : Int
  o0YNum     : Int
  o0ZNum     : Int
  o0Den      : Int
  rPlane     : Int
  rCyl       : Int
  zLoNum     : Int
  zHiNum     : Int
  zDen       : Int
  planeSgn   : Int
  cylOut     : Int
  certOk     : Nat
  deriving DecidableEq, Repr, Inhabited

/-- Validity precondition for `brep_vkfillet_chamfer_cyl_countersink`. -/
def VkFilletCountersinkValid (fr : VkFilletFrameModel) (inp : VkFilletCountersinkInModel) : Prop :=
  let ps := vkFilletPlaneSgnOfDot fr inp.wpx inp.wpy inp.wpz
  let rPl := inp.rCyl - inp.cylOut * inp.dRad
  fr.Valid ∧
  vkFilletV2InCoord inp.ccx ∧ vkFilletV2InCoord inp.ccy ∧ vkFilletV2InCoord inp.ccz ∧
  vkFilletV2InCoord inp.cpx ∧ vkFilletV2InCoord inp.cpy ∧ vkFilletV2InCoord inp.cpz ∧
  -vkFilletNormBound ≤ inp.wpx ∧ inp.wpx ≤ vkFilletNormBound ∧
  -vkFilletNormBound ≤ inp.wpy ∧ inp.wpy ≤ vkFilletNormBound ∧
  -vkFilletNormBound ≤ inp.wpz ∧ inp.wpz ≤ vkFilletNormBound ∧
  vkFilletV2ValidRadius inp.rCyl ∧ vkFilletValidSign inp.cylOut ∧
  vkFilletV2ValidRadius inp.dAx ∧ vkFilletV2ValidRadius inp.dRad ∧
  inp.surfId < 2 ^ 32 ∧
  vkFilletV2ValidRadius rPl ∧
  inp.wpx = ps * fr.wx ∧ inp.wpy = ps * fr.wy ∧ inp.wpz = ps * fr.wz

/-- Exact integer computation of `brep_vkfillet_chamfer_cyl_countersink`. -/
def vkFilletComputeCountersink (fr : VkFilletFrameModel) (inp : VkFilletCountersinkInModel) :
    VkFilletCountersinkOutModel :=
  let ps := vkFilletPlaneSgnOfDot fr inp.wpx inp.wpy inp.wpz
  let sc : Int := (fr.frameScale : Int)
  let s2 := sc * sc
  let rPl := inp.rCyl - inp.cylOut * inp.dRad
  let dw := (inp.cpx - inp.ccx) * fr.wx + (inp.cpy - inp.ccy) * fr.wy +
    (inp.cpz - inp.ccz) * fr.wz
  let o0x := s2 * inp.ccx + dw * fr.wx
  let o0y := s2 * inp.ccy + dw * fr.wy
  let o0z := s2 * inp.ccz + dw * fr.wz
  let ak := inp.cylOut * ps * sc * rPl * inp.dAx
  let zPl := rPl * inp.dAx
  let zCy := inp.rCyl * inp.dAx
  let zLo := if zCy < zPl then zCy else zPl
  let zHi := if zCy < zPl then zPl else zCy
  { surfKind := vkFilletSurfCone
    surfId := inp.surfId, frameScale := fr.frameScale
    ux := fr.ux, uy := fr.uy, uz := fr.uz
    vx := fr.vx, vy := fr.vy, vz := fr.vz
    wx := fr.wx, wy := fr.wy, wz := fr.wz
    r1 := inp.dRad, r2 := inp.dAx
    apexXNum := inp.dRad * o0x + ak * fr.wx
    apexYNum := inp.dRad * o0y + ak * fr.wy
    apexZNum := inp.dRad * o0z + ak * fr.wz
    apexDen := s2 * inp.dRad
    o0XNum := o0x, o0YNum := o0y, o0ZNum := o0z, o0Den := s2
    rPlane := rPl, rCyl := inp.rCyl
    zLoNum := zLo, zHiNum := zHi, zDen := inp.dRad
    planeSgn := ps, cylOut := inp.cylOut, certOk := 1 }

/-! ## 4. Export 15: General Dihedral Cylindrical Rolling-Ball Fillet -/

/-- 112-byte LP64 `BrepVkFilletDihedralCylIn`. -/
structure VkFilletDihedralCylInModel where
  p0x    : Int
  p0y    : Int
  p0z    : Int
  n1x    : Int
  n1y    : Int
  n1z    : Int
  s1     : Int
  n2x    : Int
  n2y    : Int
  n2z    : Int
  s2     : Int
  normQ  : Int
  radius : Int
  convex : Int
  deriving DecidableEq, Repr, Inhabited

/-- 192-byte LP64 `BrepVkFilletDihedralCylOut`. -/
structure VkFilletDihedralCylOutModel where
  surfKind : Nat
  orient   : Int
  radius   : Int
  normQ    : Int
  rSq      : Int
  denom    : Int
  c0x      : Int
  c0y      : Int
  c0z      : Int
  ax       : Int
  ay       : Int
  az       : Int
  l1x      : Int
  l1y      : Int
  l1z      : Int
  l1Denom  : Int
  l2x      : Int
  l2y      : Int
  l2z      : Int
  l2Denom  : Int
  g1Dot1   : Int
  g1Dot2   : Int
  certOk   : Nat
  pad0     : Nat := 0
  deriving DecidableEq, Repr, Inhabited

/-- Validity precondition for `brep_vkfillet_blend_dihedral_cyl`. -/
def VkFilletDihedralCylInValid (inp : VkFilletDihedralCylInModel) : Prop :=
  let ax := inp.n1y * inp.n2z - inp.n1z * inp.n2y
  let ay := inp.n1z * inp.n2x - inp.n1x * inp.n2z
  let az := inp.n1x * inp.n2y - inp.n1y * inp.n2x
  vkFilletV2InCoord inp.p0x ∧ vkFilletV2InCoord inp.p0y ∧ vkFilletV2InCoord inp.p0z ∧
  VkFilletQNormValid inp.n1x inp.n1y inp.n1z inp.s1 inp.normQ ∧
  VkFilletQNormValid inp.n2x inp.n2y inp.n2z inp.s2 inp.normQ ∧
  vkFilletV2ValidRadius inp.radius ∧ vkFilletValidSign inp.convex ∧
  0 < ax * ax + ay * ay + az * az

/-- Exact integer computation of `brep_vkfillet_blend_dihedral_cyl`. -/
def vkFilletComputeDihedralCyl (inp : VkFilletDihedralCylInModel) :
    VkFilletDihedralCylOutModel :=
  let ax := inp.n1y * inp.n2z - inp.n1z * inp.n2y
  let ay := inp.n1z * inp.n2x - inp.n1x * inp.n2z
  let az := inp.n1x * inp.n2y - inp.n1y * inp.n2x
  let denom := ax * ax + ay * ay + az * az
  let e1 := (-inp.convex) * inp.normQ * inp.radius * inp.s1
  let e2 := (-inp.convex) * inp.normQ * inp.radius * inp.s2
  let ux := e1 * inp.n2x - e2 * inp.n1x
  let uy := e1 * inp.n2y - e2 * inp.n1y
  let uz := e1 * inp.n2z - e2 * inp.n1z
  let c0x := denom * inp.p0x + (uy * az - uz * ay)
  let c0y := denom * inp.p0y + (uz * ax - ux * az)
  let c0z := denom * inp.p0z + (ux * ay - uy * ax)
  let k1 := inp.convex * inp.radius * denom
  { surfKind := vkFilletSurfCyl
    orient := inp.convex, radius := inp.radius, normQ := inp.normQ
    rSq := inp.normQ * inp.radius * inp.radius, denom := denom
    c0x := c0x, c0y := c0y, c0z := c0z
    ax := ax, ay := ay, az := az
    l1x := inp.s1 * c0x + k1 * inp.n1x
    l1y := inp.s1 * c0y + k1 * inp.n1y
    l1z := inp.s1 * c0z + k1 * inp.n1z
    l1Denom := denom * inp.s1
    l2x := inp.s2 * c0x + k1 * inp.n2x
    l2y := inp.s2 * c0y + k1 * inp.n2y
    l2z := inp.s2 * c0z + k1 * inp.n2z
    l2Denom := denom * inp.s2
    g1Dot1 := e1, g1Dot2 := e2, certOk := 1 }

/-! ## 5. Export 16: General Frame Plane–Cylinder Toroidal Rolling-Ball Fillet -/

/-- 112-byte LP64 `BrepVkFilletPlaneCylTorusIn`. -/
structure VkFilletPlaneCylTorusInModel where
  ccx    : Int
  ccy    : Int
  ccz    : Int
  rCyl   : Int
  cylOut : Int
  cpx    : Int
  cpy    : Int
  cpz    : Int
  wpx    : Int
  wpy    : Int
  wpz    : Int
  radius : Int
  convex : Int
  pad0   : Nat := 0
  deriving DecidableEq, Repr, Inhabited

/-- 224-byte LP64 `BrepVkFilletPlaneCylTorusOut`. -/
structure VkFilletPlaneCylTorusOutModel where
  surfKind   : Nat
  orient     : Int
  frameScale : Nat
  ux         : Int
  uy         : Int
  uz         : Int
  vx         : Int
  vy         : Int
  vz         : Int
  wx         : Int
  wy         : Int
  wz         : Int
  ctorXNum   : Int
  ctorYNum   : Int
  ctorZNum   : Int
  ctorDen    : Int
  o0XNum     : Int
  o0YNum     : Int
  o0ZNum     : Int
  rMaj       : Int
  rMin       : Int
  rCyl       : Int
  axialOff   : Int
  planeSgn   : Int
  cylOut     : Int
  nonSpindle : Nat
  certOk     : Nat
  pad0       : Nat := 0
  deriving DecidableEq, Repr, Inhabited

/-- Validity precondition for `brep_vkfillet_blend_plane_cyl_torus`. -/
def VkFilletPlaneCylTorusValid (fr : VkFilletFrameModel)
    (inp : VkFilletPlaneCylTorusInModel) : Prop :=
  let ps := vkFilletPlaneSgnOfDot fr inp.wpx inp.wpy inp.wpz
  let rmaj := inp.rCyl - inp.convex * inp.cylOut * inp.radius
  fr.Valid ∧
  vkFilletV2InCoord inp.ccx ∧ vkFilletV2InCoord inp.ccy ∧ vkFilletV2InCoord inp.ccz ∧
  vkFilletV2InCoord inp.cpx ∧ vkFilletV2InCoord inp.cpy ∧ vkFilletV2InCoord inp.cpz ∧
  -vkFilletNormBound ≤ inp.wpx ∧ inp.wpx ≤ vkFilletNormBound ∧
  -vkFilletNormBound ≤ inp.wpy ∧ inp.wpy ≤ vkFilletNormBound ∧
  -vkFilletNormBound ≤ inp.wpz ∧ inp.wpz ≤ vkFilletNormBound ∧
  vkFilletV2ValidRadius inp.rCyl ∧ vkFilletV2ValidRadius inp.radius ∧
  vkFilletValidSign inp.cylOut ∧ vkFilletValidSign inp.convex ∧
  inp.radius < rmaj ∧ rmaj ≤ vkFilletV2RMajMax ∧
  inp.wpx = ps * fr.wx ∧ inp.wpy = ps * fr.wy ∧ inp.wpz = ps * fr.wz

/-- Exact integer computation of `brep_vkfillet_blend_plane_cyl_torus`. -/
def vkFilletComputePlaneCylTorusV2 (fr : VkFilletFrameModel)
    (inp : VkFilletPlaneCylTorusInModel) : VkFilletPlaneCylTorusOutModel :=
  let ps := vkFilletPlaneSgnOfDot fr inp.wpx inp.wpy inp.wpz
  let sc : Int := (fr.frameScale : Int)
  let s2 := sc * sc
  let rmaj := inp.rCyl - inp.convex * inp.cylOut * inp.radius
  let dw := (inp.cpx - inp.ccx) * fr.wx + (inp.cpy - inp.ccy) * fr.wy +
    (inp.cpz - inp.ccz) * fr.wz
  let o0x := s2 * inp.ccx + dw * fr.wx
  let o0y := s2 * inp.ccy + dw * fr.wy
  let o0z := s2 * inp.ccz + dw * fr.wz
  let aoff := (-inp.convex) * ps * inp.radius
  let ctk := aoff * sc
  { surfKind := vkFilletSurfTorus, orient := inp.convex, frameScale := fr.frameScale
    ux := fr.ux, uy := fr.uy, uz := fr.uz
    vx := fr.vx, vy := fr.vy, vz := fr.vz
    wx := fr.wx, wy := fr.wy, wz := fr.wz
    ctorXNum := o0x + ctk * fr.wx
    ctorYNum := o0y + ctk * fr.wy
    ctorZNum := o0z + ctk * fr.wz
    ctorDen := s2
    o0XNum := o0x, o0YNum := o0y, o0ZNum := o0z
    rMaj := rmaj, rMin := inp.radius, rCyl := inp.rCyl
    axialOff := aoff, planeSgn := ps, cylOut := inp.cylOut
    nonSpindle := 1, certOk := 1 }

/-! ## 6. Export 17: General 3-Plane Corner Spherical Blend (`SPHERICAL_SURFACE`) -/

/-- 144-byte LP64 `BrepVkFilletCornerSphereIn`. -/
structure VkFilletCornerSphereInModel where
  p0x    : Int
  p0y    : Int
  p0z    : Int
  n1x    : Int
  n1y    : Int
  n1z    : Int
  s1     : Int
  n2x    : Int
  n2y    : Int
  n2z    : Int
  s2     : Int
  n3x    : Int
  n3y    : Int
  n3z    : Int
  s3     : Int
  normQ  : Int
  radius : Int
  convex : Int
  deriving DecidableEq, Repr, Inhabited

/-- 192-byte LP64 `BrepVkFilletCornerSphereOut`. -/
structure VkFilletCornerSphereOutModel where
  surfKind : Nat
  orient   : Int
  radius   : Int
  normQ    : Int
  rSq      : Int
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
  certOk   : Nat
  pad0     : Nat := 0
  deriving DecidableEq, Repr, Inhabited

/-- Exact `3×3` determinant `n1 · (n2 × n3)` for `VkFilletCornerSphereInModel`. -/
def vkFilletCornerSphereDet (inp : VkFilletCornerSphereInModel) : Int :=
  inp.n1x * (inp.n2y * inp.n3z - inp.n2z * inp.n3y) +
  inp.n1y * (inp.n2z * inp.n3x - inp.n2x * inp.n3z) +
  inp.n1z * (inp.n2x * inp.n3y - inp.n2y * inp.n3x)

/-- Validity precondition for `brep_vkfillet_blend_corner_sphere_general`. -/
def VkFilletCornerSphereInValid (inp : VkFilletCornerSphereInModel) : Prop :=
  vkFilletV2InCoord inp.p0x ∧ vkFilletV2InCoord inp.p0y ∧ vkFilletV2InCoord inp.p0z ∧
  VkFilletQNormValid inp.n1x inp.n1y inp.n1z inp.s1 inp.normQ ∧
  VkFilletQNormValid inp.n2x inp.n2y inp.n2z inp.s2 inp.normQ ∧
  VkFilletQNormValid inp.n3x inp.n3y inp.n3z inp.s3 inp.normQ ∧
  vkFilletV2ValidRadius inp.radius ∧ vkFilletValidSign inp.convex ∧
  vkFilletCornerSphereDet inp ≠ 0

/-- Exact integer computation of `brep_vkfillet_blend_corner_sphere_general`. -/
def vkFilletComputeCornerSphereGeneral (inp : VkFilletCornerSphereInModel) :
    VkFilletCornerSphereOutModel :=
  let w1x := inp.n2y * inp.n3z - inp.n2z * inp.n3y
  let w1y := inp.n2z * inp.n3x - inp.n2x * inp.n3z
  let w1z := inp.n2x * inp.n3y - inp.n2y * inp.n3x
  let det := inp.n1x * w1x + inp.n1y * w1y + inp.n1z * w1z
  let w2x := inp.n3y * inp.n1z - inp.n3z * inp.n1y
  let w2y := inp.n3z * inp.n1x - inp.n3x * inp.n1z
  let w2z := inp.n3x * inp.n1y - inp.n3y * inp.n1x
  let w3x := inp.n1y * inp.n2z - inp.n1z * inp.n2y
  let w3y := inp.n1z * inp.n2x - inp.n1x * inp.n2z
  let w3z := inp.n1x * inp.n2y - inp.n1y * inp.n2x
  let e1 := (-inp.convex) * inp.normQ * inp.radius * inp.s1
  let e2 := (-inp.convex) * inp.normQ * inp.radius * inp.s2
  let e3 := (-inp.convex) * inp.normQ * inp.radius * inp.s3
  let ox := e1 * w1x + e2 * w2x + e3 * w3x
  let oy := e1 * w1y + e2 * w2y + e3 * w3y
  let oz := e1 * w1z + e2 * w2z + e3 * w3z
  let denom := if det < 0 then -det else det
  let cx := if det < 0 then denom * inp.p0x - ox else denom * inp.p0x + ox
  let cy := if det < 0 then denom * inp.p0y - oy else denom * inp.p0y + oy
  let cz := if det < 0 then denom * inp.p0z - oz else denom * inp.p0z + oz
  let k := inp.convex * inp.radius * denom
  { surfKind := vkFilletSurfSphere
    orient := inp.convex, radius := inp.radius, normQ := inp.normQ
    rSq := inp.normQ * inp.radius * inp.radius, denom := denom
    cx := cx, cy := cy, cz := cz
    p1x := inp.s1 * cx + k * inp.n1x
    p1y := inp.s1 * cy + k * inp.n1y
    p1z := inp.s1 * cz + k * inp.n1z
    p1Denom := denom * inp.s1
    p2x := inp.s2 * cx + k * inp.n2x
    p2y := inp.s2 * cy + k * inp.n2y
    p2z := inp.s2 * cz + k * inp.n2z
    p2Denom := denom * inp.s2
    p3x := inp.s3 * cx + k * inp.n3x
    p3y := inp.s3 * cy + k * inp.n3y
    p3z := inp.s3 * cz + k * inp.n3z
    p3Denom := denom * inp.s3
    detRaw := det, certOk := 1 }

/-- Extract adjacent dihedral cylinder input for pair `(1, 2)` of a 3-plane corner. -/
def vkFilletCornerPair12 (inp : VkFilletCornerSphereInModel) : VkFilletDihedralCylInModel :=
  ⟨inp.p0x, inp.p0y, inp.p0z, inp.n1x, inp.n1y, inp.n1z, inp.s1,
   inp.n2x, inp.n2y, inp.n2z, inp.s2, inp.normQ, inp.radius, inp.convex⟩

/-- Extract adjacent dihedral cylinder input for pair `(2, 3)` of a 3-plane corner. -/
def vkFilletCornerPair23 (inp : VkFilletCornerSphereInModel) : VkFilletDihedralCylInModel :=
  ⟨inp.p0x, inp.p0y, inp.p0z, inp.n2x, inp.n2y, inp.n2z, inp.s2,
   inp.n3x, inp.n3y, inp.n3z, inp.s3, inp.normQ, inp.radius, inp.convex⟩

/-- Extract adjacent dihedral cylinder input for pair `(3, 1)` of a 3-plane corner. -/
def vkFilletCornerPair31 (inp : VkFilletCornerSphereInModel) : VkFilletDihedralCylInModel :=
  ⟨inp.p0x, inp.p0y, inp.p0z, inp.n3x, inp.n3y, inp.n3z, inp.s3,
   inp.n1x, inp.n1y, inp.n1z, inp.s1, inp.normQ, inp.radius, inp.convex⟩

/-! ## 7. Exact `CReal³` Semantics for All 5 V2 Exports -/

/-- Exact `CReal³` rational point `(x, y, z) / d`. -/
noncomputable def vkFilletRatPt3Real (x y z d : Int) : Pt3Real :=
  pt3Scale ((1 : CReal) / vkFilletRealOfInt d) (vkFilletPt3OfInt x y z)

/-- Exact `CReal³` unit frame vectors `U_hat, V_hat, W_hat` of `VkFilletFrameModel`. -/
noncomputable def vkFilletFrameUHatReal (fr : VkFilletFrameModel) : Pt3Real :=
  vkFilletRatPt3Real fr.ux fr.uy fr.uz (fr.frameScale : Int)

noncomputable def vkFilletFrameVHatReal (fr : VkFilletFrameModel) : Pt3Real :=
  vkFilletRatPt3Real fr.vx fr.vy fr.vz (fr.frameScale : Int)

noncomputable def vkFilletFrameWHatReal (fr : VkFilletFrameModel) : Pt3Real :=
  vkFilletRatPt3Real fr.wx fr.wy fr.wz (fr.frameScale : Int)

/-- Parametric trim line 1 of `VkFilletDihedralChamferOutModel` in `CReal³`. -/
noncomputable def vkFilletChamferTrim1LineReal (out : VkFilletDihedralChamferOutModel)
    (t : CReal) : Pt3Real :=
  pt3Add (vkFilletRatPt3Real out.q1x out.q1y out.q1z out.qDen)
    (pt3Scale t (vkFilletPt3OfInt out.ax out.ay out.az))

/-- Parametric trim line 2 of `VkFilletDihedralChamferOutModel` in `CReal³`. -/
noncomputable def vkFilletChamferTrim2LineReal (out : VkFilletDihedralChamferOutModel)
    (t : CReal) : Pt3Real :=
  pt3Add (vkFilletRatPt3Real out.q2x out.q2y out.q2z out.qDen)
    (pt3Scale t (vkFilletPt3OfInt out.ax out.ay out.az))

/-- Exact `CReal³` cone implicit polynomial `F_cone(p) = r2² (X² + Y²) - r1² Z²` relative to
the rational apex `C_cone` in orthonormal frame `(U_hat, V_hat, W_hat)`. -/
noncomputable def vkFilletCountersinkConePolyReal (fr : VkFilletFrameModel)
    (out : VkFilletCountersinkOutModel) (p : Pt3Real) : CReal :=
  let apex := vkFilletRatPt3Real out.apexXNum out.apexYNum out.apexZNum out.apexDen
  let d := pt3Sub p apex
  let lx := pt3Dot d (vkFilletFrameUHatReal fr)
  let ly := pt3Dot d (vkFilletFrameVHatReal fr)
  let lz := pt3Dot d (vkFilletFrameWHatReal fr)
  let r1 := vkFilletRealOfInt out.r1
  let r2 := vkFilletRealOfInt out.r2
  (r2 * r2) * (lx * lx + ly * ly) - (r1 * r1) * (lz * lz)

/-- Predicate that `p : Pt3Real` lies on the plane-trim circle of a countersink (`z = 0`). -/
def VkFilletCountersinkOnPlaneCircle (fr : VkFilletFrameModel)
    (out : VkFilletCountersinkOutModel) (p : Pt3Real) : Prop :=
  let o0 := vkFilletRatPt3Real out.o0XNum out.o0YNum out.o0ZNum out.o0Den
  let d := pt3Sub p o0
  let lx := pt3Dot d (vkFilletFrameUHatReal fr)
  let ly := pt3Dot d (vkFilletFrameVHatReal fr)
  let lz := pt3Dot d (vkFilletFrameWHatReal fr)
  let rPl := vkFilletRealOfInt out.rPlane
  lz = 0 ∧ lx * lx + ly * ly = rPl * rPl

/-- Predicate that `p : Pt3Real` lies on the cylinder-trim circle (`z = -planeSgn * d_ax`). -/
def VkFilletCountersinkOnCylCircle (fr : VkFilletFrameModel)
    (out : VkFilletCountersinkOutModel) (p : Pt3Real) : Prop :=
  let o0 := vkFilletRatPt3Real out.o0XNum out.o0YNum out.o0ZNum out.o0Den
  let d := pt3Sub p o0
  let lx := pt3Dot d (vkFilletFrameUHatReal fr)
  let ly := pt3Dot d (vkFilletFrameVHatReal fr)
  let lz := pt3Dot d (vkFilletFrameWHatReal fr)
  let rCyl := vkFilletRealOfInt out.rCyl
  lz = -(vkFilletRealOfInt out.planeSgn * vkFilletRealOfInt out.r2) ∧
  lx * lx + ly * ly = rCyl * rCyl

/-- Spine line `C(t)` of `VkFilletDihedralCylOutModel` in `CReal³`. -/
noncomputable def vkFilletDihedralCylSpineReal (out : VkFilletDihedralCylOutModel)
    (t : CReal) : Pt3Real :=
  pt3Add (vkFilletRatPt3Real out.c0x out.c0y out.c0z out.denom)
    (pt3Scale t (vkFilletPt3OfInt out.ax out.ay out.az))

/-- Tangency line 1 `L1(t)` of `VkFilletDihedralCylOutModel` in `CReal³`. -/
noncomputable def vkFilletDihedralCylL1Real (out : VkFilletDihedralCylOutModel)
    (t : CReal) : Pt3Real :=
  pt3Add (vkFilletRatPt3Real out.l1x out.l1y out.l1z out.l1Denom)
    (pt3Scale t (vkFilletPt3OfInt out.ax out.ay out.az))

/-- Tangency line 2 `L2(t)` of `VkFilletDihedralCylOutModel` in `CReal³`. -/
noncomputable def vkFilletDihedralCylL2Real (out : VkFilletDihedralCylOutModel)
    (t : CReal) : Pt3Real :=
  pt3Add (vkFilletRatPt3Real out.l2x out.l2y out.l2z out.l2Denom)
    (pt3Scale t (vkFilletPt3OfInt out.ax out.ay out.az))

/-- Exact degree-4 implicit torus polynomial `F_torus(p)` in arbitrary frame `(U,V,W)`. -/
noncomputable def vkFilletTorusV2PolyReal (fr : VkFilletFrameModel)
    (out : VkFilletPlaneCylTorusOutModel) (p : Pt3Real) : CReal :=
  let ctor := vkFilletRatPt3Real out.ctorXNum out.ctorYNum out.ctorZNum out.ctorDen
  let d := pt3Sub p ctor
  let lx := pt3Dot d (vkFilletFrameUHatReal fr)
  let ly := pt3Dot d (vkFilletFrameVHatReal fr)
  let lz := pt3Dot d (vkFilletFrameWHatReal fr)
  let rho2 := lx * lx + ly * ly
  let R := vkFilletRealOfInt out.rMaj
  let r := vkFilletRealOfInt out.rMin
  let S := rho2 + lz * lz + R * R - r * r
  S * S - (4 : CReal) * (R * R) * rho2

/-- Exact world-space quartic gradient `∇F_torus(p)` in arbitrary orthonormal frame `(U,V,W)`. -/
noncomputable def vkFilletTorusV2GradReal (fr : VkFilletFrameModel)
    (out : VkFilletPlaneCylTorusOutModel) (p : Pt3Real) : Pt3Real :=
  let ctor := vkFilletRatPt3Real out.ctorXNum out.ctorYNum out.ctorZNum out.ctorDen
  let d := pt3Sub p ctor
  let uH := vkFilletFrameUHatReal fr
  let vH := vkFilletFrameVHatReal fr
  let wH := vkFilletFrameWHatReal fr
  let lx := pt3Dot d uH
  let ly := pt3Dot d vH
  let lz := pt3Dot d wH
  let rho2 := lx * lx + ly * ly
  let R := vkFilletRealOfInt out.rMaj
  let r := vkFilletRealOfInt out.rMin
  let S := rho2 + lz * lz + R * R - r * r
  let cRad := (4 : CReal) * (S - (2 : CReal) * (R * R))
  let cAx := (4 : CReal) * lz * S
  pt3Add (pt3Add (pt3Scale (cRad * lx) uH) (pt3Scale (cRad * ly) vH)) (pt3Scale cAx wH)

/-- Predicate that `p : Pt3Real` lies on the plane tangency ring of `PlaneCylTorusOut`. -/
def VkFilletTorusV2OnPlaneRing (fr : VkFilletFrameModel)
    (out : VkFilletPlaneCylTorusOutModel) (p : Pt3Real) : Prop :=
  let o0 := vkFilletRatPt3Real out.o0XNum out.o0YNum out.o0ZNum out.ctorDen
  let d := pt3Sub p o0
  let lx := pt3Dot d (vkFilletFrameUHatReal fr)
  let ly := pt3Dot d (vkFilletFrameVHatReal fr)
  let lz := pt3Dot d (vkFilletFrameWHatReal fr)
  let R := vkFilletRealOfInt out.rMaj
  lz = 0 ∧ lx * lx + ly * ly = R * R

/-- Predicate that `p : Pt3Real` lies on the cylinder tangency ring of `PlaneCylTorusOut`. -/
def VkFilletTorusV2OnCylRing (fr : VkFilletFrameModel)
    (out : VkFilletPlaneCylTorusOutModel) (p : Pt3Real) : Prop :=
  let ctor := vkFilletRatPt3Real out.ctorXNum out.ctorYNum out.ctorZNum out.ctorDen
  let d := pt3Sub p ctor
  let lx := pt3Dot d (vkFilletFrameUHatReal fr)
  let ly := pt3Dot d (vkFilletFrameVHatReal fr)
  let lz := pt3Dot d (vkFilletFrameWHatReal fr)
  let rc := vkFilletRealOfInt out.rCyl
  lz = 0 ∧ lx * lx + ly * ly = rc * rc

/-- Exact `CReal³` sphere center `C_sph` of `VkFilletCornerSphereOutModel`. -/
noncomputable def vkFilletCornerSphereCenterReal (out : VkFilletCornerSphereOutModel) : Pt3Real :=
  vkFilletRatPt3Real out.cx out.cy out.cz out.denom

/-- Exact `CReal³` contact point `P_i` (`i ∈ {1, 2, 3}`) of `VkFilletCornerSphereOutModel`. -/
noncomputable def vkFilletCornerSphereContactReal (out : VkFilletCornerSphereOutModel) :
    Nat → Pt3Real
  | 1 => vkFilletRatPt3Real out.p1x out.p1y out.p1z out.p1Denom
  | 2 => vkFilletRatPt3Real out.p2x out.p2y out.p2z out.p2Denom
  | _ => vkFilletRatPt3Real out.p3x out.p3y out.p3z out.p3Denom

end

end LeanQbe.T.Examples.BRep.Ref
