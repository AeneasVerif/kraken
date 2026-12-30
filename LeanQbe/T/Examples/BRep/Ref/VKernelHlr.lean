/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Flint.Ref.Real
public import LeanQbe.T.Examples.BRep.Ref.Set3
public import LeanQbe.T.Examples.BRep.Ref.SuperpowersSet3

/-!
# Pure Mathematical Reference Model for Stage V5a `NativeBRepVKernelHlr`
  (`BRep/Ref/VKernelHlr.lean`)

Zero-Mathlib, `[P-Ref]`-pure mathematical definitions (`0` theorems/lemmas, `0` C0/Spec/Proof
imports, `100%` `@[expose]`, all `CReal`/`Rat` value defs marked `noncomputable def`) for
exact dual-arch pure-GPR 2D Analytical HLR & Occlusion:
1. Exact overflow-safe bounds (`|coord, basis| <= 2^18`, `1 <= scale <= 2^18`, cone `<= 2^13`).
2. Exact scaled right-handed orthographic camera model (`VkHlrCameraModel`, `M^T M = s^2 I`,
   `det = +s^3`) and 3D->2D projection (`vkHlrProjectPt`, `vkHlrProjectTri`, `vkHlrProjectEdge`).
3. Exact analytical silhouette models:
   - Polyhedral sharp silhouette & crease edges (`vkHlrClassifyPolyEdge`, `vkHlrEmitPolySilhEdges`).
   - Cylinder silhouette tangent `t = a x d` & implicit grazing surface (`vkHlrCylImplicit`).
   - Sphere silhouette circle (`vkHlrSphereImplicit`) & cone silhouette discriminant
     (`vkHlrConeSilhDisc`).
4. Exact 2D edge-occluder intersection splitting (`vkHlrSegCrossParam`, `vkHlrSplitEdge`),
   exact rational monotone ordering (`VkHlrSplitsStrictlyMono`), exact interior witness selection
   (`vkHlrInteriorWitness`), exact 128-bit cleared-denominator midpoint ray-triangle occlusion
   (`vkHlrRayHitsTriFront`), segment visibility (`vkHlrClassifySegVis`), and full HLR pipeline.
5. `CReal^3` (`Set3`) embeddings bridging directly to `SuperpowersSet3.HlrVisible2D`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.BRep.Ref

open LeanQbe.T.Examples.Flint.Ref

@[expose] public section

/-! ## 1. Overflow-Safe Bounds & Status / Kind Constants -/

/-- Maximum flat array element count (`< 2^26`, stride `96` stays `<< 2^64`). -/
def vkHlrMaxCount : Nat := 0x03FFFFFF

/-- Symmetric coordinate, normal, and camera-basis bound `2^18 = 262,144`. -/
def vkHlrCoordBound : Int := 262144

/-- Symmetric cone axis / scale / radius / height bound `2^13 = 8,192`. -/
def vkHlrConeBound : Int := 8192

/-- Arithmetic midpoint denominator threshold `2^30 = 1,073,741,824`. -/
def vkHlrMidDenLimit : Nat := 1073741824

/-- Maximum split parameter denominator `2^61` (closed under midpoint & Farey mediant `<= 2^62`). -/
def vkHlrSplitMaxDen : Nat := 2305843009213693952

/-- Maximum accepted denominator `2^62` for `brep_vkhlr_ray_hits_tri_front`. -/
def vkHlrMaxDen : Nat := 4611686018427387904

/-- Sentinel `occluder_id` when a segment is visible (`UINT64_MAX`). -/
def vkHlrNoOccluder : Nat := 0xFFFFFFFFFFFFFFFF

/-- Visibility classification codes. -/
def vkHlrVisHidden : Nat := 0
def vkHlrVisVisible : Nat := 1

/-- Edge classification codes. -/
def vkHlrEdgeSilhouette : Nat := 1
def vkHlrEdgeCreaseFront : Nat := 2
def vkHlrEdgeCreaseBack : Nat := 3
def vkHlrEdgeQuadricSilh : Nat := 4

/-- Face orientation codes relative to view direction. -/
def vkHlrFaceBack : Nat := 0
def vkHlrFaceFront : Nat := 1
def vkHlrFaceGrazing : Nat := 2

/-- Symmetric coordinate bound `|v| <= 2^18`. -/
def vkHlrInCoord (v : Int) : Prop :=
  -vkHlrCoordBound ≤ v ∧ v ≤ vkHlrCoordBound

/-- Positive camera scale bound `1 <= s <= 2^18`. -/
def vkHlrValidScale (s : Int) : Prop :=
  1 ≤ s ∧ s ≤ vkHlrCoordBound

/-- Symmetric cone component bound `|v| <= 2^13`. -/
def vkHlrInConeCoord (v : Int) : Prop :=
  -vkHlrConeBound ≤ v ∧ v ≤ vkHlrConeBound

/-- Positive cone parameter bound `1 <= v <= 2^13`. -/
def vkHlrValidConePos (v : Int) : Prop :=
  1 ≤ v ∧ v ≤ vkHlrConeBound

/-! ## 2. LP64 Struct Models -/

/-- Exact 128-byte `BrepVkHlrCamera` model (`u, v, d` scaled orthogonal basis with scale `s`). -/
structure VkHlrCameraModel where
  ox   : Int
  oy   : Int
  oz   : Int
  ux   : Int
  uy   : Int
  uz   : Int
  vx   : Int
  vy   : Int
  vz   : Int
  dx   : Int
  dy   : Int
  dz   : Int
  s    : Int
  pad0 : Int
  pad1 : Int
  pad2 : Int
  deriving DecidableEq, Repr, Inhabited

/-- Exact 32-byte 3D integer point `BrepVkHlrPt3`. -/
structure VkHlrPt3Model where
  x   : Int
  y   : Int
  z   : Int
  pad : Int
  deriving DecidableEq, Repr, Inhabited

/-- Exact 32-byte projected 2D point + depth `BrepVkHlrProjPt`. -/
structure VkHlrProjPtModel where
  u     : Int
  v     : Int
  depth : Int
  s     : Int
  deriving DecidableEq, Repr, Inhabited

/-- Exact 64-byte projected 2D edge segment `BrepVkHlrProjEdge`. -/
structure VkHlrProjEdgeModel where
  u0        : Int
  v0        : Int
  z0        : Int
  u1        : Int
  v1        : Int
  z1        : Int
  edgeKind  : Nat
  srcEdgeId : Nat
  deriving DecidableEq, Repr, Inhabited

/-- Exact 96-byte 3D polyhedral edge with adjacent outward face normals `BrepVkHlrPolyEdge`. -/
structure VkHlrPolyEdgeModel where
  x0  : Int
  y0  : Int
  z0  : Int
  x1  : Int
  y1  : Int
  z1  : Int
  nlx : Int
  nly : Int
  nlz : Int
  nrx : Int
  nry : Int
  nrz : Int
  deriving DecidableEq, Repr, Inhabited

/-- Exact 96-byte 3D occluder triangle `BrepVkHlrTri3`. -/
structure VkHlrTri3Model where
  x0     : Int
  y0     : Int
  z0     : Int
  x1     : Int
  y1     : Int
  z1     : Int
  x2     : Int
  y2     : Int
  z2     : Int
  faceId : Nat
  pad0   : Nat
  pad1   : Nat
  deriving DecidableEq, Repr, Inhabited

/-- Exact 96-byte projected front-facing occluder triangle `BrepVkHlrProjTri`. -/
structure VkHlrProjTriModel where
  ua     : Int
  va     : Int
  za     : Int
  ub     : Int
  vb     : Int
  zb     : Int
  uc     : Int
  vc     : Int
  zc     : Int
  area2  : Int
  faceId : Nat
  pad    : Nat
  deriving DecidableEq, Repr, Inhabited

/-- Exact 16-byte rational split parameter `t = p / q` (`BrepVkHlrSplitParam`). -/
structure VkHlrSplitModel where
  p : Nat
  q : Nat
  deriving DecidableEq, Repr, Inhabited

/-- Exact 96-byte output classified 2D HLR segment `BrepVkHlrOutSeg`. -/
structure VkHlrOutSegModel where
  u0         : Int
  v0         : Int
  u1         : Int
  v1         : Int
  p0         : Nat
  q0         : Nat
  p1         : Nat
  q1         : Nat
  visFlag    : Nat
  edgeKind   : Nat
  occluderId : Nat
  srcEdgeId  : Nat
  deriving DecidableEq, Repr, Inhabited

/-- Exact 64-byte cylinder input `BrepVkHlrCylIn`. -/
structure VkHlrCylInModel where
  cx     : Int
  cy     : Int
  cz     : Int
  ax     : Int
  ay     : Int
  az     : Int
  radius : Int
  pad    : Int
  deriving DecidableEq, Repr, Inhabited

/-- Exact 128-byte cylinder silhouette output `BrepVkHlrCylSilhOut`. -/
structure VkHlrCylSilhOutModel where
  hasSilh : Nat
  tx      : Int
  ty      : Int
  tz      : Int
  cu      : Int
  cv      : Int
  cz      : Int
  au      : Int
  av      : Int
  az      : Int
  tu      : Int
  tv      : Int
  radius  : Int
  camS    : Int
  pad0    : Int
  pad1    : Int
  deriving DecidableEq, Repr, Inhabited

/-- Exact 32-byte sphere input `BrepVkHlrSphereIn`. -/
structure VkHlrSphereInModel where
  cx     : Int
  cy     : Int
  cz     : Int
  radius : Int
  deriving DecidableEq, Repr, Inhabited

/-- Exact 64-byte sphere silhouette output `BrepVkHlrSphereSilhOut`. -/
structure VkHlrSphereSilhOutModel where
  cu      : Int
  cv      : Int
  cz      : Int
  rScaled : Int
  radius  : Int
  camS    : Int
  pad0    : Int
  pad1    : Int
  deriving DecidableEq, Repr, Inhabited

/-- Exact 64-byte cone input `BrepVkHlrConeIn`. -/
structure VkHlrConeInModel where
  vx    : Int
  vy    : Int
  vz    : Int
  ax    : Int
  ay    : Int
  az    : Int
  rBase : Int
  hCone : Int
  deriving DecidableEq, Repr, Inhabited

/-- Exact 96-byte cone silhouette output `BrepVkHlrConeSilhOut`. -/
structure VkHlrConeSilhOutModel where
  nGen        : Nat
  tx          : Int
  ty          : Int
  tz          : Int
  da          : Int
  crossNormSq : Nat
  vu          : Int
  vv          : Int
  vz          : Int
  au          : Int
  av          : Int
  az          : Int
  deriving DecidableEq, Repr, Inhabited

/-! ## 3. Exact Integer Camera, Projection, & 2D Orientation Predicates -/

/-- Exact integer camera determinant `u · (v × d)`. -/
def VkHlrCameraModel.detInt (c : VkHlrCameraModel) : Int :=
  c.ux * (c.vy * c.dz - c.vz * c.dy) -
  c.uy * (c.vx * c.dz - c.vz * c.dx) +
  c.uz * (c.vx * c.dy - c.vy * c.dx)

/-- Overflow-safe bounds on all camera fields. -/
def VkHlrCameraModel.Bounded (c : VkHlrCameraModel) : Prop :=
  vkHlrValidScale c.s ∧
  vkHlrInCoord c.ox ∧ vkHlrInCoord c.oy ∧ vkHlrInCoord c.oz ∧
  vkHlrInCoord c.ux ∧ vkHlrInCoord c.uy ∧ vkHlrInCoord c.uz ∧
  vkHlrInCoord c.vx ∧ vkHlrInCoord c.vy ∧ vkHlrInCoord c.vz ∧
  vkHlrInCoord c.dx ∧ vkHlrInCoord c.dy ∧ vkHlrInCoord c.dz

/-- Exact right-handed scaled orthogonal camera predicate (`M^T M = s^2 I ∧ det = +s^3`). -/
def VkHlrCameraOk (c : VkHlrCameraModel) : Prop :=
  c.Bounded ∧
  c.ux * c.ux + c.uy * c.uy + c.uz * c.uz = c.s * c.s ∧
  c.vx * c.vx + c.vy * c.vy + c.vz * c.vz = c.s * c.s ∧
  c.dx * c.dx + c.dy * c.dy + c.dz * c.dz = c.s * c.s ∧
  c.ux * c.vx + c.uy * c.vy + c.uz * c.vz = 0 ∧
  c.ux * c.dx + c.uy * c.dy + c.uz * c.dz = 0 ∧
  c.vx * c.dx + c.vy * c.dy + c.vz * c.dz = 0 ∧
  c.detInt = c.s * c.s * c.s

/-- Exact 3D point well-formedness (`|x, y, z| <= 2^18`). -/
def VkHlrPt3Wf (p : VkHlrPt3Model) : Prop :=
  vkHlrInCoord p.x ∧ vkHlrInCoord p.y ∧ vkHlrInCoord p.z

/-- Exact integer 3D->2D orthographic projection `(u·(p-o), v·(p-o), d·(p-o), s)`. -/
def vkHlrProjectPt (c : VkHlrCameraModel) (x y z : Int) : VkHlrProjPtModel :=
  let rx := x - c.ox
  let ry := y - c.oy
  let rz := z - c.oz
  { u := c.ux * rx + c.uy * ry + c.uz * rz
    v := c.vx * rx + c.vy * ry + c.vz * rz
    depth := c.dx * rx + c.dy * ry + c.dz * rz
    s := c.s }

/-- Exact 2D projected point bound check (`|u, v, depth| <= 2^18`). -/
def VkHlrProjPtBounded (p : VkHlrProjPtModel) : Prop :=
  vkHlrInCoord p.u ∧ vkHlrInCoord p.v ∧ vkHlrInCoord p.depth

/-- Exact 2D projected edge well-formedness (`|u0, v0, z0, u1, v1, z1| <= 2^18`). -/
def VkHlrProjEdgeWf (e : VkHlrProjEdgeModel) : Prop :=
  vkHlrInCoord e.u0 ∧ vkHlrInCoord e.v0 ∧ vkHlrInCoord e.z0 ∧
  vkHlrInCoord e.u1 ∧ vkHlrInCoord e.v1 ∧ vkHlrInCoord e.z1

/-- Exact integer 2D orientation determinant `(bx - ax)*(cy - ay) - (by - ay)*(cx - ax)`. -/
def vkHlrOrient2d (ax ay bx by_ cx cy : Int) : Int :=
  (bx - ax) * (cy - ay) - (by_ - ay) * (cx - ax)

/-- Exact 2D signed double-area of projected triangle `T`. -/
def VkHlrProjTriModel.calcArea2 (t : VkHlrProjTriModel) : Int :=
  vkHlrOrient2d t.ua t.va t.ub t.vb t.uc t.vc

/-- Exact projected front-facing triangle well-formedness (`|coords| <= 2^18`, `area2 > 0`). -/
def VkHlrProjTriWf (t : VkHlrProjTriModel) : Prop :=
  vkHlrInCoord t.ua ∧ vkHlrInCoord t.va ∧ vkHlrInCoord t.za ∧
  vkHlrInCoord t.ub ∧ vkHlrInCoord t.vb ∧ vkHlrInCoord t.zb ∧
  vkHlrInCoord t.uc ∧ vkHlrInCoord t.vc ∧ vkHlrInCoord t.zc ∧
  t.area2 = t.calcArea2 ∧ 0 < t.area2

/-- Exact 3D triangle well-formedness (`|coords| <= 2^18` and projected coords `<= 2^18`). -/
def VkHlrTri3Wf (c : VkHlrCameraModel) (t : VkHlrTri3Model) : Prop :=
  vkHlrInCoord t.x0 ∧ vkHlrInCoord t.y0 ∧ vkHlrInCoord t.z0 ∧
  vkHlrInCoord t.x1 ∧ vkHlrInCoord t.y1 ∧ vkHlrInCoord t.z1 ∧
  vkHlrInCoord t.x2 ∧ vkHlrInCoord t.y2 ∧ vkHlrInCoord t.z2 ∧
  VkHlrProjPtBounded (vkHlrProjectPt c t.x0 t.y0 t.z0) ∧
  VkHlrProjPtBounded (vkHlrProjectPt c t.x1 t.y1 t.z1) ∧
  VkHlrProjPtBounded (vkHlrProjectPt c t.x2 t.y2 t.z2)

/-- Project a 3D triangle into `VkHlrProjTriModel`. -/
def vkHlrProjectTri (c : VkHlrCameraModel) (t : VkHlrTri3Model) : VkHlrProjTriModel :=
  let a := vkHlrProjectPt c t.x0 t.y0 t.z0
  let b := vkHlrProjectPt c t.x1 t.y1 t.z1
  let q := vkHlrProjectPt c t.x2 t.y2 t.z2
  { ua := a.u, va := a.v, za := a.depth
    ub := b.u, vb := b.v, zb := b.depth
    uc := q.u, vc := q.v, zc := q.depth
    area2 := vkHlrOrient2d a.u a.v b.u b.v q.u q.v
    faceId := t.faceId, pad := 0 }

/-- Filter & project front-facing triangles (`area2 > 0`). -/
def vkHlrProjectFrontTris (c : VkHlrCameraModel) :
    List VkHlrTri3Model → List VkHlrProjTriModel
  | [] => []
  | t :: rest =>
      let pt := vkHlrProjectTri c t
      if 0 < pt.area2 then pt :: vkHlrProjectFrontTris c rest
      else vkHlrProjectFrontTris c rest

/-- Exact face orientation code relative to camera view direction `d`. -/
def vkHlrClassifyFaceCode (c : VkHlrCameraModel) (nx ny nz : Int) : Nat :=
  let dot := nx * c.dx + ny * c.dy + nz * c.dz
  if 0 < dot then vkHlrFaceFront
  else if dot = 0 then vkHlrFaceGrazing
  else vkHlrFaceBack

/-- Non-zero normal predicate `|nx, ny, nz| <= 2^18 ∧ (nx, ny, nz) ≠ (0, 0, 0)`. -/
def VkHlrNormalWf (nx ny nz : Int) : Prop :=
  vkHlrInCoord nx ∧ vkHlrInCoord ny ∧ vkHlrInCoord nz ∧ (nx ≠ 0 ∨ ny ≠ 0 ∨ nz ≠ 0)

/-! ## 4. Analytic Silhouette Models (Polyhedral, Cylinder, Sphere, Cone) -/

/-- Well-formedness of one 3D polyhedral edge under camera `c`. -/
def VkHlrPolyEdgeWf (c : VkHlrCameraModel) (e : VkHlrPolyEdgeModel) : Prop :=
  vkHlrInCoord e.x0 ∧ vkHlrInCoord e.y0 ∧ vkHlrInCoord e.z0 ∧
  vkHlrInCoord e.x1 ∧ vkHlrInCoord e.y1 ∧ vkHlrInCoord e.z1 ∧
  VkHlrNormalWf e.nlx e.nly e.nlz ∧ VkHlrNormalWf e.nrx e.nry e.nrz ∧
  VkHlrProjPtBounded (vkHlrProjectPt c e.x0 e.y0 e.z0) ∧
  VkHlrProjPtBounded (vkHlrProjectPt c e.x1 e.y1 e.z1)

/-- Sign of an integer in `{-1, 0, 1}`. -/
def vkHlrSignInt (v : Int) : Int :=
  if 0 < v then 1 else if v < 0 then -1 else 0

/-- Classify a polyhedral edge under camera `c` and `mode` (`0` = silh only, `!= 0` = +creases).
Skips coplanar identically-oriented face pairs (`n_L × n_R = 0 ∧ n_L · n_R > 0`) before checking
silhouette/crease status, so grazing coplanar triangulation diagonals are never emitted.
Returns `0` if skipped, else `edgeKind ∈ {1, 2, 3}`. -/
def vkHlrClassifyPolyEdge (c : VkHlrCameraModel) (e : VkHlrPolyEdgeModel) (mode : Nat) : Nat :=
  let cx := e.nly * e.nrz - e.nlz * e.nry
  let cy := e.nlz * e.nrx - e.nlx * e.nrz
  let cz := e.nlx * e.nry - e.nly * e.nrx
  let dotNN := e.nlx * e.nrx + e.nly * e.nry + e.nlz * e.nrz
  if cx = 0 ∧ cy = 0 ∧ cz = 0 ∧ 0 < dotNN then
    0
  else
    let dL := e.nlx * c.dx + e.nly * c.dy + e.nlz * c.dz
    let dR := e.nrx * c.dx + e.nry * c.dy + e.nrz * c.dz
    let sL := vkHlrSignInt dL
    let sR := vkHlrSignInt dR
    if sL * sR ≤ 0 then
      vkHlrEdgeSilhouette
    else if mode = 0 then
      0
    else if 0 < dL then
      vkHlrEdgeCreaseFront
    else
      vkHlrEdgeCreaseBack

/-- Emit projected polyhedral silhouette & sharp crease edges starting at index `idx`. -/
def vkHlrEmitPolySilhEdgesAux (c : VkHlrCameraModel) (mode : Nat) :
    Nat → List VkHlrPolyEdgeModel → List VkHlrProjEdgeModel
  | _, [] => []
  | idx, e :: rest =>
      let kind := vkHlrClassifyPolyEdge c e mode
      let tail := vkHlrEmitPolySilhEdgesAux c mode (idx + 1) rest
      if kind = 0 then tail
      else
        let p0 := vkHlrProjectPt c e.x0 e.y0 e.z0
        let p1 := vkHlrProjectPt c e.x1 e.y1 e.z1
        { u0 := p0.u, v0 := p0.v, z0 := p0.depth
          u1 := p1.u, v1 := p1.v, z1 := p1.depth
          edgeKind := kind, srcEdgeId := idx } :: tail

/-- Emit projected polyhedral silhouette & sharp crease edges. -/
def vkHlrEmitPolySilhEdges (c : VkHlrCameraModel) (mode : Nat)
    (es : List VkHlrPolyEdgeModel) : List VkHlrProjEdgeModel :=
  vkHlrEmitPolySilhEdgesAux c mode 0 es

/-- Cylinder input well-formedness. -/
def VkHlrCylInWf (cyl : VkHlrCylInModel) : Prop :=
  vkHlrInCoord cyl.cx ∧ vkHlrInCoord cyl.cy ∧ vkHlrInCoord cyl.cz ∧
  VkHlrNormalWf cyl.ax cyl.ay cyl.az ∧ vkHlrValidScale cyl.radius

/-- Exact cylinder silhouette output model (`t = a × d`). -/
def vkHlrEmitCylSilh (c : VkHlrCameraModel) (cyl : VkHlrCylInModel) : VkHlrCylSilhOutModel :=
  let tx := cyl.ay * c.dz - cyl.az * c.dy
  let ty := cyl.az * c.dx - cyl.ax * c.dz
  let tz := cyl.ax * c.dy - cyl.ay * c.dx
  let hasSilh := if tx = 0 ∧ ty = 0 ∧ tz = 0 then 0 else 1
  let pc := vkHlrProjectPt c cyl.cx cyl.cy cyl.cz
  let au := c.ux * cyl.ax + c.uy * cyl.ay + c.uz * cyl.az
  let av := c.vx * cyl.ax + c.vy * cyl.ay + c.vz * cyl.az
  let az := c.dx * cyl.ax + c.dy * cyl.ay + c.dz * cyl.az
  let tu := tx * c.ux + ty * c.uy + tz * c.uz
  let tv := tx * c.vx + ty * c.vy + tz * c.vz
  { hasSilh := hasSilh, tx := tx, ty := ty, tz := tz
    cu := pc.u, cv := pc.v, cz := pc.depth
    au := au, av := av, az := az, tu := tu, tv := tv
    radius := cyl.radius, camS := c.s, pad0 := 0, pad1 := 0 }

/-- Sphere input well-formedness. -/
def VkHlrSphereInWf (sph : VkHlrSphereInModel) : Prop :=
  vkHlrInCoord sph.cx ∧ vkHlrInCoord sph.cy ∧ vkHlrInCoord sph.cz ∧
  vkHlrValidScale sph.radius

/-- Exact sphere silhouette output model. -/
def vkHlrEmitSphereSilh (c : VkHlrCameraModel) (sph : VkHlrSphereInModel) :
    VkHlrSphereSilhOutModel :=
  let pc := vkHlrProjectPt c sph.cx sph.cy sph.cz
  { cu := pc.u, cv := pc.v, cz := pc.depth
    rScaled := c.s * sph.radius, radius := sph.radius, camS := c.s
    pad0 := 0, pad1 := 0 }

/-- Cone input well-formedness (camera scale `<= 2^13`, cone axis/r/h `<= 2^13`). -/
def VkHlrConeInWf (c : VkHlrCameraModel) (cone : VkHlrConeInModel) : Prop :=
  c.s ≤ vkHlrConeBound ∧
  vkHlrInCoord cone.vx ∧ vkHlrInCoord cone.vy ∧ vkHlrInCoord cone.vz ∧
  vkHlrInConeCoord cone.ax ∧ vkHlrInConeCoord cone.ay ∧ vkHlrInConeCoord cone.az ∧
  (cone.ax ≠ 0 ∨ cone.ay ≠ 0 ∨ cone.az ≠ 0) ∧
  vkHlrValidConePos cone.rBase ∧ vkHlrValidConePos cone.hCone

/-- Exact cone silhouette output model (`r^2*(d·a)^2` vs `h^2*‖a×d‖^2`). -/
def vkHlrEmitConeSilh (c : VkHlrCameraModel) (cone : VkHlrConeInModel) : VkHlrConeSilhOutModel :=
  let tx := cone.ay * c.dz - cone.az * c.dy
  let ty := cone.az * c.dx - cone.ax * c.dz
  let tz := cone.ax * c.dy - cone.ay * c.dx
  let da := cone.ax * c.dx + cone.ay * c.dy + cone.az * c.dz
  let crossSq : Nat := (tx * tx + ty * ty + tz * tz).toNat
  let lhs : Nat := (cone.rBase * cone.rBase).toNat * (da * da).toNat
  let rhs : Nat := (cone.hCone * cone.hCone).toNat * crossSq
  let nGen : Nat := if lhs < rhs then 2 else if lhs = rhs then 1 else 0
  let pv := vkHlrProjectPt c cone.vx cone.vy cone.vz
  let au := c.ux * cone.ax + c.uy * cone.ay + c.uz * cone.az
  let av := c.vx * cone.ax + c.vy * cone.ay + c.vz * cone.az
  let az := c.dx * cone.ax + c.dy * cone.ay + c.dz * cone.az
  { nGen := nGen, tx := tx, ty := ty, tz := tz, da := da, crossNormSq := crossSq
    vu := pv.u, vv := pv.v, vz := pv.depth, au := au, av := av, az := az }

/-! ## 5. Exact 2D Splitting, Sorting, & Ray-Triangle Occlusion Models -/

/-- Exact 128-bit unsigned product comparison code (`0 = eq`, `1 = lt`, `2 = gt`). -/
def vkHlrCmpMulNat (a b c d : Nat) : Nat :=
  if a * b < c * d then 1 else if c * d < a * b then 2 else 0

/-- Exact sign code of `a * x + b * y` (`0 = neg`, `1 = zero`, `2 = pos`). -/
def vkHlrSignLin2 (a : Nat) (x : Int) (b : Nat) (y : Int) : Nat :=
  let v := (a : Int) * x + (b : Int) * y
  if 0 < v then 2 else if v < 0 then 0 else 1

/-- Well-formed split parameter `t = p / q ∈ [0, 1]` with `1 <= q <= 2^61`. -/
def VkHlrSplitWf (s : VkHlrSplitModel) : Prop :=
  1 ≤ s.q ∧ s.q ≤ vkHlrSplitMaxDen ∧ s.p ≤ s.q

/-- Well-formed ray evaluation parameter `t = p / q ∈ [0, 1]` with `1 <= q <= 2^62`. -/
def VkHlrRayParamWf (p q : Nat) : Prop :=
  1 ≤ q ∧ q ≤ vkHlrMaxDen ∧ p ≤ q

/-- Exact rational strict order `s1.p / s1.q < s2.p / s2.q`. -/
def VkHlrSplitLt (s1 s2 : VkHlrSplitModel) : Prop :=
  s1.p * s2.q < s2.p * s1.q

/-- Exact rational weak order `s1.p / s1.q <= s2.p / s2.q`. -/
def VkHlrSplitLe (s1 s2 : VkHlrSplitModel) : Prop :=
  s1.p * s2.q ≤ s2.p * s1.q

/-- Strict monotonicity of a list of split parameters. -/
def VkHlrSplitsStrictlyMono (xs : List VkHlrSplitModel) : Prop :=
  (∀ (i : Nat) (hi : i < xs.length), VkHlrSplitWf (xs[i]'hi)) ∧
  (∀ (i : Nat) (hi : i + 1 < xs.length),
    VkHlrSplitLt (xs[i]'(Nat.lt_of_succ_lt hi)) (xs[i + 1]'hi))

/-- Exact endpoints invariant (`0 = t_0 < ... < t_{m-1} = 1`). -/
def VkHlrSplitsCoverUnit (xs : List VkHlrSplitModel) : Prop :=
  2 ≤ xs.length ∧ VkHlrSplitsStrictlyMono xs ∧
  (∀ (h0 : 0 < xs.length), (xs[0]'h0).p = 0) ∧
  (∀ (hL : xs.length - 1 < xs.length), (xs[xs.length - 1]'hL).p = (xs[xs.length - 1]'hL).q)

/-- Exact 2D open-edge vs closed-segment intersection parameter `t = p / q ∈ (0, 1)`. -/
def vkHlrSegCrossParam (e : VkHlrProjEdgeModel) (cu0 cv0 cu1 cv1 : Int) :
    Option VkHlrSplitModel :=
  let d1 := vkHlrOrient2d cu0 cv0 cu1 cv1 e.u0 e.v0
  let d2 := vkHlrOrient2d cu0 cv0 cu1 cv1 e.u1 e.v1
  let e1 := vkHlrOrient2d e.u0 e.v0 e.u1 e.v1 cu0 cv0
  let e2 := vkHlrOrient2d e.u0 e.v0 e.u1 e.v1 cu1 cv1
  let spans := (e1 ≤ 0 ∧ 0 ≤ e2) ∨ (0 ≤ e1 ∧ e2 ≤ 0)
  if 0 < d1 ∧ d2 < 0 ∧ spans then
    some ⟨d1.toNat, (d1 - d2).toNat⟩
  else if d1 < 0 ∧ 0 < d2 ∧ spans then
    some ⟨(-d1).toNat, (d2 - d1).toNat⟩
  else
    none

/-- Exact interior rational witness in `(sp0, sp1)`: exact arithmetic midpoint `(t0 + t1) / 2`
when `q0, q1 <= 2^30`, else exact Farey mediant `(p0 + p1) / (q0 + q1)`. -/
def vkHlrInteriorWitness (sp0 sp1 : VkHlrSplitModel) : VkHlrSplitModel :=
  if sp0.q ≤ vkHlrMidDenLimit ∧ sp1.q ≤ vkHlrMidDenLimit then
    ⟨sp0.p * sp1.q + sp1.p * sp0.q, 2 * sp0.q * sp1.q⟩
  else
    ⟨sp0.p + sp1.p, sp0.q + sp1.q⟩

/-- Exact 3D midpoint ray-triangle front-occlusion predicate at `t = pNum / qDen`.
True iff `Q(t)` lies inside closed projected triangle `tri` with `depth_occ > depth_edge`. -/
def vkHlrRayHitsTriFront (e : VkHlrProjEdgeModel) (pNum qDen : Nat)
    (tri : VkHlrProjTriModel) : Bool :=
  let a := qDen - pNum
  let b := pNum
  let w00 := vkHlrOrient2d tri.ub tri.vb tri.uc tri.vc e.u0 e.v0
  let w01 := vkHlrOrient2d tri.ub tri.vb tri.uc tri.vc e.u1 e.v1
  let w10 := vkHlrOrient2d tri.uc tri.vc tri.ua tri.va e.u0 e.v0
  let w11 := vkHlrOrient2d tri.uc tri.vc tri.ua tri.va e.u1 e.v1
  let w20 := vkHlrOrient2d tri.ua tri.va tri.ub tri.vb e.u0 e.v0
  let w21 := vkHlrOrient2d tri.ua tri.va tri.ub tri.vb e.u1 e.v1
  let s0 := vkHlrSignLin2 a w00 b w01
  let s1 := vkHlrSignLin2 a w10 b w11
  let s2 := vkHlrSignLin2 a w20 b w21
  if s0 = 0 ∨ s1 = 0 ∨ s2 = 0 then
    false
  else
    let d0 := w00 * (tri.za - e.z0) + w10 * (tri.zb - e.z0) + w20 * (tri.zc - e.z0)
    let d1 := w01 * (tri.za - e.z1) + w11 * (tri.zb - e.z1) + w21 * (tri.zc - e.z1)
    vkHlrSignLin2 a d0 b d1 == 2

/-- Find first occluding front-facing triangle witness (`some faceId` hidden, `none` visible). -/
def vkHlrFindOccluder (e : VkHlrProjEdgeModel) (sp0 sp1 : VkHlrSplitModel) :
    List VkHlrProjTriModel → Option Nat
  | [] => none
  | t :: rest =>
      let w := vkHlrInteriorWitness sp0 sp1
      if vkHlrRayHitsTriFront e w.p w.q t then some t.faceId
      else vkHlrFindOccluder e sp0 sp1 rest

/-- Insert one split parameter into a sorted list (preserving order). -/
def vkHlrInsertSplit (x : VkHlrSplitModel) : List VkHlrSplitModel → List VkHlrSplitModel
  | [] => [x]
  | y :: ys =>
      if x.p * y.q < y.p * x.q then x :: y :: ys
      else y :: vkHlrInsertSplit x ys

/-- Exact rational insertion sort on split parameters. -/
def vkHlrSortSplitsRaw : List VkHlrSplitModel → List VkHlrSplitModel
  | [] => []
  | x :: xs => vkHlrInsertSplit x (vkHlrSortSplitsRaw xs)

/-- Exact rational deduplication on a sorted list of split parameters. -/
def vkHlrDedupSplitsAux (prev : VkHlrSplitModel) :
    List VkHlrSplitModel → List VkHlrSplitModel
  | [] => []
  | x :: xs =>
      if prev.p * x.q < x.p * prev.q then x :: vkHlrDedupSplitsAux x xs
      else vkHlrDedupSplitsAux prev xs

/-- Deduplicate an already-sorted list of split parameters. -/
def vkHlrDedupSplits : List VkHlrSplitModel → List VkHlrSplitModel
  | [] => []
  | x :: xs => x :: vkHlrDedupSplitsAux x xs

/-- Exact semantic soundness invariant for one emitted classified HLR output segment relative to
projected edges `edges` and front-facing occluder triangles `frontTris`. -/
def VkHlrOutSegSound (edges : List VkHlrProjEdgeModel) (frontTris : List VkHlrProjTriModel)
    (seg : VkHlrOutSegModel) : Prop :=
  ∃ (ei : Nat) (hei : ei < edges.length),
    let e := edges[ei]'hei
    seg.u0 = e.u0 ∧ seg.v0 = e.v0 ∧ seg.u1 = e.u1 ∧ seg.v1 = e.v1 ∧
    seg.edgeKind = e.edgeKind ∧ seg.srcEdgeId = e.srcEdgeId ∧
    VkHlrSplitWf ⟨seg.p0, seg.q0⟩ ∧ VkHlrSplitWf ⟨seg.p1, seg.q1⟩ ∧
    VkHlrSplitLt ⟨seg.p0, seg.q0⟩ ⟨seg.p1, seg.q1⟩ ∧
    let w := vkHlrInteriorWitness ⟨seg.p0, seg.q0⟩ ⟨seg.p1, seg.q1⟩
    ((seg.visFlag = vkHlrVisVisible ∧ seg.occluderId = vkHlrNoOccluder ∧
      ∀ (j : Nat) (hj : j < frontTris.length),
        vkHlrRayHitsTriFront e w.p w.q (frontTris[j]'hj) = false) ∨
     (seg.visFlag = vkHlrVisHidden ∧
      ∃ (j : Nat) (hj : j < frontTris.length),
        vkHlrRayHitsTriFront e w.p w.q (frontTris[j]'hj) = true ∧
        seg.occluderId = (frontTris[j]'hj).faceId))

/-- Exact rational-value set equivalence between two split parameter lists. -/
def VkHlrSplitsRatEquiv (xs ys : List VkHlrSplitModel) : Prop :=
  (∀ (i : Nat) (hi : i < xs.length),
    ∃ (j : Nat) (hj : j < ys.length), (xs[i]'hi).p * (ys[j]'hj).q = (ys[j]'hj).p * (xs[i]'hi).q) ∧
  (∀ (j : Nat) (hj : j < ys.length),
    ∃ (i : Nat) (hi : i < xs.length), (xs[i]'hi).p * (ys[j]'hj).q = (ys[j]'hj).p * (xs[i]'hi).q)

/-- Exact crossing-completeness of split list `ys` against all edges of every triangle in `tris`. -/
def VkHlrSplitsCoverCrossings (e : VkHlrProjEdgeModel) (tris : List VkHlrProjTriModel)
    (ys : List VkHlrSplitModel) : Prop :=
  ∀ (j : Nat) (hj : j < tris.length),
    let t := tris[j]'hj
    (∀ sp, vkHlrSegCrossParam e t.ua t.va t.ub t.vb = some sp →
      ∃ (k : Nat) (hk : k < ys.length), sp.p * (ys[k]'hk).q = (ys[k]'hk).p * sp.q) ∧
    (∀ sp, vkHlrSegCrossParam e t.ub t.vb t.uc t.vc = some sp →
      ∃ (k : Nat) (hk : k < ys.length), sp.p * (ys[k]'hk).q = (ys[k]'hk).p * sp.q) ∧
    (∀ sp, vkHlrSegCrossParam e t.uc t.vc t.ua t.va = some sp →
      ∃ (k : Nat) (hk : k < ys.length), sp.p * (ys[k]'hk).q = (ys[k]'hk).p * sp.q)

/-- Sort and deduplicate split parameters into strictly monotone order. -/
def vkHlrSortDedupSplits (xs : List VkHlrSplitModel) : List VkHlrSplitModel :=
  vkHlrDedupSplits (vkHlrSortSplitsRaw xs)

/-! ## 6. Exact `CReal^3` (`Set3`) Mathematical Semantics & Bridges -/

/-- Exact `CReal` embedding of an integer. -/
noncomputable def vkHlrRealOfInt (v : Int) : CReal :=
  CReal.ofRat (v : Rat)

/-- Exact `CReal` rational parameter `p / q`. -/
noncomputable def vkHlrSplitReal (s : VkHlrSplitModel) : CReal :=
  CReal.ofRat ((s.p : Rat) / (s.q : Rat))

/-- Exact `CReal^3` point from `x, y, z : Int`. -/
noncomputable def vkHlrPt3Real (x y z : Int) : Pt3Real :=
  (vkHlrRealOfInt x, vkHlrRealOfInt y, vkHlrRealOfInt z)

/-- Exact normalized camera rotation matrix `R = [u/s; v/s; d/s]` (rows are `u/s, v/s, d/s`). -/
noncomputable def vkHlrCamMat3 (c : VkHlrCameraModel) : Mat3Real :=
  let invS : CReal := (vkHlrRealOfInt c.s)⁻¹
  { r00 := vkHlrRealOfInt c.ux * invS, r01 := vkHlrRealOfInt c.uy * invS
    r02 := vkHlrRealOfInt c.uz * invS
    r10 := vkHlrRealOfInt c.vx * invS, r11 := vkHlrRealOfInt c.vy * invS
    r12 := vkHlrRealOfInt c.vz * invS
    r20 := vkHlrRealOfInt c.dx * invS, r21 := vkHlrRealOfInt c.dy * invS
    r22 := vkHlrRealOfInt c.dz * invS }

/-- Camera origin in `CReal^3`. -/
noncomputable def vkHlrCamOriginReal (c : VkHlrCameraModel) : Pt3Real :=
  vkHlrPt3Real c.ox c.oy c.oz

/-- Camera view direction `d` (scaled) in `CReal^3`. -/
noncomputable def vkHlrCamViewDirReal (c : VkHlrCameraModel) : Pt3Real :=
  vkHlrPt3Real c.dx c.dy c.dz

/-- Camera unit view direction `d / s` in `CReal^3`. -/
noncomputable def vkHlrCamUnitViewDirReal (c : VkHlrCameraModel) : Pt3Real :=
  pt3Scale (vkHlrRealOfInt c.s)⁻¹ (vkHlrCamViewDirReal c)

/-- Exact 3D point along a 3D segment `P0 -> P1` at parameter `t : CReal`. -/
noncomputable def vkHlrLerpPt3 (p0 p1 : Pt3Real) (t : CReal) : Pt3Real :=
  pt3Add (pt3Scale ((1 : CReal) - t) p0) (pt3Scale t p1)

/-- Exact 3D closed triangle membership (`q = λ0 P0 + λ1 P1 + λ2 P2`, `λ_i >= 0`, `∑ λ_i = 1`). -/
def VkHlrInTri3Real (p0 p1 p2 q : Pt3Real) : Prop :=
  ∃ l0 l1 l2 : CReal,
    (0 : CReal) ≤ l0 ∧ (0 : CReal) ≤ l1 ∧ (0 : CReal) ≤ l2 ∧
    l0 + l1 + l2 = (1 : CReal) ∧
    pt3Add (pt3Add (pt3Scale l0 p0) (pt3Scale l1 p1)) (pt3Scale l2 p2) = q

/-- Exact `CReal^3` cylinder implicit function `‖(p-c) - ((p-c)·a/‖a‖^2) a‖^2 - R^2`. -/
noncomputable def vkHlrCylImplicit (c a : Pt3Real) (r : CReal) (p : Pt3Real) : CReal :=
  let w := pt3Sub p c
  let rad := pt3Sub w (pt3Scale (pt3Dot w a / pt3NormSq a) a)
  pt3NormSq rad - r * r

/-- Exact `CReal^3` cylinder outward gradient `∇F_cyl(p) = 2 * radial(p)`. -/
noncomputable def vkHlrCylGrad (c a : Pt3Real) (p : Pt3Real) : Pt3Real :=
  let w := pt3Sub p c
  pt3Scale (2 : CReal) (pt3Sub w (pt3Scale (pt3Dot w a / pt3NormSq a) a))

/-- Exact `CReal^3` sphere implicit function `‖p - c‖^2 - R^2`. -/
noncomputable def vkHlrSphereImplicit (c : Pt3Real) (r : CReal) (p : Pt3Real) : CReal :=
  pt3NormSq (pt3Sub p c) - r * r

/-- Exact `CReal^3` sphere outward gradient `∇F_sph(p) = 2 * (p - c)`. -/
noncomputable def vkHlrSphereGrad (c : Pt3Real) (p : Pt3Real) : Pt3Real :=
  pt3Scale (2 : CReal) (pt3Sub p c)

/-! ## 7. Stage V5b / Track D Curved Analytic HLR v2 Reference Models (100% Additive) -/

def vkHlrSurfPlane : Nat := 0
def vkHlrSurfCylinder : Nat := 1
def vkHlrSurfCone : Nat := 2
def vkHlrSurfSphere : Nat := 3
def vkHlrSurfTorus : Nat := 4

def vkHlrV2CoordBound : Int := 1024
def vkHlrV2DirBound : Int := 64
def vkHlrV2ScaleMax : Nat := 64
def vkHlrV2RadMax : Int := 256
def vkHlrV2TNumMax : Nat := 4096
def vkHlrV2TDenMax : Nat := 64
def vkHlrV2SlabBound : Int := 524288

def vkHlrSilhEndOn : Nat := 0
def vkHlrSilhCylLines : Nat := 1
def vkHlrSilhConeLines : Nat := 2
def vkHlrSilhSphereCircle : Nat := 3
def vkHlrSilhTorusAxial : Nat := 4
def vkHlrSilhTorusGeneral : Nat := 5

/-- 128-byte analytic surface model (`BrepVkHlrSurf`, ABI-identical to `BrepVkabSurf`). -/
structure VkHlrSurfModel where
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

/-- 128-byte curved analytic silhouette output model (`BrepVkHlrCurvedSilhOut`). -/
structure VkHlrCurvedSilhOutModel where
  silhKind   : Nat
  nGen       : Nat
  gx         : Int
  gy         : Int
  gz         : Int
  du         : Int
  dv         : Int
  dw         : Int
  rhoDSq     : Nat
  rOuter     : Int
  rInner     : Int
  planeNx    : Int
  planeNy    : Int
  planeNz    : Int
  frameScale : Nat
  pad        : Nat
  deriving DecidableEq, Repr, Inhabited

/-- 96-byte ray + optional axial slab query model (`BrepVkHlrRayOccIn`). -/
structure VkHlrRayOccInModel where
  ox      : Int
  oy      : Int
  oz      : Int
  dx      : Int
  dy      : Int
  dz      : Int
  tNum    : Nat
  tDen    : Nat
  hasSlab : Nat
  zLo     : Int
  zHi     : Int
  pad     : Nat
  deriving DecidableEq, Repr, Inhabited

/-- 64-byte ray-surface occlusion output model (`BrepVkHlrRayOccOut`). -/
structure VkHlrRayOccOutModel where
  occluded : Nat
  surfKind : Nat
  coefA    : Int
  coefB    : Int
  coefC    : Int
  discNeg  : Nat
  nRoots   : Nat
  pad      : Nat
  deriving DecidableEq, Repr, Inhabited

/-- Exact V2 analytic surface validity predicate. -/
def VkHlrSurfV2Valid (s : VkHlrSurfModel) : Prop :=
  s.surfId < 2 ^ 32 ∧ s.kind ≤ vkHlrSurfTorus ∧
  1 ≤ s.frameScale ∧ s.frameScale ≤ vkHlrV2ScaleMax ∧
  -vkHlrV2CoordBound ≤ s.cx ∧ s.cx ≤ vkHlrV2CoordBound ∧
  -vkHlrV2CoordBound ≤ s.cy ∧ s.cy ≤ vkHlrV2CoordBound ∧
  -vkHlrV2CoordBound ≤ s.cz ∧ s.cz ≤ vkHlrV2CoordBound ∧
  -vkHlrV2DirBound ≤ s.ux ∧ s.ux ≤ vkHlrV2DirBound ∧
  -vkHlrV2DirBound ≤ s.uy ∧ s.uy ≤ vkHlrV2DirBound ∧
  -vkHlrV2DirBound ≤ s.uz ∧ s.uz ≤ vkHlrV2DirBound ∧
  -vkHlrV2DirBound ≤ s.vx ∧ s.vx ≤ vkHlrV2DirBound ∧
  -vkHlrV2DirBound ≤ s.vy ∧ s.vy ≤ vkHlrV2DirBound ∧
  -vkHlrV2DirBound ≤ s.vz ∧ s.vz ≤ vkHlrV2DirBound ∧
  -vkHlrV2DirBound ≤ s.wx ∧ s.wx ≤ vkHlrV2DirBound ∧
  -vkHlrV2DirBound ≤ s.wy ∧ s.wy ≤ vkHlrV2DirBound ∧
  -vkHlrV2DirBound ≤ s.wz ∧ s.wz ≤ vkHlrV2DirBound ∧
  0 ≤ s.r1 ∧ s.r1 ≤ vkHlrV2RadMax ∧ 0 ≤ s.r2 ∧ s.r2 ≤ vkHlrV2RadMax ∧
  let sc : Int := (s.frameScale : Int)
  let s2 : Int := sc * sc
  s.ux * s.ux + s.uy * s.uy + s.uz * s.uz = s2 ∧
  s.vx * s.vx + s.vy * s.vy + s.vz * s.vz = s2 ∧
  s.wx * s.wx + s.wy * s.wy + s.wz * s.wz = s2 ∧
  s.ux * s.vx + s.uy * s.vy + s.uz * s.vz = 0 ∧
  s.ux * s.wx + s.uy * s.wy + s.uz * s.wz = 0 ∧
  s.vx * s.wx + s.vy * s.wy + s.vz * s.wz = 0 ∧
  s.ux * (s.vy * s.wz - s.vz * s.wy) - s.uy * (s.vx * s.wz - s.vz * s.wx) +
    s.uz * (s.vx * s.wy - s.vy * s.wx) = s2 * sc ∧
  ((s.kind = vkHlrSurfCylinder ∨ s.kind = vkHlrSurfSphere) → 1 ≤ s.r1) ∧
  (s.kind = vkHlrSurfCone → 1 ≤ s.r1 ∧ 1 ≤ s.r2) ∧
  (s.kind = vkHlrSurfTorus → 1 ≤ s.r2 ∧ s.r2 < s.r1)

/-- Exact V2 curved silhouette input validity (curved surface + nonzero bounded view dir). -/
def VkHlrCurvedSilhOk (d : VkHlrPt3Model) (s : VkHlrSurfModel) : Prop :=
  VkHlrSurfV2Valid s ∧ s.kind ≠ vkHlrSurfPlane ∧
  -vkHlrV2DirBound ≤ d.x ∧ d.x ≤ vkHlrV2DirBound ∧
  -vkHlrV2DirBound ≤ d.y ∧ d.y ≤ vkHlrV2DirBound ∧
  -vkHlrV2DirBound ≤ d.z ∧ d.z ≤ vkHlrV2DirBound ∧
  (d.x ≠ 0 ∨ d.y ≠ 0 ∨ d.z ≠ 0)

/-- Exact pure reference curved silhouette producer matching `brep_vkhlr_curved_silhouette`. -/
def vkHlrComputeCurvedSilh (d : VkHlrPt3Model) (s : VkHlrSurfModel) :
    VkHlrCurvedSilhOutModel :=
  let du := d.x * s.ux + d.y * s.uy + d.z * s.uz
  let dv := d.x * s.vx + d.y * s.vy + d.z * s.vz
  let dw := d.x * s.wx + d.y * s.wy + d.z * s.wz
  let gx := s.wy * d.z - s.wz * d.y
  let gy := s.wz * d.x - s.wx * d.z
  let gz := s.wx * d.y - s.wy * d.x
  let rhoSq : Nat := (du * du + dv * dv).toNat
  let (skind, ngen, rout, rinn, pnx, pny, pnz) :
      Nat × Nat × Int × Int × Int × Int × Int :=
    if s.kind = vkHlrSurfCylinder then
      if rhoSq ≠ 0 then (vkHlrSilhCylLines, 2, s.r1, 0, d.x, d.y, d.z)
      else (vkHlrSilhEndOn, 0, s.r1, 0, s.wx, s.wy, s.wz)
    else if s.kind = vkHlrSurfCone then
      let lhs := (s.r1 * s.r1) * (dw * dw)
      let rhs := (s.r2 * s.r2) * (du * du + dv * dv)
      let ng := if lhs < rhs then 2 else if lhs = rhs ∧ rhoSq ≠ 0 then 1 else 0
      (vkHlrSilhConeLines, ng, s.r1, s.r2, d.x, d.y, d.z)
    else if s.kind = vkHlrSurfSphere then
      (vkHlrSilhSphereCircle, 1, s.r1, 0, d.x, d.y, d.z)
    else
      if rhoSq = 0 then (vkHlrSilhTorusAxial, 2, s.r1 + s.r2, s.r1 - s.r2, s.wx, s.wy, s.wz)
      else (vkHlrSilhTorusGeneral, 2, s.r1 + s.r2, s.r1 - s.r2, d.x, d.y, d.z)
  { silhKind := skind, nGen := ngen, gx := gx, gy := gy, gz := gz
    du := du, dv := dv, dw := dw, rhoDSq := rhoSq, rOuter := rout, rInner := rinn
    planeNx := pnx, planeNy := pny, planeNz := pnz, frameScale := s.frameScale, pad := 0 }

/-- Exact 3-way sign code (`0 = neg, 1 = zero, 2 = pos`) of `a*p^2 + b*p*q + c*q^2`. -/
def vkHlrSignQuadRat (a b c : Int) (p q : Nat) : Nat :=
  let v := a * ((p : Int) * (p : Int)) + b * ((p : Int) * (q : Int)) +
    c * ((q : Int) * (q : Int))
  if v < 0 then 0 else if v = 0 then 1 else 2

/-- Exact 8-case quadratic root count (`0, 1, 2`) matching `brep_vkhlr_quad_root_count`. -/
def vkHlrQuadRootCount (sa sb vaVb abCl dzero : Nat) : Nat :=
  if abCl &&& 4 ≠ 0 then
    if sa = 1 then 1 else 0
  else
    let va := vaVb &&& 1
    let vb := (vaVb >>> 1) &&& 1
    let acl := abCl &&& 1
    let bcl := (abCl >>> 1) &&& 1
    let c0 : Nat :=
      if sa = 0 ∧ sb = 2 then 1
      else if sa = 2 ∧ sb = 0 then 1
      else if sa = 1 ∧ sb = 2 ∧ va ≠ 0 then 1
      else if sa = 2 ∧ sb = 1 ∧ vb ≠ 0 then 1
      else if sa = 2 ∧ sb = 2 ∧ va ≠ 0 ∧ vb ≠ 0 then (if dzero ≠ 0 then 1 else 2)
      else 0
    let c1 := if acl ≠ 0 ∧ sa = 1 then c0 + 1 else c0
    let c2 := if bcl ≠ 0 ∧ sb = 1 then c1 + 1 else c1
    if c2 > 2 then 2 else c2

/-- Exact V2 ray-quadric occlusion input validity. -/
def VkHlrRayOccOk (r : VkHlrRayOccInModel) (s : VkHlrSurfModel) : Prop :=
  VkHlrSurfV2Valid s ∧
  -vkHlrV2CoordBound ≤ r.ox ∧ r.ox ≤ vkHlrV2CoordBound ∧
  -vkHlrV2CoordBound ≤ r.oy ∧ r.oy ≤ vkHlrV2CoordBound ∧
  -vkHlrV2CoordBound ≤ r.oz ∧ r.oz ≤ vkHlrV2CoordBound ∧
  -vkHlrV2DirBound ≤ r.dx ∧ r.dx ≤ vkHlrV2DirBound ∧
  -vkHlrV2DirBound ≤ r.dy ∧ r.dy ≤ vkHlrV2DirBound ∧
  -vkHlrV2DirBound ≤ r.dz ∧ r.dz ≤ vkHlrV2DirBound ∧
  (r.dx ≠ 0 ∨ r.dy ≠ 0 ∨ r.dz ≠ 0) ∧
  1 ≤ r.tNum ∧ r.tNum ≤ vkHlrV2TNumMax ∧
  1 ≤ r.tDen ∧ r.tDen ≤ vkHlrV2TDenMax ∧
  r.hasSlab ≤ 1 ∧
  (r.hasSlab ≠ 0 →
    -vkHlrV2SlabBound ≤ r.zLo ∧ r.zLo ≤ vkHlrV2SlabBound ∧
    -vkHlrV2SlabBound ≤ r.zHi ∧ r.zHi ≤ vkHlrV2SlabBound ∧
    r.zLo ≤ r.zHi)

/-- Admissible `t`-interval after intersecting `(0, tNum/tDen)` with optional axial slab. -/
def vkHlrClipInterval (ozl dzl : Int) (tNum tDen effSlab : Nat) (ezLo ezHi : Int) :
    Bool × Nat × Nat × Nat × Nat × Nat × Nat × Nat :=
  if effSlab = 0 then
    (false, 0, 1, 0, tNum, tDen, 0, 0)
  else if ezLo > ezHi then
    (true, 0, 1, 0, tNum, tDen, 0, 0)
  else if dzl = 0 then
    (ozl < ezLo ∨ ozl > ezHi, 0, 1, 0, tNum, tDen, 0, 0)
  else
    let (empty0, pa, qa, acl, pb, qb, bcl) :=
      if dzl > 0 then
        let (pa1, qa1, acl1) :=
          if ezLo > ozl then ((ezLo - ozl).toNat, dzl.toNat, 1) else (0, 1, 0)
        if ezHi ≤ ozl then (true, pa1, qa1, acl1, tNum, tDen, 0)
        else
          let sh := (ezHi - ozl).toNat
          if sh * tDen < tNum * dzl.toNat then (false, pa1, qa1, acl1, sh, dzl.toNat, 1)
          else (false, pa1, qa1, acl1, tNum, tDen, 0)
      else
        let ndz := (-dzl).toNat
        let (pa1, qa1, acl1) :=
          if ozl > ezHi then ((ozl - ezHi).toNat, ndz, 1) else (0, 1, 0)
        if ozl ≤ ezLo then (true, pa1, qa1, acl1, tNum, tDen, 0)
        else
          let sh := (ozl - ezLo).toNat
          if sh * tDen < tNum * ndz then (false, pa1, qa1, acl1, sh, ndz, 1)
          else (false, pa1, qa1, acl1, tNum, tDen, 0)
    if empty0 then (true, pa, qa, acl, pb, qb, bcl, 0)
    else if pa * qb > pb * qa then (true, pa, qa, acl, pb, qb, bcl, 0)
    else if pa * qb = pb * qa then
      if acl ≠ 0 ∧ bcl ≠ 0 then (false, pa, qa, acl, pb, qb, bcl, 1)
      else (true, pa, qa, acl, pb, qb, bcl, 0)
    else (false, pa, qa, acl, pb, qb, bcl, 0)

/-- Exact root count of upward parabola `ap*t^2 + bp*t + cp` (`ap > 0`) on clipped interval. -/
def vkHlrUpwardQuadRoots (ap bp cp : Int) (pa qa acl pb qb bcl aEqB : Nat) : Nat × Nat :=
  let dneg : Nat := if cp > 0 ∧ bp * bp < 4 * ap * cp then 1 else 0
  let dzero : Nat := if (cp > 0 ∧ bp * bp = 4 * ap * cp) ∨ (cp = 0 ∧ bp = 0) then 1 else 0
  if dneg ≠ 0 then (1, 0)
  else
    let sa := vkHlrSignQuadRat ap bp cp pa qa
    let sb := vkHlrSignQuadRat ap bp cp pb qb
    let va : Nat := if bp < 0 ∧ pa * (2 * ap.toNat) < (-bp).toNat * qa then 1 else 0
    let vb : Nat :=
      if bp < 0 then (if (-bp).toNat * qb < pb * (2 * ap.toNat) then 1 else 0)
      else (if pb > 0 ∨ bp > 0 then 1 else 0)
    (0, vkHlrQuadRootCount sa sb (va ||| (vb <<< 1)) (acl ||| (bcl <<< 1) ||| (aEqB <<< 2)) dzero)

/-- Exact pure reference model of `brep_vkhlr_ray_quadric_occlude`. -/
def vkHlrComputeRayOcc (r : VkHlrRayOccInModel) (s : VkHlrSurfModel) : VkHlrRayOccOutModel :=
  let sc : Int := (s.frameScale : Int)
  let rx := r.ox - s.cx; let ry := r.oy - s.cy; let rz := r.oz - s.cz
  let oxl := rx * s.ux + ry * s.uy + rz * s.uz
  let oyl := rx * s.vx + ry * s.vy + rz * s.vz
  let ozl := rx * s.wx + ry * s.wy + rz * s.wz
  let dxl := r.dx * s.ux + r.dy * s.uy + r.dz * s.uz
  let dyl := r.dx * s.vx + r.dy * s.vy + r.dz * s.vz
  let dzl := r.dx * s.wx + r.dy * s.wy + r.dz * s.wz
  let (effSlab, ezLo, ezHi) :=
    if s.kind = vkHlrSurfTorus then
      let tlim := sc * s.r2
      if r.hasSlab = 0 then (1, -tlim, tlim)
      else (1, max r.zLo (-tlim), min r.zHi tlim)
    else (r.hasSlab, r.zLo, r.zHi)
  let (emptyIv, pa, qa, acl, pb, qb, bcl, aEqB) :=
    vkHlrClipInterval ozl dzl r.tNum r.tDen effSlab ezLo ezHi
  let (ca, cb, cc) : Int × Int × Int :=
    if s.kind = vkHlrSurfPlane then (0, dzl, ozl)
    else if s.kind = vkHlrSurfCylinder then
      let sr := sc * s.r1
      (dxl * dxl + dyl * dyl, 2 * (oxl * dxl + oyl * dyl), oxl * oxl + oyl * oyl - sr * sr)
    else if s.kind = vkHlrSurfCone then
      let r1_2 := s.r1 * s.r1; let r2_2 := s.r2 * s.r2
      ( r2_2 * (dxl * dxl + dyl * dyl) - r1_2 * (dzl * dzl)
      , 2 * (r2_2 * (oxl * dxl + oyl * dyl) - r1_2 * (ozl * dzl))
      , r2_2 * (oxl * oxl + oyl * oyl) - r1_2 * (ozl * ozl) )
    else if s.kind = vkHlrSurfSphere then
      let sr := sc * s.r1
      ( dxl * dxl + dyl * dyl + dzl * dzl
      , 2 * (oxl * dxl + oyl * dyl + ozl * dzl)
      , oxl * oxl + oyl * oyl + ozl * ozl - sr * sr )
    else
      let sr := sc * (s.r1 + s.r2)
      (dxl * dxl + dyl * dyl, 2 * (oxl * dxl + oyl * dyl), oxl * oxl + oyl * oyl - sr * sr)
  let (occ, dneg, nroots) : Nat × Nat × Nat :=
    if emptyIv then (0, 1, 0)
    else if s.kind = vkHlrSurfTorus then
      let sri := sc * (s.r1 - s.r2)
      let cIn := oxl * oxl + oyl * oyl - sri * sri
      let missCyl : Bool :=
        if ca = 0 then cc > 0
        else
          let (dn, nr) := vkHlrUpwardQuadRoots ca cb cc pa qa acl pb qb bcl aEqB
          dn ≠ 0 ∨ (nr = 0 ∧ vkHlrSignQuadRat ca cb cc pa qa = 2 ∧
            vkHlrSignQuadRat ca cb cc pb qb = 2)
      if missCyl then (0, 1, 0)
      else if dzl ≠ 0 then
        let (num, den) := if dzl < 0 then (ozl, -dzl) else (-ozl, dzl)
        if 0 ≤ num then
          let peq := num.toNat; let qeq := den.toNat
          let ok1 := pa * qeq < peq * qa ∨ (acl ≠ 0 ∧ pa * qeq = peq * qa)
          let ok2 := peq * qb < pb * qeq ∨ (bcl ≠ 0 ∧ peq * qb = pb * qeq)
          if ok1 ∧ ok2 ∧ vkHlrSignQuadRat ca cb cc peq qeq ≠ 2 ∧
             vkHlrSignQuadRat ca cb cIn peq qeq ≠ 0 then (1, 0, 1)
          else (0, 0, 0)
        else (0, 0, 0)
      else if ozl = 0 ∧ ca > 0 then
        let nr1 := (vkHlrUpwardQuadRoots ca cb cc pa qa acl pb qb bcl aEqB).2
        let nr := if nr1 > 0 then nr1 else
          (vkHlrUpwardQuadRoots ca cb cIn pa qa acl pb qb bcl aEqB).2
        (if nr > 0 then 1 else 0, 0, nr)
      else (0, 0, 0)
    else if ca = 0 then
      if cb = 0 then (if cc = 0 then (1, 0, 1) else (0, 0, 0))
      else
        let (num, den) := if cb < 0 then (cc, -cb) else (-cc, cb)
        if 0 ≤ num then
          let pr := num.toNat; let qr := den.toNat
          let ok1 := pa * qr < pr * qa ∨ (acl ≠ 0 ∧ pa * qr = pr * qa)
          let ok2 := pr * qb < pb * qr ∨ (bcl ≠ 0 ∧ pr * qb = pb * qr)
          if ok1 ∧ ok2 then (1, 0, 1) else (0, 0, 0)
        else (0, 0, 0)
    else
      let (ap, bp, cp) := if ca < 0 then (-ca, -cb, -cc) else (ca, cb, cc)
      let (dn, nr) := vkHlrUpwardQuadRoots ap bp cp pa qa acl pb qb bcl aEqB
      (if nr > 0 then 1 else 0, dn, nr)
  { occluded := occ, surfKind := s.kind, coefA := ca, coefB := cb, coefC := cc
    discNeg := dneg, nRoots := nroots, pad := 0 }

/-- Exact `CReal³` local scaled coordinates `(lx, ly, lz)` of point `p` on `VkHlrSurfModel`. -/
noncomputable def vkHlrSurfLocalReal (s : VkHlrSurfModel) (p : Pt3) : CReal × CReal × CReal :=
  let ofI (v : Int) : CReal := CReal.ofRat (v : Rat)
  let dx := p.1 - ofI s.cx
  let dy := p.2.1 - ofI s.cy
  let dz := p.2.2 - ofI s.cz
  ( dx * ofI s.ux + dy * ofI s.uy + dz * ofI s.uz
  , dx * ofI s.vx + dy * ofI s.vy + dz * ofI s.vz
  , dx * ofI s.wx + dy * ofI s.wy + dz * ofI s.wz )

/-- Exact `CReal³` implicit surface polynomial `F_surf(p)` for all 5 analytic kinds. -/
noncomputable def vkHlrSurfEvalReal (s : VkHlrSurfModel) (p : Pt3) : CReal :=
  let ofI (v : Int) : CReal := CReal.ofRat (v : Rat)
  let (lx, ly, lz) := vkHlrSurfLocalReal s p
  let sc := ofI (s.frameScale : Int)
  if s.kind = vkHlrSurfPlane then lz
  else if s.kind = vkHlrSurfCylinder then
    let sr := sc * ofI s.r1
    (lx * lx + ly * ly) - sr * sr
  else if s.kind = vkHlrSurfCone then
    let r1 := ofI s.r1; let r2 := ofI s.r2
    (r2 * r2) * (lx * lx + ly * ly) - (r1 * r1) * (lz * lz)
  else if s.kind = vkHlrSurfSphere then
    let sr := sc * ofI s.r1
    (lx * lx + ly * ly + lz * lz) - sr * sr
  else
    let sr1 := sc * ofI s.r1; let sr2 := sc * ofI s.r2
    let rho2 := lx * lx + ly * ly
    let q := rho2 + lz * lz + sr1 * sr1 - sr2 * sr2
    q * q - CReal.ofRat 4 * (sr1 * sr1) * rho2

/-- Exact `CReal³` outward surface gradient `∇F_surf(p)` (world space, positive-scaled). -/
noncomputable def vkHlrSurfGradReal (s : VkHlrSurfModel) (p : Pt3) : Pt3 :=
  let ofI (v : Int) : CReal := CReal.ofRat (v : Rat)
  let (lx, ly, lz) := vkHlrSurfLocalReal s p
  let (glx, gly, glz) : CReal × CReal × CReal :=
    if s.kind = vkHlrSurfPlane then (0, 0, 1)
    else if s.kind = vkHlrSurfCylinder then (lx, ly, 0)
    else if s.kind = vkHlrSurfCone then
      let r1 := ofI s.r1; let r2 := ofI s.r2
      (r2 * r2 * lx, r2 * r2 * ly, -(r1 * r1 * lz))
    else if s.kind = vkHlrSurfSphere then (lx, ly, lz)
    else
      let sc := ofI (s.frameScale : Int)
      let sr1 := sc * ofI s.r1; let sr2 := sc * ofI s.r2
      let d2 := lx * lx + ly * ly + lz * lz
      (lx * (d2 - sr1 * sr1 - sr2 * sr2), ly * (d2 - sr1 * sr1 - sr2 * sr2),
       lz * (d2 + sr1 * sr1 - sr2 * sr2))
  ( glx * ofI s.ux + gly * ofI s.vx + glz * ofI s.wx
  , glx * ofI s.uy + gly * ofI s.vy + glz * ofI s.wy
  , glx * ofI s.uz + gly * ofI s.vz + glz * ofI s.wz )

/-- Exact 3D ray point `R(t) = O + t · D` in `CReal³`. -/
noncomputable def vkHlrRayAtReal (r : VkHlrRayOccInModel) (t : CReal) : Pt3 :=
  let ofI (v : Int) : CReal := CReal.ofRat (v : Rat)
  (ofI r.ox + t * ofI r.dx, ofI r.oy + t * ofI r.dy, ofI r.oz + t * ofI r.dz)

/-- Exact `CReal` admissible ray parameter predicate (`0 < t < t_target` + optional axial slab). -/
noncomputable def VkHlrRayParamInAdmissible (r : VkHlrRayOccInModel) (s : VkHlrSurfModel)
    (t : CReal) : Prop :=
  (0 : CReal) < t ∧
  t < CReal.ofRat (r.tNum : Rat) / CReal.ofRat (r.tDen : Rat) ∧
  (r.hasSlab ≠ 0 →
    let lz := (vkHlrSurfLocalReal s (vkHlrRayAtReal r t)).2.2
    CReal.ofRat (r.zLo : Rat) ≤ lz ∧ lz ≤ CReal.ofRat (r.zHi : Rat))

end

end LeanQbe.T.Examples.BRep.Ref
