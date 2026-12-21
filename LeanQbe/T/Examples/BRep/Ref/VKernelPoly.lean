/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Flint.Ref.Real
public import LeanQbe.T.Examples.BRep.Ref.Set3
public import LeanQbe.T.Examples.BRep.Ref.Bsp3D
public import LeanQbe.T.Examples.BRep.Ref.MinkowskiProd
public import LeanQbe.T.Examples.BRep.Ref.PolyBoolTotal
public import LeanQbe.T.Examples.BRep.Ref.StepRelSpec

/-!
# Pure Mathematical Reference Model for Stage V1a Canonical Polyhedral VKernel
  (`BRep/Ref/VKernelPoly.lean`)

Zero-Mathlib, `[P-Ref]`-pure mathematical definitions (`0` theorems/lemmas, `0` C0/Src/Spec/Proof
or ISA imports, `100%` `@[expose]`, all `CReal`/`Rat` value defs marked `noncomputable def`, all
names prefixed `vkPoly*` / `VkPoly*` for `[M7]` FQN uniqueness) for `NativeBRepVKernelPoly`:
1. Canonical arena-backed cellular B-Rep shell model (`VkPolyVertModel`, `VkPolySurfModel`,
   `VkPolyFaceModel`, `VkPolyLoopModel`, `VkPolyHeModel`, `VkPolyShellHdrModel`,
   `VkPolyShellModel`) and closed 2-manifold watertightness predicate `VkPolyShellWf`.
2. Exact signed 128-bit two-word model (`VkPolyI128Model`), exact 2D orientation (`vkPolyOrient2d`),
   shoelace signed double area (`vkPolyRingArea2`), Eberly hole-splice model (`vkPolySpliceHole`),
   and ear-clipping triangulation predicate (`VkPolyEarClipOk`).
3. Exact 3D Green-Gauss tetrahedral `6 * Vol` (`vkPolyShellSignedVol6`), symbolic exterior-infinity
   `(+∞, +∞², +∞³)` plane sign & BSP evaluation (`vkPolyPlaneInfSign`, `vkPolyBspEvalInf`),
   symbolic face-side perturbation evaluation (`vkPolyBspEvalFaceSide`), and `VkPolyShellBspOk`.
4. Exact 3×3 Cramer triple intersection (`vkPolyCramerDet`, `vkPolyCramerNumX/Y/Z`), exact `CReal³`
   convex half-space polyhedron containment (`VkPolyInHspacePoly`), and half-space materialization
   witness (`VkPolyCramerVertWit`, `VkPolyMatHspacesOk`).
5. Direct `ProfileProd` extrude -> `VkPolyShellModel` conversion model (`vkPolyOfProfExtrude`),
   `VkPolyShell -> StepExport v2` descriptor well-formedness (`VkPolyStepPackOk`), and Stage V1
   compositional `Set3` solid pipeline denotations.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.BRep.Ref

open LeanQbe.T.Examples.Flint.Ref

@[expose] public section

/-! ## 1. Overflow-Safe Bounds & Core Canonical `VkPolyShell` Models -/

/-- Maximum flat array count for general `VkPolyShell` vertex/surface/face/loop tables (`2^16`). -/
def vkPolyMaxCount : Nat := 65536

/-- Maximum half-edge count (`32 * 65536 = 2,097,152`, matching `ProfileProd`). -/
def vkPolyMaxHes : Nat := 2097152

/-- Exact symmetric integer coordinate & plane-normal bound `2^18 = 262,144`. -/
def vkPolyCoordBound : Int := 262144

/-- Exact symmetric plane offset bound `2^38 = 274,877,906,944`. -/
def vkPolyPlaneDBound : Int := 274877906944

/-- Exact symmetric homogeneous vertex coordinate & denominator bound `2^30 = 1,073,741,824`. -/
def vkPolyHomBound : Int := 1073741824

/-- Exact half-space materializer normal bound `2^16 = 65,536`. -/
def vkPolyHspaceNBound : Int := 65536

/-- Exact half-space materializer offset bound `2^32 = 4,294,967,296`. -/
def vkPolyHspaceDBound : Int := 4294967296

/-- Maximum half-spaces accepted by `brep_vk_materialize_hspaces` (`64`). -/
def vkPolyMaxHspaces : Nat := 64

/-- Maximum loops accepted by `brep_vk_bridge_and_earclip_face` (`64`). -/
def vkPolyMaxEarLoops : Nat := 64

/-- Maximum 2D points accepted by `brep_vk_bridge_and_earclip_face` (`4096`). -/
def vkPolyMaxEarPts : Nat := 4096

/-- Surface kind tags for `VkPolySurf` (`0=PLANE, 1=CYL, 2=CONE, 3=SPHERE, 4=TORUS`). -/
def vkPolySurfPlane  : Nat := 0
def vkPolySurfCyl    : Nat := 1
def vkPolySurfCone   : Nat := 2
def vkPolySurfSphere : Nat := 3
def vkPolySurfTorus  : Nat := 4

/-- Exact 32-byte homogeneous vertex model (`(x/w, y/w, z/w)` with `w > 0`). -/
structure VkPolyVertModel where
  x : Int
  y : Int
  z : Int
  w : Int
  deriving DecidableEq, Repr, Inhabited

/-- Well-formedness of a `VkPolyVertModel` (`|x,y,z| ≤ 2^30`, `1 ≤ w ≤ 2^30`). -/
def VkPolyVertModel.Wf (v : VkPolyVertModel) : Prop :=
  -vkPolyHomBound ≤ v.x ∧ v.x ≤ vkPolyHomBound ∧
  -vkPolyHomBound ≤ v.y ∧ v.y ≤ vkPolyHomBound ∧
  -vkPolyHomBound ≤ v.z ∧ v.z ≤ vkPolyHomBound ∧
  1 ≤ v.w ∧ v.w ≤ vkPolyHomBound

/-- Integer-grid vertex predicate (`w = 1`, `|x,y,z| ≤ 2^18`). -/
def VkPolyVertModel.IsIntGrid (v : VkPolyVertModel) : Prop :=
  v.w = 1 ∧
  -vkPolyCoordBound ≤ v.x ∧ v.x ≤ vkPolyCoordBound ∧
  -vkPolyCoordBound ≤ v.y ∧ v.y ≤ vkPolyCoordBound ∧
  -vkPolyCoordBound ≤ v.z ∧ v.z ≤ vkPolyCoordBound

/-- Convert a `VkPolyVertModel` into an exact `HomPt3`. -/
def VkPolyVertModel.toHomPt3 (v : VkPolyVertModel) : HomPt3 :=
  ⟨v.x, v.y, v.z, v.w⟩

/-- Convert a `VkPolyVertModel` into an integer `Pt3Int` (exact when `w = 1`). -/
def VkPolyVertModel.toPt3Int (v : VkPolyVertModel) : Pt3Int :=
  ⟨v.x, v.y, v.z⟩

/-- Exact `CReal³` point denoted by a `VkPolyVertModel` (scaled by `scaleDen`). -/
noncomputable def VkPolyVertModel.toPt3 (v : VkPolyVertModel) (scaleDen : Int) : Pt3 :=
  let den : CReal := CReal.ofRat (v.w : Rat) * CReal.ofRat (scaleDen : Rat)
  (CReal.ofRat (v.x : Rat) / den,
   CReal.ofRat (v.y : Rat) / den,
   CReal.ofRat (v.z : Rat) / den)

/-- Exact 64-byte surface model (`kind ∈ 0..4`, `p0..p3`, `orient ∈ {-1, 1}`, `tag0, tag1`). -/
structure VkPolySurfModel where
  kind   : Nat
  p0     : Int
  p1     : Int
  p2     : Int
  p3     : Int
  orient : Int
  tag0   : Nat
  tag1   : Nat
  deriving DecidableEq, Repr, Inhabited

/-- Extract the underlying oriented `Plane3D` from a planar `VkPolySurfModel`. -/
def VkPolySurfModel.toPlane3D (s : VkPolySurfModel) : Plane3D :=
  if s.orient < 0 then ⟨-s.p0, -s.p1, -s.p2, -s.p3⟩ else ⟨s.p0, s.p1, s.p2, s.p3⟩

/-- Well-formedness of a `VkPolySurfModel`. -/
def VkPolySurfModel.Wf (s : VkPolySurfModel) (nShells : Nat) : Prop :=
  s.kind ≤ 4 ∧
  (s.orient = 1 ∨ s.orient = -1) ∧
  s.tag0 < 2 ^ 64 ∧ s.tag1 < 2 ^ 64 ∧
  (nShells > 1 → s.tag0 < nShells) ∧
  (s.kind = vkPolySurfPlane →
    -vkPolyCoordBound ≤ s.p0 ∧ s.p0 ≤ vkPolyCoordBound ∧
    -vkPolyCoordBound ≤ s.p1 ∧ s.p1 ≤ vkPolyCoordBound ∧
    -vkPolyCoordBound ≤ s.p2 ∧ s.p2 ≤ vkPolyCoordBound ∧
    (s.p0 ≠ 0 ∨ s.p1 ≠ 0 ∨ s.p2 ≠ 0) ∧
    -vkPolyPlaneDBound ≤ s.p3 ∧ s.p3 ≤ vkPolyPlaneDBound)

/-- Exact 32-byte face model (`surfId, firstLoop, nLoops, topoTag`). -/
structure VkPolyFaceModel where
  surfId    : Nat
  firstLoop : Nat
  nLoops    : Nat
  topoTag   : Nat
  deriving DecidableEq, Repr, Inhabited

/-- Exact 32-byte loop model (`faceId, firstHe, nHes, isHole`). -/
structure VkPolyLoopModel where
  faceId  : Nat
  firstHe : Nat
  nHes    : Nat
  isHole  : Nat
  deriving DecidableEq, Repr, Inhabited

/-- Exact 48-byte half-edge model (`v0, v1, twin, next, prev, loopId`). -/
structure VkPolyHeModel where
  v0     : Nat
  v1     : Nat
  twin   : Nat
  next   : Nat
  prev   : Nat
  loopId : Nat
  deriving DecidableEq, Repr, Inhabited

/-- Exact 64-byte shell header model (`counts`, `scaleDen`, `nShells`, `flags`). -/
structure VkPolyShellHdrModel where
  nVerts   : Nat
  nSurfs   : Nat
  nFaces   : Nat
  nLoops   : Nat
  nHes     : Nat
  scaleDen : Int
  nShells  : Nat
  flags    : Nat
  deriving DecidableEq, Repr, Inhabited

/-- Complete canonical arena-backed cellular polyhedral B-Rep shell model. -/
structure VkPolyShellModel where
  hdr   : VkPolyShellHdrModel
  verts : List VkPolyVertModel
  surfs : List VkPolySurfModel
  faces : List VkPolyFaceModel
  loops : List VkPolyLoopModel
  hes   : List VkPolyHeModel
  deriving DecidableEq, Repr, Inhabited

/-- Exact sum of `nLoops` across a face list (`∑ f.nLoops`). -/
def vkPolySumFaceLoops (fs : List VkPolyFaceModel) : Nat :=
  fs.foldl (fun acc fc => acc + fc.nLoops) 0

/-- Exact sum of `nHes` across a loop list (`∑ lp.nHes`). -/
def vkPolySumLoopHes (ls : List VkPolyLoopModel) : Nat :=
  ls.foldl (fun acc lp => acc + lp.nHes) 0

/-- Follow `he.next` `k` steps starting from half-edge `h`. -/
def vkPolyHeWalk (hes : List VkPolyHeModel) (h : Nat) : Nat → Nat
  | 0 => h
  | k + 1 => (hes.getD (vkPolyHeWalk hes h k) default).next

/-- Single-cycle property for a loop starting at `fhe` of length `nhc`: every intermediate step
`0 < k < nhc` does not prematurely return to `fhe`, every `next` stays `< nHes`, and the walk
closes at `fhe` after exactly `nhc` steps. -/
def VkPolyLoopSingleCycle (hes : List VkPolyHeModel) (nHes fhe nhc : Nat) : Prop :=
  (∀ k, k < nhc →
    let cur := vkPolyHeWalk hes fhe k
    (0 < k → cur ≠ fhe) ∧ (hes.getD cur default).next < nHes) ∧
  vkPolyHeWalk hes fhe nhc = fhe

/-- Closed 2-manifold watertightness & bounds predicate for `VkPolyShellModel`:
* Non-empty bounded counts matching all 5 array lengths; `1 ≤ scaleDen ≤ 2^18`,
  `1 ≤ nShells ≤ nFaces`.
* Every vertex satisfies `VkPolyVertModel.Wf` (`w > 0`, bounded homogeneous coordinates).
* Every surface satisfies `VkPolySurfModel.Wf`.
* Every face references a valid surface and a non-empty contiguous loop slice owned by that face,
  whose first loop is an outer loop (`isHole = 0`), with `∑ faces[f].nLoops = nLoops`.
* Every loop references a valid face, a contiguous half-edge slice (`nHes ≥ 2`) owned by it, and
  forms a single simple `next`-cycle of exact length `nHes` (`VkPolyLoopSingleCycle`), with
  `∑ loops[l].nHes = nHes`.
* Every half-edge satisfies strict closed 2-manifold topology:
  - distinct valid endpoints `v0 ≠ v1`, valid `loopId`,
  - `twin` is a fixed-point-free involution reversing endpoints (`twin[twin[i]] = i`,
    `twin[i] ≠ i`, `v0[twin[i]] = v1[i]`, `v1[twin[i]] = v0[i]`),
  - `next` and `prev` are mutual bijections (`prev[next[i]] = i`, `next[prev[i]] = i`,
    `next[i] ≠ i`, `prev[i] ≠ i`),
  - loop closure (`v0[next[i]] = v1[i]`) and `loopId[next[i]] = loopId[i]`. -/
def VkPolyShellWf (sh : VkPolyShellModel) : Prop :=
  sh.verts.length = sh.hdr.nVerts ∧
  sh.surfs.length = sh.hdr.nSurfs ∧
  sh.faces.length = sh.hdr.nFaces ∧
  sh.loops.length = sh.hdr.nLoops ∧
  sh.hes.length = sh.hdr.nHes ∧
  1 ≤ sh.hdr.nVerts ∧ sh.hdr.nVerts ≤ vkPolyMaxCount ∧
  1 ≤ sh.hdr.nSurfs ∧ sh.hdr.nSurfs ≤ vkPolyMaxCount ∧
  1 ≤ sh.hdr.nFaces ∧ sh.hdr.nFaces ≤ vkPolyMaxCount ∧
  1 ≤ sh.hdr.nLoops ∧ sh.hdr.nLoops ≤ vkPolyMaxCount ∧
  1 ≤ sh.hdr.nHes ∧ sh.hdr.nHes ≤ vkPolyMaxHes ∧
  1 ≤ sh.hdr.scaleDen ∧ sh.hdr.scaleDen ≤ vkPolyCoordBound ∧
  1 ≤ sh.hdr.nShells ∧ sh.hdr.nShells ≤ sh.hdr.nFaces ∧
  sh.hdr.flags ≤ 1 ∧
  (∀ (i : Nat) (hi : i < sh.verts.length), (sh.verts[i]'hi).Wf) ∧
  (∀ (i : Nat) (hi : i < sh.surfs.length), (sh.surfs[i]'hi).Wf sh.hdr.nShells) ∧
  (∀ (f : Nat) (hf : f < sh.faces.length),
    let fc := sh.faces[f]'hf
    fc.surfId < sh.hdr.nSurfs ∧
    1 ≤ fc.nLoops ∧
    fc.firstLoop ≤ sh.hdr.nLoops ∧
    fc.nLoops ≤ sh.hdr.nLoops - fc.firstLoop ∧
    fc.topoTag < 2 ^ 64 ∧
    (sh.loops.getD fc.firstLoop default).isHole = 0 ∧
    ∀ k, k < fc.nLoops → (sh.loops.getD (fc.firstLoop + k) default).faceId = f) ∧
  (∀ (l : Nat) (hl : l < sh.loops.length),
    let lp := sh.loops[l]'hl
    lp.faceId < sh.hdr.nFaces ∧
    2 ≤ lp.nHes ∧
    lp.firstHe ≤ sh.hdr.nHes ∧
    lp.nHes ≤ sh.hdr.nHes - lp.firstHe ∧
    lp.isHole ≤ 1 ∧
    (∀ k, k < lp.nHes → (sh.hes.getD (lp.firstHe + k) default).loopId = l) ∧
    VkPolyLoopSingleCycle sh.hes sh.hdr.nHes lp.firstHe lp.nHes) ∧
  (∀ (h : Nat) (hh : h < sh.hes.length),
    let he := sh.hes[h]'hh
    he.v0 < sh.hdr.nVerts ∧ he.v1 < sh.hdr.nVerts ∧ he.v0 ≠ he.v1 ∧
    he.loopId < sh.hdr.nLoops ∧
    he.twin < sh.hdr.nHes ∧ he.twin ≠ h ∧
    he.next < sh.hdr.nHes ∧ he.next ≠ h ∧
    he.prev < sh.hdr.nHes ∧ he.prev ≠ h ∧
    let tw := sh.hes.getD he.twin default
    let nx := sh.hes.getD he.next default
    let pv := sh.hes.getD he.prev default
    tw.twin = h ∧ tw.v0 = he.v1 ∧ tw.v1 = he.v0 ∧
    nx.prev = h ∧ pv.next = h ∧ nx.v0 = he.v1 ∧ nx.loopId = he.loopId) ∧
  vkPolySumFaceLoops sh.faces = sh.hdr.nLoops ∧
  vkPolySumLoopHes sh.loops = sh.hdr.nHes

/-- Planar integer-grid shell predicate (`VkPolyShellWf`, `nShells = 1`, all faces planar,
all vertices integer-grid `w = 1, |x,y,z| ≤ 2^18`). -/
def VkPolyPlanarGridShellWf (sh : VkPolyShellModel) : Prop :=
  VkPolyShellWf sh ∧
  sh.hdr.nShells = 1 ∧
  (∀ (i : Nat) (hi : i < sh.verts.length), (sh.verts[i]'hi).IsIntGrid) ∧
  (∀ (f : Nat) (hf : f < sh.faces.length),
    let sf := sh.surfs.getD (sh.faces[f]'hf).surfId default
    sf.kind = vkPolySurfPlane)

/-! ## 2. Exact Two-Word Signed 128-Bit Integer Model (`VkPolyI128Model`) -/

/-- Pure-GPR two-word signed 128-bit integer `(lo, hi)` representing `hi * 2^64 + lo`. -/
structure VkPolyI128Model where
  lo : Nat
  hi : Int
  deriving DecidableEq, Repr, Inhabited

/-- Well-formedness of a `VkPolyI128Model` (`lo < 2^64`, `hi ∈ [-2^63, 2^63)`). -/
def VkPolyI128Model.Wf (x : VkPolyI128Model) : Prop :=
  x.lo < 2 ^ 64 ∧ -(2 ^ 63 : Int) ≤ x.hi ∧ x.hi < 2 ^ 63

/-- Exact signed `Int` value denoted by a `VkPolyI128Model`. -/
def VkPolyI128Model.val (x : VkPolyI128Model) : Int :=
  x.hi * (2 ^ 64 : Int) + (x.lo : Int)

/-- Construct canonical `VkPolyI128Model` from any `z ∈ [-2^127, 2^127)`. -/
def vkPolyI128OfInt (z : Int) : VkPolyI128Model :=
  ⟨(z % (2 ^ 64 : Int)).toNat, z / (2 ^ 64 : Int)⟩

/-- Exact Euclidean GCD on `Nat` (mirrors `brep_vk_gcd_u64`). -/
def vkPolyGcdNat (a b : Nat) : Nat := Nat.gcd a b

/-- Exact unsigned 64×64 high word `(a * b) / 2^64`. -/
def vkPolyUmul64Hi (a b : Nat) : Nat := (a * b) / 2 ^ 64

/-- Exact signed 64×64 floor-high word `(a * b).fdiv (2^64)`. -/
def vkPolyMul128Hi (a b : Int) : Int := (a * b).fdiv (2 ^ 64 : Int)

/-- Exact unsigned-64 × signed-64 floor-high word `((ux : Int) * c).fdiv (2^64)`. -/
def vkPolyMulU64I64Hi (ux : Nat) (c : Int) : Int := ((ux : Int) * c).fdiv (2 ^ 64 : Int)

/-- Outward right-hand dominant-axis 2D projection (`proj ∈ 0..5`, `axis = 0 -> u`, `1 -> v`). -/
def vkPolyProjUV (v : VkPolyVertModel) (proj axis : Nat) : Int :=
  if proj = 0 then (if axis = 0 then v.x else v.y)
  else if proj = 1 then (if axis = 0 then v.y else v.x)
  else if proj = 2 then (if axis = 0 then v.z else v.x)
  else if proj = 3 then (if axis = 0 then v.x else v.z)
  else if proj = 4 then (if axis = 0 then v.y else v.z)
  else (if axis = 0 then v.z else v.y)

/-- Outward dominant-axis projection tag `0..5` from plane normal `(a, b, c)`. -/
def vkPolyDomProj (a b c : Int) : Nat :=
  let aa := a.natAbs
  let ab := b.natAbs
  let ac := c.natAbs
  if ac ≥ aa ∧ ac ≥ ab then (if c > 0 then 0 else 1)
  else if ab ≥ aa ∧ ab > ac then (if b > 0 then 2 else 3)
  else (if a > 0 then 4 else 5)

/-! ## 3. Exact 2D Polygon, Eberly Hole-Bridging, & Ear-Clipping Models -/

/-- Exact 2D integer vertex model (`16 B`: `u, v : Int`). -/
structure VkPolyPt2Model where
  u : Int
  v : Int
  deriving DecidableEq, Repr, Inhabited

/-- Coordinate bound `|u|, |v| ≤ 2^18` on `VkPolyPt2Model`. -/
def VkPolyPt2Model.Bounded (p : VkPolyPt2Model) : Prop :=
  -vkPolyCoordBound ≤ p.u ∧ p.u ≤ vkPolyCoordBound ∧
  -vkPolyCoordBound ≤ p.v ∧ p.v ≤ vkPolyCoordBound

/-- Contiguous 2D loop descriptor (`16 B`: `start, count`). -/
structure VkPolyLoop2Model where
  start : Nat
  count : Nat
  deriving DecidableEq, Repr, Inhabited

/-- Output 2D triangle vertex-index triple (`24 B`: `i0, i1, i2`). -/
structure VkPolyTri2Model where
  i0 : Nat
  i1 : Nat
  i2 : Nat
  deriving DecidableEq, Repr, Inhabited

/-- Exact integer 2D orientation determinant `(b - a) × (c - a)` (`2 × signed triangle area`). -/
def vkPolyOrient2d (a b c : VkPolyPt2Model) : Int :=
  (b.u - a.u) * (c.v - a.v) - (b.v - a.v) * (c.u - a.u)

/-- Exact integer 2D shoelace edge term `a.u * b.v - b.u * a.v`. -/
def vkPolyShoelaceEdge (a b : VkPolyPt2Model) : Int :=
  a.u * b.v - b.u * a.v

/-- Exact integer shoelace signed double area of a closed vertex-index ring. -/
def vkPolyRingArea2 (pts : List VkPolyPt2Model) (ring : List Nat) : Int :=
  match ring with
  | [] => 0
  | [_] => 0
  | r0 :: _ =>
    let rec go : List Nat → Int
      | [] => 0
      | [last] => vkPolyShoelaceEdge (pts.getD last default) (pts.getD r0 default)
      | a :: b :: rest =>
        vkPolyShoelaceEdge (pts.getD a default) (pts.getD b default) + go (b :: rest)
    go ring

/-- Index list `[start, start + 1, ..., start + count - 1]` for a `VkPolyLoop2Model`. -/
def vkPolyLoopIndices (lp : VkPolyLoop2Model) : List Nat :=
  (List.range lp.count).map (fun k => lp.start + k)

/-- Rotate a non-empty list so element at index `pos` comes first. -/
def vkPolyRotateList (xs : List Nat) (pos : Nat) : List Nat :=
  xs.drop pos ++ xs.take pos

/-- Exact Eberly bridge splice: inserts a hole ring (rotated to its rightmost vertex `mPos`)
into `ring` immediately after bridge position `bPos`, adding two opposite bridge edges
`(ring[bPos] → hole[mPos])` and `(hole[mPos] → ring[bPos])`. -/
def vkPolySpliceHole (ring hole : List Nat) (bPos mPos : Nat) : List Nat :=
  let rot := vkPolyRotateList hole mPos
  match ring.getD bPos 0, rot with
  | bp, m :: _ =>
    ring.take (bPos + 1) ++ rot ++ [m, bp] ++ ring.drop (bPos + 1)
  | _, [] => ring

/-- Remove vertex at index `k` from a cyclic ring (`ring.length ≥ 4`). -/
def vkPolyRemoveAt (ring : List Nat) (k : Nat) : List Nat :=
  ring.take k ++ ring.drop (k + 1)

/-- Sum of `vkPolyOrient2d` across a list of output triangles. -/
def vkPolyTrisArea2 (pts : List VkPolyPt2Model) (tris : List VkPolyTri2Model) : Int :=
  tris.foldl (fun acc t =>
    acc + vkPolyOrient2d (pts.getD t.i0 default) (pts.getD t.i1 default)
                         (pts.getD t.i2 default)) 0

/-- Sum of signed double areas across all loops (`Area2(outer) + ∑ Area2(hole_k)`). -/
def vkPolyLoopsTotalArea2 (pts : List VkPolyPt2Model) (loops : List VkPolyLoop2Model) : Int :=
  loops.foldl (fun acc lp => acc + vkPolyRingArea2 pts (vkPolyLoopIndices lp)) 0

/-- Well-formedness of a multi-loop 2D planar face input for Eberly bridging & ear-clipping:
`1` CCW outer loop (`area2 > 0`) + `n_holes ≥ 0` CW hole loops (`area2 < 0`), contiguous in `pts`,
all coordinates bounded `|u, v| ≤ 2^18`. -/
def VkPolyEarInputWf (pts : List VkPolyPt2Model) (loops : List VkPolyLoop2Model) : Prop :=
  1 ≤ loops.length ∧ loops.length ≤ vkPolyMaxEarLoops ∧
  3 ≤ pts.length ∧ pts.length ≤ vkPolyMaxEarPts ∧
  (∀ (i : Nat) (hi : i < pts.length), (pts[i]'hi).Bounded) ∧
  (loops.foldl (fun acc lp => acc + lp.count) 0 = pts.length) ∧
  (∀ (l : Nat) (hl : l < loops.length),
    let lp := loops[l]'hl
    3 ≤ lp.count ∧
    lp.start = (loops.take l).foldl (fun acc x => acc + x.count) 0 ∧
    (if l = 0 then 0 < vkPolyRingArea2 pts (vkPolyLoopIndices lp)
     else vkPolyRingArea2 pts (vkPolyLoopIndices lp) < 0))

/-- Exact soundness postcondition of `brep_vk_bridge_and_earclip_face`:
* Output triangle count equals `pts.length + 2 * (loops.length - 1) - 2`.
* Every triangle has valid vertex indices `< pts.length` and strictly positive `orient2d > 0`.
* Sum of triangle signed double areas equals exact `Area2(outer) + ∑ Area2(hole_k)`. -/
def VkPolyEarClipOk (pts : List VkPolyPt2Model) (loops : List VkPolyLoop2Model)
    (tris : List VkPolyTri2Model) (totalArea2 : Int) : Prop :=
  tris.length = pts.length + 2 * (loops.length - 1) - 2 ∧
  (∀ t ∈ tris,
    t.i0 < pts.length ∧ t.i1 < pts.length ∧ t.i2 < pts.length ∧
    0 < vkPolyOrient2d (pts.getD t.i0 default) (pts.getD t.i1 default)
                       (pts.getD t.i2 default)) ∧
  totalArea2 = vkPolyTrisArea2 pts tris ∧
  totalArea2 = vkPolyLoopsTotalArea2 pts loops

/-! ## 4. Exact Green-Gauss `6 * Vol`, Symbolic `(+∞, +∞², +∞³)`, & Shell-to-BSP Models -/

/-- Exact integer 3×3 determinant `a · (b × c)` for 3D integer vertices. -/
def vkPolyDet3Int (a b c : Pt3Int) : Int :=
  a.x * (b.y * c.z - b.z * c.y) -
  a.y * (b.x * c.z - b.z * c.x) +
  a.z * (b.x * c.y - b.y * c.x)

/-- Exact Green-Gauss `6 * Vol` tetrahedral contribution of one face `f` over all its loops
(outer CCW + holes CW) anchored at the first vertex `va` of the face's first loop. -/
def vkPolyFaceVol6 (sh : VkPolyShellModel) (f : Nat) : Int :=
  let fc := sh.faces.getD f default
  let lp0 := sh.loops.getD fc.firstLoop default
  let va := (sh.verts.getD (sh.hes.getD lp0.firstHe default).v0 default).toPt3Int
  (List.range fc.nLoops).foldl (fun acc lk =>
    let lp := sh.loops.getD (fc.firstLoop + lk) default
    acc + (List.range lp.nHes).foldl (fun acc2 hk =>
      let he := sh.hes.getD (lp.firstHe + hk) default
      let u := (sh.verts.getD he.v0 default).toPt3Int
      let v := (sh.verts.getD he.v1 default).toPt3Int
      acc2 + vkPolyDet3Int va u v) 0) 0

/-- Exact Green-Gauss signed `6 * Vol` of a closed planar `VkPolyShellModel`. -/
def vkPolyShellSignedVol6 (sh : VkPolyShellModel) : Int :=
  (List.range sh.faces.length).foldl (fun acc f => acc + vkPolyFaceVol6 sh f) 0

/-- Exact symbolic sign of plane `(a, b, c, d)` at exterior-infinity `(+∞, +∞², +∞³)`:
lexicographic sign of `(c, b, a)` (`+1` if `> 0`, `-1` if `< 0`, `0` only if normal is zero). -/
def vkPolyPlaneInfSign (a b c : Int) : Int :=
  if c > 0 then 1 else if c < 0 then -1
  else if b > 0 then 1 else if b < 0 then -1
  else if a > 0 then 1 else if a < 0 then -1
  else 0

/-- Bounded-fuel evaluation of symbolic exterior-infinity `(+∞, +∞², +∞³)` in a flat `Bsp3D` tree.
Returns `0` (`OUT`), `1` (`IN`), or `2` (`ERR`). -/
def vkPolyBspEvalInfFuel (nodes : List Bsp3DNodeModel) : Nat → Nat → Nat
  | 0, _ => 2
  | fuel + 1, idx =>
    if idx < nodes.length then
      let nd := nodes.getD idx default
      if nd.isLeaf = 1 then
        if nd.solid ≤ 1 then nd.solid else 2
      else
        let sg := vkPolyPlaneInfSign nd.a nd.b nd.c
        if sg < 0 then vkPolyBspEvalInfFuel nodes fuel nd.childNeg
        else if sg > 0 then vkPolyBspEvalInfFuel nodes fuel nd.childPos
        else 2
    else 2

/-- Deterministic symbolic exterior-infinity evaluation in a flat `Bsp3D` tree. -/
def vkPolyBspEvalInf (nodes : List Bsp3DNodeModel) : Nat :=
  vkPolyBspEvalInfFuel nodes (nodes.length + 1) 0

/-- Query block for symbolic face-side perturbation `p + dirS * ε * n + (+ε², +ε³, +ε⁴)`. -/
structure VkPolyFaceSideQueryModel where
  px   : Int
  py   : Int
  pz   : Int
  w    : Int
  nx   : Int
  ny   : Int
  nz   : Int
  dirS : Int
  deriving DecidableEq, Repr, Inhabited

/-- Bounded-fuel symbolic face-side perturbation evaluation in a flat `Bsp3D` tree. -/
def vkPolyBspEvalFaceSideFuel (nodes : List Bsp3DNodeModel) (q : VkPolyFaceSideQueryModel) :
    Nat → Nat → Nat
  | 0, _ => 2
  | fuel + 1, idx =>
    if idx < nodes.length then
      let nd := nodes.getD idx default
      if nd.isLeaf = 1 then
        if nd.solid ≤ 1 then nd.solid else 2
      else
        let v := nd.a * q.px + nd.b * q.py + nd.c * q.pz + nd.d * q.w
        if v < 0 then vkPolyBspEvalFaceSideFuel nodes q fuel nd.childNeg
        else if v > 0 then vkPolyBspEvalFaceSideFuel nodes q fuel nd.childPos
        else
          let dot := q.dirS * (nd.a * q.nx + nd.b * q.ny + nd.c * q.nz)
          if dot < 0 then vkPolyBspEvalFaceSideFuel nodes q fuel nd.childNeg
          else if dot > 0 then vkPolyBspEvalFaceSideFuel nodes q fuel nd.childPos
          else
            let sg := vkPolyPlaneInfSign nd.a nd.b nd.c
            if sg < 0 then vkPolyBspEvalFaceSideFuel nodes q fuel nd.childNeg
            else if sg > 0 then vkPolyBspEvalFaceSideFuel nodes q fuel nd.childPos
            else 2
    else 2

/-- Deterministic symbolic face-side evaluation in a flat `Bsp3D` tree. -/
def vkPolyBspEvalFaceSide (nodes : List Bsp3DNodeModel) (q : VkPolyFaceSideQueryModel) : Nat :=
  vkPolyBspEvalFaceSideFuel nodes q (nodes.length + 1) 0

/-- Extract the outward `Plane3D` list of all faces of a planar `VkPolyShellModel`. -/
def vkPolyShellPlanes (sh : VkPolyShellModel) : List Plane3D :=
  sh.faces.map (fun fc => (sh.surfs.getD fc.surfId default).toPlane3D)

/-- Convexity predicate for a planar integer-grid shell: every shell vertex lies on the
non-positive (`≤ 0`) side of every face plane. -/
def VkPolyShellConvex (sh : VkPolyShellModel) : Prop :=
  ∀ (f : Nat) (_ : f < sh.faces.length) (v : Nat) (_ : v < sh.verts.length),
    evalPlaneInt (sh.verts.getD v default).toPt3Int
      (sh.surfs.getD (sh.faces.getD f default).surfId default).toPlane3D ≤ 0

/-- Every vertex of every face `f` of `sh` lies strictly on face `f`'s plane (`eval = 0`). -/
def VkPolyShellFacesPlanar (sh : VkPolyShellModel) : Prop :=
  ∀ (f : Nat) (_ : f < sh.faces.length),
    let fc := sh.faces.getD f default
    let pl := (sh.surfs.getD fc.surfId default).toPlane3D
    ∀ lk, lk < fc.nLoops →
      let lp := sh.loops.getD (fc.firstLoop + lk) default
      ∀ hk, hk < lp.nHes →
        let he := sh.hes.getD (lp.firstHe + hk) default
        evalPlaneInt (sh.verts.getD he.v0 default).toPt3Int pl = 0

/-- Exact soundness postcondition of `brep_vk_shell_to_bsp`:
* Input shell is well-formed planar integer-grid with positive Green-Gauss volume `6*Vol > 0`.
* Output flat `Bsp3D` tree satisfies `Bsp3DFlatWf` and symbolic exterior-infinity `OUT (0)`.
* Every face's vertices lie on its plane and each face has a witness point on its plane whose
  inward/outward symbolic perturbation satisfies `sn = 1, sp = 0`.
* When the shell is convex, the output nodes are the exact right-linear half-space chain
  `minkpBuildHspaceNodes (vkPolyShellPlanes sh)`. -/
def VkPolyShellBspOk (sh : VkPolyShellModel) (nodes : List Bsp3DNodeModel) : Prop :=
  VkPolyPlanarGridShellWf sh ∧
  0 < vkPolyShellSignedVol6 sh ∧
  VkPolyShellFacesPlanar sh ∧
  Bsp3DFlatWf nodes ∧
  vkPolyBspEvalInf nodes = 0 ∧
  (∀ (f : Nat) (_ : f < sh.faces.length),
    let pl := (sh.surfs.getD (sh.faces.getD f default).surfId default).toPlane3D
    ∃ (px py pz : Int),
      pl.a * px + pl.b * py + pl.c * pz + pl.d * 3 = 0 ∧
      vkPolyBspEvalFaceSide nodes ⟨px, py, pz, 3, pl.a, pl.b, pl.c, -1⟩ = 1 ∧
      vkPolyBspEvalFaceSide nodes ⟨px, py, pz, 3, pl.a, pl.b, pl.c, 1⟩ = 0) ∧
  (VkPolyShellConvex sh → nodes = minkpBuildHspaceNodes (vkPolyShellPlanes sh))

/-! ## 5. Exact 3×3 Cramer Intersection & Convex Half-Space Materializer Models -/

/-- Exact half-space plane bound for `brep_vk_materialize_hspaces`:
`|a, b, c| ≤ 2^16`, `(a, b, c) ≠ (0, 0, 0)`, `|d| ≤ 2^32`. -/
def VkPolyHspaceBounded (pl : Plane3D) : Prop :=
  -vkPolyHspaceNBound ≤ pl.a ∧ pl.a ≤ vkPolyHspaceNBound ∧
  -vkPolyHspaceNBound ≤ pl.b ∧ pl.b ≤ vkPolyHspaceNBound ∧
  -vkPolyHspaceNBound ≤ pl.c ∧ pl.c ≤ vkPolyHspaceNBound ∧
  pl.NonZero ∧
  -vkPolyHspaceDBound ≤ pl.d ∧ pl.d ≤ vkPolyHspaceDBound

/-- Exact 3×3 Cramer determinant `det([n1; n2; n3]) = n1 · (n2 × n3)`. -/
def vkPolyCramerDet (p1 p2 p3 : Plane3D) : Int :=
  p1.a * (p2.b * p3.c - p3.b * p2.c) -
  p1.b * (p2.a * p3.c - p3.a * p2.c) +
  p1.c * (p2.a * p3.b - p3.a * p2.b)

/-- Exact 3×3 Cramer X numerator `det([-d; b; c])`. -/
def vkPolyCramerNumX (p1 p2 p3 : Plane3D) : Int :=
  (-p1.d) * (p2.b * p3.c - p3.b * p2.c) -
  p1.b * ((-p2.d) * p3.c - (-p3.d) * p2.c) +
  p1.c * ((-p2.d) * p3.b - (-p3.d) * p2.b)

/-- Exact 3×3 Cramer Y numerator `det([a; -d; c])`. -/
def vkPolyCramerNumY (p1 p2 p3 : Plane3D) : Int :=
  p1.a * ((-p2.d) * p3.c - (-p3.d) * p2.c) -
  (-p1.d) * (p2.a * p3.c - p3.a * p2.c) +
  p1.c * (p2.a * (-p3.d) - p3.a * (-p2.d))

/-- Exact 3×3 Cramer Z numerator `det([a; b; -d])`. -/
def vkPolyCramerNumZ (p1 p2 p3 : Plane3D) : Int :=
  p1.a * (p2.b * (-p3.d) - p3.b * (-p2.d)) -
  p1.b * (p2.a * (-p3.d) - p3.a * (-p2.d)) +
  (-p1.d) * (p2.a * p3.b - p3.a * p2.b)

/-- Sign-normalized (`det > 0`) exact Cramer solution of 3 planes as a `HomPt3`. -/
def vkPolyCramerHomPt (p1 p2 p3 : Plane3D) : HomPt3 :=
  let d := vkPolyCramerDet p1 p2 p3
  let nx := vkPolyCramerNumX p1 p2 p3
  let ny := vkPolyCramerNumY p1 p2 p3
  let nz := vkPolyCramerNumZ p1 p2 p3
  if d < 0 then ⟨-nx, -ny, -nz, -d⟩ else ⟨nx, ny, nz, d⟩

/-- Exact `CReal³` closed half-space polyhedron containment `⋂_{m < k} {p | eval(p, H_m) ≤ 0}`. -/
def VkPolyInHspacePoly (planes : List Plane3D) : Set3 :=
  fun p => ∀ pl ∈ planes, evalPlaneReal p pl ≤ (0 : CReal)

/-- Convert a `Plane3D` to a `HomPlane3` with identical integer coefficients. -/
def vkPolyPlaneToHom (pl : Plane3D) : HomPlane3 :=
  ⟨pl.a, pl.b, pl.c, pl.d⟩

/-- Exact Cramer feasibility witness for one materialized homogeneous vertex `v`:
there exist three plane indices `i < j < l < planes.length` with `det ≠ 0` such that `v` is
projectively identical to `vkPolyCramerHomPt planes[i] planes[j] planes[l]`, and `v` satisfies
`evalHomPlaneInt v.toHomPt3 H_m ≤ 0` for all `m < planes.length`. -/
def VkPolyCramerVertWit (planes : List Plane3D) (v : VkPolyVertModel) : Prop :=
  0 < v.w ∧
  (∃ i j l : Nat, i < j ∧ j < l ∧ l < planes.length ∧
    let p1 := planes.getD i default
    let p2 := planes.getD j default
    let p3 := planes.getD l default
    vkPolyCramerDet p1 p2 p3 ≠ 0 ∧
    homPtEq v.toHomPt3 (vkPolyCramerHomPt p1 p2 p3) = true) ∧
  (∀ m, m < planes.length →
    evalHomPlaneInt v.toHomPt3 (vkPolyPlaneToHom (planes.getD m default)) ≤ 0)

/-- Exact soundness postcondition of `brep_vk_materialize_hspaces`:
* Output shell satisfies closed 2-manifold `VkPolyShellWf` (`nVerts ≥ 4`, `nFaces ≥ 4`,
  `nHes ≥ 12`).
* Every materialized vertex has a verified `VkPolyCramerVertWit` (non-singular 3-plane Cramer
  incidence + containment in all `k` half-spaces). -/
def VkPolyMatHspacesOk (planes : List Plane3D) (sh : VkPolyShellModel) : Prop :=
  VkPolyShellWf sh ∧
  4 ≤ sh.hdr.nVerts ∧ 4 ≤ sh.hdr.nFaces ∧ 12 ≤ sh.hdr.nHes ∧
  (∀ (v : Nat) (hv : v < sh.verts.length),
    VkPolyCramerVertWit planes (sh.verts[v]'hv))

/-! ## 6. Direct `ProfileProd` Conversion & `StepExport v2` Packing Models -/

/-- Exact `ProfileProd` loop descriptor copy (ref-pure, matching 32-byte `BrepProfLoop`). -/
structure VkPolyProfLoopModel where
  segStart : Nat
  segCount : Nat
  isHole   : Nat
  loopId   : Nat
  deriving DecidableEq, Repr, Inhabited

/-- Exact `ProfileProd` surface descriptor copy (ref-pure, matching 64-byte `BrepProfSurf`). -/
structure VkPolyProfSurfModel where
  kind   : Nat
  p0     : Int
  p1     : Int
  p2     : Int
  p3     : Int
  orient : Int
  tag0   : Nat
  tag1   : Nat
  deriving DecidableEq, Repr, Inhabited

/-- Exact `ProfileProd` face descriptor copy (ref-pure, matching 32-byte `BrepProfFace`). -/
structure VkPolyProfFaceModel where
  surfId    : Nat
  firstHe   : Nat
  nLoops    : Nat
  originTag : Nat
  deriving DecidableEq, Repr, Inhabited

/-- Exact `ProfileProd` half-edge descriptor copy (ref-pure, matching 64-byte `BrepProfHe`). -/
structure VkPolyProfHeModel where
  v0    : Nat
  v1    : Nat
  twin  : Nat
  next  : Nat
  prev  : Nat
  face  : Nat
  loop  : Nat
  flags : Nat
  deriving DecidableEq, Repr, Inhabited

/-- Exact `ProfileProd` extrude counts copy (ref-pure, matching 64-byte `BrepProfCounts`). -/
structure VkPolyProfCountsModel where
  nVerts : Nat
  nSurfs : Nat
  nFaces : Nat
  nHes   : Nat
  nRings : Nat
  euler  : Int
  nEdges : Nat
  pad    : Nat
  deriving DecidableEq, Repr, Inhabited

/-- Pure conversion of `ProfileProd` extrude output into a canonical `VkPolyShellModel`. -/
def vkPolyOfProfExtrude (loops : List VkPolyProfLoopModel) (m : Nat)
    (verts : List VkPolyVertModel) (surfs : List VkPolyProfSurfModel)
    (faces : List VkPolyProfFaceModel) (hes : List VkPolyProfHeModel) : VkPolyShellModel :=
  let nl := loops.length
  let vkSurfs := surfs.map (fun s =>
    ⟨s.kind - 1, s.p0, s.p1, s.p2, s.p3, s.orient, s.tag0, s.tag1⟩)
  let vkFaces : List VkPolyFaceModel :=
    (List.range (2 + m)).map (fun fi =>
      let pf := faces.getD fi default
      if fi = 0 then ⟨0, 0, nl, pf.originTag⟩
      else if fi = 1 then ⟨1, nl, nl, pf.originTag⟩
      else ⟨fi, 2 * nl + (fi - 2), 1, pf.originTag⟩)
  let botLoops := loops.map (fun lp => ⟨0, lp.segStart, lp.segCount, lp.isHole⟩)
  let topLoops := loops.map (fun lp => ⟨1, m + lp.segStart, lp.segCount, lp.isHole⟩)
  let sideLoops := (List.range m).map (fun s => ⟨2 + s, 2 * m + 4 * s, 4, 0⟩)
  let vkLoops : List VkPolyLoopModel := botLoops ++ topLoops ++ sideLoops
  let vkHes : List VkPolyHeModel :=
    (List.range (6 * m)).map (fun h =>
      let ph := hes.getD h default
      let lid :=
        if h < m then ph.loop
        else if h < 2 * m then nl + ph.loop
        else 2 * nl + (h - 2 * m) / 4
      ⟨ph.v0, ph.v1, ph.twin, ph.next, ph.prev, lid⟩)
  { hdr := ⟨2 * m, 2 + m, 2 + m, 2 * nl + m, 6 * m, 1, 1, 0⟩
    verts := verts
    surfs := vkSurfs
    faces := vkFaces
    loops := vkLoops
    hes := vkHes }

/-- Exact rounded micron conversion `round(x * 1_000_000 / den)` (`den > 0`). -/
def vkPolyRoundUm (x den : Int) : Int :=
  if x < 0 then
    -(((((-x) * 1000000) + den / 2) / den))
  else
    (((x * 1000000) + den / 2) / den)

/-- Exact structural well-formedness of a packed `StepExport v2` descriptor emitted by
`brep_vk_pack_step_export_v2` (matching `StepExport.validate_{verts_edges,topo,loops}`!). -/
structure VkPolyStepVertModel where
  geomVertId : Nat
  xUm        : Int
  yUm        : Int
  zUm        : Int
  deriving DecidableEq, Repr, Inhabited

structure VkPolyStepEdgeModel where
  geomEdgeId : Nat
  vStart     : Nat
  vEnd       : Nat
  dirXUm     : Int
  dirYUm     : Int
  dirZUm     : Int
  lenUm      : Nat
  curveKind  : Nat
  flags      : Nat
  pad        : Nat
  deriving DecidableEq, Repr, Inhabited

structure VkPolyStepHeModel where
  geomEdgeId : Nat
  sense      : Nat
  loopId     : Nat
  pad        : Nat
  deriving DecidableEq, Repr, Inhabited

structure VkPolyStepLoopModel where
  heStart : Nat
  heCnt   : Nat
  isOuter : Nat
  faceId  : Nat
  deriving DecidableEq, Repr, Inhabited

structure VkPolyStepFaceModel where
  faceId    : Nat
  sheetId   : Nat
  surfKind  : Nat
  orient    : Nat
  loopStart : Nat
  loopCnt   : Nat
  origXUm   : Int
  origYUm   : Int
  origZUm   : Int
  axXUm     : Int
  axYUm     : Int
  axZUm     : Int
  refXUm    : Int
  refYUm    : Int
  refZUm    : Int
  rMajorUm  : Nat
  rMinorUm  : Nat
  pad0      : Nat
  pad1      : Nat
  deriving DecidableEq, Repr, Inhabited

/-- Exact `StepExport v2` descriptor validation predicate guaranteed by
`brep_vk_pack_step_export_v2`. -/
def VkPolyStepPackOk (verts : List VkPolyStepVertModel) (edges : List VkPolyStepEdgeModel)
    (hes : List VkPolyStepHeModel) (loops : List VkPolyStepLoopModel)
    (faces : List VkPolyStepFaceModel) (nSheets : Nat) : Prop :=
  1 ≤ verts.length ∧ 1 ≤ edges.length ∧ 1 ≤ hes.length ∧
  1 ≤ loops.length ∧ 1 ≤ faces.length ∧ 1 ≤ nSheets ∧
  2 * edges.length = hes.length ∧
  (∀ (i : Nat) (hi : i < verts.length), (verts[i]'hi).geomVertId = i) ∧
  (∀ (e : Nat) (he : e < edges.length),
    let ed := edges[e]'he
    ed.geomEdgeId = e ∧ ed.vStart < verts.length ∧ ed.vEnd < verts.length ∧
    ed.vStart ≠ ed.vEnd ∧ 0 < ed.lenUm ∧ ed.curveKind = 1) ∧
  (∀ (h : Nat) (hh : h < hes.length),
    let ho := hes[h]'hh
    ho.geomEdgeId < edges.length ∧ ho.sense ≤ 1 ∧ ho.loopId < loops.length) ∧
  (∀ (l : Nat) (hl : l < loops.length),
    let lp := loops[l]'hl
    2 ≤ lp.heCnt ∧ lp.heStart ≤ hes.length ∧ lp.heCnt ≤ hes.length - lp.heStart ∧
    lp.isOuter ≤ 1 ∧ lp.faceId < faces.length ∧
    ∀ k, k < lp.heCnt →
      let h0 := hes.getD (lp.heStart + k) default
      let h1 := hes.getD (lp.heStart + (if k + 1 < lp.heCnt then k + 1 else 0)) default
      let e0 := edges.getD h0.geomEdgeId default
      let e1 := edges.getD h1.geomEdgeId default
      (if h0.sense ≠ 0 then e0.vEnd else e0.vStart) =
      (if h1.sense ≠ 0 then e1.vStart else e1.vEnd)) ∧
  (∀ (f : Nat) (hf : f < faces.length),
    let fc := faces[f]'hf
    fc.faceId = f ∧ fc.sheetId < nSheets ∧ fc.surfKind = 1 ∧ fc.orient = 1 ∧
    1 ≤ fc.loopCnt ∧ fc.loopStart ≤ loops.length ∧ fc.loopCnt ≤ loops.length - fc.loopStart ∧
    (fc.axXUm ≠ 0 ∨ fc.axYUm ≠ 0 ∨ fc.axZUm ≠ 0) ∧
    (fc.refXUm ≠ 0 ∨ fc.refYUm ≠ 0 ∨ fc.refZUm ≠ 0) ∧
    fc.axXUm * fc.refXUm + fc.axYUm * fc.refYUm + fc.axZUm * fc.refZUm = 0)

/-! ## 7. Stage V1 Compositional Solid Operation Algebra (`Set3`) -/

/-- Exact regularized polyhedral solid step in a Stage V1 verified pipeline. -/
inductive VkPolyV1Op where
  | extrude (inProfile2D : CReal → CReal → Prop) (z0 z1 : CReal)
  | xform (A : Set3) (R : Mat3Real) (t : Pt3Real)
  | linearArray (A : Set3) (step : Pt3Real) (nCopies : Nat)
  | polarArray (A : Set3) (mats : List (Mat3Real × Pt3Real))
  | erodeLinf (planes : List Plane3D) (r : Int)
  | chamfer (basePlanes chamferPlanes : List Plane3D)
  | boolOp (op : BoolOp) (tA tB : BspTree)

/-- Exact Requicha `Set3` denotation of a Stage V1 verified solid operation. -/
noncomputable def VkPolyV1Op.denote : VkPolyV1Op → Set3
  | .extrude inProf z0 z1 => fun p => inProf p.1 p.2.1 ∧ z0 ≤ p.2.2 ∧ p.2.2 ≤ z1
  | .xform A R t => fun p => ∃ q, A q ∧ p = pt3Add (mat3MulVec R q) t
  | .linearArray A step nCopies =>
      fun p => ∃ k < nCopies, ∃ q, A q ∧
        p = (q.1 + CReal.ofRat (k : Rat) * step.1,
             q.2.1 + CReal.ofRat (k : Rat) * step.2.1,
             q.2.2 + CReal.ofRat (k : Rat) * step.2.2)
  | .polarArray A mats =>
      fun p => ∃ mt ∈ mats, ∃ q, A q ∧ p = pt3Add (mat3MulVec mt.1 q) mt.2
  | .erodeLinf planes r =>
      Regularize (HspaceOpenSet3 (minkpMaskedPlanes planes r 0 0 0))
  | .chamfer basePlanes chamferPlanes =>
      Regularize (HspaceOpenSet3 (basePlanes ++ chamferPlanes))
  | .boolOp op tA tB =>
      RegOp op tA.toSet3 tB.toSet3

end

end LeanQbe.T.Examples.BRep.Ref
