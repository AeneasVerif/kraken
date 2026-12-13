/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.BRep.Ref.Set3
public import LeanQbe.T.Examples.BRep.Ref.Tier0

/-!
# Pure Mathematical Reference Models for Stage 2a 2D UV Arrangement & Topology Verification
  (`BRep/Ref/UvArrange.lean`)

Zero-Mathlib, `[P-Ref]`-pure mathematical definitions (`0` theorems/lemmas, `0` C0/Spec/Proof
imports) for the Stage 2a pure-GPR 2D UV arrangement & topology primitives:
1. Saturating outward ULP order-key widening (`keySubSat`, `keyAddSat`, `IvBox3OrderKeys.widenUlp`)
2. Arena-indirect 2D UV half-edge / DCEL structural, twin-involution & `UV_POLE_EDGE` retention
   invariant (`UvHalfEdgeModel`, `DcelTwinsValid`)
3. Exact 2D integer collinearity & strict betweenness for `LINE` slab-artifact merging
   (`uvCollinearInt`, `uvForwardMonoInt`, `uvStrictBetweenInt`, `CanMergeCollinear`)
4. CW hole-nesting lowest-slab probe selection (`UvHeIncident`, `UvCwHoleProbeValid`)
5. UV face loop winding & nesting-tree validation (`UvLoopDescModel`, `FaceNestingValid`)
6. Coplanar sub-face merge compatibility, `Set3` union preservation & twin-seam flux cancellation
   (`CoplanarFaceDescModel`, `CoplanarFacesMergeable`, `boundaryEdgeFlux`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.BRep.Ref

@[expose] public section

/-! ## 1. Pure-GPR Order-Key Outward ULP Box Expansion -/

def keyNegDblMax : BitVec 64 := 0x0010000000000000#64
def keyPosDblMax : BitVec 64 := 0xFFEFFFFFFFFFFFFF#64
def keyPosZero   : BitVec 64 := 0x8000000000000000#64
def keyNegZero   : BitVec 64 := 0x7FFFFFFFFFFFFFFF#64
def keyNegMin    : BitVec 64 := 0x7FFFFFFFFFFFFFFE#64

def keySubSat (k d : BitVec 64) : BitVec 64 :=
  if k ≤ keyNegDblMax then keyNegDblMax
  else
    let res := if d < k - keyNegDblMax then k - d else keyNegDblMax
    if keyPosZero ≤ k ∧ res < keyPosZero then
      if keyNegDblMax < res then res - 1#64 else keyNegDblMax
    else res

def keyAddSat (k d : BitVec 64) : BitVec 64 :=
  if keyPosDblMax ≤ k then keyPosDblMax
  else
    let res := if d < keyPosDblMax - k then k + d else keyPosDblMax
    if k ≤ keyNegMin ∧ keyNegZero ≤ res then
      if res < keyPosDblMax then res + 1#64 else keyPosDblMax
    else res

def keyWidenSat (k d : BitVec 64) (isUpper : Bool) : BitVec 64 :=
  if isUpper then keyAddSat k d else keySubSat k d

/-- Raw 6-key 3D order-key AABB payload matching `BrepIvBox3` (48 bytes). -/
structure IvBox3OrderKeys where
  xmin_k : BitVec 64
  xmax_k : BitVec 64
  ymin_k : BitVec 64
  ymax_k : BitVec 64
  zmin_k : BitVec 64
  zmax_k : BitVec 64
  deriving DecidableEq, Repr

def IvBox3OrderKeys.AllFinite (b : IvBox3OrderKeys) : Prop :=
  keyIsFinite b.xmin_k = true ∧ keyIsFinite b.xmax_k = true ∧
  keyIsFinite b.ymin_k = true ∧ keyIsFinite b.ymax_k = true ∧
  keyIsFinite b.zmin_k = true ∧ keyIsFinite b.zmax_k = true

def IvBox3OrderKeys.toIvBox3Keys (b : IvBox3OrderKeys) : IvBox3Keys :=
  { xmin_k := b.xmin_k
    xmax_k := b.xmax_k
    ymin_k := b.ymin_k
    ymax_k := b.ymax_k
    zmin_k := b.zmin_k
    zmax_k := b.zmax_k }

def IvBox3OrderKeys.Ordered (b : IvBox3OrderKeys) : Prop :=
  b.xmin_k ≤ b.xmax_k ∧ b.ymin_k ≤ b.ymax_k ∧ b.zmin_k ≤ b.zmax_k

def IvBox3OrderKeys.ContainsKey (b : IvBox3OrderKeys) (kx ky kz : BitVec 64) : Prop :=
  b.xmin_k ≤ kx ∧ kx ≤ b.xmax_k ∧
  b.ymin_k ≤ ky ∧ ky ≤ b.ymax_k ∧
  b.zmin_k ≤ kz ∧ kz ≤ b.zmax_k

def IvBox3OrderKeys.SubBox (a b : IvBox3OrderKeys) : Prop :=
  b.xmin_k ≤ a.xmin_k ∧ a.xmax_k ≤ b.xmax_k ∧
  b.ymin_k ≤ a.ymin_k ∧ a.ymax_k ≤ b.ymax_k ∧
  b.zmin_k ≤ a.zmin_k ∧ a.zmax_k ≤ b.zmax_k

def IvBox3OrderKeys.widenUlp (b : IvBox3OrderKeys) (delta : BitVec 64) : IvBox3OrderKeys :=
  { xmin_k := keySubSat b.xmin_k delta
    xmax_k := keyAddSat b.xmax_k delta
    ymin_k := keySubSat b.ymin_k delta
    ymax_k := keyAddSat b.ymax_k delta
    zmin_k := keySubSat b.zmin_k delta
    zmax_k := keyAddSat b.zmax_k delta }

/-! ## 2. Arena-Indirect 2D UV Half-Edge / DCEL Model & `UV_POLE_EDGE` Retention -/

def uvHePoleFlag : BitVec 32 := 1#32
def uvHeLineFlag : BitVec 32 := 2#32
def uvHeBoundaryFlag : BitVec 32 := 4#32
def uvHeActiveFlag : BitVec 32 := 8#32

/-- Logical descriptor of one 32-byte arena-indirect `BrepUvHalfEdge`. -/
structure UvHalfEdgeModel where
  vFrom      : Nat
  vTo        : Nat
  twin       : Nat
  next       : Nat
  prev       : Nat
  loopId     : Nat
  flags      : BitVec 32
  polyHandle : Nat
  deriving DecidableEq, Repr

def UvHalfEdgeModel.isPole (e : UvHalfEdgeModel) : Prop :=
  (e.flags &&& uvHePoleFlag) ≠ 0#32

def UvHalfEdgeModel.isLine (e : UvHalfEdgeModel) : Prop :=
  (e.flags &&& uvHeLineFlag) ≠ 0#32

def UvHalfEdgeModel.isBoundary (e : UvHalfEdgeModel) : Prop :=
  (e.flags &&& uvHeBoundaryFlag) ≠ 0#32

def UvHalfEdgeModel.isActive (e : UvHalfEdgeModel) : Prop :=
  (e.flags &&& uvHeActiveFlag) ≠ 0#32

/-- Full 2D UV DCEL structural, strict twin-involution, cycle-consistency, and
`UV_POLE_EDGE` 2D-retention invariant across `hes`. -/
def DcelTwinsValid (hes : List UvHalfEdgeModel) (nVerts nLoops : Nat) : Prop :=
  0 < hes.length ∧ hes.length ≤ 0x0FFFFFFF ∧ nVerts ≤ 0x0FFFFFFF ∧ nLoops ≤ 0x0FFFFFFF ∧
  ∀ (e : Nat) (he : e < hes.length),
    let h := hes[e]'he
    h.vFrom < nVerts ∧ h.vTo < nVerts ∧ h.vFrom ≠ h.vTo ∧ h.loopId < nLoops ∧
    h.isActive ∧
    ∃ (htw : h.twin < hes.length) (hnx : h.next < hes.length) (hpr : h.prev < hes.length),
      let tw := hes[h.twin]'htw
      let nx := hes[h.next]'hnx
      let pr := hes[h.prev]'hpr
      h.twin ≠ e ∧ tw.twin = e ∧ tw.vFrom = h.vTo ∧ tw.vTo = h.vFrom ∧
      (tw.flags &&& uvHePoleFlag) = (h.flags &&& uvHePoleFlag) ∧
      (tw.flags &&& uvHeLineFlag) = (h.flags &&& uvHeLineFlag) ∧
      h.next ≠ e ∧ h.prev ≠ e ∧ nx.prev = e ∧ pr.next = e ∧
      nx.loopId = h.loopId ∧ pr.loopId = h.loopId ∧ nx.vFrom = h.vTo

/-! ## 3. Exact 2D Collinear `LINE` Merge & Strict Betweenness in `ℤ²` -/

/-- Logical descriptor of one 16-byte exact quantized/dyadic 2D UV vertex `BrepUvVert2`. -/
structure UvVert2Model where
  u : BitVec 64
  v : BitVec 64
  deriving DecidableEq, Repr

/-- Safe coordinate bound `2^62 - 1` ensuring all differences lie in `[-(2^63-2), 2^63-2]`. -/
def uvCoordLimit : Int := 0x3FFFFFFFFFFFFFFF

def uvInCoordRange (x : Int) : Prop :=
  -uvCoordLimit ≤ x ∧ x ≤ uvCoordLimit

/-- Exact 2D integer collinearity of consecutive vectors `(u1-u0, v1-v0)` and `(u2-u1, v2-v1)`. -/
def uvCollinearInt (u0 v0 u1 v1 u2 v2 : Int) : Prop :=
  (u1 - u0) * (v2 - v1) = (v1 - v0) * (u2 - u1)

/-- Exact strict forward monotonicity (positive dot product of consecutive direction vectors). -/
def uvForwardMonoInt (u0 v0 u1 v1 u2 v2 : Int) : Prop :=
  (u1 - u0) * (u2 - u1) + (v1 - v0) * (v2 - v1) > 0

/-- Exact strict 2D betweenness in `ℤ²`: `(u1,v1)` lies strictly inside the open segment
connecting `(u0,v0)` to `(u2,v2)`. -/
def uvStrictBetweenInt (u0 v0 u1 v1 u2 v2 : Int) : Prop :=
  (u1 - u0) * (v2 - v0) = (v1 - v0) * (u2 - u0) ∧
  min u0 u2 ≤ u1 ∧ u1 ≤ max u0 u2 ∧
  min v0 v2 ≤ v1 ∧ v1 ≤ max v0 v2 ∧
  ((u0 < u1 ∧ u1 < u2) ∨ (u2 < u1 ∧ u1 < u0) ∨
   (v0 < v1 ∧ v1 < v2) ∨ (v2 < v1 ∧ v1 < v0))

/-- Full predicate certified by `brep_uv_can_merge_collinear`. -/
def CanMergeCollinear (hes : List UvHalfEdgeModel) (verts : List UvVert2Model) (e1 : Nat) : Prop :=
  ∃ (he1 : e1 < hes.length),
    let h1 := hes[e1]'he1
    ∃ (he2 : h1.next < hes.length),
      let h2 := hes[h1.next]'he2
      h1.next ≠ e1 ∧ h2.prev = e1 ∧
      h1.loopId = h2.loopId ∧ h1.vTo = h2.vFrom ∧
      h1.flags = h2.flags ∧
      (h1.flags &&& 15#32) = (uvHeLineFlag ||| uvHeActiveFlag) ∧
      ∃ (hv0 : h1.vFrom < verts.length) (hv1 : h1.vTo < verts.length) (hv2 : h2.vTo < verts.length),
        let p0 := verts[h1.vFrom]'hv0
        let p1 := verts[h1.vTo]'hv1
        let p2 := verts[h2.vTo]'hv2
        uvInCoordRange p0.u.toInt ∧ uvInCoordRange p0.v.toInt ∧
        uvInCoordRange p1.u.toInt ∧ uvInCoordRange p1.v.toInt ∧
        uvInCoordRange p2.u.toInt ∧ uvInCoordRange p2.v.toInt ∧
        uvCollinearInt p0.u.toInt p0.v.toInt p1.u.toInt p1.v.toInt p2.u.toInt p2.v.toInt ∧
        uvForwardMonoInt p0.u.toInt p0.v.toInt p1.u.toInt p1.v.toInt p2.u.toInt p2.v.toInt

/-! ## 4. CW Hole-Nesting Lowest-Slab Probe Selector -/

/-- An active half-edge in `targetLoop` incident to vertex `minVert`. -/
def UvHeIncident (h : UvHalfEdgeModel) (targetLoop minVert : Nat) : Prop :=
  h.isActive ∧ h.loopId = targetLoop ∧ (h.vTo = minVert ∨ h.vFrom = minVert)

/-- Certified lowest-slab CW hole probe edge: in-bounds, active, in `targetLoop`,
strictly entering `minVert` (`vTo = minVert ∧ vFrom ≠ minVert`), and strictly minimizing
the vertical slab key across ALL active edges of `targetLoop` incident to `minVert`. -/
def UvCwHoleProbeValid (hes : List UvHalfEdgeModel) (slabKeys : List (BitVec 64))
    (targetLoop minVert rc : Nat) : Prop :=
  ∃ (hrc : rc < hes.length) (hsk : rc < slabKeys.length),
    let h := hes[rc]'hrc
    h.isActive ∧ h.loopId = targetLoop ∧ h.vTo = minVert ∧ h.vFrom ≠ minVert ∧
    ∀ (j : Nat) (hj : j < hes.length) (hjk : j < slabKeys.length),
      j ≠ rc → UvHeIncident (hes[j]'hj) targetLoop minVert →
      slabKeys[rc]'hsk < slabKeys[j]'hjk

/-! ## 5. UV Face Loop Winding & Nesting-Tree Validator -/

def uvLoopCwOrient : Nat := 0
def uvLoopCcwOrient : Nat := 1
def uvLoopCurvedFlag : BitVec 32 := 1#32
def uvLoopHasPoleFlag : BitVec 32 := 2#32

/-- Logical descriptor of one 32-byte `BrepUvLoopDesc`. -/
structure UvLoopDescModel where
  faceId        : Nat
  orient        : Nat
  enclosingLoop : Nat
  firstHe       : Nat
  edgeCnt       : Nat
  flags         : BitVec 32
  probeHe       : Nat
  minVert       : Nat
  deriving DecidableEq, Repr

/-- Minimum required half-edge count: `>= 2` for curved loops (SolveSpace `>= 2`-arc rule),
`>= 3` for pure `LINE` polygon loops. -/
def UvLoopDescModel.minEdges (l : UvLoopDescModel) : Nat :=
  if (l.flags &&& uvLoopCurvedFlag) ≠ 0#32 then 2 else 3

/-- Sum of half-edge counts across a list of UV loop descriptors. -/
def uvLoopEdgeSum (loops : List UvLoopDescModel) : Nat :=
  loops.foldl (fun acc l => acc + l.edgeCnt) 0

/-- Full face loop winding & nesting-tree invariant certified by `brep_uv_check_face_nesting`. -/
def FaceNestingValid (loops : List UvLoopDescModel) (faceId faceHeCnt : Nat) : Prop :=
  loops ≠ [] ∧ loops.length ≤ 0x0FFFFFFF ∧ faceHeCnt ≤ 0x0FFFFFFF ∧
  uvLoopEdgeSum loops = faceHeCnt ∧
  (∀ (i : Nat) (hi : i < loops.length),
    let l := loops[i]'hi
    l.faceId = faceId ∧
    l.edgeCnt ≥ l.minEdges ∧
    l.firstHe = uvLoopEdgeSum (loops.take i)) ∧
  ∃ (outerIdx : Nat) (ho : outerIdx < loops.length),
    (loops[outerIdx]'ho).orient = uvLoopCcwOrient ∧
    (loops[outerIdx]'ho).enclosingLoop = outerIdx ∧
    ∀ (i : Nat) (hi : i < loops.length),
      i ≠ outerIdx →
      (loops[i]'hi).orient = uvLoopCwOrient ∧
      (loops[i]'hi).enclosingLoop = outerIdx

/-! ## 6. Coplanar Sub-Face Merge Compatibility & Seam Cancellation -/

def surfKindPlane : Nat := 1

/-- Logical descriptor of one 32-byte `BrepCoplanarFaceDesc`. -/
structure CoplanarFaceDescModel where
  surfId      : Nat
  surfKind    : Nat
  orientBit   : Nat
  originShell : Nat
  originClass : Nat
  kept        : Nat
  heFirst     : Nat
  heCnt       : Nat
  deriving DecidableEq, Repr

/-- Exact merge compatibility predicate certified by `brep_coplanar_faces_mergeable`. -/
def CoplanarFacesMergeable (f1 f2 : CoplanarFaceDescModel)
    (hes : List UvHalfEdgeModel) (e1 : Nat) : Prop :=
  f1.kept = 1 ∧ f2.kept = 1 ∧
  f1.surfKind = surfKindPlane ∧ f2.surfKind = surfKindPlane ∧
  f1.surfId = f2.surfId ∧
  f1.orientBit ≤ 1 ∧ f1.orientBit = f2.orientBit ∧
  f1.originShell ≤ 1 ∧ f1.originShell = f2.originShell ∧
  f1.originClass ≤ 3 ∧ f1.originClass = f2.originClass ∧
  ∃ (he1 : e1 < hes.length),
    let h1 := hes[e1]'he1
    ∃ (he2 : h1.twin < hes.length),
      let h2 := hes[h1.twin]'he2
      h1.twin ≠ e1 ∧ h2.twin = e1 ∧
      h2.vFrom = h1.vTo ∧ h2.vTo = h1.vFrom ∧
      h1.isActive ∧ h2.isActive ∧
      ¬ h1.isPole ∧ ¬ h2.isPole ∧
      f1.heFirst + f1.heCnt ≤ hes.length ∧
      f2.heFirst + f2.heCnt ≤ hes.length ∧
      f1.heFirst ≤ e1 ∧ e1 < f1.heFirst + f1.heCnt ∧
      f2.heFirst ≤ h1.twin ∧ h1.twin < f2.heFirst + f2.heCnt ∧
      (f1.heFirst + f1.heCnt ≤ f2.heFirst ∨ f2.heFirst + f2.heCnt ≤ f1.heFirst)

/-- Signed 1-chain boundary edge multiplicity on directed vertex pair `(a, b)`.
Opposite-oriented non-pole twins `(a -> b)` and `(b -> a)` cancel identically (`+1 + (-1) = 0`). -/
def boundaryEdgeFlux (e : UvHalfEdgeModel) (a b : Nat) : Int :=
  (if e.vFrom == a && e.vTo == b then (1 : Int) else 0) -
  (if e.vFrom == b && e.vTo == a then (1 : Int) else 0)

/-- Point-set union of two coplanar faces lying on a common supporting plane `planePts`. -/
def CoplanarFaceUnion (s1 s2 : Set3) : Set3 :=
  fun p => s1 p ∨ s2 p

end

end LeanQbe.T.Examples.BRep.Ref
