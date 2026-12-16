/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Flint.Ref.Real
public import LeanQbe.T.Examples.BRep.Ref.Set3
public import LeanQbe.T.Examples.BRep.Ref.Bsp3D
public import LeanQbe.T.Examples.BRep.Ref.SuperpowersSet3

/-!
# Pure Mathematical Reference Model for Phase 6 Wave P6-4 Exact Polyhedral Minkowski & Chamfer
  Producer (`BRep/Ref/MinkowskiProd.lean`)

Zero-Mathlib, `[P-Ref]`-pure mathematical definitions (`0` theorems/lemmas, `0` C0/Spec/Proof
imports, `100%` `@[expose]`, all `CReal`/`Rat` value defs marked `noncomputable def`) for
`NativeBRepMinkowskiProd`:
1. Exact integer-scaled bounds (`|a,b,c,x,y,z,r| <= 2^18`, `|d| <= 2^38`, `n_planes <= 2^26 - 1`),
   `MinkBoxModel`, and `MinkShellParamsModel`.
2. Exact zero-`sqrt` support norms for `L∞` cube `[-r, r]³` (`|a| + |b| + |c|`) and `L1`
   octahedron `{|x|+|y|+|z| <= r}` (`max(|a|, |b|, |c|)`), single-plane erode/dilate offsetting,
   and open-face masked plane arrays (`open_mask`).
3. Exact integer edge-chamfer (`s1*p1 + s2*p2 + (0,0,0,setback)`) and corner-chamfer
   (`p1 + p2 + p3 + (0,0,0,setback)`) bevel plane generators.
4. Direct right-linear convex half-space intersection `BspTree` / flat `Bsp3DNodeModel[]` builders
   (`minkpHspaceTree`, `minkpBuildHspaceNodes`) and linear-space `O(k)` polyhedral shelling DAG
   builder (`minkpBuildShellNodes`) structurally matching `bspDiff A (A ⊖_mask B_r)`.
5. Exact `CReal³` (`Set3`) denotations for half-space polyhedra (`HspaceClosedSet3`,
   `HspaceOpenSet3`), `L∞`/`L1` Minkowski erosion & dilation (`MinkErodeLinfSet3`,
   `MinkDilateLinfSet3`, `MinkErodeL1Set3`, `MinkDilateL1Set3`), and cavity separation witnesses.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.BRep.Ref

open LeanQbe.T.Examples.Flint.Ref

@[expose] public section

/-! ## 1. Overflow-Safe Bounds & Core Models -/

/-- Maximum half-space plane count (`2^26 - 1`, ensuring `2*k + 2 < bsp3dMaxCount`). -/
def minkpMaxPlanes : Nat := 0x03FFFFFF

/-- Exact symmetric coordinate, normal, & radius bound `2^18 = 262,144`. -/
def minkpCoordBound : Int := bsp3dCoordBound

/-- Exact symmetric plane offset bound `2^38 = 274,877,906,944`. -/
def minkpPlaneDBound : Int := bsp3dPlaneDBound

/-- Valid positive integer radius/thickness bound `1 ≤ r ≤ 2^18`. -/
def minkpValidRadius (r : Int) : Prop :=
  1 ≤ r ∧ r ≤ minkpCoordBound

/-- Valid positive integer edge-chamfer normal weight `1 ≤ s ≤ 2^18`. -/
def minkpValidWeight (s : Int) : Prop :=
  1 ≤ s ∧ s ≤ minkpCoordBound

/-- Valid positive integer chamfer setback `1 ≤ c ≤ 2^38`. -/
def minkpValidSetback (c : Int) : Prop :=
  1 ≤ c ∧ c ≤ minkpPlaneDBound

/-- Exact integer axis-aligned box `[x0, x1] × [y0, y1] × [z0, z1]` (48-byte `BrepMinkBox`). -/
structure MinkBoxModel where
  x0 : Int
  x1 : Int
  y0 : Int
  y1 : Int
  z0 : Int
  z1 : Int
  deriving DecidableEq, Repr, Inhabited

/-- Well-formed non-degenerate bounded axis-aligned box (`|coord| ≤ 2^18`, `lo < hi`). -/
def MinkBoxModel.Wf (b : MinkBoxModel) : Prop :=
  -minkpCoordBound ≤ b.x0 ∧ b.x0 ≤ minkpCoordBound ∧
  -minkpCoordBound ≤ b.x1 ∧ b.x1 ≤ minkpCoordBound ∧
  -minkpCoordBound ≤ b.y0 ∧ b.y0 ≤ minkpCoordBound ∧
  -minkpCoordBound ≤ b.y1 ∧ b.y1 ≤ minkpCoordBound ∧
  -minkpCoordBound ≤ b.z0 ∧ b.z0 ≤ minkpCoordBound ∧
  -minkpCoordBound ≤ b.z1 ∧ b.z1 ≤ minkpCoordBound ∧
  b.x0 < b.x1 ∧ b.y0 < b.y1 ∧ b.z0 < b.z1

/-- Exact `L∞` dilated integer box `[x0 - r, x1 + r] × [y0 - r, y1 + r] × [z0 - r, z1 + r]`. -/
def MinkBoxModel.dilated (b : MinkBoxModel) (r : Int) : MinkBoxModel :=
  { x0 := b.x0 - r, x1 := b.x1 + r
    y0 := b.y0 - r, y1 := b.y1 + r
    z0 := b.z0 - r, z1 := b.z1 + r }

/-- Valid rectilinear box dilation preconditions: `b.Wf`, `1 ≤ r ≤ 2^18`, and `(b.dilated r).Wf`. -/
def MinkBoxModel.DilateOk (b : MinkBoxModel) (r : Int) : Prop :=
  b.Wf ∧ minkpValidRadius r ∧ (b.dilated r).Wf

/-- Embed a `MinkBoxModel` as an exact rational `Box3Rat`. -/
noncomputable def MinkBoxModel.toBox3Rat (b : MinkBoxModel) : Box3Rat :=
  { xmin := (b.x0 : Rat), xmax := (b.x1 : Rat)
    ymin := (b.y0 : Rat), ymax := (b.y1 : Rat)
    zmin := (b.z0 : Rat), zmax := (b.z1 : Rat) }

/-- Canonical 6 outward half-space planes of an axis-aligned box `[x0, x1] × [y0, y1] × [z0, z1]`
(`a*x + b*y + c*z + d ≤ 0` is INSIDE). -/
def MinkBoxModel.planes (b : MinkBoxModel) : List Plane3D :=
  [ ⟨-1,  0,  0,  b.x0⟩
  , ⟨ 1,  0,  0, -b.x1⟩
  , ⟨ 0, -1,  0,  b.y0⟩
  , ⟨ 0,  1,  0, -b.y1⟩
  , ⟨ 0,  0, -1,  b.z0⟩
  , ⟨ 0,  0,  1, -b.z1⟩ ]

/-- Model of 32-byte LP64 `BrepMinkShellParams` (`4 × 64-bit` words). -/
structure MinkShellParamsModel where
  radius     : Int
  metricKind : Nat
  openMask   : Nat
  strict     : Nat
  deriving DecidableEq, Repr, Inhabited

/-- Well-formedness of `MinkShellParamsModel`. -/
def MinkShellParamsModel.Wf (p : MinkShellParamsModel) : Prop :=
  minkpValidRadius p.radius ∧ p.metricKind ≤ 1 ∧ p.openMask < 2 ^ 64 ∧ p.strict ≤ 1

/-! ## 2. Exact `L∞` / `L1` Support Functions, Plane Offsetting, & Chamfer Bevels -/

/-- Exact integer absolute value `|x|`. -/
def minkpIntAbs (x : Int) : Int :=
  if x < 0 then -x else x

/-- Exact integer support norm of outward plane normal `(a, b, c)`:
* `metricKind = 0` (`L∞` cube `[-r, r]³`): `|a| + |b| + |c|`
* `metricKind = 1` (`L1` octahedron `{|x|+|y|+|z| ≤ r}`): `max(|a|, |b|, |c|)` -/
def minkpSupportNorm (pl : Plane3D) (metricKind : Nat) : Int :=
  let aa := minkpIntAbs pl.a
  let ab := minkpIntAbs pl.b
  let ac := minkpIntAbs pl.c
  if metricKind == 0 then
    aa + ab + ac
  else
    let m := if ab > aa then ab else aa
    if ac > m then ac else m

/-- Whether plane index `i` is marked as an open (un-eroded) face in `openMask` (`i < 64`). -/
def minkpIsOpenFace (openMask i : Nat) : Bool :=
  decide (i < 64) && openMask.testBit i

/-- Exact single-plane Minkowski offset (`dir = 0`: ERODE inward `d + r*h`;
`dir = 1`: DILATE outward `d - r*h`). -/
def minkpOffsetPlane (pl : Plane3D) (r : Int) (metricKind dir : Nat) : Plane3D :=
  let shift := r * minkpSupportNorm pl metricKind
  let d' := if dir == 0 then pl.d + shift else pl.d - shift
  ⟨pl.a, pl.b, pl.c, d'⟩

/-- Validity predicate for single-plane Minkowski offset (`brep_minkp_offset_plane_linf`). -/
def minkpOffsetPlaneOk (pl : Plane3D) (r : Int) (metricKind dir : Nat) : Prop :=
  pl.Bounded ∧ minkpValidRadius r ∧ metricKind ≤ 1 ∧ dir ≤ 1 ∧
  (minkpOffsetPlane pl r metricKind dir).Bounded

/-- Face-masked plane offset: leaves open faces (`minkpIsOpenFace openMask i`) unchanged and
offsets closed faces by `(r, metricKind, dir)`. -/
def minkpMaskedPlane (pl : Plane3D) (r : Int) (metricKind dir openMask i : Nat) : Plane3D :=
  if minkpIsOpenFace openMask i then pl else minkpOffsetPlane pl r metricKind dir

/-- Map `minkpMaskedPlane` over a plane array with positional indices `0 .. planes.length - 1`. -/
def minkpMaskedPlanes (planes : List Plane3D) (r : Int) (metricKind dir openMask : Nat) :
    List Plane3D :=
  (List.range planes.length).map fun i =>
    minkpMaskedPlane (planes.getD i default) r metricKind dir openMask i

/-- Full array validity predicate certified by `brep_minkp_check_offset_planes`. -/
def minkpOffsetPlanesOk (planes : List Plane3D) (r : Int) (metricKind dir openMask : Nat) : Prop :=
  0 < planes.length ∧ planes.length ≤ minkpMaxPlanes ∧
  minkpValidRadius r ∧ metricKind ≤ 1 ∧ dir ≤ 1 ∧
  ∀ (i : Nat) (hi : i < planes.length),
    (planes[i]'hi).Bounded ∧
    (minkpMaskedPlane (planes[i]'hi) r metricKind dir openMask i).Bounded

/-- Exact integer edge-chamfer bevel plane `s1*p1 + s2*p2 + (0,0,0,setback)`. -/
def minkpEdgeChamferPlane (p1 p2 : Plane3D) (s1 s2 setback : Int) : Plane3D :=
  ⟨ s1 * p1.a + s2 * p2.a
  , s1 * p1.b + s2 * p2.b
  , s1 * p1.c + s2 * p2.c
  , s1 * p1.d + s2 * p2.d + setback ⟩

/-- Validity predicate for `brep_minkp_make_edge_chamfer_plane`. -/
def minkpEdgeChamferOk (p1 p2 : Plane3D) (s1 s2 setback : Int) : Prop :=
  p1.Bounded ∧ p2.Bounded ∧
  minkpValidWeight s1 ∧ minkpValidWeight s2 ∧ minkpValidSetback setback ∧
  (minkpEdgeChamferPlane p1 p2 s1 s2 setback).Bounded

/-- Exact integer corner-chamfer clip plane `p1 + p2 + p3 + (0,0,0,setback)`. -/
def minkpCornerChamferPlane (p1 p2 p3 : Plane3D) (setback : Int) : Plane3D :=
  ⟨ p1.a + p2.a + p3.a
  , p1.b + p2.b + p3.b
  , p1.c + p2.c + p3.c
  , p1.d + p2.d + p3.d + setback ⟩

/-- Validity predicate for `brep_minkp_make_corner_chamfer_plane`. -/
def minkpCornerChamferOk (p1 p2 p3 : Plane3D) (setback : Int) : Prop :=
  p1.Bounded ∧ p2.Bounded ∧ p3.Bounded ∧
  minkpValidSetback setback ∧
  (minkpCornerChamferPlane p1 p2 p3 setback).Bounded

/-! ## 3. Algebraic & Flat `Bsp3D` Builders (Half-Space Chain & Linear-Space Shelling) -/

/-- Canonical `IN` leaf `Bsp3DNodeModel`. -/
def minkpLeafIn : Bsp3DNodeModel :=
  { a := 0, b := 0, c := 0, d := 0, isLeaf := 1, solid := 1, childNeg := 0, childPos := 0 }

/-- Canonical `OUT` leaf `Bsp3DNodeModel`. -/
def minkpLeafOut : Bsp3DNodeModel :=
  { a := 0, b := 0, c := 0, d := 0, isLeaf := 1, solid := 0, childNeg := 0, childPos := 0 }

/-- Construct an internal `Bsp3DNodeModel` from plane `pl` and child indices `(cn, cp)`. -/
def minkpInternalNode (pl : Plane3D) (cn cp : Nat) : Bsp3DNodeModel :=
  { a := pl.a, b := pl.b, c := pl.c, d := pl.d
    isLeaf := 0, solid := 0, childNeg := cn, childPos := cp }

/-- Right-linear algebraic `BspTree` intersecting a finite list of half-spaces `pl(p) ≤ 0`. -/
def minkpHspaceTree : List Plane3D → BspTree
  | [] => .leaf true
  | pl :: rest => .node pl (minkpHspaceTree rest) (.leaf false)

/-- Flat `n + 2`-node topological-DAG `Bsp3D` half-space chain (`brep_minkp_build_hspace_bsp`).
Internal node `i` (`0 ≤ i < n`) has `childNeg = i + 1`, `childPos = n + 1` (`OUT`);
node `n` is `IN`; node `n + 1` is `OUT`. -/
def minkpBuildHspaceNodes (planes : List Plane3D) : List Bsp3DNodeModel :=
  let n := planes.length
  let internals := (List.range n).map fun i =>
    minkpInternalNode (planes.getD i default) (i + 1) (n + 1)
  internals ++ [minkpLeafIn, minkpLeafOut]

/-- Flat `(2*n + 2)`-node topological-DAG `Bsp3D` exact shelling producer
(`brep_minkp_produce_shell_bsp`):
* Nodes `0 .. n-1`: outer solid `A` planes (`childNeg = i + 1`, `childPos = 2*n` = `OUT`).
* Nodes `n .. 2*n-1`: eroded cavity `A ⊖_mask B_r` planes (`childNeg = n + j + 1`,
  `childPos = 2*n + 1` = `IN`).
* Node `2*n`: `OUT` leaf; Node `2*n + 1`: `IN` leaf.
Structurally decodes identically to `bspDiff (minkpHspaceTree planes) (minkpHspaceTree eroded)`. -/
def minkpBuildShellNodes (planes : List Plane3D) (r : Int) (metricKind openMask : Nat) :
    List Bsp3DNodeModel :=
  let n := planes.length
  let outer := (List.range n).map fun i =>
    minkpInternalNode (planes.getD i default) (i + 1) (2 * n)
  let inner := (List.range n).map fun j =>
    let pl := minkpMaskedPlane (planes.getD j default) r metricKind 0 openMask j
    minkpInternalNode pl (n + j + 1) (2 * n + 1)
  outer ++ inner ++ [minkpLeafOut, minkpLeafIn]

/-! ## 4. Exact `CReal³` `Set3` Semantics & Cavity Separation Predicates -/

/-- Closed convex half-space intersection `⋂_{pl ∈ planes} {p ∈ ℝ³ | evalPlaneReal p pl ≤ 0}`. -/
def HspaceClosedSet3 (planes : List Plane3D) : Set3 :=
  fun p => ∀ pl ∈ planes, evalPlaneReal p pl ≤ (0 : CReal)

/-- Open convex half-space intersection `⋂_{pl ∈ planes} {p ∈ ℝ³ | evalPlaneReal p pl < 0}`. -/
def HspaceOpenSet3 (planes : List Plane3D) : Set3 :=
  fun p => ∀ pl ∈ planes, evalPlaneReal p pl < (0 : CReal)

/-- Exact closed `L∞` cube ball `[-r, r]³` in `CReal³`. -/
def InLinfBall3 (r : CReal) (v : Pt3Real) : Prop :=
  (-r ≤ v.1 ∧ v.1 ≤ r) ∧ (-r ≤ v.2.1 ∧ v.2.1 ≤ r) ∧ (-r ≤ v.2.2 ∧ v.2.2 ≤ r)

/-- Exact closed `L1` octahedron ball `{v ∈ ℝ³ | |v.x| + |v.y| + |v.z| ≤ r}` written cleanly
as the 8 exact linear facet inequalities `±v.x ± v.y ± v.z ≤ r`. -/
def InL1Ball3 (r : CReal) (v : Pt3Real) : Prop :=
  ∀ sx sy sz : Int, (sx = 1 ∨ sx = -1) → (sy = 1 ∨ sy = -1) → (sz = 1 ∨ sz = -1) →
    CReal.ofRat (sx : Rat) * v.1 + CReal.ofRat (sy : Rat) * v.2.1 +
    CReal.ofRat (sz : Rat) * v.2.2 ≤ r

/-- Exact `L∞` Minkowski erosion `S ⊖ [-r, r]³ = {p | ∀ v ∈ [-r, r]³, p + v ∈ S}`. -/
def MinkErodeLinfSet3 (S : Set3) (r : CReal) : Set3 :=
  fun p => ∀ v : Pt3Real, InLinfBall3 r v → S (pt3Add p v)

/-- Exact `L∞` Minkowski dilation `S ⊕ [-r, r]³ = {p | ∃ q ∈ S, p - q ∈ [-r, r]³}`. -/
def MinkDilateLinfSet3 (S : Set3) (r : CReal) : Set3 :=
  fun p => ∃ q : Pt3Real, S q ∧ InLinfBall3 r (pt3Sub p q)

/-- Exact `L1` Minkowski erosion `S ⊖ B_r¹ = {p | ∀ v ∈ B_r¹, p + v ∈ S}`. -/
def MinkErodeL1Set3 (S : Set3) (r : CReal) : Set3 :=
  fun p => ∀ v : Pt3Real, InL1Ball3 r v → S (pt3Add p v)

/-- Exact `L1` Minkowski dilation `S ⊕ B_r¹ = {p | ∃ q ∈ S, p - q ∈ B_r¹}`. -/
def MinkDilateL1Set3 (S : Set3) (r : CReal) : Set3 :=
  fun p => ∃ q : Pt3Real, S q ∧ InL1Ball3 r (pt3Sub p q)

/-- Unified `metricKind`-dispatched Minkowski erosion (`0 = L∞`, `1 = L1`). -/
def MinkpErodeSet3 (S : Set3) (r : CReal) (metricKind : Nat) : Set3 :=
  if metricKind = 0 then MinkErodeLinfSet3 S r else MinkErodeL1Set3 S r

/-- Unified `metricKind`-dispatched Minkowski dilation (`0 = L∞`, `1 = L1`). -/
def MinkpDilateSet3 (S : Set3) (r : CReal) (metricKind : Nat) : Set3 :=
  if metricKind = 0 then MinkDilateLinfSet3 S r else MinkDilateL1Set3 S r

/-- Half-space bounds + strict interior Slater non-emptiness witness predicate
certified by `brep_minkp_check_hspace_bounds`. -/
def MinkpHspaceBoundsOk (planes : List Plane3D) (wit : Pt3Int) : Prop :=
  0 < planes.length ∧ planes.length ≤ minkpMaxPlanes ∧ wit.Bounded ∧
  ∀ (i : Nat) (hi : i < planes.length),
    (planes[i]'hi).Bounded ∧ evalPlaneInt wit (planes[i]'hi) < 0

/-- Single-point eroded cavity membership / strict witness predicate certified by
`brep_minkp_check_pt_in_eroded`. -/
def MinkpPtInEroded (planes : List Plane3D) (v : Pt3Int) (p : MinkShellParamsModel) : Prop :=
  minkpOffsetPlanesOk planes p.radius p.metricKind 0 p.openMask ∧
  p.Wf ∧ v.Bounded ∧
  ∀ (i : Nat) (hi : i < planes.length),
    let pl := minkpMaskedPlane (planes[i]'hi) p.radius p.metricKind 0 p.openMask i
    if p.strict = 1 then evalPlaneInt v pl < 0 else evalPlaneInt v pl ≤ 0

/-- Batch cavity vertex separation / witness predicate certified by
`brep_minkp_check_shell_cavity_sep`. -/
def MinkpShellCavitySepOk (planes : List Plane3D) (verts : List Bsp3DVertModel)
    (p : MinkShellParamsModel) : Prop :=
  0 < verts.length ∧ verts.length ≤ minkpMaxPlanes ∧
  minkpOffsetPlanesOk planes p.radius p.metricKind 0 p.openMask ∧ p.Wf ∧
  ∀ (j : Nat) (hj : j < verts.length), MinkpPtInEroded planes (verts[j]'hj).pt p

end

end LeanQbe.T.Examples.BRep.Ref
