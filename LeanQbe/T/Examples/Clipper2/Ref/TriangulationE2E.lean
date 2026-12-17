/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Clipper2.Ref.Core
public import LeanQbe.T.Examples.Clipper2.Ref.CoreArith
public import LeanQbe.T.Examples.Clipper2.Ref.Triangulation

/-!
  LeanQbe.T.Examples.Clipper2.Ref.TriangulationE2E: Computable end-to-end ear-clipping
  polygon-to-`TriMesh` builder (`buildEarTriMesh` -> `forceLegalLoop`) discharging `hst0`
  with structural recursion only, plus multi-path shared-accumulator 192-bit orientation
  normalization matching `clipper.core.h` (`Area(Paths64)`) and `clipper.triangulation.cpp`
  (`Delaunay::Execute` lines 1244-1265).

  Strictly `[P-Ref]`-clean (`0` theorems/lemmas, `0` `termination_by`, `0` C0/Spec/Proof imports).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Clipper2.Ref

@[expose] public section

/-! ## 1. Polygon Ring Utilities & Ear-Test Predicates -/

/-- Remove element at index `idx` from a list (alias of `listEraseIdx`). -/
def removeIdx {α : Type} (l : List α) (idx : Nat) : List α :=
  listEraseIdx l idx

/-- Exact doubled signed shoelace area of a polygon ring represented as a `List Point64`. -/
def shoelace2List (pts : List Point64) : Int :=
  shoelace2 pts.toArray

/-- Exact doubled signed shoelace area of an indexed vertex ring over `pts`. -/
def shoelace2Ring (pts : Array Point64) (ring : List Nat) : Int :=
  shoelace2List (ring.map fun i => pts[i]!)

/-- Total exact doubled signed area of a list of indexed triangles over `pts`. -/
def trisIdxArea2 (pts : Array Point64) (tris : List (Nat × Nat × Nat)) : Int :=
  tris.foldl (fun acc t => acc + cross2 pts[t.1]! pts[t.2.1]! pts[t.2.2]!) 0

/-- Whether point `q` lies inside or on the closed positively-oriented triangle `(a, b, c)`. -/
def pointInClosedTri (a b c q : Point64) : Bool :=
  decide (cross2 a b q ≥ 0 ∧ cross2 b c q ≥ 0 ∧ cross2 c a q ≥ 0)

/-- Whether front triple `(a, b, c)` of `a :: b :: c :: rest` is a valid positive ear. -/
def isFrontEar (pts : Array Point64) (a b c : Nat) (rest : List Nat) : Bool :=
  decide (cross2 pts[a]! pts[b]! pts[c]! > 0) &&
  rest.all fun v => !pointInClosedTri pts[a]! pts[b]! pts[c]! pts[v]!

/-- Whether index `idx` in active ring `rem` is a valid positively-oriented ear. -/
def isEarAt (pts : Array Point64) (rem : List Nat) (idx : Nat) : Bool :=
  let m := rem.length
  if m < 3 || idx ≥ m then false
  else
    let iPrev := (idx + m - 1) % m
    let iNext := (idx + 1) % m
    let a := pts[rem[iPrev]!]!
    let b := pts[rem[idx]!]!
    let c := pts[rem[iNext]!]!
    if cross2 a b c ≤ 0 then false
    else
      (List.range m).all fun j =>
        j == iPrev || j == idx || j == iNext || !pointInClosedTri a b c pts[rem[j]!]!

/-- Find the first valid ear position in active ring `rem`. -/
def findEarIdx (pts : Array Point64) (rem : List Nat) : Option Nat :=
  (List.range rem.length).find? (isEarAt pts rem)

/-- Strictly convex positively-oriented polygon (every cyclic triple has `cross2 > 0`). -/
def StrictlyConvexPoly (pts : Array Point64) : Prop :=
  3 ≤ pts.size ∧
  ∀ i j k, i < j → j < k → k < pts.size → cross2 pts[i]! pts[j]! pts[k]! > 0

/-! ## 2. Inductive Ear-Attachment `TriMesh` Constructor (`buildEarTriMesh` & `earClipList`) -/

/--
  Active polygon ring node tracking vertex index `v` and outgoing ring edge `outEdge`:
  - `none`: original fixed polygon boundary edge (created on first use with `kind := .ascend`),
  - `some ei`: existing loose internal diagonal created by an earlier ear clip (`triB = none`).
-/
structure EarRingNode where
  v : Nat
  outEdge : Option Nat
  deriving DecidableEq, Inhabited

/-- Inductive state while building a conforming `TriMesh` via ear clipping. -/
structure EarMeshState where
  verts : Array Point64
  edges : Array MeshEdge
  tris : Array MeshTri
  ring : List EarRingNode
  deriving Inhabited

/-- Attach directed edge `(u → v)` to triangle `newT`, allocating or closing `triB`. -/
def attachRingEdge (edges : Array MeshEdge) (u v : Nat) (optE : Option Nat)
    (newKind : EdgeKind) (newT : Nat) : Array MeshEdge × Nat :=
  match optE with
  | none =>
    let ei := edges.size
    (edges.push { vL := u, vR := v, kind := newKind, triA := some newT, triB := none }, ei)
  | some ei =>
    (edges.modify ei (fun ed => { ed with triB := some newT }), ei)

/-- Attach triangle `(a, b, c)` to `m` along optional existing edges `optAB`, `optBC`, `optCA`. -/
def addMeshTri (m : TriMesh) (a b c : Nat) (optAB optBC optCA : Option Nat)
    (kAB kBC kCA : EdgeKind) : TriMesh × Nat × Nat × Nat :=
  let newT := m.tris.size
  let (e1, eAB) := attachRingEdge m.edges a b optAB kAB newT
  let (e2, eBC) := attachRingEdge e1 b c optBC kBC newT
  let (e3, eCA) := attachRingEdge e2 c a optCA kCA newT
  let t : MeshTri := { a := a, b := b, c := c, eAB := eAB, eBC := eBC, eCA := eCA }
  ({ verts := m.verts, edges := e3, tris := m.tris.push t }, eAB, eBC, eCA)

/-- Rotate a ring of length ≥ 4 until its front triple `(n0, n1, n2)` is a valid ear. -/
def rotateToEar (pts : Array Point64) : Nat → List EarRingNode → Option (List EarRingNode)
  | 0, _ => none
  | k + 1, r =>
    match r with
    | n0 :: n1 :: n2 :: rest =>
      if isFrontEar pts n0.v n1.v n2.v (rest.map EarRingNode.v) then some r
      else rotateToEar pts k (n1 :: n2 :: rest ++ [n0])
    | _ => none

/-- Structurally recursive ear-attachment loop constructing a conforming `TriMesh`. -/
def earMeshLoop (fuel : Nat) (st : EarMeshState) : Option TriMesh :=
  match fuel with
  | 0 => none
  | f + 1 =>
    match st.ring with
    | [n0, n1, n2] =>
      if cross2 st.verts[n0.v]! st.verts[n1.v]! st.verts[n2.v]! > 0 then
        let m0 : TriMesh := { verts := st.verts, edges := st.edges, tris := st.tris }
        some (addMeshTri m0 n0.v n1.v n2.v n0.outEdge n1.outEdge n2.outEdge
          .ascend .ascend .ascend).1
      else none
    | _ :: _ :: _ :: _ :: _ =>
      match rotateToEar st.verts st.ring.length st.ring with
      | some (n0 :: n1 :: n2 :: rest) =>
        let m0 : TriMesh := { verts := st.verts, edges := st.edges, tris := st.tris }
        let (m1, _, _, eNP) :=
          addMeshTri m0 n0.v n1.v n2.v n0.outEdge n1.outEdge none .ascend .ascend .loose
        let st' : EarMeshState :=
          { verts := m1.verts, edges := m1.edges, tris := m1.tris,
            ring := { v := n0.v, outEdge := some eNP } :: n2 :: rest }
        earMeshLoop f st'
      | _ => none
    | _ => none

/-- Initial ring state for an arbitrary indexed ring `rem` over `pts`. -/
def initEarMeshRing (pts : Array Point64) (rem : List Nat) : EarMeshState :=
  { verts := pts
    edges := #[]
    tris := #[]
    ring := rem.map (fun i => { v := i, outEdge := none }) }

/-- Initial ring state for polygon `pts` (all edges original fixed boundary edges). -/
def initEarMeshState (pts : Array Point64) : EarMeshState :=
  initEarMeshRing pts (List.range pts.size)

/-- Build a conforming `TriMesh` for an indexed ring `rem` over `pts`. -/
def buildEarTriMeshRing (pts : Array Point64) (rem : List Nat) : Option TriMesh :=
  if rem.length < 3 then none
  else earMeshLoop rem.length (initEarMeshRing pts rem)

/-- Build a conforming `TriMesh` for polygon `pts` via computable ear clipping. -/
def buildEarTriMesh (pts : Array Point64) : Option TriMesh :=
  buildEarTriMeshRing pts (List.range pts.size)

/-- Structurally recursive ear-clipping returning emitted vertex-index triples `(a, b, c)`. -/
def earClipLoop (pts : Array Point64) (rem : List Nat) (fuel : Nat) :
    Option (List (Nat × Nat × Nat)) :=
  (earMeshLoop fuel (initEarMeshRing pts rem)).map fun m =>
    m.tris.toList.map fun t => (t.a, t.b, t.c)

/-- Full ear-clipping triangulation of an indexed ring `rem` over `pts`. -/
def earClipList (pts : Array Point64) (rem : List Nat) : Option (List (Nat × Nat × Nat)) :=
  earClipLoop pts rem rem.length

/-- Full computable pipeline: ear-clipping mesh construction followed by `forceLegalLoop`. -/
def triangulateEarAndForceLegal (pts : Array Point64) : Option (TriMesh × List Nat) :=
  match buildEarTriMesh pts with
  | none => none
  | some m0 => some (forceLegalLoop m0 (allLooseEdges m0))

/-! ## 3. Multi-Path Shared-Accumulator 192-Bit `Triangulate(Paths64)` Orientation Normalization -/

/--
  Accumulate one `Array PointI64`'s `path[0]`-shifted 2× signed area into a shared 192-bit
  accumulator (`detail::AccumulatePathArea2_192`, `clipper.core.h:1068-1082`).
-/
def triAccumPathArea2_192 (acc : Int192Acc) (path : Array PointI64) : Int192Acc :=
  let n := path.size
  if n < 3 then acc
  else
    let ox := path[0]!.x
    let oy := path[0]!.y
    (List.range (n - 2)).foldl (fun a k =>
      let i := k + 1
      let px := path[i]!.x - ox
      let py := path[i]!.y - oy
      let cx := path[i + 1]!.x - ox
      let cy := path[i + 1]!.y - oy
      let p1 := multiplyInt64Portable px cy
      let p2 := multiplyInt64Portable py cx
      let a1 := addInt128To192 a p1.lo p1.hi
      let np2 := negInt128PartsBitwise p2
      addInt128To192 a1 np2.lo np2.hi) acc

/-- Shared-accumulator 192-bit doubled signed area across all paths (`Area(Paths64)`). -/
def pathsArea2I64_192Acc (paths : List (Array PointI64)) : Int192Acc :=
  paths.foldl triAccumPathArea2_192 {}

/-- Signed integer value of `pathsArea2I64_192Acc`. -/
def pathsArea2I64_192 (paths : List (Array PointI64)) : Int :=
  (pathsArea2I64_192Acc paths).toInt

/-- Total vertex count across a list of paths. -/
def pathsTotalVerts (paths : List (Array PointI64)) : Nat :=
  paths.foldl (fun acc p => acc + p.size) 0

/--
  Multi-path orientation normalization (`Delaunay::Execute`, `clipper.triangulation.cpp:1244-1265`):
  reverses every path iff `area192 < 0`.
-/
def triangulateOrientNormPaths (paths : List (Array PointI64)) (area192 : Int) :
    List (Array PointI64) :=
  if area192 < 0 then paths.map Array.reverse else paths

/-- End-to-end 192-bit multi-path orientation normalization. -/
def triangulateOrientNorm192 (paths : List (Array PointI64)) : List (Array PointI64) :=
  triangulateOrientNormPaths paths (pathsArea2I64_192 paths)

end

end LeanQbe.T.Examples.Clipper2.Ref
