/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Clipper2.Ref.Core
public import LeanQbe.T.Examples.Clipper2.Ref.CoreArith

/-!
  LeanQbe.T.Examples.Clipper2.Ref.Triangulation: Faithful Lean 4 reference model of the full
  Constrained Delaunay Triangulation in `CPP/Clipper2Lib/src/clipper.triangulation.cpp`:
  1. Exact segment intersection (`triSegsIntersect`), `pointStrictlyOnSegment`, `fixupPairTriggers`
  2. Exact vertical edge ordering (`edgeYAtX`, `compareEdgeYAtX`) & visibility wedge scan
  3. Pinch-vertex guard (`SolidSector`, `rayInSolidSector`, `cornerInSingleSolidSector`)
  4. Horizontal overlap & `allVertices` scanline T-junction guard (`horizontalBetweenAllVerts`)
  5. `addPathClean` (collinear/180° spike stripping, `#1075` single-push `locMin`, `#1089` full
     state rollback, thin-triangle preservation via `CrossProductSign == 0`)
  6. `removeIntersection256` & bounded `fixupEdgeIntersectsLoop`
  7. Exact `inCircleDet`, `liftVol6`, `absLiftVol6`, `TriMesh`, full worklist `forceLegalLoop`,
     and polygon sweep/ear-clipping model (`SweepState` / `SweepStep`)
  8. Adaptive IEEE-754 binary64 + `BigInt256` predicates (`inCircleSignAdaptive`,
     `compareEdgeYAtXAdaptive`)
  9. Top-level range guards (`executeRangeGuard64`, `triangulateDRangeGuard`)

  Strictly `[P-Ref]`-clean (`0` theorems/lemmas, `0` C0/Spec/Proof imports).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Clipper2.Ref

@[expose] public section

/-! ## 1. Core Enums & Exact Segment Intersection (`SegsIntersect` / `PointStrictlyOnSegment`) -/

inductive TriangulateResult where
  | success
  | fail
  | no_polygons
  | paths_intersect
  deriving DecidableEq, Inhabited

inductive EdgeKind where
  | loose
  | ascend
  | descend
  deriving DecidableEq, Inhabited

inductive IntersectKind where
  | none
  | collinear
  | intersect
  deriving DecidableEq, Inhabited

/-- Whether two segments share any 2D endpoint (matching `Point64::operator==`, ignoring `z`). -/
def sharesEndpoint2D (s1a s1b s2a s2b : Point64) : Bool :=
  s1a.eq2D s2a || s1a.eq2D s2b || s1b.eq2D s2a || s1b.eq2D s2b

/-- Exact dot product `(p2 - p1) · (p3 - p2)` in `Int`. -/
def dot2 (p1 p2 p3 : Point64) : Int :=
  (p2.x - p1.x) * (p3.x - p2.x) + (p2.y - p1.y) * (p3.y - p2.y)

/--
  Exact `SegsIntersect` matching `clipper.triangulation.cpp:469-488`:
  - Returns `.none` if any of the 4 endpoint pairs share 2D `(x, y)` coordinates,
  - Detects collinearity, non-intersection, and both proper crossings and T-junctions.
-/
def triSegsIntersect (s1a s1b s2a s2b : Point64) : IntersectKind :=
  if sharesEndpoint2D s1a s1b s2a s2b then
    .none
  else
    let c1 := crossProductSign64 s1a s1b s2a
    let c2 := crossProductSign64 s1a s1b s2b
    if c1 == 0 && c2 == 0 then .collinear
    else if c1 * c2 > 0 then .none
    else
      let c3 := crossProductSign64 s2a s2b s1a
      let c4 := crossProductSign64 s2a s2b s1b
      if c3 == 0 && c4 == 0 then .collinear
      else if c3 * c4 > 0 then .none
      else .intersect

/-- Exact `PointStrictlyOnSegment` matching `clipper.triangulation.cpp:744-750`. -/
def pointStrictlyOnSegment (pt a b : Point64) : Bool :=
  if pt.eq2D a || pt.eq2D b then false
  else
    pt.x ≥ min a.x b.x && pt.x ≤ max a.x b.x &&
    pt.y ≥ min a.y b.y && pt.y ≤ max a.y b.y &&
    crossProductSign64 a b pt == 0

/--
  Combined crossing & collinear-overlap trigger in `FixupEdgeIntersects`
  (`clipper.triangulation.cpp:770-786`), catching both non-parallel intersections
  AND shared-endpoint collinear T-junctions/overlaps.
-/
def fixupPairTriggers (s1a s1b s2a s2b : Point64) : Bool :=
  triSegsIntersect s1a s1b s2a s2b == .intersect ||
  pointStrictlyOnSegment s1a s2a s2b ||
  pointStrictlyOnSegment s1b s2a s2b ||
  pointStrictlyOnSegment s2a s1a s1b ||
  pointStrictlyOnSegment s2b s1a s1b

/-! ## 2. `TriEdge`, Exact Minimum Vertical Y, & Visibility Wedge -/

/-- Edge representation in Clipper2's Delaunay triangulation (`vL.x ≤ vR.x`, `vT.y ≤ vB.y`). -/
structure TriEdge where
  vL : Point64
  vR : Point64
  vB : Point64
  vT : Point64
  deriving Inhabited

/-- Fixed-width `Int64` edge representation for Track B arithmetic verification. -/
structure TriEdgeI64 where
  vL : PointI64
  vR : PointI64
  vB : PointI64
  vT : PointI64
  deriving Inhabited

def TriEdgeI64.toTriEdge (e : TriEdgeI64) : TriEdge :=
  { vL := e.vL.toPoint64, vR := e.vR.toPoint64
    vB := e.vB.toPoint64, vT := e.vT.toPoint64 }

/-- Canonical endpoint ordering invariant for `TriEdge`. -/
def TriEdge.canonical (e : TriEdge) : Prop :=
  e.vL.x ≤ e.vR.x ∧ e.vT.y ≤ e.vB.y ∧
  ((e.vL.eq2D e.vB = true ∧ e.vR.eq2D e.vT = true) ∨
   (e.vL.eq2D e.vT = true ∧ e.vR.eq2D e.vB = true))

/-- Exact rational y-coordinate of edge `e` at vertical line `x` (for `vL.x ≤ x ≤ vR.x`). -/
def edgeYAtX (e : TriEdge) (x yAbove : Int) : Rat :=
  let dx := e.vR.x - e.vL.x
  if dx == 0 then
    ((if e.vT.y ≥ yAbove then e.vT.y else yAbove : Int) : Rat)
  else
    (e.vL.y : Rat) + (((e.vR.y - e.vL.y) * (x - e.vL.x) : Int) : Rat) / (dx : Rat)

/-- Exact integer comparison of `edgeYAtX e1 x yAbove` vs `edgeYAtX e2 x yAbove`. -/
def compareEdgeYAtX (e1 e2 : TriEdge) (x yAbove : Int) : Int :=
  let evalNumDen (e : TriEdge) : (Int × Int) :=
    let dx := e.vR.x - e.vL.x
    if dx == 0 then
      let y := if e.vT.y ≥ yAbove then e.vT.y else yAbove
      (y - yAbove, 1)
    else
      ((e.vL.y - yAbove) * dx + (e.vR.y - e.vL.y) * (x - e.vL.x), dx)
  let (n1, d1) := evalNumDen e1
  let (n2, d2) := evalNumDen e2
  triSign (n1 * d2 - n2 * d1)

/-- Whether active edge `e` is eligible as `eBelow` in `CreateInnerLocMinLooseEdge` (Step 1). -/
def isCandidateEdgeBelow (vAbove : Point64) (e : TriEdge) : Bool :=
  let xA := vAbove.x
  let yA := vAbove.y
  let isHorz := e.vB.y == e.vT.y
  e.vL.x ≤ xA && e.vR.x ≥ xA &&
  e.vB.y ≥ yA && (!isHorz || e.vB.y > yA) &&
  !(e.vB.eq2D vAbove) && !(e.vT.eq2D vAbove) &&
  ((e.vL.x == e.vR.x && e.vT.y ≥ yA) ||
   (e.vL.x != e.vR.x && !(crossProductSign64 e.vL vAbove e.vR < 0)))

/-- Step 1 of `CreateInnerLocMinLooseEdge`: select active edge with minimal `edgeYAtX`. -/
def selectEdgeBelow (vAbove : Point64) (activeEdges : List TriEdge) : Option TriEdge :=
  activeEdges.foldl (fun best e =>
    if isCandidateEdgeBelow vAbove e then
      match best with
      | none => some e
      | some eb =>
        if compareEdgeYAtX e eb vAbove.x vAbove.y < 0 then some e else some eb
    else best) none

/-- Step 2 of `CreateInnerLocMinLooseEdge`: initial target vertex on `eBelow`. -/
def initWedgeTarget (vAbove : Point64) (eBelow : TriEdge) : Point64 :=
  let xA := vAbove.x
  let yA := vAbove.y
  if eBelow.vL.x == xA && eBelow.vL.y ≥ yA then eBelow.vL
  else if eBelow.vR.x == xA && eBelow.vR.y ≥ yA then eBelow.vR
  else if eBelow.vT.y ≤ yA then eBelow.vB
  else if eBelow.vB.y == eBelow.vT.y then
    if (eBelow.vL.x - xA).natAbs ≤ (eBelow.vR.x - xA).natAbs then eBelow.vL else eBelow.vR
  else eBelow.vT

/--
  Closed visibility wedge predicate `inClosedWedge vAbove eBelow vBest u`:
  `u` has `u.y ≥ vAbove.y`, lies above or on `eBelow`, is on the same horizontal side
  of `vAbove.x` as `vBest`, and lies inside (or on the ray `(vAbove, vBest)`) of the
  angular wedge from the downward vertical ray `(vAbove -> (vAbove.x, +∞))` to `vBest`.
-/
def inClosedWedge (vAbove : Point64) (eBelow : TriEdge) (vBest u : Point64) : Bool :=
  if u.y < vAbove.y then false
  else if eBelow.vL.x != eBelow.vR.x && crossProductSign64 eBelow.vL u eBelow.vR < 0 then false
  else if vBest.x == vAbove.x then
    u.x == vAbove.x && u.y ≤ vBest.y
  else if vBest.x < vAbove.x then
    u.x ≤ vAbove.x &&
    let cps := crossProductSign64 vAbove vBest u
    cps < 0 || (cps == 0 && distSqrInt vAbove u ≤ distSqrInt vAbove vBest)
  else
    u.x ≥ vAbove.x &&
    let cps := crossProductSign64 vAbove vBest u
    cps > 0 || (cps == 0 && distSqrInt vAbove u ≤ distSqrInt vAbove vBest)

/-- Single candidate update step of `CreateInnerLocMinLooseEdge`'s visibility wedge scan. -/
def wedgeConsider (vAbove : Point64) (eBelow : TriEdge) (vBest u : Point64) : Point64 :=
  if u.eq2D vAbove || u.eq2D vBest then vBest
  else if u.y < vAbove.y then vBest
  else if eBelow.vL.x != eBelow.vR.x && crossProductSign64 eBelow.vL u eBelow.vR < 0 then vBest
  else if vBest.x == vAbove.x then
    if u.x == vAbove.x && u.y < vBest.y then u else vBest
  else if vBest.x < vAbove.x then
    if u.x > vAbove.x then vBest
    else
      let cps := crossProductSign64 vAbove vBest u
      if cps < 0 || (cps == 0 && distSqrInt vAbove u < distSqrInt vAbove vBest) then u else vBest
  else
    if u.x < vAbove.x then vBest
    else
      let cps := crossProductSign64 vAbove vBest u
      if cps > 0 || (cps == 0 && distSqrInt vAbove u < distSqrInt vAbove vBest) then u else vBest

/-- Full visibility wedge scan over a list of active candidate vertices. -/
def wedgeScan (vAbove : Point64) (eBelow : TriEdge) (vBestInit : Point64)
    (candidates : List Point64) : Point64 :=
  candidates.foldl (wedgeConsider vAbove eBelow) vBestInit

/-- Collect all endpoints (`vB`, `vT`) of active edges. -/
def activeEdgeVerts (activeEdges : List TriEdge) : List Point64 :=
  activeEdges.flatMap fun e => [e.vB, e.vT]

/-- Full Steps 1–3 of `CreateInnerLocMinLooseEdge` (`clipper.triangulation.cpp:915-1009`). -/
def createInnerLocMinTarget (vAbove : Point64) (activeEdges : List TriEdge) : Option Point64 :=
  match selectEdgeBelow vAbove activeEdges with
  | none => none
  | some eBelow =>
    let vInit := initWedgeTarget vAbove eBelow
    some (wedgeScan vAbove eBelow vInit (activeEdgeVerts activeEdges))

/-! ## 3. Pinch-Vertex Solid-Sector Guard (`SolidSector`, `cornerInSingleSolidSector`) -/

/-- Solid interior sector at a polygon vertex (`clipper.triangulation.cpp:29-32`). -/
structure SolidSector where
  prevPt : Point64
  nextPt : Point64
  deriving Inhabited

/-- Exact positive-ray coincidence `(u - pivot) = λ * (ref - pivot)` for some `λ > 0`. -/
def sameRay64 (pivot ref u : Point64) : Bool :=
  crossProductSign64 pivot ref u == 0 && dot2 ref pivot u < 0

/-- Exact interior of solid sector `sec` at `pivot` (excluding boundary rays). -/
def rayStrictlyInSolidSector (pivot : Point64) (sec : SolidSector) (u : Point64) : Bool :=
  let corner := crossProductSign64 sec.prevPt pivot sec.nextPt
  let cPrev := crossProductSign64 sec.prevPt pivot u
  let cNext := crossProductSign64 pivot sec.nextPt u
  if corner > 0 then cPrev > 0 && cNext > 0
  else if corner < 0 then cPrev > 0 || cNext > 0
  else cPrev > 0

/-- Exact translation of `RayInSolidSector` (`clipper.triangulation.cpp:1035-1048`). -/
def rayInSolidSector (pivot : Point64) (sec : SolidSector) (u : Point64) : Bool :=
  if sameRay64 pivot sec.prevPt u || sameRay64 pivot sec.nextPt u then true
  else rayStrictlyInSolidSector pivot sec u

/-- Open angular corner predicate `strictlyBetween` (`clipper.triangulation.cpp:1054`). -/
def inOpenCorner (pivot a b : Point64) (isLeft : Bool) (u : Point64) : Bool :=
  if u.eq2D a || u.eq2D b then false
  else
    let baseCps := crossProductSign64 a pivot b
    let c1 := crossProductSign64 a pivot u
    if baseCps == 0 then
      if isLeft then c1 < 0 else c1 > 0
    else
      let c2 := crossProductSign64 u pivot b
      if isLeft then c1 < 0 && c2 < 0 else c1 > 0 && c2 > 0

/-- Single-sector containment check (body of `CornerInSingleSolidSector` loop). -/
def cornerInSector (pivot : Point64) (sec : SolidSector) (a b : Point64) (isLeft : Bool) : Bool :=
  if !rayInSolidSector pivot sec a || !rayInSolidSector pivot sec b then false
  else if inOpenCorner pivot a b isLeft sec.prevPt ||
          inOpenCorner pivot a b isLeft sec.nextPt then false
  else if sameRay64 pivot sec.prevPt a && isLeft then false
  else if sameRay64 pivot sec.nextPt a && !isLeft then false
  else if sameRay64 pivot sec.prevPt b && !isLeft then false
  else if sameRay64 pivot sec.nextPt b && isLeft then false
  else true

/-- Exact translation of `CornerInSingleSolidSector` (`clipper.triangulation.cpp:1050-1078`). -/
def cornerInSingleSolidSector (sectors : List SolidSector) (pivot a b : Point64)
    (isLeft : Bool) : Bool :=
  if sectors.length ≤ 1 then true
  else sectors.any (fun sec => cornerInSector pivot sec a b isLeft)

/-! ## 4. `HorizontalBetween` over Active Horizontals + `allVertices` Scanline -/

/-- Legacy strictly-contained horizontal check (kept for backwards compatibility). -/
def isHorzBetween (res : TriEdge) (y l r : Int) : Bool :=
  res.vL.y == y && res.vR.y == y &&
  res.vL.x ≥ l && res.vR.x ≤ r &&
  (res.vL.x != l || res.vR.x != r)

/-- Exact overlapping-horizontal check (`clipper.triangulation.cpp:1020-1022`). -/
def isHorzOverlapping (res : TriEdge) (y l r : Int) : Bool :=
  res.vL.y == y && res.vR.y == y &&
  res.vL.x < r && res.vR.x > l &&
  (res.vL.x != l || res.vR.x != r)

/-- Vertex entry in `allVertices` for scanline T-junction detection. -/
structure SweepVertex where
  pt : Point64
  hasEdges : Bool
  deriving Inhabited

/-- Exact `VertexListSort` order (`y` descending, then `x` ascending, line 111). -/
def vertexListSortLt (a b : Point64) : Bool :=
  if a.y == b.y then a.x < b.x else a.y > b.y

/--
  Exact model of `HorizontalBetween` (`clipper.triangulation.cpp:1011-1033`):
  checks BOTH active horizontal edges overlapping `(l, r)` AND any active vertex in
  `allVertices` sitting strictly on `(l, y)-(r, y)`.
-/
def horizontalBetweenAllVerts (v1 v2 : Point64) (activeEdges : List TriEdge)
    (allVertices : List SweepVertex) : Bool :=
  let y := v1.y
  let l := min v1.x v2.x
  let r := max v1.x v2.x
  activeEdges.any (fun e => isHorzOverlapping e y l r) ||
  allVertices.any (fun w => w.hasEdges && w.pt.y == y && l < w.pt.x && w.pt.x < r)

/-- Sorted `upper_bound`-style scan matching `clipper.triangulation.cpp:1025-1032`. -/
def horizontalBetweenSortedScan (y l r : Int) : List SweepVertex → Bool
  | [] => false
  | w :: ws =>
    if w.pt.y > y || (w.pt.y == y && w.pt.x ≤ l) then
      horizontalBetweenSortedScan y l r ws
    else if w.pt.y == y && w.pt.x < r then
      if w.hasEdges then true else horizontalBetweenSortedScan y l r ws
    else false

def horizontalBetweenSorted (v1 v2 : Point64) (activeEdges : List TriEdge)
    (sortedVertices : List SweepVertex) : Bool :=
  let y := v1.y
  let l := min v1.x v2.x
  let r := max v1.x v2.x
  activeEdges.any (fun e => isHorzOverlapping e y l r) ||
  horizontalBetweenSortedScan y l r sortedVertices

/-! ## 5. `AddPath`: Spike Stripping, `#1075` Single-Push `locMin`, `#1089` Complete Rollback -/

/-- Models `AddPath`'s collinear-skip-before-push step for local minima (#1075). -/
def pushLocMinOnce (vPrev : Nat) (pushed : Bool) (isCollinearStep : Bool)
    (stack : List Nat) : (Bool × List Nat) :=
  if isCollinearStep then (pushed, stack)
  else if !pushed then (true, vPrev :: stack)
  else (true, stack)

/-- Simplified vertex/edge incidence graph for verifying `AddPath` rollback (#1089). -/
structure TriGraph where
  vertCount : Nat
  edges : Array (Nat × Nat)
  vertEdges : Array (List Nat)

def TriGraph.incidenceValid (g : TriGraph) : Prop :=
  g.vertEdges.size = g.vertCount ∧
  (∀ ei : Nat, ei < g.edges.size →
    let (u, v) := g.edges[ei]!
    u < g.vertCount ∧ v < g.vertCount ∧
    ei ∈ g.vertEdges[u]! ∧ ei ∈ g.vertEdges[v]!) ∧
  (∀ v : Nat, v < g.vertCount → ∀ ei ∈ g.vertEdges[v]!, ei < g.edges.size)

def rollbackPath (g : TriGraph) (prevVertCnt prevEdgeCnt : Nat) : TriGraph :=
  { vertCount := prevVertCnt
    edges := g.edges.extract 0 prevEdgeCnt
    vertEdges := g.vertEdges.extract 0 prevVertCnt }

/-- Erase element at index `k` from a `Path64`. -/
def eraseAtPath (p : Path64) (k : Nat) : Path64 :=
  p.extract 0 k ++ p.extract (k + 1) p.size

/-- Strip consecutive and wraparound duplicates (`clipper.triangulation.cpp:1419-1421`). -/
def stripWrapDupsAux (fuel : Nat) (p : Path64) : Path64 :=
  match fuel with
  | 0 => p
  | f + 1 =>
    if p.size > 1 && p[p.size - 1]!.eq2D p[0]! then stripWrapDupsAux f p.pop
    else p

def stripConsecAndWrapDups (raw : Path64) : Path64 :=
  let dedup := stripConsecDups64 raw
  stripWrapDupsAux dedup.size dedup

/-- Single pass erasing duplicate and collinear/180° spike vertices (lines 1425-1439). -/
def stripSpikesPass (fuel : Nat) (p : Path64) (k : Nat) (stripped : Bool) : Path64 × Bool :=
  match fuel with
  | 0 => (p, stripped)
  | f + 1 =>
    let m := p.size
    if m < 3 || k ≥ m then (p, stripped)
    else
      let p0 := p[(k + m - 1) % m]!
      let p1 := p[k]!
      let p2 := p[(k + 1) % m]!
      if p1.eq2D p0 || p1.eq2D p2 || crossProductSign64 p0 p1 p2 == 0 then
        let p' := eraseAtPath p k
        if p'.size < 3 then (p', true)
        else stripSpikesPass f p' k true
      else
        stripSpikesPass f p (k + 1) stripped

/-- Outer spike-stripping fixed-point loop (`clipper.triangulation.cpp:1423-1440`). -/
def stripSpikesLoop (fuel : Nat) (p : Path64) : Path64 :=
  match fuel with
  | 0 => p
  | f + 1 =>
    if p.size < 3 then p
    else
      let (p', stripped) := stripSpikesPass (p.size + 1) p 0 false
      if stripped && p'.size ≥ 3 then stripSpikesLoop f p' else p'

/-- Full duplicate + collinear + 180° spike cleaner from `Delaunay::AddPath`. -/
def stripSpikesClean (raw : Path64) : Path64 :=
  let dedup := stripConsecAndWrapDups raw
  stripSpikesLoop (dedup.size + 1) dedup

/-- Exact `FindLocMinIdx` (`clipper.triangulation.cpp:209-223`). -/
def findLocMinClimb (fuel : Nat) (path : Path64) (i0 idx : Nat) : Option Nat :=
  match fuel with
  | 0 => none
  | f + 1 =>
    let len := path.size
    let n := (idx + 1) % len
    if path[n]!.y ≤ path[idx]!.y then
      if n == i0 then none else findLocMinClimb f path i0 n
    else some idx

def findLocMinDesc (fuel : Nat) (path : Path64) (idx : Nat) : Nat :=
  match fuel with
  | 0 => idx
  | f + 1 =>
    let len := path.size
    let n := (idx + 1) % len
    if path[n]!.y ≥ path[idx]!.y then findLocMinDesc f path n else idx

def findLocMinIdx (path : Path64) (startIdx : Nat) : Option Nat :=
  let len := path.size
  if len < 3 then none
  else
    let i0 := startIdx % len
    match findLocMinClimb len path i0 i0 with
    | none => none
    | some idx1 => some (findLocMinDesc len path idx1)

/-- Full `AddPath` edge record with canonical `vL/vR` and `vB/vT`. -/
structure AddPathEdge where
  vB : Nat
  vT : Nat
  vL : Nat
  vR : Nat
  kind : EdgeKind
  deriving Inhabited

/-- Complete state mutated by `Delaunay::AddPath` (including `locMinStack` & `lowermostVertex`). -/
structure AddPathState where
  vertices : Array Point64 := #[]
  edges : Array AddPathEdge := #[]
  vertEdges : Array (List Nat) := #[]
  sectors : Array (List SolidSector) := #[]
  innerLM : Array Bool := #[]
  locMinStack : List Nat := []
  lowermostVertex : Option Nat := none
  deriving Inhabited

def AddPathState.addVertex (s : AddPathState) (pt : Point64) (isInner : Bool) :
    AddPathState × Nat :=
  let idx := s.vertices.size
  ({ s with
      vertices := s.vertices.push pt
      vertEdges := s.vertEdges.push []
      sectors := s.sectors.push []
      innerLM := s.innerLM.push isInner }, idx)

def AddPathState.addEdge (s : AddPathState) (v1 v2 : Nat) (k : EdgeKind) : AddPathState :=
  let p1 := s.vertices[v1]!
  let p2 := s.vertices[v2]!
  let (vB, vT) := if p1.y < p2.y then (v2, v1) else (v1, v2)
  let (vL, vR) := if p1.x ≤ p2.x then (v1, v2) else (v2, v1)
  let ei := s.edges.size
  let ve1 := s.vertEdges.modify v1 (ei :: ·)
  let ve2 := ve1.modify v2 (ei :: ·)
  { s with
      edges := s.edges.push { vB := vB, vT := vT, vL := vL, vR := vR, kind := k }
      vertEdges := ve2 }

def AddPathState.updateLowermost (s : AddPathState) (vIdx : Nat) : AddPathState :=
  let pv := s.vertices[vIdx]!
  match s.lowermostVertex with
  | none => { s with lowermostVertex := some vIdx }
  | some lo =>
    let plo := s.vertices[lo]!
    if pv.y > plo.y || (pv.y == plo.y && pv.x < plo.x) then
      { s with lowermostVertex := some vIdx }
    else s

/-- Complete `#1089` rollback restoring vertices, edges, vertEdges, sectors, stack, & lowermost. -/
def AddPathState.rollback (s : AddPathState) (prevV prevE prevLM : Nat)
    (prevLower : Option Nat) : AddPathState :=
  { vertices := s.vertices.extract 0 prevV
    edges := s.edges.extract 0 prevE
    vertEdges := s.vertEdges.extract 0 prevV
    sectors := s.sectors.extract 0 prevV
    innerLM := s.innerLM.extract 0 prevV
    locMinStack := s.locMinStack.drop (s.locMinStack.length - prevLM)
    lowermostVertex := prevLower }

/-- Structural validity invariant of `AddPathState`. -/
def AddPathState.valid (s : AddPathState) : Prop :=
  s.vertEdges.size = s.vertices.size ∧
  s.sectors.size = s.vertices.size ∧
  s.innerLM.size = s.vertices.size ∧
  (∀ ei, ei < s.edges.size →
    let e := s.edges[ei]!
    e.vB < s.vertices.size ∧ e.vT < s.vertices.size ∧
    e.vL < s.vertices.size ∧ e.vR < s.vertices.size ∧
    s.vertices[e.vL]!.x ≤ s.vertices[e.vR]!.x ∧
    s.vertices[e.vT]!.y ≤ s.vertices[e.vB]!.y ∧
    ei ∈ s.vertEdges[e.vB]! ∧ ei ∈ s.vertEdges[e.vT]!) ∧
  (∀ v, v < s.vertices.size → ∀ ei ∈ s.vertEdges[v]!, ei < s.edges.size) ∧
  (∀ v ∈ s.locMinStack, v < s.vertices.size) ∧
  (∀ lo, s.lowermostVertex = some lo → lo < s.vertices.size)

/-- Ascending/descending chain builder helper for `addPathClean` (lines 1475-1534). -/
def addPathBuildChains (fuel : Nat) (path : Path64) (i0 : Nat)
    (s : AddPathState) (vPrev : Nat) (i : Nat) (pushed : Bool) (ascending : Bool)
    (vPrevPrev : Nat) : AddPathState × Nat :=
  match fuel with
  | 0 => (s, vPrev)
  | f + 1 =>
    let len := path.size
    let iNext := (i + 1) % len
    let pv := s.vertices[vPrev]!
    if crossProductSign64 pv path[i]! path[iNext]! == 0 then
      -- #1075: skip collinear vertex BEFORE pushing vPrev to locMinStack
      if i == i0 then (s, vPrev)
      else addPathBuildChains f path i0 s vPrev iNext pushed ascending vPrevPrev
    else if ascending then
      let (s1, pushed1) :=
        if !pushed then
          let s' := { s with locMinStack := vPrev :: s.locMinStack }
          (s'.updateLowermost vPrev, true)
        else (s, true)
      if path[i]!.y ≤ pv.y then
        let (s2, v) := s1.addVertex path[i]! false
        let s3 := s2.addEdge vPrev v .ascend
        if iNext == i0 then (s3, v)
        else addPathBuildChains f path i0 s3 v iNext pushed1 true vPrev
      else
        addPathBuildChains f path i0 s1 vPrev i pushed1 false vPrev
    else
      if i == i0 then (s, vPrev)
      else if path[i]!.y ≥ pv.y then
        let (s2, v) := s.addVertex path[i]! false
        let s3 := s2.addEdge v vPrev .descend
        addPathBuildChains f path i0 s3 v iNext pushed false vPrev
      else
        let isInner := decide (crossProductSign64 s.vertices[vPrevPrev]! pv path[i]! < 0)
        let s2 := { s with innerLM := s.innerLM.set! vPrev isInner }
        addPathBuildChains f path i0 s2 vPrev i false true vPrevPrev

/--
  Exact model of `Delaunay::AddPath` (`clipper.triangulation.cpp:1414-1561`):
  strips duplicates & 180° collinear spikes, builds monotone chains with `#1075` single-push
  `locMinStack`, rolls back completely on `< 3` vertices or `CrossProductSign == 0` (never
  dropping valid thin triangles!), and populates vertex `SolidSector`s.
-/
def addPathClean (s : AddPathState) (raw : Path64) : AddPathState :=
  let path := stripSpikesClean raw
  let len := path.size
  if len < 3 then s
  else
    match findLocMinIdx path 0 with
    | none => s
    | some i0 =>
      let iPrev := (i0 + len - 1) % len
      let iNext := (i0 + 1) % len
      if crossProductSign64 path[iPrev]! path[i0]! path[iNext]! == 0 then s
      else
        let vertCnt := s.vertices.size
        let edgeCnt := s.edges.size
        let locMinCnt := s.locMinStack.length
        let prevLower := s.lowermostVertex
        let isInner0 := decide (crossProductSign64 path[iPrev]! path[i0]! path[iNext]! < 0)
        let (s0, v0) := s.addVertex path[i0]! isInner0
        let (s1, vLast) := addPathBuildChains (2 * len + 2) path i0 s0 v0 iNext false true v0
        let s2 := s1.addEdge v0 vLast .descend
        let added := s2.vertices.size - vertCnt
        if added < 3 || (added == 3 &&
            crossProductSign64 s2.vertices[vertCnt]! s2.vertices[vertCnt + 1]!
              s2.vertices[vertCnt + 2]! == 0) then
          s2.rollback vertCnt edgeCnt locMinCnt prevLower
        else
          let secs := (List.range added).foldl (fun (acc : Array (List SolidSector)) k =>
            let vp := s2.vertices[vertCnt + ((k + added - 1) % added)]!
            let vn := s2.vertices[vertCnt + ((k + 1) % added)]!
            acc.modify (vertCnt + k) (fun prev => { prevPt := vp, nextPt := vn } :: prev))
            s2.sectors
          { s2 with sectors := secs }

/-! ## 6. `RemoveIntersection` (256-bit) & Bounded `FixupEdgeIntersects` Loop -/

structure FixupEdge where
  vL : Nat
  vR : Nat
  vB : Nat
  vT : Nat
  kind : EdgeKind
  deriving Inhabited

structure FixupState where
  verts : Array PointI64
  innerLM : Array Bool
  edges : Array FixupEdge
  vertEdges : Array (List Nat)
  deriving Inhabited

/-- Invariant preserved by `removeIntersection256` and `fixupEdgeIntersectsLoop`. -/
def FixupState.valid (st : FixupState) : Prop :=
  st.innerLM.size = st.verts.size ∧
  st.vertEdges.size = st.verts.size ∧
  (∀ ei, ei < st.edges.size →
    let e := st.edges[ei]!
    e.vL < st.verts.size ∧ e.vR < st.verts.size ∧
    e.vB < st.verts.size ∧ e.vT < st.verts.size ∧
    e.vB ≠ e.vT ∧
    st.verts[e.vL]!.x.toInt ≤ st.verts[e.vR]!.x.toInt ∧
    st.verts[e.vT]!.y.toInt ≤ st.verts[e.vB]!.y.toInt ∧
    ((e.vL = e.vB ∧ e.vR = e.vT) ∨ (e.vL = e.vT ∧ e.vR = e.vB)) ∧
    ei ∈ st.vertEdges[e.vB]! ∧ ei ∈ st.vertEdges[e.vT]!) ∧
  (∀ v, v < st.verts.size → ∀ ei ∈ st.vertEdges[v]!, ei < st.edges.size)

/-- Helper: remove first occurrence of `ei` from a vertex edge list. -/
def eraseFirstNat (x : Nat) : List Nat → List Nat
  | [] => []
  | y :: ys => if y == x then ys else y :: eraseFirstNat x ys

/-- Candidate evaluation for `RemoveIntersection` using exact 256-bit `distSqPointSegLeOne256`. -/
def evalSplitCand256 (st : FixupState) (cv : Nat) (teIdx : Nat) : Option (Nat × Nat × Bool) :=
  let te := st.edges[teIdx]!
  let pv := st.verts[cv]!
  let pB := st.verts[te.vB]!
  let pT := st.verts[te.vT]!
  let pL := st.verts[te.vL]!
  let pR := st.verts[te.vR]!
  if cv == te.vB || cv == te.vT ||
     pv.toPoint64.eq2D pB.toPoint64 || pv.toPoint64.eq2D pT.toPoint64 then none
  else if !distSqPointSegLeOne256 pv pL pR then none
  else
    let exact0 :=
      crossProductSign64 pL.toPoint64 pR.toPoint64 pv.toPoint64 == 0 &&
      pv.x.toInt ≥ pL.x.toInt && pv.x.toInt ≤ pR.x.toInt &&
      pv.y.toInt ≥ pT.y.toInt && pv.y.toInt ≤ pB.y.toInt
    some (cv, teIdx, exact0)

/--
  Exact 256-bit `RemoveIntersection` (`clipper.triangulation.cpp:685-742`):
  - Uses `distSqPointSegLeOne256`,
  - Prefers exact collinear T-junctions (`exact0`),
  - Enforces vertical span `v.y ∈ [vT.y, vB.y]` so splitting NEVER reverses `vB`/`vT` or `EdgeKind`,
  - Clears `v.innerLM` when `vB.y > v.y || (vB.y == v.y && v2.y == v.y)`.
-/
def removeIntersection256 (st : FixupState) (ei1 ei2 : Nat) : Option FixupState :=
  if ei1 ≥ st.edges.size || ei2 ≥ st.edges.size then none
  else
    let e1 := st.edges[ei1]!
    let e2 := st.edges[ei2]!
    let rawCands : List (Nat × Nat) :=
      [(e1.vL, ei2), (e1.vR, ei2), (e2.vL, ei1), (e2.vR, ei1)]
    let picked := rawCands.foldl (fun (best : Option (Nat × Nat × Bool)) (p : Nat × Nat) =>
      match evalSplitCand256 st p.1 p.2 with
      | none => best
      | some (cv, te, ex) =>
        match best with
        | none => some (cv, te, ex)
        | some (_, _, bEx) => if ex && !bEx then some (cv, te, ex) else best) none
    match picked with
    | none => none
    | some (v, teIdx, _) =>
      let tmpE := st.edges[teIdx]!
      let pv := st.verts[v]!
      let pB := st.verts[tmpE.vB]!
      let pT := st.verts[tmpE.vT]!
      if pv.y.toInt > pB.y.toInt || pv.y.toInt < pT.y.toInt then none
      else
        let vB := tmpE.vB
        let v2 := tmpE.vT
        let (nL1, nR1) := if pB.x.toInt ≤ pv.x.toInt then (vB, v) else (v, vB)
        let (nL2, nR2) := if pv.x.toInt ≤ pT.x.toInt then (v, v2) else (v2, v)
        let eUpdated : FixupEdge :=
          { vL := nL1, vR := nR1, vB := vB, vT := v, kind := tmpE.kind }
        let eNew : FixupEdge :=
          { vL := nL2, vR := nR2, vB := v, vT := v2, kind := tmpE.kind }
        let newIdx := st.edges.size
        let ve1 := st.vertEdges.modify v2 (eraseFirstNat teIdx)
        let ve2 := ve1.modify v (teIdx :: ·)
        let ve3 := ve2.modify v (newIdx :: ·)
        let ve4 := ve3.modify v2 (newIdx :: ·)
        let clearLM := pv.y.toInt < pB.y.toInt ||
          (pB.y.toInt == pv.y.toInt && pT.y.toInt == pv.y.toInt)
        let lm' := if clearLM then st.innerLM.set! v false else st.innerLM
        some {
          verts := st.verts
          innerLM := lm'
          edges := (st.edges.set! teIdx eUpdated).push eNew
          vertEdges := ve4
        }

/-- Find the first edge pair `(i1, i2)` (`i1 < i2`) triggering intersection or T-junction. -/
def findFirstCrossingPair (st : FixupState) : Option (Nat × Nat) :=
  let n := st.edges.size
  (List.range n).findSome? fun i1 =>
    let e1 := st.edges[i1]!
    let p1L := st.verts[e1.vL]!.toPoint64
    let p1R := st.verts[e1.vR]!.toPoint64
    (List.range (n - (i1 + 1))).findSome? fun off =>
      let i2 := i1 + 1 + off
      let e2 := st.edges[i2]!
      let p2L := st.verts[e2.vL]!.toPoint64
      let p2R := st.verts[e2.vR]!.toPoint64
      if fixupPairTriggers p2L p2R p1L p1R then some (i1, i2) else none

/-- Bounded `FixupEdgeIntersects` loop (`clipper.triangulation.cpp:752-793`). -/
def fixupEdgeIntersectsLoopFuel (fuel : Nat) (st : FixupState) : Bool × FixupState :=
  match fuel with
  | 0 => (false, st)
  | f + 1 =>
    match findFirstCrossingPair st with
    | none => (true, st)
    | some (i1, i2) =>
      match removeIntersection256 st i1 i2 with
      | none => (false, st)
      | some st' => fixupEdgeIntersectsLoopFuel f st'

def fixupEdgeIntersectsLoop (st : FixupState) : Bool × FixupState :=
  fixupEdgeIntersectsLoopFuel (max (st.edges.size * 4) 64) st

/-! ## 7. Exact `InCircle`, `TriMesh`, Full Worklist `forceLegalLoop`, & Sweep Area Conservation -/

/-- Exact integer `InCircle` 3×3 determinant (`clipper.triangulation.cpp:430-447`). -/
def inCircleDet (ptA ptB ptC ptD : Point64) : Int :=
  let m00 := ptA.x - ptD.x
  let m01 := ptA.y - ptD.y
  let m02 := m00 * m00 + m01 * m01
  let m10 := ptB.x - ptD.x
  let m11 := ptB.y - ptD.y
  let m12 := m10 * m10 + m11 * m11
  let m20 := ptC.x - ptD.x
  let m21 := ptC.y - ptD.y
  let m22 := m20 * m20 + m21 * m21
  m00 * (m11 * m22 - m21 * m12) -
  m10 * (m01 * m22 - m21 * m02) +
  m20 * (m01 * m12 - m11 * m02)

def inCircleSign (ptA ptB ptC ptD : Point64) : Int :=
  triSign (inCircleDet ptA ptB ptC ptD)

/-- Exact signed 6× volume under lifted paraboloid triangle `(p, q, r)` (`z = x² + y²`). -/
def liftVol6 (p q r : Point64) : Int :=
  cross2 p q r *
    ((p.x * p.x + p.y * p.y) + (q.x * q.x + q.y * q.y) + (r.x * r.x + r.y * r.y))

/-- Non-negative 6× volume under lifted paraboloid triangle `(a, b, c)`, for either orientation. -/
def absLiftVol6 (a b c : Point64) : Int :=
  if cross2 a b c ≥ 0 then liftVol6 a b c else -liftVol6 a b c

/-- Exact strict convexity + Delaunay flip trigger in `ForceLegal` (lines 566-576). -/
def shouldFlipEdge (vA vL vR vB : Point64) : Bool :=
  let orientA := crossProductSign64 vA vL vR
  let orientB := crossProductSign64 vB vL vR
  if orientA == 0 || orientA * orientB ≥ 0 then false
  else if crossProductSign64 vA vB vL * crossProductSign64 vA vB vR ≥ 0 then false
  else
    let ict := inCircleSign vA vL vR vB
    ict != 0 && (decide (orientA > 0) != decide (ict < 0))

/-- Concrete 3-point triangle for area/orientation theorems. -/
structure Tri64 where
  a : Point64
  b : Point64
  c : Point64
  deriving Inhabited

/-- Half-edge indexed triangle: directed edges `a→b` (`eAB`), `b→c` (`eBC`), `c→a` (`eCA`). -/
structure MeshTri where
  a : Nat
  b : Nat
  c : Nat
  eAB : Nat
  eBC : Nat
  eCA : Nat
  deriving Inhabited

/-- Indexed edge in `TriMesh` matching `class Edge` (`vL`, `vR`, `kind`, `triA`, `triB`). -/
structure MeshEdge where
  vL : Nat
  vR : Nat
  kind : EdgeKind
  triA : Option Nat := none
  triB : Option Nat := none
  deriving Inhabited

/-- Full conforming triangle mesh state for `ForceLegal` worklist verification. -/
structure TriMesh where
  verts : Array Point64
  edges : Array MeshEdge
  tris : Array MeshTri
  deriving Inhabited

/-- Cyclically rotate `t` so `ei` is the edge `u → v`, returning `(opp, u, v, e_opp_u, e_v_opp)`. -/
def orientTriForEdge (t : MeshTri) (ei : Nat) : Option (Nat × Nat × Nat × Nat × Nat) :=
  if t.eBC == ei then some (t.a, t.b, t.c, t.eAB, t.eCA)
  else if t.eCA == ei then some (t.b, t.c, t.a, t.eBC, t.eAB)
  else if t.eAB == ei then some (t.c, t.a, t.b, t.eCA, t.eBC)
  else none

/-- Replace incident triangle index `oldT` with `newT` on edge `e` (lines 600-604, 618-622). -/
def MeshEdge.replaceTri (e : MeshEdge) (oldT newT : Nat) : MeshEdge :=
  if e.triA == some newT || e.triB == some newT then e
  else if e.triA == some oldT then { e with triA := some newT }
  else if e.triB == some oldT then { e with triB := some newT }
  else e

/-- Unordered endpoint pair match between edge `e` and `(u, v)`. -/
def MeshEdge.hasEndpoints (e : MeshEdge) (u v : Nat) : Prop :=
  (e.vL = u ∧ e.vR = v) ∨ (e.vL = v ∧ e.vR = u)

/-- Whether edge `ei` appears in triangle `t`. -/
def MeshTri.hasEdge (t : MeshTri) (ei : Nat) : Prop :=
  t.eAB = ei ∨ t.eBC = ei ∨ t.eCA = ei

/--
  Global conforming oriented-manifold validity invariant for `TriMesh`:
  1. Every triangle has in-bounds vertices, 3 distinct in-bounds edges matching its 3 sides,
     strictly positive orientation (`cross2 > 0`), and is recorded on each of its 3 edges;
  2. Every edge has in-bounds vertices, distinct incident triangles (`triA ≠ triB`) when both
     exist, every recorded incident triangle contains that edge, and any pair of adjacent
     triangles traverses their shared edge in opposite directions.
-/
def TriMesh.valid (m : TriMesh) : Prop :=
  (∀ ti, ti < m.tris.size →
    let t := m.tris[ti]!
    t.a < m.verts.size ∧ t.b < m.verts.size ∧ t.c < m.verts.size ∧
    t.eAB < m.edges.size ∧ t.eBC < m.edges.size ∧ t.eCA < m.edges.size ∧
    t.eAB ≠ t.eBC ∧ t.eBC ≠ t.eCA ∧ t.eCA ≠ t.eAB ∧
    (m.edges[t.eAB]!).hasEndpoints t.a t.b ∧
    (m.edges[t.eBC]!).hasEndpoints t.b t.c ∧
    (m.edges[t.eCA]!).hasEndpoints t.c t.a ∧
    ((m.edges[t.eAB]!).triA = some ti ∨ (m.edges[t.eAB]!).triB = some ti) ∧
    ((m.edges[t.eBC]!).triA = some ti ∨ (m.edges[t.eBC]!).triB = some ti) ∧
    ((m.edges[t.eCA]!).triA = some ti ∨ (m.edges[t.eCA]!).triB = some ti) ∧
    cross2 m.verts[t.a]! m.verts[t.b]! m.verts[t.c]! > 0) ∧
  (∀ ei, ei < m.edges.size →
    let e := m.edges[ei]!
    e.vL < m.verts.size ∧ e.vR < m.verts.size ∧
    (∀ tA, e.triA = some tA → tA < m.tris.size ∧ (m.tris[tA]!).hasEdge ei) ∧
    (∀ tB, e.triB = some tB → tB < m.tris.size ∧ (m.tris[tB]!).hasEdge ei) ∧
    (∀ tA tB, e.triA = some tA → e.triB = some tB →
      tA ≠ tB ∧
      ∃ vA vB u v eAu evA eBv euB,
        orientTriForEdge m.tris[tA]! ei = some (vA, u, v, eAu, evA) ∧
        orientTriForEdge m.tris[tB]! ei = some (vB, v, u, eBv, euB)) ∧
    (∀ ti, ti < m.tris.size → (m.tris[ti]!).hasEdge ei →
      e.triA = some ti ∨ e.triB = some ti))

/-- Total exact doubled signed area of all triangles in `m`. -/
def meshArea2 (m : TriMesh) : Int :=
  m.tris.foldl (fun acc t =>
    acc + cross2 m.verts[t.a]! m.verts[t.b]! m.verts[t.c]!) 0

/-- Total non-negative Edelsbrunner–Shah lifting-paraboloid 6× volume of `m`. -/
def meshLiftVol (m : TriMesh) : Int :=
  m.tris.foldl (fun acc t =>
    acc + absLiftVol6 m.verts[t.a]! m.verts[t.b]! m.verts[t.c]!) 0

/-- Natural-number termination potential for `forceLegalLoop`. -/
def meshLiftVolNat (m : TriMesh) : Nat :=
  (meshLiftVol m).toNat

/-- Whether loose edge `ei` in `m` violates the local Constrained Delaunay criterion. -/
def edgeShouldFlip (m : TriMesh) (ei : Nat) : Bool :=
  if ei ≥ m.edges.size then false
  else
    let e := m.edges[ei]!
    if e.kind != .loose then false
    else
      match e.triA, e.triB with
      | some tA, some tB =>
        if tA == tB || tA ≥ m.tris.size || tB ≥ m.tris.size then false
        else
          match orientTriForEdge m.tris[tA]! ei, orientTriForEdge m.tris[tB]! ei with
          | some (vA, u, v, _, _), some (vB, v', u', _, _) =>
            if u' == u && v' == v &&
               vA < m.verts.size && vB < m.verts.size &&
               u < m.verts.size && v < m.verts.size then
              shouldFlipEdge m.verts[vA]! m.verts[u]! m.verts[v]! m.verts[vB]!
            else false
          | _, _ => false
      | _, _ => false

/-- Push edge `ej` onto `stack` if `ej` is an in-bounds loose edge. -/
def pushIfLoose (edges : Array MeshEdge) (ej : Nat) (stack : List Nat) : List Nat :=
  if ej < edges.size && edges[ej]!.kind == .loose then ej :: stack else stack

/--
  Single step of `Delaunay::ForceLegal` (`clipper.triangulation.cpp:510-625`):
  flips loose edge `ei` if `shouldFlipEdge` fires, rewires both adjacent triangles and the
  4 quad perimeter edges, and pushes any loose perimeter edges onto `stack`.
-/
def forceLegalStep (m : TriMesh) (ei : Nat) (stack : List Nat) : TriMesh × List Nat :=
  if ei ≥ m.edges.size then (m, stack)
  else
    let e := m.edges[ei]!
    if e.kind != .loose then (m, stack)
    else
      match e.triA, e.triB with
      | some tA, some tB =>
        if tA == tB || tA ≥ m.tris.size || tB ≥ m.tris.size then (m, stack)
        else
          match orientTriForEdge m.tris[tA]! ei, orientTriForEdge m.tris[tB]! ei with
          | some (vA, u, v, eAu, evA), some (vB, v', u', eBv, euB) =>
            if u' == u && v' == v &&
               vA < m.verts.size && vB < m.verts.size &&
               u < m.verts.size && v < m.verts.size &&
               shouldFlipEdge m.verts[vA]! m.verts[u]! m.verts[v]! m.verts[vB]! then
              let tA' : MeshTri :=
                { a := u, b := vB, c := vA, eAB := euB, eBC := ei, eCA := eAu }
              let tB' : MeshTri :=
                { a := v, b := vA, c := vB, eAB := evA, eBC := ei, eCA := eBv }
              let tris' := (m.tris.set! tA tA').set! tB tB'
              let e' : MeshEdge :=
                { vL := vA, vR := vB, kind := .loose, triA := some tA, triB := some tB }
              let edges1 := m.edges.set! ei e'
              let edges2 := edges1.modify euB (fun ed => ed.replaceTri tB tA)
              let edges3 := edges2.modify evA (fun ed => ed.replaceTri tA tB)
              let st1 := pushIfLoose edges3 eAu stack
              let st2 := pushIfLoose edges3 euB st1
              let st3 := pushIfLoose edges3 evA st2
              let st4 := pushIfLoose edges3 eBv st3
              ({ verts := m.verts, edges := edges3, tris := tris' }, st4)
            else (m, stack)
          | _, _ => (m, stack)
      | _, _ => (m, stack)

/-- Fuel-bounded worklist loop matching `while (!pendingDelaunayStack.empty()) ForceLegal(e)`. -/
def forceLegalLoopFuel (fuel : Nat) (m : TriMesh) (stack : List Nat) : TriMesh × List Nat :=
  match fuel with
  | 0 => (m, stack)
  | f + 1 =>
    match stack with
    | [] => (m, [])
    | ei :: rest =>
      let (m', stack') := forceLegalStep m ei rest
      forceLegalLoopFuel f m' stack'

/-- Full worklist `forceLegalLoop` with Edelsbrunner–Shah bound `4 * meshLiftVolNat + |stack|`. -/
def forceLegalLoop (m : TriMesh) (stack : List Nat) : TriMesh × List Nat :=
  forceLegalLoopFuel (4 * meshLiftVolNat m + stack.length) m stack

/-- All loose edge indices in `m` (initial `pendingDelaunayStack` after sweep). -/
def allLooseEdges (m : TriMesh) : List Nat :=
  (List.range m.edges.size).filter (fun ei => m.edges[ei]!.kind == .loose)

/-- Global Constrained Delaunay legality: no loose edge in `m` triggers a flip. -/
def locallyDelaunayMesh (m : TriMesh) : Prop :=
  ∀ ei, ei < m.edges.size → m.edges[ei]!.kind = .loose → edgeShouldFlip m ei = false

/-- Total doubled signed area of a list of paths. -/
def pathsArea2 (paths : List Path64) : Int :=
  paths.foldl (fun acc p => acc + shoelace2 p) 0

/-- Total doubled signed area of a list of triangles. -/
def trisArea2 (tris : List Tri64) : Int :=
  tris.foldl (fun acc t => acc + cross2 t.a t.b t.c) 0

/-- Splice a hole ring into an outer ring via a zero-area bridge `(outer[i] ↔ hole[j])`. -/
def spliceHoleBridge (outer hole : Path64) (i j : Nat) : Path64 :=
  if outer.size < 3 || hole.size < 3 then outer
  else
    let no := outer.size
    let nh := hole.size
    let i0 := i % no
    let j0 := j % nh
    let outerPrefix := outer.extract 0 (i0 + 1)
    let holeRot := (List.range nh).foldl (fun acc k => acc.push hole[(j0 + k) % nh]!) #[]
    let holeClose := holeRot.push hole[j0]!
    let outerSuffix := outer.extract i0 no
    outerPrefix ++ holeClose ++ outerSuffix

/-- Orientation normalization matching `Execute` lines 1244-1270. -/
def normalizePathsOrientation (paths : List Path64) : List Path64 :=
  if pathsArea2 paths < 0 then paths.map Array.reverse else paths

/-- State of ear/sweep polygon decomposition before `forceLegalLoop`. -/
structure SweepState where
  remPolys : List Path64
  emittedTris : List Tri64
  deriving Inhabited

/-- Elementary steps of polygon sweep/ear triangulation. -/
inductive SweepStep where
  | stripCollinear (polyIdx vertIdx : Nat)
  | bridgeHole (outerIdx holeIdx outerVert holeVert : Nat)
  | emitEar (polyIdx vertIdx : Nat)
  | closeTri (polyIdx : Nat)

/-- Erase element at index `idx` from a `List`. -/
def listEraseIdx {α : Type} : List α → Nat → List α
  | [], _ => []
  | _ :: xs, 0 => xs
  | x :: xs, n + 1 => x :: listEraseIdx xs n

/-- Replace element at index `idx` in a `List`. -/
def listSetIdx {α : Type} : List α → Nat → α → List α
  | [], _, _ => []
  | _ :: xs, 0, v => v :: xs
  | x :: xs, n + 1, v => x :: listSetIdx xs n v

/-- Execute one guarded sweep/ear step preserving exact total signed area & `cross2 > 0`. -/
def applySweepStep (st : SweepState) (step : SweepStep) : SweepState :=
  match step with
  | .stripCollinear pi vi =>
    match st.remPolys[pi]? with
    | none => st
    | some p =>
      let m := p.size
      if m < 3 || vi ≥ m then st
      else
        let p0 := p[(vi + m - 1) % m]!
        let p1 := p[vi]!
        let p2 := p[(vi + 1) % m]!
        if crossProductSign64 p0 p1 p2 == 0 then
          if m == 3 then { st with remPolys := listEraseIdx st.remPolys pi }
          else { st with remPolys := listSetIdx st.remPolys pi (eraseAtPath p vi) }
        else st
  | .bridgeHole oi hi ov hv =>
    if oi == hi then st
    else
      match st.remPolys[oi]?, st.remPolys[hi]? with
      | some outer, some hole =>
        if outer.size < 3 || hole.size < 3 then st
        else
          let merged := spliceHoleBridge outer hole ov hv
          let rem1 := listSetIdx st.remPolys oi merged
          let rem2 := listEraseIdx rem1 hi
          { st with remPolys := rem2 }
      | _, _ => st
  | .emitEar pi vi =>
    match st.remPolys[pi]? with
    | none => st
    | some p =>
      let m := p.size
      if m < 4 || vi ≥ m then st
      else
        let p0 := p[(vi + m - 1) % m]!
        let p1 := p[vi]!
        let p2 := p[(vi + 1) % m]!
        if crossProductSign64 p0 p1 p2 > 0 then
          { remPolys := listSetIdx st.remPolys pi (eraseAtPath p vi)
            emittedTris := { a := p0, b := p1, c := p2 } :: st.emittedTris }
        else st
  | .closeTri pi =>
    match st.remPolys[pi]? with
    | none => st
    | some p =>
      if p.size == 3 && crossProductSign64 p[0]! p[1]! p[2]! > 0 then
        { remPolys := listEraseIdx st.remPolys pi
          emittedTris := { a := p[0]!, b := p[1]!, c := p[2]! } :: st.emittedTris }
      else st

def runSweepSteps (st : SweepState) (steps : List SweepStep) : SweepState :=
  steps.foldl applySweepStep st

/-! ## 8. Adaptive IEEE-754 Binary64 + `BigInt256` Predicates (`InCircleSign`, `CompareEdgeYAtX`) -/

/-- Exact binary64 representation of `1e-11` (`rn (1 / 10^11)`). -/
def f64Tol1e11 (rn : Rat → Rat) : Rat :=
  rn ((1 : Rat) / (100000000000 : Nat))

/-- Exact 256-bit `InCircleSign` fallback (`clipper.triangulation.cpp:430-447`). -/
def inCircleSignBigInt256 (ptA ptB ptC ptD : PointI64) : Int :=
  let ax := BigInt256.fromInt64 (ptA.x - ptD.x)
  let ay := BigInt256.fromInt64 (ptA.y - ptD.y)
  let a2 := BigInt256.add (BigInt256.mul ax ax) (BigInt256.mul ay ay)
  let bx := BigInt256.fromInt64 (ptB.x - ptD.x)
  let by_ := BigInt256.fromInt64 (ptB.y - ptD.y)
  let b2 := BigInt256.add (BigInt256.mul bx bx) (BigInt256.mul by_ by_)
  let cx := BigInt256.fromInt64 (ptC.x - ptD.x)
  let cy := BigInt256.fromInt64 (ptC.y - ptD.y)
  let c2 := BigInt256.add (BigInt256.mul cx cx) (BigInt256.mul cy cy)
  let bc := BigInt256.sub (BigInt256.mul by_ c2) (BigInt256.mul cy b2)
  let ac := BigInt256.sub (BigInt256.mul ay c2) (BigInt256.mul cy a2)
  let ab := BigInt256.sub (BigInt256.mul ay b2) (BigInt256.mul by_ a2)
  let res := BigInt256.add
    (BigInt256.sub (BigInt256.mul ax bc) (BigInt256.mul bx ac))
    (BigInt256.mul cx ab)
  res.sign

/--
  Exact adaptive `InCircleSign` (`clipper.triangulation.cpp:406-448`):
  IEEE-754 binary64 `perm * 1e-11` fast-filter with `BigInt256` exact fallback.
-/
def inCircleSignAdaptive (rn : Rat → Rat) (ptA ptB ptC ptD : PointI64) : Int :=
  let m00 := rn ((ptA.x - ptD.x).toInt : Rat)
  let m01 := rn ((ptA.y - ptD.y).toInt : Rat)
  let m02 := fadd64 rn (fmul64 rn m00 m00) (fmul64 rn m01 m01)
  let m10 := rn ((ptB.x - ptD.x).toInt : Rat)
  let m11 := rn ((ptB.y - ptD.y).toInt : Rat)
  let m12 := fadd64 rn (fmul64 rn m10 m10) (fmul64 rn m11 m11)
  let m20 := rn ((ptC.x - ptD.x).toInt : Rat)
  let m21 := rn ((ptC.y - ptD.y).toInt : Rat)
  let m22 := fadd64 rn (fmul64 rn m20 m20) (fmul64 rn m21 m21)
  let p1122 := fmul64 rn m11 m22
  let p2112 := fmul64 rn m21 m12
  let p0122 := fmul64 rn m01 m22
  let p2102 := fmul64 rn m21 m02
  let p0112 := fmul64 rn m01 m12
  let p1102 := fmul64 rn m11 m02
  let t0 := fmul64 rn m00 (fsub64 rn p1122 p2112)
  let t1 := fmul64 rn m10 (fsub64 rn p0122 p2102)
  let t2 := fmul64 rn m20 (fsub64 rn p0112 p1102)
  let det := fadd64 rn (fsub64 rn t0 t1) t2
  let perm0 := fmul64 rn (ratAbs m00) (fadd64 rn (ratAbs p1122) (ratAbs p2112))
  let perm1 := fmul64 rn (ratAbs m10) (fadd64 rn (ratAbs p0122) (ratAbs p2102))
  let perm2 := fmul64 rn (ratAbs m20) (fadd64 rn (ratAbs p0112) (ratAbs p1102))
  let perm := fadd64 rn (fadd64 rn perm0 perm1) perm2
  if ratAbs det > fmul64 rn perm (f64Tol1e11 rn) then
    if det > 0 then 1 else -1
  else
    inCircleSignBigInt256 ptA ptB ptC ptD

/-- Exact 256-bit `CompareEdgeYAtX` fallback (`clipper.triangulation.cpp:894-912`). -/
def evalEdgeYBigInt256 (e : TriEdgeI64) (x yAbove : Int64) : BigInt256 × BigInt256 :=
  let dx := e.vR.x - e.vL.x
  if dx == 0 then
    let y := if e.vT.y ≥ yAbove then e.vT.y else yAbove
    (BigInt256.fromInt64 (y - yAbove), BigInt256.fromInt64 1)
  else
    let bdx := BigInt256.fromInt64 dx
    let num := BigInt256.add
      (BigInt256.mul (BigInt256.fromInt64 (e.vL.y - yAbove)) bdx)
      (BigInt256.mul (BigInt256.fromInt64 (e.vR.y - e.vL.y))
        (BigInt256.fromInt64 (x - e.vL.x)))
    (num, bdx)

def compareEdgeYAtXBigInt256 (e1 e2 : TriEdgeI64) (x yAbove : Int64) : Int :=
  let (n1, d1) := evalEdgeYBigInt256 e1 x yAbove
  let (n2, d2) := evalEdgeYBigInt256 e2 x yAbove
  (BigInt256.sub (BigInt256.mul n1 d2) (BigInt256.mul n2 d1)).sign

/-- Double evaluation helper for `CompareEdgeYAtX` (`clipper.triangulation.cpp:869-883`). -/
def evalEdgeYF64 (rn : Rat → Rat) (e : TriEdgeI64) (x yAbove : Int64) : Rat × Rat × Rat :=
  let dx := e.vR.x - e.vL.x
  if dx == 0 then
    let y := if e.vT.y ≥ yAbove then e.vT.y else yAbove
    let num := rn ((y - yAbove).toInt : Rat)
    (num, 1, ratAbs num)
  else
    let dxd := rn (dx.toInt : Rat)
    let a := fmul64 rn (rn ((e.vL.y - yAbove).toInt : Rat)) dxd
    let b := fmul64 rn (rn ((e.vR.y - e.vL.y).toInt : Rat)) (rn ((x - e.vL.x).toInt : Rat))
    (fadd64 rn a b, dxd, fadd64 rn (ratAbs a) (ratAbs b))

/--
  Exact adaptive `CompareEdgeYAtX` (`clipper.triangulation.cpp:867-913`):
  IEEE-754 binary64 pre-cancellation error filter with `BigInt256` exact fallback.
-/
def compareEdgeYAtXAdaptive (rn : Rat → Rat) (e1 e2 : TriEdgeI64) (x yAbove : Int64) : Int :=
  let (n1d, d1d, e1m) := evalEdgeYF64 rn e1 x yAbove
  let (n2d, d2d, e2m) := evalEdgeYF64 rn e2 x yAbove
  let f1 := fmul64 rn n1d d2d
  let f2 := fmul64 rn n2d d1d
  let errSum := fadd64 rn (fmul64 rn e1m d2d) (fmul64 rn e2m d1d)
  if ratAbs (fsub64 rn f1 f2) > fmul64 rn errSum (f64Tol1e11 rn) then
    if f1 < f2 then -1 else 1
  else
    compareEdgeYAtXBigInt256 e1 e2 x yAbove

/-! ## 9. Range Guards (`executeRangeGuard64` & `triangulateDRangeGuard`) -/

/-- Decidable `±MAX_COORD` check for `PointI64` (`clipper.triangulation.cpp:1231, 1571`). -/
def pointI64InRange (pt : PointI64) : Bool :=
  decide (MIN_COORD ≤ pt.x.toInt ∧ pt.x.toInt ≤ MAX_COORD ∧
          MIN_COORD ≤ pt.y.toInt ∧ pt.y.toInt ≤ MAX_COORD)

/--
  Top-level range & emptiness guard in `Delaunay::Execute` / `AddPaths`
  (`clipper.triangulation.cpp:1229-1240, 1563-1575`).
-/
def executeRangeGuard64 (paths : List (Array PointI64)) :
    TriangulateResult × Option (List Path64) :=
  if paths.any (fun p => p.any (fun pt => !pointI64InRange pt)) then
    (.fail, none)
  else if paths.all (fun p => p.isEmpty) then
    (.no_polygons, none)
  else
    (.success, some (paths.map (fun p => p.map PointI64.toPoint64)))

/-- IEEE-754 binary64 input value including non-finite `±Inf` and `NaN`. -/
inductive F64Input where
  | finite (val : Rat)
  | posInf
  | negInf
  | nan
  deriving Inhabited

/-- 2D double-precision input point modeling `Clipper2Lib::PointD`. -/
structure PointD where
  x : F64Input
  y : F64Input
  deriving Inhabited

/-- Exact rational `10^d` for `d ∈ [-8, 8]`. -/
def pow10Rat (d : Int) : Rat :=
  if d ≥ 0 then ((10 ^ d.toNat : Nat) : Rat)
  else (1 : Rat) / ((10 ^ (-d).toNat : Nat) : Rat)

/-- Exact model of `in_lim` (`clipper.triangulation.cpp:1602-1606`). -/
def inLimD (rn : Rat → Rat) (scale : Rat) (v : F64Input) : Bool :=
  match v with
  | .posInf | .negInf | .nan => false
  | .finite q =>
    if !(ratAbs q ≤ f64MaxFinite) then false
    else if !(ratAbs (q * scale) ≤ f64MaxFinite) then false
    else
      let sv := fmul64 rn q scale
      let lim : Rat := ((2 ^ 61 : Nat) : Rat)
      decide (-lim < sv ∧ sv < lim)

/-- Scale one validated finite `PointD` to `PointI64` via IEEE-754 `rn` + `roundEvenRat`. -/
def scalePointD (rn : Rat → Rat) (scale : Rat) (pt : PointD) : Option PointI64 :=
  match pt.x, pt.y with
  | .finite qx, .finite qy =>
    if inLimD rn scale (.finite qx) && inLimD rn scale (.finite qy) then
      let sx := fmul64 rn qx scale
      let sy := fmul64 rn qy scale
      some { x := Int64.ofInt (roundEvenRat sx), y := Int64.ofInt (roundEvenRat sy), z := 0 }
    else none
  | _, _ => none

/--
  Exact range guard for `Triangulate(const PathsD&, int decPlaces, ...)`
  (`clipper.triangulation.cpp:1592-1611`):
  - Rejects `|decPlaces| > 8` with `.fail`,
  - Rejects empty inputs with `.no_polygons`,
  - Rejects `NaN`, `±Inf`, overflow (`> DBL_MAX`), and `|v * 10^d| ≥ 2^61` with `.fail`,
  - Produces scaled `PointI64` paths guaranteed to satisfy `ValidI64` (`±MAX_COORD`).
-/
def triangulateDRangeGuard (rn : Rat → Rat) (paths : List (Array PointD)) (decPlaces : Int) :
    TriangulateResult × Option (List (Array PointI64)) :=
  if decPlaces < -8 || decPlaces > 8 then
    (.fail, none)
  else if paths.all (fun p => p.isEmpty) then
    (.no_polygons, none)
  else
    let scale := rn (pow10Rat decPlaces)
    if paths.any (fun p => p.any (fun pt => !(inLimD rn scale pt.x && inLimD rn scale pt.y))) then
      (.fail, none)
    else
      let scaled := paths.map (fun p =>
        p.map (fun pt =>
          match scalePointD rn scale pt with
          | some q => q
          | none => default))
      (.success, some scaled)

end

end LeanQbe.T.Examples.Clipper2.Ref
