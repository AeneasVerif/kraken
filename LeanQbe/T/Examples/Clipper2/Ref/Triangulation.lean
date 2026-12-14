/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Clipper2.Ref.Core


/-!
  LeanQbe.T.Examples.Clipper2.Ref.Triangulation: Faithful Lean 4 reference model of the core
  algorithms and invariants of `CPP/Clipper2Lib/src/clipper.triangulation.cpp` (with minimal
  correctness fixes T1–T5).
  Strictly `[P-Ref]`-clean (`0` theorems/lemmas, `0` C0/Spec/Proof imports).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Clipper2.Ref

@[expose] public section

/-! ## 1. Segment Intersection with T-junction Symmetry (Fix T2 / #1069b, #1058b) -/

inductive IntersectKind where
  | none
  | collinear
  | intersect
  deriving DecidableEq, Repr

/--
  FIX T2: Exact 128-bit `SegsIntersect` for triangulation:
  - Ignores all 4 shared-endpoint pairs using 2D equality `Point64.eq2D` (fixing missing
    `s1a == s2b` and matching C++ `Point64::operator==` ignoring `z`),
  - Detects both proper crossings AND all T-junctions symmetrically regardless of `cp` sign.
-/
def triSegsIntersect (s1a s1b s2a s2b : Point64) : IntersectKind :=
  if s1a.eq2D s2a || s1a.eq2D s2b || s1b.eq2D s2a || s1b.eq2D s2b then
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

/-! ## 2. Exact Minimum Vertical Y & Visibility Wedge (Fix T3 / #1062, #1069, #1058) -/

/-- Edge representation in Clipper2's Delaunay triangulation (`vL.x ≤ vR.x`, `vT.y ≤ vB.y`). -/
structure TriEdge where
  vL : Point64
  vR : Point64
  vB : Point64
  vT : Point64
  deriving DecidableEq, Repr, Inhabited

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

/-- Exact squared Euclidean distance in `Int`. -/
def distSqrInt (a b : Point64) : Int :=
  (a.x - b.x) * (a.x - b.x) + (a.y - b.y) * (a.y - b.y)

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

/-! ## 3. Exact `InCircle`, Convexity Guard, and Lifting-Paraboloid Potential (Fix T4 / #1058) -/

/--
  Exact integer `InCircle` determinant matching `InCircleTest` / `InCircleSign`:
    | ax-dx   ay-dy   (ax-dx)^2 + (ay-dy)^2 |
    | bx-dx   by-dy   (bx-dx)^2 + (by-dy)^2 |
    | cx-dx   cy-dy   (cx-dx)^2 + (cy-dy)^2 |
-/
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

/-- Exact strict convexity + Delaunay flip trigger in `ForceLegal` (Fix T4 / #1058). -/
def shouldFlipEdge (vA vL vR vB : Point64) : Bool :=
  let orientA := crossProductSign64 vA vL vR
  let orientB := crossProductSign64 vB vL vR
  if orientA == 0 || orientA * orientB ≥ 0 then false
  else if crossProductSign64 vA vB vL * crossProductSign64 vA vB vR ≥ 0 then false
  else
    let ict := inCircleSign vA vL vR vB
    ict != 0 && (decide (orientA > 0) != decide (ict < 0))

/-! ## 4. `AddPath` Local-Minimum Push Uniqueness & Degenerate Rollback (Fix T1 / #1075, #1089) -/

/--
  Models `AddPath`'s collinear-skip-before-push step for local minima (#1075):
  a vertex `vPrev` is only pushed to `locMinStack` once its outgoing non-collinear vertex is found.
-/
def pushLocMinOnce (vPrev : Nat) (pushed : Bool) (isCollinearStep : Bool)
    (stack : List Nat) : (Bool × List Nat) :=
  if isCollinearStep then
    (pushed, stack) -- skip BEFORE pushing!
  else if !pushed then
    (true, vPrev :: stack)
  else
    (true, stack)

/-- Simplified vertex/edge incidence graph for verifying `AddPath` rollback (#1089). -/
structure TriGraph where
  vertCount : Nat
  edges : Array (Nat × Nat)
  vertEdges : Array (List Nat) -- for each vertex, list of incident edge indices
  deriving Repr

/--
  Vertex-Edge Incidence Invariant: every edge in `edges` appears in both endpoints' `vertEdges`
  lists, and every edge index stored in any vertex's `vertEdges` list is in bounds.
-/
def TriGraph.incidenceValid (g : TriGraph) : Prop :=
  g.vertEdges.size = g.vertCount ∧
  (∀ ei : Nat, ei < g.edges.size →
    let (u, v) := g.edges[ei]!
    u < g.vertCount ∧ v < g.vertCount ∧
    ei ∈ g.vertEdges[u]! ∧ ei ∈ g.vertEdges[v]!) ∧
  (∀ v : Nat, v < g.vertCount → ∀ ei ∈ g.vertEdges[v]!, ei < g.edges.size)

/-- Fixed `AddPath` rollback (`allEdges.resize edge_cnt`, `allVertices.resize vert_cnt`) (#1089). -/
def rollbackPath (g : TriGraph) (prevVertCnt prevEdgeCnt : Nat) : TriGraph :=
  { vertCount := prevVertCnt
    edges := g.edges.extract 0 prevEdgeCnt
    vertEdges := g.vertEdges.extract 0 prevVertCnt }

/-! ## 5. Collinear Betweenness via DotProduct & HorizontalBetween (Fix T5) -/

def dot2 (p1 p2 p3 : Point64) : Int :=
  (p2.x - p1.x) * (p3.x - p2.x) + (p2.y - p1.y) * (p3.y - p2.y)

def isHorzBetween (res : TriEdge) (y l r : Int) : Bool :=
  res.vL.y == y && res.vR.y == y &&
  res.vL.x ≥ l && res.vR.x ≤ r &&
  (res.vL.x != l || res.vR.x != r)

end

end LeanQbe.T.Examples.Clipper2.Ref
