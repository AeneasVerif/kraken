/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Clipper2.Ref.Core
public import LeanQbe.T.Examples.Clipper2.Ref.Engine
public import LeanQbe.T.Examples.Clipper2.Ref.Triangulation
public import LeanQbe.T.Examples.Clipper2.Ref.TriangulationE2E

/-!
  LeanQbe.T.Examples.Clipper2.Ref.TriangulationPartition: Exact point-set triangle, polygon-ring,
  and `TriMesh` winding, interior-containment, zero-Steiner-point, and fixed-boundary-edge
  conformity specifications for Constrained Delaunay triangulation.

  Note on orientation sign: `Ref.Engine.edgeWindQ` uses Clipper2's y-down screen orientation
  (returning `-1` inside a positively oriented `cross2 > 0` triangle). `triEdgeWindQ` negates
  `edgeWindQ` so that positively oriented (`cross2 > 0`, `shoelace2 > 0`) triangles and simple
  polygons have winding `+1` in their strict interior and `0` in their exterior.

  Strictly `[P-Ref]`-clean (`0` theorems/lemmas, `0` `termination_by`, `0` `pub .eq_def`,
  `0` C0/Spec/Proof imports).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Clipper2.Ref

@[expose] public section

/-- Convert an integer `Point64` into an exact rational `PtQ`. -/
def triPtQ (p : Point64) : PtQ :=
  ⟨(p.x : Rat), (p.y : Rat)⟩

/--
  Standard mathematical CCW edge winding contribution of directed edge `a → b` at `q`,
  defined as `-edgeWindQ a b q` so that `cross2 > 0` polygons/triangles wind by `+1`.
-/
def triEdgeWindQ (a b q : PtQ) : Int :=
  -edgeWindQ a b q

/-- Exact winding number of directed triangle `(a, b, c)` at rational point `q`. -/
def triWindQ (a b c : Point64) (q : PtQ) : Int :=
  triEdgeWindQ (triPtQ a) (triPtQ b) q +
  triEdgeWindQ (triPtQ b) (triPtQ c) q +
  triEdgeWindQ (triPtQ c) (triPtQ a) q

/-- Strict open interior membership of rational point `q` in positively oriented `(a, b, c)`. -/
abbrev strictInTriQ (a b c : Point64) (q : PtQ) : Prop :=
  crossPtQ (triPtQ a) (triPtQ b) q > 0 ∧
  crossPtQ (triPtQ b) (triPtQ c) q > 0 ∧
  crossPtQ (triPtQ c) (triPtQ a) q > 0

/-- Sum of `triWindQ` over all triangles in mesh `m` at rational point `q`. -/
def meshWindQ (m : TriMesh) (q : PtQ) : Int :=
  m.tris.foldl (fun acc t =>
    acc + triWindQ m.verts[t.a]! m.verts[t.b]! m.verts[t.c]! q) 0

/-- Structural helper summing `triEdgeWindQ` around a non-empty index ring closing at `v0`. -/
def polyRingWindAux (pts : Array Point64) (v0 : Nat) (q : PtQ) : List Nat → Int
  | [] => 0
  | [last] => triEdgeWindQ (triPtQ pts[last]!) (triPtQ pts[v0]!) q
  | a :: b :: rest =>
    triEdgeWindQ (triPtQ pts[a]!) (triPtQ pts[b]!) q + polyRingWindAux pts v0 q (b :: rest)

/-- Exact CCW winding number of closed vertex-index ring `rem` over `pts` at rational point `q`. -/
def polyRingWindQ (pts : Array Point64) (rem : List Nat) (q : PtQ) : Int :=
  match rem with
  | [] => 0
  | [_] => 0
  | v0 :: rest => polyRingWindAux pts v0 q (v0 :: rest)

/-- Whether a `TriMesh` edge kind is fixed/constrained (non-loose: `.ascend` or `.descend`). -/
def triEdgeIsFixed (k : EdgeKind) : Bool :=
  k != .loose

/--
  Boundary-edge conformity: every polygon boundary segment `(i, (i + 1) % pts.size)` is realized
  by an in-bounds fixed (non-loose) edge of `m.edges`.
-/
def MeshHasBoundaryEdges (pts : Array Point64) (m : TriMesh) : Prop :=
  ∀ i, i < pts.size →
    ∃ ei, ei < m.edges.size ∧
      triEdgeIsFixed (m.edges[ei]!).kind = true ∧
      (m.edges[ei]!).hasEndpoints i ((i + 1) % pts.size)

/-- Zero Steiner points (`m.verts = pts`) and all triangle vertex indices in bounds. -/
def MeshVerticesSubset (pts : Array Point64) (m : TriMesh) : Prop :=
  m.verts = pts ∧
  ∀ ti, ti < m.tris.size →
    let t := m.tris[ti]!
    t.a < pts.size ∧ t.b < pts.size ∧ t.c < pts.size

/-- Rational point `q` does not lie on any of the three closed edges `[a, b], [b, c], [c, a]`. -/
def OffTriEdges (a b c : Point64) (q : PtQ) : Prop :=
  ptOnClosedSegQ q (triPtQ a) (triPtQ b) = false ∧
  ptOnClosedSegQ q (triPtQ b) (triPtQ c) = false ∧
  ptOnClosedSegQ q (triPtQ c) (triPtQ a) = false

/-- Rational point `q` does not lie on any closed triangle edge of mesh `m`. -/
def OffMeshEdges (m : TriMesh) (q : PtQ) : Prop :=
  ∀ ti, ti < m.tris.size →
    let t := m.tris[ti]!
    OffTriEdges m.verts[t.a]! m.verts[t.b]! m.verts[t.c]! q

/-- General position: `q` does not lie on any infinite line through two vertices of `pts`. -/
def OffAllVertexLines (pts : Array Point64) (q : PtQ) : Prop :=
  ∀ i j, i < pts.size → j < pts.size → i ≠ j →
    crossPtQ (triPtQ pts[i]!) (triPtQ pts[j]!) q ≠ 0

/-- Strict open interior membership of `q` in a positively oriented convex polygon `pts`. -/
def strictInConvexPolyQ (pts : Array Point64) (q : PtQ) : Prop :=
  ∀ i, i < pts.size →
    crossPtQ (triPtQ pts[i]!) (triPtQ pts[(i + 1) % pts.size]!) q > 0

/--
  Full ideal Constrained Delaunay triangulation specification for polygon `pts` and output
  mesh `m'`: valid conforming mesh, `pts.size - 2` positive triangles (`cross2 > 0`), exact area
  conservation (`shoelace2 pts`), 100% local Constrained Delaunay legality, zero Steiner points
  (`MeshVerticesSubset`), exact fixed boundary-edge conformity (`MeshHasBoundaryEdges`), exact
  unconditional winding conservation, pairwise disjoint open triangle interiors, zero exterior
  coverage, and exact unique interior coverage off mesh edges / vertex lines.
-/
def IdealTriangulationSpec (pts : Array Point64) (m' : TriMesh) : Prop :=
  triangulateEarAndForceLegal pts = some (m', []) ∧
  m'.valid ∧ m'.tris.size = pts.size - 2 ∧
  MeshVerticesSubset pts m' ∧ MeshHasBoundaryEdges pts m' ∧
  (∀ ti, ti < m'.tris.size →
    cross2 m'.verts[m'.tris[ti]!.a]! m'.verts[m'.tris[ti]!.b]!
      m'.verts[m'.tris[ti]!.c]! > 0) ∧
  meshArea2 m' = shoelace2 pts ∧ locallyDelaunayMesh m' ∧
  (∀ q : PtQ, meshWindQ m' q = polyRingWindQ pts (List.range pts.size) q) ∧
  (∀ q : PtQ,
    (polyRingWindQ pts (List.range pts.size) q ≤ 1 →
      ∀ ti tj, ti < m'.tris.size → tj < m'.tris.size → ti ≠ tj →
        ¬(strictInTriQ m'.verts[m'.tris[ti]!.a]! m'.verts[m'.tris[ti]!.b]!
            m'.verts[m'.tris[ti]!.c]! q ∧
          strictInTriQ m'.verts[m'.tris[tj]!.a]! m'.verts[m'.tris[tj]!.b]!
            m'.verts[m'.tris[tj]!.c]! q)) ∧
    (polyRingWindQ pts (List.range pts.size) q = 0 →
      ∀ ti, ti < m'.tris.size →
        ¬strictInTriQ m'.verts[m'.tris[ti]!.a]! m'.verts[m'.tris[ti]!.b]!
          m'.verts[m'.tris[ti]!.c]! q) ∧
    ((OffMeshEdges m' q ∨ OffAllVertexLines pts q) →
      (∀ ti, ti < m'.tris.size →
        let t := m'.tris[ti]!
        triWindQ m'.verts[t.a]! m'.verts[t.b]! m'.verts[t.c]! q =
          (if strictInTriQ m'.verts[t.a]! m'.verts[t.b]! m'.verts[t.c]! q then 1 else 0)) ∧
      (polyRingWindQ pts (List.range pts.size) q = 1 →
        ∃ ti, ti < m'.tris.size ∧
          strictInTriQ m'.verts[m'.tris[ti]!.a]! m'.verts[m'.tris[ti]!.b]!
            m'.verts[m'.tris[ti]!.c]! q ∧
          ∀ tj, tj < m'.tris.size →
            strictInTriQ m'.verts[m'.tris[tj]!.a]! m'.verts[m'.tris[tj]!.b]!
              m'.verts[m'.tris[tj]!.c]! q → tj = ti)))

end

end LeanQbe.T.Examples.Clipper2.Ref
