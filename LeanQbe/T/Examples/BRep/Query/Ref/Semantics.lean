/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Flint.Ref.Real
public import LeanQbe.T.Examples.BRep.Ref.Set3
public import LeanQbe.T.Examples.BRep.Query.Ref.Syntax

/-!
# Pure Point-Set `wp` / `Wp` Semantics Over `BRep.Ref.Set3` (`BRep/Query/Ref/Semantics.lean`)

Zero-Mathlib, `[P-Ref]`-pure (`0` theorems, `0` tactics, `0` C0/Spec/Proof imports)
point-set semantics for the first-order PHOAS geometry query language:
* `GTy.denote`: exact interpretation into `CReal`, `PUnit`, `×`, and `Set3`
  (with literal Leibniz equality on `CReal` and `Pt3`, and `SetEq3` on `.set`).
* Guarded `RealExpr.eval` / `RealExpr.WellDefined`, exact 2D predicate
  satisfaction `Pred2D.holds` (`orient2d`, circles, lines, halfspaces), and general
  0-D semi-algebraic polynomial system evaluation `PolyTerm`/`PolyExpr`/`SemiAlgIneq`/
  `PolySystem` over `gVecR.denote k`.
* Exact primitive 3D point sets (`BoxSet3Real`, `CylZSet3`, `ConeZSet3`,
  `SphereSet3`, `ExtrudePolyZSet3`).
* Subspace topology (`InteriorIn`, `ClosureIn`, `RegularizeIn`, `TouchSet`) over
  `PlaneSet` / `LineSet` / `SegmentSet`, plus `TopFaceOf`, `TouchLineOf`, `TouchFaceOf`.
* Recursive weakest-precondition `wp` and equivalent strictly-positive inductive `Wp`.
* Parameterized validity-domain contract `ValidAt`, `ValidDomain`, `PolyZeros`,
  and `BarrierOk`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.BRep.Query.Ref

open LeanQbe.T.Examples.Flint.Ref
open LeanQbe.T.Examples.BRep.Ref

@[expose] public section

/-! ## 1. Type Denotation & Guarded Scalar / 2D Predicate Semantics -/

/-- Exact mathematical denotation of first-order `GTy` types. -/
abbrev GTy.denote : GTy → Type
  | .real => CReal
  | .unit => PUnit
  | .pair a b => a.denote × b.denote
  | .set => Set3

/-- Evaluate a `RealExpr` over `CReal` (uses `cSqrt` for `.sqrt`). -/
def RealExpr.eval : RealExpr GTy.denote → CReal
  | .rat q => CReal.ofRat q
  | .var x => x
  | .fst p => p.1
  | .snd p => p.2
  | .add a b => a.eval + b.eval
  | .sub a b => a.eval - b.eval
  | .mul a b => a.eval * b.eval
  | .neg a => -a.eval
  | .sqrt a => cSqrt a.eval

/-- Domain guard for `RealExpr`: every `.sqrt` radicand must be non-negative. -/
def RealExpr.WellDefined : RealExpr GTy.denote → Prop
  | .rat _ => True
  | .var _ => True
  | .fst _ => True
  | .snd _ => True
  | .add a b => a.WellDefined ∧ b.WellDefined
  | .sub a b => a.WellDefined ∧ b.WellDefined
  | .mul a b => a.WellDefined ∧ b.WellDefined
  | .neg a => a.WellDefined
  | .sqrt a => a.WellDefined ∧ (0 : CReal) ≤ a.eval

/-- Evaluate a 2D point expression `(x, y)` in `CReal × CReal`. -/
def Pt2Expr.eval (p : Pt2Expr GTy.denote) : CReal × CReal :=
  (p.1.eval, p.2.eval)

/-- Domain guard for a 2D point expression. -/
def Pt2Expr.WellDefined (p : Pt2Expr GTy.denote) : Prop :=
  p.1.WellDefined ∧ p.2.WellDefined

/-- Exact 2D signed doubled area `det([q - p, r - p])`. -/
def orient2d (p q r : CReal × CReal) : CReal :=
  (q.1 - p.1) * (r.2 - p.2) - (q.2 - p.2) * (r.1 - p.1)

/-- Exact 2D dot product `(a - o) · (b - o)`. -/
def dot2dFrom (o a b : CReal × CReal) : CReal :=
  (a.1 - o.1) * (b.1 - o.1) + (a.2 - o.2) * (b.2 - o.2)

/-- Domain guard for a 2D constraint predicate. -/
def Pred2D.WellDefined : Pred2D GTy.denote → Prop
  | .lineEq a b c => a.WellDefined ∧ b.WellDefined ∧ c.WellDefined
  | .circleEq cx cy r =>
    cx.WellDefined ∧ cy.WellDefined ∧ r.WellDefined ∧ (0 : CReal) ≤ r.eval
  | .leftOf p q => p.WellDefined ∧ q.WellDefined
  | .rightOf p q => p.WellDefined ∧ q.WellDefined
  | .between p q => p.WellDefined ∧ q.WellDefined
  | .sameSide p q ref => p.WellDefined ∧ q.WellDefined ∧ ref.WellDefined
  | .halfspaceGt a b c => a.WellDefined ∧ b.WellDefined ∧ c.WellDefined
  | .halfspaceGe a b c => a.WellDefined ∧ b.WellDefined ∧ c.WellDefined
  | .halfspaceLt a b c => a.WellDefined ∧ b.WellDefined ∧ c.WellDefined
  | .halfspaceLe a b c => a.WellDefined ∧ b.WellDefined ∧ c.WellDefined

/-- Exact algebraic satisfaction of a 2D predicate at point `pt = (x, y)`. -/
def Pred2D.holds (c : Pred2D GTy.denote) (pt : CReal × CReal) : Prop :=
  c.WellDefined ∧
  match c with
  | .lineEq a b c0 =>
    a.eval * pt.1 + b.eval * pt.2 + c0.eval = (0 : CReal)
  | .circleEq cx cy r =>
    let dx := pt.1 - cx.eval
    let dy := pt.2 - cy.eval
    dx * dx + dy * dy = r.eval * r.eval
  | .leftOf p q =>
    (0 : CReal) < orient2d p.eval q.eval pt
  | .rightOf p q =>
    orient2d p.eval q.eval pt < (0 : CReal)
  | .between p q =>
    orient2d p.eval q.eval pt = (0 : CReal) ∧
    (0 : CReal) < dot2dFrom p.eval q.eval pt ∧
    (0 : CReal) < dot2dFrom q.eval p.eval pt
  | .sameSide p q ref =>
    (0 : CReal) < orient2d p.eval q.eval ref.eval * orient2d p.eval q.eval pt
  | .halfspaceGt a b c0 =>
    (0 : CReal) < a.eval * pt.1 + b.eval * pt.2 + c0.eval
  | .halfspaceGe a b c0 =>
    (0 : CReal) ≤ a.eval * pt.1 + b.eval * pt.2 + c0.eval
  | .halfspaceLt a b c0 =>
    a.eval * pt.1 + b.eval * pt.2 + c0.eval < (0 : CReal)
  | .halfspaceLe a b c0 =>
    a.eval * pt.1 + b.eval * pt.2 + c0.eval ≤ (0 : CReal)

/-- Simultaneous satisfaction of all 2D predicates in `cs` at `pt`. -/
def Pred2D.allHolds (cs : List (Pred2D GTy.denote)) (pt : CReal × CReal) : Prop :=
  ∀ c ∈ cs, c.holds pt

/-! ## 1b. General 0-D Semi-Algebraic Polynomial System Semantics (v0.2) -/

/-- Denotation alias for `gVecR k` (`PUnit` for `0`, `CReal × gVecR.denote k` for `k + 1`),
definitionally equal to `(gVecR k).denote`. -/
abbrev gVecR.denote (k : Nat) : Type := (gVecR k).denote

/-- Project the `i`-th real coordinate from a `gVecR.denote k` tuple. -/
def vecRGet : {k : Nat} → (gVecR k).denote → Fin k → CReal
  | 0, _, i => Fin.elim0 i
  | _ + 1, (x, _), ⟨0, _⟩ => x
  | _ + 1, (_, rest), ⟨i + 1, hi⟩ => vecRGet rest ⟨i, Nat.lt_of_succ_lt_succ hi⟩

/-- Build a `gVecR.denote k` tuple from a coordinate function `Fin k → CReal`. -/
def vecRBuild : {k : Nat} → (Fin k → CReal) → (gVecR k).denote
  | 0, _ => PUnit.unit
  | _ + 1, f => (f ⟨0, Nat.zero_lt_succ _⟩, vecRBuild fun i => f i.succ)

/-- Exact natural-number exponentiation over `CReal` via repeated multiplication. -/
def cRealPow (x : CReal) : Nat → CReal
  | 0 => (1 : CReal)
  | n + 1 => x * cRealPow x n

/-- Exact evaluation of a monomial exponent list `∏ (i, e) ∈ exps, (vecRGet xs i)^e`. -/
def monomialEval {k : Nat} (exps : List (Fin k × Nat)) (xs : (gVecR k).denote) : CReal :=
  match exps with
  | [] => (1 : CReal)
  | (i, e) :: rest => cRealPow (vecRGet xs i) e * monomialEval rest xs

/-- Domain guard for a polynomial term: its coefficient expression is well-defined. -/
def PolyTerm.WellDefined {k : Nat} (t : PolyTerm GTy.denote k) : Prop :=
  t.coeff.WellDefined

/-- Domain guard for a multivariate polynomial expression. -/
def PolyExpr.WellDefined {k : Nat} (p : PolyExpr GTy.denote k) : Prop :=
  ∀ t ∈ p, t.WellDefined

/-- Domain guard for a semi-algebraic inequality. -/
def SemiAlgIneq.WellDefined {k : Nat} (iq : SemiAlgIneq GTy.denote k) : Prop :=
  PolyExpr.WellDefined iq.poly

/-- Domain guard for a polynomial system: every equation and inequality is well-defined. -/
def PolySystem.WellDefined {k : Nat} (sys : PolySystem GTy.denote k) : Prop :=
  (∀ eq ∈ sys.eqs, PolyExpr.WellDefined eq) ∧
  (∀ iq ∈ sys.ineqs, iq.WellDefined)

/-- Exact evaluation of a single polynomial term `t.coeff.eval * ∏ x_i^e`. -/
def PolyTerm.eval {k : Nat} (t : PolyTerm GTy.denote k) (xs : (gVecR k).denote) : CReal :=
  t.coeff.eval * monomialEval t.exps xs

/-- Exact evaluation of a multivariate polynomial `∑ t ∈ p, t.eval xs`. -/
def PolyExpr.eval {k : Nat} : PolyExpr GTy.denote k → (gVecR k).denote → CReal
  | [], _ => (0 : CReal)
  | t :: rest, xs => t.eval xs + PolyExpr.eval rest xs

/-- Sign predicate for a semi-algebraic inequality kind on a real value `v : CReal`. -/
def IneqKind.holds : IneqKind → CReal → Prop
  | .gt, v => (0 : CReal) < v
  | .ge, v => (0 : CReal) ≤ v
  | .ne, v => v ≠ (0 : CReal)

/-- Exact satisfaction of a single semi-algebraic inequality at `xs`. -/
def SemiAlgIneq.holds {k : Nat} (iq : SemiAlgIneq GTy.denote k)
    (xs : (gVecR k).denote) : Prop :=
  iq.WellDefined ∧ iq.kind.holds (PolyExpr.eval iq.poly xs)

/-- Exact satisfaction of a general 0-D semi-algebraic polynomial system at `xs`. -/
def PolySystem.holds {k : Nat} (sys : PolySystem GTy.denote k)
    (xs : (gVecR k).denote) : Prop :=
  sys.WellDefined ∧
  (∀ eq ∈ sys.eqs, PolyExpr.eval eq xs = (0 : CReal)) ∧
  (∀ iq ∈ sys.ineqs, iq.holds xs)

/-! ## 2. Exact 3D Primitive Solid Point Sets (`Set3`) -/

/-- Closed axis-aligned box `[x0, x1] × [y0, y1] × [z0, z1]` over `CReal³`. -/
def BoxSet3Real (x0 y0 z0 x1 y1 z1 : CReal) : Set3 :=
  fun p =>
    x0 ≤ p.1 ∧ p.1 ≤ x1 ∧
    y0 ≤ p.2.1 ∧ p.2.1 ≤ y1 ∧
    z0 ≤ p.2.2 ∧ p.2.2 ≤ z1

/-- Closed right circular cylinder along Z: `(x - cx)^2 + (y - cy)^2 ≤ r^2`, `z ∈ [z0, z1]`. -/
def CylZSet3 (cx cy r z0 z1 : CReal) : Set3 :=
  fun p =>
    let dx := p.1 - cx
    let dy := p.2.1 - cy
    dx * dx + dy * dy ≤ r * r ∧ z0 ≤ p.2.2 ∧ p.2.2 ≤ z1

/-- Closed right circular cone / countersink frustum along Z with radius `r0` at `z0`
and `r1` at `z1` (`z0 < z1`, `r0 ≥ 0`, `r1 ≥ 0`, `r0 + r1 > 0`). Uses exact polynomial
form `h^2 * ((x - cx)^2 + (y - cy)^2) ≤ (r0*(z1 - z) + r1*(z - z0))^2` (zero division). -/
def ConeZSet3 (cx cy r0 r1 z0 z1 : CReal) : Set3 :=
  fun p =>
    let h := z1 - z0
    let dx := p.1 - cx
    let dy := p.2.1 - cy
    let rz := r0 * (z1 - p.2.2) + r1 * (p.2.2 - z0)
    h * h * (dx * dx + dy * dy) ≤ rz * rz ∧ z0 ≤ p.2.2 ∧ p.2.2 ≤ z1

/-- Closed Euclidean ball `distSq (cx, cy, cz) p ≤ r^2`. -/
def SphereSet3 (cx cy cz r : CReal) : Set3 :=
  fun p => distSq (cx, cy, cz) p ≤ r * r

/-- Auxiliary closed-ring edge builder for a 2D polygon vertex list. -/
def polyClosedEdgesAux {α : Type} (first : α) : List α → List (α × α)
  | [] => []
  | [last] => [(last, first)]
  | a :: b :: rest => (a, b) :: polyClosedEdgesAux first (b :: rest)

/-- Closed polygon edge ring `[(v_0, v_1), ..., (v_{n-1}, v_0)]`. -/
def polyClosedEdges {α : Type} : List α → List (α × α)
  | [] => []
  | a :: rest => polyClosedEdgesAux a (a :: rest)

/-- Exact signed `+X` ray crossing increment `dw ∈ {-1, 0, +1}` of edge `(a, b)` at `p`. -/
def EdgeCross2D (a b p : CReal × CReal) (dw : Int) : Prop :=
  (a.2 ≤ p.2 ∧ p.2 < b.2 ∧ (0 : CReal) < orient2d a b p ∧ dw = 1) ∨
  (b.2 ≤ p.2 ∧ p.2 < a.2 ∧ orient2d a b p < (0 : CReal) ∧ dw = -1) ∨
  (¬ (a.2 ≤ p.2 ∧ p.2 < b.2 ∧ (0 : CReal) < orient2d a b p) ∧
   ¬ (b.2 ≤ p.2 ∧ p.2 < a.2 ∧ orient2d a b p < (0 : CReal)) ∧ dw = 0)

/-- Exact winding-number relation across a list of directed 2D edges. -/
def PolyEdgesWinding (edges : List ((CReal × CReal) × (CReal × CReal)))
    (p : CReal × CReal) (w : Int) : Prop :=
  match edges with
  | [] => w = 0
  | (a, b) :: rest =>
    ∃ dw w' : Int, EdgeCross2D a b p dw ∧ PolyEdgesWinding rest p w' ∧ w = dw + w'

/-- Non-zero winding interior predicate for a simple 2D polygon. -/
def InPoly2DWinding (verts : List (CReal × CReal)) (p : CReal × CReal) : Prop :=
  ∃ w : Int, PolyEdgesWinding (polyClosedEdges verts) p w ∧ w ≠ 0

/-- Exact regularized Z-extrusion of a 2D polygon `verts` across `[z0, z1]`. -/
def ExtrudePolyZSet3 (verts : List (CReal × CReal)) (z0 z1 : CReal) : Set3 :=
  Regularize (fun p => InPoly2DWinding verts (p.1, p.2.1) ∧ z0 < p.2.2 ∧ p.2.2 < z1)

/-- Iterated regularized union over a finite list of 3D point sets. -/
def regUnionList : List Set3 → Set3
  | [] => fun _ => False
  | S :: rest => RegUnion S (regUnionList rest)

/-! ## 3. Subspace Topology & Contact / Extreme-Face Queries -/

/-- Subspace interior of `S` relative to carrier set `U ⊆ ℝ³`. -/
def InteriorIn (U S : Set3) : Set3 :=
  fun p => U p ∧ ∃ r : CReal, (0 : CReal) < r ∧ ∀ q : Pt3, Ball p r q → U q → S q

/-- Subspace closure of `S` relative to carrier set `U ⊆ ℝ³`. -/
def ClosureIn (U S : Set3) : Set3 :=
  fun p => U p ∧ ∀ r : CReal, (0 : CReal) < r → ∃ q : Pt3, Ball p r q ∧ U q ∧ S q

/-- Subspace regularization `cl_U(int_U(S))`, preserving lower-dimensional 2D faces & 1D lines. -/
def RegularizeIn (U S : Set3) : Set3 :=
  ClosureIn U (InteriorIn U S)

/-- Subspace-regularized contact locus of `∂A ∩ ∂B` inside carrier `U`. -/
def TouchSet (U A B : Set3) : Set3 :=
  RegularizeIn U (fun p => Boundary A p ∧ Boundary B p)

/-- Affine plane `{ (x, y, z) | nx*x + ny*y + nz*z = d }`. -/
def PlaneSet (nx ny nz d : CReal) : Set3 :=
  fun p => nx * p.1 + ny * p.2.1 + nz * p.2.2 = d

/-- Affine line passing through `p0` and `p1`. -/
def LineSet (p0 p1 : Pt3) : Set3 :=
  fun p => ∃ t : CReal,
    p.1 = p0.1 + t * (p1.1 - p0.1) ∧
    p.2.1 = p0.2.1 + t * (p1.2.1 - p0.2.1) ∧
    p.2.2 = p0.2.2 + t * (p1.2.2 - p0.2.2)

/-- Closed line segment `[p0, p1]`. -/
def SegmentSet (p0 p1 : Pt3) : Set3 :=
  fun p => ∃ t : CReal, (0 : CReal) ≤ t ∧ t ≤ (1 : CReal) ∧
    p.1 = p0.1 + t * (p1.1 - p0.1) ∧
    p.2.1 = p0.2.1 + t * (p1.2.1 - p0.2.1) ∧
    p.2.2 = p0.2.2 + t * (p1.2.2 - p0.2.2)

/-- Canonical lexicographic strict order on `Pt3` breaking `(p0, p1)` / `(p1, p0)` symmetry. -/
def Pt3LexLt (p q : Pt3) : Prop :=
  p.1 < q.1 ∨
  (p.1 = q.1 ∧ p.2.1 < q.2.1) ∨
  (p.1 = q.1 ∧ p.2.1 = q.2.1 ∧ p.2.2 < q.2.2)

/-- Unit outward axis direction vector for `Dir3`. -/
def Dir3.vec : Dir3 → Pt3
  | .posX => (1, 0, 0)
  | .negX => (-1, 0, 0)
  | .posY => (0, 1, 0)
  | .negY => (0, -1, 0)
  | .posZ => (0, 0, 1)
  | .negZ => (0, 0, -1)

/-- Signed coordinate projection of `p` along `dir`. -/
def Dir3.proj (dir : Dir3) (p : Pt3) : CReal :=
  let v := dir.vec
  v.1 * p.1 + v.2.1 * p.2.1 + v.2.2 * p.2.2

/-- `F` is the maximal supporting planar face of `A` in direction `dir`:
there is a supporting plane `v · p = d` bounding `A` from above (`∀ p ∈ A, v · p ≤ d`),
with non-empty 2D subspace interior in `∂A`, and `F = RegularizeIn plane (∂A)`. -/
def TopFaceOf (dir : Dir3) (A F : Set3) : Prop :=
  let v := dir.vec
  ∃ d : CReal,
    (∀ p : Pt3, A p → dir.proj p ≤ d) ∧
    SetEq3 F (RegularizeIn (PlaneSet v.1 v.2.1 v.2.2 d) (Boundary A)) ∧
    ∃ p : Pt3, InteriorIn (PlaneSet v.1 v.2.1 v.2.2 d) (Boundary A) p

/-- `seg = (p0, p1)` is a canonically oriented non-degenerate 1D tangency / contact segment
between `A` and `B` along its supporting line `LineSet p0 p1`. -/
def TouchLineOf (A B : Set3) (seg : Pt3 × Pt3) : Prop :=
  let p0 := seg.1
  let p1 := seg.2
  Pt3LexLt p0 p1 ∧
  SetEq3 (TouchSet (LineSet p0 p1) A B) (SegmentSet p0 p1) ∧
  ∃ p : Pt3, InteriorIn (LineSet p0 p1) (fun q => Boundary A q ∧ Boundary B q) p

/-- `F` is a non-degenerate 2D coplanar contact face between `A` and `B` on some supporting
plane `PlaneSet nx ny nz d`. -/
def TouchFaceOf (A B F : Set3) : Prop :=
  ∃ nx ny nz d : CReal,
    nx * nx + ny * ny + nz * nz ≠ (0 : CReal) ∧
    SetEq3 F (TouchSet (PlaneSet nx ny nz d) A B) ∧
    ∃ p : Pt3, InteriorIn (PlaneSet nx ny nz d) (fun q => Boundary A q ∧ Boundary B q) p

/-! ## 4. Recursive Weakest-Precondition (`wp`) & Strictly-Positive Inductive (`Wp`) -/

/-- Sequence a continuation-style predicate transformer across a finite list of inputs. -/
def seqWp {α β : Type} (step : α → (β → Prop) → Prop) :
    List α → (List β → Prop) → Prop
  | [], Q => Q []
  | x :: xs, Q => step x (fun y => seqWp step xs (fun ys => Q (y :: ys)))

mutual
  /-- Recursive weakest-precondition semantics of `GExpr GTy.denote t`. -/
  def wp {t : GTy} : GExpr GTy.denote t → (t.denote → Prop) → Prop
    | .var x, Q => Q x
    | .litRat q, Q => Q (CReal.ofRat q)
    | .unitVal, Q => Q PUnit.unit
    | .mkPair e1 e2, Q => wp e1 (fun v1 => wp e2 (fun v2 => Q (v1, v2)))
    | .fst e, Q => wp e (fun p => Q p.1)
    | .snd e, Q => wp e (fun p => Q p.2)
    | .addR a b, Q => wp a (fun x => wp b (fun y => Q (x + y)))
    | .subR a b, Q => wp a (fun x => wp b (fun y => Q (x - y)))
    | .mulR a b, Q => wp a (fun x => wp b (fun y => Q (x * y)))
    | .negR a, Q => wp a (fun x => Q (-x))
    | .letIn e1 k, Q => wp e1 (fun v => wp (k v) Q)
    | .box3 x0 y0 z0 x1 y1 z1, Q =>
      x0.WellDefined ∧ y0.WellDefined ∧ z0.WellDefined ∧
      x1.WellDefined ∧ y1.WellDefined ∧ z1.WellDefined ∧
      x0.eval < x1.eval ∧ y0.eval < y1.eval ∧ z0.eval < z1.eval ∧
      Q (BoxSet3Real x0.eval y0.eval z0.eval x1.eval y1.eval z1.eval)
    | .cylZ cx cy r z0 z1, Q =>
      cx.WellDefined ∧ cy.WellDefined ∧ r.WellDefined ∧
      z0.WellDefined ∧ z1.WellDefined ∧
      (0 : CReal) < r.eval ∧ z0.eval < z1.eval ∧
      Q (CylZSet3 cx.eval cy.eval r.eval z0.eval z1.eval)
    | .coneZ cx cy r0 r1 z0 z1, Q =>
      cx.WellDefined ∧ cy.WellDefined ∧ r0.WellDefined ∧ r1.WellDefined ∧
      z0.WellDefined ∧ z1.WellDefined ∧
      (0 : CReal) ≤ r0.eval ∧ (0 : CReal) ≤ r1.eval ∧
      (0 : CReal) < r0.eval + r1.eval ∧ z0.eval < z1.eval ∧
      Q (ConeZSet3 cx.eval cy.eval r0.eval r1.eval z0.eval z1.eval)
    | .sphere cx cy cz r, Q =>
      cx.WellDefined ∧ cy.WellDefined ∧ cz.WellDefined ∧ r.WellDefined ∧
      (0 : CReal) < r.eval ∧
      Q (SphereSet3 cx.eval cy.eval cz.eval r.eval)
    | .extrudePolyZ verts z0 z1, Q =>
      (∀ v ∈ verts, v.WellDefined) ∧ 3 ≤ verts.length ∧
      z0.WellDefined ∧ z1.WellDefined ∧ z0.eval < z1.eval ∧
      Q (ExtrudePolyZSet3 (verts.map Pt2Expr.eval) z0.eval z1.eval)
    | .csg op a b, Q =>
      wp a (fun A => wp b (fun B => Q (RegOp op A B)))
    | .unionAll xs, Q =>
      wpSetList xs (fun sets => Q (regUnionList sets))
    | .thePoint2D cs k, Q =>
      ∃ p : CReal × CReal,
        Pred2D.allHolds cs p ∧
        (∀ q : CReal × CReal, Pred2D.allHolds cs q → q = p) ∧
        wp (k p) Q
    | .forEachPoint2D cs body, Q =>
      ∃ pts : List (CReal × CReal),
        pts.Nodup ∧
        (∀ p : CReal × CReal, p ∈ pts ↔ Pred2D.allHolds cs p) ∧
        seqWp (fun p R => wp (body p) R) pts (fun sets => Q (regUnionList sets))
    | .theSolve (k := k) sys kCont, Q =>
      ∃ xs : (gVecR k).denote,
        sys.holds xs ∧
        (∀ ys : (gVecR k).denote, sys.holds ys → ys = xs) ∧
        wp (kCont xs) Q
    | .forEachSolve (k := k) sys body, Q =>
      ∃ sols : List (gVecR k).denote,
        sols.Nodup ∧
        (∀ xs : (gVecR k).denote, xs ∈ sols ↔ sys.holds xs) ∧
        seqWp (fun xs R => wp (body xs) R) sols (fun sets => Q (regUnionList sets))
    | .theTouchLine a b k, Q =>
      wp a (fun A => wp b (fun B =>
        ∃ seg : Pt3 × Pt3,
          TouchLineOf A B seg ∧
          (∀ seg' : Pt3 × Pt3, TouchLineOf A B seg' → seg' = seg) ∧
          wp (k seg) Q))
    | .theTouchFace a b k, Q =>
      wp a (fun A => wp b (fun B =>
        ∃ F : Set3,
          TouchFaceOf A B F ∧
          (∀ F' : Set3, TouchFaceOf A B F' → SetEq3 F' F) ∧
          wp (k F) Q))
    | .topFace dir s k, Q =>
      wp s (fun S =>
        ∃ F : Set3,
          TopFaceOf dir S F ∧
          (∀ F' : Set3, TopFaceOf dir S F' → SetEq3 F' F) ∧
          wp (k F) Q)

  /-- List-sequenced helper for `wp (.unionAll xs) Q`. -/
  def wpSetList : List (GExpr GTy.denote .set) → (List Set3 → Prop) → Prop
    | [], Q => Q []
    | e :: rest, Q => wp e (fun S => wpSetList rest (fun Ss => Q (S :: Ss)))
end

mutual
  /-- Strictly-positive inductive weakest-precondition relation equivalent to `wp`. -/
  inductive Wp : {t : GTy} → GExpr GTy.denote t → (t.denote → Prop) → Prop where
    | var {t : GTy} {x : t.denote} {Q : t.denote → Prop} :
        Q x → Wp (.var x) Q
    | litRat {q : Rat} {Q : CReal → Prop} :
        Q (CReal.ofRat q) → Wp (.litRat q) Q
    | unitVal {Q : PUnit → Prop} :
        Q PUnit.unit → Wp .unitVal Q
    | mkPair {a b : GTy} {e1 : GExpr GTy.denote a} {e2 : GExpr GTy.denote b}
        {R : a.denote → Prop} {Q : a.denote × b.denote → Prop} :
        Wp e1 R →
        (∀ v1 : a.denote, R v1 → Wp e2 (fun v2 => Q (v1, v2))) →
        Wp (.mkPair e1 e2) Q
    | fst {a b : GTy} {e : GExpr GTy.denote (GTy.pair a b)} {Q : a.denote → Prop} :
        Wp e (fun p => Q p.1) → Wp (.fst e) Q
    | snd {a b : GTy} {e : GExpr GTy.denote (GTy.pair a b)} {Q : b.denote → Prop} :
        Wp e (fun p => Q p.2) → Wp (.snd e) Q
    | addR {a b : GExpr GTy.denote .real} {R Q : CReal → Prop} :
        Wp a R →
        (∀ x : CReal, R x → Wp b (fun y => Q (x + y))) →
        Wp (.addR a b) Q
    | subR {a b : GExpr GTy.denote .real} {R Q : CReal → Prop} :
        Wp a R →
        (∀ x : CReal, R x → Wp b (fun y => Q (x - y))) →
        Wp (.subR a b) Q
    | mulR {a b : GExpr GTy.denote .real} {R Q : CReal → Prop} :
        Wp a R →
        (∀ x : CReal, R x → Wp b (fun y => Q (x * y))) →
        Wp (.mulR a b) Q
    | negR {a : GExpr GTy.denote .real} {Q : CReal → Prop} :
        Wp a (fun x => Q (-x)) → Wp (.negR a) Q
    | letIn {a b : GTy} {e1 : GExpr GTy.denote a} {k : a.denote → GExpr GTy.denote b}
        {R : a.denote → Prop} {Q : b.denote → Prop} :
        Wp e1 R →
        (∀ v : a.denote, R v → Wp (k v) Q) →
        Wp (.letIn e1 k) Q
    | box3 {x0 y0 z0 x1 y1 z1 : RealExpr GTy.denote} {Q : Set3 → Prop} :
        x0.WellDefined → y0.WellDefined → z0.WellDefined →
        x1.WellDefined → y1.WellDefined → z1.WellDefined →
        x0.eval < x1.eval → y0.eval < y1.eval → z0.eval < z1.eval →
        Q (BoxSet3Real x0.eval y0.eval z0.eval x1.eval y1.eval z1.eval) →
        Wp (.box3 x0 y0 z0 x1 y1 z1) Q
    | cylZ {cx cy r z0 z1 : RealExpr GTy.denote} {Q : Set3 → Prop} :
        cx.WellDefined → cy.WellDefined → r.WellDefined →
        z0.WellDefined → z1.WellDefined →
        (0 : CReal) < r.eval → z0.eval < z1.eval →
        Q (CylZSet3 cx.eval cy.eval r.eval z0.eval z1.eval) →
        Wp (.cylZ cx cy r z0 z1) Q
    | coneZ {cx cy r0 r1 z0 z1 : RealExpr GTy.denote} {Q : Set3 → Prop} :
        cx.WellDefined → cy.WellDefined → r0.WellDefined → r1.WellDefined →
        z0.WellDefined → z1.WellDefined →
        (0 : CReal) ≤ r0.eval → (0 : CReal) ≤ r1.eval →
        (0 : CReal) < r0.eval + r1.eval → z0.eval < z1.eval →
        Q (ConeZSet3 cx.eval cy.eval r0.eval r1.eval z0.eval z1.eval) →
        Wp (.coneZ cx cy r0 r1 z0 z1) Q
    | sphere {cx cy cz r : RealExpr GTy.denote} {Q : Set3 → Prop} :
        cx.WellDefined → cy.WellDefined → cz.WellDefined → r.WellDefined →
        (0 : CReal) < r.eval →
        Q (SphereSet3 cx.eval cy.eval cz.eval r.eval) →
        Wp (.sphere cx cy cz r) Q
    | extrudePolyZ {verts : List (Pt2Expr GTy.denote)} {z0 z1 : RealExpr GTy.denote}
        {Q : Set3 → Prop} :
        (∀ v ∈ verts, v.WellDefined) → 3 ≤ verts.length →
        z0.WellDefined → z1.WellDefined → z0.eval < z1.eval →
        Q (ExtrudePolyZSet3 (verts.map Pt2Expr.eval) z0.eval z1.eval) →
        Wp (.extrudePolyZ verts z0 z1) Q
    | csg {op : BoolOp} {a b : GExpr GTy.denote .set} {RA Q : Set3 → Prop} :
        Wp a RA →
        (∀ A : Set3, RA A → Wp b (fun B => Q (RegOp op A B))) →
        Wp (.csg op a b) Q
    | unionAll {xs : List (GExpr GTy.denote .set)} {Q : Set3 → Prop} :
        WpSetList xs (fun sets => Q (regUnionList sets)) →
        Wp (.unionAll xs) Q
    | thePoint2D {b : GTy} {cs : List (Pred2D GTy.denote)}
        {k : CReal × CReal → GExpr GTy.denote b} {Q : b.denote → Prop}
        (p : CReal × CReal) :
        Pred2D.allHolds cs p →
        (∀ q : CReal × CReal, Pred2D.allHolds cs q → q = p) →
        Wp (k p) Q →
        Wp (.thePoint2D cs k) Q
    | forEachPoint2D {cs : List (Pred2D GTy.denote)}
        {body : CReal × CReal → GExpr GTy.denote .set} {Q : Set3 → Prop}
        (pts : List (CReal × CReal)) :
        pts.Nodup →
        (∀ p : CReal × CReal, p ∈ pts ↔ Pred2D.allHolds cs p) →
        WpForEach pts body (fun sets => Q (regUnionList sets)) →
        Wp (.forEachPoint2D cs body) Q
    | theSolve {k : Nat} {b : GTy} {sys : PolySystem GTy.denote k}
        {kCont : (gVecR k).denote → GExpr GTy.denote b} {Q : b.denote → Prop}
        (xs : (gVecR k).denote) :
        sys.holds xs →
        (∀ ys : (gVecR k).denote, sys.holds ys → ys = xs) →
        Wp (kCont xs) Q →
        Wp (.theSolve sys kCont) Q
    | forEachSolve {k : Nat} {sys : PolySystem GTy.denote k}
        {body : (gVecR k).denote → GExpr GTy.denote .set} {Q : Set3 → Prop}
        (sols : List (gVecR k).denote) :
        sols.Nodup →
        (∀ xs : (gVecR k).denote, xs ∈ sols ↔ sys.holds xs) →
        WpForEachSolve sols body (fun sets => Q (regUnionList sets)) →
        Wp (.forEachSolve sys body) Q
    | theTouchLine {a b : GExpr GTy.denote .set} {c : GTy}
        {k : Pt3 × Pt3 → GExpr GTy.denote c}
        {RA : Set3 → Prop} {RB : Set3 → Set3 → Prop} {Q : c.denote → Prop} :
        Wp a RA →
        (∀ A : Set3, RA A → Wp b (RB A)) →
        (∀ A B : Set3, RA A → RB A B →
          ∃ seg : Pt3 × Pt3,
            TouchLineOf A B seg ∧
            (∀ seg' : Pt3 × Pt3, TouchLineOf A B seg' → seg' = seg)) →
        (∀ A B : Set3, ∀ seg : Pt3 × Pt3,
          RA A → RB A B → TouchLineOf A B seg → Wp (k seg) Q) →
        Wp (.theTouchLine a b k) Q
    | theTouchFace {a b : GExpr GTy.denote .set} {c : GTy}
        {k : Set3 → GExpr GTy.denote c}
        {RA : Set3 → Prop} {RB : Set3 → Set3 → Prop} {Q : c.denote → Prop} :
        Wp a RA →
        (∀ A : Set3, RA A → Wp b (RB A)) →
        (∀ A B : Set3, RA A → RB A B →
          ∃ F : Set3,
            TouchFaceOf A B F ∧
            (∀ F' : Set3, TouchFaceOf A B F' → SetEq3 F' F)) →
        (∀ A B F : Set3,
          RA A → RB A B → TouchFaceOf A B F → Wp (k F) Q) →
        Wp (.theTouchFace a b k) Q
    | topFace {dir : Dir3} {s : GExpr GTy.denote .set} {c : GTy}
        {k : Set3 → GExpr GTy.denote c}
        {RS : Set3 → Prop} {Q : c.denote → Prop} :
        Wp s RS →
        (∀ S : Set3, RS S →
          ∃ F : Set3,
            TopFaceOf dir S F ∧
            (∀ F' : Set3, TopFaceOf dir S F' → SetEq3 F' F)) →
        (∀ S F : Set3,
          RS S → TopFaceOf dir S F → Wp (k F) Q) →
        Wp (.topFace dir s k) Q

  /-- Inductive list sequencer for `Wp (.unionAll xs) Q`. -/
  inductive WpSetList : List (GExpr GTy.denote .set) → (List Set3 → Prop) → Prop where
    | nil {Q : List Set3 → Prop} : Q [] → WpSetList [] Q
    | cons {e : GExpr GTy.denote .set} {rest : List (GExpr GTy.denote .set)}
        {R : Set3 → Prop} {Q : List Set3 → Prop} :
        Wp e R →
        (∀ S : Set3, R S → WpSetList rest (fun Ss => Q (S :: Ss))) →
        WpSetList (e :: rest) Q

  /-- Inductive point-list sequencer for `Wp (.forEachPoint2D cs body) Q`. -/
  inductive WpForEach :
      List (CReal × CReal) → (CReal × CReal → GExpr GTy.denote .set) →
      (List Set3 → Prop) → Prop where
    | nil {body : CReal × CReal → GExpr GTy.denote .set} {Q : List Set3 → Prop} :
        Q [] → WpForEach [] body Q
    | cons {p : CReal × CReal} {ps : List (CReal × CReal)}
        {body : CReal × CReal → GExpr GTy.denote .set}
        {R : Set3 → Prop} {Q : List Set3 → Prop} :
        Wp (body p) R →
        (∀ S : Set3, R S → WpForEach ps body (fun Ss => Q (S :: Ss))) →
        WpForEach (p :: ps) body Q

  /-- Inductive tuple-list sequencer for `Wp (.forEachSolve sys body) Q`. -/
  inductive WpForEachSolve :
      {k : Nat} → List (gVecR k).denote → ((gVecR k).denote → GExpr GTy.denote .set) →
      (List Set3 → Prop) → Prop where
    | nil {k : Nat} {body : (gVecR k).denote → GExpr GTy.denote .set}
        {Q : List Set3 → Prop} :
        Q [] → WpForEachSolve (k := k) [] body Q
    | cons {k : Nat} {xs : (gVecR k).denote} {xss : List (gVecR k).denote}
        {body : (gVecR k).denote → GExpr GTy.denote .set}
        {R : Set3 → Prop} {Q : List Set3 → Prop} :
        Wp (body xs) R →
        (∀ S : Set3, R S → WpForEachSolve xss body (fun Ss => Q (S :: Ss))) →
        WpForEachSolve (xs :: xss) body Q
end

/-! ## 5. Parameterized 1D Validity Domain (`ValidAt`, `ValidDomain`, `BarrierOk`) -/

/-- Exact Horner evaluation of little-endian integer polynomial `[c_0, ..., c_d]` at `x`. -/
def evalZPolyReal : List Int → CReal → CReal
  | [], _ => (0 : CReal)
  | c :: cs, x => CReal.ofRat (c : Rat) + x * evalZPolyReal cs x

/-- `p` is a real zero of at least one barrier polynomial factor in `polys`. -/
def PolyZeros (polys : List (List Int)) (p : CReal) : Prop :=
  ∃ f ∈ polys, evalZPolyReal f p = (0 : CReal)

/-- Parametric program `prog` is valid at parameter `p : CReal` iff it succeeds (no failed
unique query or domain guard) and produces a solid with non-empty 3D interior. -/
def ValidAt (prog : CReal → GExpr GTy.denote .set) (p : CReal) : Prop :=
  wp (prog p) (fun S => ∃ x : Pt3, Interior S x)

/-- Validity predicate `ValidDomain prog : CReal → Prop` (alias of `ValidAt prog`). -/
def ValidDomain (prog : CReal → GExpr GTy.denote .set) : CReal → Prop :=
  ValidAt prog

/-- Barrier-polynomial soundness invariant: `ValidAt prog` is truth-invariant across every
closed interval `[a, b]` disjoint from `PolyZeros polys`. -/
def BarrierOk (polys : List (List Int))
    (prog : CReal → GExpr GTy.denote .set) : Prop :=
  ∀ a b : CReal, a < b →
    (∀ x : CReal, a ≤ x → x ≤ b → ¬ PolyZeros polys x) →
    (ValidAt prog a ↔ ValidAt prog b)

end

end LeanQbe.T.Examples.BRep.Query.Ref
