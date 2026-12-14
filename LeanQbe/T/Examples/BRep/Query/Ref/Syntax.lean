/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Init.Data.Rat.Basic
public import LeanQbe.T.Examples.BRep.Ref.Set3
public import LeanQbe.T.Examples.Flint.Ref.Poly

/-!
# First-Order PHOAS Geometry Query Syntax (`BRep/Query/Ref/Syntax.lean`)

Zero-Mathlib, `[P-Ref]`-pure (`0` theorems, `0` tactics, `0` C0/Spec/Proof imports)
first-order Parametric Higher-Order Abstract Syntax (PHOAS) for exact constructive
B-Rep CAD queries:
* 4-constructor first-order type universe `GTy` (`real`, `unit`, `pair`, `set` — no
  `arrow`, keeping `Wp` strictly positive) with definitional aliases `gPt2`, `gPt3`,
  `gSet3`, `gFrame`, and `gLineSeg`.
* Exact algebraic scalar AST `RealExpr V` (rationals, variables, pair projections,
  field ring ops, and guarded `sqrt`) and coordinate-free 2D predicates `Pred2D V` /
  `Constraint2D V` (`lineEq`, `circleEq`, `leftOf`, `rightOf`, `between`, `sameSide`,
  `halfspace{Gt,Ge,Lt,Le}`).
* Core PHOAS program AST `GExpr V t` covering pure values, sequencing (`letIn`),
  exact 3D primitives (`box3`, `cylZ`, `coneZ`, `sphere`, `extrudePolyZ`), exact
  regularized CSG (`csg`, `unionAll`), fail-closed unique/enumerative 2D algebraic
  constraint queries (`thePoint2D`, `forEachPoint2D`), and subspace-regularized
  topological contact queries (`theTouchLine`, `theTouchFace`, `topFace`).
* Parameterized 1D validity query descriptor `ValidRangeQuery` carrying explicit
  barrier polynomial factors `List (List Int)`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.BRep.Query.Ref

open LeanQbe.T.Examples.BRep.Ref
open LeanQbe.T.Examples.Flint.Ref

@[expose] public section

/-! ## 1. First-Order Type Universe (`GTy`) & Definitional Aliases -/

/-- Four-constructor first-order type universe for PHOAS geometry queries
(intentionally omits `arrow` so weakest-precondition `Wp` stays strictly positive). -/
inductive GTy where
  | real
  | unit
  | pair (a b : GTy)
  | set
  deriving DecidableEq, Repr

/-- Exact 2D point type denoting `CReal × CReal`. -/
abbrev gPt2 : GTy := GTy.pair .real .real

/-- Exact 3D point type denoting `CReal × CReal × CReal = BRep.Ref.Pt3`. -/
abbrev gPt3 : GTy := GTy.pair .real (GTy.pair .real .real)

/-- Exact 3D point-set type denoting `BRep.Ref.Set3 := Pt3 → Prop`. -/
abbrev gSet3 : GTy := GTy.set

/-- Exact 3D coordinate frame `(origin, xAxis, zAxis)`. -/
abbrev gFrame : GTy := GTy.pair gPt3 (GTy.pair gPt3 gPt3)

/-- Exact 3D line segment `(p0, p1)` returned by `theTouchLine`. -/
abbrev gLineSeg : GTy := GTy.pair gPt3 gPt3

/-- Six canonical axis-aligned face-selection directions (`>X`, `<X`, `>Y`, `<Y`, `>Z`, `<Z`). -/
inductive Dir3 where
  | posX
  | negX
  | posY
  | negY
  | posZ
  | negZ
  deriving DecidableEq, Repr

/-! ## 2. Exact Scalar Expressions (`RealExpr`) & 2D Algebraic Predicates (`Pred2D`) -/

/-- Exact scalar expression over PHOAS variable bindings (`sqrt` is domain-guarded `≥ 0`). -/
inductive RealExpr (V : GTy → Type) : Type where
  | rat (q : Rat)
  | var (x : V .real)
  | fst {b : GTy} (p : V (GTy.pair .real b))
  | snd {a : GTy} (p : V (GTy.pair a .real))
  | add (a b : RealExpr V)
  | sub (a b : RealExpr V)
  | mul (a b : RealExpr V)
  | neg (a : RealExpr V)
  | sqrt (a : RealExpr V)

/-- Integer literal shorthand for `RealExpr`. -/
def RealExpr.ofInt {V : GTy → Type} (z : Int) : RealExpr V :=
  .rat (z : Rat)

/-- Natural-number literal shorthand for `RealExpr`. -/
def RealExpr.ofNat {V : GTy → Type} (n : Nat) : RealExpr V :=
  .rat (n : Rat)

/-- Exact 2D point expression `(x, y)` built from in-scope scalars. -/
abbrev Pt2Expr (V : GTy → Type) : Type := RealExpr V × RealExpr V

/-- Coordinate-free 2D algebraic constraints over an unknown point `(x, y)`:
* `lineEq a b c`: `a * x + b * y + c = 0`
* `circleEq cx cy r`: `(x - cx)^2 + (y - cy)^2 = r^2` (with `r ≥ 0`)
* `leftOf p q`: `orient2d p q (x, y) > 0`
* `rightOf p q`: `orient2d p q (x, y) < 0`
* `between p q`: `(x, y)` lies strictly between `p` and `q` along `q - p`
* `sameSide p q ref`: `(x, y)` is strictly on the same side of line `p → q` as `ref`
* `halfspace{Gt,Ge,Lt,Le} a b c`: `a * x + b * y + c {>, ≥, <, ≤} 0`. -/
inductive Pred2D (V : GTy → Type) : Type where
  | lineEq (a b c : RealExpr V)
  | circleEq (cx cy r : RealExpr V)
  | leftOf (p q : Pt2Expr V)
  | rightOf (p q : Pt2Expr V)
  | between (p q : Pt2Expr V)
  | sameSide (p q ref : Pt2Expr V)
  | halfspaceGt (a b c : RealExpr V)
  | halfspaceGe (a b c : RealExpr V)
  | halfspaceLt (a b c : RealExpr V)
  | halfspaceLe (a b c : RealExpr V)

/-- Alias for `Pred2D` matching algebraic constraint terminology. -/
abbrev Constraint2D (V : GTy → Type) : Type := Pred2D V

/-! ## 3. Core First-Order PHOAS Geometry Query AST (`GExpr`) -/

/-- First-order PHOAS term language for exact constructive CAD queries and CSG modeling. -/
inductive GExpr (V : GTy → Type) : GTy → Type where
  | var {t : GTy} (x : V t) : GExpr V t
  | litRat (q : Rat) : GExpr V .real
  | unitVal : GExpr V .unit
  | mkPair {a b : GTy} (e1 : GExpr V a) (e2 : GExpr V b) : GExpr V (GTy.pair a b)
  | fst {a b : GTy} (e : GExpr V (GTy.pair a b)) : GExpr V a
  | snd {a b : GTy} (e : GExpr V (GTy.pair a b)) : GExpr V b
  | addR (a b : GExpr V .real) : GExpr V .real
  | subR (a b : GExpr V .real) : GExpr V .real
  | mulR (a b : GExpr V .real) : GExpr V .real
  | negR (a : GExpr V .real) : GExpr V .real
  | letIn {a b : GTy} (e1 : GExpr V a) (k : V a → GExpr V b) : GExpr V b
  | box3 (x0 y0 z0 x1 y1 z1 : RealExpr V) : GExpr V .set
  | cylZ (cx cy r z0 z1 : RealExpr V) : GExpr V .set
  | coneZ (cx cy r0 r1 z0 z1 : RealExpr V) : GExpr V .set
  | sphere (cx cy cz r : RealExpr V) : GExpr V .set
  | extrudePolyZ (verts : List (Pt2Expr V)) (z0 z1 : RealExpr V) : GExpr V .set
  | csg (op : BoolOp) (a b : GExpr V .set) : GExpr V .set
  | unionAll (xs : List (GExpr V .set)) : GExpr V .set
  | thePoint2D {b : GTy} (cs : List (Pred2D V)) (k : V gPt2 → GExpr V b) : GExpr V b
  | forEachPoint2D (cs : List (Pred2D V)) (body : V gPt2 → GExpr V .set) : GExpr V .set
  | theTouchLine {c : GTy} (a b : GExpr V .set)
      (k : V (GTy.pair gPt3 gPt3) → GExpr V c) : GExpr V c
  | theTouchFace {c : GTy} (a b : GExpr V .set) (k : V .set → GExpr V c) : GExpr V c
  | topFace {c : GTy} (dir : Dir3) (s : GExpr V .set) (k : V .set → GExpr V c) : GExpr V c

/-- Closed PHOAS geometry program polymorphic over variable representation `V`. -/
abbrev ClosedGExpr (t : GTy) : Type 1 :=
  ∀ (V : GTy → Type), GExpr V t

/-- One-parameter PHOAS geometry program polymorphic over variable representation `V`. -/
abbrev ParamGExpr (a b : GTy) : Type 1 :=
  ∀ (V : GTy → Type), V a → GExpr V b

/-! ## 4. Parameterized 1D Validity-Range Query Descriptor -/

/-- Parameterized 1D validity query over a rational domain `[domLo, domHi]` with explicit
integer barrier polynomial factors `barriers : List (List Int)` (each in little-endian
`[c_0, c_1, ..., c_d]` form, explicitly including `lc(p)` and sign-boundary factors). -/
structure ValidRangeQuery where
  name      : String
  paramProg : ∀ (V : GTy → Type), V .real → GExpr V .set
  domLo     : Rat
  domHi     : Rat
  barriers  : List FmpzPoly

/-- Convenience pair `(domLo, domHi)` for a `ValidRangeQuery`. -/
def ValidRangeQuery.domain (q : ValidRangeQuery) : Rat × Rat :=
  (q.domLo, q.domHi)

end

end LeanQbe.T.Examples.BRep.Query.Ref
