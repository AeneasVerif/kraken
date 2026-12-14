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
  constraint queries (`thePoint2D`, `forEachPoint2D`), general 0-D semi-algebraic
  polynomial system queries (`PolySystem`, `theSolve`, `forEachSolve`) over `gVecR k`,
  and subspace-regularized topological contact queries (`theTouchLine`, `theTouchFace`,
  `topFace`).
* Pure Lean CAD polynomial combinators (`polyZero`, `polyConst`, `polyVar`, `polyVarPow`,
  `polyNeg`, `polyScale`, `polyAdd`, `polySub`, `polyMul`, `polySq`, `distSq2D`,
  `distSq3D`, `tangentCircleCircleEq`, `orient2dPoly`, `orient3dPoly`, `inCirclePoly`,
  and `Pred2D → PolySystem` conversions).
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

/-- Exact n-tuple type in `GTy` for `k` solved real unknowns (`gVecR 0 = .unit`,
`gVecR (k + 1) = .pair .real (gVecR k)`). -/
def gVecR : Nat → GTy
  | 0 => .unit
  | k + 1 => .pair .real (gVecR k)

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

/-! ## 2b. General 0-D Semi-Algebraic Polynomial Systems (v0.2) -/

/-- Sparse multivariate polynomial term in `k` unknowns `x_0..x_{k-1}` whose coefficient is
an arbitrary in-scope `RealExpr V` scalar (supporting algebraic chaining). -/
structure PolyTerm (V : GTy → Type) (k : Nat) where
  coeff : RealExpr V
  exps  : List (Fin k × Nat)

/-- Sparse multivariate polynomial expression over `k` unknowns as a sum of `PolyTerm`. -/
abbrev PolyExpr (V : GTy → Type) (k : Nat) : Type := List (PolyTerm V k)

/-- Semi-algebraic inequality comparison kind (`P(x) > 0`, `P(x) >= 0`, `P(x) != 0`). -/
inductive IneqKind where
  | gt
  | ge
  | ne
  deriving DecidableEq, Repr

/-- Single semi-algebraic inequality `poly {>, >=, !=} 0` over `k` unknowns. -/
structure SemiAlgIneq (V : GTy → Type) (k : Nat) where
  poly : PolyExpr V k
  kind : IneqKind

/-- General 0-dimensional semi-algebraic polynomial system over `k` unknowns:
simultaneous equations `eqs` (`P(x) = 0`) and inequalities `ineqs`. -/
structure PolySystem (V : GTy → Type) (k : Nat) where
  eqs   : List (PolyExpr V k)
  ineqs : List (SemiAlgIneq V k)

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
  | theSolve {k : Nat} {b : GTy} (sys : PolySystem V k)
      (kCont : V (gVecR k) → GExpr V b) : GExpr V b
  | forEachSolve {k : Nat} (sys : PolySystem V k)
      (body : V (gVecR k) → GExpr V .set) : GExpr V .set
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

/-! ## 5. Tuple Projection Helpers & Pure CAD Polynomial Combinators (v0.2) -/

/-- Project the `i`-th real coordinate out of an `n`-tuple expression `GExpr V (gVecR k)`. -/
def vecRProj {V : GTy → Type} : {k : Nat} → GExpr V (gVecR k) → Fin k → GExpr V .real
  | 0, _, i => Fin.elim0 i
  | _ + 1, e, ⟨0, _⟩ => .fst e
  | _ + 1, e, ⟨i + 1, hi⟩ => vecRProj (.snd e) ⟨i, Nat.lt_of_succ_lt_succ hi⟩

/-- Unpack a bound `V (gVecR k)` into an indexed family `Fin k → V .real`. -/
def letVecR {V : GTy → Type} {b : GTy} :
    {k : Nat} → V (gVecR k) → ((Fin k → V .real) → GExpr V b) → GExpr V b
  | 0, _, kCont => kCont Fin.elim0
  | _ + 1, v, kCont =>
    .letIn (.fst (.var v)) fun x0 =>
      .letIn (.snd (.var v)) fun rest =>
        letVecR rest fun f =>
          kCont fun i =>
            match i with
            | ⟨0, _⟩ => x0
            | ⟨j + 1, hj⟩ => f ⟨j, Nat.lt_of_succ_lt_succ hj⟩

/-- Unpack a 1-element `V (gVecR 1)` binding. -/
def letVec1 {V : GTy → Type} {b : GTy}
    (v : V (gVecR 1)) (kCont : V .real → GExpr V b) : GExpr V b :=
  .letIn (.fst (.var v)) kCont

/-- Unpack a 2-element `V (gVecR 2)` binding into `(x0, x1)`. -/
def letVec2 {V : GTy → Type} {b : GTy}
    (v : V (gVecR 2)) (kCont : V .real → V .real → GExpr V b) : GExpr V b :=
  .letIn (.fst (.var v)) fun x0 =>
    .letIn (.fst (.snd (.var v))) fun x1 =>
      kCont x0 x1

/-- Unpack a 3-element `V (gVecR 3)` binding into `(x0, x1, x2)`. -/
def letVec3 {V : GTy → Type} {b : GTy}
    (v : V (gVecR 3)) (kCont : V .real → V .real → V .real → GExpr V b) : GExpr V b :=
  .letIn (.fst (.var v)) fun x0 =>
    .letIn (.fst (.snd (.var v))) fun x1 =>
      .letIn (.fst (.snd (.snd (.var v)))) fun x2 =>
        kCont x0 x1 x2

/-- Unpack a 4-element `V (gVecR 4)` binding into `(x0, x1, x2, x3)`. -/
def letVec4 {V : GTy → Type} {b : GTy}
    (v : V (gVecR 4))
    (kCont : V .real → V .real → V .real → V .real → GExpr V b) : GExpr V b :=
  .letIn (.fst (.var v)) fun x0 =>
    .letIn (.fst (.snd (.var v))) fun x1 =>
      .letIn (.fst (.snd (.snd (.var v)))) fun x2 =>
        .letIn (.fst (.snd (.snd (.snd (.var v))))) fun x3 =>
          kCont x0 x1 x2 x3

/-- Insert `(i, e)` into a monomial exponent list, summing exponents for equal indices. -/
def insertExp {k : Nat} (i : Fin k) (e : Nat) : List (Fin k × Nat) → List (Fin k × Nat)
  | [] => if e == 0 then [] else [(i, e)]
  | (j, e') :: rest =>
    if i == j then
      let s := e + e'
      if s == 0 then rest else (j, s) :: rest
    else
      (j, e') :: insertExp i e rest

/-- Multiply two monomial exponent lists by adding exponents of matching variables. -/
def mulExps {k : Nat} (e1 e2 : List (Fin k × Nat)) : List (Fin k × Nat) :=
  e2.foldl (fun acc ie => insertExp ie.1 ie.2 acc) e1

/-- Zero multivariate polynomial `0`. -/
def polyZero {V : GTy → Type} {k : Nat} : PolyExpr V k :=
  []

/-- Constant multivariate polynomial `c`. -/
def polyConst {V : GTy → Type} {k : Nat} (c : RealExpr V) : PolyExpr V k :=
  [⟨c, []⟩]

/-- Rational constant multivariate polynomial `q`. -/
def polyRat {V : GTy → Type} {k : Nat} (q : Rat) : PolyExpr V k :=
  polyConst (.rat q)

/-- Monomial `x_i^e` (normalized to constant `1` when `e = 0`). -/
def polyVarPow {V : GTy → Type} {k : Nat} (i : Fin k) (e : Nat) : PolyExpr V k :=
  [⟨.rat 1, if e == 0 then [] else [(i, e)]⟩]

/-- Linear monomial `x_i`. -/
def polyVar {V : GTy → Type} {k : Nat} (i : Fin k) : PolyExpr V k :=
  [⟨.rat 1, [(i, 1)]⟩]

/-- Polynomial negation `-p`. -/
def polyNeg {V : GTy → Type} {k : Nat} (p : PolyExpr V k) : PolyExpr V k :=
  p.map fun t => ⟨.neg t.coeff, t.exps⟩

/-- Scalar multiplication `c * p`. -/
def polyScale {V : GTy → Type} {k : Nat}
    (c : RealExpr V) (p : PolyExpr V k) : PolyExpr V k :=
  p.map fun t => ⟨.mul c t.coeff, t.exps⟩

/-- Polynomial addition `p + q`. -/
def polyAdd {V : GTy → Type} {k : Nat} (p q : PolyExpr V k) : PolyExpr V k :=
  p ++ q

/-- Polynomial subtraction `p - q`. -/
def polySub {V : GTy → Type} {k : Nat} (p q : PolyExpr V k) : PolyExpr V k :=
  p ++ polyNeg q

/-- Polynomial multiplication `p * q` (distributing terms and combining monomial exponents). -/
def polyMul {V : GTy → Type} {k : Nat} (p q : PolyExpr V k) : PolyExpr V k :=
  p.flatMap fun t1 =>
    q.map fun t2 => ⟨.mul t1.coeff t2.coeff, mulExps t1.exps t2.exps⟩

/-- Polynomial square `p^2`. -/
def polySq {V : GTy → Type} {k : Nat} (p : PolyExpr V k) : PolyExpr V k :=
  polyMul p p

/-- Squared 2D Euclidean distance `(px - qx)^2 + (py - qy)^2`. -/
def distSq2D {V : GTy → Type} {k : Nat}
    (px py qx qy : PolyExpr V k) : PolyExpr V k :=
  polyAdd (polySq (polySub px qx)) (polySq (polySub py qy))

/-- Squared 3D Euclidean distance `(px - qx)^2 + (py - qy)^2 + (pz - qz)^2`. -/
def distSq3D {V : GTy → Type} {k : Nat}
    (px py pz qx qy qz : PolyExpr V k) : PolyExpr V k :=
  polyAdd (polyAdd (polySq (polySub px qx)) (polySq (polySub py qy)))
    (polySq (polySub pz qz))

/-- Circle-circle tangency polynomial:
`(x1 - x2)^2 + (y1 - y2)^2 - (r1 + r2)^2` for external tangency (`internal = false`), or
`(x1 - x2)^2 + (y1 - y2)^2 - (r1 - r2)^2` for internal tangency (`internal = true`). -/
def tangentCircleCircleEq {V : GTy → Type} {k : Nat}
    (x1 y1 r1 x2 y2 r2 : PolyExpr V k) (internal : Bool := false) : PolyExpr V k :=
  let rComb := if internal then polySub r1 r2 else polyAdd r1 r2
  polySub (distSq2D x1 y1 x2 y2) (polySq rComb)

/-- Exact 2D orientation determinant `(qx - px)*(ry - py) - (qy - py)*(rx - px)`. -/
def orient2dPoly {V : GTy → Type} {k : Nat}
    (px py qx qy rx ry : PolyExpr V k) : PolyExpr V k :=
  polySub (polyMul (polySub qx px) (polySub ry py))
    (polyMul (polySub qy py) (polySub rx px))

/-- Exact 3D orientation determinant `det([b - a, c - a, d - a])`. -/
def orient3dPoly {V : GTy → Type} {k : Nat}
    (ax ay az bx by0 bz cx cy cz dx dy dz : PolyExpr V k) : PolyExpr V k :=
  let ux := polySub bx ax
  let uy := polySub by0 ay
  let uz := polySub bz az
  let vx := polySub cx ax
  let vy := polySub cy ay
  let vz := polySub cz az
  let wx := polySub dx ax
  let wy := polySub dy ay
  let wz := polySub dz az
  let c0 := polyMul ux (polySub (polyMul vy wz) (polyMul vz wy))
  let c1 := polyMul uy (polySub (polyMul vx wz) (polyMul vz wx))
  let c2 := polyMul uz (polySub (polyMul vx wy) (polyMul vy wx))
  polyAdd (polySub c0 c1) c2

/-- Exact 2D `inCircle(a, b, c, d)` determinant (`> 0` inside CCW circle `(a, b, c)`). -/
def inCirclePoly {V : GTy → Type} {k : Nat}
    (ax ay bx by0 cx cy dx dy : PolyExpr V k) : PolyExpr V k :=
  let adx := polySub ax dx
  let ady := polySub ay dy
  let alift := polyAdd (polySq adx) (polySq ady)
  let bdx := polySub bx dx
  let bdy := polySub by0 dy
  let blift := polyAdd (polySq bdx) (polySq bdy)
  let cdx := polySub cx dx
  let cdy := polySub cy dy
  let clift := polyAdd (polySq cdx) (polySq cdy)
  let t0 := polyMul alift (polySub (polyMul bdx cdy) (polyMul bdy cdx))
  let t1 := polyMul blift (polySub (polyMul adx cdy) (polyMul ady cdx))
  let t2 := polyMul clift (polySub (polyMul adx bdy) (polyMul ady bdx))
  polyAdd (polySub t0 t1) t2

/-- Affine 2D polynomial `a * x_0 + b * x_1 + c` over `k = 2` unknowns. -/
def linePoly2D {V : GTy → Type} (a b c : RealExpr V) : PolyExpr V 2 :=
  let ix : Fin 2 := ⟨0, Nat.zero_lt_succ 1⟩
  let iy : Fin 2 := ⟨1, Nat.lt_succ_self 1⟩
  [⟨a, [(ix, 1)]⟩, ⟨b, [(iy, 1)]⟩, ⟨c, []⟩]

/-- Translate a v0.1 `Pred2D V` constraint into polynomial equations over `k = 2` unknowns. -/
def pred2DToPolyEqs {V : GTy → Type} : Pred2D V → List (PolyExpr V 2)
  | .lineEq a b c => [linePoly2D a b c]
  | .circleEq cx cy r =>
    let ix : Fin 2 := ⟨0, Nat.zero_lt_succ 1⟩
    let iy : Fin 2 := ⟨1, Nat.lt_succ_self 1⟩
    [polySub (distSq2D (polyVar ix) (polyVar iy) (polyConst cx) (polyConst cy))
      (polyConst (.mul r r))]
  | .between p q =>
    let ix : Fin 2 := ⟨0, Nat.zero_lt_succ 1⟩
    let iy : Fin 2 := ⟨1, Nat.lt_succ_self 1⟩
    [orient2dPoly (polyConst p.1) (polyConst p.2)
      (polyConst q.1) (polyConst q.2) (polyVar ix) (polyVar iy)]
  | .leftOf _ _ => []
  | .rightOf _ _ => []
  | .sameSide _ _ _ => []
  | .halfspaceGt _ _ _ => []
  | .halfspaceGe _ _ _ => []
  | .halfspaceLt _ _ _ => []
  | .halfspaceLe _ _ _ => []

/-- Translate a v0.1 `Pred2D V` constraint into semi-algebraic inequalities over `k = 2`. -/
def pred2DToPolyIneqs {V : GTy → Type} : Pred2D V → List (SemiAlgIneq V 2)
  | .lineEq _ _ _ => []
  | .circleEq _ _ r => [⟨polyConst r, .ge⟩]
  | .leftOf p q =>
    let ix : Fin 2 := ⟨0, Nat.zero_lt_succ 1⟩
    let iy : Fin 2 := ⟨1, Nat.lt_succ_self 1⟩
    [⟨orient2dPoly (polyConst p.1) (polyConst p.2)
        (polyConst q.1) (polyConst q.2) (polyVar ix) (polyVar iy), .gt⟩]
  | .rightOf p q =>
    let ix : Fin 2 := ⟨0, Nat.zero_lt_succ 1⟩
    let iy : Fin 2 := ⟨1, Nat.lt_succ_self 1⟩
    [⟨polyNeg (orient2dPoly (polyConst p.1) (polyConst p.2)
        (polyConst q.1) (polyConst q.2) (polyVar ix) (polyVar iy)), .gt⟩]
  | .between p q =>
    let ix : Fin 2 := ⟨0, Nat.zero_lt_succ 1⟩
    let iy : Fin 2 := ⟨1, Nat.lt_succ_self 1⟩
    let x := polyVar ix
    let y := polyVar iy
    let d1 := polyAdd
      (polyMul (polyConst (.sub q.1 p.1)) (polySub x (polyConst p.1)))
      (polyMul (polyConst (.sub q.2 p.2)) (polySub y (polyConst p.2)))
    let d2 := polyAdd
      (polyMul (polyConst (.sub p.1 q.1)) (polySub x (polyConst q.1)))
      (polyMul (polyConst (.sub p.2 q.2)) (polySub y (polyConst q.2)))
    [⟨d1, .gt⟩, ⟨d2, .gt⟩]
  | .sameSide p q ref =>
    let ix : Fin 2 := ⟨0, Nat.zero_lt_succ 1⟩
    let iy : Fin 2 := ⟨1, Nat.lt_succ_self 1⟩
    let oRef := orient2dPoly (polyConst p.1) (polyConst p.2)
      (polyConst q.1) (polyConst q.2) (polyConst ref.1) (polyConst ref.2)
    let oPt := orient2dPoly (polyConst p.1) (polyConst p.2)
      (polyConst q.1) (polyConst q.2) (polyVar ix) (polyVar iy)
    [⟨polyMul oRef oPt, .gt⟩]
  | .halfspaceGt a b c => [⟨linePoly2D a b c, .gt⟩]
  | .halfspaceGe a b c => [⟨linePoly2D a b c, .ge⟩]
  | .halfspaceLt a b c => [⟨polyNeg (linePoly2D a b c), .gt⟩]
  | .halfspaceLe a b c => [⟨polyNeg (linePoly2D a b c), .ge⟩]

/-- Translate a list of v0.1 `Pred2D V` constraints into an equivalent `PolySystem V 2`. -/
def pred2DsToPolySystem {V : GTy → Type} (cs : List (Pred2D V)) : PolySystem V 2 :=
  { eqs := cs.flatMap pred2DToPolyEqs
    ineqs := cs.flatMap pred2DToPolyIneqs }

end

end LeanQbe.T.Examples.BRep.Query.Ref
