/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Init.Data.Rat.Basic
public import LeanQbe.T.Examples.BRep.Ref.Set3
public import LeanQbe.T.Examples.BRep.Query.Ref.Syntax

/-!
# Canonical PHOAS Geometry Query Demos (`BRep/Query/Ref/Demos.lean`)

Zero-Mathlib, `[P-Ref]`-pure (`0` theorems, `0` tactics, `0` C0/Spec/Proof imports)
definitions of the four canonical B-Rep Query programs plus the parametric `#validRange`
query descriptor:
1. `bracketParamProg`, `bracketDemo`, `bracketValidRange`: plate `[0,40]×[0,20]×[0,6]`,
   parametric hole offset `p ∈ (0, 20)` via `thePoint2D`, `topFace .posZ` boss, through-bore,
   and `#validRange` over `[-5, 25]` with barrier factors `[[0, 1], [-20, 1]]` (`(0, 20)`).
2. `flangeDemo`: circular flange `R = 30, H = 8` minus central bore `r = 10` with dual
   `forEachPoint2D` bolt-circle patterns solving `x^2 + y^2 = 400` against `x - y = 0`
   (`(±10√2, ±10√2)` in `ℚ(√2)`) and `2y - x = 0` (`(±8√5, ±4√5)` in `ℚ(√5)`), placing
   coaxial countersunk holes (cylinder + frustum cone) at every exact algebraic point.
3. `kissingPipesDemo`: two externally tangent vertical pipes (`(0,0)` & `(20,0)`, `r = 10`,
   `z ∈ [0, 20]`) on base plate `[-15,35]×[-15,15]×[-6,0]`, extracting `theTouchLine`
   `((10,0,0), (10,0,20))` and `theTouchFace` at `z = 0`, plus a welded gusset box anchored
   to the touch line.
4. `tightClearanceDemo`: two precision blocks `[0,10]³` and `[10 + 10⁻⁸, 20 + 10⁻⁸]×[0,10]²`
   separated by exact `1/100000000` mm, unified via `csg .union` (`S = 2` disjoint shells).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.BRep.Query.Ref

open LeanQbe.T.Examples.BRep.Ref
open LeanQbe.T.Examples.Flint.Ref

@[expose] public section

/-! ## 1. Demo 1: Parametric Bracket & `#validRange` `(0, 20)` -/

/-- Exact 2D constraint system locating the bracket through-bore center `(p, 10)`
iff `0 < p < 20`: `x - p = 0`, `y - 10 = 0`, `x > 0`, `x - 20 < 0`. -/
def bracketHoleConstraints {V : GTy → Type} (p : V .real) : List (Pred2D V) :=
  [ .lineEq (.rat 1) (.rat 0) (.neg (.var p)),
    .lineEq (.rat 0) (.rat 1) (.rat (-10)),
    .halfspaceGt (.rat 1) (.rat 0) (.rat 0),
    .halfspaceLt (.rat 1) (.rat 0) (.rat (-20)) ]

/-- Parametric Bracket program parameterized by hole offset `p : V .real`.
Builds plate `[0,40]×[0,20]×[0,6]`, solves for the unique valid hole center `(p, 10)`
inside `(0, 20)`, selects the unique `+Z` top face, adds a cylindrical boss at
`(30, 10)` (`r = 6, z ∈ [6, 12]`), and subtracts the through-bore at `(p, 10)`. -/
def bracketParamProg (V : GTy → Type) (p : V .real) : GExpr V .set :=
  let plate : GExpr V .set :=
    .box3 (.rat 0) (.rat 0) (.rat 0) (.rat 40) (.rat 20) (.rat 6)
  let boss : GExpr V .set :=
    .cylZ (.rat 30) (.rat 10) (.rat 6) (.rat 6) (.rat 12)
  .thePoint2D (bracketHoleConstraints p) fun holePt =>
    .letIn plate fun plateVar =>
      .topFace .posZ (.var plateVar) fun _topF =>
        let bore : GExpr V .set :=
          .cylZ (.fst holePt) (.snd holePt) (.rat 3) (.rat (-1)) (.rat 13)
        .csg .diff (.csg .union (.var plateVar) boss) bore

/-- Canonical Bracket demo instantiated at exact parameter `p = 10`. -/
def bracketDemo : ClosedGExpr .set :=
  fun V => .letIn (.litRat 10) (bracketParamProg V)

/-- `#validRange` descriptor for `bracketParamProg` over `[-5, 25]` with explicit
linear barrier factors `p = 0` (`[0, 1]`) and `p - 20 = 0` (`[-20, 1]`), yielding
exact valid open interval `(0, 20)`. -/
def bracketValidRange : ValidRangeQuery :=
  { name := "bracket"
    paramProg := bracketParamProg
    domLo := (-5 : Rat)
    domHi := (25 : Rat)
    barriers := [[0, 1], [-20, 1]] }

/-! ## 2. Demo 2: Circular Flange with Exact `ℚ(√2)` & `ℚ(√5)` Bolt Patterns -/

/-- Coaxial countersunk bolt hole centered at an exact 2D point `pt`:
through-cylinder `r = 3/2, z ∈ [-1, 9]` unioned with countersink frustum
`r0 = 3/2` at `z = 6` flaring to `r1 = 5/2` at `z = 9`. -/
def countersunkHoleAt {V : GTy → Type} (pt : V gPt2) : GExpr V .set :=
  let shank : GExpr V .set :=
    .cylZ (.fst pt) (.snd pt) (.rat (3 / 2)) (.rat (-1)) (.rat 9)
  let csink : GExpr V .set :=
    .coneZ (.fst pt) (.snd pt) (.rat (3 / 2)) (.rat (5 / 2)) (.rat 6) (.rat 9)
  .csg .union shank csink

/-- Bolt-circle constraints in `ℚ(√2)`: `x^2 + y^2 = 20^2 ∧ x - y = 0`
(exact solutions `(10√2, 10√2)` and `(-10√2, -10√2)`). -/
def flangeBoltConstraintsSqrt2 {V : GTy → Type} : List (Pred2D V) :=
  [ .circleEq (.rat 0) (.rat 0) (.rat 20),
    .lineEq (.rat 1) (.rat (-1)) (.rat 0) ]

/-- Bolt-circle constraints in `ℚ(√5)`: `x^2 + y^2 = 20^2 ∧ -x + 2y = 0`
(exact solutions `(8√5, 4√5)` and `(-8√5, -4√5)`). -/
def flangeBoltConstraintsSqrt5 {V : GTy → Type} : List (Pred2D V) :=
  [ .circleEq (.rat 0) (.rat 0) (.rat 20),
    .lineEq (.rat (-1)) (.rat 2) (.rat 0) ]

/-- Circular flange `R = 30, H = 8` minus central bore `r = 10`, drilled with coaxial
countersunk bolt holes at every exact solution of both `ℚ(√2)` and `ℚ(√5)` patterns. -/
def flangeDemo : ClosedGExpr .set := fun V =>
  let disk : GExpr V .set :=
    .cylZ (.rat 0) (.rat 0) (.rat 30) (.rat 0) (.rat 8)
  let centralBore : GExpr V .set :=
    .cylZ (.rat 0) (.rat 0) (.rat 10) (.rat (-1)) (.rat 9)
  let body : GExpr V .set :=
    .csg .diff disk centralBore
  let holesSqrt2 : GExpr V .set :=
    .forEachPoint2D flangeBoltConstraintsSqrt2 countersunkHoleAt
  let holesSqrt5 : GExpr V .set :=
    .forEachPoint2D flangeBoltConstraintsSqrt5 countersunkHoleAt
  .csg .diff body (.unionAll [holesSqrt2, holesSqrt5])

/-! ## 3. Demo 3: Kissing Vertical Pipes with `theTouchLine` & `theTouchFace` -/

/-- Two externally tangent vertical pipes (`CylZ((0,0), r=10, z∈[0,20])` and
`CylZ((20,0), r=10, z∈[0,20])`) kissing along `theTouchLine` `((10,0,0), (10,0,20))`
on base plate `[-15,35]×[-15,15]×[-6,0]` sharing `theTouchFace` at `z = 0`, plus a
welded gusset box anchored to the touch line and base plane. -/
def kissingPipesDemo : ClosedGExpr .set := fun V =>
  let pipeA : GExpr V .set :=
    .cylZ (.rat 0) (.rat 0) (.rat 10) (.rat 0) (.rat 20)
  let pipeB : GExpr V .set :=
    .cylZ (.rat 20) (.rat 0) (.rat 10) (.rat 0) (.rat 20)
  let basePlate : GExpr V .set :=
    .box3 (.rat (-15)) (.rat (-15)) (.rat (-6)) (.rat 35) (.rat 15) (.rat 0)
  .letIn pipeA fun a =>
    .letIn pipeB fun b =>
      .letIn basePlate fun base =>
        .theTouchLine (.var a) (.var b) fun seg =>
          .theTouchFace (.var a) (.var base) fun _touchF =>
            .letIn (.fst (.var seg)) fun p0 =>
              .letIn (.snd (.var seg)) fun p1 =>
                .letIn (.fst (.var p0)) fun x0 =>
                  .letIn (.fst (.snd (.var p0))) fun y0 =>
                    .letIn (.snd (.snd (.var p0))) fun z0 =>
                      .letIn (.snd (.snd (.var p1))) fun z1 =>
                        let gusset : GExpr V .set :=
                          .box3
                            (.sub (.var x0) (.rat 4))
                            (.sub (.var y0) (.rat 4))
                            (.var z0)
                            (.add (.var x0) (.rat 4))
                            (.add (.var y0) (.rat 4))
                            (.var z1)
                        .unionAll [.var base, .var a, gusset, .var b]

/-! ## 4. Demo 4: Exact `10⁻⁸` mm Tight-Clearance Blocks -/

/-- Exact rational separation `10⁻⁸ = 1 / 100000000`. -/
def tightClearanceEps : Rat :=
  (1 : Rat) / (100000000 : Rat)

/-- Two precision blocks `[0,10]³` and `[10 + 10⁻⁸, 20 + 10⁻⁸]×[0,10]²` unified via
`csg .union` without epsilon merging (`S = 2` disjoint shells, `V = 16/16` STEP verts). -/
def tightClearanceDemo : ClosedGExpr .set := fun V =>
  let blockA : GExpr V .set :=
    .box3 (.rat 0) (.rat 0) (.rat 0) (.rat 10) (.rat 10) (.rat 10)
  let blockB : GExpr V .set :=
    .box3
      (.rat ((10 : Rat) + tightClearanceEps))
      (.rat 0)
      (.rat 0)
      (.rat ((20 : Rat) + tightClearanceEps))
      (.rat 10)
      (.rat 10)
  .csg .union blockA blockB

end

end LeanQbe.T.Examples.BRep.Query.Ref
