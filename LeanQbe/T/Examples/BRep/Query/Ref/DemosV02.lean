/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Init.Data.Rat.Basic
public import LeanQbe.T.Examples.BRep.Ref.Set3
public import LeanQbe.T.Examples.BRep.Query.Ref.Syntax

/-!
# Flagship v0.2 General 0-D Semi-Algebraic CAD Demos (`BRep/Query/Ref/DemosV02.lean`)

Zero-Mathlib, `[P-Ref]`-pure (`0` theorems, `0` tactics, `0` C0/Spec/Proof imports)
definitions of the four flagship v0.2 B-Rep Query CAD programs exercising `PolySystem`,
`theSolve`, `letVec*`, and exact CAD combinators over real primitive number fields
`ℚ(θ)` up to degree 8:
1. `truss3RadicalDemo` (`truss_3radical`): degree-8 3-radical field `ℚ(√2, √3, √5)`
   truss plate with exact `√2`, `√3`, `√5`, and `√2 + √3 + √5` boss & through-bores.
2. `apolloniusPocketDemo` (`apollonius_pocket`): exact 3-circle Apollonius external
   tangency system over `(cx, cy, r)` in `ℚ(√2)`, milling the exact Apollonius pocket
   plus 3 concentric mounting bores with strict solid wall clearance (zero pinch edges).
3. `pentagonFlangeDemo` (`pentagon_flange`): degree-4 regular pentagon flange in
   `ℚ(sin(2π/5))` solving `4 c^2 + 2 c - 1 = 0 ∧ s^2 + c^2 - 1 = 0 ∧ c > 0 ∧ s > 0`,
   extruding the exact 5-gon prism minus central bore and 5 bolt-circle holes.
4. `tripodBossDemo` (`tripod_boss`): coupled 3-sphere intersection in `ℝ³` over
   `(x, y, z)` (`(12, 13, 8√2)`) driving a base plate, transverse vertical boss pillar,
   spherical cap, and coaxial central through-bore.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.BRep.Query.Ref

open LeanQbe.T.Examples.BRep.Ref

@[expose] public section

/-! ## 1. Demo 1: Degree-8 3-Radical Truss (`ℚ(√2, √3, √5)`) -/

/-- Exact 3-unknown system defining `(a, b, c) = (√2, √3, √5)` in the degree-8 real
primitive field `ℚ(√2 + √3 + √5)`:
`a^2 - 2 = 0`, `b^2 - 3 = 0`, `c^2 - 5 = 0`, `a > 0`, `b > 0`, `c > 0`. -/
def truss3RadicalSys {V : GTy → Type} : PolySystem V 3 :=
  let ia : Fin 3 := ⟨0, Nat.zero_lt_succ 2⟩
  let ib : Fin 3 := ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ 1)⟩
  let ic : Fin 3 := ⟨2, Nat.lt_succ_self 2⟩
  { eqs :=
      [ polySub (polySq (polyVar ia)) (polyRat 2),
        polySub (polySq (polyVar ib)) (polyRat 3),
        polySub (polySq (polyVar ic)) (polyRat 5) ]
    ineqs :=
      [ ⟨polyVar ia, .gt⟩,
        ⟨polyVar ib, .gt⟩,
        ⟨polyVar ic, .gt⟩ ] }

/-- Degree-8 3-radical truss plate `[0, 40] × [0, 26] × [0, 6]` with a raised cylindrical
boss at `(10√2, 5(√3 + √5))` and four strictly disjoint through-bores combining all three
radicals (`(6√2, 5√3)`, `(10√5, 5√2)`, `(5(√2+√3+√5), 5(√2+√3))`, and boss bore). -/
def truss3RadicalDemo : ClosedGExpr .set := fun V =>
  let plate : GExpr V .set :=
    .box3 (.rat 0) (.rat 0) (.rat 0) (.rat 40) (.rat 26) (.rat 6)
  .theSolve truss3RadicalSys fun sol =>
    letVec3 sol fun a b c =>
      let aPlusB : RealExpr V := .add (.var a) (.var b)
      let bPlusC : RealExpr V := .add (.var b) (.var c)
      let aPlusBPlusC : RealExpr V := .add aPlusB (.var c)
      let bossX : RealExpr V := .mul (.rat 10) (.var a)
      let bossY : RealExpr V := .mul (.rat 5) bPlusC
      let boss : GExpr V .set :=
        .cylZ bossX bossY (.rat 4) (.rat 3) (.rat 10)
      let h1 : GExpr V .set :=
        .cylZ (.mul (.rat 6) (.var a)) (.mul (.rat 5) (.var b))
          (.rat 2) (.rat (-1)) (.rat 11)
      let h2 : GExpr V .set :=
        .cylZ (.mul (.rat 10) (.var c)) (.mul (.rat 5) (.var a))
          (.rat 2) (.rat (-1)) (.rat 11)
      let h3 : GExpr V .set :=
        .cylZ (.mul (.rat 5) aPlusBPlusC) (.mul (.rat 5) aPlusB)
          (.rat 2) (.rat (-1)) (.rat 11)
      let hBoss : GExpr V .set :=
        .cylZ bossX bossY (.rat 2) (.rat (-1)) (.rat 11)
      .csg .diff (.csg .union plate boss) (.unionAll [h1, h2, h3, hBoss])

/-! ## 2. Demo 2: Apollonius 3-Tangent Pocket (`ℚ(√2)`) -/

/-- Unfiltered Apollonius external-tangency equations for unknown circle `(cx, cy, r)`
externally tangent to `(0, 0, r=4)`, `(12, 0, r=2)`, and `(0, 12, r=2)`.
Admits two real algebraic roots (`r = (-33 ± 105√2) / 17`), so without `r > 0`
`theSolve` fails closed. -/
def apolloniusSysNoPos {V : GTy → Type} : PolySystem V 3 :=
  let ix : Fin 3 := ⟨0, Nat.zero_lt_succ 2⟩
  let iy : Fin 3 := ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ 1)⟩
  let ir : Fin 3 := ⟨2, Nat.lt_succ_self 2⟩
  { eqs :=
      [ tangentCircleCircleEq (polyVar ix) (polyVar iy) (polyVar ir)
          (polyRat 0) (polyRat 0) (polyRat 4),
        tangentCircleCircleEq (polyVar ix) (polyVar iy) (polyVar ir)
          (polyRat 12) (polyRat 0) (polyRat 2),
        tangentCircleCircleEq (polyVar ix) (polyVar iy) (polyVar ir)
          (polyRat 0) (polyRat 12) (polyRat 2) ]
    ineqs := [] }

/-- Exact 3-circle Apollonius external tangency system with branch guard `r > 0`.
Unique real solution in `ℚ(√2)`:
`cx = cy = (210 + 35√2) / 34 ≈ 7.6323`, `r = (-33 + 105√2) / 17 ≈ 6.7937`. -/
def apolloniusSys {V : GTy → Type} : PolySystem V 3 :=
  let ir : Fin 3 := ⟨2, Nat.lt_succ_self 2⟩
  { eqs := apolloniusSysNoPos.eqs
    ineqs := [⟨polyVar ir, .gt⟩] }

/-- Apollonius 3-tangent pocket plate `[-8, 22] × [-8, 22] × [0, 8]`:
mills the exact blind Apollonius pocket (`z ∈ [3, 9]`, center `(cx, cy)`, radius `r`)
and drills three concentric mounting bores at `(0, 0)` (`r = 5/2`), `(12, 0)` (`r = 1`),
and `(0, 12)` (`r = 1`), preserving `≥ 1 mm` solid walls (zero tangent pinch edges). -/
def apolloniusPocketDemo : ClosedGExpr .set := fun V =>
  let plate : GExpr V .set :=
    .box3 (.rat (-8)) (.rat (-8)) (.rat 0) (.rat 22) (.rat 22) (.rat 8)
  let bore1 : GExpr V .set :=
    .cylZ (.rat 0) (.rat 0) (.rat (5 / 2)) (.rat (-1)) (.rat 9)
  let bore2 : GExpr V .set :=
    .cylZ (.rat 12) (.rat 0) (.rat 1) (.rat (-1)) (.rat 9)
  let bore3 : GExpr V .set :=
    .cylZ (.rat 0) (.rat 12) (.rat 1) (.rat (-1)) (.rat 9)
  .theSolve apolloniusSys fun sol =>
    letVec3 sol fun cx cy r =>
      let pocket : GExpr V .set :=
        .cylZ (.var cx) (.var cy) (.var r) (.rat 3) (.rat 9)
      .csg .diff plate (.unionAll [pocket, bore1, bore2, bore3])

/-! ## 3. Demo 3: Exact Regular Pentagon Flange (`ℚ(sin(2π/5))`, degree 4) -/

/-- Exact degree-4 algebraic system defining `(c, s) = (cos(2π/5), sin(2π/5))`:
`4 c^2 + 2 c - 1 = 0`, `s^2 + c^2 - 1 = 0`, `c > 0`, `s > 0`. -/
def pentagonSys {V : GTy → Type} : PolySystem V 2 :=
  let ic : Fin 2 := ⟨0, Nat.zero_lt_succ 1⟩
  let is_ : Fin 2 := ⟨1, Nat.lt_succ_self 1⟩
  let eqCos : PolyExpr V 2 :=
    polySub
      (polyAdd (polyScale (.rat 4) (polySq (polyVar ic)))
        (polyScale (.rat 2) (polyVar ic)))
      (polyRat 1)
  let eqUnit : PolyExpr V 2 :=
    polySub (polyAdd (polySq (polyVar is_)) (polySq (polyVar ic))) (polyRat 1)
  { eqs := [eqCos, eqUnit]
    ineqs := [⟨polyVar ic, .gt⟩, ⟨polyVar is_, .gt⟩] }

/-- Exact regular pentagonal flange extruded over `z ∈ [0, 8]` at circumradius `R = 25`
using exact CCW vertices in `ℚ(sin(2π/5))`, minus a central bore (`r = 6`) and 5 exact
bolt-circle through-holes (`r_bolt = 2`) placed at radius `14` along the 5 vertex rays. -/
def pentagonFlangeDemo : ClosedGExpr .set := fun V =>
  .theSolve pentagonSys fun sol =>
    letVec2 sol fun c s =>
      let c2 : RealExpr V :=
        .sub (.mul (.rat 2) (.mul (.var c) (.var c))) (.rat 1)
      let s2 : RealExpr V :=
        .mul (.rat 2) (.mul (.var c) (.var s))
      let rOut : RealExpr V := .rat 25
      let v0 : Pt2Expr V := (rOut, .rat 0)
      let v1 : Pt2Expr V := (.mul rOut (.var c), .mul rOut (.var s))
      let v2 : Pt2Expr V := (.mul rOut c2, .mul rOut s2)
      let v3 : Pt2Expr V := (.mul rOut c2, .neg (.mul rOut s2))
      let v4 : Pt2Expr V := (.mul rOut (.var c), .neg (.mul rOut (.var s)))
      let prism : GExpr V .set :=
        .extrudePolyZ [v0, v1, v2, v3, v4] (.rat 0) (.rat 8)
      let centralBore : GExpr V .set :=
        .cylZ (.rat 0) (.rat 0) (.rat 6) (.rat (-1)) (.rat 9)
      let rBolt : RealExpr V := .rat 14
      let b0 : GExpr V .set :=
        .cylZ rBolt (.rat 0) (.rat 2) (.rat (-1)) (.rat 9)
      let b1 : GExpr V .set :=
        .cylZ (.mul rBolt (.var c)) (.mul rBolt (.var s))
          (.rat 2) (.rat (-1)) (.rat 9)
      let b2 : GExpr V .set :=
        .cylZ (.mul rBolt c2) (.mul rBolt s2)
          (.rat 2) (.rat (-1)) (.rat 9)
      let b3 : GExpr V .set :=
        .cylZ (.mul rBolt c2) (.neg (.mul rBolt s2))
          (.rat 2) (.rat (-1)) (.rat 9)
      let b4 : GExpr V .set :=
        .cylZ (.mul rBolt (.var c)) (.neg (.mul rBolt (.var s)))
          (.rat 2) (.rat (-1)) (.rat 9)
      .csg .diff prism (.unionAll [centralBore, b0, b1, b2, b3, b4])

/-! ## 4. Demo 4: Coupled 3D Tripod Boss (`ℝ³` 3-Sphere Intersection) -/

/-- Unfiltered 3-sphere intersection in `ℝ³` over `(x, y, z)` anchored at
`A1 = (0, 0, 0)` (`L1 = 21`), `A2 = (20, 0, 0)` (`L2 = 19`), and `A3 = (8, 18, 0)`
(`L3 = 13`). Admits both `(12, 13, 8√2)` and `(12, 13, -8√2)`, so without `z > 0`
`theSolve` fails closed. -/
def tripodSysNoZPos {V : GTy → Type} : PolySystem V 3 :=
  let ix : Fin 3 := ⟨0, Nat.zero_lt_succ 2⟩
  let iy : Fin 3 := ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ 1)⟩
  let iz : Fin 3 := ⟨2, Nat.lt_succ_self 2⟩
  let x := polyVar ix
  let y := polyVar iy
  let z := polyVar iz
  { eqs :=
      [ polySub (distSq3D x y z (polyRat 0) (polyRat 0) (polyRat 0)) (polyRat 441),
        polySub (distSq3D x y z (polyRat 20) (polyRat 0) (polyRat 0)) (polyRat 361),
        polySub (distSq3D x y z (polyRat 8) (polyRat 18) (polyRat 0)) (polyRat 169) ]
    ineqs := [] }

/-- Coupled 3-sphere intersection system in `ℝ³` with upper-hemisphere guard `z > 0`.
Unique exact solution: `(x, y, z) = (12, 13, 8√2)` (`z ≈ 11.3137`). -/
def tripodSys {V : GTy → Type} : PolySystem V 3 :=
  let iz : Fin 3 := ⟨2, Nat.lt_succ_self 2⟩
  { eqs := tripodSysNoZPos.eqs
    ineqs := [⟨polyVar iz, .gt⟩] }

/-- Coupled 3D tripod boss: base plate `[-4, 24] × [-4, 22] × [0, 4]` unioned with a
transverse vertical boss pillar (`r = 3`, `z ∈ [2, z_apex]`) and spherical cap
(`r = 5` at `(x_apex, y_apex, z_apex)`), drilled with a coaxial through-bore
(`r = 3/2`, `z ∈ [-1, z_apex + 6]`). Every intersection is strictly transverse. -/
def tripodBossDemo : ClosedGExpr .set := fun V =>
  let plate : GExpr V .set :=
    .box3 (.rat (-4)) (.rat (-4)) (.rat 0) (.rat 24) (.rat 22) (.rat 4)
  .theSolve tripodSys fun sol =>
    letVec3 sol fun ax ay az =>
      let pillar : GExpr V .set :=
        .cylZ (.var ax) (.var ay) (.rat 3) (.rat 2) (.var az)
      let cap : GExpr V .set :=
        .sphere (.var ax) (.var ay) (.var az) (.rat 5)
      let bore : GExpr V .set :=
        .cylZ (.var ax) (.var ay) (.rat (3 / 2))
          (.rat (-1)) (.add (.var az) (.rat 6))
      .csg .diff (.csg .union (.csg .union plate pillar) cap) bore

/-! ## 5. Canonical v0.2 Demo Registry & Verified Interior/Exterior Probes -/

/-- Canonical list of all four flagship v0.2 CAD demos `(name, prog)`. -/
def allDemosV02 : List (String × ClosedGExpr .set) :=
  [ ("truss_3radical", truss3RadicalDemo),
    ("apollonius_pocket", apolloniusPocketDemo),
    ("pentagon_flange", pentagonFlangeDemo),
    ("tripod_boss", tripodBossDemo) ]

/-- Verified exact rational `(probeIn, probeOut)` coordinates for each v0.2 demo. -/
def allDemosV02Probes : List (String × (Rat × Rat × Rat) × (Rat × Rat × Rat)) :=
  [ ("truss_3radical", ((3, 3, 3), (27, 16, 3))),
    ("apollonius_pocket", ((18, 18, 4), (8, 8, 5))),
    ("pentagon_flange", ((10, 0, 4), (0, 0, 4))),
    ("tripod_boss", ((2, 2, 2), (12, 13, 2))) ]

end

end LeanQbe.T.Examples.BRep.Query.Ref
