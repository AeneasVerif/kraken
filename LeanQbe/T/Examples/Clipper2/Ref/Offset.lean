/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Clipper2.Ref.Core
public import LeanQbe.T.Examples.Clipper2.Ref.CoreArith
public import LeanQbe.T.Examples.Clipper2.Ref.Engine


/-!
  LeanQbe.T.Examples.Clipper2.Ref.Offset: Faithful Lean 4 reference model of
  `CPP/Clipper2Lib/src/clipper.offset.cpp` and `clipper.offset.h` (with commits
  `64b7d6e` restoring Seth Hillbrand's `master:USINGZ.md` contract and `8a2788e`
  applying unconditional per-hole `FillRule::Negative` cleaning across all 4
  `JoinType`s and all deltas, keeping `DoRound` inscribed).
  Strictly `[P-Ref]`-clean (`0` theorems/lemmas, `0` C0/Spec/Proof imports).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Clipper2.Ref

@[expose] public section

/-! ## 1. Offset Enumerations & Exact 2D Rational Vector Primitives -/

/-- Join styles matching `Clipper2Lib::JoinType` (`clipper.offset.h:19`). -/
inductive JoinType where
  | square
  | bevel
  | round
  | miter
  deriving DecidableEq, Inhabited

/-- End styles matching `Clipper2Lib::EndType` (`clipper.offset.h:23`). -/
inductive EndType where
  | polygon
  | joined
  | butt
  | square
  | round
  deriving DecidableEq, Inhabited

/-- 2D rational vector for exact geometric and IEEE-754 perturbation analysis. -/
structure VecQ where
  x : Rat
  y : Rat
  deriving Inhabited

def VecQ.add (u v : VecQ) : VecQ := ⟨u.x + v.x, u.y + v.y⟩
def VecQ.sub (u v : VecQ) : VecQ := ⟨u.x - v.x, u.y - v.y⟩
def VecQ.scale (s : Rat) (u : VecQ) : VecQ := ⟨s * u.x, s * u.y⟩
def VecQ.dot (u v : VecQ) : Rat := u.x * v.x + u.y * v.y
/-- 2D cross product matching `Clipper2Lib::CrossProduct(vec1, vec2) = v1.y*v2.x - v2.y*v1.x`. -/
def VecQ.crossC2 (u v : VecQ) : Rat := u.y * v.x - v.y * u.x
def VecQ.normSq (u : VecQ) : Rat := u.x * u.x + u.y * u.y
def VecQ.perpCCW (u : VecQ) : VecQ := ⟨-u.y, u.x⟩
def VecQ.perpCW (u : VecQ) : VecQ := ⟨u.y, -u.x⟩
def VecQ.reflect (pt pivot : VecQ) : VecQ :=
  ⟨pivot.x + (pivot.x - pt.x), pivot.y + (pivot.y - pt.y)⟩

def PointQ.toVecQ (p : PointQ) : VecQ := ⟨p.x, p.y⟩
def VecQ.toPointQ (u : VecQ) (z : Int := 0) : PointQ := ⟨u.x, u.y, z⟩
def Point64.toVecQ (p : Point64) : VecQ := ⟨(p.x : Rat), (p.y : Rat)⟩
def PointI64.toVecQ (p : PointI64) : VecQ := ⟨(p.x.toInt : Rat), (p.y.toInt : Rat)⟩

/-- Linear interpolation `(1 - t) * p + t * q` along segment `[p, q]`. -/
def lerpQ (p q : VecQ) (t : Rat) : VecQ :=
  (p.scale (1 - t)).add (q.scale t)

/-- Exact rational clamp of parameter `t` to `[0, 1]`. -/
def clamp01Q (t : Rat) : Rat :=
  if t ≤ 0 then 0 else if t ≥ 1 then 1 else t

/--
  Exact rational translation of `GetLineIntersectPt<double>` (`clipper.core.h:1568-1618`):
  intersects segment `[ln1a, ln1b]` with line `(ln2a, ln2b)`, clamping `t` to `[0, 1]`
  (returning `fallback` if parallel `det = 0`).
-/
def lineIntersectClampedQ (ln1a ln1b ln2a ln2b fallback : VecQ) : VecQ :=
  let dx1 := ln1b.x - ln1a.x
  let dy1 := ln1b.y - ln1a.y
  let dx2 := ln2b.x - ln2a.x
  let dy2 := ln2b.y - ln2a.y
  let det := dy1 * dx2 - dy2 * dx1
  if det == 0 then fallback
  else
    let t := ((ln1a.x - ln2a.x) * dy2 - (ln1a.y - ln2a.y) * dx2) / det
    let tc := clamp01Q t
    ⟨ln1a.x + tc * dx1, ln1a.y + tc * dy1⟩

/-! ## 2. Exact Rational Models of All 4 `JoinType`s & `SetArcSteps` -/

/-- Exact rational translation of `ClipperOffset::DoBevel` (`offset.cpp:595-621`, `j ≠ k`). -/
def doBevelQ (v nk nj : VecQ) (delta : Rat) : VecQ × VecQ :=
  (v.add (nk.scale delta), v.add (nj.scale delta))

/-- Exact rational translation of `ClipperOffset::DoMiter` (`clipper.offset.cpp:665-689`). -/
def doMiterQ (v nk nj : VecQ) (delta : Rat) : VecQ :=
  let cosA := nk.dot nj
  let q := delta / (cosA + 1)
  v.add ((nk.add nj).scale q)

/-- Exact `temp_lim_` threshold (`clipper.offset.cpp:1378-1380`). -/
def miterTempLim (miterLimit : Rat) : Rat :=
  if miterLimit ≤ 1 then 2 else 2 / (miterLimit * miterLimit)

/--
  Exact rational translation of `ClipperOffset::DoSquare` (`clipper.offset.cpp:623-663`, `j ≠ k`)
  given corner vertex `v = path[j]`, previous vertex `pk = path[k]`, incoming normal `nk`,
  outward bisector `vec`, and signed offset `delta`.
  Includes `GetLineIntersectPt(pt1, pt2, pt3, pt4, pt)` with `[0, 1]` clamping on `[pt1, pt2]`.
-/
def doSquareQ (v pk nk vec : VecQ) (delta : Rat) : VecQ × VecQ :=
  let absDelta := ratAbs delta
  let ptQ := v.add (vec.scale absDelta)
  let pt1 := ptQ.add (vec.perpCW.scale delta)
  let pt2 := ptQ.sub (vec.perpCW.scale delta)
  let pt3 := pk.add (nk.scale delta)
  let pt4 := v.add (nk.scale delta)
  let pt := lineIntersectClampedQ pt1 pt2 pt3 pt4 ptQ
  (pt, pt.reflect ptQ)

/--
  Clipper2 `DoRound` inscribed chord endpoints for a single arc step of central angle `Δθ`
  with half-angle `(c, s) = (cos(Δθ/2), sin(Δθ/2))`, centered at the origin with bisector
  vector `u0` and `uPerp = (-u0.y, u0.x)`.
  Clipper2's `DoRound` is ALWAYS inscribed: vertices lie on `C(0, R)` and chords dip inward
  by sagitta `R * (1 - c)`.
-/
def inscribedChordLeft (u0 : VecQ) (R c s : Rat) : VecQ :=
  ((u0.scale c).sub (u0.perpCCW.scale s)).scale R

def inscribedChordRight (u0 : VecQ) (R c s : Rat) : VecQ :=
  ((u0.scale c).add (u0.perpCCW.scale s)).scale R

/-- `floating_point_tolerance = 1e-12` (`clipper.offset.cpp:18`). -/
def offsetFpTol : Rat := (1 : Rat) / (1000000000000 : Rat)

/-- `arc_const = 0.002 = 1/500` (`clipper.offset.cpp:32`). -/
def offsetArcConst : Rat := (1 : Rat) / (500 : Rat)

/-- Nominal `arcTol` before `SetArcSteps` step caps (`clipper.offset.cpp:582-583`). -/
def nominalArcTol (absDelta arcTol : Rat) : Rat :=
  if arcTol > offsetFpTol then min absDelta arcTol else absDelta * offsetArcConst

/--
  Effective radial sagitta tolerance of `ClipperOffset::SetArcSteps` (`clipper.offset.cpp:581-588`),
  honestly accounting for BOTH:
  - the unconditional `abs_delta * PI` cap (`capSagitta = R * (1 - cos(1 / R))`), AND
  - the `ClampToRange()` `2^20` cap (`clampSagitta = R * (1 - cos(π / 2^20))`).
-/
def effectiveArcTol (absDelta arcTol : Rat) (clampToRange : Bool)
    (capSagitta clampSagitta : Rat) : Rat :=
  let nom := nominalArcTol absDelta arcTol
  let t1 := max nom capSagitta
  if clampToRange then max t1 clampSagitta else t1

/--
  Exact half-step cosine `c = cos(π / steps_per_360)` induced by `SetArcSteps`
  (`steps_per_360 = min(π / acos(1 - nom/R), R*π [, 2^20])`).
-/
def setArcStepsHalfCos (absDelta arcTol : Rat) (clampToRange : Bool)
    (cosCap cosClamp : Rat) : Rat :=
  let cNom := 1 - nominalArcTol absDelta arcTol / absDelta
  let c1 := min cNom cosCap
  if clampToRange then min c1 cosClamp else c1

/-! ## 3. Seth Hillbrand's `master:USINGZ.md` Contract (`clipper.offset.cpp:1107-1114`) -/

/-- Shared nonzero Z test across two crossing edges (`clipper.offset.cpp:1110-1112`). -/
def sharedNonZeroZ (bot1 top1 bot2 top2 : Point64) : Option Int :=
  if bot1.z != 0 && (bot1.z == bot2.z || bot1.z == top2.z) then some bot1.z
  else if bot2.z != 0 && bot2.z == top1.z then some bot2.z
  else if top1.z != 0 && top1.z == top2.z then some top1.z
  else none

/-- Complete `ClipperBase::SetZ` (`engine.cpp:1098-1127`) pre-population & Subject-first order. -/
def enginePrepareZ (defaultZ : Int) (pt1 : PathType)
    (e1bot e1top e2bot e2top ipRaw : Point64) :
    (Point64 × Point64 × Point64 × Point64 × Point64) :=
  let (b1, t1, b2, t2) :=
    if pt1 == .subject then (e1bot, e1top, e2bot, e2top)
    else (e2bot, e2top, e1bot, e1top)
  let z0 :=
    if ipRaw.eq2D b1 then b1.z
    else if ipRaw.eq2D t1 then t1.z
    else if ipRaw.eq2D b2 then b2.z
    else if ipRaw.eq2D t2 then t2.z
    else defaultZ
  (b1, t1, b2, t2, { ipRaw with z := z0 })

/--
  Stage-1 offset vertex and `OffsetPolygonCrossings` direct crossing corner Z rule
  (`master:USINGZ.md:13`, `clipper.offset.cpp:602-783, 887`): copies `vSrc.z` with `0`
  user callback calls and never alters `(ipRaw.x, ipRaw.y)`.
-/
def offsetDirectCornerZ (vSrc ipRaw : Point64) : (Point64 × Nat) :=
  ({ ipRaw with z := vSrc.z }, 0)

/--
  Faithful model of Seth Hillbrand's `master:USINGZ.md` `ClipperOffset::ZCB` (commit `64b7d6e`,
  `clipper.offset.cpp:1107-1114`) composed with `ClipperBase::SetZ`, tracking callback call count.
-/
def offsetCrossingZ (defaultZ : Int)
    (userCb : Option (Point64 → Point64 → Point64 → Point64 → Point64 → Point64))
    (pt1 : PathType) (e1bot e1top e2bot e2top ipRaw : Point64) : (Point64 × Nat) :=
  let (b1, t1, b2, t2, ipPre) := enginePrepareZ defaultZ pt1 e1bot e1top e2bot e2top ipRaw
  match sharedNonZeroZ b1 t1 b2 t2 with
  | some zShared => ({ ipPre with x := ipRaw.x, y := ipRaw.y, z := zShared }, 0)
  | none =>
    match userCb with
    | none => (ipPre, 0)
    | some cb =>
      let out := cb b1 t1 b2 t2 ipPre
      ({ ipPre with x := ipRaw.x, y := ipRaw.y, z := out.z }, 1)

/-! ## 4. Exact Rational Closed-Polygon Offset Pipeline & Winding Semantics (`8a2788e`) -/

/-- Exact rational cross product `(b - a) × (c - b)` for `PointQ`. -/
def cross2Q (a b c : PointQ) : Rat :=
  (b.x - a.x) * (c.y - b.y) - (b.y - a.y) * (c.x - b.x)

/-- Point `q` lies on closed segment `[a, b]` in exact `ℚ²`. -/
def pointOnSegQ (q a b : PointQ) : Prop :=
  cross2Q a b q = 0 ∧
  min a.x b.x ≤ q.x ∧ q.x ≤ max a.x b.x ∧
  min a.y b.y ≤ q.y ∧ q.y ≤ max a.y b.y

/-- Point `q` lies on some edge of a closed `PathQ`. -/
def OffsetLiesOnPathQ (q : PointQ) (path : PathQ) : Prop :=
  ∃ i : Nat, i < path.size ∧
    pointOnSegQ q path[i]! path[(i + 1) % path.size]!

/-- Point `q` lies on some edge of any path in `paths : List PathQ`. -/
def OffsetLiesOnAnyEdgeQ (q : PointQ) (paths : List PathQ) : Prop :=
  ∃ p ∈ paths, OffsetLiesOnPathQ q p

/-- Exact rational Dan Sunday winding number of closed `PathQ` around `pt`. -/
def windingNumberQ (pt : PointQ) (path : PathQ) : Int :=
  let n := path.size
  if n < 3 then 0
  else
    (List.range n).foldl (fun wn i =>
      let a := path[i]!
      let b := path[(i + 1) % n]!
      if a.y ≤ pt.y then
        if b.y > pt.y && cross2Q a b pt > 0 then wn + 1 else wn
      else
        if b.y ≤ pt.y && cross2Q a b pt < 0 then wn - 1 else wn) 0

/-- Total rational winding number summed across a list of closed contours. -/
def offsetTotalWindingQ (pt : PointQ) (paths : List PathQ) : Int :=
  paths.foldl (fun acc p => acc + windingNumberQ pt p) 0

/--
  Convert a closed `PathQ` (with `size ≥ 3`) into directed rational edges whose
  `totalWindingEdgesQ` matches Dan Sunday `windingNumberQ` (`CCW = +1`, `CW = -1`),
  aligning Y-up `shoelace2`/`windingNumberQ` orientation with `Ref.Engine.edgeWindQ`.
-/
def offsetPathQToEdges (p : PathQ) : List DirectedEdgeQ :=
  if p.size < 3 then [] else (pathQToEdges p).map DirectedEdgeQ.rev

/--
  Concrete exact-`ℚ` scanbeam `Union` with optional `ReverseSolution`, backed directly by
  `Ref.Engine.unionEdgesExactQ` (proved exact and bridge-free in `EngineSweepMath.lean` —
  zero uninstantiated union hypotheses).
-/
def unionEdgesExactQRev (fr : FillRule) (reverseSol : Bool) (es : List DirectedEdgeQ) :
    List DirectedEdgeQ :=
  let out := unionEdgesExactQ fr es
  if reverseSol then out.map DirectedEdgeQ.rev else out

/-- Delta spec covering constant `delta` (including `< 0`, `|delta| < 1/2`) and callback. -/
inductive OffsetDeltaSpecQ where
  | constDelta (delta : Rat)
  | callback (cb : PathQ → Array VecQ → Nat → Nat → Rat)

/-- Executable rational geometry oracle for normals, bisectors, and `DoRound` steps. -/
structure OffsetGeomOracleQ where
  unitNormal : PointQ → PointQ → VecQ
  avgUnitVec : VecQ → VecQ → VecQ
  /-- Given `(delta, arcTol, sinA, cosA)`, returns `(stepCount, stepCos, stepSin)`. -/
  arcParams  : Rat → Rat → Rat → Rat → (Nat × Rat × Rat)
  /-- Approximate edge length for `OffsetPolygonCrossings` reach guard. -/
  edgeLen    : PointQ → PointQ → Rat

def buildNormalsQ (oracle : OffsetGeomOracleQ) (path : PathQ) : Array VecQ :=
  let n := path.size
  if n == 0 then #[]
  else
    (List.range n).foldl (fun acc i =>
      acc.push (oracle.unitNormal path[i]! path[(i + 1) % n]!)) #[]

def doRoundArcLoopQ (v : VecQ) (z : Int) (stepCos stepSin : Rat) :
    Nat → VecQ → Array PointQ → Array PointQ
  | 0, _, acc => acc
  | rem + 1, off, acc =>
    let off' : VecQ := ⟨off.x * stepCos - stepSin * off.y, off.x * stepSin + off.y * stepCos⟩
    doRoundArcLoopQ v z stepCos stepSin rem off' (acc.push ((v.add off').toPointQ z))

/-- Single-vertex Stage-1 offset step matching `OffsetPoint` (`clipper.offset.cpp:731-802`). -/
def offsetPointQ (oracle : OffsetGeomOracleQ) (jt : JoinType) (miterLimit arcTol : Rat)
    (deltaSpec : OffsetDeltaSpecQ) (isReversed : Bool)
    (path : PathQ) (norms : Array VecQ) (j k : Nat) (acc : Array PointQ) : Array PointQ :=
  let pj := path[j]!
  let pk := path[k]!
  if pj.x == pk.x && pj.y == pk.y then acc
  else
    let nj := norms[j]!
    let nk := norms[k]!
    let sinA := nj.crossC2 nk
    let cosA := nj.dot nk
    let rawD :=
      match deltaSpec with
      | .constDelta d => d
      | .callback cb => cb path norms j k
    let gd := if isReversed then -rawD else rawD
    if ratAbs gd ≤ offsetFpTol then
      acc.push pj
    else
      let nextPt := path[(j + 1) % path.size]!
      let concave :=
        if cosA > -((999 : Rat) / 1000) then decide (sinA * gd < 0)
        else decide (cross2Q pk pj nextPt * gd < 0)
      if concave then
        let p1 := (pj.toVecQ.add (nk.scale gd)).toPointQ pj.z
        let p3 := (pj.toVecQ.add (nj.scale gd)).toPointQ pj.z
        ((acc.push p1).push pj).push p3
      else if cosA > ((999 : Rat) / 1000) && jt != .round then
        acc.push ((doMiterQ pj.toVecQ nk nj gd).toPointQ pj.z)
      else match jt with
      | .miter =>
        if cosA > miterTempLim miterLimit - 1 then
          acc.push ((doMiterQ pj.toVecQ nk nj gd).toPointQ pj.z)
        else
          let vec := oracle.avgUnitVec nk.perpCCW nj.perpCW
          let (p1, p2) := doSquareQ pj.toVecQ pk.toVecQ nk vec gd
          (acc.push (p1.toPointQ pj.z)).push (p2.toPointQ pj.z)
      | .round =>
        let (steps, sc, ss) := oracle.arcParams gd arcTol sinA cosA
        let off0 := nk.scale gd
        let acc1 := acc.push ((pj.toVecQ.add off0).toPointQ pj.z)
        let acc2 := doRoundArcLoopQ pj.toVecQ pj.z sc ss (steps - 1) off0 acc1
        acc2.push ((pj.toVecQ.add (nj.scale gd)).toPointQ pj.z)
      | .bevel =>
        let (p1, p2) := doBevelQ pj.toVecQ nk nj gd
        (acc.push (p1.toPointQ pj.z)).push (p2.toPointQ pj.z)
      | .square =>
        let vec := oracle.avgUnitVec nk.perpCCW nj.perpCW
        let (p1, p2) := doSquareQ pj.toVecQ pk.toVecQ nk vec gd
        (acc.push (p1.toPointQ pj.z)).push (p2.toPointQ pj.z)

/-- Direct crossing-corner Stage-1 pass matching `OffsetPolygonCrossings` (`offset.cpp:845-894`). -/
def offsetPolygonCrossingsQ (oracle : OffsetGeomOracleQ) (jt : JoinType) (miterLimit arcTol : Rat)
    (concaveCrossings : Bool) (deltaSpec : OffsetDeltaSpecQ) (isReversed : Bool)
    (path : PathQ) (norms : Array VecQ) (gd : Rat) : PathQ :=
  let n := path.size
  let reach := fun (j k : Nat) =>
    let nj := norms[j]!
    let nk := norms[k]!
    let sinA := nj.crossC2 nk
    let cosA := nj.dot nk
    if sinA * gd ≥ 0 || cosA < 0 then (0 : Rat)
    else if !concaveCrossings && ratAbs gd * (1 - cosA) ≥ 2 then (0 : Rat)
    else ratAbs (gd * sinA) + 1
  (List.range n).foldl (fun acc j =>
    let k := if j == 0 then n - 1 else j - 1
    let next := (j + 1) % n
    let rj := reach j k
    let rk := reach k (if k == 0 then n - 1 else k - 1)
    let rn := reach next j
    if rj > 0 && rk + rj ≤ oracle.edgeLen path[k]! path[j]! &&
       rj + rn ≤ oracle.edgeLen path[j]! path[next]! then
      let pj := path[j]!
      acc.push ((doMiterQ pj.toVecQ norms[k]! norms[j]! gd).toPointQ pj.z)
    else
      offsetPointQ oracle jt miterLimit arcTol deltaSpec isReversed path norms j k acc) #[]

/-- Stage-1 raw contour offsetter matching `OffsetPolygon` (`offset.cpp:804-822`, `|delta|<0.5`). -/
def offsetPolygonRawQ (oracle : OffsetGeomOracleQ) (jt : JoinType) (miterLimit arcTol : Rat)
    (nonNegativeInput : Bool) (deltaSpec : OffsetDeltaSpecQ) (isReversed : Bool)
    (path : PathQ) : PathQ :=
  match deltaSpec with
  | .constDelta d =>
    if ratAbs d < (1 : Rat) / 2 then
      if isReversed then path.reverse else path
    else
      let n := path.size
      if n == 0 then #[]
      else
        let norms := buildNormalsQ oracle path
        let gd := if isReversed then -d else d
        let shrinking := d < 0 && d > -((2^44 : Nat) : Rat)
        let concaveCrossings :=
          nonNegativeInput && d > 0 && d < ((2^44 : Nat) : Rat) && jt == .round
        let raw :=
          if (!concaveCrossings && !shrinking) || n < 3 then
            (List.range n).foldl (fun acc j =>
              let k := if j == 0 then n - 1 else j - 1
              offsetPointQ oracle jt miterLimit arcTol deltaSpec isReversed path norms j k acc) #[]
          else
            offsetPolygonCrossingsQ oracle jt miterLimit arcTol concaveCrossings
              deltaSpec isReversed path norms gd
        if isReversed then raw.reverse else raw
  | .callback _ =>
    let n := path.size
    if n == 0 then #[]
    else
      let norms := buildNormalsQ oracle path
      let raw :=
        (List.range n).foldl (fun acc j =>
          let k := if j == 0 then n - 1 else j - 1
          offsetPointQ oracle jt miterLimit arcTol deltaSpec isReversed path norms j k acc) #[]
      if isReversed then raw.reverse else raw

/-- Per-hole unconditional `FillRule::Negative` + `ReverseSolution=true` cleaning (`8a2788e`). -/
def cleanHoleQ (rawHole : PathQ) : List DirectedEdgeQ :=
  if rawHole.size ≥ 3 then unionEdgesExactQRev .negative true (offsetPathQToEdges rawHole) else []

/-- All Stage-1 raw offset directed edges (outers + raw holes) prior to per-hole cleaning. -/
def offsetStage1RawEdgesQ (oracle : OffsetGeomOracleQ)
    (jt : JoinType) (miterLimit arcTol : Rat) (nonNegativeInput isReversed : Bool)
    (deltaSpec : OffsetDeltaSpecQ) (outers holes : List PathQ) : List DirectedEdgeQ :=
  let rawOuters :=
    (outers.map (offsetPolygonRawQ oracle jt miterLimit arcTol nonNegativeInput deltaSpec
      isReversed)).flatMap offsetPathQToEdges
  let rawHoles :=
    (holes.map (offsetPolygonRawQ oracle jt miterLimit arcTol nonNegativeInput deltaSpec
      isReversed)).flatMap offsetPathQToEdges
  rawOuters ++ rawHoles

/-- Stage-1 outer offsets + unconditionally cleaned hole offsets feeding Stage-2 `Union`. -/
def offsetStage2InputsQ (oracle : OffsetGeomOracleQ)
    (jt : JoinType) (miterLimit arcTol : Rat) (nonNegativeInput isReversed : Bool)
    (deltaSpec : OffsetDeltaSpecQ) (outers holes : List PathQ) : List DirectedEdgeQ :=
  let rawOuters :=
    (outers.map (offsetPolygonRawQ oracle jt miterLimit arcTol nonNegativeInput deltaSpec
      isReversed)).flatMap offsetPathQToEdges
  let cleanedHoles :=
    (holes.map (fun h =>
      let rawH :=
        offsetPolygonRawQ oracle jt miterLimit arcTol nonNegativeInput deltaSpec isReversed h
      cleanHoleQ rawH)).flatten
  rawOuters ++ cleanedHoles

/-- Complete concrete two-stage closed-polygon `ClipperOffset::Execute` (`8a2788e`). -/
def offsetExecuteClosedQ (oracle : OffsetGeomOracleQ)
    (jt : JoinType) (miterLimit arcTol : Rat) (nonNegativeInput isReversed reverseSol : Bool)
    (deltaSpec : OffsetDeltaSpecQ) (outers holes : List PathQ) : List DirectedEdgeQ :=
  let stage2 :=
    offsetStage2InputsQ oracle jt miterLimit arcTol nonNegativeInput isReversed
      deltaSpec outers holes
  unionEdgesExactQRev .positive reverseSol stage2

/-! ## 5. Scalar Winding-Clean Helpers & Concrete `Path64` Winding Predicates -/

/--
  Per-hole cleaned winding under `FillRule::Negative` + `ReverseSolution(true)` (`8a2788e`):
  in `OffsetPolygon` and the `|delta| < 0.5` path, `path_out` is orientation-normalized first
  when `isReversed`, so cleaned holes carry `-1` on `{w < 0}` and `0` elsewhere (`isReversed = true`
  tracks the isomorphic pre-reversal sign convention).
-/
def cleanHoleWinding (isReversed : Bool) (w : Int) : Int :=
  if !isReversed then
    if w < 0 then -1 else 0
  else
    if w > 0 then 1 else 0

/-- Final fill predicate (`Positive` after `OffsetPolygon` orientation normalization). -/
def isFilledOffset (isReversed : Bool) (w : Int) : Bool :=
  if !isReversed then decide (w > 0) else decide (w < 0)

/-- Whether a point lies inside a hole according to its raw winding `w`. -/
def isInsideHole (isReversed : Bool) (w : Int) : Bool :=
  if !isReversed then decide (w < 0) else decide (w > 0)

/-- Sum of cleaned hole windings across any list of holes. -/
def sumCleanedHoles (isReversed : Bool) (ws : List Int) : Int :=
  ws.foldl (fun acc w => acc + cleanHoleWinding isReversed w) 0

/-- Exact integer winding number of a closed `Path64` around `pt` (Dan Sunday's rule). -/
def windingNumber64 (pt : Point64) (path : Path64) : Int :=
  let n := path.size
  if n < 3 then 0
  else
    (List.range n).foldl (fun wn i =>
      let a := path[i]!
      let b := path[(i + 1) % n]!
      if a.y ≤ pt.y then
        if b.y > pt.y && cross2 a b pt > 0 then wn + 1 else wn
      else
        if b.y ≤ pt.y && cross2 a b pt < 0 then wn - 1 else wn) 0

/--
  Valid clean polygon with holes (standard CCW outer, CW interior holes):
  `outer` has positive area (`shoelace2 outer > 0`), and every hole has negative area,
  at least 3 vertices, and all vertices strictly inside `outer`.
-/
def ValidSimplePolygonWithHoles (outer : Path64) (holes : List Path64) : Prop :=
  shoelace2 outer > 0 ∧
  ∀ h ∈ holes,
    shoelace2 h < 0 ∧
    h.size ≥ 3 ∧
    ∀ p ∈ h.toList, pointInPolygon64 p outer = .isInside

/-! ## 6. Track B: Fixed-Width `Int64` & IEEE-754 Binary64 (`IsIEEE64Rounding`) Offset Models -/

/--
  Universal IEEE-754 binary64 `std::sqrt` contract over `ℚ` (pure `Init`, zero extra axioms):
  for every positive normal value `q` (`f64MinNormal ≤ q ≤ f64MaxFinite`), `h = fsqrt q > 0`
  satisfies `(1 - u)² q ≤ h² ≤ (1 + u)² q` where `u = f64Eps = 2^(-53)`.
  Non-vacuously inhabited for every positive rational `q` (including non-squares like `2`).
-/
structure IsIEEE64Sqrt (fsqrt : Rat → Rat) : Prop where
  pos   : ∀ q : Rat, 0 < q → q ≤ f64MaxFinite → 0 < fsqrt q
  bound : ∀ q : Rat, f64MinNormal ≤ q → q ≤ f64MaxFinite →
    (1 - f64Eps) * (1 - f64Eps) * q ≤ fsqrt q * fsqrt q ∧
    fsqrt q * fsqrt q ≤ (1 + f64Eps) * (1 + f64Eps) * q

/-- Round a `double` coordinate pair `(x, y)` to `Point64` via `FE_TONEAREST` (`roundEvenRat`). -/
def roundPtToPoint64 (x y : Rat) (z : Int := 0) : Point64 :=
  { x := roundEvenRat x, y := roundEvenRat y, z := z }

/-- Coordinate saturation matching `SaturateToCoordRange` (`clipper.offset.cpp:93-103`). -/
def saturateCoord64 (v : Int) : Int :=
  min MAX_COORD (max MIN_COORD v)

def saturatePath64 (p : Path64) : Path64 :=
  p.map (fun pt => { pt with x := saturateCoord64 pt.x, y := saturateCoord64 pt.y })

/--
  Exact IEEE-754 binary64 model of `GetUnitNormal` (`clipper.offset.cpp:167-176`)
  parameterized by any compliant rounding `rn` and square root `fsqrt`.
-/
def getUnitNormalF64 (rn fsqrt : Rat → Rat) (p1 p2 : PointI64) : VecQ :=
  if p1.x == p2.x && p1.y == p2.y then ⟨0, 0⟩
  else
    let dx := rn ((p2.x.toInt - p1.x.toInt : Int) : Rat)
    let dy := rn ((p2.y.toInt - p1.y.toInt : Int) : Rat)
    let hSq := fadd64 rn (fmul64 rn dx dx) (fmul64 rn dy dy)
    let h := fsqrt hSq
    let invH := fdiv64 rn 1 h
    let ux := fmul64 rn dx invH
    let uy := fmul64 rn dy invH
    ⟨uy, -ux⟩

/-- Exact IEEE-754 `GetPerpendic` (`clipper.offset.cpp:213-220`) rounded to `Point64`. -/
def getPerpendicF64 (rn : Rat → Rat) (v : PointI64) (n : VecQ) (delta : Rat) : Point64 :=
  let vx := rn (v.x.toInt : Rat)
  let vy := rn (v.y.toInt : Rat)
  let ox := fadd64 rn vx (fmul64 rn n.x delta)
  let oy := fadd64 rn vy (fmul64 rn n.y delta)
  roundPtToPoint64 ox oy v.z.toInt

/-- Exact IEEE-754 `DoBevel` (`clipper.offset.cpp:595-621`, `j ≠ k`) rounded to `Point64`. -/
def doBevelF64 (rn : Rat → Rat) (v : PointI64) (nk nj : VecQ) (delta : Rat) :
    Point64 × Point64 :=
  (getPerpendicF64 rn v nk delta, getPerpendicF64 rn v nj delta)

/-- Exact IEEE-754 `DoMiter` (`clipper.offset.cpp:665-689`) rounded to `Point64`. -/
def doMiterF64 (rn : Rat → Rat) (v : PointI64) (nk nj : VecQ) (delta : Rat) : Point64 :=
  let cosA := fadd64 rn (fmul64 rn nk.x nj.x) (fmul64 rn nk.y nj.y)
  let denom := fadd64 rn cosA 1
  let q := fdiv64 rn delta denom
  let sx := fadd64 rn nk.x nj.x
  let sy := fadd64 rn nk.y nj.y
  let ox := fadd64 rn (rn (v.x.toInt : Rat)) (fmul64 rn sx q)
  let oy := fadd64 rn (rn (v.y.toInt : Rat)) (fmul64 rn sy q)
  roundPtToPoint64 ox oy v.z.toInt

/-- Exact IEEE-754 `DoSquare` endpoints (`offset.cpp:623-663`, `j ≠ k`) rounded to `Point64`. -/
def doSquareF64 (rn : Rat → Rat) (v : PointI64) (ptExact ptQExact : VecQ) :
    Point64 × Point64 :=
  let px := rn ptExact.x
  let py := rn ptExact.y
  let qx := rn ptQExact.x
  let qy := rn ptQExact.y
  let rx := fadd64 rn qx (fsub64 rn qx px)
  let ry := fadd64 rn qy (fsub64 rn qy py)
  (roundPtToPoint64 px py v.z.toInt, roundPtToPoint64 rx ry v.z.toInt)

/-- One IEEE-754 iterative rotation step of `DoRound` (`clipper.offset.cpp:719-720`). -/
def doRoundRotStepF64 (rn : Rat → Rat) (off : VecQ) (stepCos stepSin : Rat) : VecQ :=
  ⟨fsub64 rn (fmul64 rn off.x stepCos) (fmul64 rn stepSin off.y),
   fadd64 rn (fmul64 rn off.x stepSin) (fmul64 rn off.y stepCos)⟩

/-- Emit one `DoRound` arc vertex rounded to `Point64` (`clipper.offset.cpp:722`). -/
def doRoundStepPtF64 (rn : Rat → Rat) (v : PointI64) (off : VecQ) : Point64 :=
  let ox := fadd64 rn (rn (v.x.toInt : Rat)) off.x
  let oy := fadd64 rn (rn (v.y.toInt : Rat)) off.y
  roundPtToPoint64 ox oy v.z.toInt

/-- `k`-step IEEE-754 iterative `DoRound` rotation (`clipper.offset.cpp:717-726`). -/
def doRoundIterVecF64 (rn : Rat → Rat) (stepCos stepSin : Rat) : Nat → VecQ → VecQ
  | 0, off => off
  | k + 1, off => doRoundIterVecF64 rn stepCos stepSin k (doRoundRotStepF64 rn off stepCos stepSin)

/-- All vertices of all `Path64` contours lie in `[-MAX_COORD, MAX_COORD]`. -/
def OffsetValidPaths64 (ps : Array Path64) : Prop :=
  ∀ p ∈ ps.toList, ∀ pt ∈ p.toList, ValidPoint pt

def path64ToPathQ (p : Path64) : PathQ :=
  p.map Point64.toPointQ

def OffsetLiesOnAnyEdge64Q (q : PointQ) (paths : Array Path64) : Prop :=
  OffsetLiesOnAnyEdgeQ q (paths.toList.map path64ToPathQ)

def offsetTotalWinding64Q (q : PointQ) (paths : Array Path64) : Int :=
  offsetTotalWindingQ q (paths.toList.map path64ToPathQ)

/--
  Constructively realizable discrete per-hole cleaning contract for integer `Clipper64`
  (`FillRule::Negative`, `ReverseSolution = true`, commit `8a2788e`):
  every cleaned integer contour array `cleanOp raw` contributes non-positive winding (`≤ 0`)
  at every off-edge point `q : PointQ` in `ℚ²`.
  Constructive non-vacuous inhabitation (including a non-trivial CW-contour-preserving witness
  attaining winding `-1`) is proved in `OffsetMath.lean`.
-/
structure IsDiscreteHoleCleaner64 (cleanOp : Array Path64 → Array Path64) : Prop where
  winding_nonpos :
    ∀ raw q, ¬ OffsetLiesOnAnyEdge64Q q (cleanOp raw) →
      offsetTotalWinding64Q q (cleanOp raw) ≤ 0

/-- Configuration for fixed-width `ClipperOffset` Stage-1 + per-hole cleaning (`8a2788e`). -/
structure ClipperOffsetConfig64 where
  joinType         : JoinType
  miterLimit       : Rat
  arcTolerance     : Rat
  nonNegativeInput : Bool
  clampToRange     : Bool
  isReversed       : Bool
  reverseSolution  : Bool

/-- Delta specification for `ClipperOffset` on integer `Path64`. -/
inductive OffsetDeltaSpec64 where
  | constDelta (delta : Rat)
  | callback (cb : Path64 → Array VecQ → Nat → Nat → Rat)

/-- Lift a `Path64` delta spec to `PathQ` for Stage-1 evaluation before integer rounding. -/
def OffsetDeltaSpec64.toSpecQ : OffsetDeltaSpec64 → OffsetDeltaSpecQ
  | .constDelta d => .constDelta d
  | .callback cb => .callback (fun pq norms j k =>
      cb (pq.map (fun pt => roundPtToPoint64 pt.x pt.y pt.z)) norms j k)

/-- Stage-1 integer contour offsetter (`OffsetPolygon` + `Point64` rounding + `|delta|<0.5`). -/
def offsetPolygonRaw64 (oracle : OffsetGeomOracleQ) (cfg : ClipperOffsetConfig64)
    (deltaSpec : OffsetDeltaSpec64) (path : Path64) : Path64 :=
  let raw :=
    match deltaSpec with
    | .constDelta d =>
      if ratAbs d < (1 : Rat) / 2 then
        if cfg.isReversed then path.reverse else path
      else
        let pq := offsetPolygonRawQ oracle cfg.joinType cfg.miterLimit cfg.arcTolerance
          cfg.nonNegativeInput deltaSpec.toSpecQ cfg.isReversed (path64ToPathQ path)
        pq.map (fun pt => roundPtToPoint64 pt.x pt.y pt.z)
    | .callback _ =>
      let pq := offsetPolygonRawQ oracle cfg.joinType cfg.miterLimit cfg.arcTolerance
        cfg.nonNegativeInput deltaSpec.toSpecQ cfg.isReversed (path64ToPathQ path)
      pq.map (fun pt => roundPtToPoint64 pt.x pt.y pt.z)
  if cfg.clampToRange then saturatePath64 raw else raw

/-- Unconditional per-hole discrete `Clipper64(Union, FillRule::Negative, ReverseSolution=true)`. -/
def cleanHole64 (cleanOp : Array Path64 → Array Path64) (rawHole : Path64) : Array Path64 :=
  if rawHole.size ≥ 3 then cleanOp #[rawHole] else #[]

/-- Stage-1 integer offsets + per-hole discrete cleaning feeding Stage-2 `Clipper64`. -/
def clipperOffsetStage1AndCleanHoles64 (oracle : OffsetGeomOracleQ)
    (cleanOp : Array Path64 → Array Path64)
    (cfg : ClipperOffsetConfig64) (deltaSpec : OffsetDeltaSpec64)
    (outers holes : Array Path64) : Array Path64 :=
  let rawOuters := outers.map (offsetPolygonRaw64 oracle cfg deltaSpec)
  let cleanedHoles :=
    holes.foldl (fun acc h =>
      acc ++ cleanHole64 cleanOp (offsetPolygonRaw64 oracle cfg deltaSpec h)) #[]
  rawOuters ++ cleanedHoles

/-- Full two-stage discrete `ClipperOffset` execution (`8a2788e`). -/
def clipperOffsetExecute64 (oracle : OffsetGeomOracleQ)
    (cleanOp : Array Path64 → Array Path64)
    (stage2UnionOp : FillRule → Bool → Array Path64 → Array Path64)
    (cfg : ClipperOffsetConfig64) (deltaSpec : OffsetDeltaSpec64)
    (outers holes : Array Path64) : Array Path64 :=
  let stage2 := clipperOffsetStage1AndCleanHoles64 oracle cleanOp cfg deltaSpec outers holes
  stage2UnionOp .positive cfg.reverseSolution stage2

end

end LeanQbe.T.Examples.Clipper2.Ref
