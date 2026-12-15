/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Clipper2.Ref.Core


/-!
  LeanQbe.T.Examples.Clipper2.Ref.Offset: Faithful Lean 4 reference model of
  `CPP/Clipper2Lib/src/clipper.offset.cpp` (inscribed `DoRound` specification for #1105,
  plus correctness fixes O1 and O3 resolving Issue #1087, Issue #1110, and constant-delta
  `Bevel` hole leaks).
  Strictly `[P-Ref]`-clean (`0` theorems/lemmas, `0` C0/Spec/Proof imports).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Clipper2.Ref

@[expose] public section

/-- 2D rational vector for exact geometric analysis of normals, miters, and round arcs. -/
structure VecQ where
  x : Rat
  y : Rat
  deriving DecidableEq, Repr

def VecQ.add (u v : VecQ) : VecQ := ⟨u.x + v.x, u.y + v.y⟩
def VecQ.sub (u v : VecQ) : VecQ := ⟨u.x - v.x, u.y - v.y⟩
def VecQ.scale (s : Rat) (u : VecQ) : VecQ := ⟨s * u.x, s * u.y⟩
def VecQ.dot (u v : VecQ) : Rat := u.x * v.x + u.y * v.y
def VecQ.normSq (u : VecQ) : Rat := u.x * u.x + u.y * u.y
def VecQ.perpCCW (u : VecQ) : VecQ := ⟨-u.y, u.x⟩

/-- Exact rational translation of `ClipperOffset::DoMiter` (`clipper.offset.cpp:665-689`). -/
def doMiterQ (v nk nj : VecQ) (delta : Rat) : VecQ :=
  let cosA := nk.dot nj
  let q := delta / (cosA + 1)
  v.add ((nk.add nj).scale q)

/-- Linear interpolation `(1 - t) * p + t * q` along segment `[p, q]`. -/
def lerpQ (p q : VecQ) (t : Rat) : VecQ :=
  (p.scale (1 - t)).add (q.scale t)

/--
  Clipper2 `DoRound` inscribed chord endpoints for a single arc step of central angle `θ`
  with `(c, s) = (cos(θ/2), sin(θ/2))`, `c² + s² = 1`, centered at the origin with bisector
  unit vector `u0` and `uPerp = (-u0.y, u0.x)`.
  This is Clipper2's INTENDED `DoRound` specification: vertices lie on circle `C(0, R)` and
  every chord stays inscribed inside `C(0, R)` within `[R - arcTol, R]` under
  `steps_per_360 = PI / acos(1 - arcTol / R)`.
-/
def inscribedChordLeft (u0 : VecQ) (R c s : Rat) : VecQ :=
  ((u0.scale c).sub (u0.perpCCW.scale s)).scale R

def inscribedChordRight (u0 : VecQ) (R c s : Rat) : VecQ :=
  ((u0.scale c).add (u0.perpCCW.scale s)).scale R

/--
  FIX O3 (Issue #1110 + constant-delta `Bevel`): Semantics of cleaning an individual hole
  contour under `FillRule::Negative` + `ReverseSolution(true)` (in `PolyClipping/Clipper2`
  3.0.0, `OffsetPolygon` reverses `path_out` first when `group.is_reversed`, so cleaned holes
  always carry negative winding `-1` on `{w < 0}` and `0` elsewhere; `isReversed = true`
  models the isomorphic pre-reversal sign convention).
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

/-- Default Z inheritance heuristic shared by original and fixed `ClipperOffset::ZCB`. -/
def zcbDefault (bot1 top1 bot2 top2 ip : Point64) : Point64 :=
  if bot1.z != 0 && (bot1.z == bot2.z || bot1.z == top2.z) then { ip with z := bot1.z }
  else if bot2.z != 0 && bot2.z == top1.z then { ip with z := bot2.z }
  else if top1.z != 0 && top1.z == top2.z then { ip with z := top1.z }
  else ip

/-- Original (buggy, Issue #1087) `ClipperOffset::ZCB`: short-circuits and skips `userCb`! -/
def zcbOrig (userCb : Option (Point64 → Point64 → Point64 → Point64 → Point64 → Point64))
    (bot1 top1 bot2 top2 ip : Point64) : Point64 :=
  if bot1.z != 0 && (bot1.z == bot2.z || bot1.z == top2.z) then { ip with z := bot1.z }
  else if bot2.z != 0 && bot2.z == top1.z then { ip with z := bot2.z }
  else if top1.z != 0 && top1.z == top2.z then { ip with z := top1.z }
  else
    match userCb with
    | some cb => cb bot1 top1 bot2 top2 ip
    | none => ip

/--
  FIX O1 (Issue #1087): Fixed `ClipperOffset::ZCB`.
  Pre-populates `ip.z` with the default heuristic, then ALWAYS invokes `userCb` if set.
-/
def zcbFixed (userCb : Option (Point64 → Point64 → Point64 → Point64 → Point64 → Point64))
    (bot1 top1 bot2 top2 ip : Point64) : Point64 :=
  let ip' := zcbDefault bot1 top1 bot2 top2 ip
  match userCb with
  | some cb => cb bot1 top1 bot2 top2 ip'
  | none => ip'

end

end LeanQbe.T.Examples.Clipper2.Ref
