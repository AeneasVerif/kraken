/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Clipper2.Ref.Core


/-!
  LeanQbe.T.Examples.Clipper2.Ref.RectClip: Faithful Lean 4 reference model of
  `CPP/Clipper2Lib/src/clipper.rectclip.cpp` (with minimal fix R1 resolving Issue #1095
  and Issue #1084's RectClip part).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Clipper2.Ref

@[expose] public section

inductive RectLocation where
  | left | top | right | bottom | inside
  deriving DecidableEq, Repr

/-- Faithful translation of `GetLocation` (`clipper.rectclip.cpp` lines 37-66). -/
def getLocation (rec : Rect64) (pt : Point64) : (Bool × RectLocation) :=
  if pt.x == rec.left && pt.y ≥ rec.top && pt.y ≤ rec.bottom then (false, .left)
  else if pt.x == rec.right && pt.y ≥ rec.top && pt.y ≤ rec.bottom then (false, .right)
  else if pt.y == rec.top && pt.x ≥ rec.left && pt.x ≤ rec.right then (false, .top)
  else if pt.y == rec.bottom && pt.x ≥ rec.left && pt.x ≤ rec.right then (false, .bottom)
  else if pt.x < rec.left then (true, .left)
  else if pt.x > rec.right then (true, .right)
  else if pt.y < rec.top then (true, .top)
  else if pt.y > rec.bottom then (true, .bottom)
  else (true, .inside)

/-- Closed rectangle edge segment `p3 -> p4` for a given `Rect64` side. -/
def rectEdgeEndpoints (rec : Rect64) (loc : RectLocation) : (Point64 × Point64) :=
  match loc with
  | .left   => (⟨rec.left, rec.top, 0⟩, ⟨rec.left, rec.bottom, 0⟩)
  | .top    => (⟨rec.left, rec.top, 0⟩, ⟨rec.right, rec.top, 0⟩)
  | .right  => (⟨rec.right, rec.top, 0⟩, ⟨rec.right, rec.bottom, 0⟩)
  | .bottom => (⟨rec.right, rec.bottom, 0⟩, ⟨rec.left, rec.bottom, 0⟩)
  | .inside => (⟨rec.left, rec.top, 0⟩, ⟨rec.left, rec.top, 0⟩)

/-- Exact predicate: point `ip` lies on the closed axis-aligned segment `[p3, p4]`. -/
def onAxisAlignedEdge (ip p3 p4 : Point64) : Prop :=
  (p3.x = p4.x ∧ ip.x = p3.x ∧ min p3.y p4.y ≤ ip.y ∧ ip.y ≤ max p3.y p4.y) ∨
  (p3.y = p4.y ∧ ip.y = p3.y ∧ min p3.x p4.x ≤ ip.x ∧ ip.x ≤ max p3.x p4.x)

/-- Clamp an integer value `v` to `[lo, hi]`. -/
def clampInt (v lo hi : Int) : Int :=
  if v < lo then lo else if v > hi then hi else v

/--
  FIX R1 (Issues #1095 & #1084): Faithful translation of `GetSegmentIntersection` with
  explicit axis-aligned boundary pinning & clamping onto `[p3, p4]`.
  Guarantees every returned intersection point lies EXACTLY on the rectangle boundary
  segment `[p3, p4]` (never 1 unit inwards like #1095, never outside rect like #1084).
  Uses 2D point equality (`Point64.eq2D`) matching C++ `Point64::operator==` (ignoring `z`).
-/
def getSegmentIntersection (p1 p2 p3 p4 : Point64) : Option Point64 :=
  let res1 := crossProductSign64 p1 p3 p4
  let res2 := crossProductSign64 p2 p3 p4
  if res1 == 0 then
    if res2 == 0 then none
    else if p1.eq2D p3 || p1.eq2D p4 then some p1
    else if p3.y == p4.y then
      if (decide (p1.x > p3.x) == decide (p1.x < p4.x)) then some p1 else none
    else
      if (decide (p1.y > p3.y) == decide (p1.y < p4.y)) then some p1 else none
  else if res2 == 0 then
    if p2.eq2D p3 || p2.eq2D p4 then some p2
    else if p3.y == p4.y then
      if (decide (p2.x > p3.x) == decide (p2.x < p4.x)) then some p2 else none
    else
      if (decide (p2.y > p3.y) == decide (p2.y < p4.y)) then some p2 else none
  else if decide (res1 > 0) == decide (res2 > 0) then none
  else
    let res3 := crossProductSign64 p3 p1 p2
    let res4 := crossProductSign64 p4 p1 p2
    if res3 == 0 then
      if p3.eq2D p1 || p3.eq2D p2 then some p3
      else if p1.y == p2.y then
        if (decide (p3.x > p1.x) == decide (p3.x < p2.x)) then some p3 else none
      else
        if (decide (p3.y > p1.y) == decide (p3.y < p2.y)) then some p3 else none
    else if res4 == 0 then
      if p4.eq2D p1 || p4.eq2D p2 then some p4
      else if p1.y == p2.y then
        if (decide (p4.x > p1.x) == decide (p4.x < p2.x)) then some p4 else none
      else
        if (decide (p4.y > p1.y) == decide (p4.y < p2.y)) then some p4 else none
    else if decide (res3 > 0) == decide (res4 > 0) then none
    else
      match getLineIntersectPt64 p1 p2 p3 p4 with
      | none => none
      | some ip =>
        if p3.x == p4.x then
          some { ip with x := p3.x, y := clampInt ip.y (min p3.y p4.y) (max p3.y p4.y) }
        else if p3.y == p4.y then
          some { ip with y := p3.y, x := clampInt ip.x (min p3.x p4.x) (max p3.x p4.x) }
        else
          some ip

/-- Faithful translation of `GetIntersection` (`clipper.rectclip.cpp` lines 118-204). -/
def getRectIntersection (rec : Rect64) (p p2 : Point64) (loc : RectLocation) :
    Option (RectLocation × Point64) :=
  let r0 : Point64 := ⟨rec.left, rec.top, 0⟩
  let r1 : Point64 := ⟨rec.right, rec.top, 0⟩
  let r2 : Point64 := ⟨rec.right, rec.bottom, 0⟩
  let r3 : Point64 := ⟨rec.left, rec.bottom, 0⟩
  match loc with
  | .left =>
    match getSegmentIntersection p p2 r0 r3 with
    | some ip => some (.left, ip)
    | none =>
      if p.y < r0.y then
        match getSegmentIntersection p p2 r0 r1 with
        | some ip => some (.top, ip)
        | none =>
          match getSegmentIntersection p p2 r2 r3 with
          | some ip => some (.bottom, ip)
          | none => none
      else
        match getSegmentIntersection p p2 r2 r3 with
        | some ip => some (.bottom, ip)
        | none => none
  | .top =>
    match getSegmentIntersection p p2 r0 r1 with
    | some ip => some (.top, ip)
    | none =>
      if p.x < r0.x then
        match getSegmentIntersection p p2 r0 r3 with
        | some ip => some (.left, ip)
        | none =>
          match getSegmentIntersection p p2 r1 r2 with
          | some ip => some (.right, ip)
          | none => none
      else
        match getSegmentIntersection p p2 r1 r2 with
        | some ip => some (.right, ip)
        | none => none
  | .right =>
    match getSegmentIntersection p p2 r1 r2 with
    | some ip => some (.right, ip)
    | none =>
      if p.y < r1.y then
        match getSegmentIntersection p p2 r0 r1 with
        | some ip => some (.top, ip)
        | none =>
          match getSegmentIntersection p p2 r2 r3 with
          | some ip => some (.bottom, ip)
          | none => none
      else
        match getSegmentIntersection p p2 r2 r3 with
        | some ip => some (.bottom, ip)
        | none => none
  | .bottom =>
    match getSegmentIntersection p p2 r2 r3 with
    | some ip => some (.bottom, ip)
    | none =>
      if p.x < r3.x then
        match getSegmentIntersection p p2 r0 r3 with
        | some ip => some (.left, ip)
        | none =>
          match getSegmentIntersection p p2 r1 r2 with
          | some ip => some (.right, ip)
          | none => none
      else
        match getSegmentIntersection p p2 r1 r2 with
        | some ip => some (.right, ip)
        | none => none
  | .inside =>
    match getSegmentIntersection p p2 r0 r3 with
    | some ip => some (.left, ip)
    | none =>
      match getSegmentIntersection p p2 r0 r1 with
      | some ip => some (.top, ip)
      | none =>
        match getSegmentIntersection p p2 r1 r2 with
        | some ip => some (.right, ip)
        | none =>
          match getSegmentIntersection p p2 r2 r3 with
          | some ip => some (.bottom, ip)
          | none => none

end

end LeanQbe.T.Examples.Clipper2.Ref
