/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Clipper2.Ref.Core
public import LeanQbe.T.Examples.Clipper2.Ref.RectClip
public import LeanQbe.T.Examples.Clipper2.Ref.Engine

/-!
  LeanQbe.T.Examples.Clipper2.Ref.RectClipPoly: Exact rational closed-polygon rectangle clipping
  (`rectClipPolyQ` via 4 axis-aligned half-planes, matching Sutherland-Hodgman / `RectClip64`)
  and faithful `RectClip64` corner-walk helpers (`addCornerLoc`, `addCornerStep`, `cornerPt`,
  `walkCorners`, `walkPerimeterLocs`, `rectClipCornerProj`) from `clipper.rectclip.cpp`.
  Strictly `[P-Ref]`-clean (`0` theorems/lemmas, pure structural recursion, `0` Proof/Spec imports).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Clipper2.Ref

@[expose] public section

/-! ## 1. Exact Rational Half-Plane & Closed-Polygon Rectangle Clipping (`rectClipPolyQ`) -/

/-- Axis-aligned closed half-plane over `ℚ²`. -/
inductive HalfPlaneQ where
  | geX (x : Rat)
  | leX (x : Rat)
  | geY (y : Rat)
  | leY (y : Rat)
  deriving Inhabited

/-- Closed membership predicate for an axis-aligned half-plane. -/
def inHalfPlaneQ (hp : HalfPlaneQ) (p : PtQ) : Bool :=
  match hp with
  | .geX v => decide (v ≤ p.x)
  | .leX v => decide (p.x ≤ v)
  | .geY v => decide (v ≤ p.y)
  | .leY v => decide (p.y ≤ v)

/-- Strict interior predicate for an axis-aligned half-plane. -/
def strictInHalfPlaneQ (hp : HalfPlaneQ) (p : PtQ) : Prop :=
  match hp with
  | .geX v => v < p.x
  | .leX v => p.x < v
  | .geY v => v < p.y
  | .leY v => p.y < v

/-- Strict exterior predicate for an axis-aligned half-plane. -/
def strictOutHalfPlaneQ (hp : HalfPlaneQ) (p : PtQ) : Prop :=
  match hp with
  | .geX v => p.x < v
  | .leX v => v < p.x
  | .geY v => p.y < v
  | .leY v => v < p.y

/-- Exact Y-coordinate of a non-vertical segment `(a, b)` at vertical line `x`. -/
def yAtXQ (a b : PtQ) (x : Rat) : Rat :=
  a.y + (x - a.x) * (b.y - a.y) / (b.x - a.x)

/-- Exact rational boundary crossing of segment `(a, b)` with the boundary of `hp`. -/
def intersectHalfPlaneQ (hp : HalfPlaneQ) (a b : PtQ) : PtQ :=
  match hp with
  | .geX v => ⟨v, yAtXQ a b v⟩
  | .leX v => ⟨v, yAtXQ a b v⟩
  | .geY v => ⟨xAtYQ a b v, v⟩
  | .leY v => ⟨xAtYQ a b v, v⟩

/-- Structural helper turning a non-empty vertex ring into directed edges closing at `first`. -/
def ringEdgesAux (first : PtQ) : List PtQ → List DirectedEdgeQ
  | [] => []
  | [last] => [⟨last, first⟩]
  | a :: b :: rest => ⟨a, b⟩ :: ringEdgesAux first (b :: rest)

/-- Directed edge list of a closed rational polygon ring `[v0, v1, ..., v_{n-1}]`. -/
def ringEdgesQ : List PtQ → List DirectedEdgeQ
  | [] => []
  | p :: rest => ringEdgesAux p (p :: rest)

/-- Exact leftward-ray winding number of closed rational polygon `ring` at test point `q`. -/
def ringWindingQ (ring : List PtQ) (q : PtQ) : Int :=
  totalWindingEdgesQ (ringEdgesQ ring) q

/--
  Sutherland-Hodgman single-edge emission for closed half-plane `hp`:
  emits the kept start vertex (when `a` is inside) and exact boundary intersection (on crossings),
  so rings already inside `hp` are returned verbatim without cyclic shift.
-/
def clipEdgeHalfPlaneQ (hp : HalfPlaneQ) (a b : PtQ) : List PtQ :=
  let inA := inHalfPlaneQ hp a
  let inB := inHalfPlaneQ hp b
  if inA && inB then [a]
  else if inA && !inB then [a, intersectHalfPlaneQ hp a b]
  else if !inA && inB then [intersectHalfPlaneQ hp a b]
  else []

/-- Exact closed-polygon clipping of `ring` against a single axis-aligned half-plane `hp`. -/
def clipRingHalfPlaneQ (hp : HalfPlaneQ) (ring : List PtQ) : List PtQ :=
  (ringEdgesQ ring).flatMap fun e => clipEdgeHalfPlaneQ hp e.a e.b

/-- Exact rational closed-polygon rectangle clipping (4 sequential half-plane clips). -/
def rectClipPolyQ (r : Rect64) (ring : List PtQ) : List PtQ :=
  let r1 := clipRingHalfPlaneQ (.geX (r.left : Rat)) ring
  let r2 := clipRingHalfPlaneQ (.leX (r.right : Rat)) r1
  let r3 := clipRingHalfPlaneQ (.geY (r.top : Rat)) r2
  clipRingHalfPlaneQ (.leY (r.bottom : Rat)) r3

/-- Closed rectangle containment over `PtQ`. -/
def rectContainsPtClosedQ (r : Rect64) (p : PtQ) : Prop :=
  (r.left : Rat) ≤ p.x ∧ p.x ≤ (r.right : Rat) ∧
  (r.top : Rat) ≤ p.y ∧ p.y ≤ (r.bottom : Rat)

/-- Strict interior rectangle containment over `PtQ`. -/
def rectContainsPtStrictQ (r : Rect64) (p : PtQ) : Prop :=
  (r.left : Rat) < p.x ∧ p.x < (r.right : Rat) ∧
  (r.top : Rat) < p.y ∧ p.y < (r.bottom : Rat)

/-- Strict exterior predicate for rectangle `r` over `PtQ`. -/
def rectOutsideStrictQ (r : Rect64) (p : PtQ) : Prop :=
  p.x < (r.left : Rat) ∨ (r.right : Rat) < p.x ∨
  p.y < (r.top : Rat) ∨ (r.bottom : Rat) < p.y

/-- Boundary predicate `p ∈ ∂r` over `PtQ`. -/
def rectOnBoundaryQ (r : Rect64) (p : PtQ) : Prop :=
  rectContainsPtClosedQ r p ∧
  (p.x = (r.left : Rat) ∨ p.x = (r.right : Rat) ∨
   p.y = (r.top : Rat) ∨ p.y = (r.bottom : Rat))

/-- Boundary predicate `p ∈ ∂r` over `Point64`. -/
def rectOnBoundaryPt64 (r : Rect64) (p : Point64) : Prop :=
  r.containsPtClosed p = true ∧
  (p.x = r.left ∨ p.x = r.right ∨ p.y = r.top ∨ p.y = r.bottom)

/-- Convert an integer `Point64` into an exact rational `PtQ`. -/
def pt64ToPtQ (p : Point64) : PtQ :=
  ⟨(p.x : Rat), (p.y : Rat)⟩

/-! ## 2. Faithful `RectClip64` Perimeter-Walk & Corner Insertion (`clipper.rectclip.cpp`) -/

/-- Exact rational clamp of `v` into `[lo, hi]`. -/
def clampRat (v lo hi : Rat) : Rat :=
  if v < lo then lo else if hi < v then hi else v

/-- Axis-wise projection of `p` onto the closed rectangle `[left, right] × [top, bottom]`. -/
def rectClipCornerProj (r : Rect64) (p : PtQ) : PtQ :=
  { x := clampRat p.x (r.left : Rat) (r.right : Rat)
    y := clampRat p.y (r.top : Rat) (r.bottom : Rat) }

/--
  Rectangle corner vertex indexed by `Location` (`rect_as_path_[static_cast<size_t>(loc)]`
  in `clipper.rectclip.cpp` / `Rect64::AsPath`):
  `Left ↦ (left, top)`, `Top ↦ (right, top)`, `Right ↦ (right, bottom)`, `Bottom ↦ (left, bottom)`.
-/
def cornerPt (r : Rect64) (loc : RectLocation) : Point64 :=
  match loc with
  | .left   => ⟨r.left, r.top, 0⟩
  | .top    => ⟨r.right, r.top, 0⟩
  | .right  => ⟨r.right, r.bottom, 0⟩
  | .bottom => ⟨r.left, r.bottom, 0⟩
  | .inside => ⟨r.left, r.top, 0⟩

/-- Rational corner vertex corresponding to `cornerPt`. -/
def cornerPtQ (r : Rect64) (loc : RectLocation) : PtQ :=
  pt64ToPtQ (cornerPt r loc)

/-- Faithful translation of `GetAdjacentLocation` (`clipper.rectclip.cpp:238-242`). -/
def getAdjacentLoc (loc : RectLocation) (isClockwise : Bool) : RectLocation :=
  if isClockwise then
    match loc with
    | .left   => .top
    | .top    => .right
    | .right  => .bottom
    | .bottom => .left
    | .inside => .inside
  else
    match loc with
    | .left   => .bottom
    | .top    => .left
    | .right  => .top
    | .bottom => .right
    | .inside => .inside

/-- Faithful translation of `HeadingClockwise` (`clipper.rectclip.cpp:244-247`). -/
def headingClockwise (prev curr : RectLocation) : Bool :=
  prev != .inside && getAdjacentLoc prev true == curr

/-- Faithful translation of `AreOpposites` (`clipper.rectclip.cpp:249-252`). -/
def areOpposites (prev curr : RectLocation) : Bool :=
  (prev == .left && curr == .right) || (prev == .right && curr == .left) ||
  (prev == .top && curr == .bottom) || (prev == .bottom && curr == .top)

/-- Faithful translation of `RectClip64::AddCorner(Location prev, Location curr)` (`:381-387`). -/
def addCornerLoc (r : Rect64) (prev curr : RectLocation) : Point64 :=
  if headingClockwise prev curr then cornerPt r prev
  else cornerPt r curr

/-- Faithful translation of `RectClip64::AddCorner(Location&, bool)` (`:389-401`). -/
def addCornerStep (r : Rect64) (loc : RectLocation) (isClockwise : Bool) :
    Point64 × RectLocation :=
  if isClockwise then
    (cornerPt r loc, getAdjacentLoc loc true)
  else
    let loc' := getAdjacentLoc loc false
    (cornerPt r loc', loc')

/-- Fuel-bounded structural corner walk from `loc` to `target` along `∂r`. -/
def walkCornersAux (r : Rect64) (target : RectLocation) (isClockwise : Bool) :
    Nat → RectLocation → List Point64
  | 0, _ => []
  | fuel + 1, loc =>
    if loc == target || loc == .inside then []
    else
      let (pt, loc') := addCornerStep r loc isClockwise
      pt :: walkCornersAux r target isClockwise fuel loc'

/--
  Faithful model of the `do { AddCorner(prev, isClockw); } while (prev != curr);` corner walk
  in `RectClip64::ExecuteInternal` (`clipper.rectclip.cpp:531-533, 553-555`).
-/
def walkCorners (r : Rect64) (prev curr : RectLocation) (isClockwise : Bool) : List Point64 :=
  walkCornersAux r curr isClockwise 4 prev

/-- Walk a perimeter sequence of outside `RectLocation` sectors, emitting all traversed corners. -/
def walkPerimeterLocs (r : Rect64) (isClockwise : Bool) : List RectLocation → List Point64
  | [] => []
  | [_] => []
  | a :: b :: rest =>
    walkCorners r a b isClockwise ++ walkPerimeterLocs r isClockwise (b :: rest)

end

end LeanQbe.T.Examples.Clipper2.Ref
