/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Clipper2.Ref.Core


/-!
  LeanQbe.T.Examples.Clipper2.Ref.Engine: Lean 4 reference models of the core algorithms
  and invariants of `CPP/Clipper2Lib/src/clipper.engine.cpp`:
  - Sections 1, 5, and 8 (`isContributingClosed`, `swapRightAndCheckJoin`, `ringBBoxDisjoint`,
    `edgeWind2`/`ringWind2`, `dedupMinima`, `div3Floor`/`crossCentroid3`,
    `isValidAelOrderZeroTurn`, `perpDistSqQ`) model `PolyClipping/Clipper2` 3.0.0+ directly
    (PolyClipping issues 24, 25, 27, 28, Angus issues 1084/1085, and E2 rounded-crossing bounds).
  - Sections 2, 3, 4, 6, 7 (`isExactXLess`, `needsSlopeSwap`, `canJoinCollinearEdges`,
    `doSplitDecision`, `checkSplitOwnerWF`) retain exact-predicate / `AngusJohnson/Clipper2`
    models (where `PolyClipping/Clipper2` 3.0.0 uses integer `curr_x` in `MergeSelRange`,
    `prev->bot == e->bot` in `UpdateEdgeIntoAEL`, `pt == e.bot` exact collinearity + `0.25/0.35`
    at rounded crossings, `IsTwistARegion` in `CleanCollinear`, and `skip_owner` in
    `CheckSplitOwner`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Clipper2.Ref

@[expose] public section

/-! ## 1. ClipType, FillRule, PathType, and Boolean Winding Contribution -/

inductive ClipType where
  | noClip | intersection | union | difference | xor
  deriving DecidableEq, Repr

inductive FillRule where
  | evenOdd | nonZero | positive | negative
  deriving DecidableEq, Repr

inductive PathType where
  | subject | clip
  deriving DecidableEq, Repr

/-- Exact mathematical fill predicate on a region's winding number `w`. -/
def fillPred (fr : FillRule) (w : Int) : Bool :=
  match fr with
  | .evenOdd  => w % 2 ≠ 0
  | .nonZero  => w ≠ 0
  | .positive => w > 0
  | .negative => w < 0

/-- Exact mathematical set-theoretic Boolean operation on `(inSubject, inClip)`. -/
def boolOp (ct : ClipType) (inSubj inClip : Bool) : Bool :=
  match ct with
  | .noClip       => false
  | .intersection => inSubj && inClip
  | .union        => inSubj || inClip
  | .difference   => inSubj && !inClip
  | .xor          => inSubj != inClip

/--
  Faithful translation of `ClipperBase::IsContributingClosed` (`clipper.engine.cpp` lines 908-982).
  Takes edge `polytype`, `windCnt` (winding count of same polytype AFTER crossing edge),
  and `windCnt2` (winding count of opposite polytype at edge).
  Note: in Clipper2's `SetWindCountForClosedPathEdge`, for `EvenOdd`, `windCnt` is kept in `{0, 1}`
  representing `|w| % 2`; for `NonZero`, `windCnt` is exact signed winding after crossing when
  entering/leaving zero (specifically `abs(windCnt) = 1` iff transitioning between 0 and ±1).
-/
def isContributingClosed (ct : ClipType) (fr : FillRule) (pt : PathType)
    (windCnt windCnt2 : Int) : Bool :=
  let pass1 : Bool :=
    match fr with
    | .evenOdd => true
    | .nonZero => windCnt.natAbs == 1
    | .positive => windCnt == 1
    | .negative => windCnt == -1
  if !pass1 then false
  else
    match ct with
    | .noClip => false
    | .intersection =>
      match fr with
      | .positive => windCnt2 > 0
      | .negative => windCnt2 < 0
      | _ => windCnt2 != 0
    | .union =>
      match fr with
      | .positive => windCnt2 ≤ 0
      | .negative => windCnt2 ≥ 0
      | _ => windCnt2 == 0
    | .difference =>
      let result : Bool :=
        match fr with
        | .positive => windCnt2 ≤ 0
        | .negative => windCnt2 ≥ 0
        | _ => windCnt2 == 0
      if pt == .subject then result else !result
    | .xor => true

/-! ## 2. Active Edge Representation & Exact Rational X-Coordinate (Fix E6 / #1083) -/

/-- Active non-horizontal edge in Clipper2's Y-down sweep (`top.y < bot.y`). -/
structure ActiveEdge where
  bot : Point64
  top : Point64
  currX : Int
  deriving DecidableEq, Repr, Inhabited

def ActiveEdge.isHorizontal (e : ActiveEdge) : Bool :=
  e.top.y == e.bot.y

/-- Exact rational x-coordinate of a non-horizontal active edge `e` at scanline `y`. -/
def exactX (e : ActiveEdge) (y : Int) : Rat :=
  let dy : Int := e.bot.y - e.top.y
  (e.bot.x : Rat) + (((e.top.x - e.bot.x) * (e.bot.y - y) : Int) : Rat) / (dy : Rat)

/-- Exact rational x-coordinate of a non-horizontal active edge `e` at rational scanline `y`. -/
def exactXQ (e : ActiveEdge) (y : Rat) : Rat :=
  let dy : Rat := ((e.bot.y - e.top.y : Int) : Rat)
  (e.bot.x : Rat) + ((e.top.x - e.bot.x : Int) : Rat) * ((e.bot.y : Rat) - y) / dy

/--
  FIX E6 (Issue #1083): `IsExactXLess(right, left, top_y)` used in `BuildIntersectList`.
  Fast-paths on `right.currX != left.currX`, and breaks exact `currX` ties using
  exact integer cross-multiplication `(num_r * dy_l) < (num_l * dy_r)` over `ℚ`.
-/
def isExactXLess (right left : ActiveEdge) (topY : Int) : Bool :=
  if right.currX != left.currX then
    decide (right.currX < left.currX)
  else if right.isHorizontal || left.isHorizontal then
    false
  else
    let cx := right.currX
    let dyR := right.bot.y - right.top.y
    let dyL := left.bot.y - left.top.y
    if dyR ≤ 0 || dyL ≤ 0 then false
    else
      let numR :=
        (right.bot.x - cx) * dyR + (right.top.x - right.bot.x) * (right.bot.y - topY)
      let numL :=
        (left.bot.x - cx) * dyL + (left.top.x - left.bot.x) * (left.bot.y - topY)
      decide (numR * dyL < numL * dyR)

/-! ## 3. Shared-Vertex Slope Ordering in `UpdateEdgeIntoAEL` (Fix E5 / #1123) -/

/--
  Predicate triggering a bubble-left swap in `UpdateEdgeIntoAEL`:
  two adjacent non-horizontal edges `prev` (left) and `e` (right) pass through `e.bot`
  at the current scanline `y = e.bot.y`, and `e` goes strictly LEFT of `prev` above `y`.
-/
def needsSlopeSwap (prev e : ActiveEdge) : Bool :=
  !prev.isHorizontal && !e.isHorizontal &&
  prev.currX == e.currX &&
  isCollinear64 prev.bot e.bot prev.top &&
  decide (crossProductSign64 prev.top e.bot e.top > 0)

/-! ## 4. Exact Coincidence Test for `CheckJoinLeft` / `CheckJoinRight` (Fix E2 / #1111, #1123) -/

/--
  FIX E2 (Issues #1111, #1123): Exact collinearity check for `CheckJoinLeft` / `CheckJoinRight`.
  Requires not only `IsCollinear(e.top, pt, adj.top)` (which is vacuously true when
  `e.top == adj.top`), but ALSO `IsCollinear(adj.bot, adj.top, e.bot)` and
  `IsCollinear(adj.bot, adj.top, e.top)` so the two edges lie on the exact same line and
  enclose zero area.
-/
def canJoinCollinearEdges (e adj : ActiveEdge) (pt : Point64) : Bool :=
  !e.isHorizontal && !adj.isHorizontal &&
  isCollinear64 e.top pt adj.top &&
  isCollinear64 adj.bot adj.top e.bot &&
  isCollinear64 adj.bot adj.top e.top

/-- Convert a `Point64` into an exact rational `PointQ`. -/
def Point64.toPointQ (p : Point64) : PointQ :=
  { x := (p.x : Rat), y := (p.y : Rat), z := p.z }

/-- Exact rational 2D cross product `(b - a) × (p - a)`. -/
def crossQ (a b p : PointQ) : Rat :=
  (b.x - a.x) * (p.y - a.y) - (b.y - a.y) * (p.x - a.x)

/-- Exact rational squared perpendicular distance from `p` to the infinite line `(a, b)`. -/
def perpDistSqQ (p a b : PointQ) : Rat :=
  let c := crossQ a b p
  let dx := b.x - a.x
  let dy := b.y - a.y
  (c * c) / (dx * dx + dy * dy)

/-- Linear interpolation `(1 - t) * p + t * q` along segment `[p, q]` in `PointQ`. -/
def lerpPtQ (p q : PointQ) (t : Rat) : PointQ :=
  { x := (1 - t) * p.x + t * q.x, y := (1 - t) * p.y + t * q.y, z := 0 }

/-! ## 5. Swap-Adjacency Hot Collinear Joining (Fix E3 / #1085, #1084) -/

/-- Simplified active slot for modeling AEL swap + immediate `CheckJoinLeft` invariant. -/
structure SwapSlot where
  edge : ActiveEdge
  isHot : Bool
  deriving DecidableEq, Repr

/--
  Models `InsertLocalMinimaIntoAEL` / `DoMaxima` swapping a moving edge `mover` right past
  a resident edge `res`, followed by `CheckJoinLeft` between `res` and `leftNeighbor`.
-/
def swapRightAndCheckJoin (pt : Point64) (leftNeighbor : Option SwapSlot)
    (mover res : SwapSlot) : (Option SwapSlot × SwapSlot × SwapSlot) :=
  -- After SwapPositionsInAEL(mover, res), `res` is now immediately right of `leftNeighbor`.
  match leftNeighbor with
  | none => (none, res, mover)
  | some ln =>
    if ln.isHot && res.isHot && canJoinCollinearEdges res.edge ln.edge pt then
      -- Joined: both become non-hot (outrec closed/joined, zero-width overlap cancelled).
      (some { ln with isHot := false }, { res with isHot := false }, mover)
    else
      (some ln, res, mover)

/-! ## 6. `DoSplitOp` Exact Area & Orientation-Preservation Decision (Fix E1) -/

/-- Exact doubled area of triangle `(p1, p2, p3)` matching `AreaTriangle`. -/
def areaTriangle2 (pt1 pt2 pt3 : Point64) : Int :=
  (pt3.y + pt1.y) * (pt3.x - pt1.x) +
  (pt1.y + pt2.y) * (pt1.x - pt2.x) +
  (pt2.y + pt3.y) * (pt2.x - pt3.x)

/-- Output contour and PolyTree ownership decision returned by `DoSplitOp`. -/
structure SplitDecision where
  keepRem : Bool
  keepTri : Bool
  /-- True iff the kept split-off triangle is an interior hole owned by `outrec`. -/
  newOwnerIsOutrec : Bool
  /-- True iff the kept inverted remainder is owned by `newOr`. -/
  outrecOwnerIsNew : Bool
  deriving DecidableEq, Repr

/--
  FIX E1 (Issues #1121, #1122, #1083): Exact decision logic for `DoSplitOp` after splitting an
  `OutRec` (expected sign `expSign ∈ {+1, -1}`) into remaining polygon `R` (signed area
  `areaRem`) and split-off triangle `T` (signed area `areaTri = 0.5 * AreaTriangle`).
  Matches C++ PolyTree ownership assignment:
  `newOr->owner = triInsideRem ? outrec : outrec->owner; if (remInsideTri) outrec->owner = newOr;`.
-/
def doSplitDecision (expSign : Int) (areaRem areaTri : Rat)
    (triInsideRem remInsideTri : Bool) : SplitDecision :=
  let remSameSign : Bool :=
    if expSign > 0 then decide (areaRem > 0) else decide (areaRem < 0)
  let triSameSign : Bool :=
    if expSign > 0 then decide (areaTri > 0) else decide (areaTri < 0)
  let remBig : Bool := decide (areaRem ≥ (1 : Rat) / 2 || areaRem ≤ -((1 : Rat) / 2))
  let triBig : Bool := decide (areaTri ≥ (1 : Rat) / 2 || areaTri ≤ -((1 : Rat) / 2))
  let triInRem := triBig && !triSameSign && remSameSign && remBig && triInsideRem
  let keepTri := triBig && (triSameSign || triInRem)
  let remInTri := keepTri && triSameSign && !remSameSign && remBig && remInsideTri
  let keepRem := remBig && (remSameSign || remInTri)
  { keepRem := keepRem
    keepTri := keepTri
    newOwnerIsOutrec := triInRem
    outrecOwnerIsNew := remInTri }

/-! ## 7. `CheckSplitOwner` Cycle-Safe Graph Traversal (Fix E4 / #1084) -/

/-- Node in Clipper2's `OutRec` / `splits` ownership graph (`clipper.engine.cpp:2930`). -/
structure SplitNode where
  hasPts : Bool
  owner : Option Nat
  splits : List Nat
  deriving DecidableEq, Repr, Inhabited

/-- Resolve `GetRealOutRec` following `owner` chain up to `fuel` steps (or acyclic `owner`). -/
def getRealNode (nodes : Array SplitNode) : Nat → Nat → Option Nat
  | 0, _ => none
  | fuel + 1, idx =>
    if h : idx < nodes.size then
      if nodes[idx].hasPts then some idx
      else match nodes[idx].owner with
        | none => none
        | some o => getRealNode nodes fuel o
    else none

/-- Count of unvisited node indices `< nodes.size` (termination measure). -/
def unvisitedCount (n : Nat) (visited : Array Bool) : Nat :=
  (List.range n).countP fun i => !(visited.getD i false)

/-! ## 8. PolyClipping `#24`: `IsTwistARegion` Bounding-Box Disjointness Skip -/

/--
  Bounding-box separation test for a closed ring against box `[l, r] × [t, b]`:
  true iff every vertex of `ring` lies strictly left of `l`, OR strictly right of `r`,
  OR strictly above `t`, OR strictly below `b`.
-/
def ringBBoxDisjoint (ring : List Point64) (l r t b : Int) : Bool :=
  ring.all (fun p => decide (p.x < l)) ||
  ring.all (fun p => decide (p.x > r)) ||
  ring.all (fun p => decide (p.y < t)) ||
  ring.all (fun p => decide (p.y > b))

/--
  Exact integer-scaled leftward-ray winding contribution of edge `(a, b)` at half-unit
  query point `q = (q2.x / 2, q2.y / 2)` (topologically equivalent on closed rings to C++
  `AddEdgeWinding`'s rightward-ray rule in `IsTwistARegion`).
-/
def edgeWind2 (a b q2 : Point64) : Int :=
  let side := (b.x - a.x) * (q2.y - 2 * a.y) - (b.y - a.y) * (q2.x - 2 * a.x)
  if 2 * a.y ≤ q2.y then
    if 2 * b.y > q2.y ∧ side < 0 then 1 else 0
  else
    if 2 * b.y ≤ q2.y ∧ side > 0 then -1 else 0

/--
  Exact rational winding number of closed ring `ring` around half-unit point `q2 / 2`,
  summing `edgeWind2` over all consecutive closed edges `(ring[i], ring[(i + 1) % n])`.
-/
def ringWind2 (ring : List Point64) (q2 : Point64) : Int :=
  let n := ring.length
  if n == 0 then 0
  else
    (List.range n).foldl (fun acc i =>
      acc + edgeWind2 ring[i]! ring[(i + 1) % n]! q2) 0

/-! ## 9. PolyClipping `#25`: `ReuseableDataContainer64` Duplicate-Attach Cycle Cloning -/

/-- Local-minima entry referencing a vertex at `(cycleId, offset)` with path metadata. -/
structure MinimaEntry where
  cycleId : Nat
  offset : Nat
  polytype : PathType
  isOpen : Bool
  deriving DecidableEq, Repr

/-- Deterministic Cantor pairing `Nat × Nat → Nat` for fresh cloned cycle IDs. -/
def cantorPair (a b : Nat) : Nat :=
  (a + b) * (a + b + 1) / 2 + b

/-- Cloned cycle ID for `(cycleId, occ)`: keeps `occ = 0` untouched, fresh ID for `occ ≥ 1`. -/
def clonedCycleId (nextFreshId cycleId occ : Nat) : Nat :=
  if occ == 0 then cycleId else nextFreshId + cantorPair cycleId occ

/-- Count prior occurrences of `(cycleId, offset)` in `seen`. -/
def countMinimaKey (seen : List MinimaEntry) (cycleId offset : Nat) : Nat :=
  seen.countP fun e => e.cycleId == cycleId && e.offset == offset

/-- Left-to-right scan helper for `dedupMinima` accumulating already-seen entries. -/
def dedupMinimaAux (nextFreshId : Nat) (seen : List MinimaEntry) :
    List MinimaEntry → List MinimaEntry
  | [] => []
  | m :: rest =>
    let occ := countMinimaKey seen m.cycleId m.offset
    let cid' := clonedCycleId nextFreshId m.cycleId occ
    { m with cycleId := cid' } :: dedupMinimaAux nextFreshId (m :: seen) rest

/--
  PolyClipping `#25` (`ReuseableDataContainer64` duplicate-attach cycle cloning):
  Assigns each repeated occurrence `occ ≥ 1` of `(cycleId, offset)` the deterministic fresh
  cycle ID `nextFreshId + cantorPair cycleId occ`, keeping `occ = 0` untouched and preserving
  `offset`, `polytype`, and `isOpen`.
-/
def dedupMinima (ms : List MinimaEntry) (nextFreshId : Nat) : List MinimaEntry :=
  dedupMinimaAux nextFreshId [] ms

/-! ## 10. PolyClipping `#27`: `IsInputTriangleARegion` Exact Third-Unit Centroid -/

/--
  Overflow-safe Euclidean division by 3 of `s0 + s1 + s2`, returning `(q, r)` with
  `s0 + s1 + s2 = 3 * q + r` and `0 ≤ r < 3`.
-/
def div3Floor (s0 s1 s2 : Int) : Int × Int :=
  let q0 := s0 / 3
  let r0 := s0 % 3
  let q1 := s1 / 3
  let r1 := s1 % 3
  let q2 := s2 / 3
  let r2 := s2 % 3
  let rsum := r0 + r1 + r2
  (q0 + q1 + q2 + rsum / 3, rsum % 3)

/--
  Exact tripled cross product of edge `(a, b)` against the exact centroid
  `((c0.x + c1.x + c2.x) / 3, (c0.y + c1.y + c2.y) / 3)` of triangle `(c0, c1, c2)`.
-/
def crossCentroid3 (a b c0 c1 c2 : Point64) : Int :=
  (b.x - a.x) * (c0.y + c1.y + c2.y - 3 * a.y) -
  (b.y - a.y) * (c0.x + c1.x + c2.x - 3 * a.x)

/-! ## 11. PolyClipping `#28`: `IsValidAelOrder` Exact Non-Crossing Side Test (`i == 0`) -/

/--
  Exact non-crossing side test in `IsValidAelOrder` when `newcomer` is collinear with
  `resident.top` (`crossProductSign64 resident.top newcomer.bot newcomer.top == 0`),
  `resident` is non-horizontal, and `s := crossProductSign64 resident.bot resident.top
  newcomer.bot ≠ 0`: returns `decide (s > 0)` (true iff `resident` lies strictly left of
  `newcomer` along the entire interval `(resident.top.y, newcomer.bot.y]`).
-/
def isValidAelOrderZeroTurn (resident newcomer : ActiveEdge) : Bool :=
  let i := crossProductSign64 resident.top newcomer.bot newcomer.top
  let s := crossProductSign64 resident.bot resident.top newcomer.bot
  if i == 0 && !resident.isHorizontal && s != 0 then
    decide (s > 0)
  else
    false

end

end LeanQbe.T.Examples.Clipper2.Ref
