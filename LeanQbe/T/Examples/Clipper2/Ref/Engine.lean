/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Clipper2.Ref.Core
public import LeanQbe.T.Examples.Clipper2.Ref.CoreArith


/-!
  LeanQbe.T.Examples.Clipper2.Ref.Engine: Faithful Lean 4 reference models of
  `CPP/Clipper2Lib/src/clipper.engine.cpp` and `include/clipper2/clipper.engine.h`,
  reflecting commits `1c34056`, `c62253f`, `037c463`, `3544489`, `1d784c0`, `8214b3f`, and
  `313a6ad`:
  1. `ClipType`, `FillRule`, `PathType`, `JoinWith`, and `isContributingClosed`.
  2. `ActiveEdge`, `ActiveFull`, `exactX`/`exactXQ`, `edgesOnSameLine`, and mirror helpers.
  3. Fixed-width 128-bit `exactXDecomp128` / `exactXLess128`, IEEE-754 `topXIEEE`, and
     scanbeam-clamped `addNewIntersectNode`.
  4. Full exact `isValidAelOrderExact` (`s_bot` before `i`), `setWindCountForClosedPathEdge`,
     `intersectEdgesWinding`, `insertLocalMinPair`, `deleteAdjacentPair`, `buildIntersectList`,
     and `updateEdgeIntoAELExact`.
  5. Unified symmetric 0.35 128-bit `perpDistSq128F64` / `checkJoinSymmetric128` and post-swap /
     post-delete join transitions (`UpdateEdgeIntoAEL`, `DoMaxima`, `DoHorizontal`,
     `ProcessIntersectList`).
  6. `DoSplitOp` sign test (`(area2 > 0) != (area1 > 0)`) and `SetZ` / `DoSplitOp` Z pre-population.
  7. `EliminateZeroWidthBridges` ring/edge splicing and exact-`ℚ` planar-arrangement `unionExactQ`.
  8. Computable `CheckSplitOwner` with `skipOwner`, `isDisposed`, and owner-forest helpers.
  9. PolyClipping `#24`, `#25`, and `#27` (truncated `div3FloorTdiv64` & 128-bit `signCross`).
  10. Exact-X `CmpExactXInt`, `ExactRoundedX`, `InsertLocalMinimaIntoAEL`, `DoHorizontal`,
      `InsertLeftEdge` finger guard, and `HasVertexPinch` (`8214b3f`, `313a6ad`).

  Strictly `[P-Ref]`-clean: `0` theorems/lemmas, `0` Proof/Spec/C0 imports.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Clipper2.Ref

@[expose] public section

/-! ## 1. ClipType, FillRule, PathType, JoinWith, and Boolean Winding Contribution -/

inductive ClipType where
  | noClip | intersection | union | difference | xor
  deriving DecidableEq, Inhabited

inductive FillRule where
  | evenOdd | nonZero | positive | negative
  deriving DecidableEq, Inhabited

inductive PathType where
  | subject | clip
  deriving DecidableEq, Inhabited

inductive JoinWith where
  | noJoin | left | right
  deriving DecidableEq, Inhabited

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
  Faithful translation of `ClipperBase::IsContributingClosed` (`clipper.engine.cpp`).
  In `SetWindCountForClosedPathEdge`, for `EvenOdd`, `windCnt = windDx ∈ {-1, +1}` and
  `windCnt2 ∈ {0, 1}` is the opposite polytype parity; for `NonZero`/`Positive`/`Negative`,
  `windCnt` is the larger-magnitude adjacent winding count (`expectedWindCnt`) and
  `windCnt2` is the exact opposite-polytype cumulative winding count.
-/
def isContributingClosed (ct : ClipType) (fr : FillRule) (pt : PathType)
    (windCnt windCnt2 : Int) : Bool :=
  let pass1 : Bool :=
    match fr with
    | .evenOdd  => true
    | .nonZero  => windCnt.natAbs == 1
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

/-! ## 2. Active Edge Representations, Exact Rational X, and Mirror Helpers -/

/-- Active edge endpoints and cached `currX` (`clipper.engine.h:Active`). -/
structure ActiveEdge where
  bot   : Point64
  top   : Point64
  currX : Int
  deriving Inhabited

def ActiveEdge.isHorizontal (e : ActiveEdge) : Bool :=
  e.top.y == e.bot.y

/-- Complete active-edge state faithful to `struct Active` (`clipper.engine.h`). -/
structure ActiveFull where
  bot         : Point64
  top         : Point64
  currX       : Int
  windDx      : Int
  windCnt     : Int
  windCnt2    : Int
  polytype    : PathType
  isOpen      : Bool
  isLeftBound : Bool
  joinWith    : JoinWith
  outrec      : Option Nat
  isMaximaTop : Bool
  localMinY   : Int
  nextPt      : Point64
  prevPrevPt  : Point64
  deriving Inhabited

def ActiveFull.toEdge (e : ActiveFull) : ActiveEdge :=
  { bot := e.bot, top := e.top, currX := e.currX }

def ActiveFull.isHot (e : ActiveFull) : Bool :=
  e.outrec.isSome

def ActiveFull.isHorizontal (e : ActiveFull) : Bool :=
  e.top.y == e.bot.y

/-- Exact rational x-coordinate of a non-horizontal active edge `e` at integer scanline `y`. -/
def exactX (e : ActiveEdge) (y : Int) : Rat :=
  let dy : Int := e.bot.y - e.top.y
  (e.bot.x : Rat) + (((e.top.x - e.bot.x) * (e.bot.y - y) : Int) : Rat) / (dy : Rat)

/-- Exact rational x-coordinate of a non-horizontal active edge `e` at rational scanline `y`. -/
def exactXQ (e : ActiveEdge) (y : Rat) : Rat :=
  let dy : Rat := ((e.bot.y - e.top.y : Int) : Rat)
  (e.bot.x : Rat) + ((e.top.x - e.bot.x : Int) : Rat) * ((e.bot.y : Rat) - y) / dy

/-- Exact line coincidence of two non-horizontal edges (`CheckJoinLeft`/`CheckJoinRight`). -/
def edgesOnSameLine (e1 e2 : ActiveEdge) : Bool :=
  !e1.isHorizontal && !e2.isHorizontal &&
  isCollinear64 e1.bot e1.top e2.bot &&
  isCollinear64 e1.bot e1.top e2.top

/-- Mirror reflection `x ↦ -x` on `Point64` and `ActiveEdge`. -/
def mirrorXPt (p : Point64) : Point64 :=
  { x := -p.x, y := p.y, z := p.z }

def mirrorXEdge (e : ActiveEdge) : ActiveEdge :=
  { bot := mirrorXPt e.bot, top := mirrorXPt e.top, currX := -e.currX }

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
def engLerpPtQ (p q : PointQ) (t : Rat) : PointQ :=
  { x := (1 - t) * p.x + t * q.x, y := (1 - t) * p.y + t * q.y, z := 0 }

/-! ## 3. Fixed-Width 128-Bit `ExactXDecomp`/`IsExactXLess`, `TopX`, and Scanbeam Clamping -/

/-- Floor-quotient + remainder decomposition `x(y) = q + r / dy` with `0 ≤ r < dy`. -/
structure ExactXParts where
  q  : Int64
  r  : UInt64
  dy : UInt64
  deriving Inhabited

/--
  Faithful 128-bit translation of `ExactXDecomp` (`clipper.engine.cpp:1444-1474`).
  All intermediate unsigned products stay `< 2^124 < 2^128` across `±MAX_COORD`.
-/
noncomputable def exactXDecomp128 (e : ActiveEdge) (y : Int) : ExactXParts :=
  if e.isHorizontal || y == e.bot.y || e.top.x == e.bot.x then
    let qv := if y == e.top.y && !e.isHorizontal then e.top.x else e.bot.x
    { q := Int64.ofInt qv, r := 0, dy := 1 }
  else if y == e.top.y then
    { q := Int64.ofInt e.top.x, r := 0, dy := 1 }
  else
    let dyU : UInt64 := UInt64.ofNat (e.bot.y - e.top.y).natAbs
    let uyU : UInt64 := UInt64.ofNat (e.bot.y - y).natAbs
    let dx : Int := e.top.x - e.bot.x
    let udxU : UInt64 := UInt64.ofNat dx.natAbs
    let prod := multiplyUInt64 udxU uyU
    let prodNat := prod.hi.toNat * 2^64 + prod.lo.toNat
    let dyNat := dyU.toNat
    let uqU : UInt64 := UInt64.ofNat (prodNat / dyNat)
    let urU : UInt64 := UInt64.ofNat (prodNat % dyNat)
    let bx64 : Int64 := Int64.ofInt e.bot.x
    if dx ≥ 0 then
      { q := bx64 + uqU.toInt64, r := urU, dy := dyU }
    else if urU == 0 then
      { q := bx64 - uqU.toInt64, r := 0, dy := dyU }
    else
      { q := bx64 - uqU.toInt64 - 1, r := dyU - urU, dy := dyU }

/--
  Exact 128-bit comparison of `exactX a y < exactX b y` matching the exact path of
  `IsExactXLess` (`clipper.engine.cpp:1489-1502`), with zero 192-bit overflow.
-/
noncomputable def exactXLess128 (a b : ActiveEdge) (y : Int) : Bool :=
  if a.isHorizontal || b.isHorizontal then decide (a.currX < b.currX)
  else
    let pa := exactXDecomp128 a y
    let pb := exactXDecomp128 b y
    if pa.q != pb.q then decide (pa.q < pb.q)
    else if pa.r == 0 && pb.r == 0 then false
    else
      let lhs := multiplyUInt64 pa.r pb.dy
      let rhs := multiplyUInt64 pb.r pa.dy
      if lhs.hi != rhs.hi then decide (lhs.hi < rhs.hi)
      else decide (lhs.lo < rhs.lo)

/--
  Fast-path + 128-bit exact `IsExactXLess` parameterized by global fast-path guard `guard`:
  short-circuits when `|a.currX - b.currX| > guard`, otherwise runs `exactXLess128`.
-/
noncomputable def exactXLess128WithGuard (guard : Int)
    (a b : ActiveEdge) (y : Int) : Bool :=
  let diff := a.currX - b.currX
  if diff < -guard then true
  else if diff > guard then false
  else exactXLess128 a b y

/-- IEEE-754 `GetDx(bot, top)` (`clipper.engine.cpp:113-121`) under any `rn`. -/
def getDxIEEE (rn : Rat → Rat) (bot top : Point64) : Rat :=
  let dy := top.y - bot.y
  if dy == 0 then 0
  else fdiv64 rn (rn ((top.x - bot.x : Int) : Rat)) (rn (dy : Rat))

/-- IEEE-754 `TopX(ae, currentY)` (`clipper.engine.cpp:123-130`) under any `rn`. -/
def topXIEEE (rn : Rat → Rat) (e : ActiveEdge) (currentY : Int) : Int :=
  if currentY == e.top.y || e.top.x == e.bot.x then e.top.x
  else if currentY == e.bot.y then e.bot.x
  else
    let dx := getDxIEEE rn e.bot e.top
    let prod := fmul64 rn dx (rn ((currentY - e.bot.y : Int) : Rat))
    e.bot.x + roundEvenRat prod

/-- Integer clamping `std::clamp(v, lo, hi)`. -/
def engClampInt (v lo hi : Int) : Int :=
  if v < lo then lo else if v > hi then hi else v

/--
  Faithful model of `ClipperBase::AddNewIntersectNode` (`clipper.engine.cpp:3733-3765`):
  computes `ip` via `getLineIntersectPtExact` (falling back to `(e1.currX, topY)` if parallel),
  then clamps `ip.y` into `[topY, botY]` using either the flatter-edge segment projection +
  `std::clamp` (when `|dx| > 100`) or direct scanbeam clamping + `topXIEEE`.
-/
def addNewIntersectNode (rn : Rat → Rat)
    (closestPt : Point64 → Point64 → Point64 → Point64)
    (e1 e2 : ActiveEdge) (botY topY : Int) : Point64 :=
  let ip0 : Point64 :=
    match getLineIntersectPtExact e1.bot e1.top e2.bot e2.top with
    | some p => p
    | none   => { x := e1.currX, y := topY, z := 0 }
  if ip0.y > botY || ip0.y < topY then
    let absDx1 := ratAbs (getDxIEEE rn e1.bot e1.top)
    let absDx2 := ratAbs (getDxIEEE rn e2.bot e2.top)
    if absDx1 > (100 : Rat) || absDx2 > (100 : Rat) then
      let e := if absDx1 > absDx2 then e1 else e2
      let pBot : Point64 := { x := topXIEEE rn e botY, y := botY, z := 0 }
      let pTop : Point64 := { x := topXIEEE rn e topY, y := topY, z := 0 }
      let proj := closestPt ip0 pBot pTop
      { proj with y := engClampInt proj.y topY botY }
    else
      let iy := if ip0.y < topY then topY else botY
      let ix := if absDx1 < absDx2 then topXIEEE rn e1 iy else topXIEEE rn e2 iy
      { x := ix, y := iy, z := 0 }
  else
    ip0

/-! ## 4. Full Exact `IsValidAelOrder`, Cumulative Winding, and AEL Sweep Operations -/

/--
  Full exact `IsValidAelOrder` (`clipper.engine.cpp:1505-1553`, commit `c62253f`):
  Checks exact side `s_bot = CrossProductSign(resident.bot, resident.top, newcomer.bot)`
  BEFORE slope turn `i = CrossProductSign(resident.top, newcomer.bot, newcomer.top)`,
  followed by all exact collinear tie-breakers (resolving `#28` and CX-1).
-/
def isValidAelOrderExact (resident newcomer : ActiveFull) : Bool :=
  if !resident.isHorizontal then
    let sBot := crossProductSign64 resident.bot resident.top newcomer.bot
    if sBot != 0 then decide (sBot > 0)
    else
      let i := crossProductSign64 resident.top newcomer.bot newcomer.top
      if i != 0 then decide (i < 0)
      else if !resident.isMaximaTop && resident.top.y > newcomer.top.y then
        decide (crossProductSign64 newcomer.bot resident.top resident.nextPt ≤ 0)
      else if !newcomer.isMaximaTop && newcomer.top.y > resident.top.y then
        decide (crossProductSign64 newcomer.bot newcomer.top newcomer.nextPt ≥ 0)
      else
        let y := newcomer.bot.y
        if resident.bot.y != y || resident.localMinY != y then newcomer.isLeftBound
        else if resident.isLeftBound != newcomer.isLeftBound then newcomer.isLeftBound
        else if isCollinear64 resident.prevPrevPt resident.bot resident.top then true
        else
          decide (crossProductSign64 resident.prevPrevPt newcomer.bot newcomer.prevPrevPt > 0) ==
            newcomer.isLeftBound
  else
    if newcomer.bot.x != resident.currX then decide (newcomer.bot.x > resident.currX)
    else
      let i := crossProductSign64 resident.top newcomer.bot newcomer.top
      if i != 0 then decide (i < 0) else newcomer.isLeftBound

/--
  Closed-form invariant for Clipper2's `e.wind_cnt` under `NonZero`/`Positive`/`Negative`:
  equals the larger-magnitude winding count of the two regions `(wBefore, wBefore + windDx)`
  adjacent to `e`.
-/
def expectedWindCnt (wBefore windDx : Int) : Int :=
  let wAfter := wBefore + windDx
  if wAfter.natAbs > wBefore.natAbs then wAfter else wBefore

/-- Cumulative signed winding sum of closed edges matching predicate `pred` in `prefixAel`. -/
def sumWindDx (prefixAel : List ActiveFull) (pred : ActiveFull → Bool) : Int :=
  prefixAel.foldl (fun acc e => if !e.isOpen && pred e then acc + e.windDx else acc) 0

/--
  Faithful model of `ClipperBase::SetWindCountForClosedPathEdge` (`clipper.engine.cpp:1333-1408`)
  given `leftPrefix` (all AEL edges strictly to the left of `e`, in left-to-right order).
-/
def setWindCountForClosedPathEdge (fr : FillRule) (leftPrefix : List ActiveFull)
    (e : ActiveFull) : ActiveFull :=
  let rec splitAtLastSame : List ActiveFull → Option (ActiveFull × List ActiveFull)
    | [] => none
    | x :: xs =>
      match splitAtLastSame xs with
      | some (e2, after) => some (e2, after)
      | none => if !x.isOpen && x.polytype == e.polytype then some (x, xs) else none
  let (wc, wc2Start, oppScan) : (Int × Int × List ActiveFull) :=
    match splitAtLastSame leftPrefix with
    | none => (e.windDx, (0 : Int), leftPrefix)
    | some (e2, after) =>
      if fr == FillRule.evenOdd then
        (e.windDx, e2.windCnt2, after)
      else
        let wc' :=
          if e2.windCnt * e2.windDx < 0 then
            if e2.windCnt.natAbs > 1 then
              if e2.windDx * e.windDx < 0 then e2.windCnt
              else e2.windCnt + e.windDx
            else
              if e.isOpen then 1 else e.windDx
          else
            if e2.windDx * e.windDx < 0 then e2.windCnt
            else e2.windCnt + e.windDx
        (wc', e2.windCnt2, after)
  let wc2 :=
    if fr == FillRule.evenOdd then
      oppScan.foldl (fun acc x =>
        if !x.isOpen && x.polytype != e.polytype then (if acc == 0 then 1 else 0) else acc)
        wc2Start
    else
      oppScan.foldl (fun acc x =>
        if !x.isOpen && x.polytype != e.polytype then acc + x.windDx else acc)
        wc2Start
  { e with windCnt := wc, windCnt2 := wc2 }

/--
  Faithful model of closed-edge winding count updates in `ClipperBase::IntersectEdges`
  (`clipper.engine.cpp:2879-2912`) when adjacent `e1` (left) and `e2` (right) cross and swap
  into `(e2', e1')`.
-/
def intersectEdgesWinding (fr : FillRule) (e1 e2 : ActiveFull) : ActiveFull × ActiveFull :=
  if e1.polytype == e2.polytype then
    if fr == .evenOdd then
      ({ e2 with windCnt := e1.windCnt }, { e1 with windCnt := e2.windCnt })
    else
      let wc1' := if e1.windCnt + e2.windDx == 0 then -e1.windCnt else e1.windCnt + e2.windDx
      let wc2' := if e2.windCnt - e1.windDx == 0 then -e2.windCnt else e2.windCnt - e1.windDx
      ({ e2 with windCnt := wc2' }, { e1 with windCnt := wc1' })
  else
    if fr != .evenOdd then
      ({ e2 with windCnt2 := e2.windCnt2 - e1.windDx },
       { e1 with windCnt2 := e1.windCnt2 + e2.windDx })
    else
      ({ e2 with windCnt2 := if e2.windCnt2 == 0 then 1 else 0 },
       { e1 with windCnt2 := if e1.windCnt2 == 0 then 1 else 0 })

/-- Find exact insertion prefix for `newcomer` in `ael` via `isValidAelOrderExact`. -/
def splitInsertPos (ael : List ActiveFull) (newcomer : ActiveFull) :
    List ActiveFull × List ActiveFull :=
  match ael with
  | [] => ([], [])
  | x :: xs =>
    if isValidAelOrderExact x newcomer then
      let (l, r) := splitInsertPos xs newcomer
      (x :: l, r)
    else ([], x :: xs)

/--
  Faithful model of `InsertLeftEdge` + `InsertRightEdge` + `SetWindCountForClosedPathEdge`
  for a closed local-minimum pair `(lb, rb)` (`lb.polytype = rb.polytype`,
  `lb.windDx + rb.windDx = 0`).
-/
def insertLocalMinPair (fr : FillRule) (ael : List ActiveFull)
    (lb rb : ActiveFull) : List ActiveFull :=
  let (pre, post) := splitInsertPos ael lb
  let lb' := setWindCountForClosedPathEdge fr pre lb
  let rb' := { rb with windCnt := lb'.windCnt, windCnt2 := lb'.windCnt2 }
  pre ++ lb' :: rb' :: post

/-- Adjacent swap at index `k` with `intersectEdgesWinding` update. -/
def swapAdjacentWithWinding (fr : FillRule) : Nat → List ActiveFull → List ActiveFull
  | _, [] => []
  | _, [x] => [x]
  | 0, x :: y :: rest =>
    let (y', x') := intersectEdgesWinding fr x y
    y' :: x' :: rest
  | k + 1, x :: rest => x :: swapAdjacentWithWinding fr k rest

/--
  Single insertion-bubble pass of `BuildIntersectList` / `MergeSelRange` using exact 128-bit
  `exactXLess128` at scanline `topY`, updating windings via `intersectEdgesWinding` on every swap.
-/
noncomputable def insertExactXSorted (fr : FillRule) (topY : Int) (e : ActiveFull) :
    List ActiveFull → List ActiveFull
  | [] => [e]
  | x :: xs =>
    if exactXLess128 e.toEdge x.toEdge topY then
      let (e', x') := intersectEdgesWinding fr x e
      e' :: x' :: xs
    else
      x :: insertExactXSorted fr topY e xs

/-- Right-to-left exact-X insertion into a reversed already-sorted prefix (`e` bubbles leftward). -/
noncomputable def bubbleLeftExactXRev (fr : FillRule) (topY : Int) :
    List ActiveFull → ActiveFull → List ActiveFull
  | [], e => [e]
  | last :: revInit, e =>
    if exactXLess128 e.toEdge last.toEdge topY then
      let (e', last') := intersectEdgesWinding fr last e
      last' :: bubbleLeftExactXRev fr topY revInit e'
    else
      e :: last :: revInit

/-- Right-to-left exact-X insertion into an already-sorted prefix (`e` bubbles leftward). -/
noncomputable def bubbleLeftExactX (fr : FillRule) (topY : Int)
    (pre : List ActiveFull) (e : ActiveFull) : List ActiveFull :=
  (bubbleLeftExactXRev fr topY pre.reverse e).reverse

/-- Complete exact-X sort for `BuildIntersectList` at `topY` preserving exact winding counts. -/
noncomputable def buildIntersectSortExactX (fr : FillRule) (topY : Int)
    (ael : List ActiveFull) :
    List ActiveFull :=
  ael.foldl (fun sorted e => bubbleLeftExactX fr topY sorted e) []

/--
  Predicate for `UpdateEdgeIntoAEL` left-bubble swap (`clipper.engine.cpp:2719-2720`, `c62253f`):
  uses exact `isCollinear64 prev.bot e.bot prev.top` (fixing CX-5 `prev->bot == e->bot`).
-/
def needsSlopeSwapLeft (prev e : ActiveFull) : Bool :=
  !prev.isHorizontal && !e.isHorizontal &&
  isCollinear64 prev.bot e.bot prev.top &&
  decide (crossProductSign64 prev.top e.bot e.top > 0)

/-- Predicate for `UpdateEdgeIntoAEL` right-bubble swap (`clipper.engine.cpp:2729-2730`). -/
def needsSlopeSwapRight (e next : ActiveFull) : Bool :=
  !e.isHorizontal && !next.isHorizontal &&
  isCollinear64 next.bot e.bot next.top &&
  decide (crossProductSign64 next.top e.bot e.top < 0)

/-- Left-bubble loop in `UpdateEdgeIntoAEL` on reversed prefix (`passedRight` moves right). -/
def updateBubbleLeftRev (fr : FillRule) :
    List ActiveFull → ActiveFull → List ActiveFull × ActiveFull × List ActiveFull
  | [], e => ([], e, [])
  | prev :: revInit, e =>
    if needsSlopeSwapLeft prev e then
      let (e', prev') := intersectEdgesWinding fr prev e
      let (revLeft, eFin, passedRight) := updateBubbleLeftRev fr revInit e'
      (revLeft, eFin, passedRight ++ [prev'])
    else (prev :: revInit, e, [])

/-- Right-bubble loop in `UpdateEdgeIntoAEL` (`passedLeft` moves left of `e`). -/
def updateBubbleRight (fr : FillRule) :
    ActiveFull → List ActiveFull → List ActiveFull × ActiveFull × List ActiveFull
  | e, [] => ([], e, [])
  | e, next :: rest =>
    if needsSlopeSwapRight e next then
      let (next', e') := intersectEdgesWinding fr e next
      let (passedLeft, eFin, postRight) := updateBubbleRight fr e' rest
      (next' :: passedLeft, eFin, postRight)
    else ([], e, next :: rest)

/--
  Full `UpdateEdgeIntoAEL` transition at `pre ++ [old] ++ post` replacing `old` with `eNew`
  (`eNew.bot = old.top`, same `windDx`/`polytype`/`windCnt`/`windCnt2`) and running both
  exact-`isCollinear64` slope-swap loops.
-/
def updateEdgeIntoAELExact (fr : FillRule) (pre : List ActiveFull) (eNew : ActiveFull)
    (post : List ActiveFull) : List ActiveFull :=
  let (revLeft, e1, passedRight) := updateBubbleLeftRev fr pre.reverse eNew
  let (passedLeft, e2, postRight) := updateBubbleRight fr e1 (passedRight ++ post)
  revLeft.reverse ++ passedLeft ++ e2 :: postRight

/-- Delete an adjacent closed maxima pair `(e1, e2)` from `pre ++ [e1, e2] ++ post`. -/
def deleteAdjacentPair (pre post : List ActiveFull) : List ActiveFull :=
  pre ++ post

/-! ## 5. Unified Symmetric 0.35 128-Bit `CheckJoin` & Post-Delete/Swap Joins -/

/-- Exact 128-bit cross product `(pt - line1) × (line2 - line1)` in `Int128Parts`. -/
def cross128Parts (pt line1 line2 : Point64) : Int128Parts :=
  let a := Int64.ofInt (pt.x - line1.x)
  let b := Int64.ofInt (pt.y - line1.y)
  let c := Int64.ofInt (line2.x - line1.x)
  let d := Int64.ofInt (line2.y - line1.y)
  let ad := multiplyInt64Portable a d
  let cb := multiplyInt64Portable c b
  let lo := ad.lo - cb.lo
  let borrow : Int64 := if ad.lo < cb.lo then 1 else 0
  { hi := ad.hi - cb.hi - borrow, lo := lo }

/--
  Faithful model of `PerpendicDistFromLineSqrd<int64_t>` (`clipper.core.h:980-1007`):
  exact 128-bit numerator `a * d - c * b` (zero FP cancellation across `±MAX_COORD`)
  followed by IEEE-754 `double` squaring and division.
-/
def perpDistSq128F64 (rn : Rat → Rat) (pt line1 line2 : Point64) : Rat :=
  let c := line2.x - line1.x
  let d := line2.y - line1.y
  if c == 0 && d == 0 then 0
  else
    let cr := (cross128Parts pt line1 line2).toInt
    let crossD := rn (cr : Rat)
    let cf := rn (c : Rat)
    let df := rn (d : Rat)
    let cdSq := fadd64 rn (fmul64 rn cf cf) (fmul64 rn df df)
    fdiv64 rn (fmul64 rn crossD crossD) cdSq

/--
  Unified symmetric `CheckJoinLeft`/`CheckJoinRight` predicate (`clipper.engine.cpp:4283-4287`
  and `4315-4319`, commit `037c463`): unified `0.35` threshold + exact line coincidence
  `IsCollinear(adj.bot, adj.top, e.bot) && IsCollinear(adj.bot, adj.top, e.top)`.
-/
def checkJoinSymmetric128 (rn : Rat → Rat) (e adj : ActiveEdge) (pt : Point64) : Bool :=
  !e.isHorizontal && !adj.isHorizontal &&
  decide (perpDistSq128F64 rn pt adj.bot adj.top ≤ (35 : Rat) / 100) &&
  isCollinear64 adj.bot adj.top e.bot &&
  isCollinear64 adj.bot adj.top e.top

/-- Exact-integer-threshold variant of `checkJoinSymmetric128` (`100 * cr^2 ≤ 35 * (c^2 + d^2)`). -/
def checkJoinExact128 (e adj : ActiveEdge) (pt : Point64) : Bool :=
  let c := adj.top.x - adj.bot.x
  let d := adj.top.y - adj.bot.y
  let cr := (cross128Parts pt adj.bot adj.top).toInt
  !e.isHorizontal && !adj.isHorizontal &&
  decide (100 * cr * cr ≤ 35 * (c * c + d * d)) &&
  isCollinear64 adj.bot adj.top e.bot &&
  isCollinear64 adj.bot adj.top e.top

/-- Two adjacent active edges are an unjoined hot closed collinear pair. -/
def isUnjoinedHotCollinearPair (e1 e2 : ActiveFull) : Bool :=
  e1.isHot && e2.isHot && !e1.isOpen && !e2.isOpen &&
  e1.joinWith != .right && edgesOnSameLine e1.toEdge e2.toEdge

/-- Join an adjacent hot closed collinear pair `(e1, e2)` (matching `CheckJoinLeft`/`Right`). -/
def joinAdjacentPair (e1 e2 : ActiveFull) : ActiveFull × ActiveFull :=
  if isUnjoinedHotCollinearPair e1 e2 then
    ({ e1 with outrec := none, joinWith := .right },
     { e2 with outrec := none, joinWith := .left })
  else (e1, e2)

/-- Split a joined edge at index `k` (re-heating both it and its join partner). -/
def splitPairAt (outId : Nat) : Nat → List ActiveFull → List ActiveFull
  | _, [] => []
  | _, [x] => [x]
  | 0, x :: y :: rest =>
    { x with outrec := some outId, joinWith := .noJoin } ::
    { y with outrec := some outId, joinWith := .noJoin } :: rest
  | k + 1, x :: rest => x :: splitPairAt outId k rest

/-- Apply `joinAdjacentPair` at boundary index `k` (between `ael[k]` and `ael[k+1]`). -/
def checkJoinAt (k : Nat) (ael : List ActiveFull) : List ActiveFull :=
  match k, ael with
  | _, [] => []
  | _, [x] => [x]
  | 0, x :: y :: rest =>
    let (x', y') := joinAdjacentPair x y
    x' :: y' :: rest
  | k' + 1, x :: rest => x :: checkJoinAt k' rest

/--
  Post-delete join restoration for `DoMaxima` and `DoHorizontal` (`clipper.engine.cpp:4016-4026`,
  `4238-4247`): deleting adjacent edges at `pre ++ [d1, d2] ++ post` brings `pre.last` next to
  `post.head` and immediately runs `CheckJoinLeft` at the newly adjacent boundary.
-/
def deleteAndCheckJoin (pre post : List ActiveFull) : List ActiveFull :=
  match pre.reverse, post with
  | [], _ => post
  | _, [] => pre
  | l :: revInit, r :: rRest =>
    let (l', r') := joinAdjacentPair l r
    revInit.reverse ++ l' :: r' :: rRest

/--
  Post-swap join restoration for `ProcessIntersectList` and `UpdateEdgeIntoAEL`:
  swapping adjacent `(e1, e2)` in `pre ++ [e1, e2] ++ post` into `pre ++ [e2', e1'] ++ post`
  checks joins at all three affected boundaries: `(pre.last, e2')`, `(e2', e1')`,
  and `(e1', post.head)`.
-/
def swapAndCheckJoins (pre : List ActiveFull) (e1 e2 : ActiveFull)
    (post : List ActiveFull) : List ActiveFull :=
  let (e2a, e1a) := joinAdjacentPair e2 e1
  let (pre', e2b) :=
    match pre.reverse with
    | [] => ([], e2a)
    | l :: revInit =>
      let (l', e2') := joinAdjacentPair l e2a
      (revInit.reverse ++ [l'], e2')
  let (e1b, post') :=
    match post with
    | [] => (e1a, [])
    | r :: rRest =>
      let (e1', r') := joinAdjacentPair e1a r
      (e1', r' :: rRest)
  pre' ++ e2b :: e1b :: post'

/-! ## 6. `DoSplitOp` Exact Sign Test (`037c463`) & `SetZ`/`DoSplitOp` Z Prep (`1c34056`) -/

/-- Exact doubled area of triangle `(pt1, pt2, pt3)` matching `AreaTriangle`. -/
def areaTriangle2 (pt1 pt2 pt3 : Point64) : Int :=
  (pt3.y + pt1.y) * (pt3.x - pt1.x) +
  (pt1.y + pt2.y) * (pt1.x - pt2.x) +
  (pt2.y + pt3.y) * (pt2.x - pt3.x)

/--
  Faithful `DoSplitOp` twist-classification test (`clipper.engine.cpp:2582`, commit `037c463`):
  `const bool is_twist = (area2 > 0) != (area1 > 0);` (fixes the CX-7 2× scale bug).
-/
def doSplitOpIsTwist (area1 area2 : Rat) : Bool :=
  decide (area2 > 0) != decide (area1 > 0)

/-- Old buggy `DoSplitOp` twist test (`absArea2 <= absArea1 && (area2 > 0) != (area1 > 0)`). -/
def doSplitOpIsTwistBuggyOrig (area1 area2 : Rat) : Bool :=
  decide (ratAbs area2 ≤ ratAbs area1) && (decide (area2 > 0) != decide (area1 > 0))

/--
  Faithful model of `ClipperBase::SetZ` pre-population + Subject-before-Clip ordering
  (`clipper.engine.cpp:1109-1126`).
-/
def setZPrepare (defaultZ : Int) (pt1 : PathType)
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
  Faithful model of `ClipperBase::DoSplitOp` Z pre-population (`clipper.engine.cpp:2536-2544`,
  commit `1c34056`) before invoking `zCallback_`.
-/
def doSplitOpPrepareZ (defaultZ : Int)
    (prevPt splitPt splitNextPt nextNextPt ipRaw : Point64) :
    (Point64 × Point64 × Point64 × Point64 × Point64) :=
  let z0 :=
    if ipRaw.eq2D prevPt then prevPt.z
    else if ipRaw.eq2D splitPt then splitPt.z
    else if ipRaw.eq2D splitNextPt then splitNextPt.z
    else if ipRaw.eq2D nextNextPt then nextNextPt.z
    else defaultZ
  (prevPt, splitPt, splitNextPt, nextNextPt, { ipRaw with z := z0 })

/-! ## 7. `EliminateZeroWidthBridges` & Exact-`ℚ` Planar-Arrangement `Union` -/

/-- Directed integer edge `a → b`. -/
structure DirectedEdge64 where
  a : Point64
  b : Point64
  deriving Inhabited

def DirectedEdge64.rev (e : DirectedEdge64) : DirectedEdge64 :=
  { a := e.b, b := e.a }

def DirectedEdge64.l1Len (e : DirectedEdge64) : Nat :=
  (e.b.x - e.a.x).natAbs + (e.b.y - e.a.y).natAbs

def DirectedEdge64.area2Term (e : DirectedEdge64) : Int :=
  (e.a.y + e.b.y) * (e.a.x - e.b.x)

/-- Exact L1 perimeter of a list of directed integer edges. -/
def totalL1Len64 (es : List DirectedEdge64) : Nat :=
  es.foldl (fun acc e => acc + e.l1Len) 0

/-- Exact doubled shoelace area of a list of directed integer edges. -/
def totalArea2Edges64 (es : List DirectedEdge64) : Int :=
  es.foldl (fun acc e => acc + e.area2Term) 0

/-- Convert a closed vertex ring `[v0, v1, ..., v_{n-1}]` to directed edges. -/
def ringToEdges64 (ring : List Point64) : List DirectedEdge64 :=
  let n := ring.length
  if n < 2 then []
  else (List.range n).map fun i => { a := ring[i]!, b := ring[(i + 1) % n]! }

/--
  Intra-ring zero-width bridge splice (`clipper.engine.cpp:702-743`):
  given a single ring split at opposing edges `(P → Q)` and `(Q → P)`:
  `[P] ++ [Q] ++ mid1 ++ [Q] ++ [P] ++ mid2` decomposes into two rings
  `[P] ++ mid2` and `[Q] ++ mid1` whose combined edge multiset removes `(P → Q)` and `(Q → P)`.
-/
def spliceSameRing64 (p q : Point64) (mid1 mid2 : List Point64) :
    List Point64 × List Point64 :=
  (p :: mid2, q :: mid1)

/--
  Inter-ring shared-boundary merge (`clipper.engine.cpp:744-760`):
  given ring 1 `[P, Q] ++ r1` (having edge `P → Q`) and ring 2 `[Q, P] ++ r2` (having edge `Q → P`),
  merges them into one ring `[P] ++ r2 ++ [Q] ++ r1` whose edge multiset removes `(P → Q)`
  and `(Q → P)`.
-/
def spliceTwoRings64 (p q : Point64) (r1 r2 : List Point64) : List Point64 :=
  p :: (r2 ++ q :: r1)

/-- Remove the first occurrence of `target` from `es`, returning `some rest` if found. -/
def removeFirstEdge64 (target : DirectedEdge64) :
    List DirectedEdge64 → Option (List DirectedEdge64)
  | [] => none
  | e :: es =>
    if e.a.eq2D target.a && e.b.eq2D target.b then some es
    else
      match removeFirstEdge64 target es with
      | some rest => some (e :: rest)
      | none => none

/--
  Single-step opposing-edge cancellation: removes the first pair `(e, e.rev)` in `es`
  (with `¬ e.a.eq2D e.b`).
-/
def cancelOneOpposing64 : List DirectedEdge64 → Option (List DirectedEdge64)
  | [] => none
  | e :: es =>
    if e.a.eq2D e.b then
      match cancelOneOpposing64 es with
      | some rest => some (e :: rest)
      | none => none
    else
      match removeFirstEdge64 e.rev es with
      | some rest => some rest
      | none =>
        match cancelOneOpposing64 es with
        | some rest => some (e :: rest)
        | none => none

/--
  Fuel-bounded (actually strictly decreasing by 2 edges per step) opposing-edge cancellation loop
  used by `EliminateZeroWidthBridges` on subdivided elementary integer edges.
-/
def cancelOpposingEdges64Aux : Nat → List DirectedEdge64 → List DirectedEdge64
  | 0, es => es
  | fuel + 1, es =>
    match cancelOneOpposing64 es with
    | some es' => cancelOpposingEdges64Aux fuel es'
    | none => es

def cancelOpposingEdges64 (es : List DirectedEdge64) : List DirectedEdge64 :=
  let nonDegen := es.filter fun e => !(e.a.eq2D e.b)
  cancelOpposingEdges64Aux nonDegen.length nonDegen

/-- Exact 2D rational point (no `z` field so 2D equality is structural `=`). -/
structure PtQ where
  x : Rat
  y : Rat
  deriving DecidableEq, Inhabited

def PointQ.toPtQ (p : PointQ) : PtQ := ⟨p.x, p.y⟩
def PtQ.toPointQ (p : PtQ) : PointQ := ⟨p.x, p.y, 0⟩

def ptQLt (a b : PtQ) : Bool :=
  decide (a.x < b.x ∨ (a.x = b.x ∧ a.y < b.y))

def crossPtQ (a b p : PtQ) : Rat :=
  (b.x - a.x) * (p.y - a.y) - (b.y - a.y) * (p.x - a.x)

def midpointQ (a b : PtQ) : PtQ :=
  { x := (a.x + b.x) / 2, y := (a.y + b.y) / 2 }

/-- Right-hand normal `(b.y - a.y, -(b.x - a.x))` where `crossPtQ a b (m + t*n) < 0` for `t > 0`. -/
def rightNormalQ (a b : PtQ) : PtQ :=
  { x := b.y - a.y, y := -(b.x - a.x) }

def addScaledQ (m n : PtQ) (t : Rat) : PtQ :=
  { x := m.x + t * n.x, y := m.y + t * n.y }

/-- Directed exact rational edge `a → b`. -/
structure DirectedEdgeQ where
  a : PtQ
  b : PtQ
  deriving DecidableEq, Inhabited

def DirectedEdgeQ.rev (e : DirectedEdgeQ) : DirectedEdgeQ :=
  { a := e.b, b := e.a }

def edgeQLt (e1 e2 : DirectedEdgeQ) : Bool :=
  if e1.a != e2.a then ptQLt e1.a e2.a else ptQLt e1.b e2.b

/-- Canonical undirected orientation of a directed edge (`a < b` lexicographically). -/
def canonSegQ (e : DirectedEdgeQ) : DirectedEdgeQ :=
  if ptQLt e.a e.b then e else e.rev

/-- Exact leftward-ray winding contribution of rational edge `a → b` at `q`. -/
def edgeWindQ (a b q : PtQ) : Int :=
  let side := crossPtQ a b q
  if a.y ≤ q.y then
    if q.y < b.y ∧ side < 0 then 1 else 0
  else
    if b.y ≤ q.y ∧ side > 0 then -1 else 0

/-- Exact winding sum of a directed rational edge list at `q`. -/
def totalWindingEdgesQ (es : List DirectedEdgeQ) (q : PtQ) : Int :=
  es.foldl (fun acc e => acc + edgeWindQ e.a e.b q) 0

/-- Convert a closed `PathQ` into its directed `DirectedEdgeQ` list. -/
def pathQToEdges (p : PathQ) : List DirectedEdgeQ :=
  let n := p.size
  if n < 2 then []
  else (List.range n).map fun i =>
    { a := p[i]!.toPtQ, b := p[(i + 1) % n]!.toPtQ }

/-- Convert an array of closed `PathQ` contours into directed edges. -/
def pathsQToEdges (ps : Array PathQ) : List DirectedEdgeQ :=
  ps.toList.flatMap pathQToEdges

/-- Exact winding number of closed polygon array `ps` at `q`. -/
def totalWindingQ (q : PtQ) (ps : Array PathQ) : Int :=
  totalWindingEdgesQ (pathsQToEdges ps) q

/-- Exact doubled shoelace area of a directed rational edge list. -/
def totalArea2EdgesQ (es : List DirectedEdgeQ) : Rat :=
  es.foldl (fun acc e => acc + (e.a.y + e.b.y) * (e.a.x - e.b.x)) 0

/-- Decidable test: `p` lies on closed segment `[a, b]`. -/
def ptOnClosedSegQ (p a b : PtQ) : Bool :=
  decide (crossPtQ a b p = 0 ∧
    min a.x b.x ≤ p.x ∧ p.x ≤ max a.x b.x ∧
    min a.y b.y ≤ p.y ∧ p.y ≤ max a.y b.y)

/-- Decidable test: `p` lies strictly in the open interior of segment `[a, b]`. -/
def ptStrictOnSegQ (p a b : PtQ) : Bool :=
  p != a && p != b && ptOnClosedSegQ p a b

/-- Exact intersection point of two non-parallel closed segments, if any. -/
def segIntersectPtQ (e1 e2 : DirectedEdgeQ) : Option PtQ :=
  let dx1 := e1.b.x - e1.a.x
  let dy1 := e1.b.y - e1.a.y
  let dx2 := e2.b.x - e2.a.x
  let dy2 := e2.b.y - e2.a.y
  let det := dy1 * dx2 - dy2 * dx1
  if det == 0 then none
  else
    let num1 := (e1.a.x - e2.a.x) * dy2 - (e1.a.y - e2.a.y) * dx2
    let num2 := (e1.a.x - e2.a.x) * dy1 - (e1.a.y - e2.a.y) * dx1
    let t1 := num1 / det
    let t2 := num2 / det
    if 0 ≤ t1 && t1 ≤ 1 && 0 ≤ t2 && t2 ≤ 1 then
      some { x := e1.a.x + t1 * dx1, y := e1.a.y + t1 * dy1 }
    else none

/-- Linear parameter of `p` along non-degenerate segment `a → b`. -/
def paramOnSegQ (a b p : PtQ) : Rat :=
  if a.x != b.x then (p.x - a.x) / (b.x - a.x)
  else (p.y - a.y) / (b.y - a.y)

/-- Insert-sort a list with comparator `lt` and deduplicate equal elements. -/
def insertSortedDedup {α : Type} [DecidableEq α] (lt : α → α → Bool) (x : α) :
    List α → List α
  | [] => [x]
  | y :: ys =>
    if x == y then y :: ys
    else if lt x y then x :: y :: ys
    else y :: insertSortedDedup lt x ys

def sortDedup {α : Type} [DecidableEq α] (lt : α → α → Bool) (xs : List α) : List α :=
  xs.foldl (fun acc x => insertSortedDedup lt x acc) []

/-- Chain consecutive vertices `[v0, v1, ..., vk]` into directed edges. -/
def chainPtsQ : List PtQ → List DirectedEdgeQ
  | [] => []
  | [_] => []
  | p :: q :: rest => { a := p, b := q } :: chainPtsQ (q :: rest)

/-- Split edge `e` at all interior points `p ∈ pts`, ordered along `e`. -/
def splitEdgeAtPtsQ (e : DirectedEdgeQ) (pts : List PtQ) : List DirectedEdgeQ :=
  if e.a == e.b then []
  else
    let inner := pts.filter fun p => ptStrictOnSegQ p e.a e.b
    let sorted := sortDedup (fun p1 p2 => decide (paramOnSegQ e.a e.b p1 < paramOnSegQ e.a e.b p2))
      inner
    chainPtsQ (e.a :: sorted ++ [e.b])

/-- Finite vertex + pairwise intersection point set of a directed edge arrangement. -/
def allArrangementPtsQ (es : List DirectedEdgeQ) : List PtQ :=
  let ends := es.flatMap fun e => [e.a, e.b]
  let crossPts := es.flatMap fun e1 =>
    es.filterMap fun e2 => segIntersectPtQ e1 e2
  ends ++ crossPts

/--
  Subdivide all non-degenerate edges in `es` at every endpoint and pairwise segment intersection,
  producing an elementary planar arrangement with zero interior crossings and zero partial overlaps.
-/
def subdivideArrangementQ (es : List DirectedEdgeQ) : List DirectedEdgeQ :=
  let pts := allArrangementPtsQ es
  es.flatMap fun e => splitEdgeAtPtsQ e pts

/-- Canonical sorted list of distinct undirected elementary segments in `es`. -/
def dedupCanonSegsQ (es : List DirectedEdgeQ) : List DirectedEdgeQ :=
  let nonDegen := es.filter fun e => e.a != e.b
  sortDedup edgeQLt (nonDegen.map canonSegQ)

/-- Exact X-coordinate of a non-horizontal segment `(a, b)` at scanline `y`. -/
def xAtYQ (a b : PtQ) (y : Rat) : Rat :=
  a.x + (y - a.y) * (b.x - a.x) / (b.y - a.y)

/-- Collect all distinct sorted scanline Y-levels: all vertex Ys and pairwise intersection Ys. -/
def scanYsQ (es : List DirectedEdgeQ) : List Rat :=
  let endYs := es.flatMap fun e => [e.a.y, e.b.y]
  let crossYs := es.flatMap fun e1 =>
    es.filterMap fun e2 => (segIntersectPtQ e1 e2).map (·.y)
  sortDedup (fun a b => decide (a < b)) (endYs ++ crossYs)

/-- Consecutive scanbeam slabs `[(y0, y1), (y1, y2), ...]` from sorted scanline Y-levels. -/
def scanSlabsQ : List Rat → List (Rat × Rat)
  | [] => []
  | [_] => []
  | y0 :: y1 :: rest => (y0, y1) :: scanSlabsQ (y1 :: rest)

/-- Left-to-right cumulative winding sweep across sorted crossing x-coordinates in one slab. -/
def slabSweepQ (fr : FillRule) (up dn : List DirectedEdgeQ) (yLo yHi yMid : Rat)
    (wPrev : Int) : List Rat → List DirectedEdgeQ
  | [] => []
  | xm :: rest =>
    let dwUp : Int := (up.countP fun e => decide (xAtYQ e.a e.b yMid = xm))
    let dwDn : Int := (dn.countP fun e => decide (xAtYQ e.a e.b yMid = xm))
    let wCurr := wPrev + dwUp - dwDn
    let inL := fillPred fr wPrev
    let inR := fillPred fr wCurr
    let emitted :=
      match (up ++ dn).find? fun e => decide (xAtYQ e.a e.b yMid = xm) with
      | none => []
      | some e =>
        let pLo : PtQ := ⟨xAtYQ e.a e.b yLo, yLo⟩
        let pHi : PtQ := ⟨xAtYQ e.a e.b yHi, yHi⟩
        if !inL && inR then [{ a := pLo, b := pHi }]
        else if inL && !inR then [{ a := pHi, b := pLo }]
        else []
    emitted ++ slabSweepQ fr up dn yLo yHi yMid wCurr rest

/-- Emit canonical bridge-free directed edges in scanbeam slab `(yLo, yHi)`. -/
def slabEmitQ (fr : FillRule) (es : List DirectedEdgeQ) (yLo yHi : Rat) : List DirectedEdgeQ :=
  let yMid := (yLo + yHi) / 2
  let up := es.filter fun e => decide (e.a.y ≤ yLo ∧ yHi ≤ e.b.y)
  let dn := es.filter fun e => decide (e.b.y ≤ yLo ∧ yHi ≤ e.a.y)
  let xs := sortDedup (fun a b => decide (a < b)) ((up ++ dn).map fun e => xAtYQ e.a e.b yMid)
  slabSweepQ fr up dn yLo yHi yMid 0 xs

/--
  Exact-`ℚ` scanbeam sweep-line `Union` on directed edges (faithful to Clipper2's Vatti sweep):
  collects exact scanline Y-levels (all vertex & intersection Ys), sweeps each slab left-to-right
  by exact `xAtYQ` at `yMid`, and emits upward `(pLo → pHi)` on `0 → 1` fill transitions and
  downward `(pHi → pLo)` on `1 → 0` transitions (eliminating interior edges & zero-width bridges).
-/
def unionEdgesExactQ (fr : FillRule) (es : List DirectedEdgeQ) : List DirectedEdgeQ :=
  let slabs := scanSlabsQ (scanYsQ es)
  sortDedup edgeQLt (slabs.flatMap fun (yLo, yHi) => slabEmitQ fr es yLo yHi)

/-- Exact-`ℚ` `Union` on `Array PathQ` returning canonical bridge-free directed boundary edges. -/
def unionExactQ (fr : FillRule) (subj : Array PathQ) : List DirectedEdgeQ :=
  unionEdgesExactQ fr (pathsQToEdges subj)

/-- Canonical normalization of a directed edge list (sorted, deduplicated). -/
def canonicalizeEdgesQ (es : List DirectedEdgeQ) : List DirectedEdgeQ :=
  sortDedup edgeQLt es

/-! ## 8. Computable `CheckSplitOwner` & Acyclic `OutRec` Owner Forest (`#1084`) -/

/-- Node in Clipper2's `OutRec` / `splits` ownership graph (`clipper.engine.cpp:4025-4128`). -/
structure SplitNode where
  hasPts     : Bool
  isDisposed : Bool
  owner      : Option Nat
  splits     : List Nat
  deriving Inhabited

/-- Resolve `GetRealOutRec` along `owner` chain up to `steps` hops (unfueled when acyclic). -/
def getRealNodeAux (nodes : Array SplitNode) : Nat → Nat → Option Nat
  | 0, _ => none
  | steps + 1, idx =>
    if h : idx < nodes.size then
      if nodes[idx].hasPts then some idx
      else match nodes[idx].owner with
        | none => none
        | some o => getRealNodeAux nodes steps o
    else none

/-- Unvisited node count measure for cycle-safe `CheckSplitOwner` termination. -/
def unvisitedCount (n : Nat) (visited : Array Bool) : Nat :=
  (List.range n).countP fun i => !(visited.getD i false)

/-- Explicit stack frame matching C++ `CheckSplitOwner`'s `Step::Next | Real | Contains`. -/
inductive SplitFrame where
  | scan (worklist : List Nat)
  | checkReal (s : Nat)
  | checkContains (realS : Nat)

/--
  Computable iterative `CheckSplitOwner` matching `clipper.engine.cpp:4025-4128`:
  includes `skipOwner` / `isDisposed` filtering (`lines 4089-4093`) and visited-set cycle guard.
-/
def checkSplitOwnerLoop (nodes : Array SplitNode) (target : Nat)
    (skipOwner : Option Nat) (contains : Nat → Nat → Bool) :
    Nat → List SplitFrame → Array Bool → Option Nat
  | 0, _, _ => none
  | fuel + 1, [], _ => none
  | fuel + 1, frame :: stack, vis =>
    match frame with
    | .scan [] => checkSplitOwnerLoop nodes target skipOwner contains fuel stack vis
    | .scan (s :: rest) =>
      if h : s < nodes.size then
        let node := nodes[s]
        let skipDisposed := node.isDisposed && skipOwner == some s
        if s == target || skipDisposed || vis.getD s false then
          checkSplitOwnerLoop nodes target skipOwner contains fuel (.scan rest :: stack) vis
        else
          let vis1 := if hvs : s < vis.size then vis.set s true hvs else vis
          let stack1 := .checkReal s :: .scan rest :: stack
          let stack2 :=
            if !node.hasPts && !node.splits.isEmpty then .scan node.splits :: stack1
            else stack1
          checkSplitOwnerLoop nodes target skipOwner contains fuel stack2 vis1
      else
        checkSplitOwnerLoop nodes target skipOwner contains fuel (.scan rest :: stack) vis
    | .checkReal s =>
      match getRealNodeAux nodes nodes.size s with
      | none => checkSplitOwnerLoop nodes target skipOwner contains fuel stack vis
      | some realS =>
        if hr : realS < nodes.size then
          let rNode := nodes[realS]
          let skipDisposed := rNode.isDisposed && skipOwner == some realS
          if realS == target || skipDisposed || (realS != s && vis.getD realS false) then
            checkSplitOwnerLoop nodes target skipOwner contains fuel stack vis
          else
            let vis1 := if hvr : realS < vis.size then vis.set realS true hvr else vis
            let stack1 := .checkContains realS :: stack
            let stack2 :=
              if !rNode.splits.isEmpty then .scan rNode.splits :: stack1 else stack1
            checkSplitOwnerLoop nodes target skipOwner contains fuel stack2 vis1
        else
          checkSplitOwnerLoop nodes target skipOwner contains fuel stack vis
    | .checkContains realS =>
      if contains target realS then some realS
      else checkSplitOwnerLoop nodes target skipOwner contains fuel stack vis

/-- Entry point for computable `CheckSplitOwner` with budget derived from `nodes` and `splits`. -/
def checkSplitOwnerComputable (nodes : Array SplitNode) (target : Nat)
    (skipOwner : Option Nat) (contains : Nat → Nat → Bool) (worklist : List Nat) : Option Nat :=
  let totalEdges := nodes.foldl (fun acc nd => acc + nd.splits.length) worklist.length
  let budget := 4 * (nodes.size + totalEdges + 1)
  checkSplitOwnerLoop nodes target skipOwner contains budget [.scan worklist]
    (Array.replicate nodes.size false)

/-- Check if `cand` is an ancestor of `cur` along `owner` links (bounded by `steps`). -/
def isOwnerAncestor (nodes : Array SplitNode) (cand : Nat) : Nat → Nat → Bool
  | 0, _ => false
  | steps + 1, cur =>
    if cur == cand then true
    else if h : cur < nodes.size then
      match nodes[cur].owner with
      | none => false
      | some o => isOwnerAncestor nodes cand steps o
    else false

/-- Cycle-safe `SetOwner` (`clipper.engine.cpp:429-453`): sets `child.owner` if acyclic. -/
def setOwnerSafe (nodes : Array SplitNode) (child parent : Nat) : Array SplitNode :=
  if hc : child < nodes.size then
    if child == parent || isOwnerAncestor nodes child nodes.size parent then nodes
    else nodes.set child { nodes[child] with owner := some parent } hc
  else nodes

/-! ## 9. PolyClipping `#24`, `#25`, and `#27` Faithful Models -/

/--
  PolyClipping `#24`: bounding-box separation test for a closed ring against `[l, r] × [t, b]`.
-/
def ringBBoxDisjoint (ring : List Point64) (l r t b : Int) : Bool :=
  ring.all (fun p => decide (p.x < l)) ||
  ring.all (fun p => decide (p.x > r)) ||
  ring.all (fun p => decide (p.y < t)) ||
  ring.all (fun p => decide (p.y > b))

/-- Exact integer-scaled leftward-ray winding of edge `(a, b)` at half-unit point `q2 / 2`. -/
def edgeWind2 (a b q2 : Point64) : Int :=
  let side := (b.x - a.x) * (q2.y - 2 * a.y) - (b.y - a.y) * (q2.x - 2 * a.x)
  if 2 * a.y ≤ q2.y then
    if 2 * b.y > q2.y ∧ side < 0 then 1 else 0
  else
    if 2 * b.y ≤ q2.y ∧ side > 0 then -1 else 0

/-- Exact rational winding number of closed ring `ring` around `q2 / 2`. -/
def ringWind2 (ring : List Point64) (q2 : Point64) : Int :=
  let n := ring.length
  if n == 0 then 0
  else
    (List.range n).foldl (fun acc i =>
      acc + edgeWind2 ring[i]! ring[(i + 1) % n]! q2) 0

/--
  Faithful partial rightward-ray `AddEdgeWinding` (`clipper.engine.cpp:1993-2009`) at `q2 / 2`:
  returns `none` if `q2 / 2` hits the edge (boundary hit), `some dw` otherwise.
-/
def addEdgeWindingRightRay (a b q2 : Point64) : Option Int :=
  let side := (b.x - a.x) * (q2.y - 2 * a.y) - (b.y - a.y) * (q2.x - 2 * a.x)
  if (2 * a.y ≤ q2.y) == (2 * b.y ≤ q2.y) then
    if 2 * a.y == q2.y && 2 * b.y == q2.y &&
       ((2 * a.x ≤ q2.x && q2.x ≤ 2 * b.x) || (2 * b.x ≤ q2.x && q2.x ≤ 2 * a.x)) then
      none
    else if (2 * a.y == q2.y && 2 * a.x == q2.x) || (2 * b.y == q2.y && 2 * b.x == q2.x) then
      none
    else some 0
  else if side == 0 then none
  else if (b.y > a.y) == (side > 0) then some (triSign side)
  else some 0

/-- Partial rightward-ray winding sum over closed ring `ring` at `q2 / 2`. -/
def ringWindRightRay (ring : List Point64) (q2 : Point64) : Option Int :=
  let n := ring.length
  if n == 0 then some 0
  else
    (List.range n).foldl (fun acc i =>
      match acc, addEdgeWindingRightRay ring[i]! ring[(i + 1) % n]! q2 with
      | some w, some dw => some (w + dw)
      | _, _ => none) (some 0)

/-- Half-unit rounded centroid `q2` from `IsTwistARegion` (`clipper.engine.cpp:2311-2312`). -/
def triHalfCentroid2 (c0 c1 c2 : Point64) : Point64 :=
  { x := 2 * c0.x + roundRat ((2 * (c1.x - c0.x + c2.x - c0.x) : Int) / (3 : Rat))
    y := 2 * c0.y + roundRat ((2 * (c1.y - c0.y + c2.y - c0.y) : Int) / (3 : Rat))
    z := 0 }

/-- PolyClipping `#25`: vertex ring payload + local-minima entry. -/
structure MinimaEntry where
  cycleId  : Nat
  offset   : Nat
  polytype : PathType
  isOpen   : Bool
  vertices : Array Point64 := #[]

def cantorPair (a b : Nat) : Nat :=
  (a + b) * (a + b + 1) / 2 + b

def clonedCycleId (nextFreshId cycleId occ : Nat) : Nat :=
  if occ == 0 then cycleId else nextFreshId + cantorPair cycleId occ

def countMinimaKey (seen : List MinimaEntry) (cycleId offset : Nat) : Nat :=
  seen.countP fun e => e.cycleId == cycleId && e.offset == offset

def dedupMinimaAux (nextFreshId : Nat) (seen : List MinimaEntry) :
    List MinimaEntry → List MinimaEntry
  | [] => []
  | m :: rest =>
    let occ := countMinimaKey seen m.cycleId m.offset
    let cid' := clonedCycleId nextFreshId m.cycleId occ
    { m with cycleId := cid' } :: dedupMinimaAux nextFreshId (m :: seen) rest

/-- Auto-fresh ID computation (`1 + max cycleId`) discharging `hfresh` unconditionally. -/
def autoNextFreshId (ms : List MinimaEntry) : Nat :=
  1 + ms.foldl (fun acc m => max acc m.cycleId) 0

/-- Assumption-free PolyClipping `#25` duplicate-attach cycle cloning. -/
def dedupMinimaAuto (ms : List MinimaEntry) : List MinimaEntry :=
  dedupMinimaAux (autoNextFreshId ms) [] ms

/-- PolyClipping `#27`: Euclidean `div3Floor` reference (`s0 + s1 + s2 = 3 * q + r, 0 ≤ r < 3`). -/
def div3Floor (s0 s1 s2 : Int) : Int × Int :=
  let q0 := s0 / 3
  let r0 := s0 % 3
  let q1 := s1 / 3
  let r1 := s1 % 3
  let q2 := s2 / 3
  let r2 := s2 % 3
  let rsum := r0 + r1 + r2
  (q0 + q1 + q2 + rsum / 3, rsum % 3)

/-- Single normalization step for C++ truncated `div3_floor` (`clipper.engine.cpp:2175-2176`). -/
def normDiv3Step (q r : Int) : Int × Int :=
  if r < 0 then (q - 1, r + 3)
  else if r ≥ 3 then (q + 1, r - 3)
  else (q, r)

/--
  Faithful C++ truncated-toward-zero `div3_floor` (`clipper.engine.cpp:2171-2179`) using
  `Int.tdiv` / `Int.tmod` + `rsum` normalization (`rsum ∈ [-6, 6]` settles in ≤ 2 steps).
-/
def div3FloorTdiv64 (s0 s1 s2 : Int) : Int × Int :=
  let qsum := s0.tdiv 3 + s1.tdiv 3 + s2.tdiv 3
  let rsum := s0.tmod 3 + s1.tmod 3 + s2.tmod 3
  let (q1, r1) := normDiv3Step qsum rsum
  normDiv3Step q1 r1

/-- Two's-complement 128-bit addition matching `add128` (`clipper.engine.cpp:2194-2198`). -/
def addInt128Parts (lhs rhs : Int128Parts) : Int128Parts :=
  let lo := lhs.lo + rhs.lo
  let carry : Int64 := if lo < lhs.lo then 1 else 0
  { hi := lhs.hi + rhs.hi + carry, lo := lo }

/-- Two's-complement 128-bit negation matching `neg128` (`clipper.engine.cpp:2199-2203`). -/
def negInt128Parts (v : Int128Parts) : Int128Parts :=
  let lo := (0 : UInt64) - v.lo
  let borrow : Int64 := if v.lo == 0 then 0 else 1
  { hi := (0 : Int64) - v.hi - borrow, lo := lo }

/--
  Faithful 128-bit portable `sign_cross_c3` (`clipper.engine.cpp:2185-2212`) for `#27`:
  evaluates `3 * (dx * py - dy * px) + dx * ry - dy * rx` in signed 128-bit `Int128Parts`.
-/
def signCrossCentroid3_128 (pa pb c0 c1 c2 : Point64) : Int :=
  let (qx, rx) := div3FloorTdiv64 c0.x c1.x c2.x
  let (qy, ry) := div3FloorTdiv64 c0.y c1.y c2.y
  let dx : Int64 := Int64.ofInt (pb.x - pa.x)
  let dy : Int64 := Int64.ofInt (pb.y - pa.y)
  let px : Int64 := Int64.ofInt (qx - pa.x)
  let py : Int64 := Int64.ofInt (qy - pa.y)
  let t1 := multiplyInt64Portable dx py
  let t2 := negInt128Parts (multiplyInt64Portable dy px)
  let cr := addInt128Parts t1 t2
  let acc0 := addInt128Parts (addInt128Parts cr cr) cr
  let acc1 := addInt128Parts acc0 (multiplyInt64Portable dx (Int64.ofInt ry))
  let acc2 := addInt128Parts acc1 (negInt128Parts (multiplyInt64Portable dy (Int64.ofInt rx)))
  if acc2.hi > 0 then 1
  else if acc2.hi < 0 then -1
  else if acc2.lo > 0 then 1
  else 0

/-- Exact tripled cross product of edge `(a, b)` against the centroid of `(c0, c1, c2)`. -/
def crossCentroid3 (a b c0 c1 c2 : Point64) : Int :=
  (b.x - a.x) * (c0.y + c1.y + c2.y - 3 * a.y) -
  (b.y - a.y) * (c0.x + c1.x + c2.x - 3 * a.x)

/-- Faithful model of `crosses_interior` (`clipper.engine.cpp:2237-2251`) for `#27`. -/
def crossesInteriorTri (c0 c1 c2 pa pb : Point64) : Bool :=
  if pa.eq2D pb then false
  else
    let triOrient := crossProductSign64 c0 c1 c2
    let sa0 := crossProductSign64 c0 c1 pa
    let sb0 := crossProductSign64 c0 c1 pb
    let sa1 := crossProductSign64 c1 c2 pa
    let sb1 := crossProductSign64 c1 c2 pb
    let sa2 := crossProductSign64 c2 c0 pa
    let sb2 := crossProductSign64 c2 c0 pb
    if (sa0 != triOrient && sb0 != triOrient) ||
       (sa1 != triOrient && sb1 != triOrient) ||
       (sa2 != triOrient && sb2 != triOrient) then false
    else
      let s0 := crossProductSign64 pa pb c0
      let s1 := crossProductSign64 pa pb c1
      let s2 := crossProductSign64 pa pb c2
      let hasBelow := (s0 < 0) || (s1 < 0) || (s2 < 0)
      let hasAbove := (s0 > 0) || (s1 > 0) || (s2 > 0)
      hasBelow && hasAbove

/-! ## 10. Exact-X `DoHorizontal`, `InsertLocalMinima`, Finger Guard, & `HasVertexPinch` -/

/--
  Faithful model of `CmpExactXInt` (`clipper.engine.cpp:1509-1518`, commit `8214b3f`):
  exact comparison of rational `exactX e y` against integer `xRef` for any active edge `e`,
  returning `-1` if `< xRef`, `0` if `= xRef`, `+1` if `> xRef`.
-/
def cmpExactXInt (e : ActiveEdge) (y xRef : Int) : Int :=
  if e.isHorizontal then
    if e.currX < xRef then -1 else if e.currX > xRef then 1 else 0
  else if y == e.bot.y then
    if e.bot.x < xRef then -1 else if e.bot.x > xRef then 1 else 0
  else if y == e.top.y then
    if e.top.x < xRef then -1 else if e.top.x > xRef then 1 else 0
  else
    -(crossProductSign64 e.bot e.top { x := xRef, y := y, z := 0 })

/-- Fixed-width `Int64` version of `CmpExactXInt` using 128-bit `crossProductSignI64`. -/
def cmpExactXIntI64 (eBot eTop : PointI64) (currX y xRef : Int64) : Int :=
  if eTop.y == eBot.y then
    if currX < xRef then -1 else if currX > xRef then 1 else 0
  else if y == eBot.y then
    if eBot.x < xRef then -1 else if eBot.x > xRef then 1 else 0
  else if y == eTop.y then
    if eTop.x < xRef then -1 else if eTop.x > xRef then 1 else 0
  else
    -(crossProductSignI64 eBot eTop { x := xRef, y := y, z := 0 })

/--
  Faithful fixed-width `Int64` model of `ExactRoundedX` (`clipper.engine.cpp:1521-1528`,
  commit `8214b3f`): exact nearest-even rounded integer X of active edge `(eBot, eTop)`
  at scanline `y` via 128-by-64 `roundDivExact128By64` (`≤ 1/2` error across `±MAX_COORD`).
-/
def exactRoundedXI64 (eBot eTop : PointI64) (y : Int64) : Int64 :=
  if eTop.y == eBot.y || y == eBot.y then eBot.x
  else if y == eTop.y then eTop.x
  else
    eBot.x + roundDivExact128By64 eBot.x (eTop.x - eBot.x) (y - eBot.y) (eTop.y - eBot.y)

/--
  Faithful model of the non-horizontal bound swap predicate in `InsertLocalMinimaIntoAEL`
  (`clipper.engine.cpp:1696`, commit `8214b3f`): exact `CrossProductSign > 0` on
  `(leftTop, bot, rightTop)`, replacing the lossy `double` `left_bound->dx < right_bound->dx`.
-/
def insertLocalMinimaShouldSwap (leftTop bot rightTop : Point64) : Bool :=
  decide (crossProductSign64 leftTop bot rightTop > 0)

/-- Fixed-width `Int64` version of `insertLocalMinimaShouldSwap` via `crossProductSignI64`. -/
def insertLocalMinimaShouldSwapI64 (leftTop bot rightTop : PointI64) : Bool :=
  decide (crossProductSignI64 leftTop bot rightTop > 0)

/--
  Faithful model of the exact-X end-of-segment break predicate in `ClipperBase::DoHorizontal`
  (`clipper.engine.cpp:4065-4068`, commit `8214b3f`): breaks iff `e` is strictly beyond
  `horzRight` (for `isL2R = true`) or strictly before `horzLeft` (for `isL2R = false`).
-/
def doHorizontalBreakExact (e : ActiveEdge) (horzY horzLeft horzRight : Int)
    (isL2R : Bool) : Bool :=
  let cmpEnd := if isL2R then cmpExactXInt e horzY horzRight else cmpExactXInt e horzY horzLeft
  if isL2R then decide (cmpEnd > 0) else decide (cmpEnd < 0)

/--
  Faithful model of the exact-X endpoint tie-break (`cmp_end == 0`) in `DoHorizontal`
  (`clipper.engine.cpp:4070-4092`, commit `8214b3f`): compares `exactX e nextPt.y` against
  `nextPt.x` via `cmpExactXInt` (exact even for `nextPt.y < e.top.y` lookahead).
-/
def doHorizontalTieBreakExact (e : ActiveEdge) (nextPt : Point64)
    (isL2R isOpenDiffCold : Bool) : Bool :=
  let cmpNext := cmpExactXInt e nextPt.y nextPt.x
  if isL2R then
    if isOpenDiffCold then decide (cmpNext > 0) else decide (cmpNext ≥ 0)
  else
    if isOpenDiffCold then decide (cmpNext < 0) else decide (cmpNext ≤ 0)

/--
  Faithful fixed-width `Int64` crossing point computed by `ClipperBase::DoHorizontal`
  (`clipper.engine.cpp:4095-4097`, commit `8214b3f`).
-/
def doHorizontalCrossPtI64 (eBot eTop : PointI64) (horzY : Int64) : PointI64 :=
  { x := exactRoundedXI64 eBot eTop horzY, y := horzY, z := 0 }

/--
  Faithful model of the exact `InsertLeftEdge` finger guard (`clipper.engine.cpp:1605-1607`,
  commit `8214b3f`): checks `IsValidAelOrder(*finger, e)` and `IsValidAelOrder(*finger->prev, e)`
  instead of lossy `curr_x < e.curr_x`.
-/
def insertLeftFingerGuard (pre : List ActiveFull) (finger newcomer : ActiveFull) : Bool :=
  isValidAelOrderExact finger newcomer &&
  match pre.getLast? with
  | none => true
  | some prev => isValidAelOrderExact prev newcomer

/--
  Finger-accelerated `InsertLeftEdge` insertion split on `pre ++ finger :: post`:
  resumes scanning after `finger` iff `insertLeftFingerGuard` holds, else scans from head.
-/
def splitInsertPosWithFinger (pre : List ActiveFull) (finger : ActiveFull)
    (post : List ActiveFull) (newcomer : ActiveFull) : List ActiveFull × List ActiveFull :=
  if insertLeftFingerGuard pre finger newcomer then
    let (postL, postR) := splitInsertPos post newcomer
    (pre ++ finger :: postL, postR)
  else
    splitInsertPos (pre ++ finger :: post) newcomer

/-- Lexicographic order on 2D integer pairs matching `std::pair<int64_t, int64_t>::operator<`. -/
def pt2DLt (a b : Int × Int) : Bool :=
  decide (a.1 < b.1 ∨ (a.1 = b.1 ∧ a.2 < b.2))

/-- Insert a 2D point into a lexicographically sorted list. -/
def insertPt2D (x : Int × Int) : List (Int × Int) → List (Int × Int)
  | [] => [x]
  | y :: ys => if pt2DLt x y then x :: y :: ys else y :: insertPt2D x ys

/-- Lexicographic sort of 2D points (faithful to `std::sort` on `pair<int64_t, int64_t>`). -/
def sortPt2D : List (Int × Int) → List (Int × Int)
  | [] => []
  | x :: xs => insertPt2D x (sortPt2D xs)

/-- Adjacent duplicate scan matching `HasVertexPinch` (`clipper.engine.h:838-839`). -/
def hasAdjDupPt2D : List (Int × Int) → Bool
  | [] => false
  | [_] => false
  | a :: b :: rest => (a == b) || hasAdjDupPt2D (b :: rest)

/-- Flatten all 2D `(x, y)` vertex coordinates across all contours. -/
def flattenPts2D (paths : List (List Point64)) : List (Int × Int) :=
  paths.flatMap (fun p => p.map (fun pt => (pt.x, pt.y)))

/--
  Faithful model of `Clipper64::HasVertexPinch` (`clipper.engine.h:827-841`, commit `313a6ad`):
  flattens all 2D vertices across all closed contours, returns `false` if `total < 4`,
  otherwise sorts lexicographically and reports whether any two adjacent entries coincide.
-/
def hasVertexPinch (paths : List (List Point64)) : Bool :=
  let pts := flattenPts2D paths
  if pts.length < 4 then false
  else hasAdjDupPt2D (sortPt2D pts)

end

end LeanQbe.T.Examples.Clipper2.Ref
