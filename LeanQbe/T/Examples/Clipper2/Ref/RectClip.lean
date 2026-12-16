/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Clipper2.Ref.Core
public import LeanQbe.T.Examples.Clipper2.Ref.CoreArith


/-!
  LeanQbe.T.Examples.Clipper2.Ref.RectClip: Faithful Lean 4 reference model of
  `CPP/Clipper2Lib/src/clipper.rectclip.cpp` (including exact 128/64-bit
  `RoundDivExact128By64` axis-aligned intersection, `GetIntersection`,
  `RectClipLines64::ExecuteInternal`, and IEEE-754 `double` comparison models).
  Strictly `[P-Ref]`-clean (`0` theorems/lemmas, `0` C0/Spec/Proof imports).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Clipper2.Ref

@[expose] public section

inductive RectLocation where
  | left | top | right | bottom | inside
  deriving DecidableEq

/-- Faithful translation of `GetLocation` (`clipper.rectclip.cpp` lines 39-68). -/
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

/-- Exact rational crossing parameter `t` along `p1 → p2` meeting infinite line `(p3, p4)`. -/
def crossingParamQ (p1 p2 p3 p4 : Point64) : Rat :=
  let dx1 := p2.x - p1.x
  let dy1 := p2.y - p1.y
  let dx2 := p4.x - p3.x
  let dy2 := p4.y - p3.y
  let det := dy1 * dx2 - dy2 * dx1
  if det == 0 then 0
  else
    let num := (p1.x - p3.x) * dy2 - (p1.y - p3.y) * dx2
    (num : Rat) / (det : Rat)

/-- Exact rational intersection point `p1 + t * (p2 - p1)` of lines `(p1, p2)` and `(p3, p4)`. -/
def exactCrossingQ (p1 p2 p3 p4 : Point64) : Rat × Rat :=
  let t := crossingParamQ p1 p2 p3 p4
  ((p1.x : Rat) + t * ((p2.x - p1.x : Int) : Rat),
   (p1.y : Rat) + t * ((p2.y - p1.y : Int) : Rat))

/--
  Legacy Fix R1 translation of `GetSegmentIntersection` (calling `getLineIntersectPt64` with
  axis-aligned pinning and clamping). Retained for backward compatibility; see
  `getSegmentIntersectionExact` and `getSegmentIntersectionI64_128` for commit `096fe98`.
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

/-- Faithful translation of `GetIntersection` (`clipper.rectclip.cpp` lines 150-236). -/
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

/-! ## Exact `Int`/`Rat` Model of Commit `096fe98` `GetSegmentIntersection` & `RectClipLines64` -/

/--
  Exact `Int`/`Rat` model of updated C++ `GetSegmentIntersection` (`clipper.rectclip.cpp:75-148`,
  commit `096fe98`): canonicalizes `(p1, p2)` and uses exact round-to-nearest-even (`roundEvenRat`)
  on axis-aligned `[p3, p4]`, matching `detail::RoundDivExact128By64` bit-for-bit across
  `±MAX_COORD`.
-/
def getSegmentIntersectionExact (p1 p2 p3 p4 : Point64) : Option Point64 :=
  let res1 := crossProductSign64 p1 p3 p4
  let res2 := crossProductSign64 p2 p3 p4
  if res1 == 0 then
    if res2 == 0 then none
    else if p1.eq2D p3 || p1.eq2D p4 then some p1
    else if p3.y == p4.y then
      if decide (p1.x > p3.x) == decide (p1.x < p4.x) then some p1 else none
    else
      if decide (p1.y > p3.y) == decide (p1.y < p4.y) then some p1 else none
  else if res2 == 0 then
    if p2.eq2D p3 || p2.eq2D p4 then some p2
    else if p3.y == p4.y then
      if decide (p2.x > p3.x) == decide (p2.x < p4.x) then some p2 else none
    else
      if decide (p2.y > p3.y) == decide (p2.y < p4.y) then some p2 else none
  else if decide (res1 > 0) == decide (res2 > 0) then none
  else
    let res3 := crossProductSign64 p3 p1 p2
    let res4 := crossProductSign64 p4 p1 p2
    if res3 == 0 then
      if p3.eq2D p1 || p3.eq2D p2 then some p3
      else if p1.y == p2.y then
        if decide (p3.x > p1.x) == decide (p3.x < p2.x) then some p3 else none
      else
        if decide (p3.y > p1.y) == decide (p3.y < p2.y) then some p3 else none
    else if res4 == 0 then
      if p4.eq2D p1 || p4.eq2D p2 then some p4
      else if p1.y == p2.y then
        if decide (p4.x > p1.x) == decide (p4.x < p2.x) then some p4 else none
      else
        if decide (p4.y > p1.y) == decide (p4.y < p2.y) then some p4 else none
    else if decide (res3 > 0) == decide (res4 > 0) then none
    else if p3.x == p4.x then
      if p1.x == p2.x then none
      else
        let (a, b) := canonicalizeSeg p1 p2
        let yExact : Rat :=
          (a.y : Rat) + (((p3.x - a.x) * (b.y - a.y) : Int) : Rat) / ((b.x - a.x : Int) : Rat)
        let iy := clampInt (roundEvenRat yExact) (min p3.y p4.y) (max p3.y p4.y)
        some { x := p3.x, y := iy, z := 0 }
    else if p3.y == p4.y then
      if p1.y == p2.y then none
      else
        let (a, b) := canonicalizeSeg p1 p2
        let xExact : Rat :=
          (a.x : Rat) + (((p3.y - a.y) * (b.x - a.x) : Int) : Rat) / ((b.y - a.y : Int) : Rat)
        let ix := clampInt (roundEvenRat xExact) (min p3.x p4.x) (max p3.x p4.x)
        some { x := ix, y := p3.y, z := 0 }
    else
      getLineIntersectPtExact p1 p2 p3 p4

/-- Exact `GetIntersection` (`clipper.rectclip.cpp:150-236`) using `getSegmentIntersectionExact`. -/
def getRectIntersectionExact (rec : Rect64) (p p2 : Point64) (loc : RectLocation) :
    Option (RectLocation × Point64) :=
  let r0 : Point64 := ⟨rec.left, rec.top, 0⟩
  let r1 : Point64 := ⟨rec.right, rec.top, 0⟩
  let r2 : Point64 := ⟨rec.right, rec.bottom, 0⟩
  let r3 : Point64 := ⟨rec.left, rec.bottom, 0⟩
  match loc with
  | .left =>
    match getSegmentIntersectionExact p p2 r0 r3 with
    | some ip => some (.left, ip)
    | none =>
      if p.y < r0.y then
        match getSegmentIntersectionExact p p2 r0 r1 with
        | some ip => some (.top, ip)
        | none =>
          match getSegmentIntersectionExact p p2 r2 r3 with
          | some ip => some (.bottom, ip)
          | none => none
      else
        match getSegmentIntersectionExact p p2 r2 r3 with
        | some ip => some (.bottom, ip)
        | none => none
  | .top =>
    match getSegmentIntersectionExact p p2 r0 r1 with
    | some ip => some (.top, ip)
    | none =>
      if p.x < r0.x then
        match getSegmentIntersectionExact p p2 r0 r3 with
        | some ip => some (.left, ip)
        | none =>
          match getSegmentIntersectionExact p p2 r1 r2 with
          | some ip => some (.right, ip)
          | none => none
      else
        match getSegmentIntersectionExact p p2 r1 r2 with
        | some ip => some (.right, ip)
        | none => none
  | .right =>
    match getSegmentIntersectionExact p p2 r1 r2 with
    | some ip => some (.right, ip)
    | none =>
      if p.y < r1.y then
        match getSegmentIntersectionExact p p2 r0 r1 with
        | some ip => some (.top, ip)
        | none =>
          match getSegmentIntersectionExact p p2 r2 r3 with
          | some ip => some (.bottom, ip)
          | none => none
      else
        match getSegmentIntersectionExact p p2 r2 r3 with
        | some ip => some (.bottom, ip)
        | none => none
  | .bottom =>
    match getSegmentIntersectionExact p p2 r2 r3 with
    | some ip => some (.bottom, ip)
    | none =>
      if p.x < r3.x then
        match getSegmentIntersectionExact p p2 r0 r3 with
        | some ip => some (.left, ip)
        | none =>
          match getSegmentIntersectionExact p p2 r1 r2 with
          | some ip => some (.right, ip)
          | none => none
      else
        match getSegmentIntersectionExact p p2 r1 r2 with
        | some ip => some (.right, ip)
        | none => none
  | .inside =>
    match getSegmentIntersectionExact p p2 r0 r3 with
    | some ip => some (.left, ip)
    | none =>
      match getSegmentIntersectionExact p p2 r0 r1 with
      | some ip => some (.top, ip)
      | none =>
        match getSegmentIntersectionExact p p2 r1 r2 with
        | some ip => some (.right, ip)
        | none =>
          match getSegmentIntersectionExact p p2 r2 r3 with
          | some ip => some (.bottom, ip)
          | none => none

/-- Model of `RectClip64::Add(pt, start_new)` (`clipper.rectclip.cpp:349-379`). -/
def addClipPt (results : List Path64) (pt : Point64) (startNew : Bool) : List Path64 :=
  if startNew then #[pt] :: results
  else
    match results with
    | [] => [#[pt]]
    | cur :: rest =>
      if h : cur.size > 0 then
        if cur[cur.size - 1].eq2D pt then cur :: rest
        else cur.push pt :: rest
      else #[pt] :: rest

/-- Structural-recursion loop for `advanceOutsideScan`. -/
def advanceOutsideScanLoop (rec : Rect64) (path : Path64) (loc : RectLocation) :
    Nat → Nat → Nat
  | 0, i => i
  | rem + 1, i =>
    if h : i < path.size then
      let pt := path[i]
      let stay := match loc with
        | .left   => decide (pt.x ≤ rec.left)
        | .top    => decide (pt.y ≤ rec.top)
        | .right  => decide (pt.x ≥ rec.right)
        | .bottom => decide (pt.y ≥ rec.bottom)
        | .inside => false
      if stay then advanceOutsideScanLoop rec path loc rem (i + 1) else i
    else i

/-- Advance index while `path[i]` stays on the outside halfplane of `loc`. -/
def advanceOutsideScan (rec : Rect64) (path : Path64) (loc : RectLocation) (i : Nat) : Nat :=
  advanceOutsideScanLoop rec path loc (path.size - i) i

/-- Structural-recursion loop for `advanceInsideScan`. -/
def advanceInsideScanLoop (rec : Rect64) (path : Path64) :
    Nat → Nat → List Path64 → (RectLocation × Nat × List Path64)
  | 0, i, results => (.inside, i, results)
  | rem + 1, i, results =>
    if h : i < path.size then
      let pt := path[i]
      if pt.x < rec.left then (.left, i, results)
      else if pt.x > rec.right then (.right, i, results)
      else if pt.y > rec.bottom then (.bottom, i, results)
      else if pt.y < rec.top then (.top, i, results)
      else advanceInsideScanLoop rec path rem (i + 1) (addClipPt results pt false)
    else (.inside, i, results)

/-- Advance while `path[i]` stays inside/on `rec`, recording vertices (`GetNextLocation` inside). -/
def advanceInsideScan (rec : Rect64) (path : Path64) (i : Nat) (results : List Path64) :
    (RectLocation × Nat × List Path64) :=
  advanceInsideScanLoop rec path (path.size - i) i results

/-- Faithful translation of `RectClip64::GetNextLocation` (`clipper.rectclip.cpp:403-456`). -/
def getNextLocationScan (rec : Rect64) (path : Path64) (loc : RectLocation) (i : Nat)
    (results : List Path64) : (RectLocation × Nat × List Path64) :=
  match loc with
  | .inside => advanceInsideScan rec path i results
  | .left =>
    let i' := advanceOutsideScan rec path .left i
    if h : i' < path.size then
      let pt := path[i']
      let loc' :=
        if pt.x ≥ rec.right then .right
        else if pt.y ≤ rec.top then .top
        else if pt.y ≥ rec.bottom then .bottom
        else .inside
      (loc', i', results)
    else (.left, i', results)
  | .top =>
    let i' := advanceOutsideScan rec path .top i
    if h : i' < path.size then
      let pt := path[i']
      let loc' :=
        if pt.y ≥ rec.bottom then .bottom
        else if pt.x ≤ rec.left then .left
        else if pt.x ≥ rec.right then .right
        else .inside
      (loc', i', results)
    else (.top, i', results)
  | .right =>
    let i' := advanceOutsideScan rec path .right i
    if h : i' < path.size then
      let pt := path[i']
      let loc' :=
        if pt.x ≤ rec.left then .left
        else if pt.y ≤ rec.top then .top
        else if pt.y ≥ rec.bottom then .bottom
        else .inside
      (loc', i', results)
    else (.right, i', results)
  | .bottom =>
    let i' := advanceOutsideScan rec path .bottom i
    if h : i' < path.size then
      let pt := path[i']
      let loc' :=
        if pt.y ≤ rec.top then .top
        else if pt.x ≤ rec.left then .left
        else if pt.x ≥ rec.right then .right
        else .inside
      (loc', i', results)
    else (.bottom, i', results)

/-- Structural-recursion loop for `findFirstOffBoundary`. -/
def findFirstOffBoundaryLoop (rec : Rect64) (path : Path64) :
    Nat → Nat → RectLocation → (Nat × RectLocation)
  | 0, i, prev => (i, prev)
  | rem + 1, i, prev =>
    if h : i < path.size then
      let (notOn, loc') := getLocation rec path[i]
      if !notOn then findFirstOffBoundaryLoop rec path rem (i + 1) loc'
      else (i, loc')
    else (i, prev)

/-- Find first vertex index `≥ i` strictly off the boundary of `rec` (`lines 988-996`). -/
def findFirstOffBoundary (rec : Rect64) (path : Path64) (i : Nat) (prev : RectLocation) :
    (Nat × RectLocation) :=
  findFirstOffBoundaryLoop rec path (path.size - i) i prev

/-- Main loop of `RectClipLines64::ExecuteInternal` (`clipper.rectclip.cpp:1001-1040`). -/
def rectClipLinesLoop (rec : Rect64) (path : Path64) :
    Nat → RectLocation → Nat → List Path64 → List Path64
  | 0, _, _, results => results
  | fuel + 1, loc, i, results =>
    if i ≥ path.size then results
    else
      let prev := loc
      let (loc', i', results') := getNextLocationScan rec path loc i results
      if h : i' < path.size then
        let prevPt := path[i' - 1]!
        let currPt := path[i']
        match getRectIntersectionExact rec currPt prevPt loc' with
        | none => rectClipLinesLoop rec path fuel loc' (i' + 1) results'
        | some (_, ip) =>
          if loc' == .inside then
            rectClipLinesLoop rec path fuel loc' i' (addClipPt results' ip true)
          else if prev != .inside then
            match getRectIntersectionExact rec prevPt currPt prev with
            | some (_, ip2) =>
              let r1 := addClipPt results' ip2 true
              let r2 := addClipPt r1 ip false
              rectClipLinesLoop rec path fuel loc' i' r2
            | none => rectClipLinesLoop rec path fuel loc' (i' + 1) results'
          else
            rectClipLinesLoop rec path fuel loc' i' (addClipPt results' ip false)
      else results'

/--
  End-to-end model of `RectClipLines64::ExecuteInternal` + `RectClipLines64::GetPath`
  (`clipper.rectclip.cpp:974-1057`) on a single open polyline `line`.
-/
def rectClipLines64Exact (rec : Rect64) (line : Path64) : List Path64 :=
  if rec.left ≥ rec.right || rec.top ≥ rec.bottom || line.size < 2 then []
  else
    let (notOn0, loc0) := getLocation rec line[0]!
    let rawResults : List Path64 :=
      if !notOn0 then
        let (k, prevLoc) := findFirstOffBoundary rec line 1 .inside
        if k ≥ line.size then
          line.foldl (fun acc pt => addClipPt acc pt false) []
        else
          let initLoc := if prevLoc == .inside then .inside else loc0
          let initRes := if initLoc == .inside then addClipPt [] line[0]! false else []
          rectClipLinesLoop rec line (2 * line.size + 2) initLoc 1 initRes
      else
        let initRes := if loc0 == .inside then addClipPt [] line[0]! false else []
        rectClipLinesLoop rec line (2 * line.size + 2) loc0 1 initRes
    (rawResults.reverse).filter (fun seg => decide (seg.size ≥ 2))

/-! ## Track B: Fixed-Width `Int64` (128/64-bit) & IEEE-754 `Float64` Axis Intersection Models -/

/-- 2D coordinate equality on fixed-width `PointI64` (ignoring `z`). -/
def pointI64Eq2D (a b : PointI64) : Bool :=
  a.x == b.x && a.y == b.y

/-- Clamp a fixed-width `Int64` value `v` to `[lo, hi]`. -/
def clampI64 (v lo hi : Int64) : Int64 :=
  if v < lo then lo else if v > hi then hi else v

/--
  Fixed-width `Int64` translation of commit `096fe98` `GetSegmentIntersection`
  (`clipper.rectclip.cpp:75-148`) using exact 128-bit `crossProductSignI64` and exact
  128/64-bit `roundDivExact128By64` for axis-aligned rectangle edges.
-/
def getSegmentIntersectionI64_128 (p1 p2 p3 p4 : PointI64) : Option PointI64 :=
  let res1 := crossProductSignI64 p1 p3 p4
  let res2 := crossProductSignI64 p2 p3 p4
  if res1 == 0 then
    if res2 == 0 then none
    else if pointI64Eq2D p1 p3 || pointI64Eq2D p1 p4 then some p1
    else if p3.y == p4.y then
      if decide (p1.x > p3.x) == decide (p1.x < p4.x) then some p1 else none
    else
      if decide (p1.y > p3.y) == decide (p1.y < p4.y) then some p1 else none
  else if res2 == 0 then
    if pointI64Eq2D p2 p3 || pointI64Eq2D p2 p4 then some p2
    else if p3.y == p4.y then
      if decide (p2.x > p3.x) == decide (p2.x < p4.x) then some p2 else none
    else
      if decide (p2.y > p3.y) == decide (p2.y < p4.y) then some p2 else none
  else if decide (res1 > 0) == decide (res2 > 0) then none
  else
    let res3 := crossProductSignI64 p3 p1 p2
    let res4 := crossProductSignI64 p4 p1 p2
    if res3 == 0 then
      if pointI64Eq2D p3 p1 || pointI64Eq2D p3 p2 then some p3
      else if p1.y == p2.y then
        if decide (p3.x > p1.x) == decide (p3.x < p2.x) then some p3 else none
      else
        if decide (p3.y > p1.y) == decide (p3.y < p2.y) then some p3 else none
    else if res4 == 0 then
      if pointI64Eq2D p4 p1 || pointI64Eq2D p4 p2 then some p4
      else if p1.y == p2.y then
        if decide (p4.x > p1.x) == decide (p4.x < p2.x) then some p4 else none
      else
        if decide (p4.y > p1.y) == decide (p4.y < p2.y) then some p4 else none
    else if decide (res3 > 0) == decide (res4 > 0) then none
    else if p3.x == p4.x then
      if p1.x == p2.x then none
      else
        let (a, b) := canonicalizeSegI64 p1 p2
        let dy := roundDivExact128By64 a.y (p3.x - a.x) (b.y - a.y) (b.x - a.x)
        let lo := if p3.y ≤ p4.y then p3.y else p4.y
        let hi := if p3.y ≤ p4.y then p4.y else p3.y
        some { x := p3.x, y := clampI64 (a.y + dy) lo hi, z := 0 }
    else if p3.y == p4.y then
      if p1.y == p2.y then none
      else
        let (a, b) := canonicalizeSegI64 p1 p2
        let dx := roundDivExact128By64 a.x (p3.y - a.y) (b.x - a.x) (b.y - a.y)
        let lo := if p3.x ≤ p4.x then p3.x else p4.x
        let hi := if p3.x ≤ p4.x then p4.x else p3.x
        some { x := clampI64 (a.x + dx) lo hi, y := p3.y, z := 0 }
    else
      getLineIntersectPtI64_192 p1 p2 p3 p4

/--
  Raw IEEE-754 `double` direct axis-aligned `GetSegmentIntersection` model (parameterized by any
  `rn` with `IsIEEE64Rounding rn`): evaluates `t = (x_edge - a.x) / (b.x - a.x)` and
  `a.y + t * (b.y - a.y)` in binary64, followed by `RoundToInt64` and edge pinning/clamping.
-/
def getSegmentIntersectionF64_axis (rn : Rat → Rat) (p1 p2 p3 p4 : PointI64) : Option PointI64 :=
  let res1 := crossProductSignI64 p1 p3 p4
  let res2 := crossProductSignI64 p2 p3 p4
  if res1 == 0 then
    if res2 == 0 then none
    else if pointI64Eq2D p1 p3 || pointI64Eq2D p1 p4 then some p1
    else if p3.y == p4.y then
      if decide (p1.x > p3.x) == decide (p1.x < p4.x) then some p1 else none
    else
      if decide (p1.y > p3.y) == decide (p1.y < p4.y) then some p1 else none
  else if res2 == 0 then
    if pointI64Eq2D p2 p3 || pointI64Eq2D p2 p4 then some p2
    else if p3.y == p4.y then
      if decide (p2.x > p3.x) == decide (p2.x < p4.x) then some p2 else none
    else
      if decide (p2.y > p3.y) == decide (p2.y < p4.y) then some p2 else none
  else if decide (res1 > 0) == decide (res2 > 0) then none
  else
    let res3 := crossProductSignI64 p3 p1 p2
    let res4 := crossProductSignI64 p4 p1 p2
    if res3 == 0 then
      if pointI64Eq2D p3 p1 || pointI64Eq2D p3 p2 then some p3
      else if p1.y == p2.y then
        if decide (p3.x > p1.x) == decide (p3.x < p2.x) then some p3 else none
      else
        if decide (p3.y > p1.y) == decide (p3.y < p2.y) then some p3 else none
    else if res4 == 0 then
      if pointI64Eq2D p4 p1 || pointI64Eq2D p4 p2 then some p4
      else if p1.y == p2.y then
        if decide (p4.x > p1.x) == decide (p4.x < p2.x) then some p4 else none
      else
        if decide (p4.y > p1.y) == decide (p4.y < p2.y) then some p4 else none
    else if decide (res3 > 0) == decide (res4 > 0) then none
    else if p3.x == p4.x then
      if p1.x == p2.x then none
      else
        let (a, b) := canonicalizeSegI64 p1 p2
        let t := fdiv64 rn ((p3.x.toInt - a.x.toInt : Int) : Rat)
          ((b.x.toInt - a.x.toInt : Int) : Rat)
        let yFl := fadd64 rn (a.y.toInt : Rat)
          (fmul64 rn t ((b.y.toInt - a.y.toInt : Int) : Rat))
        let iy := clampInt (roundEvenRat yFl)
          (min p3.y.toInt p4.y.toInt) (max p3.y.toInt p4.y.toInt)
        some { x := p3.x, y := Int64.ofInt iy, z := 0 }
    else if p3.y == p4.y then
      if p1.y == p2.y then none
      else
        let (a, b) := canonicalizeSegI64 p1 p2
        let t := fdiv64 rn ((p3.y.toInt - a.y.toInt : Int) : Rat)
          ((b.y.toInt - a.y.toInt : Int) : Rat)
        let xFl := fadd64 rn (a.x.toInt : Rat)
          (fmul64 rn t ((b.x.toInt - a.x.toInt : Int) : Rat))
        let ix := clampInt (roundEvenRat xFl)
          (min p3.x.toInt p4.x.toInt) (max p3.x.toInt p4.x.toInt)
        some { x := Int64.ofInt ix, y := p3.y, z := 0 }
    else
      getLineIntersectPtI64_192 p1 p2 p3 p4

/--
  Unmodified C++ `GetSegmentIntersection` (`HI_PRECISION=0`, no snap) calling `double`
  `GetLineIntersectPt` (`det = -dy2*dx1`, `num = (a.x-c.x)*dy2`, `t = num/det`,
  `a.y + t*dy1`) before axis-edge pinning & clamping.
-/
noncomputable def getSegmentIntersectionF64_noSnap (rn : Rat → Rat)
    (p1 p2 p3 p4 : PointI64) : Option PointI64 :=
  let res1 := crossProductSignI64 p1 p3 p4
  let res2 := crossProductSignI64 p2 p3 p4
  if res1 == 0 then
    if res2 == 0 then none
    else if pointI64Eq2D p1 p3 || pointI64Eq2D p1 p4 then some p1
    else if p3.y == p4.y then
      if decide (p1.x > p3.x) == decide (p1.x < p4.x) then some p1 else none
    else
      if decide (p1.y > p3.y) == decide (p1.y < p4.y) then some p1 else none
  else if res2 == 0 then
    if pointI64Eq2D p2 p3 || pointI64Eq2D p2 p4 then some p2
    else if p3.y == p4.y then
      if decide (p2.x > p3.x) == decide (p2.x < p4.x) then some p2 else none
    else
      if decide (p2.y > p3.y) == decide (p2.y < p4.y) then some p2 else none
  else if decide (res1 > 0) == decide (res2 > 0) then none
  else
    let res3 := crossProductSignI64 p3 p1 p2
    let res4 := crossProductSignI64 p4 p1 p2
    if res3 == 0 then
      if pointI64Eq2D p3 p1 || pointI64Eq2D p3 p2 then some p3
      else if p1.y == p2.y then
        if decide (p3.x > p1.x) == decide (p3.x < p2.x) then some p3 else none
      else
        if decide (p3.y > p1.y) == decide (p3.y < p2.y) then some p3 else none
    else if res4 == 0 then
      if pointI64Eq2D p4 p1 || pointI64Eq2D p4 p2 then some p4
      else if p1.y == p2.y then
        if decide (p4.x > p1.x) == decide (p4.x < p2.x) then some p4 else none
      else
        if decide (p4.y > p1.y) == decide (p4.y < p2.y) then some p4 else none
    else if decide (res3 > 0) == decide (res4 > 0) then none
    else if p3.x == p4.x then
      if p1.x == p2.x then none
      else
        let (a, b) := canonicalizeSegI64 p1 p2
        let (c, d) := canonicalizeSegI64 p3 p4
        let dx1 : Rat := ((b.x.toInt - a.x.toInt : Int) : Rat)
        let dy1 : Rat := ((b.y.toInt - a.y.toInt : Int) : Rat)
        let dy2 : Rat := ((d.y.toInt - c.y.toInt : Int) : Rat)
        let det : Rat := -(fmul64 rn dy2 dx1)
        if det == 0 then none
        else
          let num : Rat := fmul64 rn ((a.x.toInt - c.x.toInt : Int) : Rat) dy2
          let t : Rat := fdiv64 rn num det
          let rawY : Int :=
            if t ≤ 0 then a.y.toInt
            else if t ≥ 1 then b.y.toInt
            else roundEvenRat (fadd64 rn (a.y.toInt : Rat) (fmul64 rn t dy1))
          let iy := clampInt rawY (min p3.y.toInt p4.y.toInt) (max p3.y.toInt p4.y.toInt)
          some { x := p3.x, y := Int64.ofInt iy, z := 0 }
    else if p3.y == p4.y then
      if p1.y == p2.y then none
      else
        let (a, b) := canonicalizeSegI64 p1 p2
        let (c, d) := canonicalizeSegI64 p3 p4
        let dx1 : Rat := ((b.x.toInt - a.x.toInt : Int) : Rat)
        let dy1 : Rat := ((b.y.toInt - a.y.toInt : Int) : Rat)
        let dx2 : Rat := ((d.x.toInt - c.x.toInt : Int) : Rat)
        let det : Rat := fmul64 rn dy1 dx2
        if det == 0 then none
        else
          let num : Rat := -(fmul64 rn ((a.y.toInt - c.y.toInt : Int) : Rat) dx2)
          let t : Rat := fdiv64 rn num det
          let rawX : Int :=
            if t ≤ 0 then a.x.toInt
            else if t ≥ 1 then b.x.toInt
            else roundEvenRat (fadd64 rn (a.x.toInt : Rat) (fmul64 rn t dx1))
          let ix := clampInt rawX (min p3.x.toInt p4.x.toInt) (max p3.x.toInt p4.x.toInt)
          some { x := Int64.ofInt ix, y := p3.y, z := 0 }
    else
      getLineIntersectPtI64_192 p1 p2 p3 p4

end

end LeanQbe.T.Examples.Clipper2.Ref
