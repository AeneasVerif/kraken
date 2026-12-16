/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module


/-!
  LeanQbe.T.Examples.Clipper2.Ref.Core: Faithful Lean 4 reference model of
  `CPP/Clipper2Lib/include/clipper2/clipper.core.h` (with minimal correctness fixes C1–C4).
  Strictly `[P-Ref]`-clean (`0` theorems/lemmas, `0` C0/Spec/Proof imports).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Clipper2.Ref

@[expose] public section

/-- MAX_COORD = INT64_MAX >> 2 = 2^61 - 1 -/
def MAX_COORD : Int := (2^63 - 1) / 4
def MIN_COORD : Int := -MAX_COORD

def ValidCoord (v : Int) : Prop := MIN_COORD ≤ v ∧ v ≤ MAX_COORD

/-- 64-bit integer point (modeling Clipper2Lib::Point64). -/
structure Point64 where
  x : Int
  y : Int
  z : Int := 0
  deriving DecidableEq, Inhabited

/-- 2D coordinate equality matching C++ `Point64::operator==` (ignores `z`). -/
def Point64.eq2D (a b : Point64) : Bool :=
  a.x == b.x && a.y == b.y

def ValidPoint (p : Point64) : Prop := ValidCoord p.x ∧ ValidCoord p.y

/-- Exact rational 2D point (modeling Clipper2Lib::PointD without integer truncation). -/
structure PointQ where
  x : Rat
  y : Rat
  z : Int := 0
  deriving DecidableEq, Inhabited

abbrev Path64 := Array Point64
abbrev PathQ := Array PointQ

structure Rect64 where
  left : Int
  top : Int
  right : Int
  bottom : Int
  deriving Inhabited

def Rect64.containsPt (r : Rect64) (pt : Point64) : Bool :=
  pt.x > r.left && pt.x < r.right && pt.y > r.top && pt.y < r.bottom

def Rect64.containsPtClosed (r : Rect64) (pt : Point64) : Bool :=
  pt.x ≥ r.left && pt.x ≤ r.right && pt.y ≥ r.top && pt.y ≤ r.bottom

/-! ## Exact 128-bit arithmetic primitives (`clipper.core.h` lines 697-798) -/

def triSign (x : Int) : Int :=
  if x > 0 then 1 else if x < 0 then -1 else 0

structure UInt128Struct where
  lo : UInt64 := 0
  hi : UInt64 := 0
  deriving DecidableEq

/-- Exact bit-level translation of `MultiplyUInt64` (`clipper.core.h` lines 714-724). -/
def multiplyUInt64 (a b : UInt64) : UInt128Struct :=
  let lo := fun (x : UInt64) => x &&& 0xFFFFFFFF
  let hi := fun (x : UInt64) => x >>> 32
  let x1 : UInt64 := lo a * lo b
  let x2 : UInt64 := hi a * lo b + hi x1
  let x3 : UInt64 := lo a * hi b + lo x2
  { lo := (lo x3 <<< 32) ||| lo x1
    hi := hi a * hi b + hi x2 + hi x3 }

def absUInt64 (x : Int) : UInt64 :=
  UInt64.ofNat x.natAbs

/-- Exact translation of `ProductsAreEqual` fallback branch (`clipper.core.h` lines 734-748). -/
def productsAreEqualFallback (a b c d : Int) : Bool :=
  let ab := multiplyUInt64 (absUInt64 a) (absUInt64 b)
  let cd := multiplyUInt64 (absUInt64 c) (absUInt64 d)
  let sign_ab := triSign a * triSign b
  let sign_cd := triSign c * triSign d
  ab == cd && sign_ab == sign_cd

/-- Exact translation of `ProductsAreEqual` 128-bit branch (`clipper.core.h` lines 730-732). -/
def productsAreEqual (a b c d : Int) : Bool :=
  a * b == c * d

/-- Exact translation of `CrossProductSign` for `Point64` (128-bit branch). -/
def crossProductSign64 (pt1 pt2 pt3 : Point64) : Int :=
  let a := pt2.x - pt1.x
  let b := pt3.y - pt2.y
  let c := pt2.y - pt1.y
  let d := pt3.x - pt2.x
  let ab := a * b
  let cd := c * d
  if ab > cd then 1
  else if ab < cd then -1
  else 0

/-- Exact translation of `CrossProductSign` fallback branch (`clipper.core.h` lines 766-783). -/
def crossProductSign64Fallback (pt1 pt2 pt3 : Point64) : Int :=
  let a := pt2.x - pt1.x
  let b := pt3.y - pt2.y
  let c := pt2.y - pt1.y
  let d := pt3.x - pt2.x
  let ab := multiplyUInt64 (absUInt64 a) (absUInt64 b)
  let cd := multiplyUInt64 (absUInt64 c) (absUInt64 d)
  let sign_ab := triSign a * triSign b
  let sign_cd := triSign c * triSign d
  if sign_ab == sign_cd then
    if ab.hi == cd.hi then
      if ab.lo == cd.lo then 0
      else
        let res : Int := if ab.lo > cd.lo then 1 else -1
        if sign_ab > 0 then res else -res
    else
      let res : Int := if ab.hi > cd.hi then 1 else -1
      if sign_ab > 0 then res else -res
  else
    if sign_ab > sign_cd then 1 else -1

/--
  FIX C1 (Issue #1071): Floating-point specialization of `CrossProductSign` (modeled over `Rat`
  here to verify exact semantics without integer truncation).
-/
def crossProductSignQ (pt1 pt2 pt3 : PointQ) : Int :=
  let a := pt2.x - pt1.x
  let b := pt3.y - pt2.y
  let c := pt2.y - pt1.y
  let d := pt3.x - pt2.x
  let ab := a * b
  let cd := c * d
  if ab > cd then 1
  else if ab < cd then -1
  else 0

/-- Exact cross product in `Int` (for specs & 128-bit reasoning). -/
def cross2 (p1 p2 p3 : Point64) : Int :=
  (p2.x - p1.x) * (p3.y - p2.y) - (p2.y - p1.y) * (p3.x - p2.x)

def isCollinear64 (pt1 sharedPt pt2 : Point64) : Bool :=
  let a := sharedPt.x - pt1.x
  let b := pt2.y - sharedPt.y
  let c := sharedPt.y - pt1.y
  let d := pt2.x - sharedPt.x
  productsAreEqual a b c d

/-! ## Area (`clipper.core.h` lines 846-885) -/

/-- Helper loop for Clipper2's unrolled-by-2 `Area` (`clipper.core.h` lines 853-859). -/
def area2UnrolledAux (path : Path64) (pairs : Nat) : Nat → Int → Nat → (Int × Nat)
  | 0, acc, it2 => (acc, it2)
  | rem + 1, acc, it2 =>
    let k := pairs - (rem + 1)
    let it1 := 2 * k
    let p1 := path[it1]!
    let p2 := path[it2]!
    let acc1 := acc + (p2.y + p1.y) * (p2.x - p1.x)
    let it2' := it1 + 1
    let p2' := path[it2']!
    let acc2 := acc1 + (p1.y + p2'.y) * (p1.x - p2'.x)
    area2UnrolledAux path pairs rem acc2 it2'

/-- Exact doubled shoelace area using Clipper2's unrolled-by-2 loop (`clipper.core.h`:846-863). -/
def area2Unrolled (path : Path64) : Int :=
  let cnt := path.size
  if cnt < 3 then 0
  else
    let pairs := cnt / 2
    let (acc, lastIt2) := area2UnrolledAux path pairs pairs 0 (cnt - 1)
    if cnt % 2 == 1 then
      let p1 := path[cnt - 1]!
      let p2 := path[lastIt2]!
      acc + (p2.y + p1.y) * (p2.x - p1.x)
    else
      acc

/-- Clean mathematical reference doubled shoelace area: ∑ (y_{i-1} + y_i)(x_{i-1} - x_i). -/
def area2Spec (path : Path64) : Int :=
  let n := path.size
  if n < 3 then 0
  else
    (List.range n).foldl (fun acc i =>
      let prev := path[(i + n - 1) % n]!
      let curr := path[i]!
      acc + (prev.y + curr.y) * (prev.x - curr.x)) 0

/-- Standard cross-product shoelace formula: ∑ (x_{i-1} * y_i - y_{i-1} * x_i). -/
def shoelace2 (path : Path64) : Int :=
  let n := path.size
  if n < 3 then 0
  else
    (List.range n).foldl (fun acc i =>
      let prev := path[(i + n - 1) % n]!
      let curr := path[i]!
      acc + (prev.x * curr.y - prev.y * curr.x)) 0

/--
  Exact mathematical specification for non-parallel segment intersection over `ℚ`
  (denominator-cleared Cramer form equivalent to `a + (n1/det)*(b-a) = c + (n2/det)*(d-c)`).
-/
def SegsIntersectSpecQ (a b c d : Point64) (inclusive : Bool) : Prop :=
  let dx1 : Int := b.x - a.x
  let dy1 : Int := b.y - a.y
  let dx2 : Int := d.x - c.x
  let dy2 : Int := d.y - c.y
  let det : Int := dy1 * dx2 - dy2 * dx1
  det ≠ 0 ∧
  ∃ n1 n2 : Int,
    a.x * det + n1 * dx1 = c.x * det + n2 * dx2 ∧
    a.y * det + n1 * dy1 = c.y * det + n2 * dy2 ∧
    (if inclusive then
      ((det > 0 ∧ 0 ≤ n1 ∧ n1 ≤ det ∧ 0 ≤ n2 ∧ n2 ≤ det) ∨
       (det < 0 ∧ det ≤ n1 ∧ n1 ≤ 0 ∧ det ≤ n2 ∧ n2 ≤ 0))
     else
      ((det > 0 ∧ 0 < n1 ∧ n1 < det ∧ 0 < n2 ∧ n2 < det) ∨
       (det < 0 ∧ det < n1 ∧ n1 < 0 ∧ det < n2 ∧ n2 < 0)))

/-! ## SegmentsIntersect (`clipper.core.h` lines 1005-1047) -/

/--
  FIX C2: Exact 128-bit sign-based `SegmentsIntersect`.
  Fixes BOTH:
  (1) The early `if (t == 0) return true;` bug in C++ & C# when `inclusive = true`
      (where a point on the infinite extension of seg2 returned true without checking seg2), AND
  (2) Floating-point precision loss for large 64-bit integer coordinates.
  Preserves Clipper2's documented convention that parallel/collinear segments return `false`.
-/
def segmentsIntersect (seg1a seg1b seg2a seg2b : Point64) (inclusive : Bool := false) : Bool :=
  let s1 := crossProductSign64 seg1a seg1b seg2a
  let s2 := crossProductSign64 seg1a seg1b seg2b
  if inclusive then
    if (s1 == 0 && s2 == 0) || s1 * s2 > 0 then false
    else
      let s3 := crossProductSign64 seg2a seg2b seg1a
      let s4 := crossProductSign64 seg2a seg2b seg1b
      !(s3 == 0 && s4 == 0) && s3 * s4 ≤ 0
  else
    if s1 * s2 ≥ 0 then false
    else
      let s3 := crossProductSign64 seg2a seg2b seg1a
      let s4 := crossProductSign64 seg2a seg2b seg1b
      s3 * s4 < 0

/-- Original buggy C++ inclusive logic (for proving the counterexample!). -/
def segmentsIntersectBuggyOrig (seg1a seg1b seg2a seg2b : Point64) : Bool :=
  let dy1 := seg1b.y - seg1a.y
  let dx1 := seg1b.x - seg1a.x
  let dy2 := seg2b.y - seg2a.y
  let dx2 := seg2b.x - seg2a.x
  let cp := dy1 * dx2 - dy2 * dx1
  if cp == 0 then false
  else
    let t1 := (seg1a.x - seg2a.x) * dy2 - (seg1a.y - seg2a.y) * dx2
    if t1 == 0 then true  -- BUG: returns true without checking t2!
    else if t1 > 0 && (cp < 0 || t1 > cp) then false
    else if t1 < 0 && (cp > 0 || t1 < cp) then false
    else
      let t2 := (seg1a.x - seg2a.x) * dy1 - (seg1a.y - seg2a.y) * dx1
      if t2 == 0 then true
      else if t2 > 0 then cp > 0 && t2 ≤ cp
      else cp < 0 && t2 ≥ cp

/-! ## GetLineIntersectPt (`clipper.core.h` lines 950-975) -/

/-- Exact nearest-integer rounding (round half away from zero / round to nearest) of a `Rat`. -/
def roundRat (q : Rat) : Int :=
  -- q = num / den with den > 0; nearest integer satisfies |roundRat q - q| ≤ 1/2
  let d : Int := q.den
  if q.num ≥ 0 then (2 * q.num + d) / (2 * d)
  else -((2 * (-q.num) + d) / (2 * d))

/--
  Exact nearest-even integer rounding of a `Rat` (matching IEEE `FE_TONEAREST` / `std::nearbyint`
  and `RoundDivExact192` / `RoundDivExact128By64` in `clipper.core.h`).
-/
def roundEvenRat (q : Rat) : Int :=
  let d : Int := q.den
  let n : Int := q.num
  let fl : Int := n / d
  let r : Int := n % d
  if 2 * r < d then fl
  else if 2 * r > d then fl + 1
  else if fl % 2 == 0 then fl
  else fl + 1

/--
  Bottom-first canonical segment ordering matching `GetLineIntersectPt`
  (`clipper.core.h:1447-1452`):
  evaluates segments from their bottom endpoint (`y` descending, then `x` ascending).
-/
def canonicalizeSeg (a b : Point64) : Point64 × Point64 :=
  if b.y > a.y || (b.y == a.y && b.x < a.x) then (b, a) else (a, b)

/--
  Exact canonicalized `GetLineIntersectPt` for `Point64` WITHOUT `733d8da` near-endpoint snapping
  (matching `clipper.core.h:1443-1519` exact 128/192-bit round-to-nearest-even path, and always
  active under `CLIPPER2_HI_PRECISION=ON`).
-/
def getLineIntersectPtExact (s1a s1b s2a s2b : Point64) : Option Point64 :=
  let (ln1a, ln1b) := canonicalizeSeg s1a s1b
  let (ln2a, ln2b) := canonicalizeSeg s2a s2b
  let dx1 := ln1b.x - ln1a.x
  let dy1 := ln1b.y - ln1a.y
  let dx2 := ln2b.x - ln2a.x
  let dy2 := ln2b.y - ln2a.y
  let det := dy1 * dx2 - dy2 * dx1
  if det == 0 then none
  else
    let num := (ln1a.x - ln2a.x) * dy2 - (ln1a.y - ln2a.y) * dx2
    let t : Rat := (num : Rat) / (det : Rat)
    if t ≤ 0 then some { ln1a with z := 0 }
    else if t ≥ 1 then some { ln1b with z := 0 }
    else
      let px : Rat := (ln1a.x : Rat) + t * (dx1 : Rat)
      let py : Rat := (ln1a.y : Rat) + t * (dy1 : Rat)
      some { x := roundEvenRat px, y := roundEvenRat py, z := 0 }

/-- Exact squared Euclidean distance between two `Point64` values (in `Int`). -/
def distSqrInt (a b : Point64) : Int :=
  (b.x - a.x) * (b.x - a.x) + (b.y - a.y) * (b.y - a.y)

/-- Exact squared perpendicular distance from `pt` to infinite line `(a, b)` (0 if `a = b`). -/
def perpDistSqToLineQ (pt a b : Point64) : Rat :=
  let d2 := distSqrInt a b
  if d2 == 0 then 0
  else
    let cr := (b.x - a.x) * (pt.y - a.y) - (b.y - a.y) * (pt.x - a.x)
    ((cr * cr : Int) : Rat) / (d2 : Rat)

/-- Exact predicate `perpDistSqToLineQ pt a b ≤ 1/4` (matching `PerpDistLeHalfExact`). -/
def perpDistLeHalfQ (pt a b : Point64) : Bool :=
  let dx := b.x - a.x
  let dy := b.y - a.y
  let cr := dx * (pt.y - a.y) - dy * (pt.x - a.x)
  decide (4 * cr * cr ≤ dx * dx + dy * dy)

/--
  Exact canonicalized `GetLineIntersectPt` WITH `733d8da` near-endpoint snapping
  (matching default `CLIPPER2_HI_PRECISION=OFF` in `clipper.core.h:1521-1560`).
-/
def getLineIntersectPtExactWithSnap (s1a s1b s2a s2b : Point64) : Option Point64 :=
  let (ln1a, ln1b) := canonicalizeSeg s1a s1b
  let (ln2a, ln2b) := canonicalizeSeg s2a s2b
  let dx1 := ln1b.x - ln1a.x
  let dy1 := ln1b.y - ln1a.y
  let dx2 := ln2b.x - ln2a.x
  let dy2 := ln2b.y - ln2a.y
  let det := dy1 * dx2 - dy2 * dx1
  if det == 0 then none
  else
    let num := (ln1a.x - ln2a.x) * dy2 - (ln1a.y - ln2a.y) * dx2
    let t : Rat := (num : Rat) / (det : Rat)
    if t ≤ 0 then some { ln1a with z := 0 }
    else if t ≥ 1 then some { ln1b with z := 0 }
    else
      let ix := roundEvenRat ((ln1a.x : Rat) + t * (dx1 : Rat))
      let iy := roundEvenRat ((ln1a.y : Rat) + t * (dy1 : Rat))
      let ip0 : Point64 := { x := ix, y := iy, z := 0 }
      if distSqrInt ln1a ln1b ≥ 64 && distSqrInt ln2a ln2b ≥ 64 then
        let cands : List (Point64 × Bool) :=
          [ (ln1a, perpDistLeHalfQ ln1a ln2a ln2b),
            (ln1b, perpDistLeHalfQ ln1b ln2a ln2b),
            (ln2a, perpDistLeHalfQ ln2a ln1a ln1b),
            (ln2b, perpDistLeHalfQ ln2b ln1a ln1b) ]
        let picked := cands.foldl (fun (acc : Option (Point64 × Int)) (c : Point64 × Bool) =>
          let (e, onOther) := c
          let ex : Int := (e.x - ip0.x).natAbs
          let ey : Int := (e.y - ip0.y).natAbs
          let bestD := match acc with | none => (3 : Int) | some (_, d) => d
          if ex ≤ 1 && ey ≤ 1 && ex + ey < bestD && onOther then
            some ({ e with z := 0 }, ex + ey)
          else acc) none
        match picked with
        | some (e, _) => some e
        | none => some ip0
      else some ip0

/--
  Exact rational model of `GetLineIntersectPt` for `Point64` combined with `RectClip`
  axis-edge pinning (`clipper.rectclip.cpp:GetSegmentIntersection`, Fix R1 / #1095):
  evaluates `t` in exact `ℚ` with nearest-integer rounding `roundRat` and pins `ix`/`iy`
  onto axis-aligned `ln2` (exact 0 normal error and ≤ 0.5 tangential error across `±MAX_COORD`).
-/
def getLineIntersectPt64 (ln1a ln1b ln2a ln2b : Point64) : Option Point64 :=
  let dx1 := ln1b.x - ln1a.x
  let dy1 := ln1b.y - ln1a.y
  let dx2 := ln2b.x - ln2a.x
  let dy2 := ln2b.y - ln2a.y
  let det := dy1 * dx2 - dy2 * dx1
  if det == 0 then none
  else
    let num := (ln1a.x - ln2a.x) * dy2 - (ln1a.y - ln2a.y) * dx2
    let t : Rat := (num : Rat) / (det : Rat)
    if t ≤ 0 then some ln1a
    else if t ≥ 1 then some ln1b
    else
      let ix := if ln2a.x == ln2b.x then ln2a.x else ln1a.x + roundRat (t * (dx1 : Rat))
      let iy := if ln2a.y == ln2b.y then ln2a.y else ln1a.y + roundRat (t * (dy1 : Rat))
      some { x := ix, y := iy, z := 0 }

/-! ## PointInPolygon (`clipper.core.h` lines 1071-1155) -/

inductive PointInPolygonResult where
  | isOn
  | isInside
  | isOutside
  deriving DecidableEq

/-- Structural-recursion loop for `findFirstNotY64`. -/
def findFirstNotY64Loop (pt : Point64) (polygon : Path64) : Nat → Nat → Nat
  | 0, _ => polygon.size
  | rem + 1, i =>
    if h : i < polygon.size then
      if polygon[i].y == pt.y then findFirstNotY64Loop pt polygon rem (i + 1)
      else i
    else polygon.size

/-- First index `i < n` where `polygon[i].y ≠ pt.y`, or `n` if none. -/
def findFirstNotY64 (pt : Point64) (polygon : Path64) (i : Nat) : Nat :=
  findFirstNotY64Loop pt polygon (polygon.size - i) i

/-- Single step of Clipper2's `PointInPolygon` wraparound scan. -/
def pipScan64 (pt : Point64) (polygon : Path64) (first : Nat) :
    Nat → Bool → Bool → (Option PointInPolygonResult × Bool × Bool)
  | 0, isAbove, val => (none, isAbove, val)
  | rem + 1, isAbove, val =>
    let n := polygon.size
    let step := (n - 1) - (rem + 1)
    let currIdx := (first + 1 + step) % n
    let prevIdx := (first + step) % n
    let curr := polygon[currIdx]!
    let prev := polygon[prevIdx]!
    if (isAbove && curr.y < pt.y) || (!isAbove && curr.y > pt.y) then
      pipScan64 pt polygon first rem isAbove val
    else if curr.y == pt.y then
      if curr.x == pt.x || (curr.y == prev.y && ((pt.x < prev.x) != (pt.x < curr.x))) then
        (some .isOn, isAbove, val)
      else
        pipScan64 pt polygon first rem isAbove val
    else if pt.x < curr.x && pt.x < prev.x then
      pipScan64 pt polygon first rem (!isAbove) val
    else if pt.x > prev.x && pt.x > curr.x then
      pipScan64 pt polygon first rem (!isAbove) (!val)
    else
      let d := crossProductSign64 prev curr pt
      if d == 0 then
        (some .isOn, isAbove, val)
      else
        let val' := if decide (d < 0) == isAbove then !val else val
        pipScan64 pt polygon first rem (!isAbove) val'

/-- Exact translation of Clipper2's `PointInPolygon` wraparound scan (`clipper.core.h`:1074). -/
def pointInPolygon64 (pt : Point64) (polygon : Path64) : PointInPolygonResult :=
  let n := polygon.size
  if n < 3 then .isOutside
  else
    let first := findFirstNotY64 pt polygon 0
    if first == n then .isOutside
    else
      let startingAbove : Bool := decide (polygon[first]!.y < pt.y)
      let (res, isAbove, val) := pipScan64 pt polygon first (n - 1) startingAbove false
      match res with
      | some r => r
      | none =>
        if isAbove != startingAbove then
          let curr := polygon[first]!
          let prev := polygon[(first + n - 1) % n]!
          let d := crossProductSign64 prev curr pt
          if d == 0 then .isOn
          else
            let val' := if decide (d < 0) == isAbove then !val else val
            if val' then .isInside else .isOutside
        else
          if val then .isInside else .isOutside

def findFirstNotYQLoop (pt : PointQ) (polygon : PathQ) : Nat → Nat → Nat
  | 0, _ => polygon.size
  | rem + 1, i =>
    if h : i < polygon.size then
      if polygon[i].y == pt.y then findFirstNotYQLoop pt polygon rem (i + 1)
      else i
    else polygon.size

def findFirstNotYQ (pt : PointQ) (polygon : PathQ) (i : Nat) : Nat :=
  findFirstNotYQLoop pt polygon (polygon.size - i) i

def pipScanQ (pt : PointQ) (polygon : PathQ) (first : Nat) :
    Nat → Bool → Bool → (Option PointInPolygonResult × Bool × Bool)
  | 0, isAbove, val => (none, isAbove, val)
  | rem + 1, isAbove, val =>
    let n := polygon.size
    let step := (n - 1) - (rem + 1)
    let currIdx := (first + 1 + step) % n
    let prevIdx := (first + step) % n
    let curr := polygon[currIdx]!
    let prev := polygon[prevIdx]!
    if (isAbove && decide (curr.y < pt.y)) || (!isAbove && decide (curr.y > pt.y)) then
      pipScanQ pt polygon first rem isAbove val
    else if curr.y == pt.y then
      let onHorz := curr.y == prev.y && (decide (pt.x < prev.x) != decide (pt.x < curr.x))
      if curr.x == pt.x || onHorz then
        (some .isOn, isAbove, val)
      else
        pipScanQ pt polygon first rem isAbove val
    else if decide (pt.x < curr.x) && decide (pt.x < prev.x) then
      pipScanQ pt polygon first rem (!isAbove) val
    else if decide (pt.x > prev.x) && decide (pt.x > curr.x) then
      pipScanQ pt polygon first rem (!isAbove) (!val)
    else
      let d := crossProductSignQ prev curr pt
      if d == 0 then
        (some .isOn, isAbove, val)
      else
        let val' := if decide (d < 0) == isAbove then !val else val
        pipScanQ pt polygon first rem (!isAbove) val'

/-- Rational-modeled `PointInPolygon` using non-truncating `crossProductSignQ` (Fix C1/#1071). -/
def pointInPolygonQ (pt : PointQ) (polygon : PathQ) : PointInPolygonResult :=
  let n := polygon.size
  if n < 3 then .isOutside
  else
    let first := findFirstNotYQ pt polygon 0
    if first == n then .isOutside
    else
      let startingAbove : Bool := decide (polygon[first]!.y < pt.y)
      let (res, isAbove, val) := pipScanQ pt polygon first (n - 1) startingAbove false
      match res with
      | some r => r
      | none =>
        if isAbove != startingAbove then
          let curr := polygon[first]!
          let prev := polygon[(first + n - 1) % n]!
          let d := crossProductSignQ prev curr pt
          if d == 0 then .isOn
          else
            let val' := if decide (d < 0) == isAbove then !val else val
            if val' then .isInside else .isOutside
        else
          if val then .isInside else .isOutside

/-! ## Bounds & ScalePaths Bounds Check (Fix C4) -/

/-- Exact bounding box of a non-empty `Path64`. -/
def getBoundsPath (path : Path64) : Option Rect64 :=
  if h : path.size = 0 then none
  else
    let p0 := path[0]
    let r := path.foldl (fun (acc : Rect64) p =>
      { left := min acc.left p.x
        top := min acc.top p.y
        right := max acc.right p.x
        bottom := max acc.bottom p.y })
      { left := p0.x, top := p0.y, right := p0.x, bottom := p0.y }
    some r

/--
  FIX C4: Safe range check for `ScalePaths` handling both positive and negative scales
  and empty inputs cleanly.
-/
def scaleBoundsInRange (r : Option Rect64) (sx sy : Rat) : Bool :=
  match r with
  | none => true
  | some b =>
    let x1 := (b.left : Rat) * sx
    let x2 := (b.right : Rat) * sx
    let y1 := (b.top : Rat) * sy
    let y2 := (b.bottom : Rat) * sy
    min x1 x2 ≥ (MIN_COORD : Rat) && max x1 x2 ≤ (MAX_COORD : Rat) &&
    min y1 y2 ≥ (MIN_COORD : Rat) && max y1 y2 ≤ (MAX_COORD : Rat)

/--
  Decidable bounded coordinate contract (Fix C4):
  `pt.x, pt.y ∈ [MIN_COORD, MAX_COORD]` where `MAX_COORD = 2^61 - 1` (`INT64_MAX >> 2`).
-/
def inCoordRange (pt : Point64) : Bool :=
  decide (MIN_COORD ≤ pt.x ∧ pt.x ≤ MAX_COORD ∧ MIN_COORD ≤ pt.y ∧ pt.y ≤ MAX_COORD)

/--
  Normalize a scale factor matching Clipper2's `ScalePaths` zero fallback
  (`if (sx == 0) sx = 1;`).
-/
def normalizeScaleFactor (s : Rat) : Rat :=
  if s == 0 then 1 else s

/--
  FIX C4: Safe range check for `ScalePaths` applying Clipper2's `sx = 0 ↦ 1` / `sy = 0 ↦ 1`
  fallback before checking both positive and negative scale bounds.
-/
def scaleBoundsInRangeWithFallback (r : Option Rect64) (sx sy : Rat) : Bool :=
  scaleBoundsInRange r (normalizeScaleFactor sx) (normalizeScaleFactor sy)

/--
  Exact rational model of 2-arg `CrossProduct(vec1, vec2)` casting each operand before
  multiplying (matching Clipper2 `clipper.core.h`'s `vec1.y * vec2.x - vec2.y * vec1.x`
  without `int64_t` multiplication overflow UB for `|c| ≥ 2^31.5 ≈ 3.04e9`).
-/
def cross2DblSpec (vec1 vec2 : Point64) : Rat :=
  (vec1.y : Rat) * (vec2.x : Rat) - (vec2.y : Rat) * (vec1.x : Rat)

/-- Exact rational model of 3-arg `CrossProduct(pt1, pt2, pt3)` in `clipper.core.h`. -/
def cross3DblSpec (pt1 pt2 pt3 : Point64) : Rat :=
  ((pt2.x - pt1.x : Int) : Rat) * ((pt3.y - pt2.y : Int) : Rat) -
  ((pt2.y - pt1.y : Int) : Rat) * ((pt3.x - pt2.x : Int) : Rat)

/--
  Exact rational model of 2-arg `DotProduct(vec1, vec2)` casting each operand before
  multiplying (avoiding `int64_t` multiplication overflow UB for `|c| ≥ 2^31.5 ≈ 3.04e9`).
-/
def dot2DblSpec (vec1 vec2 : Point64) : Rat :=
  (vec1.x : Rat) * (vec2.x : Rat) + (vec1.y : Rat) * (vec2.y : Rat)

/-- Exact rational model of 3-arg `DotProduct(pt1, pt2, pt3)` in `clipper.core.h`. -/
def dot3DblSpec (pt1 pt2 pt3 : Point64) : Rat :=
  ((pt2.x - pt1.x : Int) : Rat) * ((pt3.x - pt2.x : Int) : Rat) +
  ((pt2.y - pt1.y : Int) : Rat) * ((pt3.y - pt2.y : Int) : Rat)

/-- Exact rational model of `NearCollinear` (`clipper.core.h:1680-1695`, fixed zero-len guard). -/
def nearCollinearQ (p1 p2 p3 : Point64) (sinSqMin : Rat) : Bool :=
  let d1 := distSqrInt p1 p2
  let d2 := distSqrInt p2 p3
  if d1 == 0 || d2 == 0 then true
  else
    let cr := cross2 p1 p2 p3
    decide (((cr * cr : Int) : Rat) < sinSqMin * ((d1 * d2 : Int) : Rat))

/-- Helper: remove consecutive 2D duplicates from a path. -/
def stripConsecDups64 (p : Path64) : Path64 :=
  p.foldl (fun acc pt =>
    if acc.isEmpty || !(acc[acc.size - 1]!.eq2D pt) then acc.push pt else acc) #[]

/-- Fuel-bounded single-pass collinear removal for `TrimCollinear` (matches `clipper.h`). -/
def trimCollinearClosedLoop (fuel : Nat) (p : Path64) : Path64 :=
  match fuel with
  | 0 => p
  | fuel' + 1 =>
    let n := p.size
    if n < 3 then #[]
    else
      let filtered := (List.range n).foldl (fun (acc : Path64) i =>
        let prev := if acc.isEmpty then p[n - 1]! else acc[acc.size - 1]!
        let curr := p[i]!
        let next := p[(i + 1) % n]!
        if curr.eq2D prev || curr.eq2D next || isCollinear64 prev curr next then acc
        else acc.push curr) #[]
      if filtered.size < 3 then #[]
      else if filtered.size == n then filtered
      else trimCollinearClosedLoop fuel' filtered

/-- Exact model of `TrimCollinear` for open and closed `Path64` (`clipper.h:484-540`). -/
def trimCollinear64 (p : Path64) (isOpen : Bool) : Path64 :=
  let dedup := stripConsecDups64 p
  if isOpen then
    if dedup.size < 2 then #[]
    else
      let out := (List.range dedup.size).foldl (fun (acc : Path64) i =>
        if i == 0 || i + 1 == dedup.size then acc.push dedup[i]!
        else
          let prev := acc[acc.size - 1]!
          let curr := dedup[i]!
          let next := dedup[i + 1]!
          if isCollinear64 prev curr next then acc else acc.push curr) #[]
      if out.size < 2 || out[0]!.eq2D out[out.size - 1]! && out.size == 2 then #[]
      else out
  else
    let closed :=
      if dedup.size ≥ 2 && dedup[0]!.eq2D dedup[dedup.size - 1]! then dedup.pop else dedup
    trimCollinearClosedLoop (closed.size + 1) closed

end

end LeanQbe.T.Examples.Clipper2.Ref
