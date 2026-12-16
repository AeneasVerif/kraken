/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Clipper2.Ref.Core
public import LeanQbe.T.Examples.Clipper2.Ref.CoreArith


/-!
  LeanQbe.T.Examples.Clipper2.Ref.Minkowski: Faithful Lean 4 reference model of:
  - `CPP/Clipper2Lib/include/clipper2/clipper.minkowski.h` (commits `ff64004`, `97bf7a4`: exact
    128-bit `CompareProducts` quad orientation, per-vertex & combined `±MAX_COORD` bounds check,
    and `PathD` scaling/unscaling pipeline)
  - `CPP/Clipper2Lib/include/clipper2/clipper.export.h` (C-array serialization, Fix X2)
  - `CPP/Clipper2Lib/include/clipper2/clipper.h` (`NearCollinear` imported from `Ref.Core`)
  Strictly `[P-Ref]`-clean (`0` theorems/lemmas, `0` C0/Spec/Proof imports).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Clipper2.Ref

@[expose] public section

/-! ### Exact `Int` / `Rat` Minkowski Quad Model (`clipper.minkowski.h`) -/

/-- Combine two points as `p + q` (MinkowskiSum) or `p - q` (MinkowskiDiff). -/
def minkCombine (isSum : Bool) (p q : Point64) : Point64 :=
  if isSum then ⟨p.x + q.x, p.y + q.y, 0⟩ else ⟨p.x - q.x, p.y - q.y, 0⟩

/-- Exact signed 2× area of a 4-vertex quad `[a, b, c, d]` (matches `2 * Area(quad)`). -/
def quadArea2 (a b c d : Point64) : Int :=
  (a.x + b.x) * (b.y - a.y) +
  (b.x + c.x) * (c.y - b.y) +
  (c.x + d.x) * (d.y - c.y) +
  (d.x + a.x) * (a.y - d.y)

/--
  Orient a Minkowski parallelogram quad non-negatively (`area2 ≥ 0`), matching C++
  `detail::Minkowski` (`clipper.minkowski.h:90-94`, commit `ff64004`: exact 128-bit
  `CompareProducts` orientation test, retaining zero-area degenerate quads).
-/
def orientMinkQuad (isSum : Bool) (pg pi qh qj : Point64) : Path64 :=
  let a := minkCombine isSum pg qh
  let b := minkCombine isSum pi qh
  let c := minkCombine isSum pi qj
  let d := minkCombine isSum pg qj
  let a2 := quadArea2 a b c d
  if a2 < 0 then #[d, c, b, a]
  else #[a, b, c, d]

/-- Faithful exact-`Int` translation of `detail::Minkowski` (`clipper.minkowski.h:40-101`). -/
def minkowskiQuads (pattern path : Path64) (isSum isClosed : Bool) : List Path64 :=
  let patLen := pattern.size
  let pathLen := path.size
  if patLen == 0 || pathLen == 0 then []
  else
    let delta := if isClosed then 0 else 1
    let initG := if isClosed then pathLen - 1 else 0
    let pathEdges : List (Point64 × Point64) :=
      (List.range (pathLen - delta)).map fun k =>
        let i := k + delta
        let g := if k == 0 then initG else i - 1
        (path[g]!, path[i]!)
    let patEdges : List (Point64 × Point64) :=
      (List.range patLen).map fun j =>
        let h := if j == 0 then patLen - 1 else j - 1
        (pattern[h]!, pattern[j]!)
    pathEdges.flatMap fun (pg, pi) =>
      patEdges.map fun (qh, qj) =>
        orientMinkQuad isSum pg pi qh qj

/-! ### Exact Rational Geometry Predicates for Minkowski Coverage (`PointQ`) -/

/-- Lift an integer `Point64` into exact rational `PointQ` (with `z = 0`). -/
def pt64ToQ (p : Point64) : PointQ :=
  ⟨(p.x : Rat), (p.y : Rat), 0⟩

/-- Exact rational 2D point addition (`z = 0`). -/
def addPtQ (a b : PointQ) : PointQ :=
  ⟨a.x + b.x, a.y + b.y, 0⟩

/-- Exact rational 2D point subtraction (`z = 0`). -/
def subPtQ (a b : PointQ) : PointQ :=
  ⟨a.x - b.x, a.y - b.y, 0⟩

/-- Exact rational convex combination `(1 - t) * a + t * b` (`z = 0`). -/
def lerpPtQ (a b : PointQ) (t : Rat) : PointQ :=
  ⟨((1 : Rat) - t) * a.x + t * b.x, ((1 : Rat) - t) * a.y + t * b.y, 0⟩

/-- Number of edges in `path` (`path.size` when closed, `path.size - 1` when open). -/
def pathEdgeCount (path : Path64) (isClosed : Bool) : Nat :=
  if path.size == 0 then 0
  else if isClosed then path.size
  else path.size - 1

/-- Start vertex of the `k`-th path edge matching `detail::Minkowski`. -/
def pathEdgeStart (path : Path64) (isClosed : Bool) (k : Nat) : Point64 :=
  let delta := if isClosed then 0 else 1
  let initG := if isClosed then path.size - 1 else 0
  let i := k + delta
  let g := if k == 0 then initG else i - 1
  path[g]!

/-- End vertex of the `k`-th path edge matching `detail::Minkowski`. -/
def pathEdgeEnd (path : Path64) (isClosed : Bool) (k : Nat) : Point64 :=
  let delta := if isClosed then 0 else 1
  path[k + delta]!

/-- Start vertex of the `j`-th pattern edge (closed) matching `detail::Minkowski`. -/
def patEdgeStart (pattern : Path64) (j : Nat) : Point64 :=
  let h := if j == 0 then pattern.size - 1 else j - 1
  pattern[h]!

/-- End vertex of the `j`-th pattern edge (closed) matching `detail::Minkowski`. -/
def patEdgeEnd (pattern : Path64) (j : Nat) : Point64 :=
  pattern[j]!

/-- Predicate: `pt` lies on the closed piecewise-linear boundary of `path`. -/
def onPathBoundaryQ (pt : PointQ) (path : Path64) (isClosed : Bool) : Prop :=
  ∃ k, k < pathEdgeCount path isClosed ∧
    ∃ u : Rat, 0 ≤ u ∧ u ≤ 1 ∧
      pt = lerpPtQ (pt64ToQ (pathEdgeStart path isClosed k))
        (pt64ToQ (pathEdgeEnd path isClosed k)) u

/-- Predicate: `pt` lies in the convex hull of 4-vertex integer quad `q` over `PointQ`. -/
def ptInQuadConvexHullQ (pt : PointQ) (q : Path64) : Prop :=
  q.size = 4 ∧ pt.z = 0 ∧
  ∃ w0 w1 w2 w3 : Rat,
    0 ≤ w0 ∧ 0 ≤ w1 ∧ 0 ≤ w2 ∧ 0 ≤ w3 ∧
    w0 + w1 + w2 + w3 = 1 ∧
    pt.x = w0 * (q[0]!.x : Rat) + w1 * (q[1]!.x : Rat) +
           w2 * (q[2]!.x : Rat) + w3 * (q[3]!.x : Rat) ∧
    pt.y = w0 * (q[0]!.y : Rat) + w1 * (q[1]!.y : Rat) +
           w2 * (q[2]!.y : Rat) + w3 * (q[3]!.y : Rat)

/-! ### Track B: Fixed-Width `Int64` Minkowski & Combined Bounds (`ff64004`, `97bf7a4`) -/

/-- Fixed-width `Int64` bounding box. -/
structure RectI64 where
  left : Int64
  top : Int64
  right : Int64
  bottom : Int64
  deriving Inhabited

/-- Fixed-width `PointI64` combine (`p + q` or `p - q`). -/
def minkCombineI64 (isSum : Bool) (p q : PointI64) : PointI64 :=
  if isSum then ⟨p.x + q.x, p.y + q.y, 0⟩ else ⟨p.x - q.x, p.y - q.y, 0⟩

/--
  Exact 128-bit sum range check helper: returns `true` iff `|a + b| ≤ MAX_COORD` for arbitrary
  `Int64` operands.
-/
def sumOkI64 (a b : Int64) : Bool :=
  let s := subSigned128 (mulSigned64 a 1) (mulSigned64 b (-1))
  s.hi == 0 && s.lo ≤ UInt64.ofNat MAX_COORD.toNat

/-- Fixed-width `Int64` lower coordinate bound `MIN_COORD = -(2^61 - 1)`. -/
def minCoordI64 : Int64 := Int64.ofInt MIN_COORD

/-- Fixed-width `Int64` upper coordinate bound `MAX_COORD = 2^61 - 1`. -/
def maxCoordI64 : Int64 := Int64.ofInt MAX_COORD

/-- Exact `Int64` coordinate range check `MIN_COORD ≤ v ≤ MAX_COORD` (`clipper.minkowski.h:44`). -/
def coordInRangeI64 (v : Int64) : Bool :=
  minCoordI64 ≤ v && v ≤ maxCoordI64

/--
  Per-vertex `±MAX_COORD` checked bounding box of an `Array PointI64`, matching the loops in
  `detail::MinkowskiCombinedBoundsInRange` (`clipper.minkowski.h:24-43`, commit `97bf7a4`).
  Returns `none` iff any vertex lies outside `[MIN_COORD, MAX_COORD]` (eliminating both
  `INT64_MAX` sentinel bypass and `-INT64_MIN` negation UB).
-/
def checkedBoundsPathI64 (path : Array PointI64) : Option RectI64 :=
  path.foldl (fun (acc : Option RectI64) pt =>
    match acc with
    | none => none
    | some r =>
      if !coordInRangeI64 pt.x || !coordInRangeI64 pt.y then none
      else
        some
          { left   := if pt.x < r.left then pt.x else r.left
            top    := if pt.y < r.top then pt.y else r.top
            right  := if pt.x > r.right then pt.x else r.right
            bottom := if pt.y > r.bottom then pt.y else r.bottom })
    (some
      { left := maxCoordI64, top := maxCoordI64
        right := minCoordI64, bottom := minCoordI64 })

/--
  Faithful translation of `detail::MinkowskiCombinedBoundsInRange` (`clipper.minkowski.h:21-51`,
  commit `97bf7a4`): returns `true` if either input is empty; otherwise validates EVERY vertex of
  `pattern` and `path` against `[MIN_COORD, MAX_COORD]` while accumulating exact min/max bounds,
  and checks the 4 combined sum/diff extremes in overflow-free `Int64` arithmetic.
-/
def minkowskiCombinedBoundsI64 (pattern path : Array PointI64) (isSum : Bool) : Bool :=
  if pattern.isEmpty || path.isEmpty then true
  else
    match checkedBoundsPathI64 pattern, checkedBoundsPathI64 path with
    | some rp, some rq =>
      if isSum then
        coordInRangeI64 (rq.left + rp.left) && coordInRangeI64 (rq.right + rp.right) &&
        coordInRangeI64 (rq.top + rp.top) && coordInRangeI64 (rq.bottom + rp.bottom)
      else
        coordInRangeI64 (rq.left - rp.right) && coordInRangeI64 (rq.right - rp.left) &&
        coordInRangeI64 (rq.top - rp.bottom) && coordInRangeI64 (rq.bottom - rp.top)
    | _, _ => false

/--
  Faithful fixed-width `Int64` translation of commit `ff64004` quad orientation
  (`clipper.minkowski.h:81-95`) using exact 128-bit `compareProductsI64`.
-/
def orientMinkQuadI64 (isSum : Bool) (pg pi qh qj : PointI64) : Array PointI64 :=
  let a := minkCombineI64 isSum pg qh
  let b := minkCombineI64 isSum pi qh
  let c := minkCombineI64 isSum pi qj
  let d := minkCombineI64 isSum pg qj
  let sgn := compareProductsI64 (pi.x - pg.x) (qj.y - qh.y) (pi.y - pg.y) (qj.x - qh.x)
  let orient := if isSum then sgn else -sgn
  if orient < 0 then #[d, c, b, a]
  else #[a, b, c, d]

/--
  Faithful fixed-width `Int64` translation of `detail::Minkowski` (`clipper.minkowski.h:40-101`,
  commit `ff64004`): checks `minkowskiCombinedBoundsI64`, combines in `Int64`, and orients each
  quad with exact 128-bit `compareProductsI64`.
-/
def minkowskiQuadsI64 (pattern path : Array PointI64) (isSum isClosed : Bool) :
    List (Array PointI64) :=
  let patLen := pattern.size
  let pathLen := path.size
  if patLen == 0 || pathLen == 0 then []
  else if !minkowskiCombinedBoundsI64 pattern path isSum then []
  else
    let delta := if isClosed then 0 else 1
    let initG := if isClosed then pathLen - 1 else 0
    let pathEdges : List (PointI64 × PointI64) :=
      (List.range (pathLen - delta)).map fun k =>
        let i := k + delta
        let g := if k == 0 then initG else i - 1
        (path[g]!, path[i]!)
    let patEdges : List (PointI64 × PointI64) :=
      (List.range patLen).map fun j =>
        let h := if j == 0 then patLen - 1 else j - 1
        (pattern[h]!, pattern[j]!)
    pathEdges.flatMap fun (pg, pi) =>
      patEdges.map fun (qh, qj) =>
        orientMinkQuadI64 isSum pg pi qh qj

/-! ### Track B: IEEE-754 Binary64 `MinkowskiSum`/`MinkowskiDiff` (`PathD`) Scaling Model -/

/-- Exact rational power of ten `10^p` for integer `p` (positive, zero, or negative). -/
def pow10Q (p : Int) : Rat :=
  if p ≥ 0 then ((10 ^ p.toNat : Nat) : Rat)
  else (1 : Rat) / ((10 ^ (-p).toNat : Nat) : Rat)

/-- Scale a `PointQ` to `PointI64` via binary64 rounding `rn` (`ScalePaths<int64_t, double>`). -/
def scalePointDToI64 (rn : Rat → Rat) (pt : PointQ) (sFl : Rat) : Option PointI64 :=
  match scaleCoordDToI64 rn pt.x sFl, scaleCoordDToI64 rn pt.y sFl with
  | some ix, some iy => some { x := ix, y := iy, z := 0 }
  | _, _ => none

/-- Scale every vertex of a `PathQ` to `PointI64`; returns `none` if any coordinate overflows. -/
def scalePathDToI64 (rn : Rat → Rat) (path : PathQ) (sFl : Rat) : Option (Array PointI64) :=
  path.foldl (fun acc pt =>
    match acc, scalePointDToI64 rn pt sFl with
    | some out, some p64 => some (out.push p64)
    | _, _ => none) (some #[])

/-- Unscale a single `Int64` coordinate back to binary64 (`double(v) * invScale`). -/
def unscaleCoordI64ToD (rn : Rat → Rat) (v : Int64) (invSFl : Rat) : Rat :=
  fmul64 rn (rn (v.toInt : Rat)) invSFl

/-- Unscale `PointI64` back to `PointQ` via binary64 rounding `rn` (`ScalePaths<double>`). -/
def unscalePointI64ToD (rn : Rat → Rat) (pt : PointI64) (invSFl : Rat) : PointQ :=
  ⟨unscaleCoordI64ToD rn pt.x invSFl, unscaleCoordI64ToD rn pt.y invSFl, 0⟩

/--
  FIX M1 (`clipper.minkowski.h` `MinkowskiSum` / `MinkowskiDiff` for `PathD`):
  Precision range guard matching `CheckPrecisionRange(decimal_places, error_code)`.
-/
def checkPrecisionRange (prec maxPrec : Int) : Bool :=
  decide (-maxPrec ≤ prec ∧ prec ≤ maxPrec)

/--
  End-to-end IEEE-754 binary64 quad pipeline matching `MinkowskiSum(PathD)` /
  `MinkowskiDiff(PathD)` (`clipper.minkowski.h:119-148`) before final `Union`.
-/
def minkowskiDQuads (rn : Rat → Rat) (pattern path : PathQ) (isSum isClosed : Bool)
    (decimalPlaces : Int) : List PathQ :=
  if !checkPrecisionRange decimalPlaces 8 then []
  else
    let sFl := rn (pow10Q decimalPlaces)
    match scalePathDToI64 rn pattern sFl, scalePathDToI64 rn path sFl with
    | some pat64, some path64 =>
      let quads64 := minkowskiQuadsI64 pat64 path64 isSum isClosed
      let invSFl := fdiv64 rn 1 sFl
      quads64.map fun q => q.map fun pt => unscalePointI64ToD rn pt invSFl
    | _, _ => []

/-! ### Export C-Array Serialization (`clipper.export.h`) -/

/-- Encode a single `Point64` into 2 (non-Z) or 3 (`USINGZ`) `Int` slots. -/
def encodePoint (useZ : Bool) (pt : Point64) : List Int :=
  if useZ then [pt.x, pt.y, pt.z] else [pt.x, pt.y]

/-- Encode a single `Path64` body (just vertex payload, without `[N, 0]` header). -/
def encodePoints (useZ : Bool) (pts : List Point64) : List Int :=
  pts.flatMap (encodePoint useZ)

/-- Encode a single non-empty path with its `[N, 0]` header (`CPath64` layout). -/
def encodeOneCPath (useZ : Bool) (pts : List Point64) : List Int :=
  (pts.length : Int) :: 0 :: encodePoints useZ pts

/-- Encode a list of paths into the `CPaths64` flat array `[A, C, path1..., pathC...]`. -/
def createCPaths64 (useZ : Bool) (paths : List (List Point64)) : List Int :=
  let nonEmpty := paths.filter (fun p => !p.isEmpty)
  let body := nonEmpty.flatMap (encodeOneCPath useZ)
  let totalLen : Int := 2 + body.length
  let cnt : Int := nonEmpty.length
  totalLen :: cnt :: body

/-- Decode `n` points from a flat `Int` list, returning `(decodedPoints, remainder)`. -/
def decodePoints (useZ : Bool) : Nat → List Int → Option (List Point64 × List Int)
  | 0, rest => some ([], rest)
  | n + 1, rest =>
    if useZ then
      match rest with
      | x :: y :: z :: tail =>
        match decodePoints true n tail with
        | some (pts, rem) => some (⟨x, y, z⟩ :: pts, rem)
        | none => none
      | _ => none
    else
      match rest with
      | x :: y :: tail =>
        match decodePoints false n tail with
        | some (pts, rem) => some (⟨x, y, 0⟩ :: pts, rem)
        | none => none
      | _ => none

/-- Decode `c` consecutive `CPath` blocks from a flat `Int` list. -/
def decodeCPathsBody (useZ : Bool) : Nat → List Int → Option (List (List Point64) × List Int)
  | 0, rest => some ([], rest)
  | c + 1, nInt :: _zero :: tail =>
    if nInt < 0 then none
    else
      match decodePoints useZ nInt.toNat tail with
      | some (pts, rem1) =>
        match decodeCPathsBody useZ c rem1 with
        | some (more, rem2) => some (pts :: more, rem2)
        | none => none
      | none => none
  | _ + 1, _ => none

/-- Faithful translation of `ConvertCPathsToPathsT` (`clipper.export.h:404-430`). -/
def convertCPaths64 (useZ : Bool) (arr : List Int) : Option (List (List Point64)) :=
  match arr with
  | _totalLen :: cntInt :: body =>
    if cntInt < 0 then none
    else
      match decodeCPathsBody useZ cntInt.toNat body with
      | some (paths, _) => some paths
      | none => none
  | _ => none

/-! ### Export `InflatePathsD` Arc Tolerance Scaling (Fix X1) -/

/--
  FIX X1 (`clipper.export.h` `InflatePathsD` / `InflatePathD`):
  Scale `arc_tolerance` by `scale` alongside `delta * scale` before passing to `ClipperOffset`,
  matching `clipper.h`'s `InflatePaths(PathsD, ...)`.
-/
def scaleArcTolerance (arcTol scale : Rat) : Rat :=
  arcTol * scale

end

end LeanQbe.T.Examples.Clipper2.Ref
