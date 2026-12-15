/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Clipper2.Ref.Core


/-!
  LeanQbe.T.Examples.Clipper2.Ref.Minkowski: Faithful Lean 4 reference model of:
  - `CPP/Clipper2Lib/include/clipper2/clipper.minkowski.h` (Fix M1)
  - `CPP/Clipper2Lib/include/clipper2/clipper.export.h` (C-array serialization, Fix X2)
  - `CPP/Clipper2Lib/include/clipper2/clipper.h` (`NearCollinear`, Fix X3)
  Strictly `[P-Ref]`-clean (`0` theorems/lemmas, `0` C0/Spec/Proof imports).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Clipper2.Ref

@[expose] public section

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
  `detail::Minkowski` (`clipper.minkowski.h:65-67`: `if (!IsPositive(quad)) std::reverse(...)`,
  where `IsPositive` checks `Area >= 0`, retaining zero-area degenerate quads).
-/
def orientMinkQuad (isSum : Bool) (pg pi qh qj : Point64) : Path64 :=
  let a := minkCombine isSum pg qh
  let b := minkCombine isSum pi qh
  let c := minkCombine isSum pi qj
  let d := minkCombine isSum pg qj
  let a2 := quadArea2 a b c d
  if a2 < 0 then #[d, c, b, a]
  else #[a, b, c, d]

/-- Faithful translation of `detail::Minkowski` (`clipper.minkowski.h:20-72`). -/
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

/-! ### Top-Level Utilities (`clipper.h`, Fix X3) -/

/-- Exact rational translation of fixed `NearCollinear` (`clipper.h:599-605`). -/
def nearCollinearQ (p1 p2 p3 : Point64) (sinSqMin : Rat) : Bool :=
  let d1 : Int := (p2.x - p1.x) * (p2.x - p1.x) + (p2.y - p1.y) * (p2.y - p1.y)
  let d2 : Int := (p3.x - p2.x) * (p3.x - p2.x) + (p3.y - p2.y) * (p3.y - p2.y)
  if d1 == 0 || d2 == 0 then true
  else
    let cp : Int := cross2 p1 p2 p3
    decide (((cp * cp : Int) : Rat) < sinSqMin * ((d1 * d2 : Int) : Rat))

/-! ### Export `InflatePathsD` Arc Tolerance Scaling & Precision Range Guard (Fix X1, M1) -/

/--
  FIX X1 (`clipper.export.h` `InflatePathsD` / `InflatePathD`):
  Scale `arc_tolerance` by `scale` alongside `delta * scale` before passing to `ClipperOffset`,
  matching `clipper.h`'s `InflatePaths(PathsD, ...)`.
-/
def scaleArcTolerance (arcTol scale : Rat) : Rat :=
  arcTol * scale

/--
  FIX M1 (`clipper.minkowski.h` `MinkowskiSum` / `MinkowskiDiff` for `PathD`):
  Precision range guard matching `CheckPrecisionRange(decimal_places, error_code)`.
-/
def checkPrecisionRange (prec maxPrec : Int) : Bool :=
  decide (-maxPrec ≤ prec ∧ prec ≤ maxPrec)

end

end LeanQbe.T.Examples.Clipper2.Ref
