/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Clipper2.Ref.Core
public import LeanQbe.T.Examples.Clipper2.Ref.CoreArith

/-!
  LeanQbe.T.Examples.Clipper2.Ref.CoreRobust: Strengthened pure reference models for the
  four `clipper.core.h` / `clipper.engine.cpp` robust-arithmetic algorithms:
  1. Multi-path shared 192-bit `Area(Paths64)` (`AccumulatePathArea2_192`) and origin-shifted
     192-bit `AreaTriangle` (`clipper.engine.cpp:337-347`).
  2. Per-axis `ScalePath` (`±1.0` exact fast-path vs binary64 scaling, `clipper.core.h:571-638`).
  3. Actual 8-step iterative Newton refinement loop in `RoundDivExact192`
     (`clipper.core.h:1347-1428`).
  4. Shewchuk error-free transformations (`TwoSum`, `TwoDiff`, `TwoProdFMA`, `GrowExpansion`)
     and `CrossProductSignExact` expansion core (`clipper.core.h:1179-1273`).
  Strictly `[P-Ref]`-clean (`0` theorems/lemmas, structurally recursive, `0` C0/Spec/Proof imports).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Clipper2.Ref

@[expose] public section

/-! ## 1. Multi-Path 192-Bit `Area(Paths64)` & Origin-Shifted 192-Bit `AreaTriangle` -/

/-- Exact 192-bit cross-product accumulation matching `detail::AccumulateCross192`. -/
def accumCross192 (acc : Int192Acc) (px py cx cy : Int64) : Int192Acc :=
  let p1 := multiplyInt64Portable px cy
  let p2 := multiplyInt64Portable py cx
  let acc1 := addInt128To192 acc p1.lo p1.hi
  let np2 := negInt128PartsBitwise p2
  addInt128To192 acc1 np2.lo np2.hi

/--
  Origin-shifted (`path[0]`) 192-bit path area accumulation into a shared `Int192Acc`,
  matching `detail::AccumulatePathArea2_192` (`clipper.core.h:1068-1082`).
-/
def accumPathArea2_192 (acc : Int192Acc) (path : Array PointI64) : Int192Acc :=
  let n := path.size
  if n < 3 then acc
  else
    let ox := path[0]!.x
    let oy := path[0]!.y
    (List.range (n - 2)).foldl (fun a k =>
      let i := k + 1
      accumCross192 a (path[i]!.x - ox) (path[i]!.y - oy)
        (path[i + 1]!.x - ox) (path[i + 1]!.y - oy)) acc

/-- Shared-accumulator multi-path 192-bit doubled area matching `Area(const Paths<int64_t>&)`. -/
def area2PathsI64_192Acc (paths : List (Array PointI64)) : Int192Acc :=
  paths.foldl accumPathArea2_192 {}

/-- Exact integer value of the shared 192-bit multi-path doubled area accumulator. -/
def area2PathsI64_192 (paths : List (Array PointI64)) : Int :=
  (area2PathsI64_192Acc paths).toInt

/-- Exact mathematical sum of `shoelace2` across a list of `PointI64` paths. -/
def pathsShoelace2 : List (Array PointI64) → Int
  | [] => 0
  | p :: ps => shoelace2 (p.map PointI64.toPoint64) + pathsShoelace2 ps

/-- Exact mathematical sum of `area2Spec` across a list of `PointI64` paths. -/
def pathsArea2Spec : List (Array PointI64) → Int
  | [] => 0
  | p :: ps => area2Spec (p.map PointI64.toPoint64) + pathsArea2Spec ps

/-- Total vertex count across a list of `PointI64` paths. -/
def pathsVertCount : List (Array PointI64) → Nat
  | [] => 0
  | p :: ps => p.size + pathsVertCount ps

/--
  Origin-shifted (`a`) 192-bit doubled triangle area matching `AreaTriangle`
  (`clipper.engine.cpp:337-347`).
-/
def areaTriangleI64_192 (a b c : PointI64) : Int :=
  (accumCross192 {} (b.x - a.x) (b.y - a.y) (c.x - a.x) (c.y - a.y)).toInt

/-! ## 2. Per-Axis `ScalePointI64` (`±1.0` Exact Fast-Path vs Binary64 Scaling) -/

/--
  Per-axis `int64_t` scaling matching `ScaleCoordToInt64Ok` + `scale_axis`
  (`clipper.core.h:548-626`): preserves `v` / `-v` with zero error when `s = ±1`,
  otherwise delegates to binary64 `scaleCoordDToI64`.
-/
def scaleAxisI64 (rn : Rat → Rat) (v : Int64) (s : Rat) : Option Int64 :=
  if s == 1 then
    if decide (MIN_COORD ≤ v.toInt) && decide (v.toInt ≤ MAX_COORD) then some v else none
  else if s == -1 then
    if decide (MIN_COORD ≤ v.toInt) && decide (v.toInt ≤ MAX_COORD) then some (-v) else none
  else
    scaleCoordDToI64 rn (v.toInt : Rat) s

/-- Per-axis `PointI64` scaling matching `ScalePath<int64_t, int64_t>` (`clipper.core.h:606`). -/
def scalePointI64PerAxis (rn : Rat → Rat) (pt : PointI64) (sx sy : Rat) : Option PointI64 :=
  match scaleAxisI64 rn pt.x sx, scaleAxisI64 rn pt.y sy with
  | some x', some y' => some { x := x', y := y', z := pt.z }
  | _, _ => none

/-! ## 3. Exact C++ `RoundDivExact192` 8-Step Iterative Newton Refinement Loop -/

/--
  Structurally recursive model of the C++ `RoundDivExact192` iterative refinement loop
  (`clipper.core.h:1369-1426`):
  - Terminates immediately when `rem = N - q * D` satisfies `rem = 0`, `2 * |rem| < D`,
    `2 * |rem| = D` (with exact round-to-nearest-even tie-breaking), or `|rem| < D` (`±1` step).
  - Otherwise updates `q ← q + stepEst rem D` (clamping `0` to `±1`, matching C++ `std::max`).
-/
def roundDivExact192NewtonLoop (stepEst : Int → Int → Int) (N D : Int) : Nat → Int → Int
  | 0, q => q
  | fuel + 1, q =>
    let rem := N - q * D
    if rem == 0 then q
    else
      let absRem : Int := rem.natAbs
      if 2 * absRem < D then q
      else if 2 * absRem == D then
        let qLo := if rem > 0 then q else q - 1
        if qLo % 2 == 0 then qLo else qLo + 1
      else if absRem < D then
        if rem > 0 then q + 1 else q - 1
      else
        let s := stepEst rem D
        let step := if s == 0 then (if rem > 0 then 1 else -1) else s
        roundDivExact192NewtonLoop stepEst N D fuel (q + step)

/-- Binary64 quotient step estimator `roundEven(rn (rem / D))`. -/
def f64NewtonStepEst (rn : Rat → Rat) (rem D : Int) : Int :=
  roundEvenRat (rn ((rem : Rat) / (D : Rat)))

/-- Full 8-step C++ `RoundDivExact192` Newton solver seeded and stepped by IEEE-754 binary64. -/
def roundDivExact192NewtonF64 (rn : Rat → Rat) (N D : Int) : Int :=
  roundDivExact192NewtonLoop (f64NewtonStepEst rn) N D 8 (f64NewtonStepEst rn N D)

/-! ## 4. IEEE-754 Nearest Binary64 Contract & Shewchuk Error-Free Transformations -/

/-- Exact rational power of two `2^e` for any integer exponent `e : Int`. -/
def pow2Int (e : Int) : Rat :=
  if e ≥ 0 then ((2^e.toNat : Nat) : Rat)
  else (1 : Rat) / ((2^(-e).toNat : Nat) : Rat)

/-- Binary64 ULP-exponent search loop (`-1074 ≤ e ≤ 971`, matching IEEE-754 `p = 53`). -/
def b64ExpLoop (q : Rat) : Nat → Int
  | 0 => -1074
  | k + 1 =>
    let e : Int := (k + 1 : Int) - 1074
    if pow2Int (e + 52) ≤ q then e else b64ExpLoop q k

/-- Canonical binary64 ULP exponent `e ∈ [-1074, 971]` of a finite rational `q`. -/
def b64Exp (q : Rat) : Int :=
  if q == 0 then -1074 else b64ExpLoop (ratAbs q) 2045

/--
  Universal IEEE-754 binary64 round-to-nearest contract:
  every finite rational `|q| ≤ f64MaxFinite` rounds to a binary64 integer multiple of
  `2^(b64Exp q)` within `(1/2) * 2^(b64Exp q)`, with odd symmetry `rn (-q) = -rn q`.
  Implies `err_bound`, `exact_int`, `zero_eq`, exactness on all `IsBinary64Val`, and
  nearest-point optimality; constructively inhabited in `Proofs/CoreRobustMath.lean`.
-/
structure IsIEEE64Nearest (rn : Rat → Rat) : Prop where
  val_b64 : ∀ q : Rat, ratAbs q ≤ f64MaxFinite → IsBinary64Val (rn q)
  binade  : ∀ q : Rat, ratAbs q ≤ f64MaxFinite →
    ∃ k : Int, rn q = (k : Rat) * pow2Int (b64Exp q) ∧
      ratAbs (rn q - q) ≤ (1 : Rat) / 2 * pow2Int (b64Exp q)
  neg_sym : ∀ q : Rat, rn (-q) = -rn q

/-- Knuth's 6-operation error-free `TwoSum` (`clipper.core.h:1244-1246`). -/
def twoSum (rn : Rat → Rat) (a b : Rat) : Rat × Rat :=
  let s := fadd64 rn a b
  let bVirt := fsub64 rn s a
  let aVirt := fsub64 rn s bVirt
  let bRound := fsub64 rn b bVirt
  let aRound := fsub64 rn a aVirt
  (s, fadd64 rn aRound bRound)

/-- Knuth/Shewchuk 6-operation error-free `TwoDiff` (`clipper.core.h:1188-1193`). -/
def twoDiff (rn : Rat → Rat) (p q : Rat) : Rat × Rat :=
  let s := fsub64 rn p q
  let qVirt := fsub64 rn p s
  let err := fadd64 rn (fsub64 rn p (fadd64 rn s qVirt)) (fsub64 rn qVirt q)
  (s, err)

/-- FMA-based error-free `TwoProd` (`clipper.core.h:1261-1266`). -/
def twoProdFMA (rn : Rat → Rat) (a b : Rat) : Rat × Rat :=
  let p := fmul64 rn a b
  let err := rn (a * b - p)
  (p, err)

/-- Shewchuk `Grow-Expansion` with zero elimination (`clipper.core.h:1238-1255`). -/
def growExpansion (rn : Rat → Rat) : List Rat → Rat → List Rat
  | [], b => if b == 0 then [] else [b]
  | h :: t, b =>
    let (s, err) := twoSum rn b h
    let rest := growExpansion rn t s
    if err == 0 then rest else err :: rest

/-- Exact rational sum of a Shewchuk expansion list. -/
def expSum : List Rat → Rat
  | [] => 0
  | h :: t => h + expSum t

/-- Exact rational sign `∈ {-1, 0, 1}`. -/
def triSignRat (q : Rat) : Int :=
  if q > 0 then 1 else if q < 0 then -1 else 0

/-- Expansion sign extraction from the most-significant component (`sum[len - 1]`). -/
def expSignLast : List Rat → Int
  | [] => 0
  | [x] => triSignRat x
  | _ :: y :: ys => expSignLast (y :: ys)

/-- Grow an expansion by the FMA-split product `(p, err) = twoProdFMA rn x y`. -/
def growProdFMA (rn : Rat → Rat) (e : List Rat) (x y : Rat) : List Rat :=
  let (p, err) := twoProdFMA rn x y
  growExpansion rn (growExpansion rn e p) err

/--
  Faithful Shewchuk expansion core of `CrossProductSignExact` (`clipper.core.h:1188-1273`):
  splits all 4 differences via `twoDiff`, accumulates all 8 FMA-split cross products via
  `growExpansion`, and extracts the sign from the most-significant component `sum[len - 1]`.
-/
def crossProductSignExactExpansion (rn : Rat → Rat)
    (ax ay bx by_ cx cy dx dy : Rat) : Int :=
  let (ux0, ux1) := twoDiff rn bx ax
  let (uy0, uy1) := twoDiff rn by_ ay
  let (vx0, vx1) := twoDiff rn dx cx
  let (vy0, vy1) := twoDiff rn dy cy
  let e0 : List Rat := []
  let e1 := growProdFMA rn (growProdFMA rn e0 ux0 vy0) (-uy0) vx0
  let e2 := growProdFMA rn (growProdFMA rn e1 ux0 vy1) (-uy0) vx1
  let e3 := growProdFMA rn (growProdFMA rn e2 ux1 vy0) (-uy1) vx0
  let e4 := growProdFMA rn (growProdFMA rn e3 ux1 vy1) (-uy1) vx1
  expSignLast e4

end

end LeanQbe.T.Examples.Clipper2.Ref
