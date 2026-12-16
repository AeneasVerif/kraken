/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Clipper2.Ref.Core

/-!
  LeanQbe.T.Examples.Clipper2.Ref.CoreArith: Fixed-width `Int64`, `Int128Parts`, `SignedInt128`,
  `UInt192`, `BigInt256`, and IEEE-754 binary64 (`F64`) reference models faithfully translating
  `clipper.core.h` and `clipper.triangulation.cpp`.
  Strictly `[P-Ref]`-clean (`0` theorems/lemmas, `0` C0/Spec/Proof imports).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Clipper2.Ref

@[expose] public section

/-! ## 1. Fixed-width `Int64` points, UB-free difference predicate, and `Int128Parts` -/

structure PointI64 where
  x : Int64
  y : Int64
  z : Int64 := 0
  deriving DecidableEq, Inhabited

def PointI64.toPoint64 (p : PointI64) : Point64 :=
  { x := p.x.toInt, y := p.y.toInt, z := p.z.toInt }

def Point64.toPointI64 (p : Point64) : PointI64 :=
  { x := Int64.ofInt p.x, y := Int64.ofInt p.y, z := Int64.ofInt p.z }

def ValidI64 (p : PointI64) : Prop :=
  ValidCoord p.x.toInt ∧ ValidCoord p.y.toInt

def noInt64SubOverflow (a b : Int64) : Prop :=
  -(2^63 : Int) ≤ a.toInt - b.toInt ∧ a.toInt - b.toInt < (2^63 : Int)

def noInt64AddOverflow (a b : Int64) : Prop :=
  -(2^63 : Int) ≤ a.toInt + b.toInt ∧ a.toInt + b.toInt < (2^63 : Int)

/-- Two's-complement signed 128-bit pair matching `struct Int128Parts` (`clipper.core.h`). -/
structure Int128Parts where
  hi : Int64
  lo : UInt64
  deriving Inhabited

def Int128Parts.toInt (r : Int128Parts) : Int :=
  r.hi.toInt * (2^64 : Int) + (r.lo.toNat : Int)

/-- Unsigned magnitude of any `Int64`, safe even for `INT64_MIN` (`-2^63`). -/
def i64AbsU64 (a : Int64) : UInt64 :=
  if a < 0 then (0 : UInt64) - a.toUInt64 else a.toUInt64

/-- Exact bit-level model of `MultiplyInt64` (`clipper.core.h` portable path). -/
def multiplyInt64Portable (a b : Int64) : Int128Parts :=
  let neg := (a < 0) != (b < 0)
  let prod := multiplyUInt64 (i64AbsU64 a) (i64AbsU64 b)
  if neg then
    let lo := (0 : UInt64) - prod.lo
    let borrow : UInt64 := if prod.lo == 0 then 0 else 1
    let hiU : UInt64 := (0 : UInt64) - prod.hi - borrow
    { hi := hiU.toInt64, lo := lo }
  else
    { hi := prod.hi.toInt64, lo := prod.lo }

/-- Exact bit-level model of `CompareProducts` (`clipper.core.h` portable path). -/
def compareProductsI64 (a b c d : Int64) : Int :=
  let ab := multiplyInt64Portable a b
  let cd := multiplyInt64Portable c d
  if ab.hi > cd.hi then 1
  else if ab.hi < cd.hi then -1
  else if ab.lo > cd.lo then 1
  else if ab.lo < cd.lo then -1
  else 0

def crossProductSignI64 (p1 p2 p3 : PointI64) : Int :=
  compareProductsI64 (p2.x - p1.x) (p3.y - p2.y) (p2.y - p1.y) (p3.x - p2.x)

def dotProductSignI64 (p1 p2 p3 : PointI64) : Int :=
  compareProductsI64 (p2.x - p1.x) (p3.x - p2.x) (p1.y - p2.y) (p3.y - p2.y)

def isCollinearI64 (p1 p2 p3 : PointI64) : Bool :=
  crossProductSignI64 p1 p2 p3 == 0

def segmentsIntersectI64 (a b c d : PointI64) (inclusive : Bool) : Bool :=
  let s1 := crossProductSignI64 a b c
  let s2 := crossProductSignI64 a b d
  if inclusive then
    if (s1 == 0 && s2 == 0) || s1 * s2 > 0 then false
    else
      let s3 := crossProductSignI64 c d a
      let s4 := crossProductSignI64 c d b
      !(s3 == 0 && s4 == 0) && s3 * s4 ≤ 0
  else
    if s1 * s2 ≥ 0 then false
    else
      let s3 := crossProductSignI64 c d a
      let s4 := crossProductSignI64 c d b
      s3 * s4 < 0

def findFirstNotYI64Loop (pt : PointI64) (polygon : Array PointI64) : Nat → Nat → Nat
  | 0, _ => polygon.size
  | rem + 1, i =>
    if h : i < polygon.size then
      if polygon[i].y == pt.y then findFirstNotYI64Loop pt polygon rem (i + 1)
      else i
    else polygon.size

def findFirstNotYI64 (pt : PointI64) (polygon : Array PointI64) (i : Nat) : Nat :=
  findFirstNotYI64Loop pt polygon (polygon.size - i) i

def pipScanI64 (pt : PointI64) (polygon : Array PointI64) (first : Nat) :
    Nat → Bool → Bool → (Option PointInPolygonResult × Bool × Bool)
  | 0, isAbove, val => (none, isAbove, val)
  | rem + 1, isAbove, val =>
    let n := polygon.size
    let step := (n - 1) - (rem + 1)
    let curr := polygon[(first + 1 + step) % n]!
    let prev := polygon[(first + step) % n]!
    if (isAbove && decide (curr.y < pt.y)) || (!isAbove && decide (curr.y > pt.y)) then
      pipScanI64 pt polygon first rem isAbove val
    else if curr.y == pt.y then
      let onHorz := curr.y == prev.y && (decide (pt.x < prev.x) != decide (pt.x < curr.x))
      if curr.x == pt.x || onHorz then (some .isOn, isAbove, val)
      else pipScanI64 pt polygon first rem isAbove val
    else if decide (pt.x < curr.x) && decide (pt.x < prev.x) then
      pipScanI64 pt polygon first rem (!isAbove) val
    else if decide (pt.x > prev.x) && decide (pt.x > curr.x) then
      pipScanI64 pt polygon first rem (!isAbove) (!val)
    else
      let d := crossProductSignI64 prev curr pt
      if d == 0 then (some .isOn, isAbove, val)
      else
        let val' := if decide (d < 0) == isAbove then !val else val
        pipScanI64 pt polygon first rem (!isAbove) val'

def pointInPolygonI64 (pt : PointI64) (polygon : Array PointI64) : PointInPolygonResult :=
  let n := polygon.size
  if n < 3 then .isOutside
  else
    let first := findFirstNotYI64 pt polygon 0
    if first == n then .isOutside
    else
      let startingAbove : Bool := decide (polygon[first]!.y < pt.y)
      let (res, isAbove, val) := pipScanI64 pt polygon first (n - 1) startingAbove false
      match res with
      | some r => r
      | none =>
        if isAbove != startingAbove then
          let curr := polygon[first]!
          let prev := polygon[(first + n - 1) % n]!
          let d := crossProductSignI64 prev curr pt
          if d == 0 then .isOn
          else
            let val' := if decide (d < 0) == isAbove then !val else val
            if val' then .isInside else .isOutside
        else if val then .isInside else .isOutside

/-! ## 2. Exact `SignedInt128`, `UInt192`, `RoundDivExact192/128By64`, and `PerpDistLeHalfExact` -/

/-- Sign-magnitude 128-bit integer matching `detail::SignedInt128` (`clipper.core.h:1244`). -/
structure SignedInt128 where
  lo : UInt64 := 0
  hi : UInt64 := 0
  sign : Int := 0
  deriving Inhabited

def SignedInt128.magNat (a : SignedInt128) : Nat :=
  a.hi.toNat * 2^64 + a.lo.toNat

def SignedInt128.toInt (a : SignedInt128) : Int :=
  a.sign * (a.magNat : Int)

def cmpUInt128 (alo ahi blo bhi : UInt64) : Int :=
  if ahi != bhi then if ahi < bhi then -1 else 1
  else if alo != blo then if alo < blo then -1 else 1
  else 0

def mulSigned64 (a b : Int64) : SignedInt128 :=
  if a == 0 || b == 0 then { lo := 0, hi := 0, sign := 0 }
  else
    let s : Int := if (a < 0) != (b < 0) then -1 else 1
    let p := multiplyUInt64 (i64AbsU64 a) (i64AbsU64 b)
    { lo := p.lo, hi := p.hi, sign := s }

def subSigned128 (a b : SignedInt128) : SignedInt128 :=
  if b.sign == 0 then a
  else if a.sign == 0 then { lo := b.lo, hi := b.hi, sign := -b.sign }
  else if a.sign != b.sign then
    let lo := a.lo + b.lo
    let hi := a.hi + b.hi + (if lo < a.lo then 1 else 0)
    { lo := lo, hi := hi, sign := a.sign }
  else
    let cmp := cmpUInt128 a.lo a.hi b.lo b.hi
    if cmp == 0 then { lo := 0, hi := 0, sign := 0 }
    else if cmp > 0 then
      let lo := a.lo - b.lo
      let hi := a.hi - b.hi - (if a.lo < b.lo then 1 else 0)
      { lo := lo, hi := hi, sign := a.sign }
    else
      let lo := b.lo - a.lo
      let hi := b.hi - a.hi - (if b.lo < a.lo then 1 else 0)
      { lo := lo, hi := hi, sign := -a.sign }

/-- 3-limb 192-bit unsigned integer matching `Mul128x64` (`clipper.core.h:1290`). -/
structure UInt192 where
  w0 : UInt64 := 0
  w1 : UInt64 := 0
  w2 : UInt64 := 0
  deriving Inhabited

def UInt192.toNat (u : UInt192) : Nat :=
  u.w2.toNat * 2^128 + u.w1.toNat * 2^64 + u.w0.toNat

def mul128x64 (lo hi k : UInt64) : UInt192 :=
  let p0 := multiplyUInt64 lo k
  let p1 := multiplyUInt64 hi k
  let w1 := p0.hi + p1.lo
  let w2 := p1.hi + (if w1 < p0.hi then 1 else 0)
  { w0 := p0.lo, w1 := w1, w2 := w2 }

/--
  Exact 192-bit / 128-bit round-to-nearest-even of `(num * delta) / den` relative to `base`,
  matching the exact postcondition of `detail::RoundDivExact192` (`clipper.core.h:1302-1383`).
-/
def roundDivExact192 (base : Int64) (nlo nhi : UInt64) (delta : Int64) (dlo dhi : UInt64) : Int64 :=
  if delta == 0 then 0
  else
    let neg := delta < 0
    let ud := i64AbsU64 delta
    let prodNat := (mul128x64 nlo nhi ud).toNat
    let denNat := dhi.toNat * 2^64 + dlo.toNat
    if denNat == 0 then 0
    else
      let q0 := prodNat / denNat
      let rem := prodNat % denNat
      let qFin :=
        if 2 * rem < denNat then q0
        else if 2 * rem > denNat then q0 + 1
        else
          let vLo := base.toInt + (if neg then -(q0 : Int) else (q0 : Int))
          if vLo % 2 == 0 then q0 else q0 + 1
      let offInt : Int := if neg then -(qFin : Int) else (qFin : Int)
      Int64.ofInt offInt

/--
  Exact 128-bit / 64-bit round-to-nearest-even of `(a * b) / c` relative to `base`,
  matching `detail::RoundDivExact128By64` (`clipper.core.h:1387-1417`).
-/
def roundDivExact128By64 (base a b c : Int64) : Int64 :=
  if a == 0 || b == 0 || c == 0 then 0
  else
    let neg := ((a < 0) != (b < 0)) != (c < 0)
    let prod := multiplyUInt64 (i64AbsU64 a) (i64AbsU64 b)
    let prodNat := prod.hi.toNat * 2^64 + prod.lo.toNat
    let ucNat := (i64AbsU64 c).toNat
    let q0 := prodNat / ucNat
    let rem := prodNat % ucNat
    let qFin :=
      if 2 * rem > ucNat then q0 + 1
      else if 2 * rem == ucNat then
        let vLo := base.toInt + (if neg then -(q0 : Int) else (q0 : Int))
        if vLo % 2 != 0 then q0 + 1 else q0
      else q0
    Int64.ofInt (if neg then -(qFin : Int) else (qFin : Int))

/-- Exact 128-bit perpendicular-distance check matching `detail::PerpDistLeHalfExact`. -/
def perpDistLeHalfExactI64 (px py ox oy dx dy : Int64) : Bool :=
  let cr := subSigned128 (mulSigned64 dx (py - oy)) (mulSigned64 dy (px - ox))
  if cr.sign == 0 then true
  else if cr.hi != 0 || cr.lo ≥ ((1 : UInt64) <<< 62) then false
  else
    let twoCr := cr.lo <<< 1
    let lhs := multiplyUInt64 twoCr twoCr
    let x2 := multiplyUInt64 (i64AbsU64 dx) (i64AbsU64 dx)
    let y2 := multiplyUInt64 (i64AbsU64 dy) (i64AbsU64 dy)
    let rlo := x2.lo + y2.lo
    let rhi := x2.hi + y2.hi + (if rlo < x2.lo then 1 else 0)
    cmpUInt128 lhs.lo lhs.hi rlo rhi ≤ 0

def canonicalizeSegI64 (a b : PointI64) : PointI64 × PointI64 :=
  if b.y > a.y || (b.y == a.y && b.x < a.x) then (b, a) else (a, b)

/-- Fixed-width 128/192-bit `GetLineIntersectPt` (exact path, `clipper.core.h:1500-1519`). -/
def getLineIntersectPtI64_192 (s1a s1b s2a s2b : PointI64) : Option PointI64 :=
  let (ln1a, ln1b) := canonicalizeSegI64 s1a s1b
  let (ln2a, ln2b) := canonicalizeSegI64 s2a s2b
  let dx1 := ln1b.x - ln1a.x
  let dy1 := ln1b.y - ln1a.y
  let dx2 := ln2b.x - ln2a.x
  let dy2 := ln2b.y - ln2a.y
  let d12x := ln1a.x - ln2a.x
  let d12y := ln1a.y - ln2a.y
  let det0 := subSigned128 (mulSigned64 dy1 dx2) (mulSigned64 dy2 dx1)
  if det0.sign == 0 then none
  else
    let num0 := subSigned128 (mulSigned64 d12x dy2) (mulSigned64 d12y dx2)
    let det := if det0.sign < 0 then { det0 with sign := 1 } else det0
    let num := if det0.sign < 0 then { num0 with sign := -num0.sign } else num0
    if num.sign ≤ 0 then some { ln1a with z := 0 }
    else if cmpUInt128 num.lo num.hi det.lo det.hi ≥ 0 then some { ln1b with z := 0 }
    else
      let ox := roundDivExact192 ln1a.x num.lo num.hi dx1 det.lo det.hi
      let oy := roundDivExact192 ln1a.y num.lo num.hi dy1 det.lo det.hi
      some { x := ln1a.x + ox, y := ln1a.y + oy, z := 0 }

/-- Exact 3-limb signed two's-complement 192-bit accumulator matching `Area<int64_t>`. -/
structure Int192Acc where
  s0 : UInt64 := 0
  s1 : UInt64 := 0
  s2 : Int64 := 0
  deriving Inhabited

def Int192Acc.toInt (a : Int192Acc) : Int :=
  a.s2.toInt * (2^128 : Int) + (a.s1.toNat : Int) * (2^64 : Int) + (a.s0.toNat : Int)

def addInt128To192 (acc : Int192Acc) (lo : UInt64) (hi : Int64) : Int192Acc :=
  let n0 := acc.s0 + lo
  let c0 : UInt64 := if n0 < acc.s0 then 1 else 0
  let uhi := hi.toUInt64
  let t1 := acc.s1 + uhi
  let c1a : UInt64 := if t1 < acc.s1 then 1 else 0
  let n1 := t1 + c0
  let c1b : UInt64 := if n1 < t1 then 1 else 0
  let sext : Int64 := if hi < 0 then -1 else 0
  let carry : Int64 := (c1a + c1b).toInt64
  { s0 := n0, s1 := n1, s2 := acc.s2 + sext + carry }

def negInt128PartsBitwise (p : Int128Parts) : Int128Parts :=
  let negLo := (~~~ p.lo) + 1
  let c0 : UInt64 := if negLo == 0 then 1 else 0
  let negHi : Int64 := ((~~~ p.hi.toUInt64) + c0).toInt64
  { hi := negHi, lo := negLo }

/-- Exact `path[0]`-shifted 192-bit accumulator matching `Area<int64_t>` (`clipper.core.h`). -/
def area2I64_192Acc (path : Array PointI64) : Int192Acc :=
  let n := path.size
  if n < 3 then {}
  else
    let ox := path[0]!.x
    let oy := path[0]!.y
    (List.range (n - 2)).foldl (fun acc k =>
      let i := k + 1
      let px := path[i]!.x - ox
      let py := path[i]!.y - oy
      let cx := path[i + 1]!.x - ox
      let cy := path[i + 1]!.y - oy
      let p1 := multiplyInt64Portable px cy
      let p2 := multiplyInt64Portable py cx
      let acc1 := addInt128To192 acc p1.lo p1.hi
      let np2 := negInt128PartsBitwise p2
      addInt128To192 acc1 np2.lo np2.hi) {}

def area2I64_192 (path : Array PointI64) : Int :=
  (area2I64_192Acc path).toInt

/-! ## 3. Exact 256-bit `BigInt256` & 128-bit `DistSqrU128` (`clipper.triangulation.cpp`) -/

/-- Exact 4-limb sign-magnitude 256-bit integer matching `struct BigInt256` in Triangulation. -/
structure BigInt256 where
  w0 : UInt64 := 0
  w1 : UInt64 := 0
  w2 : UInt64 := 0
  w3 : UInt64 := 0
  neg : Bool := false
  deriving Inhabited

def BigInt256.magNat (a : BigInt256) : Nat :=
  a.w3.toNat * 2^192 + a.w2.toNat * 2^128 + a.w1.toNat * 2^64 + a.w0.toNat

def BigInt256.toInt (a : BigInt256) : Int :=
  if a.neg then -(a.magNat : Int) else (a.magNat : Int)

def BigInt256.isZero (a : BigInt256) : Bool :=
  (a.w0 ||| a.w1 ||| a.w2 ||| a.w3) == 0

def BigInt256.fromInt64 (v : Int64) : BigInt256 :=
  { w0 := i64AbsU64 v, w1 := 0, w2 := 0, w3 := 0, neg := v < 0 }

def BigInt256.cmpMag (a b : BigInt256) : Int :=
  if a.w3 != b.w3 then if a.w3 > b.w3 then 1 else -1
  else if a.w2 != b.w2 then if a.w2 > b.w2 then 1 else -1
  else if a.w1 != b.w1 then if a.w1 > b.w1 then 1 else -1
  else if a.w0 != b.w0 then if a.w0 > b.w0 then 1 else -1
  else 0

def BigInt256.addMag (a b : BigInt256) : BigInt256 :=
  let s0a := a.w0 + b.w0; let c0 : UInt64 := if s0a < a.w0 then 1 else 0
  let s1a := a.w1 + b.w1; let c1a : UInt64 := if s1a < a.w1 then 1 else 0
  let s1b := s1a + c0; let c1b : UInt64 := if s1b < s1a then 1 else 0
  let c1 := c1a + c1b
  let s2a := a.w2 + b.w2; let c2a : UInt64 := if s2a < a.w2 then 1 else 0
  let s2b := s2a + c1; let c2b : UInt64 := if s2b < s2a then 1 else 0
  let c2 := c2a + c2b
  let s3 := a.w3 + b.w3 + c2
  { w0 := s0a, w1 := s1b, w2 := s2b, w3 := s3, neg := false }

def BigInt256.subMag (a b : BigInt256) : BigInt256 :=
  let d0 := a.w0 - b.w0; let b0 : UInt64 := if a.w0 < b.w0 then 1 else 0
  let d1a := a.w1 - b.w1; let b1a : UInt64 := if a.w1 < b.w1 then 1 else 0
  let d1 := d1a - b0; let b1b : UInt64 := if d1a < b0 then 1 else 0
  let b1 := b1a + b1b
  let d2a := a.w2 - b.w2; let b2a : UInt64 := if a.w2 < b.w2 then 1 else 0
  let d2 := d2a - b1; let b2b : UInt64 := if d2a < b1 then 1 else 0
  let b2 := b2a + b2b
  let d3 := a.w3 - b.w3 - b2
  { w0 := d0, w1 := d1, w2 := d2, w3 := d3, neg := false }

def BigInt256.add (a b : BigInt256) : BigInt256 :=
  if a.neg == b.neg then
    let r := BigInt256.addMag a b
    { r with neg := a.neg && !r.isZero }
  else
    let c := BigInt256.cmpMag a b
    if c == 0 then {}
    else if c > 0 then { BigInt256.subMag a b with neg := a.neg }
    else { BigInt256.subMag b a with neg := b.neg }

def BigInt256.sub (a b : BigInt256) : BigInt256 :=
  let nb := if b.isZero then b else { b with neg := !b.neg }
  BigInt256.add a nb

def BigInt256.getLimb (a : BigInt256) : Nat → UInt64
  | 0 => a.w0
  | 1 => a.w1
  | 2 => a.w2
  | _ => a.w3

def BigInt256.setLimb (a : BigInt256) (idx : Nat) (v : UInt64) : BigInt256 :=
  match idx with
  | 0 => { a with w0 := v }
  | 1 => { a with w1 := v }
  | 2 => { a with w2 := v }
  | _ => { a with w3 := v }

def BigInt256.mulRowLoop (b : BigInt256) (i : Nat) (ai : UInt64) :
    Nat → Nat → UInt64 → BigInt256 → BigInt256
  | 0, _, _, acc => acc
  | rem + 1, j, carry, acc =>
    let p := multiplyUInt64 ai (b.getLimb j)
    let cur := acc.getLimb (i + j)
    let s1 := cur + p.lo
    let c1 : UInt64 := if s1 < cur then 1 else 0
    let s2 := s1 + carry
    let c2 : UInt64 := if s2 < s1 then 1 else 0
    let acc' := acc.setLimb (i + j) s2
    let carry' := p.hi + c1 + c2
    BigInt256.mulRowLoop b i ai rem (j + 1) carry' acc'

def BigInt256.mulRow (a b : BigInt256) (i : Nat) (r : BigInt256) : BigInt256 :=
  let ai := a.getLimb i
  if ai == 0 then r
  else BigInt256.mulRowLoop b i ai (4 - i) 0 0 r

def BigInt256.mul (a b : BigInt256) : BigInt256 :=
  if a.isZero || b.isZero then {}
  else
    let r0 := BigInt256.mulRow a b 0 {}
    let r1 := BigInt256.mulRow a b 1 r0
    let r2 := BigInt256.mulRow a b 2 r1
    let r3 := BigInt256.mulRow a b 3 r2
    { r3 with neg := (a.neg != b.neg) && !r3.isZero }

def BigInt256.sign (a : BigInt256) : Int :=
  if a.isZero then 0 else if a.neg then -1 else 1

/-- Exact 128-bit squared distance matching `DistSqrU128` (`clipper.triangulation.cpp`). -/
def distSqrU128 (a b : PointI64) : UInt128Struct :=
  let ux := i64AbsU64 (b.x - a.x)
  let uy := i64AbsU64 (b.y - a.y)
  let px := multiplyUInt64 ux ux
  let py := multiplyUInt64 uy uy
  let lo := px.lo + py.lo
  let hi := px.hi + py.hi + (if lo < px.lo then 1 else 0)
  { lo := lo, hi := hi }

/-- Exact 256-bit point-to-segment distance `≤ 1` matching `DistSqPointSegLeOne`. -/
def distSqPointSegLeOne256 (pt a b : PointI64) : Bool :=
  let dx := b.x - a.x
  let dy := b.y - a.y
  if dx == 0 && dy == 0 then
    let d2 := distSqrU128 pt a
    d2.hi == 0 && d2.lo ≤ 1
  else
    let ax := pt.x - a.x
    let ay := pt.y - a.y
    let qNum := BigInt256.add
      (BigInt256.mul (BigInt256.fromInt64 ax) (BigInt256.fromInt64 dx))
      (BigInt256.mul (BigInt256.fromInt64 ay) (BigInt256.fromInt64 dy))
    if qNum.sign ≤ 0 then
      let d2 := distSqrU128 pt a
      d2.hi == 0 && d2.lo ≤ 1
    else
      let lenSq := BigInt256.add
        (BigInt256.mul (BigInt256.fromInt64 dx) (BigInt256.fromInt64 dx))
        (BigInt256.mul (BigInt256.fromInt64 dy) (BigInt256.fromInt64 dy))
      if (BigInt256.sub qNum lenSq).sign ≥ 0 then
        let d2 := distSqrU128 pt b
        d2.hi == 0 && d2.lo ≤ 1
      else
        let cross := BigInt256.sub
          (BigInt256.mul (BigInt256.fromInt64 ax) (BigInt256.fromInt64 dy))
          (BigInt256.mul (BigInt256.fromInt64 dx) (BigInt256.fromInt64 ay))
        let crossSq := BigInt256.mul cross cross
        (BigInt256.sub crossSq lenSq).sign ≤ 0

/-! ## 4. IEEE-754 Binary64 (`double`) Rounding Specification (Pure `Init`, 0 Extra Axioms) -/

/-- Rational absolute value. -/
def ratAbs (q : Rat) : Rat := if q < 0 then -q else q

/-- Binary64 unit roundoff `u = 2^(-53)` (`FE_TONEAREST`, `p = 53`). -/
def f64Eps : Rat := (1 : Rat) / ((2^53 : Nat) : Rat)

/-- Binary64 minimum normal positive magnitude `2^(-1022)`. -/
def f64MinNormal : Rat := (1 : Rat) / ((2^1022 : Nat) : Rat)

/-- Binary64 subnormal half-ULP bound `2^(-1075)`. -/
def f64SubnormalHalfUlp : Rat := (1 : Rat) / ((2^1075 : Nat) : Rat)

/-- Binary64 maximum finite value `(2^53 - 1) * 2^971`. -/
def f64MaxFinite : Rat := ((2^53 - 1 : Nat) : Rat) * ((2^971 : Nat) : Rat)

/-- Exact IEEE-754 binary64 (`double`) finite value set (`p = 53, emin = -1022, emax = 1023`). -/
def IsBinary64Val (v : Rat) : Prop :=
  ∃ m : Int, ∃ e : Int, m.natAbs < 2^53 ∧ -1074 ≤ e ∧ e ≤ 971 ∧
    v = if e ≥ 0 then (m : Rat) * ((2^e.toNat : Nat) : Rat)
        else (m : Rat) / ((2^(-e).toNat : Nat) : Rat)

/--
  Universal IEEE-754 binary64 (`double`, round-to-nearest-even, no FMA) rounding contract:
  Any compliant hardware/software rounding function `rn : Rat → Rat` satisfies:
  (0) Output is a representable finite binary64 value whenever `|q| ≤ DBL_MAX`;
  (1) Relative+subnormal error bound `|rn q - q| ≤ 2^(-53) * |q| + 2^(-1075)` for `|q| ≤ DBL_MAX`;
  (2) Exactness on all integers with `|n| ≤ 2^53` (all 53-bit integers are exact binary64 values);
  (3) Exact zero preservation (`rn 0 = 0`);
  (4) Monotonicity (`q1 ≤ q2 → rn q1 ≤ rn q2`) and odd symmetry (`rn (-q) = -rn q`).
  Non-vacuous inhabitation is proved constructively in `CoreArithMath.lean`.
-/
structure IsIEEE64Rounding (rn : Rat → Rat) : Prop where
  val_b64   : ∀ q : Rat, ratAbs q ≤ f64MaxFinite → IsBinary64Val (rn q)
  err_bound : ∀ q : Rat, ratAbs q ≤ f64MaxFinite →
    ratAbs (rn q - q) ≤ f64Eps * ratAbs q + f64SubnormalHalfUlp
  exact_int : ∀ n : Int, n.natAbs ≤ 2^53 → rn (n : Rat) = (n : Rat)
  zero_eq   : rn 0 = 0
  mono      : ∀ q1 q2 : Rat, q1 ≤ q2 → rn q1 ≤ rn q2
  neg_sym   : ∀ q : Rat, rn (-q) = -rn q

/-- IEEE-754 binary64 arithmetic operations parameterized by any compliant rounding `rn`. -/
def fadd64 (rn : Rat → Rat) (a b : Rat) : Rat := rn (a + b)
def fsub64 (rn : Rat → Rat) (a b : Rat) : Rat := rn (a - b)
def fmul64 (rn : Rat → Rat) (a b : Rat) : Rat := rn (a * b)
def fdiv64 (rn : Rat → Rat) (a b : Rat) : Rat := rn (a / b)

/--
  Exact model of the fast IEEE-754 `double` path of `GetLineIntersectPt`
  (`clipper.core.h:1466-1498`), parameterized by any IEEE-754 rounding `rn`.
  Returns `some none` if parallel (`det = 0`), `some (some ip)` if fast-path accepted,
  or `none` if deferred to the exact 128/192-bit fallback.
-/
def getLineIntersectPtF64Fast (rn : Rat → Rat) (s1a s1b s2a s2b : PointI64) :
    Option (Option PointI64) :=
  let (ln1a, ln1b) := canonicalizeSegI64 s1a s1b
  let (ln2a, ln2b) := canonicalizeSegI64 s2a s2b
  let dx1 := ln1b.x.toInt - ln1a.x.toInt
  let dy1 := ln1b.y.toInt - ln1a.y.toInt
  let dx2 := ln2b.x.toInt - ln2a.x.toInt
  let dy2 := ln2b.y.toInt - ln2a.y.toInt
  let d12x := ln1a.x.toInt - ln2a.x.toInt
  let d12y := ln1a.y.toInt - ln2a.y.toInt
  let lim : Nat := 2^25
  if dx1.natAbs < lim && dy1.natAbs < lim &&
     dx2.natAbs < lim && dy2.natAbs < lim &&
     d12x.natAbs < lim && d12y.natAbs < lim then
    let det := fsub64 rn (fmul64 rn (dy1 : Rat) (dx2 : Rat)) (fmul64 rn (dy2 : Rat) (dx1 : Rat))
    if det == 0 then some none
    else
      let num := fsub64 rn (fmul64 rn (d12x : Rat) (dy2 : Rat)) (fmul64 rn (d12y : Rat) (dx2 : Rat))
      let t := fdiv64 rn num det
      if t ≤ 0 then some (some { ln1a with z := 0 })
      else if t ≥ 1 then some (some { ln1b with z := 0 })
      else
        let ox := fmul64 rn t (dx1 : Rat)
        let oy := fmul64 rn t (dy1 : Rat)
        let rx := roundEvenRat ox
        let ry := roundEvenRat oy
        let guard : Rat := (49999 : Rat) / (100000 : Rat)
        if ratAbs (ox - (rx : Rat)) < guard && ratAbs (oy - (ry : Rat)) < guard then
          some (some { x := Int64.ofInt (ln1a.x.toInt + rx)
                       y := Int64.ofInt (ln1a.y.toInt + ry)
                       z := 0 })
        else none
  else none

/-- Full hybrid `GetLineIntersectPt` (fast IEEE-754 `double` path + exact 128/192-bit fallback). -/
def getLineIntersectPtI64Hybrid (rn : Rat → Rat) (s1a s1b s2a s2b : PointI64) : Option PointI64 :=
  match getLineIntersectPtF64Fast rn s1a s1b s2a s2b with
  | some res => res
  | none => getLineIntersectPtI64_192 s1a s1b s2a s2b

/-- Naive IEEE-754 `double` `CrossProductSign` fast filter (matching `CrossProductSignExact`). -/
def crossProductSignF64Filter (rn : Rat → Rat) (ax ay bx by_ cx cy dx dy : Rat) : Option Int :=
  let ux := fsub64 rn bx ax
  let uy := fsub64 rn by_ ay
  let vx := fsub64 rn dx cx
  let vy := fsub64 rn dy cy
  let p1 := fmul64 rn ux vy
  let p2 := fmul64 rn uy vx
  let det := fsub64 rn p1 p2
  let detsum := fadd64 rn (ratAbs p1) (ratAbs p2)
  let bound : Rat := ((3 : Rat) + 16 * f64Eps) * f64Eps * detsum
  if det > bound then some 1
  else if det < -bound then some (-1)
  else none

/-- Exact `ScalePaths<int64_t, double>` rounding model on finite inputs (fixed bounds check). -/
def scaleCoordDToI64 (rn : Rat → Rat) (v s : Rat) : Option Int64 :=
  let prod := fmul64 rn v s
  let lim : Rat := ((2^61 : Nat) : Rat)
  if -lim < prod && prod < lim then some (Int64.ofInt (roundEvenRat prod))
  else none

end

end LeanQbe.T.Examples.Clipper2.Ref
