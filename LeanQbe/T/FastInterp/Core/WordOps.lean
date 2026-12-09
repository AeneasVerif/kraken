/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.FastInterp.Core.Slot

/-!
# FastInterp Core Scalar Word Operations (`Core.WordOps`)

M1-clean scalar 64-bit word semantics helpers shared by `FastInterp.Descr`, `RB64.Sem`, and
`RB64S` (shifts, rotates, sign-extension, integer comparisons, add-with-carry, subtract-with-borrow,
widening multiplication, trapping/total signed division and remainder, bit-counting, byte swap,
and 8-bit signed branch predicates).
-/

set_option autoImplicit false

@[expose] public section

namespace LeanQbe.T.FastInterp

/-! ## Scalar Word Semantics Helpers -/

/-- Sign-extend a `64 - sh` bit value (zero-extended in `UInt64`) to `Int64`. -/
def sext64 (sh : UInt8) (x : UInt64) : Int64 :=
  let s := sh.toUInt64
  ((x <<< s).toInt64) >>> s.toInt64

/-- Masked arithmetic right shift of width `n` (`1 ≤ n ≤ 64`, `m = 2^n - 1`). -/
def evalAshr (n : UInt8) (m a b : UInt64) : UInt64 :=
  let nw := n.toUInt64
  let sh := 64 - nw
  let amt := b % nw
  (((a <<< sh).toInt64) >>> (sh + amt).toInt64).toUInt64 &&& m

/-- Immediate masked arithmetic right shift (`sh = 64 - n`, `amt + sh < 64`). -/
def evalAshrI (amt sh : UInt8) (m a : UInt64) : UInt64 :=
  (((a <<< sh.toUInt64).toInt64) >>> (sh.toUInt64 + amt.toUInt64).toInt64).toUInt64 &&& m

/-- Masked rotate left of width `n` (`1 ≤ n ≤ 64`, `m = 2^n - 1`). -/
def evalRotl (n : UInt8) (m a b : UInt64) : UInt64 :=
  let nw := n.toUInt64
  let amt := b % nw
  ((a <<< amt) ||| (a >>> (nw - amt))) &&& m

/-- Masked rotate right of width `n` (`1 ≤ n ≤ 64`, `m = 2^n - 1`). -/
def evalRotr (n : UInt8) (m a b : UInt64) : UInt64 :=
  let nw := n.toUInt64
  let amt := b % nw
  ((a >>> amt) ||| (a <<< (nw - amt))) &&& m

/-- Immediate masked rotate left (`amt < n`, `1 ≤ n ≤ 64`). -/
def evalRotlI (amt n : UInt8) (m a : UInt64) : UInt64 :=
  ((a <<< amt.toUInt64) ||| (a >>> (n - amt).toUInt64)) &&& m

/-- Immediate masked rotate right (`amt < n`, `1 ≤ n ≤ 64`). -/
def evalRotrI (amt n : UInt8) (m a : UInt64) : UInt64 :=
  ((a >>> amt.toUInt64) ||| (a <<< (n - amt).toUInt64)) &&& m

/-- Sign extension from `64 - sh` bits masked to `m`. -/
def evalSext (sh : UInt8) (m a : UInt64) : UInt64 :=
  (sext64 sh a).toUInt64 &&& m

/-- Integer comparison predicate evaluation (`sh = 64 - n` for signed predicates). -/
def evalCmpBool (o : CmpCode) (sh : UInt8) (a b : UInt64) : Bool :=
  match o with
  | 0 => a == b
  | 1 => a != b
  | 2 => a < b
  | 3 => a ≤ b
  | 4 => b < a
  | 5 => b ≤ a
  | 6 => sext64 sh a < sext64 sh b
  | 7 => sext64 sh a ≤ sext64 sh b
  | 8 => sext64 sh b < sext64 sh a
  | 9 => sext64 sh b ≤ sext64 sh a
  | _ => false

/-- Integer comparison returning `1` (`true`) or `0` (`false`). -/
def evalCmp (o : CmpCode) (sh : UInt8) (a b : UInt64) : UInt64 :=
  if evalCmpBool o sh a b then 1 else 0

/-- Add with carry `(sum, cout)` at width `n` (`n ≤ 64`, `m = 2^n - 1`). -/
def evalAddc (n : UInt8) (m a b c : UInt64) : UInt64 × UInt64 :=
  let cin : UInt64 := if c != 0 then 1 else 0
  if n == 64 then
    let s1 := a + b
    let s2 := s1 + cin
    let cout : UInt64 := if s1 < a || s2 < s1 then 1 else 0
    (s2, cout)
  else
    let s := a + b + cin
    (s &&& m, if s > m then 1 else 0)

/-- Subtract with borrow `(diff, bout)` masked by `m`. -/
def evalSubb (m a b c : UInt64) : UInt64 × UInt64 :=
  let cin : UInt64 := if c != 0 then 1 else 0
  let bout : UInt64 := if a < b || (a == b && cin != 0) then 1 else 0
  ((a - b - cin) &&& m, bout)

/-- Full 64×64 → 128-bit unsigned multiplication `(lo, hi)` using four 32-bit products. -/
def umul64 (a b : UInt64) : UInt64 × UInt64 :=
  let lo := a * b
  let a0 := a &&& 0xffffffff
  let a1 := a >>> 32
  let b0 := b &&& 0xffffffff
  let b1 := b >>> 32
  let p00 := a0 * b0
  let p01 := a0 * b1
  let p10 := a1 * b0
  let p11 := a1 * b1
  let mid := (p00 >>> 32) + (p01 &&& 0xffffffff) + (p10 &&& 0xffffffff)
  let hi := p11 + (p01 >>> 32) + (p10 >>> 32) + (mid >>> 32)
  (lo, hi)

/-- Unsigned widening multiply `(lo, hi)` at width `n` (`1 ≤ n ≤ 64`, `m = 2^n - 1`). -/
def evalUmulw (n : UInt8) (m a b : UInt64) : UInt64 × UInt64 :=
  if n == 64 then umul64 a b
  else if n ≤ 32 then
    let p := a * b
    (p &&& m, p >>> n.toUInt64)
  else
    let (lo64, hi64) := umul64 a b
    let nw := n.toUInt64
    let hi := ((hi64 <<< (64 - nw)) ||| (lo64 >>> nw)) &&& m
    (lo64 &&& m, hi)

/-- Signed widening multiply `(lo, hi)` at width `n` (`1 ≤ n ≤ 64`, `sh = 64 - n`). -/
def evalSmulw (n sh : UInt8) (m a b : UInt64) : UInt64 × UInt64 :=
  let sa := (sext64 sh a).toUInt64
  let sb := (sext64 sh b).toUInt64
  let (lo64, uhi64) := umul64 sa sb
  let shi64 :=
    uhi64 - (if sa.toInt64 < 0 then sb else 0) - (if sb.toInt64 < 0 then sa else 0)
  if n == 64 then (lo64, shi64)
  else
    let lo := lo64 &&& m
    let hi := ((shi64 <<< sh.toUInt64) ||| (lo64 >>> n.toUInt64)) &&& m
    (lo, hi)

/-- Signed division trapping on `b == 0` or `intMin / -1`. -/
def evalSdiv (sh : UInt8) (m a b : UInt64) : Option UInt64 :=
  let intMin := (m >>> 1) + 1
  if b == 0 || (a == intMin && b == m) then none
  else some (((sext64 sh a / sext64 sh b).toUInt64) &&& m)

/-- Signed remainder trapping on `b == 0` or `intMin % -1`. -/
def evalSrem (sh : UInt8) (m a b : UInt64) : Option UInt64 :=
  let intMin := (m >>> 1) + 1
  if b == 0 || (a == intMin && b == m) then none
  else some (((sext64 sh a % sext64 sh b).toUInt64) &&& m)

/-- Total signed division (`a / 0 = 0`, `intMin / -1 = intMin`). -/
def evalSdiv0 (sh : UInt8) (m a b : UInt64) : UInt64 :=
  if b == 0 then 0 else ((sext64 sh a / sext64 sh b).toUInt64) &&& m

/-- Pure 64-bit count leading zeros. -/
def clz64 (x : UInt64) : UInt64 :=
  if x == 0 then 64
  else
    let b32 := x >>> 32 == 0
    let n1 : UInt64 := if b32 then 32 else 0
    let x1 : UInt64 := if b32 then x else x >>> 32
    let b16 := x1 >>> 16 == 0
    let n2 := if b16 then n1 + 16 else n1
    let x2 := if b16 then x1 else x1 >>> 16
    let b8 := x2 >>> 8 == 0
    let n3 := if b8 then n2 + 8 else n2
    let x3 := if b8 then x2 else x2 >>> 8
    let b4 := x3 >>> 4 == 0
    let n4 := if b4 then n3 + 4 else n3
    let x4 := if b4 then x3 else x3 >>> 4
    let b2 := x4 >>> 2 == 0
    let n5 := if b2 then n4 + 2 else n4
    let x5 := if b2 then x4 else x4 >>> 2
    if x5 >>> 1 == 0 then n5 + 1 else n5

/-- Pure 64-bit count trailing zeros. -/
def ctz64 (x : UInt64) : UInt64 :=
  if x == 0 then 64
  else
    let b32 := x &&& 0x00000000ffffffff == 0
    let n1 : UInt64 := if b32 then 32 else 0
    let x1 : UInt64 := if b32 then x >>> 32 else x
    let b16 := x1 &&& 0x000000000000ffff == 0
    let n2 := if b16 then n1 + 16 else n1
    let x2 := if b16 then x1 >>> 16 else x1
    let b8 := x2 &&& 0x00000000000000ff == 0
    let n3 := if b8 then n2 + 8 else n2
    let x3 := if b8 then x2 >>> 8 else x2
    let b4 := x3 &&& 0x000000000000000f == 0
    let n4 := if b4 then n3 + 4 else n3
    let x4 := if b4 then x3 >>> 4 else x3
    let b2 := x4 &&& 0x0000000000000003 == 0
    let n5 := if b2 then n4 + 2 else n4
    let x5 := if b2 then x4 >>> 2 else x4
    if x5 &&& 1 == 0 then n5 + 1 else n5

/-- Pure 64-bit population count. -/
def popcnt64 (x : UInt64) : UInt64 :=
  let x := x - ((x >>> (1 : UInt64)) &&& (0x5555555555555555 : UInt64))
  let x := (x &&& (0x3333333333333333 : UInt64)) +
    ((x >>> (2 : UInt64)) &&& (0x3333333333333333 : UInt64))
  let x := (x + (x >>> (4 : UInt64))) &&& (0x0f0f0f0f0f0f0f0f : UInt64)
  (x * (0x0101010101010101 : UInt64)) >>> (56 : UInt64)

/-- Pure 64-bit byte swap. -/
def bswap64 (x : UInt64) : UInt64 :=
  ((x &&& 0x00000000000000ff) <<< 56) |||
  ((x &&& 0x000000000000ff00) <<< 40) |||
  ((x &&& 0x0000000000ff0000) <<< 24) |||
  ((x &&& 0x00000000ff000000) <<< 8)  |||
  ((x &&& 0x000000ff00000000) >>> 8)  |||
  ((x &&& 0x0000ff0000000000) >>> 24) |||
  ((x &&& 0x00ff000000000000) >>> 40) |||
  ((x &&& 0xff00000000000000) >>> 56)

/-- Count trailing zeros clamped to width `n`. -/
def evalCtz (n : UInt8) (a : UInt64) : UInt64 :=
  let c := ctz64 a
  let nw := n.toUInt64
  if c > nw then nw else c

/-- Signed 8-bit `> 0` predicate via `UInt64` bitmask (`1 ≤ (x &&& 0xff) ≤ 127`). -/
@[inline] def isSgt8 (x : UInt64) : Bool :=
  (x &&& 0xff) - 1 < 0x7f

/-- Signed 8-bit `≥ 0` predicate via `UInt64` bitmask (`(x &&& 0x80) == 0`). -/
@[inline] def isSge8 (x : UInt64) : Bool :=
  (x &&& 0x80) == 0

/-- Signed 8-bit `< 0` predicate via `UInt64` bitmask (`(x &&& 0x80) != 0`). -/
@[inline] def isSlt8 (x : UInt64) : Bool :=
  (x &&& 0x80) != 0

end LeanQbe.T.FastInterp
