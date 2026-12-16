/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Logic.CanonicalEnv
public import LeanQbe.T.Logic.Mem

/-!
# IEEE-754 Binary64 SoftFloat Mathematical Specification (`Runtime/SoftFloat/Spec.lean`)

Pure bit-level mathematical specification, IEEE-754 semantic invariants (NaN, `±0.0`, `±Inf`,
subnormals, round-to-nearest-even, exact restoring division & square-root loop invariants), and
canonical `27`-row `SpecEntry` table (`softFloatSpecs`) for `Runtime.SoftFloat.Program`.
-/

set_option autoImplicit false
set_option backward.match.sparseCases false
set_option compiler.extract_closed false

namespace LeanQbe.T.LeanLCNF.Runtime.SoftFloat

open LeanQbe.T

/-! ## 1. IEEE-754 Binary64 Constants & Classification Predicates -/

@[expose] public section

def sfSignMask : BitVec 64 := 0x8000000000000000#64
def sfAbsMask  : BitVec 64 := 0x7FFFFFFFFFFFFFFF#64
def sfFracMask : BitVec 64 := 0x000FFFFFFFFFFFFF#64
def sfPosInf   : BitVec 64 := 0x7FF0000000000000#64
def sfNegInf   : BitVec 64 := 0xFFF0000000000000#64
def sfQNaN     : BitVec 64 := 0x7FF8000000000000#64
def sfPosZero  : BitVec 64 := 0x0000000000000000#64
def sfNegZero  : BitVec 64 := 0x8000000000000000#64

def sfIsNaN (a : BitVec 64) : Bool :=
  sfPosInf < (a &&& sfAbsMask)

def sfIsInf (a : BitVec 64) : Bool :=
  (a &&& sfAbsMask) == sfPosInf

def sfIsFinite (a : BitVec 64) : Bool :=
  ((a >>> 52) &&& 0x7FF#64) < 0x7FF#64

def sfIsZero (a : BitVec 64) : Bool :=
  (a &&& sfAbsMask) == 0#64

def sfNeg (a : BitVec 64) : BitVec 64 :=
  a ^^^ sfSignMask

def sfAbs (a : BitVec 64) : BitVec 64 :=
  a &&& sfAbsMask

/-! ## 2. Pure IEEE-754 Binary64 Bit-Exact Functional Model -/

def sfShrSticky (x sh : BitVec 64) : BitVec 64 :=
  if sh == 0#64 then x
  else if 64#64 ≤ sh then if x != 0#64 then 1#64 else 0#64
  else
    let mask := (1#64 <<< (sh.toNat % 64)) - 1#64
    let lost := x &&& mask
    (x >>> (sh.toNat % 64)) ||| (if lost != 0#64 then 1#64 else 0#64)

def sfRoundPack (sign exp sig56 : BitVec 64) : BitVec 64 :=
  let sbit := (sign &&& 1#64) <<< 63
  if sig56 == 0#64 then sbit
  else
    let (exp1, sig1, underflow) :=
      if exp.sle 0#64 then
        let sh := 1#64 - exp
        if 56#64 < sh then (exp, sig56, true)
        else (1#64, sfShrSticky sig56 sh, false)
      else (exp, sig56, false)
    if underflow then sbit
    else
      let grs := sig1 &&& 7#64
      let mant0 := sig1 >>> 3
      let mant1 :=
        if 4#64 < grs || (grs == 4#64 && (mant0 &&& 1#64) != 0#64) then mant0 + 1#64
        else mant0
      let (exp2, mant2) :=
        if (1#64 <<< 53) ≤ mant1 then (exp1 + 1#64, mant1 >>> 1)
        else (exp1, mant1)
      if (2047#64).sle exp2 then sbit ||| sfPosInf
      else if exp2 == 1#64 && mant2 < (1#64 <<< 52) then sbit ||| mant2
      else sbit ||| (exp2 <<< 52) ||| (mant2 &&& sfFracMask)

def sfAdd (a b : BitVec 64) : BitVec 64 :=
  let absA := a &&& sfAbsMask
  let absB := b &&& sfAbsMask
  if sfPosInf < absA || sfPosInf < absB then sfQNaN
  else
    let sa0 := a >>> 63
    let sb0 := b >>> 63
    if absA == sfPosInf then
      if absB == sfPosInf && sa0 != sb0 then sfQNaN else a
    else if absB == sfPosInf then b
    else if absA == 0#64 && absB == 0#64 then (sa0 &&& sb0) <<< 63
    else if absA == 0#64 then b
    else if absB == 0#64 then a
    else
      let (a1, b1, sa, sb) := if absA < absB then (b, a, sb0, sa0) else (a, b, sa0, sb0)
      let ea := (a1 >>> 52) &&& 0x7FF#64
      let eb := (b1 >>> 52) &&& 0x7FF#64
      let fa := a1 &&& sfFracMask
      let fb := b1 &&& sfFracMask
      let ma := if ea == 0#64 then fa <<< 3 else ((1#64 <<< 52) ||| fa) <<< 3
      let mb0 := if eb == 0#64 then fb <<< 3 else ((1#64 <<< 52) ||| fb) <<< 3
      let effEa := if ea == 0#64 then 1#64 else ea
      let effEb := if eb == 0#64 then 1#64 else eb
      let mb := sfShrSticky mb0 (effEa - effEb)
      if sa == sb then
        let sum0 := ma + mb
        let (exp1, sum1) :=
          if (1#64 <<< 56) ≤ sum0 then (effEa + 1#64, (sum0 >>> 1) ||| (sum0 &&& 1#64))
          else (effEa, sum0)
        sfRoundPack sa exp1 sum1
      else
        let d := ma - mb
        if d == 0#64 then 0#64
        else
          let lz := d.clz
          if lz ≤ 8#64 then sfRoundPack sa effEa d
          else
            let sh := lz - 8#64
            if sh < effEa then sfRoundPack sa (effEa - sh) (d <<< (sh.toNat % 64))
            else sfRoundPack sa 1#64 (d <<< ((effEa - 1#64).toNat % 64))

def sfSub (a b : BitVec 64) : BitVec 64 :=
  sfAdd a (b ^^^ sfSignMask)

def sfUmulHi64 (a b : BitVec 64) : BitVec 64 :=
  BitVec.ofNat 64 (a.toNat * b.toNat / 2 ^ 64)

def sfMul (a b : BitVec 64) : BitVec 64 :=
  let absA := a &&& sfAbsMask
  let absB := b &&& sfAbsMask
  if sfPosInf < absA || sfPosInf < absB then sfQNaN
  else
    let s := (a ^^^ b) >>> 63
    if absA == sfPosInf then
      if absB == 0#64 then sfQNaN else (s <<< 63) ||| sfPosInf
    else if absB == sfPosInf then
      if absA == 0#64 then sfQNaN else (s <<< 63) ||| sfPosInf
    else if absA == 0#64 || absB == 0#64 then s <<< 63
    else
      let eaRaw := (a >>> 52) &&& 0x7FF#64
      let ebRaw := (b >>> 52) &&& 0x7FF#64
      let fa := a &&& sfFracMask
      let fb := b &&& sfFracMask
      let (ea, ma) :=
        if eaRaw == 0#64 then
          let lz := fa.clz
          (BitVec.ofInt 64 (-1022) - (lz - 11#64), fa <<< (lz.toNat % 64))
        else (eaRaw - 1023#64, ((1#64 <<< 52) ||| fa) <<< 11)
      let (eb, mb) :=
        if ebRaw == 0#64 then
          let lz := fb.clz
          (BitVec.ofInt 64 (-1022) - (lz - 11#64), fb <<< (lz.toNat % 64))
        else (ebRaw - 1023#64, ((1#64 <<< 52) ||| fb) <<< 11)
      let lo := ma * mb
      let hi := sfUmulHi64 ma mb
      let exp0 := ea + eb + 1023#64
      let (exp1, sig56) :=
        if (1#64 <<< 63) ≤ hi then
          let st : BitVec 64 := if (hi &&& 0xFF#64) != 0#64 || lo != 0#64 then 1#64 else 0#64
          (exp0 + 1#64, (hi >>> 8) ||| st)
        else
          let st : BitVec 64 := if (hi &&& 0x7F#64) != 0#64 || lo != 0#64 then 1#64 else 0#64
          (exp0, (hi >>> 7) ||| st)
      sfRoundPack s exp1 sig56

def sfDivStep (d rem q : BitVec 64) : BitVec 64 × BitVec 64 :=
  let ovf := rem >>> 63
  let r2 := rem <<< 1
  let q1 := q <<< 1
  if ovf != 0#64 || d ≤ r2 then (r2 - d, q1 ||| 1#64)
  else (r2, q1)

def sfDivLoop (d : BitVec 64) : Nat → BitVec 64 → BitVec 64 → BitVec 64 × BitVec 64
  | 0, rem, q => (rem, q)
  | k + 1, rem, q =>
    let (rem', q') := sfDivStep d rem q
    sfDivLoop d k rem' q'

def sfDivU64Exact (sign num den extraExp : BitVec 64) : BitVec 64 :=
  let lzn := num.clz
  let lzd := den.clz
  let n := num <<< (lzn.toNat % 64)
  let d := den <<< (lzd.toNat % 64)
  let exp0 := 1023#64 + extraExp + lzd - lzn
  let (exp1, rem0) := if d ≤ n then (exp0, n - d) else (exp0 - 1#64, (n <<< 1) - d)
  let (remF, qF) := sfDivLoop d 54 rem0 1#64
  let sig56 := (qF <<< 1) ||| (if remF != 0#64 then 1#64 else 0#64)
  sfRoundPack sign exp1 sig56

def sfDiv (a b : BitVec 64) : BitVec 64 :=
  let absA := a &&& sfAbsMask
  let absB := b &&& sfAbsMask
  if sfPosInf < absA || sfPosInf < absB then sfQNaN
  else
    let s := (a ^^^ b) >>> 63
    if absA == sfPosInf then
      if absB == sfPosInf then sfQNaN else (s <<< 63) ||| sfPosInf
    else if absB == sfPosInf then s <<< 63
    else if absB == 0#64 then
      if absA == 0#64 then sfQNaN else (s <<< 63) ||| sfPosInf
    else if absA == 0#64 then s <<< 63
    else
      let eaRaw := (a >>> 52) &&& 0x7FF#64
      let ebRaw := (b >>> 52) &&& 0x7FF#64
      let fa := a &&& sfFracMask
      let fb := b &&& sfFracMask
      let num := if eaRaw == 0#64 then fa else (1#64 <<< 52) ||| fa
      let ea := if eaRaw == 0#64 then BitVec.ofInt 64 (-1074) else eaRaw - 1075#64
      let den := if ebRaw == 0#64 then fb else (1#64 <<< 52) ||| fb
      let eb := if ebRaw == 0#64 then BitVec.ofInt 64 (-1074) else ebRaw - 1075#64
      sfDivU64Exact s num den (ea - eb)

def sfSqrtStep (ma : BitVec 64) (i : Nat) (q rem : BitVec 64) : BitVec 64 × BitVec 64 :=
  let b2 :=
    if i < 27 then (ma >>> ((52#64 - 2#64 * BitVec.ofNat 64 i).toNat % 64)) &&& 3#64 else 0#64
  let rem1 := (rem <<< 2) ||| b2
  let trial := (q <<< 2) ||| 1#64
  let q1 := q <<< 1
  if trial ≤ rem1 then (q1 ||| 1#64, rem1 - trial)
  else (q1, rem1)

def sfSqrtLoop (ma : BitVec 64) (start : Nat) : Nat → BitVec 64 → BitVec 64 → BitVec 64 × BitVec 64
  | 0, q, rem => (q, rem)
  | k + 1, q, rem =>
    let (q', rem') := sfSqrtStep ma start q rem
    sfSqrtLoop ma (start + 1) k q' rem'

def sfSqrt (a : BitVec 64) : BitVec 64 :=
  let absA := a &&& sfAbsMask
  if sfPosInf < absA then sfQNaN
  else if absA == 0#64 then a
  else if (a >>> 63) != 0#64 then sfQNaN
  else if absA == sfPosInf then a
  else
    let eaRaw := (a >>> 52) &&& 0x7FF#64
    let fa := a &&& sfFracMask
    let (ea, ma0) :=
      if eaRaw == 0#64 then
        let sh := fa.clz - 11#64
        (BitVec.ofInt 64 (-1022) - sh, fa <<< (sh.toNat % 64))
      else (eaRaw - 1023#64, (1#64 <<< 52) ||| fa)
    let eAdj0 := ea + 1074#64
    let (eAdj1, ma1) :=
      if (eAdj0 &&& 1#64) != 0#64 then (eAdj0 - 1#64, ma0 <<< 1)
      else (eAdj0, ma0)
    let exp := (eAdj1 >>> 1) + 486#64
    let (qF, remF) := sfSqrtLoop ma1 0 55 0#64 0#64
    let sig56 := (qF <<< 1) ||| (if remF != 0#64 then 1#64 else 0#64)
    sfRoundPack 0#64 exp sig56

def sfBeq (a b : BitVec 64) : BitVec 64 :=
  let absA := a &&& sfAbsMask
  let absB := b &&& sfAbsMask
  if sfPosInf < absA || sfPosInf < absB then 0#64
  else if a == b then 1#64
  else if absA == 0#64 && absB == 0#64 then 1#64
  else 0#64

def sfLt (a b : BitVec 64) : BitVec 64 :=
  let absA := a &&& sfAbsMask
  let absB := b &&& sfAbsMask
  if sfPosInf < absA || sfPosInf < absB then 0#64
  else if absA == 0#64 && absB == 0#64 then 0#64
  else
    let sa := a >>> 63
    let sb := b >>> 63
    if sa != sb then sa
    else if sa == 0#64 then if a < b then 1#64 else 0#64
    else if b < a then 1#64 else 0#64

def sfLe (a b : BitVec 64) : BitVec 64 :=
  let absA := a &&& sfAbsMask
  let absB := b &&& sfAbsMask
  if sfPosInf < absA || sfPosInf < absB then 0#64
  else if a == b || (absA == 0#64 && absB == 0#64) then 1#64
  else sfLt a b

def sfFmin (a b : BitVec 64) : BitVec 64 :=
  let absA := a &&& sfAbsMask
  let absB := b &&& sfAbsMask
  if sfPosInf < absA then
    if sfPosInf < absB then sfQNaN else b
  else if sfPosInf < absB then a
  else if absA == 0#64 && absB == 0#64 then a ||| b
  else if sfLt a b != 0#64 then a else b

def sfFmax (a b : BitVec 64) : BitVec 64 :=
  let absA := a &&& sfAbsMask
  let absB := b &&& sfAbsMask
  if sfPosInf < absA then
    if sfPosInf < absB then sfQNaN else b
  else if sfPosInf < absB then a
  else if absA == 0#64 && absB == 0#64 then a &&& b
  else if sfLt a b != 0#64 then b else a

def sfFloor (a : BitVec 64) : BitVec 64 :=
  let absA := a &&& sfAbsMask
  if sfPosInf < absA then sfQNaN
  else if absA == 0#64 || absA == sfPosInf then a
  else
    let s := a >>> 63
    let e := (a >>> 52) &&& 0x7FF#64
    if 1075#64 ≤ e then a
    else if e < 1023#64 then if s == 0#64 then 0#64 else 0xBFF0000000000000#64
    else
      let fracBits := 1075#64 - e
      let mask := (1#64 <<< (fracBits.toNat % 64)) - 1#64
      if (a &&& mask) == 0#64 then a
      else
        let trunc := a &&& (~~~mask)
        if s == 0#64 then trunc else trunc + (1#64 <<< (fracBits.toNat % 64))

def sfCeil (a : BitVec 64) : BitVec 64 :=
  if sfPosInf < (a &&& sfAbsMask) then sfQNaN
  else sfFloor (a ^^^ sfSignMask) ^^^ sfSignMask

def sfRound (a : BitVec 64) : BitVec 64 :=
  let absA := a &&& sfAbsMask
  if sfPosInf < absA then sfQNaN
  else if absA == 0#64 || absA == sfPosInf then a
  else
    let sbit := a &&& sfSignMask
    let e := (a >>> 52) &&& 0x7FF#64
    if 1075#64 ≤ e then a
    else if e < 1022#64 then sbit
    else if e == 1022#64 then sbit ||| 0x3FF0000000000000#64
    else
      let fracBits := 1075#64 - e
      let half := 1#64 <<< ((fracBits - 1#64).toNat % 64)
      let mask := (1#64 <<< (fracBits.toNat % 64)) - 1#64
      (a + half) &&& (~~~mask)

def sfToU64 (a : BitVec 64) : BitVec 64 :=
  let absA := a &&& sfAbsMask
  if sfPosInf < absA then 0#64
  else if (a >>> 63) != 0#64 then 0#64
  else
    let e := (a >>> 52) &&& 0x7FF#64
    if e < 1023#64 then 0#64
    else if 1087#64 ≤ e then 0xFFFFFFFFFFFFFFFF#64
    else
      let mant := (1#64 <<< 52) ||| (a &&& sfFracMask)
      let ub := e - 1023#64
      if 52#64 ≤ ub then mant <<< ((ub - 52#64).toNat % 64)
      else mant >>> ((52#64 - ub).toNat % 64)

def sfToI64 (a : BitVec 64) : BitVec 64 :=
  let absA := a &&& sfAbsMask
  if sfPosInf < absA then 0#64
  else
    let s := a >>> 63
    let e := (a >>> 52) &&& 0x7FF#64
    if e < 1023#64 then 0#64
    else if 1086#64 ≤ e then
      if s == 0#64 then 0x7FFFFFFFFFFFFFFF#64 else 0x8000000000000000#64
    else
      let mant := (1#64 <<< 52) ||| (a &&& sfFracMask)
      let ub := e - 1023#64
      let mag :=
        if 52#64 ≤ ub then mant <<< ((ub - 52#64).toNat % 64)
        else mant >>> ((52#64 - ub).toNat % 64)
      if s == 0#64 then mag else 0#64 - mag

def sfOfU64 (a : BitVec 64) : BitVec 64 :=
  if a == 0#64 then 0#64
  else
    let lz := a.clz
    let msb := 63#64 - lz
    let exp := 1023#64 + msb
    let sig56 :=
      if msb ≤ 55#64 then a <<< ((55#64 - msb).toNat % 64)
      else sfShrSticky a (msb - 55#64)
    sfRoundPack 0#64 exp sig56

def sfAddc64 (x y : BitVec 64) (cin : Bool) : BitVec 64 × Bool :=
  (x + y + BitVec.ofNat 64 cin.toNat, decide (2 ^ 64 ≤ x.toNat + y.toNat + cin.toNat))

def sfMul192x64 (a2 a1 a0 b : BitVec 64) : BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64 :=
  let p0Lo := a0 * b
  let p0Hi := sfUmulHi64 a0 b
  let p1Lo := a1 * b
  let p1Hi := sfUmulHi64 a1 b
  let p2Lo := a2 * b
  let p2Hi := sfUmulHi64 a2 b
  let s1 := sfAddc64 p1Lo p0Hi false
  let s2 := sfAddc64 p2Lo p1Hi s1.2
  let s3 := sfAddc64 p2Hi 0#64 s2.2
  (s3.1, s2.1, s1.1, p0Lo)

def sfMul192Norm (a2 a1 a0 b2 b1 b0 : BitVec 64) :
    BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64 :=
  let h := sfMul192x64 a2 a1 a0 b0
  let v := sfMul192x64 a2 a1 a0 b1
  let t0 := sfAddc64 v.2.2.2 h.2.2.1 false
  let t1 := sfAddc64 v.2.2.1 h.2.1 t0.2
  let t2 := sfAddc64 v.2.1 h.1 t1.2
  let t3 := sfAddc64 v.1 0#64 t2.2
  let w := sfMul192x64 a2 a1 a0 b2
  let q2 := sfAddc64 w.2.2.2 t1.1 false
  let q3 := sfAddc64 w.2.2.1 t2.1 q2.2
  let q4 := sfAddc64 w.2.1 t3.1 q3.2
  let q5 := sfAddc64 w.1 0#64 q4.2
  let p5 := q5.1
  let p4 := q4.1
  let p3 := q3.1
  let p2 := q2.1
  if (1#64 <<< 63) ≤ p5 then (p5, p4, p3, 1#64)
  else ((p5 <<< 1) ||| (p4 >>> 63), (p4 <<< 1) ||| (p3 >>> 63), (p3 <<< 1) ||| (p2 >>> 63), 0#64)

def sfPow5Loop : Nat → BitVec 64 → BitVec 64
  | 0, p5 => p5
  | k + 1, p5 => sfPow5Loop k (p5 * 5#64)

def sfOfSciSmall (m neg e : BitVec 64) : BitVec 64 :=
  let p5 := sfPow5Loop e.toNat 1#64
  if neg != 0#64 then sfDivU64Exact 0#64 m p5 (0#64 - e)
  else
    let lo0 := m * p5
    let hi0 := sfUmulHi64 m p5
    let (hi1, lo1, exp1) :=
      if hi0 != 0#64 then
        let lz := hi0.clz
        let (hi', lo') :=
          if lz != 0#64 then
            ((hi0 <<< (lz.toNat % 64)) ||| (lo0 >>> ((64#64 - lz).toNat % 64)),
              lo0 <<< (lz.toNat % 64))
          else (hi0, lo0)
        (hi', lo', 1023#64 + e + 127#64 - lz)
      else
        let lz := lo0.clz
        (lo0 <<< (lz.toNat % 64), 0#64, 1023#64 + e + 63#64 - lz)
    let sig56 :=
      (hi1 >>> 8) ||| (if (hi1 &&& 0xFF#64) != 0#64 || lo1 != 0#64 then 1#64 else 0#64)
    sfRoundPack 0#64 exp1 sig56

def sfFp192MulNorm (a2 a1 a0 ea b2 b1 b0 eb : BitVec 64) :
    BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64 :=
  let p := sfMul192Norm a2 a1 a0 b2 b1 b0
  (p.1, p.2.1, p.2.2.1, ea + eb + p.2.2.2)

def sfOfSciLargeLoop :
    Nat → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 →
    BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 →
    BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64
  | 0, _, a2, a1, a0, ea, _, _, _, _ => (a2, a1, a0, ea)
  | k + 1, remE, a2, a1, a0, ea, b2, b1, b0, eb =>
    if remE == 0#64 then (a2, a1, a0, ea)
    else
      let acc :=
        if (remE &&& 1#64) != 0#64 then sfFp192MulNorm a2 a1 a0 ea b2 b1 b0 eb
        else (a2, a1, a0, ea)
      let rem1 := remE >>> 1
      let bas :=
        if rem1 != 0#64 then sfFp192MulNorm b2 b1 b0 eb b2 b1 b0 eb
        else (b2, b1, b0, eb)
      sfOfSciLargeLoop k rem1 acc.1 acc.2.1 acc.2.2.1 acc.2.2.2
        bas.1 bas.2.1 bas.2.2.1 bas.2.2.2

def sfOfSciLarge (m neg e : BitVec 64) : BitVec 64 :=
  let lz := m.clz
  let a2_0 := m <<< (lz.toNat % 64)
  let ea0 := 63#64 - lz
  let b2_0 := if neg == 0#64 then 0xA000000000000000#64 else 0xCCCCCCCCCCCCCCCC#64
  let b1_0 := if neg == 0#64 then 0#64 else 0xCCCCCCCCCCCCCCCC#64
  let b0_0 := if neg == 0#64 then 0#64 else 0xCCCCCCCCCCCCCCCD#64
  let eb0 := if neg == 0#64 then 2#64 else BitVec.ofInt 64 (-3)
  let res := sfOfSciLargeLoop 64 e a2_0 0#64 0#64 ea0 b2_0 b1_0 b0_0 eb0
  let exp := 1023#64 + res.2.2.2 + (if neg == 0#64 then e else 0#64 - e)
  let st :=
    if (res.1 &&& 0xFF#64) != 0#64 || res.2.1 != 0#64 || res.2.2.1 != 0#64 then 1#64 else 0#64
  let sig56 := (res.1 >>> 8) ||| st
  sfRoundPack 0#64 exp sig56

def sfOfSciU64 (m neg e : BitVec 64) : BitVec 64 :=
  if m == 0#64 then 0#64
  else if neg == 0#64 && 310#64 < e then sfPosInf
  else if neg != 0#64 && 345#64 < e then 0#64
  else if e ≤ 27#64 then sfOfSciSmall m neg e
  else sfOfSciLarge m neg e

def sfFloatBin (op a b : BitVec 64) : BitVec 64 :=
  if op == 0#64 then sfAdd a b
  else if op == 1#64 then sfSub a b
  else if op == 2#64 then sfMul a b
  else if op == 3#64 then sfDiv a b
  else if op == 4#64 then sfBeq a b
  else if op == 5#64 then sfLt a b
  else if op == 6#64 then sfLe a b
  else if op == 9#64 then sfFmin a b
  else if op == 10#64 then sfFmax a b
  else 0#64

def sfFloatUn (op a : BitVec 64) : BitVec 64 :=
  if op == 0#64 then sfNeg a
  else if op == 1#64 then sfAbs a
  else if op == 2#64 then sfSqrt a
  else if op == 8#64 then sfFloor a
  else if op == 9#64 then sfCeil a
  else if op == 10#64 then sfRound a
  else if op == 11#64 then if sfIsNaN a then 1#64 else 0#64
  else if op == 12#64 then if sfIsInf a then 1#64 else 0#64
  else if op == 13#64 then if sfIsFinite a then 1#64 else 0#64
  else if op == 14#64 then sfToU64 a
  else if op == 15#64 then sfOfU64 a
  else if op == 16#64 then
    let v := sfToU64 a
    if 0xFFFFFFFF#64 < v then 0xFFFFFFFF#64 else v
  else if op == 17#64 then
    let v := sfToU64 a
    if 0xFFFF#64 < v then 0xFFFF#64 else v
  else if op == 18#64 then
    let v := sfToU64 a
    if 0xFF#64 < v then 0xFF#64 else v
  else if op == 19#64 then sfToI64 a
  else 0#64

def sfFloatOfSci (m neg e : BitVec 64) : BitVec 64 :=
  if (m &&& 1#64) == 0#64 then 0#64
  else
    let mv := m >>> 1
    let ev := if (e &&& 1#64) != 0#64 then e >>> 1 else 1000000#64
    sfOfSciU64 mv neg ev

def sfPanicCode : BitVec 64 := 8#64

def sfBinOpSupported (op : BitVec 64) : Bool :=
  op == 0#64 || op == 1#64 || op == 2#64 || op == 3#64 || op == 4#64 ||
  op == 5#64 || op == 6#64 || op == 9#64 || op == 10#64

def sfUnOpSupported (op : BitVec 64) : Bool :=
  op == 0#64 || op == 1#64 || op == 2#64 || op == 8#64 || op == 9#64 ||
  op == 10#64 || op == 11#64 || op == 12#64 || op == 13#64 || op == 14#64 ||
  op == 15#64 || op == 16#64 || op == 17#64 || op == 18#64 || op == 19#64

/-! ## 3. Pure Memory-Free WP Specification Combinators & `softFloatSpecs` Table -/

def sfPureSpec1 (f : BitVec 64 → BitVec 64) : Spec [i64] [i64] :=
  fun xs m Q _ => Q (f xs.1, ()) m

def sfPureSpec2 (f : BitVec 64 → BitVec 64 → BitVec 64) : Spec [i64, i64] [i64] :=
  fun xs m Q _ => Q (f xs.1 xs.2.1, ()) m

def sfPureSpec3 (f : BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64) :
    Spec [i64, i64, i64] [i64] :=
  fun xs m Q _ => Q (f xs.1 xs.2.1 xs.2.2.1, ()) m

def sfPureSpec4 (f : BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64) :
    Spec [i64, i64, i64, i64] [i64] :=
  fun xs m Q _ => Q (f xs.1 xs.2.1 xs.2.2.1 xs.2.2.2.1, ()) m

def sfPureSpec4_4
    (f : BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 →
      BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64) :
    Spec [i64, i64, i64, i64] [i64, i64, i64, i64] :=
  fun xs m Q _ =>
    let p := f xs.1 xs.2.1 xs.2.2.1 xs.2.2.2.1
    Q (p.1, p.2.1, p.2.2.1, p.2.2.2, ()) m

def sfPureSpec6_4
    (f : BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 →
      BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64) :
    Spec [i64, i64, i64, i64, i64, i64] [i64, i64, i64, i64] :=
  fun xs m Q _ =>
    let p := f xs.1 xs.2.1 xs.2.2.1 xs.2.2.2.1 xs.2.2.2.2.1 xs.2.2.2.2.2.1
    Q (p.1, p.2.1, p.2.2.1, p.2.2.2, ()) m

def sfShrStickySpec   : Spec [i64, i64] [i64]           := sfPureSpec2 sfShrSticky
def sfRoundPackSpec   : Spec [i64, i64, i64] [i64]      := sfPureSpec3 sfRoundPack
def sfAddSpec         : Spec [i64, i64] [i64]           := sfPureSpec2 sfAdd
def sfSubSpec         : Spec [i64, i64] [i64]           := sfPureSpec2 sfSub
def sfMulSpec         : Spec [i64, i64] [i64]           := sfPureSpec2 sfMul
def sfDivU64ExactSpec : Spec [i64, i64, i64, i64] [i64] := sfPureSpec4 sfDivU64Exact
def sfDivSpec         : Spec [i64, i64] [i64]           := sfPureSpec2 sfDiv
def sfSqrtSpec        : Spec [i64] [i64]                := sfPureSpec1 sfSqrt
def sfBeqSpec         : Spec [i64, i64] [i64]           := sfPureSpec2 sfBeq
def sfLtSpec          : Spec [i64, i64] [i64]           := sfPureSpec2 sfLt
def sfLeSpec          : Spec [i64, i64] [i64]           := sfPureSpec2 sfLe
def sfFminSpec        : Spec [i64, i64] [i64]           := sfPureSpec2 sfFmin
def sfFmaxSpec        : Spec [i64, i64] [i64]           := sfPureSpec2 sfFmax
def sfFloorSpec       : Spec [i64] [i64]                := sfPureSpec1 sfFloor
def sfCeilSpec        : Spec [i64] [i64]                := sfPureSpec1 sfCeil
def sfRoundSpec       : Spec [i64] [i64]                := sfPureSpec1 sfRound
def sfToU64Spec       : Spec [i64] [i64]                := sfPureSpec1 sfToU64
def sfToI64Spec       : Spec [i64] [i64]                := sfPureSpec1 sfToI64
def sfOfU64Spec       : Spec [i64] [i64]                := sfPureSpec1 sfOfU64
def sfMul192x64Spec   : Spec [i64, i64, i64, i64] [i64, i64, i64, i64] :=
  sfPureSpec4_4 sfMul192x64
def sfMul192NormSpec  : Spec [i64, i64, i64, i64, i64, i64] [i64, i64, i64, i64] :=
  sfPureSpec6_4 sfMul192Norm
def sfOfSciSmallSpec  : Spec [i64, i64, i64] [i64]      := sfPureSpec3 sfOfSciSmall
def sfOfSciLargeSpec  : Spec [i64, i64, i64] [i64]      := sfPureSpec3 sfOfSciLarge
def sfOfSciU64Spec    : Spec [i64, i64, i64] [i64]      := sfPureSpec3 sfOfSciU64
def lcnfFloatBinSpec  : Spec [i64, i64, i64, i64] [i64] :=
  fun (rt, op, a, b, ()) m Q X =>
    if sfBinOpSupported op then Q (sfFloatBin op a b, ()) m
    else X "lcnf_panic" [i64, i64] (rt, sfPanicCode, ()) m
def lcnfFloatUnSpec   : Spec [i64, i64, i64] [i64]      :=
  fun (rt, op, a, ()) m Q X =>
    if sfUnOpSupported op then Q (sfFloatUn op a, ()) m
    else X "lcnf_panic" [i64, i64] (rt, sfPanicCode, ()) m
def lcnfFloatOfSciSpec : Spec [i64, i64, i64, i64] [i64] :=
  fun (rt, m, neg, e, ()) mem Q X =>
    if (m &&& 1#64) == 0#64 then X "lcnf_panic" [i64, i64] (rt, sfPanicCode, ()) mem
    else Q (sfFloatOfSci m neg e, ()) mem

/-- Canonical `27`-row specification table aligned 1-to-1 with `softFloatMod.fns`
(`24` pure exit-free `sf_*` helpers with `noExit := true` + `3` `lcnf_float_*` entry points). -/
def softFloatSpecs : List SpecEntry :=
  [ ⟨"sf_shr_sticky", [i64, i64], [i64], sfShrStickySpec, true⟩
  , ⟨"sf_round_pack", [i64, i64, i64], [i64], sfRoundPackSpec, true⟩
  , ⟨"sf_add", [i64, i64], [i64], sfAddSpec, true⟩
  , ⟨"sf_sub", [i64, i64], [i64], sfSubSpec, true⟩
  , ⟨"sf_mul", [i64, i64], [i64], sfMulSpec, true⟩
  , ⟨"sf_div_u64_exact", [i64, i64, i64, i64], [i64], sfDivU64ExactSpec, true⟩
  , ⟨"sf_div", [i64, i64], [i64], sfDivSpec, true⟩
  , ⟨"sf_sqrt", [i64], [i64], sfSqrtSpec, true⟩
  , ⟨"sf_beq", [i64, i64], [i64], sfBeqSpec, true⟩
  , ⟨"sf_lt", [i64, i64], [i64], sfLtSpec, true⟩
  , ⟨"sf_le", [i64, i64], [i64], sfLeSpec, true⟩
  , ⟨"sf_fmin", [i64, i64], [i64], sfFminSpec, true⟩
  , ⟨"sf_fmax", [i64, i64], [i64], sfFmaxSpec, true⟩
  , ⟨"sf_floor", [i64], [i64], sfFloorSpec, true⟩
  , ⟨"sf_ceil", [i64], [i64], sfCeilSpec, true⟩
  , ⟨"sf_round", [i64], [i64], sfRoundSpec, true⟩
  , ⟨"sf_to_u64", [i64], [i64], sfToU64Spec, true⟩
  , ⟨"sf_to_i64", [i64], [i64], sfToI64Spec, true⟩
  , ⟨"sf_of_u64", [i64], [i64], sfOfU64Spec, true⟩
  , ⟨"sf_mul192x64", [i64, i64, i64, i64], [i64, i64, i64, i64], sfMul192x64Spec, true⟩
  , ⟨"sf_mul192_norm", [i64, i64, i64, i64, i64, i64], [i64, i64, i64, i64], sfMul192NormSpec, true⟩
  , ⟨"sf_of_sci_small", [i64, i64, i64], [i64], sfOfSciSmallSpec, true⟩
  , ⟨"sf_of_sci_large", [i64, i64, i64], [i64], sfOfSciLargeSpec, true⟩
  , ⟨"sf_of_sci_u64", [i64, i64, i64], [i64], sfOfSciU64Spec, true⟩
  , ⟨"lcnf_float_bin", [i64, i64, i64, i64], [i64], lcnfFloatBinSpec, false⟩
  , ⟨"lcnf_float_un", [i64, i64, i64], [i64], lcnfFloatUnSpec, false⟩
  , ⟨"lcnf_float_of_sci", [i64, i64, i64, i64], [i64], lcnfFloatOfSciSpec, false⟩ ]

end

/-! ## 4. IEEE-754 Semantic Properties & Mathematical Invariants (`<= std3`) -/

public section

theorem sfNeg_involutive (a : BitVec 64) : sfNeg (sfNeg a) = a := by
  rw [sfNeg, sfNeg, BitVec.xor_assoc, BitVec.xor_self, BitVec.xor_zero]

theorem sfAbs_idem (a : BitVec 64) : sfAbs (sfAbs a) = sfAbs a := by
  rw [sfAbs, sfAbs, BitVec.and_assoc, BitVec.and_self]

theorem sfSub_eq_add_neg (a b : BitVec 64) : sfSub a b = sfAdd a (sfNeg b) := rfl

theorem sfAdd_posZero_negZero : sfAdd sfPosZero sfNegZero = sfPosZero := by decide

theorem sfAdd_negZero_negZero : sfAdd sfNegZero sfNegZero = sfNegZero := by decide

theorem sfAdd_posInf_negInf : sfAdd sfPosInf sfNegInf = sfQNaN := by decide

theorem sfMul_zero_inf : sfMul sfPosZero sfPosInf = sfQNaN := by decide

theorem sfMul_posZero_negZero : sfMul sfPosZero sfNegZero = sfNegZero := by decide

theorem sfDiv_zero_zero : sfDiv sfPosZero sfPosZero = sfQNaN := by decide

theorem sfDiv_inf_inf : sfDiv sfPosInf sfPosInf = sfQNaN := by decide

theorem sfDiv_one_posZero : sfDiv 0x3FF0000000000000#64 sfPosZero = sfPosInf := by decide

theorem sfDiv_one_negZero : sfDiv 0x3FF0000000000000#64 sfNegZero = sfNegInf := by decide

theorem sfSqrt_posZero : sfSqrt sfPosZero = sfPosZero := by decide

theorem sfSqrt_negZero : sfSqrt sfNegZero = sfNegZero := by decide

theorem sfSqrt_negOne : sfSqrt 0xBFF0000000000000#64 = sfQNaN := by decide

theorem sfSqrt_posInf : sfSqrt sfPosInf = sfPosInf := by decide

theorem sfBeq_posZero_negZero : sfBeq sfPosZero sfNegZero = 1#64 := by decide

theorem sfBeq_nan_self : sfBeq sfQNaN sfQNaN = 0#64 := by decide

theorem sfLt_posZero_negZero : sfLt sfPosZero sfNegZero = 0#64 := by decide

theorem sfLe_posZero_negZero : sfLe sfPosZero sfNegZero = 1#64 := by decide

theorem sfRoundPack_tie_even_zero : sfRoundPack 0#64 1#64 4#64 = sfPosZero := by decide

theorem sfRoundPack_tie_above_min_subnorm : sfRoundPack 0#64 1#64 5#64 = 1#64 := by decide

theorem sfRoundPack_subnorm_to_norm :
    sfRoundPack 0#64 1#64 (((1#64 <<< 52) - 1#64) <<< 3 ||| 4#64) = 0x0010000000000000#64 := by
  decide

theorem sfRoundPack_overflow_inf :
    sfRoundPack 0#64 2046#64 (((1#64 <<< 53) - 1#64) <<< 3 ||| 4#64) = sfPosInf := by
  decide

theorem sfToU64_nan : sfToU64 sfQNaN = 0#64 := by decide

theorem sfToU64_posInf : sfToU64 sfPosInf = 0xFFFFFFFFFFFFFFFF#64 := by decide

theorem sfToI64_posInf : sfToI64 sfPosInf = 0x7FFFFFFFFFFFFFFF#64 := by decide

theorem sfToI64_negInf : sfToI64 sfNegInf = 0x8000000000000000#64 := by decide

theorem sfOfU64_zero : sfOfU64 0#64 = sfPosZero := by decide

theorem sfOfSciU64_zero (neg e : BitVec 64) : sfOfSciU64 0#64 neg e = sfPosZero := rfl

theorem sfOfSciU64_rne_cf1 :
    sfOfSciU64 3507665085003296281#64 1#64 73#64 = 0x34A1339818257F0F#64 := by decide

theorem sfOfSciU64_rne_cf2 :
    sfOfSciU64 7120190517612959703#64 0#64 120#64 = 0x5CC3220DCD5899FD#64 := by decide

theorem sfOfSciU64_rne_cf3 :
    sfOfSciU64 7555784487484408317#64 0#64 227#64 = 0x72FBAA1DBF614551#64 := by decide

theorem sfOfSciU64_rne_cf_worst :
    sfOfSciU64 16525611975952477901#64 0#64 55#64 = 0x4F5762068A24FD55#64 := by decide

private theorem nat_two_mul_or_one (k : Nat) : (2 * k ||| 1) = 2 * k + 1 := by
  apply Nat.eq_of_testBit_eq; intro i; rw [Nat.testBit_or]
  cases i with
  | zero =>
    rw [Nat.testBit_zero, Nat.testBit_zero, Nat.testBit_zero, Nat.mul_mod_right, Nat.mul_add_mod]
    rfl
  | succ j =>
    have h1 : (1 : Nat).testBit (j + 1) = false :=
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (by decide : 1 < 2 ^ 1)
        (Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.succ_le_succ (Nat.zero_le j))))
    have hp : 2 ^ (j + 1) = 2 * 2 ^ j := by rw [Nat.pow_succ, Nat.mul_comm]
    have hd1 : (2 * k + 1) / 2 = k := by
      rw [Nat.mul_add_div (by decide : 0 < 2) k 1, show 1 / 2 = 0 from rfl, Nat.add_zero]
    rw [h1, Bool.or_false, Nat.testBit, Nat.testBit, Nat.shiftRight_eq_div_pow,
      Nat.shiftRight_eq_div_pow, hp, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul,
      hd1, Nat.mul_div_right k (by decide : 0 < 2)]

private theorem nat_four_mul_or_lt4 (k b : Nat) (hb : b < 4) : (4 * k ||| b) = 4 * k + b := by
  apply Nat.eq_of_testBit_eq; intro i; rw [Nat.testBit_or]
  have h4eq : 4 * k = 2 * (2 * k) := Nat.mul_assoc 2 2 k
  match i with
  | 0 =>
    rw [Nat.testBit_zero, Nat.testBit_zero, Nat.testBit_zero, h4eq, Nat.mul_mod_right,
      Nat.mul_add_mod]
    exact Bool.false_or _
  | 1 =>
    have hd0 : 4 * k / 2 = 2 * k := by rw [h4eq, Nat.mul_div_right _ (by decide : 0 < 2)]
    have hd1 : (4 * k + b) / 2 = 2 * k + b / 2 := by
      rw [h4eq, Nat.mul_add_div (by decide : 0 < 2)]
    rw [Nat.testBit_succ, Nat.testBit_succ, Nat.testBit_succ, hd0, hd1,
      Nat.testBit_zero, Nat.testBit_zero, Nat.testBit_zero, Nat.mul_mod_right, Nat.mul_add_mod]
    exact Bool.false_or _
  | j + 2 =>
    have h1 : b.testBit (j + 2) = false :=
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hb
        (Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_add_left 2 j)))
    have hp : 2 ^ (j + 2) = 4 * 2 ^ j := by
      rw [Nat.pow_add, show (2 ^ 2 : Nat) = 4 from rfl, Nat.mul_comm]
    have hd1 : (4 * k + b) / 4 = k := by
      rw [Nat.mul_add_div (by decide : 0 < 4) k b, Nat.div_eq_of_lt hb, Nat.add_zero]
    rw [h1, Bool.or_false, Nat.testBit, Nat.testBit, Nat.shiftRight_eq_div_pow,
      Nat.shiftRight_eq_div_pow, hp, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul,
      hd1, Nat.mul_div_right k (by decide : 0 < 4)]

private theorem bv64_shl1_toNat (x : BitVec 64) : (x <<< 1).toNat = (2 * x.toNat) % 2 ^ 64 := by
  rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.pow_one, Nat.mul_comm]

private theorem bv64_shl1_exact {x : BitVec 64} (hx : x.toNat < 2 ^ 63) :
    (x <<< 1).toNat = 2 * x.toNat := by
  rw [bv64_shl1_toNat, Nat.mod_eq_of_lt (Nat.mul_lt_mul_of_pos_left hx (by decide : 0 < 2))]

private theorem bv64_shl2_exact {x : BitVec 64} (hx : 4 * x.toNat < 2 ^ 64) :
    (x <<< 2).toNat = 4 * x.toNat := by
  rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, show (2 ^ 2 : Nat) = 4 from rfl, Nat.mul_comm,
    Nat.mod_eq_of_lt hx]

/-- Exact single-step arithmetic invariant of the binary restoring division loop (`sfDivStep`):
when `rem < d` and `q < 2^63`, stepping preserves `q' * d + rem' = 2 * (q * d + rem)` and
`rem' < d`. -/
theorem sfDivStep_arith {d rem q : BitVec 64} (hd : 2 ^ 63 ≤ d.toNat)
    (hrem : rem.toNat < d.toNat) (hq : q.toNat < 2 ^ 63) :
    let p := sfDivStep d rem q
    p.1.toNat < d.toNat ∧
    p.2.toNat * d.toNat + p.1.toNat = 2 * (q.toNat * d.toNat + rem.toNat) := by
  have _ := hd
  have hdLt : d.toNat < 2 ^ 64 := d.isLt
  have hremLt : rem.toNat < 2 ^ 64 := rem.isLt
  dsimp only [sfDivStep]
  have hovf : (rem >>> 63).toNat = rem.toNat / 2 ^ 63 := by
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  have hr2 : (rem <<< 1).toNat = (2 * rem.toNat) % 2 ^ 64 := bv64_shl1_toNat rem
  have hq1 : (q <<< 1).toNat = 2 * q.toNat := bv64_shl1_exact hq
  have hq1Or : ((q <<< 1) ||| 1#64).toNat = 2 * q.toNat + 1 := by
    rw [BitVec.toNat_or, show (1#64 : BitVec 64).toNat = 1 from rfl, hq1, nat_two_mul_or_one]
  by_cases hc : ((rem >>> 63) != 0#64 || d ≤ rem <<< 1) = true
  · rw [ite_eq_left hc]
    have hge : d.toNat ≤ 2 * rem.toNat := by
      rcases Bool.or_eq_true_iff.mp hc with h1 | h2
      · have hne : (rem >>> 63).toNat ≠ 0 :=
          fun h0 => bne_iff_ne.mp h1 (BitVec.eq_of_toNat_eq h0)
        have hrem63 : 2 ^ 63 ≤ rem.toNat := Nat.le_of_not_lt fun hlt =>
          hne (by rw [hovf, Nat.div_eq_of_lt hlt])
        exact Nat.le_trans (Nat.le_of_lt hdLt) (Nat.mul_le_mul_left 2 hrem63)
      · have h2' : d.toNat ≤ (2 * rem.toNat) % 2 ^ 64 := by
          rw [← hr2]; exact BitVec.le_def.mp (of_decide_eq_true h2)
        exact Nat.le_trans h2' (Nat.mod_le _ _)
    have hrem' : 2 * rem.toNat - d.toNat < d.toNat :=
      Nat.sub_lt_left_of_lt_add hge (by rw [Nat.two_mul]; exact Nat.add_lt_add hrem hrem)
    have hsub : ((rem <<< 1) - d).toNat = 2 * rem.toNat - d.toNat := by
      by_cases hbig : 2 * rem.toNat < 2 ^ 64
      · have hr2' : (rem <<< 1).toNat = 2 * rem.toNat := by rw [hr2, Nat.mod_eq_of_lt hbig]
        rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (hr2'.symm ▸ hge)), hr2']
      · have hge64 : 2 ^ 64 ≤ 2 * rem.toNat := Nat.le_of_not_lt hbig
        have h2lt : 2 * rem.toNat < 2 ^ 64 + 2 ^ 64 := by
          rw [Nat.two_mul]; exact Nat.add_lt_add hremLt hremLt
        have hm : (2 * rem.toNat) % 2 ^ 64 = 2 * rem.toNat - 2 ^ 64 := by
          rw [Nat.mod_eq_sub_mod hge64, Nat.mod_eq_of_lt (Nat.sub_lt_left_of_lt_add hge64 h2lt)]
        rw [BitVec.toNat_sub, hr2, hm, ← Nat.sub_add_comm (Nat.le_of_lt hdLt),
          Nat.add_sub_of_le hge64, Nat.mod_eq_of_lt (Nat.lt_trans hrem' hdLt)]
    rw [hsub, hq1Or]
    refine ⟨hrem', ?_⟩
    rw [Nat.add_mul, Nat.one_mul, Nat.add_assoc, Nat.add_sub_of_le hge, Nat.mul_add,
      ← Nat.mul_assoc]
  · rw [ite_eq_right hc]
    have hcf : ((rem >>> 63) != 0#64 || d ≤ rem <<< 1) = false :=
      Bool.eq_false_iff.mpr hc
    obtain ⟨h1f, h2f⟩ := Bool.or_eq_false_iff.mp hcf
    have h0 : rem.toNat / 2 ^ 63 = 0 := by
      rw [← hovf]; exact congrArg BitVec.toNat (bne_eq_false_iff_eq.mp h1f)
    have hrem63 : rem.toNat < 2 ^ 63 := Nat.lt_of_not_le fun hge =>
      Nat.ne_of_gt (Nat.div_pos hge (by decide : 0 < 2 ^ 63)) h0
    have hr2' : (rem <<< 1).toNat = 2 * rem.toNat := bv64_shl1_exact hrem63
    have hlt : 2 * rem.toNat < d.toNat := Nat.lt_of_not_le fun hle => by
      have : decide (d ≤ rem <<< 1) = true := decide_eq_true (BitVec.le_def.mpr (hr2'.symm ▸ hle))
      rw [this] at h2f; cases h2f
    rw [hr2', hq1]
    exact ⟨hlt, by rw [Nat.mul_add, ← Nat.mul_assoc]⟩

/-- Exact single-step arithmetic invariant of the binary restoring square-root loop (`sfSqrtStep`):
when `q < 2^55` and `rem ≤ 2 * q`, stepping updates `(q', rem')` with
`q'^2 + rem' = 4 * (q^2 + rem) + b2` and `rem' ≤ 2 * q'`. -/
theorem sfSqrtStep_arith {ma q rem : BitVec 64} {i : Nat}
    (hq : q.toNat < 2 ^ 55) (hrem : rem.toNat ≤ 2 * q.toNat) :
    (sfSqrtStep ma i q rem).2.toNat ≤ 2 * (sfSqrtStep ma i q rem).1.toNat ∧
    (sfSqrtStep ma i q rem).1.toNat * (sfSqrtStep ma i q rem).1.toNat +
      (sfSqrtStep ma i q rem).2.toNat =
      4 * (q.toNat * q.toNat + rem.toNat) +
        (if i < 27 then (ma >>> ((52#64 - 2#64 * BitVec.ofNat 64 i).toNat % 64)) &&& 3#64
         else 0#64).toNat := by
  let b2 : BitVec 64 :=
    if i < 27 then (ma >>> ((52#64 - 2#64 * BitVec.ofNat 64 i).toNat % 64)) &&& 3#64 else 0#64
  have hb2Lt : b2.toNat < 4 := by
    dsimp only [b2]
    by_cases hi : i < 27
    · rw [ite_eq_left hi, BitVec.toNat_and, show (3#64 : BitVec 64).toNat = 2 ^ 2 - 1 from rfl,
        Nat.and_two_pow_sub_one_eq_mod]
      exact Nat.mod_lt _ (by decide)
    · rw [ite_eq_right hi]; decide
  have h4qLt : 4 * q.toNat < 2 ^ 64 :=
    Nat.lt_trans (Nat.mul_lt_mul_of_pos_left hq (by decide : 0 < 4)) (by decide)
  have h4rLt : 4 * rem.toNat < 2 ^ 64 :=
    Nat.lt_of_le_of_lt (Nat.mul_le_mul_left 4 hrem)
      (Nat.lt_trans (Nat.mul_lt_mul_of_pos_left
        (Nat.mul_lt_mul_of_pos_left hq (by decide : 0 < 2)) (by decide : 0 < 4)) (by decide))
  have hrem1 : ((rem <<< 2) ||| b2).toNat = 4 * rem.toNat + b2.toNat := by
    rw [BitVec.toNat_or, bv64_shl2_exact h4rLt, nat_four_mul_or_lt4 _ _ hb2Lt]
  have htrial : ((q <<< 2) ||| 1#64).toNat = 4 * q.toNat + 1 := by
    rw [BitVec.toNat_or, show (1#64 : BitVec 64).toNat = 1 from rfl, bv64_shl2_exact h4qLt,
      nat_four_mul_or_lt4 _ 1 (by decide)]
  have hq1 : (q <<< 1).toNat = 2 * q.toNat :=
    bv64_shl1_exact (Nat.lt_trans hq (by decide))
  have hq1Or : ((q <<< 1) ||| 1#64).toNat = 2 * q.toNat + 1 := by
    rw [BitVec.toNat_or, show (1#64 : BitVec 64).toNat = 1 from rfl, hq1, nat_two_mul_or_one]
  dsimp only [sfSqrtStep]
  change (if ((q <<< 2) ||| 1#64) ≤ ((rem <<< 2) ||| b2) then
      ((q <<< 1) ||| 1#64, ((rem <<< 2) ||| b2) - ((q <<< 2) ||| 1#64))
    else (q <<< 1, (rem <<< 2) ||| b2)).2.toNat ≤ _ ∧ _
  by_cases hge : ((q <<< 2) ||| 1#64) ≤ ((rem <<< 2) ||| b2)
  · rw [ite_eq_left hge]
    have hleN : 4 * q.toNat + 1 ≤ 4 * rem.toNat + b2.toNat := by
      have h0 := BitVec.le_def.mp hge; rwa [htrial, hrem1] at h0
    have hsub : (((rem <<< 2) ||| b2) - ((q <<< 2) ||| 1#64)).toNat =
        4 * rem.toNat + b2.toNat - (4 * q.toNat + 1) := by
      rw [BitVec.toNat_sub_of_le hge, hrem1, htrial]
    rw [hq1Or, hsub]
    constructor
    · refine Nat.sub_le_iff_le_add.mpr ?_
      have hbd : 4 * rem.toNat + b2.toNat ≤ 4 * (2 * q.toNat) + 3 :=
        Nat.add_le_add (Nat.mul_le_mul_left 4 hrem) (Nat.le_of_lt_succ hb2Lt)
      have heq : 4 * (2 * q.toNat) + 3 = 2 * (2 * q.toNat + 1) + (4 * q.toNat + 1) := by
        rw [Nat.mul_add, Nat.mul_one, ← Nat.mul_assoc 2 2, ← Nat.add_assoc,
          Nat.add_right_comm (4 * q.toNat) 2 (4 * q.toNat), ← Nat.add_mul 4 4,
          show 4 + 4 = 4 * 2 from rfl, Nat.mul_assoc 4 2]
      exact heq ▸ hbd
    · have hsq : (2 * q.toNat + 1) * (2 * q.toNat + 1) =
          4 * (q.toNat * q.toNat) + (4 * q.toNat + 1) := by
        rw [Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one, ← Nat.add_assoc,
          Nat.add_assoc (2 * q.toNat * (2 * q.toNat)),
          show 2 * q.toNat + 2 * q.toNat = 4 * q.toNat from (Nat.add_mul 2 2 q.toNat).symm,
          Nat.mul_assoc 2 q.toNat (2 * q.toNat), ← Nat.mul_assoc q.toNat 2 q.toNat,
          Nat.mul_comm q.toNat 2, Nat.mul_assoc 2 q.toNat q.toNat, ← Nat.mul_assoc 2 2,
          Nat.add_assoc]
      rw [hsq, Nat.add_assoc, Nat.add_sub_of_le hleN, ← Nat.add_assoc, ← Nat.mul_add]
  · rw [ite_eq_right hge]
    have hltN : 4 * rem.toNat + b2.toNat < 4 * q.toNat + 1 :=
      Nat.lt_of_not_le fun hle => hge (BitVec.le_def.mpr (by rwa [htrial, hrem1]))
    rw [hq1, hrem1]
    refine ⟨by rw [← Nat.mul_assoc 2 2]; exact Nat.le_of_lt_succ hltN, ?_⟩
    have hsq : (2 * q.toNat) * (2 * q.toNat) = 4 * (q.toNat * q.toNat) := by
      rw [Nat.mul_assoc, ← Nat.mul_assoc q.toNat 2 q.toNat, Nat.mul_comm q.toNat 2,
        Nat.mul_assoc, ← Nat.mul_assoc 2 2]
    rw [hsq, ← Nat.add_assoc, ← Nat.mul_add]

/-! ## 5. `softFloatSpecs` Table Accessors -/

theorem softFloatSpecs_nodup : (softFloatSpecs.map SpecEntry.name).Nodup := by
  decide

private theorem has_pure {Γ : Env} {nm : String} {ps rs : List Ty} {sp : Spec ps rs}
    (h : Γ.Sat softFloatSpecs) {i : Nat}
    (hi : softFloatSpecs[i]? = some ⟨nm, ps, rs, sp, true⟩)
    (hx : ∀ xs m Q X₁ X₂, sp xs m Q X₁ → sp xs m Q X₂) : Γ.Has nm sp :=
  Env.Sat.has h (List.mem_of_getElem? hi) hx

private theorem has_exit {Γ : Env} {nm : String} {ps rs : List Ty} {sp : Spec ps rs}
    (h : Γ.Sat softFloatSpecs) {i : Nat}
    (hi : softFloatSpecs[i]? = some ⟨nm, ps, rs, sp, false⟩) : Γ.Has nm sp :=
  Env.Sat.has_of_noExit_false h (List.mem_of_getElem? hi) rfl

theorem has_sf_shr_sticky {Γ : Env} (h : Γ.Sat softFloatSpecs) :
    Γ.Has "sf_shr_sticky" sfShrStickySpec := has_pure h (i := 0) rfl (fun _ _ _ _ _ h => h)

theorem has_sf_round_pack {Γ : Env} (h : Γ.Sat softFloatSpecs) :
    Γ.Has "sf_round_pack" sfRoundPackSpec := has_pure h (i := 1) rfl (fun _ _ _ _ _ h => h)

theorem has_sf_add {Γ : Env} (h : Γ.Sat softFloatSpecs) :
    Γ.Has "sf_add" sfAddSpec := has_pure h (i := 2) rfl (fun _ _ _ _ _ h => h)

theorem has_sf_sub {Γ : Env} (h : Γ.Sat softFloatSpecs) :
    Γ.Has "sf_sub" sfSubSpec := has_pure h (i := 3) rfl (fun _ _ _ _ _ h => h)

theorem has_sf_mul {Γ : Env} (h : Γ.Sat softFloatSpecs) :
    Γ.Has "sf_mul" sfMulSpec := has_pure h (i := 4) rfl (fun _ _ _ _ _ h => h)

theorem has_sf_div_u64_exact {Γ : Env} (h : Γ.Sat softFloatSpecs) :
    Γ.Has "sf_div_u64_exact" sfDivU64ExactSpec := has_pure h (i := 5) rfl (fun _ _ _ _ _ h => h)

theorem has_sf_div {Γ : Env} (h : Γ.Sat softFloatSpecs) :
    Γ.Has "sf_div" sfDivSpec := has_pure h (i := 6) rfl (fun _ _ _ _ _ h => h)

theorem has_sf_sqrt {Γ : Env} (h : Γ.Sat softFloatSpecs) :
    Γ.Has "sf_sqrt" sfSqrtSpec := has_pure h (i := 7) rfl (fun _ _ _ _ _ h => h)

theorem has_sf_beq {Γ : Env} (h : Γ.Sat softFloatSpecs) :
    Γ.Has "sf_beq" sfBeqSpec := has_pure h (i := 8) rfl (fun _ _ _ _ _ h => h)

theorem has_sf_lt {Γ : Env} (h : Γ.Sat softFloatSpecs) :
    Γ.Has "sf_lt" sfLtSpec := has_pure h (i := 9) rfl (fun _ _ _ _ _ h => h)

theorem has_sf_le {Γ : Env} (h : Γ.Sat softFloatSpecs) :
    Γ.Has "sf_le" sfLeSpec := has_pure h (i := 10) rfl (fun _ _ _ _ _ h => h)

theorem has_sf_fmin {Γ : Env} (h : Γ.Sat softFloatSpecs) :
    Γ.Has "sf_fmin" sfFminSpec := has_pure h (i := 11) rfl (fun _ _ _ _ _ h => h)

theorem has_sf_fmax {Γ : Env} (h : Γ.Sat softFloatSpecs) :
    Γ.Has "sf_fmax" sfFmaxSpec := has_pure h (i := 12) rfl (fun _ _ _ _ _ h => h)

theorem has_sf_floor {Γ : Env} (h : Γ.Sat softFloatSpecs) :
    Γ.Has "sf_floor" sfFloorSpec := has_pure h (i := 13) rfl (fun _ _ _ _ _ h => h)

theorem has_sf_ceil {Γ : Env} (h : Γ.Sat softFloatSpecs) :
    Γ.Has "sf_ceil" sfCeilSpec := has_pure h (i := 14) rfl (fun _ _ _ _ _ h => h)

theorem has_sf_round {Γ : Env} (h : Γ.Sat softFloatSpecs) :
    Γ.Has "sf_round" sfRoundSpec := has_pure h (i := 15) rfl (fun _ _ _ _ _ h => h)

theorem has_sf_to_u64 {Γ : Env} (h : Γ.Sat softFloatSpecs) :
    Γ.Has "sf_to_u64" sfToU64Spec := has_pure h (i := 16) rfl (fun _ _ _ _ _ h => h)

theorem has_sf_to_i64 {Γ : Env} (h : Γ.Sat softFloatSpecs) :
    Γ.Has "sf_to_i64" sfToI64Spec := has_pure h (i := 17) rfl (fun _ _ _ _ _ h => h)

theorem has_sf_of_u64 {Γ : Env} (h : Γ.Sat softFloatSpecs) :
    Γ.Has "sf_of_u64" sfOfU64Spec := has_pure h (i := 18) rfl (fun _ _ _ _ _ h => h)

theorem has_sf_mul192x64 {Γ : Env} (h : Γ.Sat softFloatSpecs) :
    Γ.Has "sf_mul192x64" sfMul192x64Spec := has_pure h (i := 19) rfl (fun _ _ _ _ _ h => h)

theorem has_sf_mul192_norm {Γ : Env} (h : Γ.Sat softFloatSpecs) :
    Γ.Has "sf_mul192_norm" sfMul192NormSpec := has_pure h (i := 20) rfl (fun _ _ _ _ _ h => h)

theorem has_sf_of_sci_small {Γ : Env} (h : Γ.Sat softFloatSpecs) :
    Γ.Has "sf_of_sci_small" sfOfSciSmallSpec := has_pure h (i := 21) rfl (fun _ _ _ _ _ h => h)

theorem has_sf_of_sci_large {Γ : Env} (h : Γ.Sat softFloatSpecs) :
    Γ.Has "sf_of_sci_large" sfOfSciLargeSpec := has_pure h (i := 22) rfl (fun _ _ _ _ _ h => h)

theorem has_sf_of_sci_u64 {Γ : Env} (h : Γ.Sat softFloatSpecs) :
    Γ.Has "sf_of_sci_u64" sfOfSciU64Spec := has_pure h (i := 23) rfl (fun _ _ _ _ _ h => h)

theorem has_lcnf_float_bin {Γ : Env} (h : Γ.Sat softFloatSpecs) :
    Γ.Has "lcnf_float_bin" lcnfFloatBinSpec := has_exit h (i := 24) rfl

theorem has_lcnf_float_un {Γ : Env} (h : Γ.Sat softFloatSpecs) :
    Γ.Has "lcnf_float_un" lcnfFloatUnSpec := has_exit h (i := 25) rfl

theorem has_lcnf_float_of_sci {Γ : Env} (h : Γ.Sat softFloatSpecs) :
    Γ.Has "lcnf_float_of_sci" lcnfFloatOfSciSpec := has_exit h (i := 26) rfl

end

end LeanQbe.T.LeanLCNF.Runtime.SoftFloat
