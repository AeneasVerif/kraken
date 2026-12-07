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
  fun (a, ()) m Q _ => Q (f a, ()) m

def sfPureSpec2 (f : BitVec 64 → BitVec 64 → BitVec 64) : Spec [i64, i64] [i64] :=
  fun (a, b, ()) m Q _ => Q (f a b, ()) m

def sfPureSpec3 (f : BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64) :
    Spec [i64, i64, i64] [i64] :=
  fun (a, b, c, ()) m Q _ => Q (f a b c, ()) m

def sfPureSpec4 (f : BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64) :
    Spec [i64, i64, i64, i64] [i64] :=
  fun (a, b, c, d, ()) m Q _ => Q (f a b c d, ()) m

def sfPureSpec4_4
    (f : BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 →
      BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64) :
    Spec [i64, i64, i64, i64] [i64, i64, i64, i64] :=
  fun (a, b, c, d, ()) m Q _ =>
    let p := f a b c d
    Q (p.1, p.2.1, p.2.2.1, p.2.2.2, ()) m

def sfPureSpec6_4
    (f : BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 →
      BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64) :
    Spec [i64, i64, i64, i64, i64, i64] [i64, i64, i64, i64] :=
  fun (a2, a1, a0, b2, b1, b0, ()) m Q _ =>
    let p := f a2 a1 a0 b2 b1 b0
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
  ext i; simp [sfNeg, sfSignMask]

theorem sfAbs_idem (a : BitVec 64) : sfAbs (sfAbs a) = sfAbs a := by
  ext i; simp [sfAbs, sfAbsMask]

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

theorem sfOfSciU64_zero (neg e : BitVec 64) : sfOfSciU64 0#64 neg e = sfPosZero := by
  simp [sfOfSciU64, sfPosZero]

theorem sfOfSciU64_rne_cf1 :
    sfOfSciU64 3507665085003296281#64 1#64 73#64 = 0x34A1339818257F0F#64 := by decide

theorem sfOfSciU64_rne_cf2 :
    sfOfSciU64 7120190517612959703#64 0#64 120#64 = 0x5CC3220DCD5899FD#64 := by decide

theorem sfOfSciU64_rne_cf3 :
    sfOfSciU64 7555784487484408317#64 0#64 227#64 = 0x72FBAA1DBF614551#64 := by decide

theorem sfOfSciU64_rne_cf_worst :
    sfOfSciU64 16525611975952477901#64 0#64 55#64 = 0x4F5762068A24FD55#64 := by decide

private theorem nat_two_mul_or_one (k : Nat) : (2 * k ||| 1) = 2 * k + 1 := by
  apply Nat.eq_of_testBit_eq; intro i
  rw [Nat.testBit_or]
  cases i with
  | zero =>
    have hodd : (2 * k + 1) % 2 = 1 := by omega
    simp [Nat.testBit_zero, Nat.mul_mod_right, hodd]
  | succ j =>
    have h1 : (1 : Nat).testBit (j + 1) = false :=
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (by decide : 1 < 2 ^ 1)
        (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 1 ≤ j + 1)))
    rw [h1, Bool.or_false, Nat.testBit, Nat.testBit, Nat.shiftRight_eq_div_pow,
      Nat.shiftRight_eq_div_pow]
    have hp : 2 ^ (j + 1) = 2 * 2 ^ j := by rw [Nat.pow_succ, Nat.mul_comm]
    rw [hp, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul,
      show (2 * k + 1) / 2 = k by omega, show (2 * k) / 2 = k by omega]

private theorem nat_four_mul_or_lt4 (k b : Nat) (hb : b < 4) : (4 * k ||| b) = 4 * k + b := by
  apply Nat.eq_of_testBit_eq; intro i
  rw [Nat.testBit_or]
  match i with
  | 0 =>
    simp only [Nat.testBit_zero]
    have h1 : 4 * k % 2 = 0 := by omega
    have h2 : (4 * k + b) % 2 = b % 2 := by omega
    simp [h1, h2]
  | 1 =>
    simp only [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.pow_one]
    have h1 : (4 * k / 2) % 2 = 0 := by omega
    have h2 : ((4 * k + b) / 2) % 2 = (b / 2) % 2 := by omega
    simp [h1, h2]
  | j + 2 =>
    have h1 : b.testBit (j + 2) = false :=
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (show b < 2 ^ 2 by omega)
        (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 2 ≤ j + 2)))
    rw [h1, Bool.or_false, Nat.testBit, Nat.testBit, Nat.shiftRight_eq_div_pow,
      Nat.shiftRight_eq_div_pow]
    have hp : 2 ^ (j + 2) = 4 * 2 ^ j := by
      rw [Nat.pow_add, show (2 ^ 2 : Nat) = 4 by decide, Nat.mul_comm]
    rw [hp, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul,
      show (4 * k + b) / 4 = k by omega, show (4 * k) / 4 = k by omega]

/-- Exact single-step arithmetic invariant of the binary restoring division loop (`sfDivStep`):
when `rem < d` and `q < 2^63`, stepping preserves `q' * d + rem' = 2 * (q * d + rem)` and
`rem' < d`. -/
theorem sfDivStep_arith {d rem q : BitVec 64} (hd : 2 ^ 63 ≤ d.toNat)
    (hrem : rem.toNat < d.toNat) (hq : q.toNat < 2 ^ 63) :
    let p := sfDivStep d rem q
    p.1.toNat < d.toNat ∧
    p.2.toNat * d.toNat + p.1.toNat = 2 * (q.toNat * d.toNat + rem.toNat) := by
  have hdLt : d.toNat < 2 ^ 64 := d.isLt
  have hremLt : rem.toNat < 2 ^ 64 := rem.isLt
  unfold sfDivStep
  have hovf : (rem >>> 63).toNat = rem.toNat / 2 ^ 63 := by
    simp [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  have hr2 : (rem <<< 1).toNat = (2 * rem.toNat) % 2 ^ 64 := by
    simp [BitVec.toNat_shiftLeft]; omega
  have hq1 : (q <<< 1).toNat = 2 * q.toNat := by
    rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.pow_one, Nat.mul_comm,
      Nat.mod_eq_of_lt (by omega)]
  have hq1Or : ((q <<< 1) ||| 1#64).toNat = 2 * q.toNat + 1 := by
    rw [BitVec.toNat_or, show (1#64 : BitVec 64).toNat = 1 from rfl, hq1, nat_two_mul_or_one]
  by_cases hc : ((rem >>> 63) != 0#64 || d ≤ rem <<< 1) = true
  · simp only [hc, ↓reduceIte]
    have hge : d.toNat ≤ 2 * rem.toNat := by
      simp only [Bool.or_eq_true, bne_iff_ne, ne_eq, BitVec.le_def] at hc
      rcases hc with h1 | h2
      · have hne : (rem >>> 63).toNat ≠ 0 := fun h0 => h1 (BitVec.eq_of_toNat_eq h0)
        omega
      · have h2' : d.toNat ≤ (2 * rem.toNat) % 2 ^ 64 := by simpa [hr2] using h2
        have hle := Nat.mod_le (2 * rem.toNat) (2 ^ 64)
        omega
    have hsub : ((rem <<< 1) - d).toNat = 2 * rem.toNat - d.toNat := by
      rw [BitVec.toNat_sub, hr2]
      by_cases hbig : 2 * rem.toNat < 2 ^ 64
      · rw [Nat.mod_eq_of_lt hbig]
        have : (2 ^ 64 - d.toNat + 2 * rem.toNat) = 2 ^ 64 + (2 * rem.toNat - d.toNat) := by omega
        rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
      · have hm : (2 * rem.toNat) % 2 ^ 64 = 2 * rem.toNat - 2 ^ 64 := by omega
        rw [hm]
        have : 2 ^ 64 - d.toNat + (2 * rem.toNat - 2 ^ 64) = 2 * rem.toNat - d.toNat := by omega
        rw [this, Nat.mod_eq_of_lt (by omega)]
    rw [hsub, hq1Or]
    constructor
    · omega
    · rw [Nat.add_mul, Nat.one_mul, Nat.mul_add, ← Nat.mul_assoc]; omega
  · simp only [hc, Bool.false_eq_true, ↓reduceIte]
    have hlt : 2 * rem.toNat < d.toNat := by
      simp only [Bool.or_eq_true, bne_iff_ne, ne_eq, decide_eq_true_eq, not_or,
        Classical.not_not] at hc
      have h0 : (rem >>> 63).toNat = 0 := congrArg BitVec.toNat hc.1
      have hrem63 : rem.toNat < 2 ^ 63 := by omega
      have hr2' : (rem <<< 1).toNat = 2 * rem.toNat := by
        rw [hr2, Nat.mod_eq_of_lt (by omega)]
      have h2 : ¬ (d.toNat ≤ (rem <<< 1).toNat) := by
        intro hle
        exact hc.2 (BitVec.le_def.mpr hle)
      rw [hr2'] at h2
      omega
    have hr2' : (rem <<< 1).toNat = 2 * rem.toNat := by
      rw [hr2, Nat.mod_eq_of_lt (by omega)]
    rw [hr2', hq1]
    constructor
    · exact hlt
    · rw [Nat.mul_add, ← Nat.mul_assoc]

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
    split
    · rw [BitVec.toNat_and, show (3#64 : BitVec 64).toNat = 2 ^ 2 - 1 from rfl,
        Nat.and_two_pow_sub_one_eq_mod]
      exact Nat.mod_lt _ (by decide)
    · decide
  unfold sfSqrtStep
  have hremSh : (rem <<< 2).toNat = 4 * rem.toNat := by
    rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, show 2 ^ 2 = 4 from rfl, Nat.mul_comm,
      Nat.mod_eq_of_lt (by omega)]
  have hrem1 : ((rem <<< 2) ||| b2).toNat = 4 * rem.toNat + b2.toNat := by
    rw [BitVec.toNat_or, hremSh, nat_four_mul_or_lt4 _ _ hb2Lt]
  have hqSh2 : (q <<< 2).toNat = 4 * q.toNat := by
    rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, show 2 ^ 2 = 4 from rfl, Nat.mul_comm,
      Nat.mod_eq_of_lt (by omega)]
  have htrial : ((q <<< 2) ||| 1#64).toNat = 4 * q.toNat + 1 := by
    rw [BitVec.toNat_or, show (1#64 : BitVec 64).toNat = 1 from rfl, hqSh2,
      nat_four_mul_or_lt4 _ 1 (by decide)]
  have hq1 : (q <<< 1).toNat = 2 * q.toNat := by
    rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.pow_one, Nat.mul_comm,
      Nat.mod_eq_of_lt (by omega)]
  have hq1Or : ((q <<< 1) ||| 1#64).toNat = 2 * q.toNat + 1 := by
    rw [BitVec.toNat_or, show (1#64 : BitVec 64).toNat = 1 from rfl, hq1, nat_two_mul_or_one]
  let p :=
    if ((q <<< 2) ||| 1#64) ≤ ((rem <<< 2) ||| b2) then
      ((q <<< 1) ||| 1#64, ((rem <<< 2) ||| b2) - ((q <<< 2) ||| 1#64))
    else (q <<< 1, (rem <<< 2) ||| b2)
  change p.2.toNat ≤ 2 * p.1.toNat ∧
    p.1.toNat * p.1.toNat + p.2.toNat = 4 * (q.toNat * q.toNat + rem.toNat) + b2.toNat
  dsimp only [p]
  by_cases hge : ((q <<< 2) ||| 1#64) ≤ ((rem <<< 2) ||| b2)
  · simp only [hge, ↓reduceIte]
    have hleN : 4 * q.toNat + 1 ≤ 4 * rem.toNat + b2.toNat := by
      have := BitVec.le_def.mp hge; rwa [htrial, hrem1] at this
    have hsub : (((rem <<< 2) ||| b2) - ((q <<< 2) ||| 1#64)).toNat =
        4 * rem.toNat + b2.toNat - (4 * q.toNat + 1) := by
      rw [BitVec.toNat_sub, hrem1, htrial]
      have : 2 ^ 64 - (4 * q.toNat + 1) + (4 * rem.toNat + b2.toNat) =
          2 ^ 64 + (4 * rem.toNat + b2.toNat - (4 * q.toNat + 1)) := by omega
      rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
    rw [hq1Or, hsub]
    constructor
    · omega
    · have hsq : (2 * q.toNat + 1) * (2 * q.toNat + 1) =
          4 * (q.toNat * q.toNat) + 4 * q.toNat + 1 := by
        rw [Nat.mul_add, Nat.add_mul, Nat.add_mul, Nat.mul_one, Nat.one_mul,
          Nat.mul_assoc, ← Nat.mul_assoc q.toNat 2 q.toNat, Nat.mul_comm q.toNat 2,
          Nat.mul_assoc, ← Nat.mul_assoc 2 2]; omega
      rw [hsq, Nat.mul_add]; omega
  · simp only [hge, ↓reduceIte]
    have hltN : 4 * rem.toNat + b2.toNat < 4 * q.toNat + 1 := by
      have := mt BitVec.le_def.mpr hge; rw [htrial, hrem1] at this; omega
    rw [hq1, hrem1]
    constructor
    · omega
    · have hsq : (2 * q.toNat) * (2 * q.toNat) = 4 * (q.toNat * q.toNat) := by
        rw [Nat.mul_assoc, ← Nat.mul_assoc q.toNat 2 q.toNat, Nat.mul_comm q.toNat 2,
          Nat.mul_assoc, ← Nat.mul_assoc 2 2]
      rw [hsq, Nat.mul_add]; omega

/-! ## 5. `softFloatSpecs` Table Accessors -/

theorem softFloatSpecs_nodup : (softFloatSpecs.map SpecEntry.name).Nodup := by
  decide

theorem has_sf_shr_sticky {Γ : Env} (h : Γ.Sat softFloatSpecs) :
    Γ.Has "sf_shr_sticky" sfShrStickySpec :=
  Env.Sat.has (e := ⟨"sf_shr_sticky", [i64, i64], [i64], sfShrStickySpec, true⟩)
    h (List.mem_of_getElem? (i := 0) rfl) (by xfree)

theorem has_sf_round_pack {Γ : Env} (h : Γ.Sat softFloatSpecs) :
    Γ.Has "sf_round_pack" sfRoundPackSpec :=
  Env.Sat.has (e := ⟨"sf_round_pack", [i64, i64, i64], [i64], sfRoundPackSpec, true⟩)
    h (List.mem_of_getElem? (i := 1) rfl) (by xfree)

theorem has_sf_add {Γ : Env} (h : Γ.Sat softFloatSpecs) :
    Γ.Has "sf_add" sfAddSpec :=
  Env.Sat.has (e := ⟨"sf_add", [i64, i64], [i64], sfAddSpec, true⟩)
    h (List.mem_of_getElem? (i := 2) rfl) (by xfree)

theorem has_sf_sub {Γ : Env} (h : Γ.Sat softFloatSpecs) :
    Γ.Has "sf_sub" sfSubSpec :=
  Env.Sat.has (e := ⟨"sf_sub", [i64, i64], [i64], sfSubSpec, true⟩)
    h (List.mem_of_getElem? (i := 3) rfl) (by xfree)

theorem has_sf_mul {Γ : Env} (h : Γ.Sat softFloatSpecs) :
    Γ.Has "sf_mul" sfMulSpec :=
  Env.Sat.has (e := ⟨"sf_mul", [i64, i64], [i64], sfMulSpec, true⟩)
    h (List.mem_of_getElem? (i := 4) rfl) (by xfree)

theorem has_sf_div_u64_exact {Γ : Env} (h : Γ.Sat softFloatSpecs) :
    Γ.Has "sf_div_u64_exact" sfDivU64ExactSpec :=
  Env.Sat.has (e := ⟨"sf_div_u64_exact", [i64, i64, i64, i64], [i64], sfDivU64ExactSpec, true⟩)
    h (List.mem_of_getElem? (i := 5) rfl) (by xfree)

theorem has_sf_div {Γ : Env} (h : Γ.Sat softFloatSpecs) :
    Γ.Has "sf_div" sfDivSpec :=
  Env.Sat.has (e := ⟨"sf_div", [i64, i64], [i64], sfDivSpec, true⟩)
    h (List.mem_of_getElem? (i := 6) rfl) (by xfree)

theorem has_sf_sqrt {Γ : Env} (h : Γ.Sat softFloatSpecs) :
    Γ.Has "sf_sqrt" sfSqrtSpec :=
  Env.Sat.has (e := ⟨"sf_sqrt", [i64], [i64], sfSqrtSpec, true⟩)
    h (List.mem_of_getElem? (i := 7) rfl) (by xfree)

theorem has_sf_beq {Γ : Env} (h : Γ.Sat softFloatSpecs) :
    Γ.Has "sf_beq" sfBeqSpec :=
  Env.Sat.has (e := ⟨"sf_beq", [i64, i64], [i64], sfBeqSpec, true⟩)
    h (List.mem_of_getElem? (i := 8) rfl) (by xfree)

theorem has_sf_lt {Γ : Env} (h : Γ.Sat softFloatSpecs) :
    Γ.Has "sf_lt" sfLtSpec :=
  Env.Sat.has (e := ⟨"sf_lt", [i64, i64], [i64], sfLtSpec, true⟩)
    h (List.mem_of_getElem? (i := 9) rfl) (by xfree)

theorem has_sf_le {Γ : Env} (h : Γ.Sat softFloatSpecs) :
    Γ.Has "sf_le" sfLeSpec :=
  Env.Sat.has (e := ⟨"sf_le", [i64, i64], [i64], sfLeSpec, true⟩)
    h (List.mem_of_getElem? (i := 10) rfl) (by xfree)

theorem has_sf_fmin {Γ : Env} (h : Γ.Sat softFloatSpecs) :
    Γ.Has "sf_fmin" sfFminSpec :=
  Env.Sat.has (e := ⟨"sf_fmin", [i64, i64], [i64], sfFminSpec, true⟩)
    h (List.mem_of_getElem? (i := 11) rfl) (by xfree)

theorem has_sf_fmax {Γ : Env} (h : Γ.Sat softFloatSpecs) :
    Γ.Has "sf_fmax" sfFmaxSpec :=
  Env.Sat.has (e := ⟨"sf_fmax", [i64, i64], [i64], sfFmaxSpec, true⟩)
    h (List.mem_of_getElem? (i := 12) rfl) (by xfree)

theorem has_sf_floor {Γ : Env} (h : Γ.Sat softFloatSpecs) :
    Γ.Has "sf_floor" sfFloorSpec :=
  Env.Sat.has (e := ⟨"sf_floor", [i64], [i64], sfFloorSpec, true⟩)
    h (List.mem_of_getElem? (i := 13) rfl) (by xfree)

theorem has_sf_ceil {Γ : Env} (h : Γ.Sat softFloatSpecs) :
    Γ.Has "sf_ceil" sfCeilSpec :=
  Env.Sat.has (e := ⟨"sf_ceil", [i64], [i64], sfCeilSpec, true⟩)
    h (List.mem_of_getElem? (i := 14) rfl) (by xfree)

theorem has_sf_round {Γ : Env} (h : Γ.Sat softFloatSpecs) :
    Γ.Has "sf_round" sfRoundSpec :=
  Env.Sat.has (e := ⟨"sf_round", [i64], [i64], sfRoundSpec, true⟩)
    h (List.mem_of_getElem? (i := 15) rfl) (by xfree)

theorem has_sf_to_u64 {Γ : Env} (h : Γ.Sat softFloatSpecs) :
    Γ.Has "sf_to_u64" sfToU64Spec :=
  Env.Sat.has (e := ⟨"sf_to_u64", [i64], [i64], sfToU64Spec, true⟩)
    h (List.mem_of_getElem? (i := 16) rfl) (by xfree)

theorem has_sf_to_i64 {Γ : Env} (h : Γ.Sat softFloatSpecs) :
    Γ.Has "sf_to_i64" sfToI64Spec :=
  Env.Sat.has (e := ⟨"sf_to_i64", [i64], [i64], sfToI64Spec, true⟩)
    h (List.mem_of_getElem? (i := 17) rfl) (by xfree)

theorem has_sf_of_u64 {Γ : Env} (h : Γ.Sat softFloatSpecs) :
    Γ.Has "sf_of_u64" sfOfU64Spec :=
  Env.Sat.has (e := ⟨"sf_of_u64", [i64], [i64], sfOfU64Spec, true⟩)
    h (List.mem_of_getElem? (i := 18) rfl) (by xfree)

theorem has_sf_mul192x64 {Γ : Env} (h : Γ.Sat softFloatSpecs) :
    Γ.Has "sf_mul192x64" sfMul192x64Spec :=
  Env.Sat.has
    (e := ⟨"sf_mul192x64", [i64, i64, i64, i64], [i64, i64, i64, i64], sfMul192x64Spec, true⟩)
    h (List.mem_of_getElem? (i := 19) rfl) (by xfree)

theorem has_sf_mul192_norm {Γ : Env} (h : Γ.Sat softFloatSpecs) :
    Γ.Has "sf_mul192_norm" sfMul192NormSpec :=
  Env.Sat.has
    (e := ⟨"sf_mul192_norm", [i64, i64, i64, i64, i64, i64], [i64, i64, i64, i64],
      sfMul192NormSpec, true⟩)
    h (List.mem_of_getElem? (i := 20) rfl) (by xfree)

theorem has_sf_of_sci_small {Γ : Env} (h : Γ.Sat softFloatSpecs) :
    Γ.Has "sf_of_sci_small" sfOfSciSmallSpec :=
  Env.Sat.has (e := ⟨"sf_of_sci_small", [i64, i64, i64], [i64], sfOfSciSmallSpec, true⟩)
    h (List.mem_of_getElem? (i := 21) rfl) (by xfree)

theorem has_sf_of_sci_large {Γ : Env} (h : Γ.Sat softFloatSpecs) :
    Γ.Has "sf_of_sci_large" sfOfSciLargeSpec :=
  Env.Sat.has (e := ⟨"sf_of_sci_large", [i64, i64, i64], [i64], sfOfSciLargeSpec, true⟩)
    h (List.mem_of_getElem? (i := 22) rfl) (by xfree)

theorem has_sf_of_sci_u64 {Γ : Env} (h : Γ.Sat softFloatSpecs) :
    Γ.Has "sf_of_sci_u64" sfOfSciU64Spec :=
  Env.Sat.has (e := ⟨"sf_of_sci_u64", [i64, i64, i64], [i64], sfOfSciU64Spec, true⟩)
    h (List.mem_of_getElem? (i := 23) rfl) (by xfree)

theorem has_lcnf_float_bin {Γ : Env} (h : Γ.Sat softFloatSpecs) :
    Γ.Has "lcnf_float_bin" lcnfFloatBinSpec :=
  Env.Sat.has_of_noExit_false
    (e := ⟨"lcnf_float_bin", [i64, i64, i64, i64], [i64], lcnfFloatBinSpec, false⟩)
    h (List.mem_of_getElem? (i := 24) rfl) rfl

theorem has_lcnf_float_un {Γ : Env} (h : Γ.Sat softFloatSpecs) :
    Γ.Has "lcnf_float_un" lcnfFloatUnSpec :=
  Env.Sat.has_of_noExit_false
    (e := ⟨"lcnf_float_un", [i64, i64, i64], [i64], lcnfFloatUnSpec, false⟩)
    h (List.mem_of_getElem? (i := 25) rfl) rfl

theorem has_lcnf_float_of_sci {Γ : Env} (h : Γ.Sat softFloatSpecs) :
    Γ.Has "lcnf_float_of_sci" lcnfFloatOfSciSpec :=
  Env.Sat.has_of_noExit_false
    (e := ⟨"lcnf_float_of_sci", [i64, i64, i64, i64], [i64], lcnfFloatOfSciSpec, false⟩)
    h (List.mem_of_getElem? (i := 26) rfl) rfl

end

end LeanQbe.T.LeanLCNF.Runtime.SoftFloat
