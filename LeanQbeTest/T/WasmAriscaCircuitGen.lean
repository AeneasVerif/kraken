/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/-!
# Parametric Structural BitVec Arithmetic Circuits (`WasmAriscaCircuitGen`)

Compact, zero-bloat (`def`-only) library of structural `BitVec` circuit generators mirroring
upstream `arisca/tests/test_arithmetic.rs`, `arisca_certgen_cpp/tests/test_certgen.cpp`, and the
PPG/Accumulator/FSA families of `Aoki`, `GenMul`, and `multgen`.
-/

set_option autoImplicit false

namespace LeanQbeTest.T.WasmAriscaCircuitGen

public section

/-- Branchless 2-to-1 `BitVec w` multiplexer driven by 1-bit selector `c`. -/
@[expose] def bvMux {w : Nat} (c : BitVec 1) (t f : BitVec w) : BitVec w :=
  let mask := BitVec.signExtend w c
  (mask &&& t) ||| (~~~mask &&& f)

/-- Unsigned `a ≥ b` comparator bit (`1#1` iff `a ≥ b`, computed via `(w+1)`-bit borrow). -/
@[expose] def bvGeBit {w : Nat} (a b : BitVec w) : BitVec 1 :=
  let diff := a.setWidth (w + 1) - b.setWidth (w + 1)
  ((diff >>> w).setWidth 1) ^^^ 1#1

/-- Full-adder sum bit. -/
@[expose] def faSum (a b c : BitVec 1) : BitVec 1 :=
  a ^^^ b ^^^ c

/-- Full-adder carry-out bit. -/
@[expose] def faCarry (a b c : BitVec 1) : BitVec 1 :=
  (a &&& b) ||| ((a ^^^ b) &&& c)

/-- Iterative `w`-bit ripple-carry adder loop with carry-in `cin`. -/
@[expose]
def rippleAddLoop : Nat → (w i : Nat) → BitVec w → BitVec w → BitVec 1 → BitVec w → BitVec w
  | 0, _, _, _, _, _, acc => acc
  | n + 1, w, i, a, b, cin, acc =>
    let ai := (a >>> i).setWidth 1
    let bi := (b >>> i).setWidth 1
    let sum := ((faSum ai bi cin).setWidth w) <<< i
    let cout := faCarry ai bi cin
    rippleAddLoop n w (i + 1) a b cout (acc ||| sum)

/-- Structural `w`-bit ripple-carry adder with carry-in `cin`. -/
@[expose] def rippleAdd (w : Nat) (a b : BitVec w) (cin : BitVec 1 := 0#1) : BitVec w :=
  rippleAddLoop w w 0 a b cin 0#w

/-- 4-bit carry-lookahead block returning `(sum4, groupCout)`. -/
@[expose] def cla4Block (a b : BitVec 4) (cin : BitVec 1) : BitVec 4 × BitVec 1 :=
  let a0 := a.setWidth 1
  let b0 := b.setWidth 1
  let a1 := (a >>> 1).setWidth 1
  let b1 := (b >>> 1).setWidth 1
  let a2 := (a >>> 2).setWidth 1
  let b2 := (b >>> 2).setWidth 1
  let a3 := (a >>> 3).setWidth 1
  let b3 := (b >>> 3).setWidth 1
  let p0 := a0 ^^^ b0
  let g0 := a0 &&& b0
  let p1 := a1 ^^^ b1
  let g1 := a1 &&& b1
  let p2 := a2 ^^^ b2
  let g2 := a2 &&& b2
  let p3 := a3 ^^^ b3
  let g3 := a3 &&& b3
  let c1 := g0 ||| (p0 &&& cin)
  let c2 := g1 ||| (p1 &&& g0) ||| (p1 &&& p0 &&& cin)
  let c3 := g2 ||| (p2 &&& g1) ||| (p2 &&& p1 &&& g0) ||| (p2 &&& p1 &&& p0 &&& cin)
  let c4 := g3 ||| (p3 &&& c3)
  let sum4 :=
    (p0 ^^^ cin).setWidth 4 |||
    (((p1 ^^^ c1).setWidth 4) <<< 1) |||
    (((p2 ^^^ c2).setWidth 4) <<< 2) |||
    (((p3 ^^^ c3).setWidth 4) <<< 3)
  (sum4, c4)

/-- 4-bit-block carry-lookahead / carry-ripple hybrid adder loop (`w = 4 * blocks`). -/
@[expose] def claAddLoop : Nat → (w i : Nat) → BitVec w → BitVec w → BitVec 1 → BitVec w → BitVec w
  | 0, _, _, _, _, _, acc => acc
  | k + 1, w, i, a, b, cin, acc =>
    let ai := (a >>> (4 * i)).setWidth 4
    let bi := (b >>> (4 * i)).setWidth 4
    let blk := cla4Block ai bi cin
    let acc' := acc ||| ((blk.1.setWidth w) <<< (4 * i))
    claAddLoop k w (i + 1) a b blk.2 acc'

/-- Structural Carry-Lookahead Adder over `4`-bit blocks (`w = 4 * blocks`). -/
@[expose] def claAdd (w : Nat) (a b : BitVec w) : BitVec w :=
  claAddLoop (w / 4) w 0 a b 0#1 0#w

/-- Shift-and-add multiplier accumulation loop (`a * b` in `BitVec w`). -/
@[expose] def shiftAddMulLoop : Nat → (w i : Nat) → BitVec w → BitVec w → BitVec w → BitVec w
  | 0, _, _, _, _, acc => acc
  | n + 1, w, i, a, b, acc =>
    let bi := (b >>> i).setWidth 1
    let pp := (a &&& BitVec.signExtend w bi) <<< i
    shiftAddMulLoop n w (i + 1) a b (acc + pp)

/-- Structural shift-and-add multiplier matching schoolbook partial-product accumulation. -/
@[expose] def shiftAddMul (w : Nat) (a b : BitVec w) : BitVec w :=
  shiftAddMulLoop w w 0 a b 0#w

/-- Structural array multiplier using `rippleAdd` for every partial-product accumulation. -/
@[expose] def arrayMulLoop : Nat → (w i : Nat) → BitVec w → BitVec w → BitVec w → BitVec w
  | 0, _, _, _, _, acc => acc
  | n + 1, w, i, a, b, acc =>
    let bi := (b >>> i).setWidth 1
    let pp := (a &&& BitVec.signExtend w bi) <<< i
    arrayMulLoop n w (i + 1) a b (rippleAdd w acc pp)

/-- Structural array multiplier (`AND` partial products + `rippleAdd` accumulation). -/
@[expose] def arrayMul (w : Nat) (a b : BitVec w) : BitVec w :=
  arrayMulLoop w w 0 a b 0#w

/-- Schoolbook `2*hw`-bit split-limb multiplier (cross-products of `hw`-bit limbs). -/
@[expose] def splitLimbMul (hw : Nat) (a b : BitVec (hw + hw)) : BitVec (hw + hw) :=
  let w := hw + hw
  let aLo := a.setWidth hw |>.setWidth w
  let aHi := (a >>> hw).setWidth w
  let bLo := b.setWidth hw |>.setWidth w
  let bHi := (b >>> hw).setWidth w
  let p00 := aLo * bLo
  let cross := aLo * bHi + aHi * bLo
  p00 + (cross <<< hw)

/-- 1-level Karatsuba `(2*hw)`-bit multiplier using 3 recursive multiplications. -/
@[expose] def karatsubaMul (hw : Nat) (a b : BitVec (hw + hw)) : BitVec (hw + hw) :=
  let w := hw + hw
  let aLo := a.setWidth hw |>.setWidth w
  let aHi := (a >>> hw).setWidth w
  let bLo := b.setWidth hw |>.setWidth w
  let bHi := (b >>> hw).setWidth w
  let z0 := aLo * bLo
  let z2 := aHi * bHi
  let z1 := (aLo + aHi) * (bLo + bHi) - z0 - z2
  z0 + (z1 <<< hw)

/-- Radix-4 Modified Booth partial-product generator + accumulation loop (`w = 2 * groups`). -/
@[expose] def booth4Loop : Nat → (w i : Nat) → BitVec w → BitVec (w + 1) → BitVec w → BitVec w
  | 0, _, _, _, _, acc => acc
  | k + 1, w, i, a, bShifted, acc =>
    let grp := (bShifted >>> (2 * i)).setWidth 3
    let b0 := grp.setWidth 1
    let b1 := (grp >>> 1).setWidth 1
    let b2 := (grp >>> 2).setWidth 1
    let is1 := b0 ^^^ b1
    let is2 := (b1 ^^^ b2) &&& ~~~is1
    let mag := (a &&& BitVec.signExtend w is1) ||| ((a <<< 1) &&& BitVec.signExtend w is2)
    let pp := bvMux b2 (-mag) mag
    booth4Loop k w (i + 1) a bShifted (acc + (pp <<< (2 * i)))

/-- Radix-4 Booth multiplier (`w` even, `multgen`-style PPG). -/
@[expose] def booth4Mul (w : Nat) (a b : BitVec w) : BitVec w :=
  let bShifted := b.setWidth (w + 1) <<< 1
  booth4Loop (w / 2) w 0 a bShifted 0#w

/-- 4-lane dot product `∑_{i=0..3} a_i * b_i`. -/
@[expose] def dotProd4 {w : Nat} (a0 a1 a2 a3 b0 b1 b2 b3 : BitVec w) : BitVec w :=
  a0 * b0 + a1 * b1 + a2 * b2 + a3 * b3

/-- 8-lane dot product. -/
@[expose] def dotProd8 {w : Nat} (a0 a1 a2 a3 a4 a5 a6 a7 b0 b1 b2 b3 b4 b5 b6 b7 : BitVec w) :
    BitVec w :=
  dotProd4 a0 a1 a2 a3 b0 b1 b2 b3 + dotProd4 a4 a5 a6 a7 b4 b5 b6 b7

/-- 16-lane dot product (matching upstream `arisca/examples/dotproduct.aig` lane count). -/
@[expose] def dotProd16 {w : Nat}
    (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15
     b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 : BitVec w) : BitVec w :=
  dotProd8 a0 a1 a2 a3 a4 a5 a6 a7 b0 b1 b2 b3 b4 b5 b6 b7 +
  dotProd8 a8 a9 a10 a11 a12 a13 a14 a15 b8 b9 b10 b11 b12 b13 b14 b15

/-- Bit-serial restoring unsigned division loop returning `(quotient, remainder)`. -/
@[expose] def restoringDivLoop : Nat → (w : Nat) → BitVec w → BitVec w → BitVec w →
    BitVec (w + 1) → BitVec w × BitVec w
  | 0, w, _, _, q, r => (q, r.setWidth w)
  | n + 1, w, num, den, q, r =>
    let bit := ((num >>> n).setWidth 1).setWidth (w + 1)
    let rNext := (r <<< 1) ||| bit
    let denExt := den.setWidth (w + 1)
    let ge := bvGeBit rNext denExt
    let rOut := bvMux ge (rNext - denExt) rNext
    let qOut := (q <<< 1) ||| ge.setWidth w
    restoringDivLoop n w num den qOut rOut

/-- Structural restoring unsigned divider/remainder circuit `(q, r)` satisfying
`q * den + r = num` in `BitVec (2 * w)` for all `num, den : BitVec w`. -/
@[expose] def restoringDivRem (w : Nat) (num den : BitVec w) : BitVec w × BitVec w :=
  restoringDivLoop w w num den 0#w 0#(w + 1)

end

end LeanQbeTest.T.WasmAriscaCircuitGen
