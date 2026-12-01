module

public import Std.Tactic.BVDecide.Bitblast.BVExpr.Basic

/-!
# Structural Gate-Level `BVExpr` Adder Circuit Library (`BvDecideQbeTest.AdderCircuits`)

Builds explicit bit-level combinational gate netlists (`BVExpr w` over `1`-bit
`and`/`or`/`xor`/`not` wires, DAG-shared by `BVExpr.extract` and balanced
`BVExpr.append`) mirroring every parametric adder architecture in
`BvDecideQbeTest.Adders` for scaling benchmarks across `bv_decide_qbe`,
`bv_decide_qbe.arisca`, and `bv_decide_qbe.cec` (`w = 8 .. 4096`):

- `bvRcaAdd`: Ripple-Carry Adder (`O(w)` gates, `O(w)` depth)
- `bvClaAdd`: Block Carry-Lookahead Adder (`blk = 4`)
- `bvCselAdd`: Block Carry-Select Adder (`blk = 4`)
- `bvCskipAdd`: Block Carry-Skip / Carry-Bypass Adder (`blk = 4`)
- `bvKoggeStoneAdd`: Kogge-Stone parallel-prefix adder (`O(w log w)` gates, `O(log w)` depth)
- `bvBrentKungAdd`: Brent-Kung parallel-prefix adder (`O(w)` gates, `2 log2 w` depth)
- `bvSklanskyAdd`: Sklansky divide-and-conquer parallel-prefix adder (`log2 w` depth)
- `bvLadnerFischerAdd`: Ladner-Fischer packed odd Sklansky + expansion parallel-prefix adder
- `bvHanCarlsonAdd`: Han-Carlson hybrid Kogge-Stone (odd) + expansion (even) parallel-prefix adder
- `bvCselKoggeStoneAdd`: Hybrid Carry-Select with Kogge-Stone blocks (`blk = 8`)
- `bvHanCarlsonRippleAdd`: Hybrid Han-Carlson low slice + Ripple tail (`tail = 4`)
- `bvBrentKungSkipAdd`: Hybrid Brent-Kung blocks + Carry-Skip (`blk = 4`)
- `bvCsaAdd3`: 3-operand Carry-Save compressor + pluggable parallel-prefix final adder (`a + b + c`)
- Mutated non-equivalent adders (`bvClaBugCarry`, `bvClaBugRare`, `bvCsaBrentKungBug`) for
  counterexample calibration.
-/

set_option autoImplicit false

public section

namespace BvDecideQbeTest.AdderCircuits

open Std.Tactic.BVDecide

abbrev W1 := BVExpr 1

@[inline] private def w0 : W1 := .const 0#1
@[inline] private def w1 : W1 := .const 1#1
@[inline] private def wNot (x : W1) : W1 := .un .not x
@[inline] private def wAnd (x y : W1) : W1 := .bin x .and y
@[inline] private def wOr (x y : W1) : W1 := .bin x .or y
@[inline] private def wXor (x y : W1) : W1 := .bin x .xor y
@[inline] private def wMux (sel t e : W1) : W1 := wOr (wAnd sel t) (wAnd (wNot sel) e)

@[inline] private def extractBits {w : Nat} (e : BVExpr w) : Array W1 :=
  Array.ofFn fun (i : Fin w) => .extract i.val 1 e

private def joinBitsAux (bits : Array W1) (lo len : Nat) : BVExpr len :=
  match len with
  | 0 => .const 0#0
  | 1 => bits.getD lo w0
  | n + 2 =>
    let len := n + 2
    let half := len / 2
    let loExpr := joinBitsAux bits lo half
    let hiExpr := joinBitsAux bits (lo + half) (len - half)
    .append hiExpr loExpr (by omega)
termination_by len

/-- Balanced `.append` tree reconstructing `BVExpr w` from LSB-first `bits : Array W1`. -/
def joinBits (w : Nat) (bits : Array W1) : BVExpr w :=
  joinBitsAux bits 0 w

@[inline] private def fullAdder (a b cin : W1) : W1 × W1 :=
  let p := wXor a b
  let s := wXor p cin
  let c := wOr (wAnd a b) (wAnd p cin)
  (s, c)

@[inline] private def gpOp (hi lo : W1 × W1) : W1 × W1 :=
  (wOr hi.1 (wAnd hi.2 lo.1), wAnd hi.2 lo.2)

private def rippleSlice (xs ys : Array W1) (lo len : Nat) (cin : W1) : Array W1 × W1 :=
  Id.run do
    let mut c := cin
    let mut out := Array.emptyWithCapacity len
    for i in [:len] do
      let idx := lo + i
      let (s, c') := fullAdder (xs.getD idx w0) (ys.getD idx w0) c
      out := out.push s
      c := c'
    return (out, c)

/-- 1. Ripple-Carry Adder (`O(w)` gates, `O(w)` depth). -/
def bvRcaAdd {w : Nat} (a b : BVExpr w) : BVExpr w :=
  let (ss, _) := rippleSlice (extractBits a) (extractBits b) 0 w w0
  joinBits w ss

/-- 2. Block Carry-Lookahead Adder (`blk` default 4). -/
def bvClaAdd {w : Nat} (a b : BVExpr w) (blk : Nat := 4) : BVExpr w :=
  Id.run do
    let blk := max 1 blk
    let xs := extractBits a
    let ys := extractBits b
    let mut c := w0
    let mut out := Array.emptyWithCapacity w
    let mut off := 0
    while off < w do
      let len := min blk (w - off)
      let mut ps := Array.emptyWithCapacity len
      let mut gs := Array.emptyWithCapacity len
      for j in [:len] do
        let xi := xs.getD (off + j) w0
        let yi := ys.getD (off + j) w0
        ps := ps.push (wXor xi yi)
        gs := gs.push (wAnd xi yi)
      let mut cs := Array.emptyWithCapacity (len + 1)
      cs := cs.push c
      for j in [:len] do
        let mut term := c
        for k in [:j + 1] do
          term := wAnd (ps.getD (j - k) w0) term
        let mut curG := gs.getD j w0
        for m in [:j] do
          let mut acc := gs.getD m w0
          for k in [m + 1 : j + 1] do
            acc := wAnd (ps.getD k w0) acc
          curG := wOr curG acc
        cs := cs.push (wOr curG term)
      for j in [:len] do
        out := out.push (wXor (ps.getD j w0) (cs.getD j w0))
      c := cs.getD len w0
      off := off + len
    return joinBits w out

/-- 3. Carry-Select Adder (`blk` default 4). -/
def bvCselAdd {w : Nat} (a b : BVExpr w) (blk : Nat := 4) : BVExpr w :=
  Id.run do
    let blk := max 1 blk
    let xs := extractBits a
    let ys := extractBits b
    let mut out := Array.emptyWithCapacity w
    let (s0, c0) := rippleSlice xs ys 0 (min blk w) w0
    let mut c := c0
    out := out ++ s0
    let mut off := min blk w
    while off < w do
      let len := min blk (w - off)
      let (zS, zC) := rippleSlice xs ys off len w0
      let (oS, oC) := rippleSlice xs ys off len w1
      for j in [:len] do
        out := out.push (wMux c (oS.getD j w0) (zS.getD j w0))
      c := wMux c oC zC
      off := off + len
    return joinBits w out

/-- 4. Carry-Skip / Carry-Bypass Adder (`blk` default 4). -/
def bvCskipAdd {w : Nat} (a b : BVExpr w) (blk : Nat := 4) : BVExpr w :=
  Id.run do
    let blk := max 1 blk
    let xs := extractBits a
    let ys := extractBits b
    let mut out := Array.emptyWithCapacity w
    let mut c := w0
    let mut off := 0
    while off < w do
      let len := min blk (w - off)
      let (sBlk, cRca) := rippleSlice xs ys off len c
      out := out ++ sBlk
      let mut blkProp := w1
      for j in [:len] do
        blkProp := wAnd blkProp (wXor (xs.getD (off + j) w0) (ys.getD (off + j) w0))
      c := wMux blkProp c cRca
      off := off + len
    return joinBits w out

private def initGP (xs ys : Array W1) (lo len : Nat) :
    Array (W1 × W1) × Array W1 := Id.run do
  let mut gp := Array.emptyWithCapacity len
  let mut p0 := Array.emptyWithCapacity len
  for i in [:len] do
    let xi := xs.getD (lo + i) w0
    let yi := ys.getD (lo + i) w0
    let pi := wXor xi yi
    gp := gp.push (wAnd xi yi, pi)
    p0 := p0.push pi
  return (gp, p0)

private def prefixSumsFromGP (p0 : Array W1) (gp : Array (W1 × W1)) (cin : W1) :
    Array W1 × W1 := Id.run do
  let len := p0.size
  let mut out := Array.emptyWithCapacity len
  for i in [:len] do
    let ci :=
      if i == 0 then cin
      else
        let (gi1, pi1) := gp.getD (i - 1) (w0, w0)
        wOr gi1 (wAnd pi1 cin)
    out := out.push (wXor (p0.getD i w0) ci)
  let cOut :=
    if len == 0 then cin
    else
      let (gl, pl) := gp.getD (len - 1) (w0, w0)
      wOr gl (wAnd pl cin)
  return (out, cOut)

private def koggeStoneGP (gp0 : Array (W1 × W1)) : Array (W1 × W1) := Id.run do
  let len := gp0.size
  let mut gp := gp0
  let mut step := 1
  while step < len do
    let mut nxt := gp
    for i in [step : len] do
      nxt := nxt.set! i (gpOp (gp.getD i (w0, w0)) (gp.getD (i - step) (w0, w0)))
    gp := nxt
    step := step * 2
  return gp

/-- 5. Kogge-Stone parallel-prefix adder (`O(w log w)` gates, `O(log w)` depth). -/
def bvKoggeStoneBits (xs ys : Array W1) : BVExpr xs.size :=
  let (gp0, p0) := initGP xs ys 0 xs.size
  let (ss, _) := prefixSumsFromGP p0 (koggeStoneGP gp0) w0
  joinBits xs.size ss

def bvKoggeStoneAdd {w : Nat} (a b : BVExpr w) : BVExpr w :=
  let (gp0, p0) := initGP (extractBits a) (extractBits b) 0 w
  let (ss, _) := prefixSumsFromGP p0 (koggeStoneGP gp0) w0
  joinBits w ss

private def largestPow2Le (n : Nat) : Nat := Id.run do
  let mut p := 1
  while p * 2 <= n do
    p := p * 2
  return p

private def brentKungGP (gp0 : Array (W1 × W1)) : Array (W1 × W1) := Id.run do
  let len := gp0.size
  let mut gp := gp0
  let mut step := 1
  while step < len do
    let mut nxt := gp
    let mut i := 2 * step - 1
    while i < len do
      nxt := nxt.set! i (gpOp (gp.getD i (w0, w0)) (gp.getD (i - step) (w0, w0)))
      i := i + 2 * step
    gp := nxt
    step := step * 2
  let mut d := largestPow2Le len / 2
  while d >= 1 do
    let mut nxt := gp
    let mut i := 2 * d - 1
    while i + d < len do
      nxt := nxt.set! (i + d) (gpOp (gp.getD (i + d) (w0, w0)) (gp.getD i (w0, w0)))
      i := i + 2 * d
    gp := nxt
    d := d / 2
  return gp

/-- 6. Brent-Kung parallel-prefix adder (`O(w)` gates, `2 log2 w` depth). -/
def bvBrentKungBits (xs ys : Array W1) : BVExpr xs.size :=
  let (gp0, p0) := initGP xs ys 0 xs.size
  let (ss, _) := prefixSumsFromGP p0 (brentKungGP gp0) w0
  joinBits xs.size ss

def bvBrentKungAdd {w : Nat} (a b : BVExpr w) : BVExpr w :=
  let (gp0, p0) := initGP (extractBits a) (extractBits b) 0 w
  let (ss, _) := prefixSumsFromGP p0 (brentKungGP gp0) w0
  joinBits w ss

private def sklanskyRec (gp : Array (W1 × W1)) (lo len : Nat) : Array (W1 × W1) :=
  if len <= 1 then gp
  else
    let half := len / 2
    let gp1 := sklanskyRec gp lo half
    let gp2 := sklanskyRec gp1 (lo + half) (len - half)
    let pivot := gp2.getD (lo + half - 1) (w0, w0)
    Id.run do
      let mut out := gp2
      for j in [:len - half] do
        let idx := lo + half + j
        out := out.set! idx (gpOp (out.getD idx (w0, w0)) pivot)
      return out
termination_by len

/-- 7. Sklansky divide-and-conquer parallel-prefix adder (`log2 w` depth). -/
def bvSklanskyAdd {w : Nat} (a b : BVExpr w) : BVExpr w :=
  let (gp0, p0) := initGP (extractBits a) (extractBits b) 0 w
  let (ss, _) := prefixSumsFromGP p0 (sklanskyRec gp0 0 w) w0
  joinBits w ss

/-- 8. Ladner-Fischer parallel-prefix adder (packed odd Sklansky + even expansion). -/
def bvLadnerFischerAdd {w : Nat} (a b : BVExpr w) : BVExpr w :=
  Id.run do
    let (gp0, p0) := initGP (extractBits a) (extractBits b) 0 w
    if w <= 1 then
      let (ss, _) := prefixSumsFromGP p0 gp0 w0
      return joinBits w ss
    let oddCnt := w / 2
    let mut oddGP := Array.emptyWithCapacity oddCnt
    for j in [:oddCnt] do
      oddGP := oddGP.push (gpOp (gp0.getD (2 * j + 1) (w0, w0)) (gp0.getD (2 * j) (w0, w0)))
    let oddSolved := sklanskyRec oddGP 0 oddCnt
    let mut full := gp0
    for j in [:oddCnt] do
      full := full.set! (2 * j + 1) (oddSolved.getD j (w0, w0))
    let mut i := 2
    while i < w do
      full := full.set! i (gpOp (full.getD i (w0, w0)) (full.getD (i - 1) (w0, w0)))
      i := i + 2
    let (ss, _) := prefixSumsFromGP p0 full w0
    return joinBits w ss

private def hanCarlsonGP (gp0 : Array (W1 × W1)) : Array (W1 × W1) := Id.run do
  let len := gp0.size
  if len <= 1 then return gp0
  let mut gp := gp0
  -- Stage 1: odd positions absorb preceding even neighbor.
  let mut nxt := gp
  let mut i := 1
  while i < len do
    nxt := nxt.set! i (gpOp (gp.getD i (w0, w0)) (gp.getD (i - 1) (w0, w0)))
    i := i + 2
  gp := nxt
  -- Kogge-Stone across odd positions (`stride = 2, 4, 8, ...`).
  let mut stride := 2
  while stride < len do
    let mut nxt2 := gp
    let mut j := 1 + stride
    while j < len do
      nxt2 := nxt2.set! j (gpOp (gp.getD j (w0, w0)) (gp.getD (j - stride) (w0, w0)))
      j := j + 2
    gp := nxt2
    stride := stride * 2
  -- Final expansion: even indices `>= 2` absorb `j - 1`.
  let mut out := gp
  let mut k := 2
  while k < len do
    out := out.set! k (gpOp (gp.getD k (w0, w0)) (gp.getD (k - 1) (w0, w0)))
    k := k + 2
  return out

/-- 9. Han-Carlson parallel-prefix adder (Kogge-Stone on odd nodes + final even step). -/
def bvHanCarlsonAdd {w : Nat} (a b : BVExpr w) : BVExpr w :=
  let (gp0, p0) := initGP (extractBits a) (extractBits b) 0 w
  let (ss, _) := prefixSumsFromGP p0 (hanCarlsonGP gp0) w0
  joinBits w ss

/-- 10. Hybrid 1: Carry-Select Adder with Kogge-Stone prefix blocks (`blk` default 8). -/
def bvCselKoggeStoneAdd {w : Nat} (a b : BVExpr w) (blk : Nat := 8) : BVExpr w :=
  Id.run do
    let blk := max 1 blk
    let xs := extractBits a
    let ys := extractBits b
    let mut out := Array.emptyWithCapacity w
    let firstLen := min blk w
    let (gpF, pF) := initGP xs ys 0 firstLen
    let (s0, c0) := prefixSumsFromGP pF (koggeStoneGP gpF) w0
    let mut c := c0
    out := out ++ s0
    let mut off := firstLen
    while off < w do
      let len := min blk (w - off)
      let (gpB, pB) := initGP xs ys off len
      let gpS := koggeStoneGP gpB
      let (zS, zC) := prefixSumsFromGP pB gpS w0
      let (oS, oC) := prefixSumsFromGP pB gpS w1
      for j in [:len] do
        out := out.push (wMux c (oS.getD j w0) (zS.getD j w0))
      c := wMux c oC zC
      off := off + len
    return joinBits w out

/-- 11. Hybrid 2: Han-Carlson low prefix slice + Ripple-Carry MSB tail (`tail` default 4). -/
def bvHanCarlsonRippleAdd {w : Nat} (a b : BVExpr w) (tail : Nat := 4) : BVExpr w :=
  let tailLen := min tail w
  let lowLen := w - tailLen
  let xs := extractBits a
  let ys := extractBits b
  let (gpL, pL) := initGP xs ys 0 lowLen
  let (sLow, cMid) := prefixSumsFromGP pL (hanCarlsonGP gpL) w0
  let (sHigh, _) := rippleSlice xs ys lowLen tailLen cMid
  joinBits w (sLow ++ sHigh)

/-- 12. Hybrid 3: Brent-Kung blocks + Carry-Skip (`blk` default 4). -/
def bvBrentKungSkipAdd {w : Nat} (a b : BVExpr w) (blk : Nat := 4) : BVExpr w :=
  Id.run do
    let blk := max 1 blk
    let xs := extractBits a
    let ys := extractBits b
    let mut out := Array.emptyWithCapacity w
    let mut c := w0
    let mut off := 0
    while off < w do
      let len := min blk (w - off)
      let (gpB, pB) := initGP xs ys off len
      let gpS := brentKungGP gpB
      let (sBlk, cBk) := prefixSumsFromGP pB gpS c
      out := out ++ sBlk
      let (_, pBlk) := gpS.getD (len - 1) (w0, w1)
      c := wMux pBlk c cBk
      off := off + len
    return joinBits w out

/-- 3:2 Carry-Save compressor `(a, b, c) ↦ (sumVec, carryVecShl1)` returning raw `W1` arrays. -/
private def csaCompressRaw {w : Nat} (a b c : BVExpr w) : Array W1 × Array W1 :=
  Id.run do
    let xs := extractBits a
    let ys := extractBits b
    let zs := extractBits c
    let mut ss := Array.emptyWithCapacity w
    let mut cs := Array.emptyWithCapacity w
    cs := cs.push w0
    for i in [:w] do
      let (s, co) := fullAdder (xs.getD i w0) (ys.getD i w0) (zs.getD i w0)
      ss := ss.push s
      if i + 1 < w then
        cs := cs.push co
    return (ss, cs)

/-- 13. 3-Operand Carry-Save Adder + parameterized final parallel-prefix adder
(zero `join`/`extract` bloat). -/
def bvCsaKoggeStoneAdd {w : Nat} (a b c : BVExpr w) : BVExpr w :=
  let (ss, cs) := csaCompressRaw a b c
  let (gp0, p0) := initGP ss cs 0 w
  let (out, _) := prefixSumsFromGP p0 (koggeStoneGP gp0) w0
  joinBits w out

def bvCsaBrentKungAdd {w : Nat} (a b c : BVExpr w) : BVExpr w :=
  let (ss, cs) := csaCompressRaw a b c
  let (gp0, p0) := initGP ss cs 0 w
  let (out, _) := prefixSumsFromGP p0 (brentKungGP gp0) w0
  joinBits w out

def bvCsaAdd3 {w : Nat} (finalAdd : BVExpr w → BVExpr w → BVExpr w)
    (a b c : BVExpr w) : BVExpr w :=
  let (ss, cs) := csaCompressRaw a b c
  finalAdd (joinBits w ss) (joinBits w cs)

/-- Mutated non-equivalent CLA dropping cin propagation at top block (carry bug). -/
def bvClaBugCarry {w : Nat} (a b : BVExpr w) (blk : Nat := 4) : BVExpr w :=
  Id.run do
    let blk := max 1 blk
    let xs := extractBits a
    let ys := extractBits b
    let mut c := w0
    let mut out := Array.emptyWithCapacity w
    let mut off := 0
    while off < w do
      let len := min blk (w - off)
      let mut ps := Array.emptyWithCapacity len
      let mut gs := Array.emptyWithCapacity len
      for j in [:len] do
        let xi := xs.getD (off + j) w0
        let yi := ys.getD (off + j) w0
        ps := ps.push (wXor xi yi)
        gs := gs.push (wAnd xi yi)
      let mut cs := Array.emptyWithCapacity (len + 1)
      cs := cs.push c
      for j in [:len] do
        let mut term := c
        for k in [:j + 1] do
          term := wAnd (ps.getD (j - k) w0) term
        let mut curG := gs.getD j w0
        for m in [:j] do
          let mut acc := gs.getD m w0
          for k in [m + 1 : j + 1] do
            acc := wAnd (ps.getD k w0) acc
          curG := wOr curG acc
        let isBug := (off + len == w) && (j == 0) && len >= 2
        cs := cs.push (if isBug then curG else wOr curG term)
      for j in [:len] do
        out := out.push (wXor (ps.getD j w0) (cs.getD j w0))
      c := cs.getD len w0
      off := off + len
    return joinBits w out

/-- Mutated non-equivalent 3-operand CSA+BK inverting the carry into bit `w-1`. -/
def bvCsaBrentKungBug {w : Nat} (a b c : BVExpr w) : BVExpr w :=
  let (ss, cs) := csaCompressRaw a b c
  let (gp0, p0) := initGP ss cs 0 w
  let (out, _) := prefixSumsFromGP p0 (brentKungGP gp0) w0
  if w == 0 then joinBits w out
  else joinBits w (out.set! (w - 1) (wNot (out.getD (w - 1) w0)))

/-- Mutated non-equivalent Kogge-Stone with a hard-to-trigger pattern Trojan. -/
def bvKoggeStoneBugRare {w : Nat} (a b : BVExpr w) : BVExpr w :=
  let (gp0, p0) := initGP (extractBits a) (extractBits b) 0 w
  let (ss, _) := prefixSumsFromGP p0 (koggeStoneGP gp0) w0
  Id.run do
    let xs := extractBits a
    let ys := extractBits b
    let mut cond := w1
    for i in [:min w 32] do
      let ax := if ((0x5A3C19E7 >>> i) &&& 1) != 0 then xs.getD i w0 else wNot (xs.getD i w0)
      let by_ := if ((0x3C5AE719 >>> i) &&& 1) != 0 then ys.getD i w0 else wNot (ys.getD i w0)
      cond := wAnd cond (wAnd ax by_)
    if w == 0 then return joinBits w ss
    let top := wXor (ss.getD (w - 1) w0) cond
    return joinBits w (ss.set! (w - 1) top)

end BvDecideQbeTest.AdderCircuits
