module

public import Kraken.BitVec
public import Kraken.X64.Syntax

@[expose] public section

namespace Kraken.X64

/-- `n` values of type `α`, as the right-nested tuple `α × α × … × α`. -/
abbrev Tuple (α : Type) : Nat → Type
  | 0 => Unit
  | 1 => α
  | n + 2 => α × Tuple α (n + 1)

/-- The tuple whose component `i` is `f i`. -/
def Tuple.ofFn {α : Type} : {n : Nat} → (Fin n → α) → Tuple α n
  | 0, _ => ()
  | 1, f => f 0
  | _ + 2, f => (f 0, Tuple.ofFn fun i => f i.succ)

/-- Component `i` of a tuple. -/
def Tuple.get {α : Type} : {n : Nat} → Tuple α n → Fin n → α
  | 0, _, i => i.elim0
  | 1, a, _ => a
  | _ + 2, (a, _), ⟨0, _⟩ => a
  | _ + 2, (_, t), ⟨i + 1, h⟩ => Tuple.get t ⟨i, Nat.lt_of_succ_lt_succ h⟩

/-- The widths a vector register can be cut into. -/
inductive LaneWidth | W8 | W16 | W32 | W64 | W128 | W256
  deriving Repr, DecidableEq

@[simp, reducible] def LaneWidth.bits : LaneWidth → Nat
  | W8 => 8 | W16 => 16 | W32 => 32 | W64 => 64 | W128 => 128 | W256 => 256

/-- A scalar width as a vector lane width. -/
@[simp, reducible] def Width.toLaneWidth : Width → LaneWidth
  | .W8 => .W8 | .W16 => .W16 | .W32 => .W32 | .W64 => .W64

@[simp, grind =] theorem Width.toLaneWidth_bits (w : Width) : w.toLaneWidth.bits = w.bits := by
  cases w <;> rfl

@[grind .] theorem AvxWidth.bits_ge_128 (w : AvxWidth) : 128 ≤ w.bits := by
  cases w <;> decide

@[grind .] theorem Width.toLaneWidth_bits_lt (w : Width) (simdW : AvxWidth) :
    w.toLaneWidth.bits < simdW.bits := by
  cases w <;> cases simdW <;> decide

theorem LaneWidth.bits_mul_div (laneW : LaneWidth) (simdW : AvxWidth)
    (h : laneW.bits ≤ simdW.bits) :
    laneW.bits * (simdW.bits / laneW.bits) = simdW.bits := by
  cases laneW <;> cases simdW <;> simp_all

/-- A vector of `simdW` bits unpacked into lanes of `laneW` bits, from the lowest lane up.

The lanes must be narrower than the vector: the other combinations have no values. -/
abbrev Lanes : (laneW : LaneWidth) → (simdW : AvxWidth) → Type
  | .W8,   .W128 => Tuple (BitVec 8) 16
  | .W16,  .W128 => Tuple (BitVec 16) 8
  | .W32,  .W128 => Tuple (BitVec 32) 4
  | .W64,  .W128 => Tuple (BitVec 64) 2
  | .W8,   .W256 => Tuple (BitVec 8) 32
  | .W16,  .W256 => Tuple (BitVec 16) 16
  | .W32,  .W256 => Tuple (BitVec 32) 8
  | .W64,  .W256 => Tuple (BitVec 64) 4
  | .W128, .W256 => Tuple (BitVec 128) 2
  | .W8,   .W512 => Tuple (BitVec 8) 64
  | .W16,  .W512 => Tuple (BitVec 16) 32
  | .W32,  .W512 => Tuple (BitVec 32) 16
  | .W64,  .W512 => Tuple (BitVec 64) 8
  | .W128, .W512 => Tuple (BitVec 128) 4
  | .W256, .W512 => Tuple (BitVec 256) 2
  | .W128, .W128 | .W256, .W128 | .W256, .W256 => Empty

/-- The lanes whose lane `i` is `f i`. -/
def Lanes.ofFn : (laneW : LaneWidth) → (simdW : AvxWidth) →
    (Fin (simdW.bits / laneW.bits) → BitVec laneW.bits) →
    (h : laneW.bits < simdW.bits := by grind) → Lanes laneW simdW
  | .W8, .W128, f, _ | .W16, .W128, f, _ | .W32, .W128, f, _ | .W64, .W128, f, _
  | .W8, .W256, f, _ | .W16, .W256, f, _ | .W32, .W256, f, _ | .W64, .W256, f, _
  | .W128, .W256, f, _
  | .W8, .W512, f, _ | .W16, .W512, f, _ | .W32, .W512, f, _ | .W64, .W512, f, _
  | .W128, .W512, f, _ | .W256, .W512, f, _ => Tuple.ofFn f
  | .W128, .W128, _, h | .W256, .W128, _, h | .W256, .W256, _, h => absurd h (by decide)

/-- Lane `i`. -/
def Lanes.get : {laneW : LaneWidth} → {simdW : AvxWidth} → Lanes laneW simdW →
    Fin (simdW.bits / laneW.bits) → BitVec laneW.bits
  | .W8, .W128, t, i | .W16, .W128, t, i | .W32, .W128, t, i | .W64, .W128, t, i
  | .W8, .W256, t, i | .W16, .W256, t, i | .W32, .W256, t, i | .W64, .W256, t, i
  | .W128, .W256, t, i
  | .W8, .W512, t, i | .W16, .W512, t, i | .W32, .W512, t, i | .W64, .W512, t, i
  | .W128, .W512, t, i | .W256, .W512, t, i => Tuple.get t i
  | .W128, .W128, t, _ | .W256, .W128, t, _ | .W256, .W256, t, _ => nomatch t

/-- Lanes only exist when they are narrower than the vector. -/
theorem Lanes.bits_lt : {laneW : LaneWidth} → {simdW : AvxWidth} → Lanes laneW simdW →
    laneW.bits < simdW.bits
  | .W8, .W128, _ | .W16, .W128, _ | .W32, .W128, _ | .W64, .W128, _
  | .W8, .W256, _ | .W16, .W256, _ | .W32, .W256, _ | .W64, .W256, _
  | .W128, .W256, _
  | .W8, .W512, _ | .W16, .W512, _ | .W32, .W512, _ | .W64, .W512, _
  | .W128, .W512, _ | .W256, .W512, _ => by decide
  | .W128, .W128, t | .W256, .W128, t | .W256, .W256, t => nomatch t

/-- Each lane, mapped by `f`. -/
def Lanes.map {laneW : LaneWidth} {simdW : AvxWidth} (f : BitVec laneW.bits → BitVec laneW.bits)
    (l : Lanes laneW simdW) : Lanes laneW simdW :=
  Lanes.ofFn laneW simdW (fun i => f (l.get i)) l.bits_lt

/-- Each lane of `l₁` and `l₂`, combined by `op`. -/
def Lanes.zipWith {laneW : LaneWidth} {simdW : AvxWidth}
    (op : BitVec laneW.bits → BitVec laneW.bits → BitVec laneW.bits)
    (l₁ l₂ : Lanes laneW simdW) : Lanes laneW simdW :=
  Lanes.ofFn laneW simdW (fun i => op (l₁.get i) (l₂.get i)) l₁.bits_lt

/-- The lanes of `laneW` bits of `x`. -/
def _root_.BitVec.toLanes (laneW : LaneWidth) {simdW : AvxWidth} (x : BitVec simdW.bits)
    (h : laneW.bits < simdW.bits := by grind) : Lanes laneW simdW :=
  Lanes.ofFn laneW simdW (fun i => x.extractLsb' (laneW.bits * i) laneW.bits) h

/-- The vector of `simdW` bits whose lane `i` of `laneW` bits is `f i`. -/
@[irreducible] def _root_.BitVec.ofLanes (simdW : AvxWidth) (laneW : LaneWidth)
    (f : Fin (simdW.bits / laneW.bits) → BitVec laneW.bits)
    (h : laneW.bits ≤ simdW.bits := by grind) : BitVec simdW.bits :=
  BitVec.cast (by simp [LaneWidth.bits_mul_div laneW simdW h]) <|
    BitVec.flattenList ((List.finRange (simdW.bits / laneW.bits)).map f).reverse

/-- The vector with the given lanes. -/
def Lanes.toBitVec {laneW : LaneWidth} {simdW : AvxWidth} (l : Lanes laneW simdW) :
    BitVec simdW.bits :=
  BitVec.ofLanes simdW laneW l.get (Nat.le_of_lt l.bits_lt)

/-- The four dwords of an xmm register's value, from the lowest up. -/
def _root_.BitVec.toBitVec32x4 (x : BitVec 128) : Lanes .W32 .W128 := x.toLanes .W32

/-- The xmm register's value with the given four dwords, from the lowest up. -/
def _root_.BitVec.ofBitVec32x4 (l : Lanes .W32 .W128) : BitVec 128 := l.toBitVec

/-- The two qwords of an xmm register's value, the low one first. -/
def _root_.BitVec.toBitVec64x2 (x : BitVec 128) : Lanes .W64 .W128 := x.toLanes .W64

/-- The two 128-bit halves of a ymm register's value, the low one first. -/
def _root_.BitVec.toBitVec128x2 (x : BitVec 256) : Lanes .W128 .W256 := x.toLanes .W128

/-- The ymm register's value with the given two 128-bit halves, the low one first. -/
def _root_.BitVec.ofBitVec128x2 (l : Lanes .W128 .W256) : BitVec 256 := l.toBitVec

/-- The dword of `x` that the two-bit `selector` picks. -/
def _root_.BitVec.selectDword (x : BitVec 128) (selector : BitVec 2) : BitVec 32 :=
  let (x0, x1, x2, x3) := x.toBitVec32x4
  match selector.toNat with
  | 0 => x0 | 1 => x1 | 2 => x2 | _ => x3

/-- Lane `i` of `v`, cut into lanes of `c` bits from the least significant end. -/
def _root_.BitVec.lane {w : Nat} (c i : Nat) (v : BitVec w) : BitVec c :=
  v.extractLsb' (c * i) c

/-- Bytes of `a` picked by the bytes of `m`, within each 16-byte block.

An index byte with its top bit set picks zero; otherwise its low four bits pick a byte. -/
def _root_.BitVec.shuffleBytes {w : AvxWidth} (a m : BitVec w.bits) : BitVec w.bits :=
  BitVec.ofLanes w .W8 fun ⟨i, _⟩ =>
    let index := m.lane 8 i
    if index.msb then 0#8 else a.lane 8 (16 * (i / 16) + index.toNat % 16)

/-- Dwords of `a` picked by `imm`, within each 16-byte block: dword `i` takes bits `2i` and `2i + 1`. -/
def _root_.BitVec.shuffleDwords {w : AvxWidth} (a : BitVec w.bits) (imm : BitVec 8) : BitVec w.bits :=
  BitVec.ofLanes w .W32 fun ⟨i, _⟩ => a.lane 32 (4 * (i / 4) + (imm.toNat >>> (2 * (i % 4))) % 4)

/-- Within each 16-byte block, `hi` above `lo`, shifted right by `imm` bytes, keeping the low 16. -/
def _root_.BitVec.alignBytes {w : AvxWidth} (hi lo : BitVec w.bits) (imm : BitVec 8) : BitVec w.bits :=
  BitVec.ofLanes w .W8 fun ⟨i, _⟩ =>
    let j := i % 16 + imm.toNat
    if j < 16 then lo.lane 8 (16 * (i / 16) + j)
    else if j < 32 then hi.lane 8 (16 * (i / 16) + j - 16)
    else 0#8

/-- Words from `b` where bit `i mod 8` of `imm` is set, and from `a` elsewhere. -/
def _root_.BitVec.blendWords {w : AvxWidth} (a b : BitVec w.bits) (imm : BitVec 8) : BitVec w.bits :=
  BitVec.ofLanes w .W16 fun ⟨i, _⟩ => if imm.getLsbD (i % 8) then b.lane 16 i else a.lane 16 i

/-- Lanes of `laneW` bits of `v` where the corresponding bit of `mask` is set, and of `old` elsewhere. -/
def _root_.BitVec.maskMerge {w : AvxWidth} (laneW : LaneWidth) {kw : Nat} (mask : BitVec kw)
    (old v : BitVec w.bits) (h : laneW.bits ≤ w.bits := by grind) : BitVec w.bits :=
  BitVec.ofLanes w laneW fun ⟨i, _⟩ =>
    if mask.getLsbD i then v.lane laneW.bits i else old.lane laneW.bits i

/-- Lanes of `laneW` bits of `v` where the corresponding bit of `mask` is set, and zero elsewhere. -/
def _root_.BitVec.maskZero {w : AvxWidth} (laneW : LaneWidth) {kw : Nat} (mask : BitVec kw)
    (v : BitVec w.bits) (h : laneW.bits ≤ w.bits := by grind) : BitVec w.bits :=
  BitVec.maskMerge laneW mask 0 v h

/-- Repeat `elem` across every `laneW`-bit lane of a `w`-bit vector. -/
def _root_.BitVec.broadcast (w : AvxWidth) {laneW : Width} (elem : BitVec laneW.bits) : BitVec w.bits :=
  BitVec.ofLanes w laneW.toLaneWidth fun _ => elem.cast (Width.toLaneWidth_bits laneW).symm

/-- Each lane of `laneW` bits of `a`, mapped by `f`. -/
def _root_.BitVec.mapLanes {simdW : AvxWidth} (laneW : LaneWidth)
    (f : BitVec laneW.bits → BitVec laneW.bits) (a : BitVec simdW.bits)
    (h : laneW.bits < simdW.bits := by grind) : BitVec simdW.bits :=
  ((a.toLanes laneW).map f).toBitVec

/-- Each lane of `laneW` bits of `a` and `b`, combined by `op`. -/
def _root_.BitVec.packedBinOp {simdW : AvxWidth} (laneW : LaneWidth)
    (op : BitVec laneW.bits → BitVec laneW.bits → BitVec laneW.bits) (a b : BitVec simdW.bits)
    (h : laneW.bits < simdW.bits := by grind) : BitVec simdW.bits :=
  (Lanes.zipWith op (a.toLanes laneW) (b.toLanes laneW)).toBitVec

/-- Bit `i` is set when lane `i` of `a` and `b` satisfies `p`, with higher bits cleared. -/
def _root_.BitVec.packedCmpMask {simdW : AvxWidth} (laneW : LaneWidth)
    (p : BitVec laneW.bits → BitVec laneW.bits → Bool) (a b : BitVec simdW.bits) : BitVec 64 :=
  (BitVec.ofBoolListLE ((List.range (simdW.bits / laneW.bits)).map fun i =>
    p (a.lane laneW.bits i) (b.lane laneW.bits i))).zeroExtend 64

/-- Any bitwise function of three vectors, given by its truth table.

Bit `4x + 2y + z` of `imm` is the output for input bits `x` of `a`, `y` of `b`, and `z` of `c`. -/
def _root_.BitVec.ternaryLogic {w : Nat} (a b c : BitVec w) (imm : BitVec 8) : BitVec w :=
  let pick (bit : Bool) (v : BitVec w) := if bit then v else ~~~v
  (List.range 8).foldl (fun acc k =>
    if imm.getLsbD k then
      acc ||| (pick (k / 4 % 2 == 1) a &&& pick (k / 2 % 2 == 1) b &&& pick (k % 2 == 1) c)
    else acc) 0#w

/-- Within each 16-byte block: two dwords of `a`, then two of `b`, each picked by two bits of `imm`. -/
def _root_.BitVec.shuffleDwordPairs {w : AvxWidth} (a b : BitVec w.bits) (imm : BitVec 8) : BitVec w.bits :=
  BitVec.ofLanes w .W128 fun block =>
    let a := a.lane 128 block
    let b := b.lane 128 block
    .ofBitVec32x4 (a.selectDword (imm.extractLsb' 0 2), a.selectDword (imm.extractLsb' 2 2),
                 b.selectDword (imm.extractLsb' 4 2), b.selectDword (imm.extractLsb' 6 2))

/-- Lanes of `laneW` bits picked from two tables by the lanes of `idx`.

An index's low bits pick a lane, and the next bit up picks `b` over `a`. -/
def _root_.BitVec.permute2 {w : AvxWidth} (laneW : LaneWidth) (idx a b : BitVec w.bits)
    (h : laneW.bits ≤ w.bits := by grind) : BitVec w.bits :=
  let c := laneW.bits
  let laneCount := w.bits / c
  let laneMask := laneCount - 1
  let tableBit := laneCount
  BitVec.ofLanes w laneW (fun j =>
    let index := (idx.lane c j).toNat
    let table := if index &&& tableBit == 0 then a else b
    table.lane c (index &&& laneMask)) h

/-- Lanes of `laneW` bits of `a` and `b` interleaved, within each 16-byte block: those of the
block's low half, or of its high half if `high`. Each lane of `a` is followed by the same lane of
`b`. -/
def _root_.BitVec.unpack {w : AvxWidth} (laneW : LaneWidth) (high : Bool) (a b : BitVec w.bits)
    (h : laneW.bits ≤ w.bits := by grind) : BitVec w.bits :=
  let c := laneW.bits
  let half := 64 / c
  BitVec.ofLanes w laneW (fun ⟨i, _⟩ =>
    let source := if i % 2 == 0 then a else b
    source.lane c (2 * half * (i / (2 * half)) + (if high then half else 0) + i % (2 * half) / 2)) h

/-- Each 128-bit half picked by four bits of `imm`, the low four for the low half.

Bit 3 gives zero; otherwise the low two bits pick among the halves of `a`, then those of `b`. -/
def _root_.BitVec.permute2Halves (a b : BitVec 256) (imm : BitVec 8) : BitVec 256 :=
  let (a0, a1) := a.toBitVec128x2
  let (b0, b1) := b.toBitVec128x2
  let pick (control : BitVec 4) : BitVec 128 :=
    if control.getLsbD 3 then 0#128
    else match (control.extractLsb' 0 2).toNat with
      | 0 => a0 | 1 => a1 | 2 => b0 | _ => b1
  .ofBitVec128x2 (pick (imm.extractLsb' 0 4), pick (imm.extractLsb' 4 4))

/-- The carry-less product of `a` and `b`, their product as polynomials over GF(2).

This follows the textbook multiplication algorithm where a is shifted and
multiplied by each coefficient of b. -/
def _root_.BitVec.clmul {w : Nat} (a b : BitVec w) : BitVec (2 * w) :=
  (List.range w).foldl (fun acc i =>
    if b.getLsbD i then acc ^^^ (a.setWidth (2 * w) <<< i) else acc) 0#(2 * w)

/-- Within each 16-byte block, the carry-less product of a quadword of `a` and a quadword of `b`.

Bits 0 and 4 from the immediate determine which 64-bit quadword we pick from a and b,
respectively. -/
def _root_.BitVec.clmulQwords {w : AvxWidth} (a b : BitVec w.bits) (imm : BitVec 8) : BitVec w.bits :=
  let pickA (a : BitVec 128) :=
    let (lo, hi) := a.toBitVec64x2
    if imm.getLsbD 0 then hi else lo
  let pickB (b : BitVec 128) :=
    let (lo, hi) := b.toBitVec64x2
    if imm.getLsbD 4 then hi else lo
  BitVec.ofLanes w .W128 fun block =>
    BitVec.clmul (pickA (a.lane 128 block)) (pickB (b.lane 128 block))

end Kraken.X64
