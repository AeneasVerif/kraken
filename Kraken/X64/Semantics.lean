module

import Kraken.Attribute
public import Kraken.Layout
public import Kraken.Mem
meta import Kraken.Mem
public import Kraken.X64.Syntax
meta import Kraken.X64.Syntax
public import Lean.ToExpr
meta import Lean.Elab.Deriving.ToExpr

@[expose] public section

-- injective coercions only
attribute [-instance] BitVec.instNatCast
attribute [-instance] BitVec.instIntCast
instance : Coe Bool Nat where coe := Bool.toNat

namespace BitVec
def unsigned {w} (x : BitVec w) : Int := x.toNat
def signed {w} (x : BitVec w) : Int := x.toInt
@[kstep] def take {w} (x : BitVec w) (n : Nat) : BitVec n := x.extractLsb' 0 n
@[kstep] def drop {w} (x : BitVec w) (n : Nat) : BitVec (w - n) := x.extractLsb' n (w-n)
end BitVec
attribute [kstep]
  BitVec.extractLsb'
  BitVec.ofInt_add
  BitVec.ofInt_toInt
  BitVec.signed
  BitVec.truncate
def BitVec.replaceLow {w n} (old : BitVec w) (new : BitVec n) : BitVec w :=
  (BitVec.append (old.drop n) new).setWidth _

namespace Reg
@[kstep] def base {w} (r : Reg w) : Reg64 := match r with
  | .low r _ => r
  | .ah => .rax | .bh => .rbx | .ch => .rcx | .dh => .rdx

@[kstep] def offset {w} (r : Reg w) : Nat := match r with
  | .low _ _ => 0
  | .ah | .bh | .ch | .dh => 8
end Reg

namespace AvxReg
def base {w} (r : AvxReg w) : RegMm := match r with
  | .xmm r => r
  | .ymm r => r
  | .zmm r => r
end AvxReg

structure Reg64s where
  rax : UInt64 := 0
  rbx : UInt64 := 0
  rcx : UInt64 := 0
  rdx : UInt64 := 0
  rsi : UInt64 := 0
  rdi : UInt64 := 0
  rsp : UInt64 := 0
  rbp : UInt64 := 0
  r8  : UInt64 := 0
  r9  : UInt64 := 0
  r10 : UInt64 := 0
  r11 : UInt64 := 0
  r12 : UInt64 := 0
  r13 : UInt64 := 0
  r14 : UInt64 := 0
  r15 : UInt64 := 0
  deriving Repr, BEq, DecidableEq, Hashable, Hashable, Lean.ToExpr

@[kstep] def Reg64s.get64 (s : Reg64s) (r : Reg64) : Width.W64.type := UInt64.toBitVec (match r with
  | .rax => s.rax | .rbx => s.rbx | .rcx => s.rcx | .rdx => s.rdx
  | .rsi => s.rsi | .rdi => s.rdi | .rsp => s.rsp | .rbp => s.rbp
  | .r8  => s.r8  | .r9  => s.r9  | .r10 => s.r10 | .r11 => s.r11
  | .r12 => s.r12 | .r13 => s.r13 | .r14 => s.r14 | .r15 => s.r15)

@[kstep] def Reg64s.set64 (regs : Reg64s) (r : Reg64) (v : Width.W64.type) : Reg64s :=
  let  v := UInt64.ofBitVec v
  match r with
  | .rax => { regs with rax := v } | .rbx => { regs with rbx := v }
  | .rcx => { regs with rcx := v } | .rdx => { regs with rdx := v }
  | .rsi => { regs with rsi := v } | .rdi => { regs with rdi := v }
  | .rsp => { regs with rsp := v } | .rbp => { regs with rbp := v }
  | .r8  => { regs with r8  := v } | .r9  => { regs with r9  := v }
  | .r10 => { regs with r10 := v } | .r11 => { regs with r11 := v }
  | .r12 => { regs with r12 := v } | .r13 => { regs with r13 := v }
  | .r14 => { regs with r14 := v } | .r15 => { regs with r15 := v }

@[kstep] def Reg64s.get (s : Reg64s) {w} (r : Reg w) : w.type :=
  ((s.get64 r.base).drop r.offset).take w.bits
  -- BitVec because it may be signed or unsigned depending on context

@[kstep] def Reg64s.set (s : Reg64s) {w} (r : Reg w) (v : w.type) : Reg64s := match r with
  | .low r .W64 => s.set64 r v
  | .low r .W32 => s.set64 r (v.zeroExtend _)
  | .low r w => s.set64 r ((s.get64 r).replaceLow v)
  | .ah | .bh | .ch | .dh => let old := s.get64 r.base;
    s.set64 r.base (old.replaceLow (BitVec.append v (s.get (.low r.base .W8))))

def ZmmValue : Type := BitVec 512
  deriving Repr, BEq, DecidableEq, Hashable, Hashable, Lean.ToExpr

def zmmZero : ZmmValue := 0#512

structure RegZmms where
  zmm0  : ZmmValue := zmmZero
  zmm1  : ZmmValue := zmmZero
  zmm2  : ZmmValue := zmmZero
  zmm3  : ZmmValue := zmmZero
  zmm4  : ZmmValue := zmmZero
  zmm5  : ZmmValue := zmmZero
  zmm6  : ZmmValue := zmmZero
  zmm7  : ZmmValue := zmmZero
  zmm8  : ZmmValue := zmmZero
  zmm9  : ZmmValue := zmmZero
  zmm10 : ZmmValue := zmmZero
  zmm11 : ZmmValue := zmmZero
  zmm12 : ZmmValue := zmmZero
  zmm13 : ZmmValue := zmmZero
  zmm14 : ZmmValue := zmmZero
  zmm15 : ZmmValue := zmmZero
  zmm16 : ZmmValue := zmmZero
  zmm17 : ZmmValue := zmmZero
  zmm18 : ZmmValue := zmmZero
  zmm19 : ZmmValue := zmmZero
  zmm20 : ZmmValue := zmmZero
  zmm21 : ZmmValue := zmmZero
  zmm22 : ZmmValue := zmmZero
  zmm23 : ZmmValue := zmmZero
  zmm24 : ZmmValue := zmmZero
  zmm25 : ZmmValue := zmmZero
  zmm26 : ZmmValue := zmmZero
  zmm27 : ZmmValue := zmmZero
  zmm28 : ZmmValue := zmmZero
  zmm29 : ZmmValue := zmmZero
  zmm30 : ZmmValue := zmmZero
  zmm31 : ZmmValue := zmmZero
  deriving Repr, BEq, DecidableEq, Hashable, Hashable, Lean.ToExpr

def RegZmms.get512 (s : RegZmms) (r : RegMm) : AvxWidth.W512.type := (match r with
  | .mm0  => s.zmm0  | .mm1  => s.zmm1  | .mm2  => s.zmm2  | .mm3  => s.zmm3
  | .mm4  => s.zmm4  | .mm5  => s.zmm5  | .mm6  => s.zmm6  | .mm7  => s.zmm7
  | .mm8  => s.zmm8  | .mm9  => s.zmm9  | .mm10 => s.zmm10 | .mm11 => s.zmm11
  | .mm12 => s.zmm12 | .mm13 => s.zmm13 | .mm14 => s.zmm14 | .mm15 => s.zmm15
  | .mm16 => s.zmm16 | .mm17 => s.zmm17 | .mm18 => s.zmm18 | .mm19 => s.zmm19
  | .mm20 => s.zmm20 | .mm21 => s.zmm21 | .mm22 => s.zmm22 | .mm23 => s.zmm23
  | .mm24 => s.zmm24 | .mm25 => s.zmm25 | .mm26 => s.zmm26 | .mm27 => s.zmm27
  | .mm28 => s.zmm28 | .mm29 => s.zmm29 | .mm30 => s.zmm30 | .mm31 => s.zmm31)

def RegZmms.set512 (regs : RegZmms) (r : RegMm) (v : AvxWidth.W512.type) : RegZmms :=
  match r with
  | .mm0  => { regs with zmm0  := v } | .mm1  => { regs with zmm1  := v }
  | .mm2  => { regs with zmm2  := v } | .mm3  => { regs with zmm3  := v }
  | .mm4  => { regs with zmm4  := v } | .mm5  => { regs with zmm5  := v }
  | .mm6  => { regs with zmm6  := v } | .mm7  => { regs with zmm7  := v }
  | .mm8  => { regs with zmm8  := v } | .mm9  => { regs with zmm9  := v }
  | .mm10 => { regs with zmm10 := v } | .mm11 => { regs with zmm11 := v }
  | .mm12 => { regs with zmm12 := v } | .mm13 => { regs with zmm13 := v }
  | .mm14 => { regs with zmm14 := v } | .mm15 => { regs with zmm15 := v }
  | .mm16 => { regs with zmm16 := v } | .mm17 => { regs with zmm17 := v }
  | .mm18 => { regs with zmm18 := v } | .mm19 => { regs with zmm19 := v }
  | .mm20 => { regs with zmm20 := v } | .mm21 => { regs with zmm21 := v }
  | .mm22 => { regs with zmm22 := v } | .mm23 => { regs with zmm23 := v }
  | .mm24 => { regs with zmm24 := v } | .mm25 => { regs with zmm25 := v }
  | .mm26 => { regs with zmm26 := v } | .mm27 => { regs with zmm27 := v }
  | .mm28 => { regs with zmm28 := v } | .mm29 => { regs with zmm29 := v }
  | .mm30 => { regs with zmm30 := v } | .mm31 => { regs with zmm31 := v }

def RegZmms.get (s : RegZmms) {w} (r : AvxReg w) : w.type :=
  (s.get512 r.base).take w.bits

def RegZmms.set (s : RegZmms) {w} (r : AvxReg w) (v : w.type) : RegZmms := match r with
  | .zmm r => s.set512 r v
  | .ymm r => s.set512 r (v.zeroExtend _)
  | .xmm r => s.set512 r (v.zeroExtend _)

/-- The registers with every bit from 128 up cleared in registers 0 to 15. -/
def RegZmms.zeroUpper (s : RegZmms) : RegZmms :=
  [RegMm.mm0, .mm1, .mm2, .mm3, .mm4, .mm5, .mm6, .mm7, .mm8, .mm9, .mm10, .mm11, .mm12, .mm13,
    .mm14, .mm15].foldl (fun s r => s.set512 r (((s.get512 r).take 128).zeroExtend 512)) s

def RegZmms.setLegacy (s : RegZmms) {w} (r : AvxReg w) (v : w.type) : RegZmms := match r with
  | .zmm r => s.set512 r v  -- impossible
  | .ymm r => s.set512 r ((s.get512 r).replaceLow v)  -- impossible
  | .xmm r => s.set512 r ((s.get512 r).replaceLow v)

@[kstep]
def BitVec.toAddressSize [address_size: AddressSize] (w: BitVec 64): BitVec address_size.address_size.bits :=
  w.take address_size.address_size.bits

-- TODO: consider adding a `split` helper to switch representations between
-- u128, 4xu32, etc.
def BitVec.packedBinOp {w : Nat} (c : Nat) (op : BitVec c → BitVec c → BitVec c) (a b : BitVec w) : BitVec w :=
  if _ : c = 0 ∨ w < c then
    a -- Fallback/Base case (w = 0 or invalid chunk size)
  else
    -- Extract the lowest chunk
    let a_low := a.take c
    let b_low := b.take c
    let res_low := op a_low b_low

    -- Recursively process the remaining high bits
    let a_high := a.drop c
    let b_high := b.drop c
    let res_high := BitVec.packedBinOp c op a_high b_high

    -- Recombine: res_high is the high part, res_low is the low part
    (BitVec.append res_high res_low).setWidth _
termination_by w
decreasing_by omega

def BitVec.packedTerOp {w : Nat} (c : Nat)
    (op : BitVec c → BitVec c → BitVec c → BitVec c) (a b d : BitVec w) : BitVec w :=
  if _ : c = 0 ∨ w < c then
    a
  else
    let res_low := op (a.take c) (b.take c) (d.take c)
    let res_high := BitVec.packedTerOp c op (a.drop c) (b.drop c) (d.drop c)
    (BitVec.append res_high res_low).setWidth _
termination_by w
decreasing_by omega

/-- Lane `i` of `v`, cut into lanes of `c` bits from the least significant end. -/
def BitVec.lane {w : Nat} (c i : Nat) (v : BitVec w) : BitVec c :=
  v.extractLsb' (c * i) c

/-- The vector of width `w` whose lane `i` of `c` bits is `f i`. -/
def BitVec.ofLanes (w c : Nat) (f : Nat → BitVec c) : BitVec w :=
  (List.range (w / c)).foldl (fun acc i => acc ||| ((f i).setWidth w <<< (c * i))) 0#w

/-- Bytes of `a` picked by the bytes of `m`, within each 16-byte block.

An index byte with its top bit set picks zero; otherwise its low four bits pick a byte. -/
def BitVec.shuffleBytes {w : Nat} (a m : BitVec w) : BitVec w :=
  BitVec.ofLanes w 8 fun i =>
    let index := m.lane 8 i
    if index.msb then 0#8 else a.lane 8 (16 * (i / 16) + index.toNat % 16)

/-- Dwords of `a` picked by `imm`, within each 16-byte block: dword `i` takes bits `2i` and `2i + 1`. -/
def BitVec.shuffleDwords {w : Nat} (a : BitVec w) (imm : BitVec 8) : BitVec w :=
  BitVec.ofLanes w 32 fun i => a.lane 32 (4 * (i / 4) + (imm.toNat >>> (2 * (i % 4))) % 4)

/-- Within each 16-byte block, `hi` above `lo`, shifted right by `imm` bytes, keeping the low 16. -/
def BitVec.alignBytes {w : Nat} (hi lo : BitVec w) (imm : BitVec 8) : BitVec w :=
  BitVec.ofLanes w 8 fun i =>
    let j := i % 16 + imm.toNat
    if j < 16 then lo.lane 8 (16 * (i / 16) + j)
    else if j < 32 then hi.lane 8 (16 * (i / 16) + j - 16)
    else 0#8

/-- Words from `b` where bit `i mod 8` of `imm` is set, and from `a` elsewhere. -/
def BitVec.blendWords {w : Nat} (a b : BitVec w) (imm : BitVec 8) : BitVec w :=
  BitVec.ofLanes w 16 fun i => if imm.getLsbD (i % 8) then b.lane 16 i else a.lane 16 i

namespace Sha256

/-- The round mixing of the first working word. -/
def «Σ₀» (x : BitVec 32) : BitVec 32 := x.rotateRight 2 ^^^ x.rotateRight 13 ^^^ x.rotateRight 22

/-- The round mixing of the fifth working word. -/
def «Σ₁» (x : BitVec 32) : BitVec 32 := x.rotateRight 6 ^^^ x.rotateRight 11 ^^^ x.rotateRight 25

/-- The message-schedule mixing of the word fifteen places back. -/
def σ₀ (x : BitVec 32) : BitVec 32 := x.rotateRight 7 ^^^ x.rotateRight 18 ^^^ x >>> 3

/-- The message-schedule mixing of the word two places back. -/
def σ₁ (x : BitVec 32) : BitVec 32 := x.rotateRight 17 ^^^ x.rotateRight 19 ^^^ x >>> 10

/-- Bit by bit, `y` where `x` is set and `z` elsewhere. -/
def ch (x y z : BitVec 32) : BitVec 32 := (x &&& y) ^^^ (~~~x &&& z)

/-- Bit by bit, the value at least two of the three words agree on. -/
def maj (x y z : BitVec 32) : BitVec 32 := (x &&& y) ^^^ (x &&& z) ^^^ (y &&& z)

/-- The eight working words. -/
structure State where
  (a b c d e f g h : BitVec 32)

/-- One round, with the message word already added to its round constant. -/
def State.round (s : State) (wk : BitVec 32) : State :=
  let t := ch s.e s.f s.g + «Σ₁» s.e + wk + s.h
  ⟨t + maj s.a s.b s.c + «Σ₀» s.a, s.a, s.b, s.c, t + s.d, s.e, s.f, s.g⟩

/-- Two rounds, the state split as `sha256rnds2` holds it.

The source holds A, B, E, F and the destination C, D, G, H, from the top dword down.
The result holds the new A, the previous A, the new E, and the previous E, from the top down. -/
def rounds2 (cdgh abef wk : BitVec 128) : BitVec 128 :=
  let s : State := ⟨abef.lane 32 3, abef.lane 32 2, cdgh.lane 32 3, cdgh.lane 32 2,
    abef.lane 32 1, abef.lane 32 0, cdgh.lane 32 1, cdgh.lane 32 0⟩
  let s1 := s.round (wk.lane 32 0)
  let s2 := s1.round (wk.lane 32 1)
  BitVec.ofLanes 128 32 fun | 0 => s1.e | 1 => s2.e | 2 => s1.a | _ => s2.a

/-- The first half of four schedule steps: each word plus the mixing of the next one.

The destination holds words 0 to 3, and the source's low dword holds word 4. -/
def msg1 (w0123 w4 : BitVec 128) : BitVec 128 :=
  BitVec.ofLanes 128 32 fun i =>
    w0123.lane 32 i + σ₀ (if i < 3 then w0123.lane 32 (i + 1) else w4.lane 32 0)

/-- The second half of four schedule steps.

The destination holds the partial sums, and the source's two top dwords hold words 14 and 15.
Each new word feeds the one two places later. -/
def msg2 (sums w : BitVec 128) : BitVec 128 :=
  let w16 := sums.lane 32 0 + σ₁ (w.lane 32 2)
  let w17 := sums.lane 32 1 + σ₁ (w.lane 32 3)
  let w18 := sums.lane 32 2 + σ₁ w16
  let w19 := sums.lane 32 3 + σ₁ w17
  BitVec.ofLanes 128 32 fun | 0 => w16 | 1 => w17 | 2 => w18 | _ => w19

end Sha256

/-- Each lane of `c` bits of `a`, mapped by `f`. -/
def BitVec.mapLanes {w : Nat} (c : Nat) (f : BitVec c → BitVec c) (a : BitVec w) : BitVec w :=
  BitVec.ofLanes w c fun i => f (a.lane c i)

/-- Any bitwise function of three vectors, given by its truth table.

Bit `4x + 2y + z` of `imm` is the output for input bits `x` of `a`, `y` of `b`, and `z` of `c`. -/
def BitVec.ternaryLogic {w : Nat} (a b c : BitVec w) (imm : BitVec 8) : BitVec w :=
  let pick (bit : Bool) (v : BitVec w) := if bit then v else ~~~v
  (List.range 8).foldl (fun acc k =>
    if imm.getLsbD k then
      acc ||| (pick (k / 4 % 2 == 1) a &&& pick (k / 2 % 2 == 1) b &&& pick (k % 2 == 1) c)
    else acc) 0#w

def BitVec.toFloat32 (v : BitVec 32) : Float32 :=
  Float32.ofBits (UInt32.ofBitVec v)

def Float32.toBitVec (f : Float32) : BitVec 32 :=
  UInt32.toBitVec (Float32.toBits f)

/-- An SSE single-precision operation on one lane: a NaN operand propagates (quieted, the first
operand winning), and an invalid operation gives the default NaN ("QNaN floating-point
indefinite"). In binary32, `0x400000` is bit 22, the most significant fraction bit, which makes a
NaN quiet; `0xffc00000` (sign set, exponent all ones, fraction `100…0`) is the default NaN.
Lean's `Float32` can't express this: its logical model has a single NaN (all NaNs are equal), so
every NaN result reads back as `0x7fc00000`. -/
def sseBinOp (op : Float32 → Float32 → Float32) (a b : BitVec 32) : BitVec 32 :=
  if a.toFloat32.isNaN then a ||| 0x400000#32
  else if b.toFloat32.isNaN then b ||| 0x400000#32
  else let r := op a.toFloat32 b.toFloat32; if r.isNaN then 0xffc00000#32 else r.toBitVec

def BitVec.toFloat64 (v : BitVec 64) : Float :=
  Float.ofBits (UInt64.ofBitVec v)

def Float.toBitVec (f : Float) : BitVec 64 :=
  UInt64.toBitVec (Float.toBits f)

/-- An AVX/SSE scalar binary64 binary operation: a NaN operand propagates (quieted with bit 51
`0x0008000000000000`, first operand winning), and an invalid operation yields QNaN indefinite
`0xfff8000000000000`. -/
def sseBinOp64 (op : Float → Float → Float) (a b : BitVec 64) : BitVec 64 :=
  if a.toFloat64.isNaN then a ||| 0x0008000000000000#64
  else if b.toFloat64.isNaN then b ||| 0x0008000000000000#64
  else let r := op a.toFloat64 b.toFloat64
       if r.isNaN then 0xfff8000000000000#64 else r.toBitVec

/-- AVX/SSE scalar binary64 square root (`vsqrtsd`). -/
def sseSqrt64 (a : BitVec 64) : BitVec 64 :=
  if a.toFloat64.isNaN then a ||| 0x0008000000000000#64
  else let r := a.toFloat64.sqrt
       if r.isNaN then 0xfff8000000000000#64 else r.toBitVec

/-- FMA3 scalar binary64 fused multiply-add (`vfmadd231sd dst, src1, src2`: `src1 * src2 + dst`). -/
def sseFma231_64 (dst src1 src2 : BitVec 64) : BitVec 64 :=
  if dst.toFloat64.isNaN then dst ||| 0x0008000000000000#64
  else if src1.toFloat64.isNaN then src1 ||| 0x0008000000000000#64
  else if src2.toFloat64.isNaN then src2 ||| 0x0008000000000000#64
  else
    let u := Float.Model.UnpackedFloat.fma .binary64
      (Float.Model.UnpackedFloat.unpack .binary64 src1)
      (Float.Model.UnpackedFloat.unpack .binary64 src2)
      (Float.Model.UnpackedFloat.unpack .binary64 dst)
    if u.isNaN then 0xfff8000000000000#64
    else Float.Model.UnpackedFloat.pack .binary64 u

/-- `vcvtsi2sd`: signed integer (`i32`/`i64`) to IEEE-754 `binary64` (RN-even). -/
def sseCvtSi2Sd {n : Width} (v : n.type) : BitVec 64 :=
  Float.Model.UnpackedFloat.pack .binary64
    (Float.Model.UnpackedFloat.ofInt .binary64 v.toInt)

/-- Truncate an `UnpackedFloat` toward zero to an exact integer (if finite). -/
def sseTruncToInt : Float.Model.UnpackedFloat → Option Int
  | .zero _ => some 0
  | .finite s m e _ =>
    let mag : Nat := if 0 ≤ e then m * 2 ^ e.toNat else m / 2 ^ (-e).toNat
    some (match s with | .positive => (mag : Int) | .negative => -(mag : Int))
  | .infinity _ | .notANumber => none

/-- `vcvttsd2si`: IEEE-754 `binary64` to signed integer (`i32`/`i64`) truncating toward zero;
out-of-range/NaN/Inf yields Intel integer indefinite (`intMin`). -/
def sseCvtTsd2Si (n : Width) (a : BitVec 64) : n.type :=
  match sseTruncToInt (Float.Model.UnpackedFloat.unpack .binary64 a) with
  | some z =>
    if -(2 ^ (n.bits - 1) : Int) ≤ z ∧ z < (2 ^ (n.bits - 1) : Int) then
      BitVec.ofInt n.bits z
    else BitVec.intMin n.bits
  | none => BitVec.intMin n.bits

structure StatusFlags where
  cf : Bool
  pf : Bool
  af : Bool
  zf : Bool
  sf : Bool
  of : Bool
  deriving Repr, BEq, DecidableEq, Hashable, Lean.ToExpr

/-- `vucomisd` RFLAGS result (`cf, pf, af, zf, sf, of`). -/
def sseUcomisdFlags (a b : BitVec 64) : StatusFlags :=
  match Float.Model.UnpackedFloat.compare
      (Float.Model.UnpackedFloat.unpack .binary64 a)
      (Float.Model.UnpackedFloat.unpack .binary64 b) with
  | none     => ⟨true,  true,  false, true,  false, false⟩
  | some .lt => ⟨true,  false, false, false, false, false⟩
  | some .eq => ⟨false, false, false, true,  false, false⟩
  | some .gt => ⟨false, false, false, false, false, false⟩

abbrev DataMem := Mem 64
instance : Repr DataMem where reprPrec _ _ := "<opaque memory>"
structure MachineData where -- does not include code or program position
  regs : Reg64s := {}
  zmms : RegZmms := {}
  status : StatusFlags := .mk false false false false false false
  df : Bool := false  -- Direction flag (RFLAGS bit 10)
  dmem : DataMem := ∅
  deriving Repr, BEq, DecidableEq

-- We only allow nondeterministic choices for a fixed set of types.
class inductive NondetSupportingType : Type -> Type
  | bitvec (w : Width) : NondetSupportingType w.type
  | avx_bitvec (aw : AvxWidth) : NondetSupportingType aw.type
  | bool : NondetSupportingType Bool
  | statusFlags : NondetSupportingType StatusFlags

def NondetSupportingType.from_hash {α} [t : NondetSupportingType α] (h : UInt64) : α :=
  match t with
  | .bool => h % 2 != 0
  | .statusFlags => let h := h.toBitVec; (.mk h[0] h[1] h[2] h[3] h[4] h[5])
  | .bitvec w => h.toBitVec.setWidth w.bits
  | .avx_bitvec w => h.toBitVec.setWidth w.bits

instance (w : Width) : NondetSupportingType w.type := .bitvec w
instance (w : AvxWidth) : NondetSupportingType w.type := .avx_bitvec w
instance : NondetSupportingType Bool := .bool
instance : NondetSupportingType StatusFlags := .statusFlags

structure MachineState where
  data : MachineData
  pc : Int64

abbrev AddressBound := Fin (UInt64.size + 1)

inductive Effects
  | done (a : MachineState)
  | unimplemented (msg : String)
  | gp_unaligned (addr : BitVec 64) (w : Nat)
  -- #DE: division by zero, or a quotient too large for its destination
  | divide_error
  -- loads and stores *outside* the data memory, eg. MMIO, might still affect the data memory:
  -- for instance, MMIO reads/writes at certain device register addresses might change what
  -- data memory the process logically owns vs what memory is owned by devices
  | nonmem_load (dmem : DataMem) (addr : BitVec 64) (w : Width) (ret : w.type → DataMem → Effects)
  | nonmem_store (dmem : DataMem) (addr : BitVec 64) {w : Width} (v : w.type) (ret: DataMem → Effects)
  | undefined {α : Type} [NondetSupportingType α] (ret : α → Effects)
  | require_read_access (span : Std.Rco AddressBound) (ok : Unit → Effects)
  | require_write_access (span : Std.Rco AddressBound) (ok : Unit → Effects)
  | require_exec_access (p: Std.Rco Int64) (ok : Unit → Effects)
export Effects (unimplemented nonmem_load nonmem_store undefined require_read_access require_write_access require_exec_access)

-- Splits the interval in two halves in case of overflow
def require_access (access : Std.Rco AddressBound → (Unit → Effects) → Effects)
    (addr : BitVec 64) (bytes : UInt64) (ok : Unit → Effects) : Effects :=
  let start : AddressBound := addr.toFin.castSucc
  let stop := start.val + bytes.toNat
  if h : stop ≤ UInt64.size then
    access ⟨start, ⟨stop, Nat.lt_succ_of_le h⟩⟩ ok
  else
    access ⟨start, Fin.last UInt64.size⟩ fun () =>
      access ⟨0, ⟨stop - UInt64.size, by have := bytes.toNat_lt_size; omega⟩⟩ ok

-- the unused `Std.Rco Int64` argument and the unmodified `MachineData` return
-- value are present for uniformity with RegOrMem.interp
@[kstep] def Reg.interp {w} (r : Reg w) (s : MachineData) (_ : Std.Rco Int64)
  (ret : w.type → MachineData → Effects) : Effects :=
  ret (s.regs.get r) s

-- Since MMIO can cause devices to do arbitrary actions, a load might actually
-- *modify* memory. For instance:
-- A TEST instruction might load a flag from an MMIO address and bitwise-and it with
-- an immediate, and if the result is non-zero, it might mean that some device has
-- finished processing a buffer and therefore now passes ownership of that buffer
-- to the CPU.
-- Note that `ret` takes a whole `MachineData` instead of only `DataMem`, which
-- provides a bit more flexibility than we need: MachineData.load might change
-- dmem, but will not change the registers or status flags.
-- But this superfluous flexibility helps us simplify the state-threading:
-- Instead of writing `fun v dmem => ... { s with dmem } ...` everywhere, we
-- can just write `fun v s => ...` and the new `s` will shadow the old `s`.
def MachineData.load
  (s : MachineData) (addr : BitVec 64) (w : Width)
  (ret : w.type → MachineData → Effects): Effects :=
  require_access require_read_access addr (UInt64.ofNat w.bytes) (fun _unit =>
    match Mem.loadInt s.dmem addr w.bytes with
    | .some i => ret (.ofInt _ i) s
    | .none => nonmem_load s.dmem addr w (fun v dmem => ret v { s with dmem }))

-- Alternatively, we could define this in terms of BitVecs without %:
-- (addr &&& BitVec.ofNat 64 (bytes - 1)) == 0#64
def isAligned (bytes : Nat) (addr : BitVec 64) : Bool :=
  addr.toNat % bytes == 0

-- Legacy SSE instructions are generally stricter about alignment requirements,
-- while AVX (VEX-encoded) instructions can mostly deal with unaligned
-- addresses (https://discourse.llvm.org/t/memory-alignment-model-on-avx-avx2-and-avx-512-targets/34705).
-- For this reason we default checkAlign to false.
def MachineData.loadAvx
  (s : MachineData) (addr : BitVec 64) (w : AvxWidth)
  (ret : w.type → MachineData → Effects) (checkAlign : Bool := false) : Effects :=
  if checkAlign && !(isAligned w.bytes addr) then
    .gp_unaligned addr w.bytes
  else
    require_access require_read_access addr (UInt64.ofNat w.bytes) (fun _unit =>
      match Mem.loadInt s.dmem addr w.bytes with
      | .some i => ret (.ofInt _ i) s
      | .none => unimplemented "AVX nonmem load not supported")

def MachineData.store (s : MachineData) (addr : BitVec 64) {w : Width} (v : w.type) (ret: MachineData → Effects) : Effects :=
  require_access require_write_access addr (UInt64.ofNat w.bytes) (fun _unit =>
    match Mem.loadInt s.dmem addr w.bytes with
    | .some _ =>
        ret { s with dmem := Mem.storeInt s.dmem addr w.bytes v.toInt }
    | .none => nonmem_store s.dmem addr v (fun dmem' => ret { s with dmem := dmem' }))

def MachineData.storeAvx (s : MachineData) (addr : BitVec 64) {w : AvxWidth} (v : w.type) (ret: MachineData → Effects) (checkAlign : Bool := false) : Effects :=
  if checkAlign && !(isAligned w.bytes addr) then
    .gp_unaligned addr w.bytes
  else
    require_access require_write_access addr (UInt64.ofNat w.bytes) (fun _unit =>
      match Mem.loadInt s.dmem addr w.bytes with
      | .some _ =>
          ret { s with dmem := Mem.storeInt s.dmem addr w.bytes v.toInt }
      | .none => unimplemented "AVX nonmem store not supported")

class Labels where label? : Label → Option Int64
export Labels (label?)

/-- `L₁ ⊆ L₂` means every label resolved by `L₁` resolves to the same address in `L₂`. -/
instance : HasSubset Labels where
  Subset L₁ L₂ := ∀ l a, L₁.label? l = some a → L₂.label? l = some a

-- This prevents proofs from reasoning about the concrete value of
-- unresolvedLabel -- see
-- https://leanprover.zulipchat.com/#narrow/channel/639556-Kraken/topic/non-existing.20labels.20resolve.20to.20address.20.28-1.29/near/630167467
-- for a rationale.
opaque unresolvedLabel (l : Label) : Int64 :=
  panic! s!"unresolved label: {l}"

def Labels.label! [Labels] (l : Label) : Int64 :=
  match label? l with
  | .some a => a
  | .none => unresolvedLabel l

export Labels (label!)

@[simp]
theorem Labels.label!_of_label? {_ : Labels} {l : Label} {a : Int64} (h : label? l = some a) :
    label! l = a := by
  simp [label!, h]

@[reducible]
def Labels.label [Labels] (l : Label) : Int64 := label! l

export Labels (label)

@[simp]
theorem Labels.label_eq_of_label? {_ : Labels} {l : Label} {a : Int64} (h : label? l = some a) :
    label l = a :=
  label!_of_label? h

@[kstep] def ConstExpr.interp! [Labels] : ConstExpr → Std.Rco _root_.Int64 → _root_.Int64
  | .label l, _ => label! l
  | .int64 i, _ => i
  | .before_current_instruction, r => r.lower
  | .after_current_instruction, r => r.upper
  | .add e1 e2, p => e1.interp! p + e2.interp! p
  | .sub e1 e2, p => e1.interp! p - e2.interp! p

@[kstep] def AddrExpr.interp [Labels] [address_size : AddressSize] (a : AddrExpr) (s : Reg64s) (p : Std.Rco Int64) :=
  let base := match a.base with
              | .some (.reg r) => (s.get64 r).toAddressSize.signed
              | .some .rip => p.upper.toInt
              | .none => 0
  let idx := match a.idx with
             | .some ⟨r, c⟩ => (s.get64 r).toAddressSize.signed * c.bytes
             | .none => 0
  BitVec.ofInt address_size.address_size.bits (base + idx + (a.disp.interp! p).toInt)

@[kstep] def RegOrMem.interp {w} [Labels] [AddressSize]
  (o : RegOrMem w) (s : MachineData) (p : Std.Rco Int64)
  (ret : w.type → MachineData → Effects) :=
match o with
  | .reg r => ret (s.regs.get r) s
  | .mem a => s.load ((a.interp s.regs p).zeroExtend _) w ret

def AvxRegOrMem.interp {w} [Labels] [AddressSize]
  (o : AvxRegOrMem w) (s : MachineData) (p : Std.Rco Int64)
  (ret : w.type → MachineData → Effects) (checkAlign : Bool := false) :=
match o with
  | .avx r => ret (s.zmms.get r) s
  | .mem a => s.loadAvx ((a.interp s.regs p).zeroExtend _) w ret checkAlign

/-- Read the low 64 bits of an `AvxReg` or an unaligned 8-byte memory operand (for scalar `sd` ops). -/
def AvxRegOrMem.interp64 {w} [Labels] [AddressSize]
  (o : AvxRegOrMem w) (s : MachineData) (p : Std.Rco Int64)
  (ret : BitVec 64 → MachineData → Effects) :=
match o with
  | .avx r => ret ((s.zmms.get r).take 64) s
  | .mem a => s.load ((a.interp s.regs p).zeroExtend _) .W64 ret

@[kstep]
def MachineData.setReg (s : MachineData) {w} (r : Reg w) (v : w.type) : MachineData :=
  { s with regs := s.regs.set r v }

def MachineData.setAvxReg (s : MachineData) {w : AvxWidth} (r : AvxReg w) (v : w.type) : MachineData :=
  { s with zmms := s.zmms.set r v }

def MachineData.setAvxLegacyReg (s : MachineData) {w : AvxWidth} (r : AvxReg w) (v : w.type) : MachineData :=
  { s with zmms := s.zmms.setLegacy r v }

@[kstep]
def MachineData.set {w} [Labels] [AddressSize] (s : MachineData) (d : Dst w) (v : w.type) (p : Std.Rco Int64) (ret : MachineData → Effects) : Effects :=
  match d with
  | .reg r => ret (s.setReg r v)
  | .mem a => s.store ((a.interp s.regs p).zeroExtend _) v ret

def MachineData.setAvx {aw} [Labels] [AddressSize] (s : MachineData) (d : AvxDst aw) (v : aw.type) (p : Std.Rco Int64) (ret : MachineData → Effects) (checkAlign : Bool := false) : Effects :=
match d with
  | .avx r => ret (s.setAvxReg r v)
  | .mem a => s.storeAvx ((a.interp s.regs p).zeroExtend _) v ret checkAlign

def MachineData.setAvxLegacy {w} [Labels] [AddressSize] (s : MachineData) (d : AvxDst w) (v : w.type) (p : Std.Rco Int64) (ret : MachineData → Effects) (checkAlign : Bool := false) : Effects :=
match d with
  | .avx r => ret (s.setAvxLegacyReg r v)
  | .mem a => s.storeAvx ((a.interp s.regs p).zeroExtend _) v ret checkAlign

@[kstep] def Operand.interp {w} [Labels] [AddressSize]
  (o : Operand w) (s : MachineData) (p : Std.Rco Int64)
  (ret : w.type → MachineData → Effects) :=
  match o with
  | regOrMem rm => rm.interp s p ret
  | .imm v => ret ((v.interp! p).toBitVec.truncate _) s
  -- we rely on assemblers erroring out on too-large immediates in uniform ops

@[kstep]
def CondCode.interp (cc : CondCode) (s : StatusFlags) : Bool := match cc with
  | .o  => s.of | .no => !s.of
  | .c  => s.cf | .nc => !s.cf
  | .z  => s.zf | .nz => !s.zf
  | .be => s.cf || s.zf | .a  => !s.cf && !s.zf
  | .s  => s.sf | .ns => !s.sf
  | .p  => s.pf | .np => !s.pf
  | .l  => s.sf != s.of | .ge => s.sf == s.of
  | .le => (s.sf != s.of) || s.zf | .g  => !s.zf && (s.sf == s.of)

@[kstep] def ShiftCountExpr.interp [Labels] (c : ShiftCountExpr) (s : MachineData) (p : Std.Rco Int64) := match c with
  | .cl => s.regs.rcx.toBitVec.take 8
  | .imm8 v => (v.interp! p).toBitVec.take _
@[kstep] def ShiftCountExpr.interpMasked [Labels] (c : ShiftCountExpr) (s : MachineData) (p : Std.Rco Int64) (w : Width) : Nat :=
  (c.interp s p).toNat &&& match w with | .W64 => 0x3f | _ => 0x1f -- "masked to 5 bits (or 6 bits with a 64-bit operand)"

@[kstep] def RelRegOrMem.interp [Labels] [AddressSize]
  (o : RelRegOrMem) (s : MachineData) (p : Std.Rco Int64)
  (ret : BitVec 64 → MachineData → Effects) :=
  match o with
  | .rel c => ret (p.upper + c.interp! p).toBitVec s
  | .reg r => ret (s.regs.get r) s
  | .mem a => s.load ((a.interp s.regs p).zeroExtend _) .W64 ret

structure StatusFlags.from_result.Remaining where
  cf : Bool
  af : Bool
  of : Bool
  deriving Repr, BEq, DecidableEq

-- TEMPORARY: definitions stolen from Lean 4.28's standard library, but with a
-- different name so that this file builds with both 4.27 and 4.28
namespace BitVec
def cpopNatRec_ {w} (x : BitVec w) (pos acc : Nat) : Nat :=
  match pos with
  | 0 => acc
  | n + 1 => x.cpopNatRec_ n (acc + (x.getLsbD n).toNat)

def cpop_ {w} (x : BitVec w) : BitVec w := BitVec.ofNat w (cpopNatRec_ x w 0)
end BitVec

@[kstep] def StatusFlags.from_result {w} (result : BitVec w) (f : from_result.Remaining) : StatusFlags :=
  { pf := (result.take 8).cpop_ % 2 == BitVec.zero _
    zf := result == BitVec.zero _
    sf := result.msb, cf := f.cf, af := f.af, of := f.of }



/-- A string instruction's pointer register, read at the address size. -/
def MachineData.stringPtr [address_size : AddressSize] (s : MachineData) (r : Reg64) : BitVec 64 :=
  (s.regs.get (.low r address_size.address_size)).zeroExtend 64

/-- A string instruction's register, moved by `n` at the address size. -/
def MachineData.stepString [address_size : AddressSize] (s : MachineData) (r : Reg64) (n : Int) :
    MachineData :=
  let r := Reg.low r address_size.address_size
  { s with regs := s.regs.set r (s.regs.get r + .ofInt _ n) }

/-- A `rep` prefix: `count` iterations of `step`, each followed by stepping the count register down. -/
def MachineData.repeatString [AddressSize] (step : MachineData → (MachineData → Effects) → Effects) :
    (count : Nat) → MachineData → (MachineData → Effects) → Effects
  | 0, s, next => next s
  | count + 1, s, next => step s (fun s => repeatString step count (s.stepString .rcx (-1)) next)

/-- A `rep` prefix on a string instruction that uses the registers `rs` besides the count.
At a 32-bit address size and a zero count, some processors still write the count and pointers
back as 32-bit registers, clearing their upper halves, and others leave them alone. -/
def MachineData.repString [address_size : AddressSize]
    (step : MachineData → (MachineData → Effects) → Effects) (rs : List Reg64) (s : MachineData)
    (next : MachineData → Effects) : Effects :=
  let count := (s.regs.get (.low .rcx address_size.address_size)).toNat
  if count == 0 && address_size.address_size == .W32 then
    undefined fun clear : Bool =>
      next (if clear then (Reg64.rcx :: rs).foldl (fun s r => s.stepString r 0) s else s)
  else repeatString step count s next

set_option maxHeartbeats 1000000
@[kstep] def Operation.interp [Labels] [address_size : AddressSize]
  {w} (i : Operation w) (p : Std.Rco Int64) (s : MachineData)
  (next : MachineData → Effects) (jmp : Int64 → MachineData → Effects) : Effects :=
  match (generalizing := false) (motive := Operation w → Effects) i with
  | .mov dst src => src.interp s p (fun val s => s.set dst val p next)
  | .movsx dst src => src.interp s p (fun val s => s.set dst (val.signExtend _) p next)
  | .movzx dst src => src.interp s p (fun val s => s.set dst (val.zeroExtend _) p next)
  | .push src =>
    src.interp s p (fun v s =>
    let rsp := s.regs.get64 .rsp - w.bytesv
    { s with regs := s.regs.set64 .rsp rsp }.store rsp v next)
  | .pop dst =>
    let rsp := s.regs.get64 .rsp
    s.load rsp w (fun val s =>
    let s := { s with regs := s.regs.set64 .rsp (rsp + w.bytesv) }
    s.set dst val p next)
  -- The pointers move up when the direction flag is clear and down when it is set.
  | .movs rep =>
    let delta : Int := if s.df then -w.bytes else w.bytes
    let step s next :=
      s.load (s.stringPtr .rsi) w (fun v s =>
      s.store (s.stringPtr .rdi) v (fun s =>
      next ((s.stepString .rsi delta).stepString .rdi delta)))
    if rep then MachineData.repString step [.rsi, .rdi] s next
    else step s next
  | .stos rep =>
    let delta : Int := if s.df then -w.bytes else w.bytes
    let step s next :=
      s.store (s.stringPtr .rdi) (s.regs.get (.low .rax w)) (fun s =>
      next (s.stepString .rdi delta))
    if rep then MachineData.repString step [.rdi] s next
    else step s next
  | .setcc cc dst =>
    s.set dst (cc.interp s.status) p next
  | .cmovcc cc dst src =>
    src.interp s p (fun src s =>
    let v := if cc.interp s.status then src else s.regs.get dst
    next (s.setReg dst v))
-- Arithmetic
  | .lea dst src => next (s.setReg dst ((src.interp s.regs p).zeroExtend _))
  | .add dst src =>
    src.interp s p (fun a s =>
    dst.interp s p (fun b s =>
    let v := a + b
    let status := .from_result v {
      cf := v.unsigned != a.unsigned + b.unsigned
      af := (v.take 4).unsigned != (a.take 4).unsigned + (b.take 4).unsigned,
      of := v.signed != a.signed + b.signed }
    { s with status }.set dst v p next))
  | .adc dst src =>
    src.interp s p (fun a s =>
    dst.interp s p (fun b s =>
    let c := s.status.cf
    let v := a + b + c
    let status := .from_result v {
      cf := v.unsigned != a.unsigned + b.unsigned + c
      af := (v.take 4).unsigned != (a.take 4).unsigned + (b.take 4).unsigned + c,
      of := v.signed != a.signed + b.signed + c }
    { s with status }.set dst v p next))
  | .adcx dst src =>
    src.interp s p (fun a s =>
    dst.interp s p (fun b s =>
    let v := a + b + s.status.cf
    let cf := v.unsigned != a.unsigned + b.unsigned + s.status.cf
    next { s with regs := s.regs.set dst v, status := { s.status with cf := cf }}))
  | .adox dst src =>
    src.interp s p (fun a s =>
    dst.interp s p (fun b s =>
    let v := a + b + s.status.of
    let of := v.unsigned != a.unsigned + b.unsigned + s.status.of
    next { s with regs := s.regs.set dst v, status := { s.status with of := of }}))
  | .inc dst =>
    dst.interp s p (fun a s =>
    let v := a + 1
    let status := .from_result v {
      cf := s.status.cf
      af := (v.take 4).unsigned != (a.take 4).unsigned + 1,
      of := v.signed != a.signed + 1 }
    { s with status }.set dst v p next)
  | .dec dst =>
    dst.interp s p (fun a s =>
    let v := a - 1
    let status := .from_result v {
      cf := s.status.cf
      af := (v.take 4).unsigned != (a.take 4).unsigned - 1,
      of := v.signed != a.signed - 1 }
    { s with status }.set dst v p next)
  | .neg dst =>
    dst.interp s p (fun b s =>
    let v := -b
    let status := .from_result v {
      cf := b != 0
      af := (b.take 4) != 0,
      of := v.signed != - b.signed }
    { s with status }.set dst v p next)
  | .sub dst src =>
    src.interp s p (fun a s =>
    dst.interp s p (fun b s =>
    let v := b - a
    let status := .from_result v {
      cf := v.unsigned != b.unsigned - a.unsigned
      af := (v.take 4).unsigned != (b.take 4).unsigned - (a.take 4).unsigned,
      of := v.signed != b.signed - a.signed }
    { s with status }.set dst v p next))
  | .sbb dst src =>
    src.interp s p (fun a s =>
    dst.interp s p (fun b s =>
    let c := s.status.cf
    let v := b - a - c
    let status := .from_result v {
      cf := v.unsigned != b.unsigned - a.unsigned - c
      af := (v.take 4).unsigned != (b.take 4).unsigned - (a.take 4).unsigned - c,
      of := v.signed != b.signed - a.signed - c }
    { s with status }.set dst v p next))
  | .cmp a b =>
    a.interp s p (fun a s =>
    b.interp s p (fun b s =>
    let v := a - b
    let status := .from_result v {
      cf := v.unsigned != a.unsigned - b.unsigned
      af := (v.take 4).unsigned != (a.take 4).unsigned - (b.take 4).unsigned,
      of := v.signed != a.signed - b.signed }
    next { s with status }))
  | .mul src =>
    let a := s.regs.get (Reg.low .rax w)
    src.interp s p (fun b s =>
    let v := a * b
    let vn := a.unsigned * b.unsigned
    let s := if w == .W8
      then s.setReg (.low .rax .W16) (.ofInt _ vn)
      else (s.setReg (.low .rax w) v).setReg (.low .rdx w) (.ofInt _ (vn >>> w.bits))
    undefined (λ sf => undefined (λ zf => undefined (λ af => undefined (λ pf =>
    next { s with status := { cf := v.unsigned != vn, pf, af, zf, sf, of := v.unsigned != vn }})))))
  | .mulx r_hi r_lo src1 =>
    src1.interp s p (fun a s =>
    let b := s.regs.get (.low .rdx w)
    let v := a.unsigned * b.unsigned
    let s := s.setReg r_lo (.ofInt _ v) -- if r_hi = r_li, hi is written:
    let s := s.setReg r_hi (.ofInt _ (v >>> w.bits))
    next s)
  -- imul1 and imul collectively describe variants of the same
  -- syntax level `imul` instruction, where imul1 is the 1-operand case
  | .imul1 src =>
    let a := s.regs.get (Reg.low .rax w)
    src.interp s p (fun b s =>
    let v := a.toInt * b.toInt
    let s := if w == .W8 then
      s.setReg (.low .rax .W16) (BitVec.ofInt 16 v)
    else
      let result := BitVec.ofInt (w.bits * 2) v
      let low := result.take w.bits
      let high := (result.drop w.bits).setWidth _
      (s.setReg (.low .rax w) low).setReg (.low .rdx w) high
    undefined (λ sf => undefined (λ zf => undefined (λ af => undefined (λ pf =>
    let low := BitVec.ofInt w.bits v
    let cf := v != low.toInt
    next { s with status := { cf := cf, pf, af, zf, sf, of := cf }})))))
  | .imul dst src1 src2 =>
    src1.interp s p (fun a s =>
    src2.interp s p (fun b s =>
    let v := a * b
    s.set (match (generalizing := false) (motive := Option (RegOrMem w) → RegOrMem w)
             dst with | .some dst => dst | _ => src1) v p (fun s =>
    let cf := v.signed != a.signed * b.signed
    undefined (λ sf => undefined (λ zf => undefined (λ af => undefined (λ pf =>
    next { s with status := { cf := cf, pf, af, zf, sf, of := cf }})))))))
  -- The dividend is ah:al for 8 bits and rdx:rax (dx:ax, edx:eax) otherwise. The quotient goes
  -- to al (rax), the remainder to ah (rdx); all flags are undefined.
  | .div src =>
    src.interp s p (fun b s =>
    let n := if w == .W8 then (s.regs.get (.low .rax .W16)).toNat
      else (s.regs.get (.low .rdx w) ++ s.regs.get (.low .rax w)).toNat
    let (q, r) := (n / b.toNat, n % b.toNat)
    if b == 0 || 2 ^ w.bits ≤ q then .divide_error else
    let s := if w == .W8 then s.setReg (.low .rax .W16) (BitVec.ofNat 8 r ++ BitVec.ofNat 8 q)
      else (s.setReg (.low .rax w) (.ofNat _ q)).setReg (.low .rdx w) (.ofNat _ r)
    undefined (λ (status : StatusFlags) => next { s with status }))
  -- The quotient is rounded towards zero; the remainder has the sign of the dividend.
  | .idiv src =>
    src.interp s p (fun b s =>
    let n := if w == .W8 then (s.regs.get (.low .rax .W16)).toInt
      else (s.regs.get (.low .rdx w) ++ s.regs.get (.low .rax w)).toInt
    let (q, r) := (n.tdiv b.toInt, n.tmod b.toInt)
    if b == 0 || q < -2 ^ (w.bits - 1) || 2 ^ (w.bits - 1) ≤ q then .divide_error else
    let s := if w == .W8 then s.setReg (.low .rax .W16) (BitVec.ofInt 8 r ++ BitVec.ofInt 8 q)
      else (s.setReg (.low .rax w) (.ofInt _ q)).setReg (.low .rdx w) (.ofInt _ r)
    undefined (λ (status : StatusFlags) => next { s with status }))
-- Bitwise
  | .test a b =>
    a.interp s p (fun a s =>
    b.interp s p (fun b s =>
    let v := a &&& b
    undefined (fun af =>
    let status := .from_result v { cf := false, af, of := false}
    next { s with status})))
  | .and dst src | .or dst src | .xor dst src =>
    dst.interp s p (fun a s =>
    src.interp s p (fun b s =>
    let v := match i with | .and _ _ => a &&& b | .or _ _ => a ||| b | _ => a ^^^ b
    undefined (fun af =>
    let status := .from_result v { cf := false, of := false, af }
    { s with status }.set dst v p next)))
  | .not dst =>
    dst.interp s p (fun a s =>
    let v := ~~~a
    s.set dst v p next)
  | .shl dst count =>
    dst.interp s p (fun a s =>
    let count := count.interpMasked s p w
    -- A zero count leaves flags unchanged but still writes dst, zero-extending 32-bit registers.
    if count == 0 then s.set dst a p next else
    let v := a <<< count
    undefined (λ af =>
    (λ setcf => if count < w.bits then setcf (a <<< (count-1)).msb else undefined setcf) (λ cf =>
    (λ setof => if count == 1 then setof (v.msb != a.msb) else undefined setof) (λ of =>
    { s with status := .from_result v { s.status with cf, af, of } }.set dst v p next))))
  | .shr dst count =>
    dst.interp s p (fun a s =>
    let count := count.interpMasked s p w
    if count == 0 then s.set dst a p next else
    let v := a.ushiftRight count
    undefined (λ af =>
    (λ setcf => if count < w.bits then setcf (a.getLsbD (count-1)) else undefined setcf) (λ cf =>
    (λ setof => if count == 1 then setof a.msb else undefined setof) (λ of =>
    { s with status := .from_result v { s.status with cf, af, of } }.set dst v p next))))
  | .sar dst count =>
    dst.interp s p (fun a s =>
    let count := count.interpMasked s p w
    if count == 0 then s.set dst a p next else
    let v := a.sshiftRight count
    let cf := (a.sshiftRight (count-1)).getLsbD 0
    undefined (λ af =>
    (λ setof => if count == 1 then setof false else undefined setof) (λ of =>
    { s with status := .from_result v { s.status with cf, af, of } }.set dst v p next)))
  | .shrd dst src count =>
    dst.interp s p (fun a s =>
    src.interp s p (fun b s =>
    let count := count.interpMasked s p w
    if count == 0 then s.set dst a p next else
    let v := (((b.append a) >>> count).take w.bits).setWidth _
    (λ setstatus => if count > w.bits then undefined setstatus else
      let cf := a.getLsbD (count-1)
      undefined (λ af =>
      (λ setof => if count == 1 then setof (v.msb != a.msb) else undefined setof) (λ of =>
      setstatus (.from_result v { cf, af, of})))) (λ status =>
    -- The result is undefined if the count exceeds the operand size (only possible for 16 bits).
    (λ setv => if count > w.bits then undefined setv else setv v) (λ v =>
    { s with status }.set dst v p next))))
  | .shld dst src count =>
    dst.interp s p (fun a s =>
    src.interp s p (fun b s =>
    let count := count.interpMasked s p w
    if count == 0 then s.set dst a p next else
    let v := (((a.append b) <<< count).drop w.bits).setWidth _
    (λ setstatus => if count > w.bits then undefined setstatus else
      let cf := (a <<< (count-1)).msb
      undefined (λ af =>
      (λ setof => if count == 1 then setof (v.msb != a.msb) else undefined setof) (λ of =>
      setstatus (.from_result v { cf, af, of})))) (λ status =>
    (λ setv => if count > w.bits then undefined setv else setv v) (λ v =>
    { s with status }.set dst v p next))))
  | .rol dst count =>
    dst.interp s p (fun a s =>
    let count := count.interpMasked s p w
    if count == 0 then s.set dst a p next else
    let v := a.rotateLeft count
    let cf := v.getLsbD 0
    (λ setof => if count == 1 then setof (v.msb != a.msb) else undefined setof) (λ of =>
    { s with status := { s.status with cf, of } }.set dst v p next))
  | .ror dst count =>
    dst.interp s p (fun a s =>
    let count := count.interpMasked s p w
    if count == 0 then s.set dst a p next else
    let v := a.rotateRight count
    let cf := v.msb
    (λ setof => if count == 1 then setof (v.msb != a.msb) else undefined setof) (λ of =>
    { s with status := { s.status with cf, of } }.set dst v p next))
  | .rcr dst count =>
    dst.interp s p (fun a s =>
    let count := count.interpMasked s p w
    if count == 0 then s.set dst a p next else
    let t := (BitVec.ofBool s.status.cf ++ a).rotateRight count
    let (cf, v) := (t.msb, t.take w.bits)
    (λ setof => if count == 1 then setof (v.msb != a.msb) else undefined setof) (λ of =>
    { s with status := { s.status with cf, of } }.set dst v p next))
  | .rcl dst count =>
    dst.interp s p (fun a s =>
    let count := count.interpMasked s p w
    if count == 0 then s.set dst a p next else
    let t := (BitVec.ofBool s.status.cf ++ a).rotateLeft count
    let (cf, v) := (t.msb, t.take w.bits)
    (λ setof => if count == 1 then setof (v.msb != a.msb) else undefined setof) (λ of =>
    { s with status := { s.status with cf, of } }.set dst v p next))
  | .bswap dst =>
    let a := s.regs.get dst
    match (generalizing := false) (motive := Width → Effects) w with
    | .W32 =>
      let v := a.take 8 ++ a.extractLsb' 8 8 ++ a.extractLsb' 16 8 ++ a.drop 24
      next (s.setReg dst (v.setWidth _))
    | .W64 =>
      let v := a.take 8 ++ a.extractLsb' 8 8 ++ a.extractLsb' 16 8 ++ a.extractLsb' 24 8
            ++ a.extractLsb' 32 8 ++ a.extractLsb' 40 8 ++ a.extractLsb' 48 8 ++ a.drop 56
      next (s.setReg dst (v.setWidth _))
    | _ => undefined (fun v => next (s.setReg dst v))
  -- Intel SDM Vol. 2: LZCNT / TZCNT set CF := (src == 0), ZF := (res == 0); PF/AF/SF/OF undefined.
  | .lzcnt dst src | .tzcnt dst src =>
    match (generalizing := false) (motive := Width → Effects) w with
    | .W8 =>
      undefined (fun v => undefined (fun status =>
        next { s with regs := s.regs.set dst v, status }))
    | _ =>
      src.interp s p (fun a s =>
      let v := match i with | .lzcnt _ _ => a.clz | _ => a.reverse.clz
      undefined (fun pf => undefined (fun af => undefined (fun sf => undefined (fun of =>
      next { s with
        regs := s.regs.set dst v,
        status := { cf := a == 0, pf, af, zf := v == 0, sf, of } })))))
  -- Intel SDM Vol. 2: POPCNT sets ZF := (src == 0) and clears CF/PF/AF/SF/OF.
  | .popcnt dst src =>
    match (generalizing := false) (motive := Width → Effects) w with
    | .W8 =>
      undefined (fun v => undefined (fun status =>
        next { s with regs := s.regs.set dst v, status }))
    | _ =>
      src.interp s p (fun a s =>
      let v := a.cpop_
      let status : StatusFlags :=
        { cf := false, pf := false, af := false, zf := a == 0, sf := false, of := false }
      next { s with regs := s.regs.set dst v, status })
  -- Intel SDM Vol. 2: BMI2 shifts mask count to 5/6 bits (32/64-bit) and leave flags untouched.
  | .shlx dst src1 src2 | .shrx dst src1 src2 | .sarx dst src1 src2 =>
    match (generalizing := false) (motive := Width → Effects) w with
    | .W32 | .W64 =>
      src1.interp s p (fun a s =>
      let count := (s.regs.get src2).toNat &&& (w.bits - 1)
      let v := match i with
        | .shlx _ _ _ => a <<< count
        | .shrx _ _ _ => a.ushiftRight count
        | _ => a.sshiftRight count
      next (s.setReg dst v))
    | _ => undefined (fun v => next (s.setReg dst v))
  | .rorx dst src imm =>
    match (generalizing := false) (motive := Width → Effects) w with
    | .W32 | .W64 =>
      src.interp s p (fun a s =>
      let count := ((imm.interp! p).toBitVec.take 8).toNat &&& (w.bits - 1)
      next (s.setReg dst (a.rotateRight count)))
    | _ => undefined (fun v => next (s.setReg dst v))
  | .jcc cc l =>
    if cc.interp s.status
    then jmp (label! l) s
    else next s
  | .jmp tgt =>
    tgt.interp s p (fun a s =>
    jmp (.ofBitVec a) s)
  | .call tgt =>
    tgt.interp s p (fun a s =>
    let rsp := s.regs.get64 .rsp - Width.W64.bytesv
    { s with regs := s.regs.set64 .rsp rsp }.store rsp (w:=.W64) p.upper.toBitVec (jmp (.ofBitVec a)))
  | .ret =>
    let rsp := s.regs.get64 .rsp
    s.load rsp .W64 (fun ra s =>
    jmp (.ofBitVec ra) { s with regs := s.regs.set64 .rsp (rsp + 8) })
  | .cld => next { s with df := false }
  | .std => next { s with df := true }
  | nop _ | nopalign _ _ => next s
  | .prefetch _ a =>
    let _ := a.interp s.regs p
    next s

-- AVX Operations Interpreter
def AvxOperation.interp [Labels] [address_size : AddressSize]
  {w} (i : AvxOperation w) (p : Std.Rco Int64) (s : MachineData)
  (next : MachineData → Effects) : Effects :=
match i with
  | .movups dst src => src.interp s p (fun val s => s.setAvxLegacy dst val p next)
  | .vmovups dst src => src.interp s p (fun val s => s.setAvx dst val p next)
  | .movaps dst src =>
    src.interp s p (checkAlign := true)
      (fun val s => s.setAvxLegacy dst val p (checkAlign := true) next)
  -- TODO: MXCSR
  | .subps dst src =>
    src.interp s p (checkAlign := true) (fun a s =>
    dst.interp s p (fun b s =>
      s.setAvxLegacy dst (BitVec.packedBinOp 32 (sseBinOp (· - ·)) b a) p next))
  | .addps dst src =>
    src.interp s p (checkAlign := true) (fun a s =>
    dst.interp s p (fun b s =>
      s.setAvxLegacy dst (BitVec.packedBinOp 32 (sseBinOp (· + ·)) b a) p next))
  -- Legacy SSE memory operands must be 16-byte aligned, except for `movdqu`.
  | .movdqu dst src => src.interp s p (fun val s => s.setAvxLegacy dst val p next)
  | .movdqa dst src =>
    src.interp s p (checkAlign := true)
      (fun val s => s.setAvxLegacy dst val p (checkAlign := true) next)
  | .paddd dst src =>
    src.interp s p (checkAlign := true) (fun a s =>
    dst.interp s p (fun b s =>
      s.setAvxLegacy dst (BitVec.packedBinOp 32 (· + ·) b a) p next))
  | .pshufb dst src =>
    src.interp s p (checkAlign := true) (fun m s =>
    dst.interp s p (fun a s =>
      s.setAvxLegacy dst (a.shuffleBytes m) p next))
  | .pshufd dst src imm =>
    src.interp s p (checkAlign := true) (fun a s =>
      s.setAvxLegacy dst (a.shuffleDwords ((imm.interp! p).toBitVec.take 8)) p next)
  | .palignr dst src imm =>
    src.interp s p (checkAlign := true) (fun lo s =>
    dst.interp s p (fun hi s =>
      s.setAvxLegacy dst (hi.alignBytes lo ((imm.interp! p).toBitVec.take 8)) p next))
  | .pblendw dst src imm =>
    src.interp s p (checkAlign := true) (fun b s =>
    dst.interp s p (fun a s =>
      s.setAvxLegacy dst (a.blendWords b ((imm.interp! p).toBitVec.take 8)) p next))
  | .vmovdqu dst src => src.interp s p (fun val s => s.setAvx dst val p next)
  | .vmovIn _ dst src => src.interp s p (fun v s => next (s.setAvxReg dst (v.zeroExtend _)))
  | .vmovOut n dst src => s.set dst ((s.zmms.get src).take n.bits) p next
  | .vmovq dst src => next (s.setAvxReg dst (((s.zmms.get src).take 64).zeroExtend _))
  | .vzeroupper => next { s with zmms := s.zmms.zeroUpper }
  -- The SHA instructions read and write the low 128 bits only.
  | .sha256rnds2 dst src =>
    src.interp s p (checkAlign := true) (fun abef s =>
    dst.interp s p (fun cdgh s =>
      let wk := s.zmms.get (AvxReg.xmm .mm0)
      let r := Sha256.rounds2 (cdgh.setWidth 128) (abef.setWidth 128) wk
      s.setAvxLegacy dst (r.setWidth _) p next))
  | .sha256msg1 dst src =>
    src.interp s p (checkAlign := true) (fun w4 s =>
    dst.interp s p (fun w0123 s =>
      s.setAvxLegacy dst ((Sha256.msg1 (w0123.setWidth 128) (w4.setWidth 128)).setWidth _) p next))
  | .sha256msg2 dst src =>
    src.interp s p (checkAlign := true) (fun w s =>
    dst.interp s p (fun sums s =>
      s.setAvxLegacy dst ((Sha256.msg2 (sums.setWidth 128) (w.setWidth 128)).setWidth _) p next))
  -- VEX and EVEX forms clear the destination's bits above the operation width.
  | .vmovdqu32 dst src => src.interp s p (fun val s => s.setAvx dst val p next)
  | .vmovdqa32 dst src =>
    src.interp s p (checkAlign := true)
      (fun val s => s.setAvx dst val p (checkAlign := true) next)
  | .vpaddd dst src1 src2 =>
    src2.interp s p (fun b s =>
    src1.interp s p (fun a s =>
      s.setAvx dst (BitVec.packedBinOp 32 (· + ·) a b) p next))
  | .vprord dst src imm =>
    src.interp s p (fun a s =>
      let count := ((imm.interp! p).toBitVec.take 8).toNat % 32
      s.setAvx dst (a.mapLanes 32 (·.rotateRight count)) p next)
  | .vpsrld dst src imm =>
    src.interp s p (fun a s =>
      let count := ((imm.interp! p).toBitVec.take 8).toNat
      s.setAvx dst (a.mapLanes 32 (fun x => if count < 32 then x >>> count else 0#32)) p next)
  | .vpternlogd dst src2 src3 imm =>
    src3.interp s p (fun c s =>
    src2.interp s p (fun b s =>
    dst.interp s p (fun a s =>
      s.setAvx dst (BitVec.ternaryLogic a b c ((imm.interp! p).toBitVec.take 8)) p next)))
  | .vaddsd dst src1 src2 =>
    src2.interp64 s p (fun b s =>
      let a := (s.zmms.get src1).take 64
      next (s.setAvxReg dst ((s.zmms.get src1).replaceLow (sseBinOp64 (· + ·) a b))))
  | .vsubsd dst src1 src2 =>
    src2.interp64 s p (fun b s =>
      let a := (s.zmms.get src1).take 64
      next (s.setAvxReg dst ((s.zmms.get src1).replaceLow (sseBinOp64 (· - ·) a b))))
  | .vmulsd dst src1 src2 =>
    src2.interp64 s p (fun b s =>
      let a := (s.zmms.get src1).take 64
      next (s.setAvxReg dst ((s.zmms.get src1).replaceLow (sseBinOp64 (· * ·) a b))))
  | .vdivsd dst src1 src2 =>
    src2.interp64 s p (fun b s =>
      let a := (s.zmms.get src1).take 64
      next (s.setAvxReg dst ((s.zmms.get src1).replaceLow (sseBinOp64 (· / ·) a b))))
  | .vsqrtsd dst src1 src2 =>
    src2.interp64 s p (fun b s =>
      next (s.setAvxReg dst ((s.zmms.get src1).replaceLow (sseSqrt64 b))))
  | .vfmadd231sd dst src1 src2 =>
    src2.interp64 s p (fun b s =>
      let a := (s.zmms.get src1).take 64
      let c := (s.zmms.get dst).take 64
      next (s.setAvxReg dst ((s.zmms.get dst).replaceLow (sseFma231_64 c a b))))
  | .vucomisd src1 src2 =>
    src2.interp64 s p (fun b s =>
      let a := (s.zmms.get src1).take 64
      next { s with status := sseUcomisdFlags a b })
  | .vcvtsi2sd _ dst src1 src2 =>
    src2.interp s p (fun v s =>
      next (s.setAvxReg dst ((s.zmms.get src1).replaceLow (sseCvtSi2Sd v))))
  | .vcvttsd2si n dst src =>
    src.interp64 s p (fun a s =>
      next (s.setReg dst (sseCvtTsd2Si n a)))
  | .vpand dst src1 src2 =>
    src2.interp s p (fun b s =>
      next (s.setAvxReg dst ((s.zmms.get src1) &&& b)))
  | .vpxor dst src1 src2 =>
    src2.interp s p (fun b s =>
      next (s.setAvxReg dst ((s.zmms.get src1) ^^^ b)))
  | .vpcmpeqd dst src1 src2 =>
    src2.interp s p (fun b s =>
      let a := s.zmms.get src1
      next (s.setAvxReg dst
        (BitVec.packedBinOp 32 (fun x y => if x == y then BitVec.allOnes 32 else 0#32) a b)))
  | .vpsrlq dst src imm =>
    let a := s.zmms.get src
    let count := ((imm.interp! p).toBitVec.take 8).toNat
    next (s.setAvxReg dst (a.mapLanes 64 (fun x => if count < 64 then x >>> count else 0#64)))
  | .vpsllq dst src imm =>
    let a := s.zmms.get src
    let count := ((imm.interp! p).toBitVec.take 8).toNat
    next (s.setAvxReg dst (a.mapLanes 64 (fun x => if count < 64 then x <<< count else 0#64)))
  | .vaddpd dst src1 src2 =>
    src2.interp s p (fun b s =>
      next (s.setAvxReg dst (BitVec.packedBinOp 64 (sseBinOp64 (· + ·)) (s.zmms.get src1) b)))
  | .vsubpd dst src1 src2 =>
    src2.interp s p (fun b s =>
      next (s.setAvxReg dst (BitVec.packedBinOp 64 (sseBinOp64 (· - ·)) (s.zmms.get src1) b)))
  | .vmulpd dst src1 src2 =>
    src2.interp s p (fun b s =>
      next (s.setAvxReg dst (BitVec.packedBinOp 64 (sseBinOp64 (· * ·)) (s.zmms.get src1) b)))
  | .vfmadd231pd dst src1 src2 =>
    src2.interp s p (fun b s =>
      let a := s.zmms.get src1
      let c := s.zmms.get dst
      next (s.setAvxReg dst (BitVec.packedTerOp 64 sseFma231_64 c a b)))
  | .vbroadcastsd dst src =>
    src.interp64 s p (fun a s =>
      next (s.setAvxReg dst (BitVec.ofLanes w.bits 64 (fun _ => a))))
  | .vunpcklpd dst src1 src2 =>
    src2.interp s p (fun b s =>
      let a := s.zmms.get src1
      next (s.setAvxReg dst
        (BitVec.packedBinOp 128
          (fun x y => ((y.extractLsb' 0 64) ++ (x.extractLsb' 0 64)).setWidth 128) a b)))
  | .vinsertf128 dst src1 src2 imm =>
    src2.interp s p (fun b s =>
      let a := s.zmms.get src1
      let bit := (imm.interp! p).toBitVec.getLsbD 0
      let res :=
        if bit then
          (((b.setWidth w.bits) <<< 128) ||| (a.extractLsb' 0 128).setWidth w.bits)
        else
          (((a.extractLsb' 128 (w.bits - 128)).setWidth w.bits <<< 128) ||| b.setWidth w.bits)
      next (s.setAvxReg dst res))
  | .vextractf128 dst src imm =>
    let a := s.zmms.get src
    let bit := (imm.interp! p).toBitVec.getLsbD 0
    let res : BitVec 128 := if bit then a.extractLsb' 128 128 else a.extractLsb' 0 128
    s.setAvx dst res p next
  | .vmovupd dst src => src.interp s p (fun val s => s.setAvx dst val p next)
  | .vpandq dst src1 src2 =>
    src2.interp s p (fun b s =>
      next (s.setAvxReg dst ((s.zmms.get src1) &&& b)))
  | .vpxorq dst src1 src2 =>
    src2.interp s p (fun b s =>
      next (s.setAvxReg dst ((s.zmms.get src1) ^^^ b)))
  | .vinsertf64x4 dst src1 src2 imm =>
    src2.interp s p (fun b s =>
      let a := s.zmms.get src1
      let bit := (imm.interp! p).toBitVec.getLsbD 0
      let res :=
        if bit then
          (((b.setWidth w.bits) <<< 256) ||| (a.extractLsb' 0 256).setWidth w.bits)
        else
          (((a.extractLsb' 256 (w.bits - 256)).setWidth w.bits <<< 256) ||| b.setWidth w.bits)
      next (s.setAvxReg dst res))
  | .vextractf64x4 dst src imm =>
    let a := s.zmms.get src
    let bit := (imm.interp! p).toBitVec.getLsbD 0
    let res : BitVec 256 := if bit then a.extractLsb' 256 256 else a.extractLsb' 0 256
    s.setAvx dst res p next

@[kstep]
def Instr.interp [Labels]
  (i : Instr) (s : MachineData) (p : Std.Rco Int64)
  (next : MachineData → Effects) (jmp : Int64 → MachineData → Effects) : Effects :=
  require_exec_access p (fun _unit =>
    match i with
      | .regular addr_sz op_sz op =>
          Operation.interp (w := op_sz) (address_size := .mk addr_sz) op p s next jmp
      | .avx addr_sz op_sz op =>
          AvxOperation.interp (w := op_sz) (address_size := .mk addr_sz) op p s next
  )

@[kstep] def Directive.interp [Labels]
  (d : Directive) (s : MachineData) (p : Std.Rco Int64)
  (next : MachineData → Effects) (jmp : Int64 → MachineData → Effects) : Effects :=
  match d with
  | .label _ => next s
  | .instr i => i.interp s p next jmp
  | .byteArray bs =>
    if bs.isEmpty then next s
    else .unimplemented s!"Unimplemented: execution reached data block at {p.1}"
  | .word 0 _ => next s
  | .word _ _ => .unimplemented s!"Unimplemented: execution reached data word at {p.1}"

def Directives.interp [Labels]
  (ds : List (Kraken.Sized Directive)) (s : MachineData) (pc : Int64)
  (ret : Int64 → MachineData → Effects) : Effects :=
  match ds with
  | [] => ret pc s
  | {directive, size := sz} :: ds =>
    directive.interp s (.mk pc (pc+.ofNat sz)) (jmp:=ret) (next := (fun s =>
    interp ds s (pc+.ofNat sz) ret))

open Kraken (Layout WellFormedLayout)

theorem inert_of_size_zero {prog : Program} [layout : Layout prog] [Labels] {i : Nat} {d : Directive}
    (hd : prog[i]? = some d) (hz : layout.size i = 0) (s : MachineData) (p : Std.Rco Int64)
    (next : MachineData → Effects) (jmp : Int64 → MachineData → Effects) :
    d.interp s p next jmp = next s := by
  unfold Kraken.Layout.size at hz
  rw [hd] at hz
  cases d with
  | instr _ => exact absurd hz (Nat.ne_of_gt (layout.instrSize_pos i))
  | label _ => rfl
  | byteArray bs => simp [Directive.interp, ByteArray.isEmpty, show bs.size = 0 from hz]
  | word bytes _ => simp [Directive.interp, show bytes = 0 from hz]

@[instance_reducible]
def Executable.labels (e : Executable) : Labels :=
  { label? l := e.withAddresses.findSome?
      (fun {directive, addr, ..} => if directive = .label l then .some addr else .none) }

def Executable.directivesFromLabel (e : Executable) (l : Label) : List (Kraken.Sized Directive) :=
  e.program.dropWhile (·.directive != .label l)

def Executable.step (e : Executable) (s : MachineState) (ret : MachineState → Effects) : Effects :=
  let := Executable.labels e
  Directives.interp (e.directivesAtAddress s.pc) s.data s.pc (fun pc s => ret ⟨s, pc⟩)

-- -- Concrete evaluators for expedient testing

partial def Executable.eval (e : Executable) (s : MachineState) (until_ : MachineState → Bool) : Except String (MachineState) :=
  if until_ s then .ok s else handleEffects (Executable.step e s .done)
where
  handleEffects es :=
    match es with
    | .done s => eval e s until_
    | .unimplemented msg => .error msg
    | .gp_unaligned addr w => .error s!"#GP: Memory op at {repr addr} did not have mandatory alignment of {w}"
    | .divide_error => .error "#DE: Divide error"
    | .require_read_access _ ok => handleEffects (ok ())
    | .require_write_access _ ok => handleEffects (ok ())
    | .require_exec_access _ ok => handleEffects (ok ())
    | .nonmem_load _ addr _ _ => .error s!"Load at unmapped address {repr addr}"
    | .nonmem_store _ addr _ _ => .error s!"Store at unmapped address {repr addr}"
    | @Effects.undefined _ t cont => handleEffects (cont (t.from_hash (hash s.1.regs)))

def Instr.fakeSize (hashOfProgram : UInt64) (i : Instr) : Nat :=
  match i with
  | .regular _ _ (.nop sz) => max 1 sz
  | i => 1 + (hash (hashOfProgram, i) % 15).toNat

def Directive.fakeSize (hashOfProgram : UInt64) (d : Directive) : Nat :=
  match d with
  | .label _ => 0
  | .byteArray arr => arr.size
  | .instr instr => instr.fakeSize hashOfProgram
  | .word bytes _ => bytes


def Program.fakeLayout (prog : Program) : Executable :=
  let h := hash prog;
  let layout : Layout prog := {
    start := h.toInt64<<<16
    instrSize i := match prog[i]? with
      | some (.instr instr) => instr.fakeSize h
      | _ => 1
    instrSize_pos i := by
      split
      · unfold Instr.fakeSize; split <;> omega
      · omega
  }
  layout.apply prog

abbrev eval (prog : Program) [layout : Layout prog] := Executable.eval prog.toExecutable

/-- info: Except.ok 42 -/
#guard_msgs in
#eval
  let exe := Program.fakeLayout [
    .label "main",
    .instr (.regular .W64 .W64 (.lea (.low .rax .W64) (.mk .none .none (.int64 41)))),
    .instr (.regular .W64 .W64 (.inc (.reg (.low .rax .W64)))),
    .instr (.regular .W64 .W64 .ret) ]
  let := exe.labels
  let start := label! "main"
  let data : MachineData := { dmem := Mem.storeInt {} 0x100 8 0x1337, regs := {rsp := 0x100} }
  (Executable.eval exe {data, pc := start} (fun st => st.pc = 0x1337)).bind (fun s => .ok s.1.regs.rax)
