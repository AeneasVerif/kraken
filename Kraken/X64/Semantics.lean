module

import Kraken.Attribute
public import Kraken.Effects
meta import Kraken.Effects
public import Kraken.Layout
public import Kraken.Mem
meta import Kraken.Mem
public import Kraken.BitVec
meta import Kraken.BitVec
public import Kraken.X64.Sha256
public import Kraken.X64.Syntax
meta import Kraken.X64.Syntax
public import Kraken.X64.SIMD
meta import Lean.Elab.Deriving.ToExpr

namespace Kraken.X64

@[expose] public section

-- injective coercions only
attribute [-instance] BitVec.instNatCast
attribute [-instance] BitVec.instIntCast
instance : Coe Bool Nat where coe := Bool.toNat

attribute [kstep]
  BitVec.extractLsb'
  BitVec.ofInt_add
  BitVec.ofInt_toInt
  BitVec.signed
  BitVec.truncate
def _root_.BitVec.replaceLow {w n} (old : BitVec w) (new : BitVec n) : BitVec w :=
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
  deriving Repr, BEq, DecidableEq, Hashable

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
  deriving Repr, BEq, DecidableEq, Hashable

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
  deriving Repr, BEq, DecidableEq, Hashable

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
def _root_.BitVec.toAddressSize [address_size: AddressSize] (w: BitVec 64): BitVec address_size.address_size.bits :=
  w.take address_size.address_size.bits

def _root_.BitVec.packedTerOp {w : Nat} (c : Nat)
    (op : BitVec c → BitVec c → BitVec c → BitVec c) (a b d : BitVec w) : BitVec w :=
  if _ : c = 0 ∨ w < c then
    a
  else
    let res_low := op (a.take c) (b.take c) (d.take c)
    let res_high := BitVec.packedTerOp c op (a.drop c) (b.drop c) (d.drop c)
    (BitVec.append res_high res_low).setWidth _
termination_by w
decreasing_by omega

def _root_.BitVec.toFloat32 (v : BitVec 32) : Float32 :=
  Float32.ofBits (UInt32.ofBitVec v)

def _root_.Float32.toBitVec (f : Float32) : BitVec 32 :=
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

def _root_.BitVec.toFloat64 (v : BitVec 64) : Float :=
  Float.ofBits (UInt64.ofBitVec v)

def _root_.Float.toBitVec (f : Float) : BitVec 64 :=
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

/-- FMA3 scalar/packed binary64 fused multiply-add (`vfmadd231{sd,pd} dst, src1, src2`:
`src1 * src2 + dst`), with Intel SDM Vol. 1 §14.5.2 NaN precedence (`src1 > src2 > dst`,
and a `dst` NaN overriding `0 * ∞`). -/
def sseFma231_64 (dst src1 src2 : BitVec 64) : BitVec 64 :=
  if src1.toFloat64.isNaN then src1 ||| 0x0008000000000000#64
  else if src2.toFloat64.isNaN then src2 ||| 0x0008000000000000#64
  else if dst.toFloat64.isNaN then dst ||| 0x0008000000000000#64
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

/-- `vcvtps2pd` single-lane IEEE-754 `binary32 → binary64` conversion: exact for all non-NaNs
(normals, subnormals, `±0.0`, `±∞`); on NaN preserves sign, sets quiet bit 51, and places the
22-bit payload in bits `50..29` (Intel SDM Vol. 1 §4.8.3.4). -/
def sseCvtPs2PdLane (a : BitVec 32) : BitVec 64 :=
  match Float.Model.UnpackedFloat.unpack .binary32 a with
  | .notANumber =>
    let sign : BitVec 64 := (a.extractLsb' 31 1).setWidth 64 <<< 63
    let payload : BitVec 64 := (a.extractLsb' 0 22).setWidth 64 <<< 29
    sign ||| 0x7ff8000000000000#64 ||| payload
  | .finite s m e _ =>
    Float.Model.UnpackedFloat.pack .binary64
      (Float.Model.UnpackedFloat.round .binary64 s m e)
  | u => Float.Model.UnpackedFloat.pack .binary64 u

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
  deriving Repr, BEq, DecidableEq, Hashable

/-- `vucomisd` RFLAGS result (`cf, pf, af, zf, sf, of`). -/
def sseUcomisdFlags (a b : BitVec 64) : StatusFlags :=
  match Float.Model.UnpackedFloat.compare
      (Float.Model.UnpackedFloat.unpack .binary64 a)
      (Float.Model.UnpackedFloat.unpack .binary64 b) with
  | none     => ⟨true,  true,  false, true,  false, false⟩
  | some .lt => ⟨true,  false, false, false, false, false⟩
  | some .eq => ⟨false, false, false, true,  false, false⟩
  | some .gt => ⟨false, false, false, false, false, false⟩

structure MachineData where -- does not include code or program position
  regs : Reg64s := {}
  zmms : RegZmms := {}
  status : StatusFlags := .mk false false false false false false
  df : Bool := false  -- Direction flag (RFLAGS bit 10)
  dmem : DataMem := ∅
  deriving Repr, BEq, DecidableEq

open Kraken (NondetSupportingType require_access)

instance : NondetSupportingType StatusFlags where
  from_hash h := let h := h.toBitVec; (.mk h[0] h[1] h[2] h[3] h[4] h[5])

abbrev MachineState := Kraken.MachineState MachineData

abbrev Effects := Kraken.Effects MachineData
export Kraken.Effects (unimplemented nonmem_load nonmem_store undefined require_read_access require_write_access require_exec_access)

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
def MachineData.loadBytes
  (s : MachineData) (addr : BitVec 64) (bytes : Nat)
  (ret : List UInt8 → MachineData → Effects) : Effects :=
  Kraken.Effects.loadBytes s.dmem addr bytes (fun bs dmem => ret bs { s with dmem })

def MachineData.load
  (s : MachineData) (addr : BitVec 64) (w : Width)
  (ret : w.type → MachineData → Effects) : Effects :=
  s.loadBytes addr w.bytes (fun bs s => ret (.ofBytes _ bs) s)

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
    s.loadBytes addr w.bytes (fun bs s => ret (.ofBytes _ bs) s)

def MachineData.storeBytes
  (s : MachineData) (addr : BitVec 64) (bs : List UInt8)
  (ret : MachineData → Effects) : Effects :=
  Kraken.Effects.storeBytes s.dmem addr bs (fun dmem => ret { s with dmem })

def MachineData.store (s : MachineData) (addr : BitVec 64) {w : Width} (v : w.type) (ret : MachineData → Effects) : Effects :=
  s.storeBytes addr (v.toBytes w.bytes) ret

def MachineData.rmw (s : MachineData) (addr : BitVec 64) (w : Width) (op : w.type → Option w.type)
    (ret : w.type → MachineData → Effects) : Effects :=
  Kraken.Effects.rmw s.dmem addr w.bits w.bytes op (fun v dmem => ret v { s with dmem })

def MachineData.storeAvx (s : MachineData) (addr : BitVec 64) {w : AvxWidth} (v : w.type) (ret : MachineData → Effects) (checkAlign : Bool := false) : Effects :=
  if checkAlign && !(isAligned w.bytes addr) then
    .gp_unaligned addr w.bytes
  else
    s.storeBytes addr (v.toBytes w.bytes) ret

open Kraken (Labels label!)
@[kstep] def ConstExpr.interp! [Labels] : ConstExpr → Std.Rco _root_.Int64 → _root_.Int64
  | .label l, _ => label! l
  | .int64 i, _ => i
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

@[kstep] def AvxShiftCount.interp [Labels] [AddressSize]
  (c : AvxShiftCount) (s : MachineData) (p : Std.Rco Int64)
  (ret : Nat → MachineData → Effects) (checkAlign : Bool := false) :=
  match c with
  | .regOrMem rm => rm.interp s p (fun v s => ret (v.take 64).toNat s) checkAlign -- "128 bits are loaded but the upper 64 bits are ignored"
  | .imm8 v => ret ((v.interp! p).toBitVec.take 8).toNat s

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

@[kstep] def StatusFlags.from_result {w} (result : BitVec w) (f : from_result.Remaining) : StatusFlags :=
  { pf := (result.take 8).cpop % 2 == BitVec.zero _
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

@[kstep] def MachineData.bitTest {w} [Labels] [address_size : AddressSize]
    (s : MachineData) (dst : RegOrMem w) (src : Operand w) (p : Std.Rco Int64)
    (update : Option (w.type → w.type → w.type)) (next : MachineData → Effects) : Effects :=
  src.interp s p (fun b s =>
  let bitIdx := b.toNat % w.bits
  (fun (finish : Bool → MachineData → Effects) =>
    match dst with
    | .reg r =>
      let val := s.regs.get r
      let cf := val.getLsbD bitIdx
      match update with
      | none => finish cf s
      | some f =>
        let v := f val (BitVec.ofNat w.bits 1 <<< bitIdx)
        finish cf (s.setReg r v)
    | .mem a =>
      let effAddr := match src with
        | .regOrMem (.reg _) =>
          let wordOff := b.toInt / w.bits * w.bytes
          (a.interp s.regs p + BitVec.ofInt address_size.address_size.bits wordOff).zeroExtend 64
        | _ => (a.interp s.regs p).zeroExtend 64
      s.load effAddr w (fun val s =>
        let cf := val.getLsbD bitIdx
        match update with
        | none => finish cf s
        | some f => s.store effAddr (f val (BitVec.ofNat w.bits 1 <<< bitIdx)) (finish cf)))
    (fun cf s => undefined (fun (status : StatusFlags) =>
      next { s with status := { status with cf, zf := s.status.zf } })))

@[kstep] def Operation.interp [Labels] [address_size : AddressSize]
  {w} (i : Operation w) (p : Std.Rco Int64) (s : MachineData)
  (next : MachineData → Effects) (jmp : Int64 → MachineData → Effects) : Effects :=
  (fun
      (incDec : (w.type → w.type → w.type) → (Int → Int → Int) → Dst w → Effects)
      (bitBin : (w.type → w.type → w.type) → Dst w → Operand w → Effects)
      (shd : (w.type → w.type → Nat → w.type) → (w.type → Nat → Bool) →
        Dst w → Reg w → ShiftCountExpr → Effects)
      (rot : (w.type → Nat → w.type) → (w.type → Bool) → Dst w → ShiftCountExpr → Effects)
      (rotc : (BitVec (1 + w.bits) → Nat → BitVec (1 + w.bits)) →
        Dst w → ShiftCountExpr → Effects)
      (cntZfCf : (w.type → w.type) → Reg w → RegOrMem w → Effects)
      (bmi2Sh : (w.type → Nat → w.type) → Reg w → RegOrMem w → Reg w → Effects) =>
    match (generalizing := false) (motive := Operation w → Effects) i with
    -- 1. Data Movement, Stack & String Operations
    | .mov dst src => src.interp s p fun val s => s.set dst val p next
    | .movbe dst src =>
      match dst, src with
      | .reg dst, .mem src =>
        s.loadBytes ((src.interp s.regs p).zeroExtend _) w.bytes (fun bs s =>
          next (s.setReg dst (.ofBytes _ bs.reverse)))
      | .mem dst, .reg src =>
        s.storeBytes ((dst.interp s.regs p).zeroExtend _) ((s.regs.get src).toBytes w.bytes).reverse next
      | .reg _, .reg _ | .mem _, .mem _ =>
        unimplemented "movbe requires one register and one memory operand"
    | .movsx dst src => src.interp s p fun val s => s.set dst (val.signExtend _) p next
    | .movzx dst src => src.interp s p fun val s => s.set dst (val.zeroExtend _) p next
    | .cbw =>
      let a := (s.regs.get64 .rax).take (w.bits / 2)
      next (s.setReg (.low .rax w) (a.signExtend _))
    | .cwd =>
      let a := s.regs.get (.low .rax w)
      next (s.setReg (.low .rdx w) (BitVec.fill w.bits a.msb))
    | .push src =>
      src.interp s p fun v s =>
        let rsp := s.regs.get64 .rsp - w.bytesv
        { s with regs := s.regs.set64 .rsp rsp }.store rsp v next
    | .pop dst =>
      let rsp := s.regs.get64 .rsp
      s.load rsp w fun val s =>
        { s with regs := s.regs.set64 .rsp (rsp + w.bytesv) }.set dst val p next
    | .setcc cc dst => s.set dst (cc.interp s.status) p next
    | .cmovcc cc dst src =>
      src.interp s p fun src s =>
        next (s.setReg dst (if cc.interp s.status then src else s.regs.get dst))
    -- The pointers move up when the direction flag is clear and down when it is set.
    | .movs rep =>
      let delta : Int := if s.df then -w.bytes else w.bytes
      let step s next :=
        s.load (s.stringPtr .rsi) w fun v s =>
        s.store (s.stringPtr .rdi) v fun s =>
        next ((s.stepString .rsi delta).stepString .rdi delta)
      if rep then MachineData.repString step [.rsi, .rdi] s next else step s next
    | .stos rep =>
      let delta : Int := if s.df then -w.bytes else w.bytes
      let step s next :=
        s.store (s.stringPtr .rdi) (s.regs.get (.low .rax w)) fun s =>
        next (s.stepString .rdi delta)
      if rep then MachineData.repString step [.rdi] s next else step s next
    -- 2. Integer Arithmetic
    | .lea dst src => next (s.setReg dst ((src.interp s.regs p).zeroExtend _))
    | .add dst src =>
      src.interp s p fun a s =>
      dst.interp s p fun b s =>
        let v := a + b
        let status := .from_result v {
          cf := v.unsigned != a.unsigned + b.unsigned
          af := (v.take 4).unsigned != (a.take 4).unsigned + (b.take 4).unsigned
          of := v.signed != a.signed + b.signed }
        { s with status }.set dst v p next
    | .adc dst src =>
      src.interp s p fun a s =>
      dst.interp s p fun b s =>
        let c := s.status.cf
        let v := a + b + c
        let status := .from_result v {
          cf := v.unsigned != a.unsigned + b.unsigned + c
          af := (v.take 4).unsigned != (a.take 4).unsigned + (b.take 4).unsigned + c
          of := v.signed != a.signed + b.signed + c }
        { s with status }.set dst v p next
    | .adcx dst src =>
      src.interp s p fun a s =>
      dst.interp s p fun b s =>
        let v := a + b + s.status.cf
        let cf := v.unsigned != a.unsigned + b.unsigned + s.status.cf
        next { s with regs := s.regs.set dst v, status := { s.status with cf } }
    | .adox dst src =>
      src.interp s p fun a s =>
      dst.interp s p fun b s =>
        let v := a + b + s.status.of
        let of := v.unsigned != a.unsigned + b.unsigned + s.status.of
        next { s with regs := s.regs.set dst v, status := { s.status with of } }
    | .inc dst => incDec (· + ·) (· + ·) dst
    | .dec dst => incDec (· - ·) (· - ·) dst
    | .neg dst =>
      dst.interp s p fun b s =>
        let v := -b
        let status := .from_result v
          { cf := b != 0, af := b.take 4 != 0, of := v.signed != -b.signed }
        { s with status }.set dst v p next
    | .sub dst src =>
      src.interp s p fun a s =>
      dst.interp s p fun b s =>
        let v := b - a
        let status := .from_result v {
          cf := v.unsigned != b.unsigned - a.unsigned
          af := (v.take 4).unsigned != (b.take 4).unsigned - (a.take 4).unsigned
          of := v.signed != b.signed - a.signed }
        { s with status }.set dst v p next
    | .sbb dst src =>
      src.interp s p fun a s =>
      dst.interp s p fun b s =>
        let c := s.status.cf
        let v := b - a - c
        let status := .from_result v {
          cf := v.unsigned != b.unsigned - a.unsigned - c
          af := (v.take 4).unsigned != (b.take 4).unsigned - (a.take 4).unsigned - c
          of := v.signed != b.signed - a.signed - c }
        { s with status }.set dst v p next
    | .cmp a b =>
      a.interp s p fun a s =>
      b.interp s p fun b s =>
        let v := a - b
        let status := .from_result v {
          cf := v.unsigned != a.unsigned - b.unsigned
          af := (v.take 4).unsigned != (a.take 4).unsigned - (b.take 4).unsigned
          of := v.signed != a.signed - b.signed }
        next { s with status }
    | .mul src =>
      let a := s.regs.get (Reg.low .rax w)
      src.interp s p fun b s =>
        let v := a * b
        let vn := a.unsigned * b.unsigned
        let s := if w == .W8 then s.setReg (.low .rax .W16) (.ofInt _ vn)
                 else (s.setReg (.low .rax w) v).setReg (.low .rdx w) (.ofInt _ (vn >>> w.bits))
        undefined fun sf => undefined fun zf => undefined fun af => undefined fun pf =>
        next { s with
          status := { cf := v.unsigned != vn, pf, af, zf, sf, of := v.unsigned != vn } }
    | .mulx r_hi r_lo src1 =>
      src1.interp s p fun a s =>
        let v := a.unsigned * (s.regs.get (.low .rdx w)).unsigned
        next ((s.setReg r_lo (.ofInt _ v)).setReg r_hi (.ofInt _ (v >>> w.bits)))
    | .imul1 src =>
      let a := s.regs.get (Reg.low .rax w)
      src.interp s p fun b s =>
        let v := a.toInt * b.toInt
        let s := if w == .W8 then s.setReg (.low .rax .W16) (BitVec.ofInt 16 v) else
          let result := BitVec.ofInt (w.bits * 2) v
          (s.setReg (.low .rax w) (result.take w.bits)).setReg
            (.low .rdx w) ((result.drop w.bits).setWidth _)
        undefined fun sf => undefined fun zf => undefined fun af => undefined fun pf =>
        let cf := v != (BitVec.ofInt w.bits v).toInt
        next { s with status := { cf, pf, af, zf, sf, of := cf } }
    | .imul dst src1 src2 =>
      src1.interp s p fun a s =>
      src2.interp s p fun b s =>
        let v := a * b
        s.set (Option.casesOn (motive := fun _ => RegOrMem w) dst src1 fun d => d) v p fun s =>
          let cf := v.signed != a.signed * b.signed
          undefined fun sf => undefined fun zf => undefined fun af => undefined fun pf =>
          next { s with status := { cf, pf, af, zf, sf, of := cf } }
    | .div src =>
      src.interp s p fun b s =>
        let n := match (generalizing := false) w with
          | .W8 => (s.regs.get (.low .rax .W16)).toNat
          | .W16 | .W32 | .W64 =>
            (s.regs.get (.low .rdx w)).toNat * 2 ^ w.bits + (s.regs.get (.low .rax w)).toNat
        let (q, r) := (n / b.toNat, n % b.toNat)
        if b == 0 || (BitVec.ofNat w.bits q).toNat != q then .divide_error else
        let s := match (generalizing := false) w with
          | .W8 => s.setReg (.low .rax .W16) (BitVec.ofNat 8 r ++ BitVec.ofNat 8 q)
          | .W16 | .W32 | .W64 =>
            (s.setReg (.low .rax w) (.ofNat _ q)).setReg (.low .rdx w) (.ofNat _ r)
        undefined fun (status : StatusFlags) => next { s with status }
    | .idiv src =>
      src.interp s p fun b s =>
        let n := match (generalizing := false) w with
          | .W8 => (s.regs.get (.low .rax .W16)).toInt
          | .W16 | .W32 | .W64 =>
            (s.regs.get (.low .rdx w)).toInt * 2 ^ w.bits + (s.regs.get (.low .rax w)).toNat
        let (q, r) := (n.tdiv b.toInt, n.tmod b.toInt)
        if b == 0 || (BitVec.ofInt w.bits q).toInt != q then .divide_error else
        let s := match (generalizing := false) w with
          | .W8 => s.setReg (.low .rax .W16) (BitVec.ofInt 8 r ++ BitVec.ofInt 8 q)
          | .W16 | .W32 | .W64 =>
            (s.setReg (.low .rax w) (.ofInt _ q)).setReg (.low .rdx w) (.ofInt _ r)
        undefined fun (status : StatusFlags) => next { s with status }
    -- 3. Bitwise, Shifts, Rotates & Bit Manipulation
    | .test a b =>
      a.interp s p fun a s =>
      b.interp s p fun b s =>
        undefined fun af =>
        next { s with status := .from_result (a &&& b) { cf := false, af, of := false } }
    | .and dst src => bitBin (· &&& ·) dst src
    | .not dst => dst.interp s p fun a s => s.set dst (~~~a) p next
    | .or dst src => bitBin (· ||| ·) dst src
    | .xor dst src => bitBin (· ^^^ ·) dst src
    | .shl dst count =>
      dst.interp s p fun a s =>
        let count := count.interpMasked s p w
        if count == 0 then s.set dst a p next else
        let v := a <<< count
        undefined fun af =>
        (fun setcf =>
          if count < w.bits then setcf (a <<< (count - 1)).msb else undefined setcf) fun cf =>
        (fun setof => if count == 1 then setof (v.msb != a.msb) else undefined setof) fun of =>
        { s with status := .from_result v { s.status with cf, af, of } }.set dst v p next
    | .shr dst count =>
      dst.interp s p fun a s =>
        let count := count.interpMasked s p w
        if count == 0 then s.set dst a p next else
        let v := a.ushiftRight count
        undefined fun af =>
        (fun setcf =>
          if count < w.bits then setcf (a.getLsbD (count - 1)) else undefined setcf) fun cf =>
        (fun setof => if count == 1 then setof a.msb else undefined setof) fun of =>
        { s with status := .from_result v { s.status with cf, af, of } }.set dst v p next
    | .sar dst count =>
      dst.interp s p fun a s =>
        let count := count.interpMasked s p w
        if count == 0 then s.set dst a p next else
        let v := a.sshiftRight count
        let cf := (a.sshiftRight (count - 1)).getLsbD 0
        undefined fun af =>
        (fun setof => if count == 1 then setof false else undefined setof) fun of =>
        { s with status := .from_result v { s.status with cf, af, of } }.set dst v p next
    | .shld dst src count =>
      shd (fun a b c => (((a.append b) <<< c).drop w.bits).setWidth _)
        (fun a c => (a <<< (c - 1)).msb) dst src count
    | .shrd dst src count =>
      shd (fun a b c => (((b.append a) >>> c).take w.bits).setWidth _)
        (fun a c => a.getLsbD (c - 1)) dst src count
    | .rol dst count => rot BitVec.rotateLeft (·.getLsbD 0) dst count
    | .ror dst count => rot BitVec.rotateRight BitVec.msb dst count
    | .rcl dst count => rotc BitVec.rotateLeft dst count
    | .rcr dst count => rotc BitVec.rotateRight dst count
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
      | .W8 | .W16 => undefined fun v => next (s.setReg dst v)
    | .tzcnt dst src => cntZfCf BitVec.ctz dst src
    | .lzcnt dst src => cntZfCf BitVec.clz dst src
    | .bsf dst src =>
      src.interp s p fun a s =>
        undefined fun (status : StatusFlags) =>
        let zf := a == 0
        let s := if zf then s else s.setReg dst a.ctz
        next { s with status := { status with zf } }
    | .bsr dst src =>
      src.interp s p fun a s =>
        undefined fun (status : StatusFlags) =>
        let zf := a == 0
        let s := if zf then s else s.setReg dst (BitVec.ofNat w.bits (w.bits - 1) - a.clz)
        next { s with status := { status with zf } }
    | .popcnt dst src =>
      src.interp s p fun a s =>
        let st : StatusFlags :=
          { cf := false, pf := false, af := false, zf := a == 0, sf := false, of := false }
        next { (s.setReg dst a.cpop) with status := st }
    | .bt a b => s.bitTest a b p none next
    | .bts dst src => s.bitTest dst src p (some (· ||| ·)) next
    | .btr dst src => s.bitTest dst src p (some (fun a m => a &&& ~~~m)) next
    | .btc dst src => s.bitTest dst src p (some (· ^^^ ·)) next
    | .xchg dst src =>
      match dst with
      | .reg r =>
        let a := s.regs.get r
        let b := s.regs.get src
        next ((s.setReg r b).setReg src a)
      -- with a memory operand `xchg` is atomic (it locks the bus without a `lock` prefix)
      | .mem m =>
        s.rmw ((m.interp s.regs p).zeroExtend _) w (fun _ => some (s.regs.get src))
          (fun old s => next (s.setReg src old))
    | .rorx dst src imm =>
      src.interp s p fun a s =>
        let mask := match (generalizing := false) w with
          | .W64 => 0x3f | .W8 | .W16 | .W32 => 0x1f
        let count := ((imm.interp! p).toBitVec.take 8).toNat &&& mask
        next (s.setReg dst (a.rotateRight count))
    | .shlx dst src cnt => bmi2Sh (· <<< ·) dst src cnt
    | .shrx dst src cnt => bmi2Sh BitVec.ushiftRight dst src cnt
    | .sarx dst src cnt => bmi2Sh BitVec.sshiftRight dst src cnt
    | .andn dst src1 src2 =>
      src2.interp s p fun b s =>
        let v := ~~~(s.regs.get src1) &&& b
        undefined fun (status : StatusFlags) =>
        next { (s.setReg dst v) with
          status := { status with cf := false, zf := v == 0, sf := v.msb, of := false } }
    | .bextr dst src ctrl =>
      src.interp s p fun a s =>
        let c := s.regs.get ctrl
        let start := (c.take 8).toNat
        let len := (c.extractLsb' 8 8).toNat
        let result := (a.extractLsb' start len).setWidth w.bits
        undefined fun (status : StatusFlags) =>
        next { (s.setReg dst result) with status := { status with cf := false, zf := result == 0, of := false } }
    | .blsi dst src =>
      src.interp s p fun a s =>
        -- blsi sets the first non-zero bit to 1, and leaves everything else to 0
        -- if a is  prefix10...0, then -a is `~~~a + 1`, namely:
        --         ~prefix01...1 + 1,
        -- a.k.a.  ~prefix100000, and &&&'ing the two yields 0...010...0 (the
        -- prefixes cancel out)
        let result := (-a) &&& a
        undefined fun (status : StatusFlags) =>
        next { (s.setReg dst result) with
          status := { status with cf := a != 0, zf := result == 0, sf := result.msb, of := false } }
    | .blsmsk dst src =>
      src.interp s p fun a s =>
        let result := (a - 1) ^^^ a
        --   prefix10...0 = a
        -- -            1
        -- = prefix01...1
        undefined fun (status : StatusFlags) =>
        next { (s.setReg dst result) with
          status := { status with cf := a == 0, zf := false, sf := result.msb, of := false } }
    | .blsr dst src =>
      src.interp s p fun a s =>
        let result := (a - 1) &&& a
        -- see above
        undefined fun (status : StatusFlags) =>
        next { (s.setReg dst result) with
          status := { status with cf := a == 0, zf := result == 0, sf := result.msb, of := false } }
    | .bzhi dst src idx =>
      src.interp s p fun a s =>
        let start := ((s.regs.get idx).take 8).toNat
        let result := if start < w.bits then a &&& ((1#w.bits <<< start) - 1) else a
        undefined fun (status : StatusFlags) =>
        next { (s.setReg dst result) with
          status := { status with cf := start >= w.bits, zf := result == 0, sf := result.msb, of := false } }
    | .pdep dst src mask =>
      mask.interp s p fun mask s =>
        let a := s.regs.get src
        -- accumulating over the two pieces of state in the SDM: result, and j
        let (result, _) := Fin.foldl w.bits (fun (result, j) i =>
          if mask.getLsbD i.val then
            -- if mask set to 1, we select the next (j-th) bit from a, then put in
            -- i-th position in the result
            (result ||| ((BitVec.ofBool (a.getLsbD j)).zeroExtend w.bits <<< i.val), j + 1)
          else (result, j)) (0#w.bits, 0)
        next (s.setReg dst result)
    | .pext dst src mask =>
      mask.interp s p fun mask s =>
        let a := s.regs.get src
        let (result, _) := Fin.foldl w.bits (fun (result, j) i =>
          if mask.getLsbD i.val then
            (result ||| ((BitVec.ofBool (a.getLsbD i.val)).zeroExtend w.bits <<< j), j + 1)
          else (result, j)) (0#w.bits, 0)
        next (s.setReg dst result)
    -- 4. Control Flow, Flag Control & Hints
    | .cld => next { s with df := false }
    | .std => next { s with df := true }
    | .jcc cc l => if cc.interp s.status then jmp (label! l) s else next s
    | .jrcxz l =>
      let c := Reg.low .rcx address_size.address_size
      if s.regs.get c == 0 then jmp (label! l) s else next s
    | .loop cond l =>
      let c := Reg.low .rcx address_size.address_size
      let count := s.regs.get c - 1
      let s := s.setReg c count
      let zfMatches := match cond with
        | none => true
        | some .e => s.status.zf
        | some .ne => !s.status.zf
      if count != 0 && zfMatches then jmp (label! l) s else next s
    | .jmp tgt => tgt.interp s p fun a s => jmp (.ofBitVec a) s
    | .call tgt =>
      tgt.interp s p fun a s =>
        let rsp := s.regs.get64 .rsp - Width.W64.bytesv
        { s with regs := s.regs.set64 .rsp rsp }.store rsp (w := .W64) p.upper.toBitVec
          (jmp (.ofBitVec a))
    | .ret =>
      let rsp := s.regs.get64 .rsp
      s.load rsp .W64 fun ra s =>
        jmp (.ofBitVec ra) { s with regs := s.regs.set64 .rsp (rsp + 8) }
    | .nop => next s
    | .prefetch _ _ => next s)
    (fun op iop dst =>
      dst.interp s p fun a s =>
        let v := op a 1
        let status := .from_result v {
          cf := s.status.cf
          af := (v.take 4).unsigned != iop (a.take 4).unsigned 1
          of := v.signed != iop a.signed 1 }
        { s with status }.set dst v p next)
    (fun op dst src =>
      dst.interp s p fun a s =>
      src.interp s p fun b s =>
        let v := op a b
        undefined fun af =>
        { s with status := .from_result v { cf := false, of := false, af } }.set dst v p next)
    (fun mkV mkCf dst src count =>
      dst.interp s p fun a s =>
      src.interp s p fun b s =>
        let count := count.interpMasked s p w
        if count == 0 then s.set dst a p next else
        let v := mkV a b count
        (fun setstatus => if count > w.bits then undefined setstatus else
          let cf := mkCf a count
          undefined fun af =>
          (fun setof => if count == 1 then setof (v.msb != a.msb) else undefined setof) fun of =>
          setstatus (.from_result v { cf, af, of })) fun status =>
        (fun setv => if count > w.bits then undefined setv else setv v) fun v =>
        { s with status }.set dst v p next)
    (fun rop cfProj dst count =>
      dst.interp s p fun a s =>
        let count := count.interpMasked s p w
        if count == 0 then s.set dst a p next else
        let v := rop a count
        let cf := cfProj v
        (fun setof => if count == 1 then setof (v.msb != a.msb) else undefined setof) fun of =>
        { s with status := { s.status with cf, of } }.set dst v p next)
    (fun rop dst count =>
      dst.interp s p fun a s =>
        let count := count.interpMasked s p w
        if count == 0 then s.set dst a p next else
        let t := rop (BitVec.ofBool s.status.cf ++ a) count
        let (cf, v) := (t.msb, t.take w.bits)
        (fun setof => if count == 1 then setof (v.msb != a.msb) else undefined setof) fun of =>
        { s with status := { s.status with cf, of } }.set dst v p next)
    (fun cop dst src =>
      src.interp s p fun a s =>
        let v := cop a
        let cf := a == 0
        let zf := v == 0
        undefined fun (status : StatusFlags) =>
        next { (s.setReg dst v) with status := { status with cf, zf } })
    (fun sop dst src cnt =>
      src.interp s p fun a s =>
        let mask := match (generalizing := false) w with | .W64 => 0x3f | .W8 | .W16 | .W32 => 0x1f
        let count := (s.regs.get cnt).toNat &&& mask
        next (s.setReg dst (sop a count)))

-- AVX Operations Interpreter
def AvxOperation.interp [Labels] [address_size : AddressSize]
  {w} (i : AvxOperation w) (p : Std.Rco Int64) (s : MachineData)
  (next : MachineData → Effects) : Effects :=
  (fun
      (movLegAl : AvxDst w → AvxRegOrMem w → Effects)
      (movVexAl : AvxDst w → AvxRegOrMem w → Effects)
      (sdBin : (Float → Float → Float) → AvxReg w → AvxReg w → AvxRegOrMem w → Effects)
      (pdBin : (Float → Float → Float) → AvxReg w → AvxReg w → AvxRegOrMem w → Effects)
      (insF : ∀ {hw : AvxWidth},
        Nat → AvxReg w → AvxReg w → AvxRegOrMem hw → ConstExpr → Effects) =>
    @AvxOperation.casesOn w (fun _ => Effects) i
      (movups := fun dst src => src.interp s p fun val s => s.setAvxLegacy dst val p next)
      (vmovups := fun dst src => src.interp s p fun val s => s.setAvx dst val p next)
      (movaps := movLegAl)
      (vmovaps := movVexAl)
      (vmovdqa := movVexAl)
      -- TODO: MXCSR
      (subps := fun dst src =>
        src.interp s p (checkAlign := true) fun a s =>
        dst.interp s p fun b s =>
          s.setAvxLegacy dst (BitVec.packedBinOp .W32 (sseBinOp (· - ·)) b a) p next)
      (addps := fun dst src =>
        src.interp s p (checkAlign := true) fun a s =>
        dst.interp s p fun b s =>
          s.setAvxLegacy dst (BitVec.packedBinOp .W32 (sseBinOp (· + ·)) b a) p next)
      -- Legacy SSE memory operands must be 16-byte aligned, except for `movdqu`.
      (movdqu := fun dst src => src.interp s p fun val s => s.setAvxLegacy dst val p next)
      (movdqa := movLegAl)
      (movToAvx := fun _ dst src =>
        src.interp s p fun v s => next (s.setAvxLegacyReg dst (v.zeroExtend _)))
      (movFromAvx := fun n dst src => s.set dst ((s.zmms.get src).take n.bits) p next)
      (padd := fun n dst src =>
        src.interp s p (checkAlign := true) fun a s =>
        dst.interp s p fun b s =>
          s.setAvxLegacy dst (BitVec.packedBinOp n.toLaneWidth (· + ·) b a) p next)
      (pcmpeq := fun n dst src =>
        src.interp s p (checkAlign := true) fun a s =>
        dst.interp s p fun b s =>
          s.setAvxLegacy dst
            (BitVec.packedBinOp n.toLaneWidth (fun x y => if x == y then BitVec.allOnes _ else 0) b a)
            p next)
      (pshufb := fun dst src =>
        src.interp s p (checkAlign := true) fun m s =>
        dst.interp s p fun a s => s.setAvxLegacy dst (a.shuffleBytes m) p next)
      (pand := fun dst src =>
        src.interp s p (checkAlign := true) fun a s =>
        dst.interp s p fun b s => s.setAvxLegacy dst (b &&& a) p next)
      (pandn := fun dst src =>
        src.interp s p (checkAlign := true) fun a s =>
        dst.interp s p fun b s => s.setAvxLegacy dst (~~~b &&& a) p next)
      (por := fun dst src =>
        src.interp s p (checkAlign := true) fun a s =>
        dst.interp s p fun b s => s.setAvxLegacy dst (b ||| a) p next)
      (pxor := fun dst src =>
        src.interp s p (checkAlign := true) fun a s =>
        dst.interp s p fun b s => s.setAvxLegacy dst (b ^^^ a) p next)
      (psll := fun n dst count =>
        count.interp s p (checkAlign := true) fun c s =>
        dst.interp s p fun a s =>
          s.setAvxLegacy dst
            (a.mapLanes n.toLaneWidth (fun x => if c < n.bits then x <<< c else 0)) p next)
      (psrl := fun n dst count =>
        count.interp s p (checkAlign := true) fun c s =>
        dst.interp s p fun a s =>
          s.setAvxLegacy dst
            (a.mapLanes n.toLaneWidth (fun x => if c < n.bits then x >>> c else 0)) p next)
      (punpckl := fun n dst src =>
        src.interp s p (checkAlign := true) fun a s =>
        dst.interp s p fun b s =>
          s.setAvxLegacy dst (BitVec.unpack n.toLaneWidth (high := false) b a) p next)
      (punpckh := fun n dst src =>
        src.interp s p (checkAlign := true) fun a s =>
        dst.interp s p fun b s =>
          s.setAvxLegacy dst (BitVec.unpack n.toLaneWidth (high := true) b a) p next)
      (pshufd := fun dst src imm =>
        src.interp s p (checkAlign := true) fun a s =>
          s.setAvxLegacy dst (a.shuffleDwords ((imm.interp! p).toBitVec.take 8)) p next)
      (palignr := fun dst src imm =>
        src.interp s p (checkAlign := true) fun lo s =>
        dst.interp s p fun hi s =>
          s.setAvxLegacy dst (hi.alignBytes lo ((imm.interp! p).toBitVec.take 8)) p next)
      (pblendw := fun dst src imm =>
        src.interp s p (checkAlign := true) fun b s =>
        dst.interp s p fun a s =>
          s.setAvxLegacy dst (a.blendWords b ((imm.interp! p).toBitVec.take 8)) p next)
      (vmovdqu := fun dst src => src.interp s p fun val s => s.setAvx dst val p next)
      (vmovIn := fun _ dst src => src.interp s p fun v s => next (s.setAvxReg dst (v.zeroExtend _)))
      (vmovOut := fun n dst src => s.set dst ((s.zmms.get src).take n.bits) p next)
      (vmovq := fun dst src => next (s.setAvxReg dst (((s.zmms.get src).take 64).zeroExtend _)))
      (vzeroupper := next { s with zmms := s.zmms.zeroUpper })
      (sha256rnds2 := fun dst src =>
        src.interp s p (checkAlign := true) fun abef s =>
        dst.interp s p fun cdgh s =>
          s.setAvxLegacy dst (Sha256.rounds2 cdgh abef (s.zmms.get (AvxReg.xmm .mm0))) p next)
      (sha256msg1 := fun dst src =>
        src.interp s p (checkAlign := true) fun w4 s =>
        dst.interp s p fun w0123 s => s.setAvxLegacy dst (Sha256.msg1 w0123 w4) p next)
      (sha256msg2 := fun dst src =>
        src.interp s p (checkAlign := true) fun w s =>
        dst.interp s p fun sums s => s.setAvxLegacy dst (Sha256.msg2 sums w) p next)
      -- VEX and EVEX forms clear the destination's bits above the operation width.
      (vmovdqu32 := fun dst src => src.interp s p fun val s => s.setAvx dst val p next)
      (vmovdqa32 := movVexAl)
      (vpadd := fun n dst src1 src2 =>
        src2.interp s p fun b s =>
        src1.interp s p fun a s =>
          s.setAvx dst (BitVec.packedBinOp n.toLaneWidth (· + ·) a b) p next)
      (vpcmpeq := fun n dst src1 src2 =>
        src2.interp s p fun b s =>
        src1.interp s p fun a s =>
          s.setAvx dst
            (BitVec.packedBinOp n.toLaneWidth (fun x y => if x == y then BitVec.allOnes _ else 0) a b)
            p next)
      (vperm := fun n dst src1 src2 =>
        src2.interp s p fun b s =>
        src1.interp s p fun a s =>
          let c := n.toLaneWidth.bits
          let count := w.bits / c
          s.setAvx dst
            (BitVec.ofLanes w n.toLaneWidth fun i => b.lane c ((a.lane c i).toNat % count))
            p next)
      (vpror := fun n dst src imm =>
        src.interp s p fun a s =>
          let count := ((imm.interp! p).toBitVec.take 8).toNat % n.bits
          s.setAvx dst (a.mapLanes n.toLaneWidth (·.rotateRight count)) p next)
      (vpternlog := fun _ dst src2 src3 imm =>
        src3.interp s p fun c s =>
        src2.interp s p fun b s =>
        dst.interp s p fun a s =>
          s.setAvx dst (BitVec.ternaryLogic a b c ((imm.interp! p).toBitVec.take 8)) p next)
      (vpshufb := fun dst src1 src2 =>
        src2.interp s p fun m s =>
        src1.interp s p fun a s => s.setAvx dst (a.shuffleBytes m) p next)
      (vshufps := fun dst src1 src2 imm =>
        src2.interp s p fun b s =>
        src1.interp s p fun a s =>
          s.setAvx dst (a.shuffleDwordPairs b ((imm.interp! p).toBitVec.take 8)) p next)
      -- The destination holds the indices, and is then overwritten.
      (vpermi2 := fun n dst src1 src2 =>
        src2.interp s p fun b s =>
        src1.interp s p fun a s =>
        dst.interp s p fun idx s => s.setAvx dst (BitVec.permute2 n.toLaneWidth idx a b) p next)
      -- Bit 0 of the immediate picks which 256-bit half of the first source is replaced.
      (vinserti64x4 := fun dst src1 src2 imm =>
        src2.interp s p fun b s =>
        src1.interp s p fun a s =>
          let half := ((imm.interp! p).toBitVec.take 8).toNat % 2
          s.setAvx dst (BitVec.ofLanes .W512 .W256 fun ⟨i, _⟩ => if i == half then b else a.lane 256 i) p next)
      (vpsll := fun n dst src count =>
        count.interp s p fun c s =>
        src.interp s p fun a s =>
          s.setAvx dst
            (a.mapLanes n.toLaneWidth (fun x => if c < n.bits then x <<< c else 0)) p next)
      (vpsrl := fun n dst src count =>
        count.interp s p fun c s =>
        src.interp s p fun a s =>
          s.setAvx dst
            (a.mapLanes n.toLaneWidth (fun x => if c < n.bits then x >>> c else 0)) p next)
      (vpand := fun dst src1 src2 =>
        src2.interp s p fun b s =>
        src1.interp s p fun a s => s.setAvx dst (a &&& b) p next)
      (vpandn := fun dst src1 src2 =>
        src2.interp s p fun b s =>
        src1.interp s p fun a s => s.setAvx dst (~~~a &&& b) p next)
      (vpor := fun dst src1 src2 =>
        src2.interp s p fun b s =>
        src1.interp s p fun a s => s.setAvx dst (a ||| b) p next)
      (vpxor := fun dst src1 src2 =>
        src2.interp s p fun b s =>
        src1.interp s p fun a s => s.setAvx dst (a ^^^ b) p next)
      (vpunpckl := fun n dst src1 src2 =>
        src2.interp s p fun b s =>
        src1.interp s p fun a s =>
          s.setAvx dst (BitVec.unpack n.toLaneWidth (high := false) a b) p next)
      (vpunpckh := fun n dst src1 src2 =>
        src2.interp s p fun b s =>
        src1.interp s p fun a s =>
          s.setAvx dst (BitVec.unpack n.toLaneWidth (high := true) a b) p next)
      (vperm2i128 := fun dst src1 src2 imm =>
        src2.interp s p fun b s =>
        src1.interp s p fun a s =>
          s.setAvx dst (a.permute2Halves b ((imm.interp! p).toBitVec.take 8)) p next)
      (pclmulqdq := fun dst src imm =>
        src.interp s p (checkAlign := true) fun b s =>
        dst.interp s p fun a s =>
          s.setAvxLegacy dst (a.clmulQwords b ((imm.interp! p).toBitVec.take 8)) p next)
      (vpclmulqdq := fun dst src1 src2 imm =>
        src2.interp s p fun b s =>
        src1.interp s p fun a s =>
          s.setAvx dst (a.clmulQwords b ((imm.interp! p).toBitVec.take 8)) p next)
      (vaddsd := sdBin (· + ·))
      (vsubsd := sdBin (· - ·))
      (vmulsd := sdBin (· * ·))
      (vdivsd := sdBin (· / ·))
      (vsqrtsd := fun dst src1 src2 =>
        src2.interp64 s p fun b s =>
          next (s.setAvxReg dst ((s.zmms.get src1).replaceLow (sseSqrt64 b))))
      (vfmadd231sd := fun dst src1 src2 =>
        src2.interp64 s p fun b s =>
          let a := (s.zmms.get src1).take 64
          let c := (s.zmms.get dst).take 64
          next (s.setAvxReg dst ((s.zmms.get dst).replaceLow (sseFma231_64 c a b))))
      (vucomisd := fun src1 src2 =>
        src2.interp64 s p fun b s =>
          next { s with status := sseUcomisdFlags ((s.zmms.get src1).take 64) b })
      (vcvtsi2sd := fun _ dst src1 src2 =>
        src2.interp s p fun v s =>
          next (s.setAvxReg dst ((s.zmms.get src1).replaceLow (sseCvtSi2Sd v))))
      (vcvttsd2si := fun n dst src =>
        src.interp64 s p fun a s => next (s.setReg dst (sseCvtTsd2Si n a)))
      (vaddpd := pdBin (· + ·))
      (vsubpd := pdBin (· - ·))
      (vmulpd := pdBin (· * ·))
      (vfmadd231pd := fun dst src1 src2 =>
        src2.interp s p fun b s =>
          next (s.setAvxReg dst
            (BitVec.packedTerOp 64 sseFma231_64 (s.zmms.get dst) (s.zmms.get src1) b)))
      (vbroadcastsd := fun dst src =>
        src.interp64 s p fun a s => next (s.setAvxReg dst (BitVec.ofLanes w .W64 fun _ => a)))
      (vcvtps2pd := fun dst src =>
        match (generalizing := false) w, dst, src with
        | .W128, dst, src =>
          src.interp64 s p fun v s =>
            next (s.setAvxReg dst (BitVec.ofLanes .W128 .W64 fun ⟨i, _⟩ => sseCvtPs2PdLane (v.lane 32 i)))
        | .W256, dst, src =>
          src.interp s p fun v s =>
            next (s.setAvxReg dst (BitVec.ofLanes .W256 .W64 fun ⟨i, _⟩ => sseCvtPs2PdLane (v.lane 32 i)))
        | .W512, dst, src =>
          src.interp s p fun v s =>
            next (s.setAvxReg dst (BitVec.ofLanes .W512 .W64 fun ⟨i, _⟩ => sseCvtPs2PdLane (v.lane 32 i))))
      (vunpcklpd := fun dst s1 s2 =>
        s2.interp s p fun b s =>
          next (s.setAvxReg dst (BitVec.unpack .W64 (high := false) (s.zmms.get s1) b)))
      (vunpckhpd := fun dst s1 s2 =>
        s2.interp s p fun b s =>
          next (s.setAvxReg dst (BitVec.unpack .W64 (high := true) (s.zmms.get s1) b)))
      (vinsertf128 := insF 128)
      (vextractf128 := fun dst src imm =>
        let a := s.zmms.get src
        let res : BitVec 128 :=
          if (imm.interp! p).toBitVec.getLsbD 0 then a.extractLsb' 128 128 else a.extractLsb' 0 128
        s.setAvx dst res p next)
      (vmovupd := fun dst src => src.interp s p fun val s => s.setAvx dst val p next)
      (vpandq := fun dst src1 src2 =>
        src2.interp s p fun b s => next (s.setAvxReg dst ((s.zmms.get src1) &&& b)))
      (vpxorq := fun dst src1 src2 =>
        src2.interp s p fun b s => next (s.setAvxReg dst ((s.zmms.get src1) ^^^ b)))
      (vinsertf64x4 := insF 256)
      (vextractf64x4 := fun dst src imm =>
        let a := s.zmms.get src
        let res : BitVec 256 :=
          if (imm.interp! p).toBitVec.getLsbD 0 then a.extractLsb' 256 256 else a.extractLsb' 0 256
        s.setAvx dst res p next))
    (fun dst src =>
      src.interp s p (checkAlign := true) fun val s =>
        s.setAvxLegacy dst val p (checkAlign := true) next)
    (fun dst src =>
      src.interp s p (checkAlign := true) fun val s =>
        s.setAvx dst val p (checkAlign := true) next)
    (fun fop dst s1 s2 =>
      s2.interp64 s p fun b s =>
        let a := (s.zmms.get s1).take 64
        next (s.setAvxReg dst ((s.zmms.get s1).replaceLow (sseBinOp64 fop a b))))
    (fun fop dst s1 s2 =>
      s2.interp s p fun b s =>
        next (s.setAvxReg dst (BitVec.packedBinOp .W64 (sseBinOp64 fop) (s.zmms.get s1) b)))
    (fun halfW dst s1 s2 imm =>
      s2.interp s p fun b s =>
        let a := s.zmms.get s1
        let bit := (imm.interp! p).toBitVec.getLsbD 0
        let res :=
          if bit then (((b.setWidth w.bits) <<< halfW) ||| (a.extractLsb' 0 halfW).setWidth w.bits)
          else (((a.extractLsb' halfW (w.bits - halfW)).setWidth w.bits <<< halfW) |||
            b.setWidth w.bits)
        next (s.setAvxReg dst res))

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
  | .word bytes _ =>
    if bytes == 0 then next s
    else .unimplemented s!"Unimplemented: execution reached data word at {p.1}"
  | .align alignment pad =>
    if alignment == 0 then next s
    else if p.lower == p.upper then next s
    else match pad with
      | none =>
        /- "If it is omitted, the padding bytes are normally zero. However, on most
        systems, if the section is marked as containing code and the fill value
        is omitted, the space is filled with no-op instructions."
        (https://sourceware.org/binutils/docs-2.46/as/Align.html)

        We conservatively abort execution here. -/
        .unimplemented s!"Unimplemented: execution reached alignment padding with unspecified fill byte at {p.1}"
      | some b =>
        if b == 0x90 then
          require_exec_access p (fun _ => next s)
        else
          .unimplemented s!"Unimplemented: execution reached non-nop alignment padding at {p.1}"
  | .nop _ => require_exec_access p (fun _ => next s)
  | .nops bytes =>
    if bytes == 0 then next s
    else require_exec_access p (fun _ => next s)

def Directives.interp [Labels]
  (ds : List (Kraken.Sized Directive)) (s : MachineData) (pc : Int64)
  (ret : Int64 → MachineData → Effects) : Effects :=
  match ds with
  | [] => ret pc s
  | {directive, size := sz} :: ds =>
    directive.interp s (.mk pc (pc+.ofNat sz)) (jmp:=ret) (next := (fun s =>
    interp ds s (pc+.ofNat sz) ret))

end

open Kraken (Labels label! Layout WellFormedLayout)

public section

theorem inert_of_size_zero {prog : Program} [layout : Layout prog] [Labels] {i : Nat} {d : Directive}
    (hd : prog[i]? = some d) (hz : layout.size i = 0) (s : MachineData) (p : Std.Rco Int64)
    (hp : p.lower = p.upper)
    (next : MachineData → Effects) (jmp : Int64 → MachineData → Effects) :
    d.interp s p next jmp = next s := by
  unfold Kraken.Layout.size at hz
  rw [hd] at hz
  cases d with
  | instr _ | nop _ => exact absurd hz (Nat.ne_of_gt (layout.instrSize_pos i))
  | label _ => rfl
  | byteArray bs => simp [Directive.interp, ByteArray.isEmpty, show bs.size = 0 from hz]
  | word bytes _ => simp [Directive.interp, show bytes = 0 from hz]
  | align _ _ => simp [Directive.interp, hp]
  | nops bytes => simp [Directive.interp, show bytes = 0 from hz]

end

@[expose] public section

def Executable.directivesFromLabel (e : Executable) (l : Label) : List (Kraken.Sized Directive) :=
  e.program.dropWhile (·.directive != .label l)

def Executable.step (e : Executable) (s : MachineState) (ret : MachineState → Effects) : Effects :=
  let := e.labels
  Directives.interp (e.directivesAtAddress s.pc) s.data s.pc (fun pc s => ret ⟨s, pc⟩)

-- Concrete evaluators for expedient testing

partial def Executable.eval (e : Executable) (s : MachineState) (until_ : MachineState → Bool) :
    Except String MachineState :=
  if until_ s then .ok s else do
    let s' ← (Executable.step e s .done).run (hash s.1.regs)
    eval e s' until_

def Instr.fakeSize (hashOfProgram : UInt64) (i : Instr) : Nat :=
  1 + (hash (hashOfProgram, i) % 15).toNat

def Directive.fakeSize (hashOfProgram : UInt64) (d : Directive) : Nat :=
  match d with
  | .label _ => 0
  | .byteArray arr => arr.size
  | .instr instr => instr.fakeSize hashOfProgram
  | .word bytes _ => bytes
  | .align a _ => if a == 0 then 0 else (hash (hashOfProgram, d)).toNat % a
  | .nop none => 1
  | .nop (some sz) => max 1 sz
  | .nops bytes => bytes

def Program.fakeLayout (prog : Program) : Executable :=
  let h := hash prog
  let layout : Layout prog := {
    start := h.toInt64 <<< 16
    instrSize i := match prog[i]? with
      | some (.instr instr) => instr.fakeSize h
      | some (.nop (some sz)) => max 1 sz
      | _ => 1
    instrSize_pos i := by
      split
      · unfold Instr.fakeSize; omega
      · omega
      · omega
    alignSize i := match prog[i]? with
      | some d@(.align _ _) => d.fakeSize h
      | _ => 0
  }
  layout.apply prog

abbrev eval (prog : Program) [layout : Layout prog] := Executable.eval prog.toExecutable

end

public meta section

deriving instance Lean.ToExpr for Reg64s
deriving instance Lean.ToExpr for ZmmValue
deriving instance Lean.ToExpr for RegZmms
deriving instance Lean.ToExpr for StatusFlags

end

open Kraken (Labels label! Layout WellFormedLayout)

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

end Kraken.X64
