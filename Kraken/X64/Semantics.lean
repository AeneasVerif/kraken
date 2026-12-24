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
public import Lean.ToExpr
meta import Lean.Elab.Deriving.ToExpr

@[expose] public section

namespace Kraken.X64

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

structure RegKs where
  k0 : BitVec 64 := 0
  k1 : BitVec 64 := 0
  k2 : BitVec 64 := 0
  k3 : BitVec 64 := 0
  k4 : BitVec 64 := 0
  k5 : BitVec 64 := 0
  k6 : BitVec 64 := 0
  k7 : BitVec 64 := 0
  deriving Repr, BEq, DecidableEq, Hashable, Lean.ToExpr

@[kstep] def RegKs.get (s : RegKs) : RegK → BitVec 64
  | .k0 => s.k0 | .k1 => s.k1 | .k2 => s.k2 | .k3 => s.k3
  | .k4 => s.k4 | .k5 => s.k5 | .k6 => s.k6 | .k7 => s.k7

@[kstep] def RegKs.set (regs : RegKs) (r : RegK) (v : BitVec 64) : RegKs :=
  match r with
  | .k0 => { regs with k0 := v } | .k1 => { regs with k1 := v }
  | .k2 => { regs with k2 := v } | .k3 => { regs with k3 := v }
  | .k4 => { regs with k4 := v } | .k5 => { regs with k5 := v }
  | .k6 => { regs with k6 := v } | .k7 => { regs with k7 := v }

@[kstep]
def _root_.BitVec.toAddressSize [address_size: AddressSize] (w: BitVec 64): BitVec address_size.address_size.bits :=
  w.take address_size.address_size.bits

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

structure StatusFlags where
  cf : Bool
  pf : Bool
  af : Bool
  zf : Bool
  sf : Bool
  of : Bool
  deriving Repr, BEq, DecidableEq, Hashable, Lean.ToExpr

structure MachineData where -- does not include code or program position
  regs : Reg64s := {}
  zmms : RegZmms := {}
  kregs : RegKs := {}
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
  | .bcst laneW a =>
    s.load ((a.interp s.regs p).zeroExtend _) laneW (fun elem s =>
      ret (BitVec.broadcast w elem) s)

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
  | .bcst _ _ => .unimplemented "cannot write to broadcast operand"

-- TODO: fault suppression on masked-off lanes is not modeled; memory operands are still accessed in full.
def MachineData.setAvxMasked {aw} [Labels] [AddressSize] (s : MachineData) (d : AvxDst aw)
    (mask : AvxMask) (laneW : LaneWidth) (v : aw.type) (p : Std.Rco Int64)
    (ret : MachineData → Effects) (checkAlign : Bool := false)
    (h : laneW.bits ≤ aw.bits := by grind) : Effects :=
  match mask with
  | .none => s.setAvx d v p ret checkAlign
  | .merge k =>
    d.interp s p (fun old s =>
      s.setAvx d (BitVec.maskMerge laneW (s.kregs.get k) old v h) p ret checkAlign) checkAlign
  | .zero k =>
    s.setAvx d (BitVec.maskZero laneW (s.kregs.get k) v h) p ret checkAlign

def MachineData.setAvxOptMasked {aw} [Labels] [AddressSize] (s : MachineData) (d : AvxDst aw)
    (laneW : Option Width) (mask : AvxMask) (v : aw.type) (p : Std.Rco Int64)
    (ret : MachineData → Effects) (checkAlign : Bool := false) : Effects :=
  match laneW, mask with
  | some n, _ => s.setAvxMasked d mask n.toLaneWidth v p ret checkAlign
  | none, .none => s.setAvx d v p ret checkAlign
  | none, _ => .unimplemented "writemask requires lane width"

def MachineData.setAvxLegacy {w} [Labels] [AddressSize] (s : MachineData) (d : AvxDst w) (v : w.type) (p : Std.Rco Int64) (ret : MachineData → Effects) (checkAlign : Bool := false) : Effects :=
match d with
  | .avx r => ret (s.setAvxLegacyReg r v)
  | .mem a => s.storeAvx ((a.interp s.regs p).zeroExtend _) v ret checkAlign
  | .bcst _ _ => .unimplemented "cannot write to broadcast operand"

@[kstep] def KOperand.interp {w : Width} [Labels] [AddressSize]
  (o : KOperand) (s : MachineData) (p : Std.Rco Int64)
  (ret : w.type → MachineData → Effects) :=
  match o with
  | .k r => ret ((s.kregs.get r).take _) s
  | .reg r => ret ((s.regs.get64 r).take _) s
  | .mem a => s.load ((a.interp s.regs p).zeroExtend _) w ret

@[kstep] def MachineData.setKOperand {w : Width} [Labels] [AddressSize]
  (s : MachineData) (d : KOperand) (v : w.type) (p : Std.Rco Int64) (ret : MachineData → Effects) : Effects :=
  match d with
  | .k r => ret { s with kregs := s.kregs.set r (v.zeroExtend _) }
  | .reg r => ret (s.setReg (.low r .W64) (v.zeroExtend _))
  | .mem a => s.store ((a.interp s.regs p).zeroExtend _) v ret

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

@[kstep]
def PcmpCondCode.interp {n} (cc : PcmpCondCode) (s : Signedness) (x y : BitVec n) : Bool :=
  let lt := match s with | .signed => x.slt y | .unsigned => x.ult y
  let le := match s with | .signed => x.sle y | .unsigned => x.ule y
  match cc with
  | .eq  => x == y
  | .lt  => lt
  | .le  => le
  | .neq => !(x == y)
  | .nlt => !lt
  | .nle => !le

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

set_option maxHeartbeats 1000000
@[kstep] def Operation.interp [Labels] [address_size : AddressSize]
  {w} (i : Operation w) (p : Std.Rco Int64) (s : MachineData)
  (next : MachineData → Effects) (jmp : Int64 → MachineData → Effects) : Effects :=
  match (generalizing := false) (motive := Operation w → Effects) i with
  ------------------------------------------------------------------------------
  -- Integer data transfer
  ------------------------------------------------------------------------------
  | .mov dst src => src.interp s p (fun val s => s.set dst val p next)
  | .movbe dst src =>
    match dst, src with
    | .reg dst, .mem src =>
      s.loadBytes ((src.interp s.regs p).zeroExtend _) w.bytes (fun bs s =>
        next (s.setReg dst (.ofBytes _ bs.reverse)))
    | .mem dst, .reg src =>
      s.storeBytes ((dst.interp s.regs p).zeroExtend _) ((s.regs.get src).toBytes w.bytes).reverse next
    | .reg _, .reg _ | .mem _, .mem _ =>
      unimplemented "movbe requires one register and one memory operand"
  | .movsx dst src => src.interp s p (fun val s => s.set dst (val.signExtend _) p next)
  | .movzx dst src => src.interp s p (fun val s => s.set dst (val.zeroExtend _) p next)
  | .cbw =>
    let a := (s.regs.get64 .rax).take (w.bits / 2)
    next (s.setReg (.low .rax w) (a.signExtend _))
  | .cwd =>
    let a := s.regs.get (.low .rax w)
    next (s.setReg (.low .rdx w) (BitVec.fill w.bits a.msb))
  | .cmovcc cc dst src =>
    src.interp s p (fun src s =>
    let v := if cc.interp s.status then src else s.regs.get dst
    next (s.setReg dst v))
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

  ------------------------------------------------------------------------------
  -- Stack management
  ------------------------------------------------------------------------------
  | .push src =>
    src.interp s p (fun v s =>
    let rsp := s.regs.get64 .rsp - w.bytesv
    { s with regs := s.regs.set64 .rsp rsp }.store rsp v next)
  | .pop dst =>
    let rsp := s.regs.get64 .rsp
    s.load rsp w (fun val s =>
    let s := { s with regs := s.regs.set64 .rsp (rsp + w.bytesv) }
    s.set dst val p next)

  ------------------------------------------------------------------------------
  -- String operations
  ------------------------------------------------------------------------------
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

  ------------------------------------------------------------------------------
  -- Integer binary arithmetic
  ------------------------------------------------------------------------------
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

  ------------------------------------------------------------------------------
  -- Integer multiply and divide
  ------------------------------------------------------------------------------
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
  | .div src =>
    src.interp s p (fun b s =>
    let n := match (generalizing := false) w with
      | .W8 => (s.regs.get (.low .rax .W16)).toNat
      | _ => (s.regs.get (.low .rdx w)).toNat * 2 ^ w.bits + (s.regs.get (.low .rax w)).toNat
    let (q, r) := (n / b.toNat, n % b.toNat)
    if b == 0 || (BitVec.ofNat w.bits q).toNat != q then .divide_error else
    let s := match (generalizing := false) w with
      | .W8 => s.setReg (.low .rax .W16) (BitVec.ofNat 8 r ++ BitVec.ofNat 8 q)
      | _ => (s.setReg (.low .rax w) (.ofNat _ q)).setReg (.low .rdx w) (.ofNat _ r)
    undefined (λ (status : StatusFlags) => next { s with status }))
  | .idiv src =>
    src.interp s p (fun b s =>
    let n := match (generalizing := false) w with
      | .W8 => (s.regs.get (.low .rax .W16)).toInt
      | _ => (s.regs.get (.low .rdx w)).toInt * 2 ^ w.bits + (s.regs.get (.low .rax w)).toNat
    let (q, r) := (n.tdiv b.toInt, n.tmod b.toInt)
    if b == 0 || (BitVec.ofInt w.bits q).toInt != q then .divide_error else
    let s := match (generalizing := false) w with
      | .W8 => s.setReg (.low .rax .W16) (BitVec.ofInt 8 r ++ BitVec.ofInt 8 q)
      | _ => (s.setReg (.low .rax w) (.ofInt _ q)).setReg (.low .rdx w) (.ofInt _ r)
    undefined (λ (status : StatusFlags) => next { s with status }))

  ------------------------------------------------------------------------------
  -- Integer comparison operations
  ------------------------------------------------------------------------------
  | .cmp a b =>
    a.interp s p (fun a s =>
    b.interp s p (fun b s =>
    let v := a - b
    let status := .from_result v {
      cf := v.unsigned != a.unsigned - b.unsigned
      af := (v.take 4).unsigned != (a.take 4).unsigned - (b.take 4).unsigned,
      of := v.signed != a.signed - b.signed }
    next { s with status }))
  | .test a b =>
    a.interp s p (fun a s =>
    b.interp s p (fun b s =>
    let v := a &&& b
    undefined (fun af =>
    let status := .from_result v { cf := false, af, of := false}
    next { s with status})))

  ------------------------------------------------------------------------------
  -- Logical operations
  ------------------------------------------------------------------------------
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
  | .andn dst src1 src2 =>
    src2.interp s p (fun b s =>
    let v := ~~~(s.regs.get src1) &&& b
    undefined (fun (status : StatusFlags) =>
    next { (s.setReg dst v) with
      status := { status with cf := false, zf := v == 0, sf := v.msb, of := false } }))

  ------------------------------------------------------------------------------
  -- Integer shift operations
  ------------------------------------------------------------------------------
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
  | .shlx dst src cnt =>
    src.interp s p (fun a s =>
    let count := (s.regs.get cnt).toNat &&& (match w with | .W64 => 0x3f | _ => 0x1f)
    let v := a <<< count
    next (s.setReg dst v))
  | .shrx dst src cnt =>
    src.interp s p (fun a s =>
    let count := (s.regs.get cnt).toNat &&& (match w with | .W64 => 0x3f | _ => 0x1f)
    let v := a.ushiftRight count
    next (s.setReg dst v))
  | .sarx dst src cnt =>
    src.interp s p (fun a s =>
    let count := (s.regs.get cnt).toNat &&& (match w with | .W64 => 0x3f | _ => 0x1f)
    let v := a.sshiftRight count
    next (s.setReg dst v))

  ------------------------------------------------------------------------------
  -- Integer rotate operations
  ------------------------------------------------------------------------------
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
  | .rcl dst count =>
    dst.interp s p (fun a s =>
    let count := count.interpMasked s p w
    if count == 0 then s.set dst a p next else
    let t := (BitVec.ofBool s.status.cf ++ a).rotateLeft count
    let (cf, v) := (t.msb, t.take w.bits)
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
  | .rorx dst src imm =>
    src.interp s p (fun a s =>
    let count := ((imm.interp! p).toBitVec.take 8).toNat &&& (match w with | .W64 => 0x3f | _ => 0x1f)
    let v := a.rotateRight count
    next (s.setReg dst v))

  ------------------------------------------------------------------------------
  -- Integer bit operations
  ------------------------------------------------------------------------------
  | .tzcnt dst src =>
    src.interp s p (fun a s =>
    let v := a.ctz
    let cf := a == 0
    let zf := v == 0
    undefined (fun (status : StatusFlags) =>
    next { (s.setReg dst v) with status := { status with cf, zf } }))
  | .lzcnt dst src =>
    src.interp s p (fun a s =>
    let v := a.clz
    let cf := a == 0
    let zf := v == 0
    undefined (fun (status : StatusFlags) =>
    next { (s.setReg dst v) with status := { status with cf, zf } }))
  | .bsf dst src =>
    src.interp s p (fun a s =>
    undefined (fun (status : StatusFlags) =>
    let zf := a == 0
    let s := if zf then s else s.setReg dst a.ctz
    next { s with status := { status with zf } }))
  | .bsr dst src =>
    src.interp s p (fun a s =>
    undefined (fun (status : StatusFlags) =>
    let zf := a == 0
    let s := if zf then s else s.setReg dst (BitVec.ofNat w.bits (w.bits - 1) - a.clz)
    next { s with status := { status with zf } }))
  | .popcnt dst src =>
    src.interp s p (fun a s =>
    let v := a.cpop
    let zf := a == 0
    next { (s.setReg dst v) with status := { cf := false, pf := false, af := false, zf, sf := false, of := false } })
  | .bt a b => s.bitTest a b p none next
  | .bts dst src => s.bitTest dst src p (some (· ||| ·)) next
  | .btr dst src => s.bitTest dst src p (some (fun a m => a &&& ~~~m)) next
  | .btc dst src => s.bitTest dst src p (some (· ^^^ ·)) next
  | .bextr dst src ctrl =>
    src.interp s p (fun a s =>
    let c := s.regs.get ctrl
    let start := (c.take 8).toNat
    let len := (c.extractLsb' 8 8).toNat
    let result := (a.extractLsb' start len).setWidth w.bits
    undefined (fun (status : StatusFlags) =>
    next { (s.setReg dst result) with status := { status with cf := false, zf := result == 0, of := false } }))
  | .blsi dst src =>
    src.interp s p (fun a s =>
    -- blsi sets the first non-zero bit to 1, and leaves everything else to 0
    -- if a is  prefix10...0, then -a is `~~~a + 1`, namely:
    --         ~prefix01...1 + 1,
    -- a.k.a.  ~prefix100000, and &&&'ing the two yields 0...010...0 (the
    -- prefixes cancel out)
    let result := (-a) &&& a
    undefined (fun (status : StatusFlags) =>
    next { (s.setReg dst result) with
      status := { status with cf := a != 0, zf := result == 0, sf := result.msb, of := false } }))
  | .blsmsk dst src =>
    src.interp s p (fun a s =>
    let result := (a - 1) ^^^ a
    --   prefix10...0 = a
    -- -            1
    -- = prefix01...1
    undefined (fun (status : StatusFlags) =>
    next { (s.setReg dst result) with
      status := { status with cf := a == 0, zf := false, sf := result.msb, of := false } }))
  | .blsr dst src =>
    src.interp s p (fun a s =>
    let result := (a - 1) &&& a
    -- see above
    undefined (fun (status : StatusFlags) =>
    next { (s.setReg dst result) with
      status := { status with cf := a == 0, zf := result == 0, sf := result.msb, of := false } }))
  | .bzhi dst src idx =>
    src.interp s p (fun a s =>
    let start := ((s.regs.get idx).take 8).toNat
    let result := if start < w.bits then a &&& ((1#w.bits <<< start) - 1) else a
    undefined (fun (status : StatusFlags) =>
    next { (s.setReg dst result) with
      status := { status with cf := start >= w.bits, zf := result == 0, sf := result.msb, of := false } }))
  | .pdep dst src mask =>
    mask.interp s p (fun mask s =>
    let a := s.regs.get src
    -- accumulating over the two pieces of state in the SDM: result, and j
    let (result, _) := Fin.foldl w.bits (fun (result, j) i =>
      if mask.getLsbD i.val then
        -- if mask set to 1, we select the next (j-th) bit from a, then put in
        -- i-th position in the result
        (result ||| ((BitVec.ofBool (a.getLsbD j)).zeroExtend w.bits <<< i.val), j + 1)
      else (result, j)) (0#w.bits, 0)
    next (s.setReg dst result))
  | .pext dst src mask =>
    mask.interp s p (fun mask s =>
    let a := s.regs.get src
    let (result, _) := Fin.foldl w.bits (fun (result, j) i =>
      if mask.getLsbD i.val then
        (result ||| ((BitVec.ofBool (a.getLsbD i.val)).zeroExtend w.bits <<< j), j + 1)
      else (result, j)) (0#w.bits, 0)
    next (s.setReg dst result))

  ------------------------------------------------------------------------------
  -- Flag control (RFLAGS)
  ------------------------------------------------------------------------------
  | .setcc cc dst =>
    s.set dst (cc.interp s.status) p next
  | .cld => next { s with df := false }
  | .std => next { s with df := true }

  ------------------------------------------------------------------------------
  -- Control Transfer
  ------------------------------------------------------------------------------
  | .jcc cc l =>
    if cc.interp s.status
    then jmp (label! l) s
    else next s
  | .jrcxz l =>
    let c := Reg.low .rcx address_size.address_size
    if s.regs.get c == 0
    then jmp (label! l) s
    else next s
  | .loop cond l =>
    let c := Reg.low .rcx address_size.address_size
    let count := s.regs.get c - 1
    let s := s.setReg c count
    let zfMatches := match cond with
      | none => true
      | some .e => s.status.zf
      | some .ne => !s.status.zf
    if count != 0 && zfMatches
    then jmp (label! l) s
    else next s
  | .jmp tgt =>
    tgt.interp s p (fun a s =>
    jmp (.ofBitVec a) s)

  ------------------------------------------------------------------------------
  -- Procedure calls
  ------------------------------------------------------------------------------
  | .call tgt =>
    tgt.interp s p (fun a s =>
    let rsp := s.regs.get64 .rsp - Width.W64.bytesv
    { s with regs := s.regs.set64 .rsp rsp }.store rsp (w:=.W64) p.upper.toBitVec (jmp (.ofBitVec a)))
  | .ret =>
    let rsp := s.regs.get64 .rsp
    s.load rsp .W64 (fun ra s =>
    jmp (.ofBitVec ra) { s with regs := s.regs.set64 .rsp (rsp + 8) })

  ------------------------------------------------------------------------------
  -- Memory system
  ------------------------------------------------------------------------------
  | .lea dst src => next (s.setReg dst ((src.interp s.regs p).zeroExtend _))

  ------------------------------------------------------------------------------
  -- Cache management
  ------------------------------------------------------------------------------
  | .prefetch _ _ => next s

  ------------------------------------------------------------------------------
  -- Miscellaneous
  ------------------------------------------------------------------------------
  | .nop => next s

  ------------------------------------------------------------------------------
  -- Vector mask
  ------------------------------------------------------------------------------
  | .kmov dst src => src.interp (w := w) s p (fun val s => s.setKOperand dst val p next)

-- AVX Operations Interpreter
-- Legacy SSE memory operands must be 16-byte aligned, except for `movdqu`.
-- VEX and EVEX forms clear the destination's bits above the operation width.
def AvxOperation.interp [Labels] [address_size : AddressSize]
  {w} (i : AvxOperation w) (p : Std.Rco Int64) (s : MachineData)
  (next : MachineData → Effects) : Effects :=
match i with
  ------------------------------------------------------------------------------
  -- Data transfer
  ------------------------------------------------------------------------------
  | .movups dst src => src.interp s p (fun val s => s.setAvxLegacy dst val p next)
  | .vmovups dst src mask => src.interp s p (fun val s => s.setAvxMasked dst mask .W32 val p next)
  | .movaps dst src =>
    src.interp s p (checkAlign := true)
      (fun val s => s.setAvxLegacy dst val p (checkAlign := true) next)
  | .vmovaps dst src mask =>
    src.interp s p (checkAlign := true)
      (fun val s => s.setAvxMasked dst mask .W32 val p (checkAlign := true) next)
  | .movdqu dst src => src.interp s p (fun val s => s.setAvxLegacy dst val p next)
  | .vmovdqu dst src laneW mask =>
    src.interp s p (fun val s => s.setAvxOptMasked dst laneW mask val p next)
  | .movdqa dst src =>
    src.interp s p (checkAlign := true)
      (fun val s => s.setAvxLegacy dst val p (checkAlign := true) next)
  | .vmovdqa dst src laneW mask =>
    src.interp s p (checkAlign := true)
      (fun val s => s.setAvxOptMasked dst laneW mask val p (checkAlign := true) next)
  | .movToAvx _ dst src => src.interp s p (fun v s => next (s.setAvxLegacyReg dst (v.zeroExtend _)))
  | .movFromAvx n dst src => s.set dst ((s.zmms.get src).take n.bits) p next
  | .vmovIn _ dst src => src.interp s p (fun v s => next (s.setAvxReg dst (v.zeroExtend _)))
  | .vmovOut n dst src => s.set dst ((s.zmms.get src).take n.bits) p next
  | .vmovq dst src => next (s.setAvxReg dst (((s.zmms.get src).take 64).zeroExtend _))
  | .palignr dst src imm =>
    src.interp s p (checkAlign := true) (fun lo s =>
    dst.interp s p (fun hi s =>
      s.setAvxLegacy dst (hi.alignBytes lo ((imm.interp! p).toBitVec.take 8)) p next))
  | .pblendw dst src imm =>
    src.interp s p (checkAlign := true) (fun b s =>
    dst.interp s p (fun a s =>
      s.setAvxLegacy dst (a.blendWords b ((imm.interp! p).toBitVec.take 8)) p next))
  -- Bit 0 of the immediate picks which 256-bit half of the first source is replaced.
  | .vinserti64x4 dst src1 src2 imm mask =>
    src2.interp s p (fun b s =>
    src1.interp s p (fun a s =>
      let half := ((imm.interp! p).toBitVec.take 8).toNat % 2
      s.setAvxMasked dst mask .W64
        (BitVec.ofLanes .W512 .W256 fun ⟨i, _⟩ => if i == half then b else a.lane 256 i) p next))

  ------------------------------------------------------------------------------
  -- Floating point arithmetic
  ------------------------------------------------------------------------------
  -- TODO: MXCSR
  | .addps dst src =>
    src.interp s p (checkAlign := true) (fun a s =>
    dst.interp s p (fun b s =>
      s.setAvxLegacy dst (BitVec.packedBinOp .W32 (sseBinOp (· + ·)) b a) p next))
  | .subps dst src =>
    src.interp s p (checkAlign := true) (fun a s =>
    dst.interp s p (fun b s =>
      s.setAvxLegacy dst (BitVec.packedBinOp .W32 (sseBinOp (· - ·)) b a) p next))

  ------------------------------------------------------------------------------
  -- Integer arithmetic
  ------------------------------------------------------------------------------
  | .padd n dst src =>
    src.interp s p (checkAlign := true) (fun a s =>
    dst.interp s p (fun b s =>
      s.setAvxLegacy dst (BitVec.packedBinOp n.toLaneWidth (· + ·) b a) p next))
  | .vpadd n dst src1 src2 mask =>
    src2.interp s p (fun b s =>
    src1.interp s p (fun a s =>
      s.setAvxMasked dst mask n.toLaneWidth (BitVec.packedBinOp n.toLaneWidth (· + ·) a b) p next))

  ------------------------------------------------------------------------------
  -- Integer comparison operations
  ------------------------------------------------------------------------------
  | .pcmp cc sign n dst src =>
    src.interp s p (checkAlign := true) (fun a s =>
    dst.interp s p (fun b s =>
      s.setAvxLegacy dst
        (BitVec.packedBinOp n.toLaneWidth
          (fun x y => if cc.interp sign x y then BitVec.allOnes _ else 0) b a)
        p next))
  | .vpcmp cc sign n dst src1 src2 mask =>
    src2.interp s p (fun b s =>
    src1.interp s p (fun a s =>
      match dst, mask with
      | .avx r, none =>
        next (s.setAvxReg r
          (BitVec.packedBinOp n.toLaneWidth
            (fun x y => if cc.interp sign x y then BitVec.allOnes _ else 0) a b))
      | .avx _, some _ => .unimplemented "vector-destination vpcmp takes no writemask"
      | .k kdst, mask =>
        let res := BitVec.packedCmpMask n.toLaneWidth (cc.interp sign) a b
        let res := match mask with | none => res | some k => res &&& s.kregs.get k
        next { s with kregs := s.kregs.set kdst res }))

  ------------------------------------------------------------------------------
  -- Logical operations
  ------------------------------------------------------------------------------
  | .pand dst src =>
    src.interp s p (checkAlign := true) (fun a s =>
    dst.interp s p (fun b s =>
      s.setAvxLegacy dst (b &&& a) p next))
  | .pandn dst src =>
    src.interp s p (checkAlign := true) (fun a s =>
    dst.interp s p (fun b s =>
      s.setAvxLegacy dst (~~~b &&& a) p next))
  | .por dst src =>
    src.interp s p (checkAlign := true) (fun a s =>
    dst.interp s p (fun b s =>
      s.setAvxLegacy dst (b ||| a) p next))
  | .pxor dst src =>
    src.interp s p (checkAlign := true) (fun a s =>
    dst.interp s p (fun b s =>
      s.setAvxLegacy dst (b ^^^ a) p next))
  | .vpand dst src1 src2 laneW mask =>
    src2.interp s p (fun b s =>
    src1.interp s p (fun a s =>
      s.setAvxOptMasked dst laneW mask (a &&& b) p next))
  | .vpandn dst src1 src2 laneW mask =>
    src2.interp s p (fun b s =>
    src1.interp s p (fun a s =>
      s.setAvxOptMasked dst laneW mask (~~~a &&& b) p next))
  | .vpor dst src1 src2 laneW mask =>
    src2.interp s p (fun b s =>
    src1.interp s p (fun a s =>
      s.setAvxOptMasked dst laneW mask (a ||| b) p next))
  | .vpxor dst src1 src2 laneW mask =>
    src2.interp s p (fun b s =>
    src1.interp s p (fun a s =>
      s.setAvxOptMasked dst laneW mask (a ^^^ b) p next))
  | .vpternlog n dst src2 src3 imm mask =>
    src3.interp s p (fun c s =>
    src2.interp s p (fun b s =>
    dst.interp s p (fun a s =>
      s.setAvxMasked dst mask n.toLaneWidth (BitVec.ternaryLogic a b c ((imm.interp! p).toBitVec.take 8)) p next)))

  ------------------------------------------------------------------------------
  -- Integer shift operations
  ------------------------------------------------------------------------------
  | .psll n dst count =>
    count.interp s p (checkAlign := true) (fun c s =>
    dst.interp s p (fun a s =>
      s.setAvxLegacy dst (a.mapLanes n.toLaneWidth (fun x => if c < n.bits then x <<< c else 0)) p next))
  | .psrl n dst count =>
    count.interp s p (checkAlign := true) (fun c s =>
    dst.interp s p (fun a s =>
      s.setAvxLegacy dst (a.mapLanes n.toLaneWidth (fun x => if c < n.bits then x >>> c else 0)) p next))
  | .vpsll n dst src count mask =>
    count.interp s p (fun c s =>
    src.interp s p (fun a s =>
      s.setAvxMasked dst mask n.toLaneWidth
        (a.mapLanes n.toLaneWidth (fun x => if c < n.bits then x <<< c else 0)) p next))
  | .vpsrl n dst src count mask =>
    count.interp s p (fun c s =>
    src.interp s p (fun a s =>
      s.setAvxMasked dst mask n.toLaneWidth
        (a.mapLanes n.toLaneWidth (fun x => if c < n.bits then x >>> c else 0)) p next))

  ------------------------------------------------------------------------------
  -- Integer rotate operations
  ------------------------------------------------------------------------------
  | .vpror n dst src imm mask =>
    src.interp s p (fun a s =>
      let count := ((imm.interp! p).toBitVec.take 8).toNat % n.bits
      s.setAvxMasked dst mask n.toLaneWidth (a.mapLanes n.toLaneWidth (·.rotateRight count)) p next)

  ------------------------------------------------------------------------------
  -- Vector permute
  ------------------------------------------------------------------------------
  | .pshufb dst src =>
    src.interp s p (checkAlign := true) (fun m s =>
    dst.interp s p (fun a s =>
      s.setAvxLegacy dst (a.shuffleBytes m) p next))
  | .vpshufb dst src1 src2 mask =>
    src2.interp s p (fun m s =>
    src1.interp s p (fun a s =>
      s.setAvxMasked dst mask .W8 (a.shuffleBytes m) p next))
  | .pshufd dst src imm =>
    src.interp s p (checkAlign := true) (fun a s =>
      s.setAvxLegacy dst (a.shuffleDwords ((imm.interp! p).toBitVec.take 8)) p next)
  | .vshufps dst src1 src2 imm mask =>
    src2.interp s p (fun b s =>
    src1.interp s p (fun a s =>
      s.setAvxMasked dst mask .W32 (a.shuffleDwordPairs b ((imm.interp! p).toBitVec.take 8)) p next))
  | .punpckl n dst src =>
    src.interp s p (checkAlign := true) (fun a s =>
    dst.interp s p (fun b s =>
      s.setAvxLegacy dst (BitVec.unpack n.toLaneWidth (high := false) b a) p next))
  | .punpckh n dst src =>
    src.interp s p (checkAlign := true) (fun a s =>
    dst.interp s p (fun b s =>
      s.setAvxLegacy dst (BitVec.unpack n.toLaneWidth (high := true) b a) p next))
  | .vpunpckl n dst src1 src2 mask =>
    src2.interp s p (fun b s =>
    src1.interp s p (fun a s =>
      s.setAvxMasked dst mask n.toLaneWidth (BitVec.unpack n.toLaneWidth (high := false) a b) p next))
  | .vpunpckh n dst src1 src2 mask =>
    src2.interp s p (fun b s =>
    src1.interp s p (fun a s =>
      s.setAvxMasked dst mask n.toLaneWidth (BitVec.unpack n.toLaneWidth (high := true) a b) p next))
  | .vperm n dst src1 src2 mask =>
    src2.interp s p (fun b s =>
    src1.interp s p (fun a s =>
      let c := n.toLaneWidth.bits
      let count := w.bits / c
      s.setAvxMasked dst mask n.toLaneWidth
        (BitVec.ofLanes w n.toLaneWidth fun i => b.lane c ((a.lane c i).toNat % count))
        p next))
  -- The destination holds the indices, and is then overwritten.
  | .vpermi2 n dst src1 src2 mask =>
    src2.interp s p (fun b s =>
    src1.interp s p (fun a s =>
    dst.interp s p (fun idx s =>
      s.setAvxMasked dst mask n.toLaneWidth (BitVec.permute2 n.toLaneWidth idx a b) p next)))
  | .vperm2i128 dst src1 src2 imm =>
    src2.interp s p (fun b s =>
    src1.interp s p (fun a s =>
      s.setAvx dst (a.permute2Halves b ((imm.interp! p).toBitVec.take 8)) p next))

  ------------------------------------------------------------------------------
  -- Cryptography (SHA)
  ------------------------------------------------------------------------------
  | .sha256rnds2 dst src =>
    src.interp s p (checkAlign := true) (fun abef s =>
    dst.interp s p (fun cdgh s =>
      let wk := s.zmms.get (AvxReg.xmm .mm0)
      s.setAvxLegacy dst (Sha256.rounds2 cdgh abef wk) p next))
  | .sha256msg1 dst src =>
    src.interp s p (checkAlign := true) (fun w4 s =>
    dst.interp s p (fun w0123 s =>
      s.setAvxLegacy dst (Sha256.msg1 w0123 w4) p next))
  | .sha256msg2 dst src =>
    src.interp s p (checkAlign := true) (fun w s =>
    dst.interp s p (fun sums s =>
      s.setAvxLegacy dst (Sha256.msg2 sums w) p next))

  ------------------------------------------------------------------------------
  -- Galois field operations
  ------------------------------------------------------------------------------
  | .pclmulqdq dst src imm =>
    src.interp s p (checkAlign := true) (fun b s =>
    dst.interp s p (fun a s =>
      s.setAvxLegacy dst (a.clmulQwords b ((imm.interp! p).toBitVec.take 8)) p next))
  | .vpclmulqdq dst src1 src2 imm =>
    src2.interp s p (fun b s =>
    src1.interp s p (fun a s =>
      s.setAvx dst (a.clmulQwords b ((imm.interp! p).toBitVec.take 8)) p next))

  ------------------------------------------------------------------------------
  -- Floating point (x87) and SIMD state management instructions
  ------------------------------------------------------------------------------
  | .vzeroupper => next { s with zmms := s.zmms.zeroUpper }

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

open Kraken (Layout WellFormedLayout)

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

def Executable.directivesFromLabel (e : Executable) (l : Label) : List (Kraken.Sized Directive) :=
  e.program.dropWhile (·.directive != .label l)

def Executable.step (e : Executable) (s : MachineState) (ret : MachineState → Effects) : Effects :=
  let := e.labels
  Directives.interp (e.directivesAtAddress s.pc) s.data s.pc (fun pc s => ret ⟨s, pc⟩)

-- -- Concrete evaluators for expedient testing

partial def Executable.eval (e : Executable) (s : MachineState) (until_ : MachineState → Bool) : Except String (MachineState) :=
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
  let h := hash prog;
  let layout : Layout prog := {
    start := h.toInt64<<<16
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
