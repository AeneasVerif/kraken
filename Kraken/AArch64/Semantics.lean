module

public import Kraken.AArch64.Syntax
meta import Kraken.AArch64.Syntax
import Kraken.Attribute
public import Kraken.BitVec
meta import Kraken.BitVec
public import Kraken.Effects
meta import Kraken.Effects
public import Kraken.Mem
meta import Kraken.Mem
meta import Lean.Elab.Deriving.ToExpr

namespace Kraken.AArch64

@[expose] public section

-- injective coercions only
attribute [-instance] BitVec.instNatCast
attribute [-instance] BitVec.instIntCast
instance : Coe Bool Nat where coe := Bool.toNat

attribute [kstep]
  BitVec.unsigned
  BitVec.ofInt_add
  BitVec.ofInt_toInt
  BitVec.signed
  BitVec.truncate

namespace RegOrSp
@[kstep] def base {w} (r : RegOrSp w) : XRegOrSp := match r with
  | .low r _ => r
end RegOrSp

namespace RegOrZr
@[kstep] def base {w} (r : RegOrZr w) : XRegOrXzr := match r with
  | .low r _ => r
end RegOrZr

structure Reg64s where
  X0 : UInt64 := 0
  X1 : UInt64 := 0
  X2 : UInt64 := 0
  X3 : UInt64 := 0
  X4 : UInt64 := 0
  X5 : UInt64 := 0
  X6 : UInt64 := 0
  X7 : UInt64 := 0
  X8 : UInt64 := 0
  X9 : UInt64 := 0
  X10 : UInt64 := 0
  X11 : UInt64 := 0
  X12 : UInt64 := 0
  X13 : UInt64 := 0
  X14 : UInt64 := 0
  X15 : UInt64 := 0
  X16 : UInt64 := 0
  X17 : UInt64 := 0
  X18 : UInt64 := 0
  X19 : UInt64 := 0
  X20 : UInt64 := 0
  X21 : UInt64 := 0
  X22 : UInt64 := 0
  X23 : UInt64 := 0
  X24 : UInt64 := 0
  X25 : UInt64 := 0
  X26 : UInt64 := 0
  X27 : UInt64 := 0
  X28 : UInt64 := 0
  X29 : UInt64 := 0
  X30 : UInt64 := 0
  SP : UInt64 := 0
  deriving Repr, BEq, DecidableEq, Hashable

@[kstep] def Reg64s.getXReg (s : Reg64s) (r : XReg) := match r with
  |  .X0 =>  s.X0 |  .X1 =>  s.X1 |  .X2 =>  s.X2 |  .X3 =>  s.X3
  |  .X4 =>  s.X4 |  .X5 =>  s.X5 |  .X6 =>  s.X6 |  .X7 =>  s.X7
  |  .X8 =>  s.X8 |  .X9 =>  s.X9 | .X10 => s.X10 | .X11 => s.X11
  | .X12 => s.X12 | .X13 => s.X13 | .X14 => s.X14 | .X15 => s.X15
  | .X16 => s.X16 | .X17 => s.X17 | .X18 => s.X18 | .X19 => s.X19
  | .X20 => s.X20 | .X21 => s.X21 | .X22 => s.X22 | .X23 => s.X23
  | .X24 => s.X24 | .X25 => s.X25 | .X26 => s.X26 | .X27 => s.X27
  | .X28 => s.X28 | .X29 => s.X29 | .X30 => s.X30

@[kstep] def Reg64s.getRegOrSp64 (s : Reg64s) (r : XRegOrSp) : RegWidth.W64.type := UInt64.toBitVec (match r with
  | .reg r => s.getXReg r
  | .SP => s.SP )

@[kstep] def Reg64s.getRegOrZr64 (s : Reg64s) (r : XRegOrXzr) : RegWidth.W64.type := UInt64.toBitVec (match r with
  | .reg r => s.getXReg r
  | .XZR => 0 ) -- Reads from XZR return constant 0.

@[kstep] def Reg64s.setXReg (regs : Reg64s) (r : XReg) (v : RegWidth.W64.type) : Reg64s :=
  let v := UInt64.ofBitVec v
  match r with
  |  .X0 => { regs with  X0 := v } |  .X1 => { regs with  X1 := v }
  |  .X2 => { regs with  X2 := v } |  .X3 => { regs with  X3 := v }
  |  .X4 => { regs with  X4 := v } |  .X5 => { regs with  X5 := v }
  |  .X6 => { regs with  X6 := v } |  .X7 => { regs with  X7 := v }
  |  .X8 => { regs with  X8 := v } |  .X9 => { regs with  X9 := v }
  | .X10 => { regs with X10 := v } | .X11 => { regs with X11 := v }
  | .X12 => { regs with X12 := v } | .X13 => { regs with X13 := v }
  | .X14 => { regs with X14 := v } | .X15 => { regs with X15 := v }
  | .X16 => { regs with X16 := v } | .X17 => { regs with X17 := v }
  | .X18 => { regs with X18 := v } | .X19 => { regs with X19 := v }
  | .X20 => { regs with X20 := v } | .X21 => { regs with X21 := v }
  | .X22 => { regs with X22 := v } | .X23 => { regs with X23 := v }
  | .X24 => { regs with X24 := v } | .X25 => { regs with X25 := v }
  | .X26 => { regs with X26 := v } | .X27 => { regs with X27 := v }
  | .X28 => { regs with X28 := v } | .X29 => { regs with X29 := v }
  | .X30 => { regs with X30 := v }

@[kstep] def Reg64s.setRegOrSp64 (regs : Reg64s) (r : XRegOrSp) (v : RegWidth.W64.type) : Reg64s :=
  match r with
  | .reg r => regs.setXReg r v
  | .SP => { regs with SP := UInt64.ofBitVec v }

@[kstep] def Reg64s.setRegOrZr64 (regs : Reg64s) (r : XRegOrXzr) (v : RegWidth.W64.type) : Reg64s :=
  match r with
  | .reg r => regs.setXReg r v
  | .XZR => regs -- Writes to XZR are dropped.

@[kstep] def Reg64s.getRegOrSp (s : Reg64s) {w} (r : RegOrSp w) : w.type :=
  (s.getRegOrSp64 r.base).take w.bits

@[kstep] def Reg64s.getRegOrZr (s : Reg64s) {w} (r : RegOrZr w) : w.type :=
  (s.getRegOrZr64 r.base).take w.bits

@[kstep] def Reg64s.setRegOrSp (s : Reg64s) {w} (r : RegOrSp w) (v : w.type) : Reg64s := match r with
  | .low r .W64 => s.setRegOrSp64 r v
  | .low r .W32 => s.setRegOrSp64 r (v.zeroExtend _)

@[kstep] def Reg64s.setRegOrZr (s : Reg64s) {w} (r : RegOrZr w) (v : w.type) : Reg64s := match r with
  | .low r .W64 => s.setRegOrZr64 r v
  | .low r .W32 => s.setRegOrZr64 r (v.zeroExtend _)

structure StatusFlags where
  n : Bool
  z : Bool
  c : Bool
  v : Bool
  deriving Repr, BEq, DecidableEq, Hashable

structure MachineData where -- does not include code or program position
  regs : Reg64s := {}
  status : StatusFlags := .mk false false false false
  dmem : DataMem := ∅
  deriving Repr, BEq, DecidableEq

open Kraken (NondetSupportingType require_access)

instance : NondetSupportingType StatusFlags where
  from_hash h := let h := h.toBitVec; (.mk h[0] h[1] h[2] h[3])

abbrev MachineState := Kraken.MachineState MachineData

abbrev Effects := Kraken.Effects MachineData
export Kraken.Effects (unimplemented nonmem_load nonmem_store undefined require_read_access require_write_access require_exec_access)

-- the unused `Std.Rco Int64` argument and the unmodified `MachineData` return
-- value are present for uniformity with RegOrMem.interp
def RegOrSp.interp {w} (r : RegOrSp w) (s : MachineData) (_ : Std.Rco Int64)
  (ret : w.type → MachineData → Effects) : Effects :=
  ret (s.regs.getRegOrSp r) s

def RegOrZr.interp {w} (r : RegOrZr w) (s : MachineData) (_ : Std.Rco Int64)
  (ret : w.type → MachineData → Effects) : Effects :=
  ret (s.regs.getRegOrZr r) s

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
  (s : MachineData) (addr : BitVec 64) (w : MemWidth)
  (ret : w.type → MachineData → Effects) : Effects :=
  s.loadBytes addr w.bytes (fun bs s => ret (.ofBytes _ bs) s)

def MachineData.storeBytes
  (s : MachineData) (addr : BitVec 64) (bs : List UInt8)
  (ret : MachineData → Effects) : Effects :=
  Kraken.Effects.storeBytes s.dmem addr bs (fun dmem => ret { s with dmem })

def MachineData.store (s : MachineData) (addr : BitVec 64) {w : MemWidth} (v : w.type) (ret : MachineData → Effects) : Effects :=
  s.storeBytes addr (v.toBytes w.bytes) ret

open Kraken (Labels label!)
@[kstep] def ConstExpr.interp! [Labels] : ConstExpr → Std.Rco Int64 → Int64
  | .label l, _ => label! l
  | .int64 i, _ => i
  | .after_current_instruction, r => r.upper
  | .add e1 e2, p => e1.interp! p + e2.interp! p
  | .sub e1 e2, p => e1.interp! p - e2.interp! p
  | .pg_hi21 e, p =>
    let val := BitVec.ofInt 64 (Int64.toInt (e.interp! p))
    let page := val &&& ~~~0xFFF#64
    Int64.ofNat page.toNat
  | .lo12 e, p =>
    let val := BitVec.ofInt 64 (Int64.toInt (e.interp! p))
    let lo := val &&& 0xFFF#64
    Int64.ofNat lo.toNat

@[kstep] def ConstExpr.evalBranchTarget [Labels] (target : ConstExpr) (p : Std.Rco Int64) : Int64 :=
  match target with
  | .int64 imm => p.lower + imm
  | _ => target.interp! p

@[kstep] def _root_.BitVec.apply_extend (v : BitVec 64) (ext : Extend) :=
  let extended := match ext.type with
               | .UXTB => (v.take MemWidth.W8.bits).unsigned
               | .SXTB => (v.take MemWidth.W8.bits).signed
               | .UXTH => (v.take MemWidth.W16.bits).unsigned
               | .SXTH => (v.take MemWidth.W16.bits).signed
               | .UXTW => (v.take MemWidth.W32.bits).unsigned
               | .SXTW => (v.take MemWidth.W32.bits).signed
               | .UXTX => v.unsigned
               | .SXTX => v.signed
  let shifted := match ext.amount with
                 | .E0 => extended
                 | .E1 => extended <<< 1
                 | .E2 => extended <<< 2
                 | .E3 => extended <<< 3
                 | .E4 => extended <<< 4
  shifted

@[kstep] def _root_.BitVec.apply_mem_extend (v : BitVec 64) (ext : MemExtend) :=
  let extended := match ext.type with
               | .UXTW => (v.take MemWidth.W32.bits).unsigned
               | .SXTW => (v.take MemWidth.W32.bits).signed
               | .UXTX => v.unsigned
               | .SXTX => v.signed
  let shifted := match ext.amount with
                 | .E0 => extended
                 | .E1 => extended <<< 1
                 | .E2 => extended <<< 2
                 | .E3 => extended <<< 3
  shifted

@[kstep] def ExtRegExpr.interp (er : ExtRegExpr) (s : Reg64s) (_ : Std.Rco Int64) :=
  (s.getRegOrZr64 er.reg.reg.base).apply_extend er.ext

@[kstep] def MemExtRegExpr.interp (er : MemExtRegExpr) (s : Reg64s) (_ : Std.Rco Int64) :=
  (s.getRegOrZr64 er.reg.reg.base).apply_mem_extend er.ext

@[kstep] def ExtOrImmReg.interp [Labels] {w : RegWidth} (expr : ExtOrImmReg) (s : Reg64s) (p : Std.Rco Int64) : w.type :=
  match expr with
  | .ext e =>
    BitVec.ofInt w.bits (e.interp s p)
  | .imm i =>
    let imm := Int64.toInt (i.imm.interp! p)
    match i.shift with
    | .S0 => BitVec.ofInt w.bits (imm)
    | .S12 => BitVec.ofInt w.bits (imm <<< 12)

@[kstep] def ShiftRegExpr.interp {w} (expr : ShiftRegExpr w) (s : Reg64s) (_ : Std.Rco Int64) : w.type :=
  let base := s.getRegOrZr expr.reg
  let amount := (Int64.toInt expr.amount).toNat
  match expr.shift with
  | .LSL => base <<< amount
  | .LSR => base.ushiftRight amount
  | .ASR => base.sshiftRight amount
  | .ROR => base.rotateRight amount

@[kstep] def AddrExpr.eval [Labels] (mem : AddrExpr) (s : MachineData) (p : Std.Rco Int64) : BitVec 64 × MachineData :=
  let base := (s.regs.getRegOrSp mem.base).signed
  match mem.off with
  | .reg r =>
    let off := r.interp s.regs p
    (BitVec.ofInt 64 (base + off), s)
  | .imm i =>
    let off := Int64.toInt (i.imm.interp! p)
    let addr := match i.index with
      | some .Post => BitVec.ofInt 64 base
      | _ => BitVec.ofInt 64 (base + off)
    let s' := match i.index with
      | some _ => { s with regs := s.regs.setRegOrSp mem.base (BitVec.ofInt 64 (base + off)) }
      | none => s
    (addr, s')

-- AArch64 mandates 16-byte alignment when accessing memory through SP.
@[kstep] def AddrExpr.checkSPAlignment (mem : AddrExpr) (s : MachineData) (ok : Unit → Effects) : Effects :=
  match mem.base with
  | .SP =>
    if s.regs.getRegOrSp .SP % 16#64 != 0#64 then
      .unaligned_sp (s.regs.getRegOrSp .SP)
    else
      ok ()
  | _ => ok ()

@[kstep] def AddrExpr.interpLoad [Labels] {w : MemWidth} (mem : AddrExpr) (s : MachineData) (p : Std.Rco Int64) (ret : w.type → MachineData → Effects) :=
  mem.checkSPAlignment s (fun _unit =>
    let (addr, s') := mem.eval s p
    s'.load addr w ret)

@[kstep] def AddrExpr.interpStore [Labels] {w : MemWidth} (mem : AddrExpr) (s : MachineData) (p : Std.Rco Int64)
    (val : w.type) (next : MachineData → Effects) : Effects :=
  mem.checkSPAlignment s (fun _unit =>
    let (addr, s') := mem.eval s p
    s'.store addr (w := w) val next)

@[kstep] def UnscaledAddrExpr.eval [Labels] (mem : UnscaledAddrExpr) (s : MachineData) (p : Std.Rco Int64) : BitVec 64 :=
  let base := (s.regs.getRegOrSp mem.base).signed
  let off := Int64.toInt (mem.imm.interp! p)
  BitVec.ofInt 64 (base + off)

-- AArch64 mandates 16-byte alignment when accessing memory through SP.
@[kstep] def UnscaledAddrExpr.checkSPAlignment (mem : UnscaledAddrExpr) (s : MachineData) (ok : Unit → Effects) : Effects :=
  match mem.base with
  | .SP =>
    if s.regs.getRegOrSp .SP % 16#64 != 0#64 then
      .unaligned_sp (s.regs.getRegOrSp .SP)
    else
      ok ()
  | _ => ok ()

@[kstep] def UnscaledAddrExpr.interpLoad [Labels] {w : MemWidth} (mem : UnscaledAddrExpr) (s : MachineData) (p : Std.Rco Int64) (ret : w.type → MachineData → Effects) :=
  mem.checkSPAlignment s (fun _unit =>
    let addr := mem.eval s p
    s.load addr w ret)

@[kstep] def UnscaledAddrExpr.interpStore [Labels] {w : MemWidth} (mem : UnscaledAddrExpr) (s : MachineData) (p : Std.Rco Int64)
    (val : w.type) (next : MachineData → Effects) : Effects :=
  mem.checkSPAlignment s (fun _unit =>
    let addr := mem.eval s p
    s.store addr (w := w) val next)

@[kstep] def Literal.interpLoad [Labels] {w : MemWidth} (expr : Literal) (s : MachineData) (p : Std.Rco Int64) (ret : w.type → MachineData → Effects) : Effects :=
  match expr with
  | .addr addr_expr => -- Load from address.
    let addr_val := label! addr_expr.label
    let addr := BitVec.ofInt 64 (Int64.toInt addr_val)
    s.load addr w ret
  | .pool litpool_expr => -- Bypass loading and return value directly.
    let val := litpool_expr.expr.interp! p
    let val_bv : w.type := BitVec.ofInt w.bits (Int64.toInt val)
    ret val_bv s

@[kstep] def AddrOrLit.interpLoad [Labels] {w : MemWidth} (expr : AddrOrLit) (s : MachineData) (p : Std.Rco Int64) (ret : w.type → MachineData → Effects) :=
  match expr with
  | .addr addr_expr => addr_expr.interpLoad s p ret
  | .lit lit_expr => lit_expr.interpLoad s p ret

@[kstep] def MachineData.setRegOrSp (s : MachineData) {w} (r : RegOrSp w) (v : w.type) (ret : MachineData → Effects) : Effects :=
  ret { s with regs := s.regs.setRegOrSp r v }

@[kstep] def MachineData.setRegOrZr (s : MachineData) {w} (r : RegOrZr w) (v : w.type) (ret : MachineData → Effects) : Effects :=
  ret { s with regs := s.regs.setRegOrZr r v }

@[kstep, simp] def CondCode.interp (cc : CondCode) (s : StatusFlags) : Bool := match cc with
  | .EQ => s.z
  | .NE => !s.z
  | .CS => s.c
  | .CC => !s.c
  | .MI => s.n
  | .PL => !s.n
  | .VS => s.v
  | .VC => !s.v
  | .HI => s.c && !s.z
  | .LS => !s.c || s.z
  | .GE => s.n == s.v
  | .LT => s.n != s.v
  | .GT => !s.z && s.n == s.v
  | .LE => s.z || s.n != s.v
  | .AL => true
  | .NV => true -- NV ("never") behaves the same as AL ("always") on AArch64

structure StatusFlags.from_result.Remaining where
  c : Bool
  v : Bool
  deriving Repr, BEq, DecidableEq

@[kstep, simp] def StatusFlags.from_result {w} (result : BitVec w) (f : from_result.Remaining) : StatusFlags :=
  { n := result.msb
    z := result == BitVec.zero _
    c := f.c
    v := f.v }

@[kstep, simp] def StatusFlags.adds {w} (res val1 val2 : BitVec w) : StatusFlags :=
  StatusFlags.from_result res {
    c := res.unsigned != val1.unsigned + val2.unsigned
    v := res.signed != val1.signed + val2.signed }

@[kstep, simp] def StatusFlags.subs {w} (res val1 val2 : BitVec w) : StatusFlags :=
  StatusFlags.from_result res {
    c := res.unsigned == val1.unsigned - val2.unsigned
    v := res.signed != val1.signed - val2.signed }

def StatusFlags.ofNat (nzcv : Nat) : StatusFlags :=
  { n := (nzcv &&& 8) != 0
    z := (nzcv &&& 4) != 0
    c := (nzcv &&& 2) != 0
    v := (nzcv &&& 1) != 0 }

@[kstep, simp] def maskOfLen {w : RegWidth} (len : Nat) : w.type :=
  if len >= w.bits then
    ~~~(0 : w.type)
  else
    ((1 : w.type) <<< len) - 1

@[kstep, simp] def evalUBFM {w : RegWidth} (src : w.type) (immr imms : Nat) : w.type :=
  let immr := immr % w.bits
  let imms := imms % w.bits
  if imms >= immr then
    let len := imms - immr + 1
    let field := (src >>> immr).take len
    field.zeroExtend w.bits
  else
    let len := imms + 1
    let pos := w.bits - immr
    let field := src.take len
    (field.zeroExtend w.bits) <<< pos

@[kstep, simp] def evalSBFM {w : RegWidth} (src : w.type) (immr imms : Nat) : w.type :=
  let immr := immr % w.bits
  let imms := imms % w.bits
  if imms >= immr then
    let len := imms - immr + 1
    let field := (src >>> immr).take len
    field.signExtend w.bits
  else
    let len := imms + 1
    let pos := w.bits - immr
    let field := src.take len
    (field.signExtend (w.bits - pos)).zeroExtend w.bits <<< pos

@[kstep, simp] def evalBFM {w : RegWidth} (dst src : w.type) (immr imms : Nat) : w.type :=
  let immr := immr % w.bits
  let imms := imms % w.bits
  if imms >= immr then
    let len := imms - immr + 1
    let mask : w.type := maskOfLen (w := w) len
    let field := (src >>> immr) &&& mask
    (dst &&& ~~~mask) ||| field
  else
    let len := imms + 1
    let pos := w.bits - immr
    let mask : w.type := (maskOfLen (w := w) len) <<< pos
    let field : w.type := (src &&& maskOfLen (w := w) len) <<< pos
    (dst &&& ~~~mask) ||| field

@[kstep] def Operation.interp [Labels]
  {w} (i : Operation w) (p : Std.Rco Int64) (s : MachineData)
  (next : MachineData → Effects) (jmp : Int64 → MachineData → Effects) : Effects :=
  (fun
      (ldrZext32 : ∀ {α : Type} (mw : MemWidth),
        (α → MachineData → Std.Rco Int64 → (mw.type → MachineData → Effects) → Effects) →
        RegOrZr .W32 → α → Effects)
      (ldrSext : ∀ {α : Type} {rw : RegWidth} (mw : MemWidth),
        (α → MachineData → Std.Rco Int64 → (mw.type → MachineData → Effects) → Effects) →
        RegOrZr rw → α → Effects)
      (strTrunc : ∀ {α : Type} (mw : MemWidth),
        (α → MachineData → Std.Rco Int64 → mw.type → (MachineData → Effects) → Effects) →
        RegOrZr .W32 → α → Effects)
      (aluSp : ∀ {w : RegWidth},
        (w.type → w.type → w.type) → RegOrSp w → RegOrSp w → ExtOrImmReg → Effects)
      (aluZr : ∀ {w : RegWidth},
        (w.type → w.type → w.type) → RegOrZr w → RegOrZr w → ShiftRegExpr w → Effects)
      (alusSp : ∀ {w : RegWidth},
        (w.type → w.type → w.type) → (w.type → w.type → w.type → StatusFlags) →
        RegOrZr w → RegOrSp w → ExtOrImmReg → Effects)
      (alusZr : ∀ {w : RegWidth},
        (w.type → w.type → w.type) → (w.type → w.type → w.type → StatusFlags) →
        RegOrZr w → RegOrZr w → ShiftRegExpr w → Effects)
      (logicImm : ∀ {w : RegWidth},
        (w.type → w.type → w.type) → RegOrSp w → RegOrZr w → ConstExpr → Effects)
      (logicsZr : ∀ {w : RegWidth},
        (w.type → w.type → w.type) → RegOrZr w → RegOrZr w → ShiftRegExpr w → Effects)
      (maddl : (Int → Int → Int) → (BitVec 32 → Int) → (BitVec 64 → Int) →
        RegOrZr .W64 → RegOrZr .W32 → RegOrZr .W32 → RegOrZr .W64 → Effects)
      (shiftV : ∀ {w : RegWidth},
        (w.type → Nat → w.type) → RegOrZr w → RegOrZr w → RegOrZr w → Effects)
      (csel : ∀ {w : RegWidth},
        (w.type → w.type) → RegOrZr w → RegOrZr w → RegOrZr w → CondCode → Effects)
      (ccmp : ∀ {w : RegWidth},
        (w.type → w.type → w.type) → (w.type → w.type → w.type → StatusFlags) →
        RegOrZr w → w.type → Nat → CondCode → Effects) =>
    match (generalizing := false) (motive := Operation w → Effects) i with
    -- 1. Loads & Stores
    | .LDR dst src => src.interpLoad s p fun val s => s.setRegOrZr dst val next
    | .STR src dst => dst.interpStore s p (s.regs.getRegOrZr src) next
    | .LDUR dst src => src.interpLoad s p fun val s => s.setRegOrZr dst val next
    | .STUR src dst => dst.interpStore s p (s.regs.getRegOrZr src) next
    | .LDP dst1 dst2 src =>
      src.checkSPAlignment s fun _unit =>
        let (addr, s') := src.eval s p
        s'.load addr w fun val1 s'' =>
          s''.load (addr + w.bytesv) w fun val2 s''' =>
            s'''.setRegOrZr dst1 val1 fun s'''' => s''''.setRegOrZr dst2 val2 next
    | .STP src1 src2 dst =>
      dst.checkSPAlignment s fun _unit =>
        let val1 := s.regs.getRegOrZr src1
        let val2 := s.regs.getRegOrZr src2
        let (addr, s') := dst.eval s p
        s'.store addr val1 fun s'' => s''.store (addr + w.bytesv) val2 next
    | .LDRB dst src => ldrZext32 .W8 AddrExpr.interpLoad dst src
    | .LDURB dst src => ldrZext32 .W8 UnscaledAddrExpr.interpLoad dst src
    | .STRB src dst => strTrunc .W8 AddrExpr.interpStore src dst
    | .STURB src dst => strTrunc .W8 UnscaledAddrExpr.interpStore src dst
    | .LDRSB dst src => ldrSext .W8 AddrExpr.interpLoad dst src
    | .LDURSB dst src => ldrSext .W8 UnscaledAddrExpr.interpLoad dst src
    | .LDRH dst src => ldrZext32 .W16 AddrExpr.interpLoad dst src
    | .LDURH dst src => ldrZext32 .W16 UnscaledAddrExpr.interpLoad dst src
    | .STRH src dst => strTrunc .W16 AddrExpr.interpStore src dst
    | .STURH src dst => strTrunc .W16 UnscaledAddrExpr.interpStore src dst
    | .LDRSH dst src => ldrSext .W16 AddrExpr.interpLoad dst src
    | .LDURSH dst src => ldrSext .W16 UnscaledAddrExpr.interpLoad dst src
    | .LDRSW dst src => ldrSext .W32 AddrOrLit.interpLoad dst src
    | .LDURSW dst src => ldrSext .W32 UnscaledAddrExpr.interpLoad dst src
    | .LDPSW dst1 dst2 src =>
      src.checkSPAlignment s fun _unit =>
        let (addr, s') := src.eval s p
        s'.load addr .W32 fun val1 s'' =>
          s''.load (addr + MemWidth.W32.bytesv) .W32 fun val2 s''' =>
            s'''.setRegOrZr dst1 (val1.signExtend RegWidth.W64.bits) fun s'''' =>
              s''''.setRegOrZr dst2 (val2.signExtend RegWidth.W64.bits) next
    -- 2. Arithmetic (Add / Sub / Carry / Mul / Div)
    | .ADD_e dst s1 s2 => aluSp (· + ·) dst s1 s2
    | .ADD_s dst s1 s2 => aluZr (· + ·) dst s1 s2
    | .ADDS_e dst s1 s2 => alusSp (· + ·) StatusFlags.adds dst s1 s2
    | .ADDS_s dst s1 s2 => alusZr (· + ·) StatusFlags.adds dst s1 s2
    | .SUB_e dst s1 s2 => aluSp (· - ·) dst s1 s2
    | .SUB_s dst s1 s2 => aluZr (· - ·) dst s1 s2
    | .SUBS_e dst s1 s2 => alusSp (· - ·) StatusFlags.subs dst s1 s2
    | .SUBS_s dst s1 s2 => alusZr (· - ·) StatusFlags.subs dst s1 s2
    | .ADC dst src1 src2 =>
      let carry : w.type := s.status.c
      s.setRegOrZr dst (s.regs.getRegOrZr src1 + s.regs.getRegOrZr src2 + carry) next
    | .ADCS dst src1 src2 =>
      let val1 := s.regs.getRegOrZr src1
      let val2 := s.regs.getRegOrZr src2
      let carry : w.type := s.status.c
      let res := val1 + val2 + carry
      let carry_int : Int := if s.status.c then 1 else 0
      let status := StatusFlags.from_result res {
        c := res.unsigned != val1.unsigned + val2.unsigned + carry_int
        v := res.signed != val1.signed + val2.signed + carry_int }
      { s with status }.setRegOrZr dst res next
    | .SBC dst src1 src2 =>
      let borrow : w.type := !s.status.c
      s.setRegOrZr dst (s.regs.getRegOrZr src1 - s.regs.getRegOrZr src2 - borrow) next
    | .SBCS dst src1 src2 =>
      let val1 := s.regs.getRegOrZr src1
      let val2 := s.regs.getRegOrZr src2
      let borrow : w.type := !s.status.c
      let res := val1 - val2 - borrow
      let borrow_int : Int := if s.status.c then 0 else 1
      let status := StatusFlags.from_result res {
        c := val1.unsigned >= val2.unsigned + borrow_int
        v := res.signed != val1.signed - val2.signed - borrow_int }
      { s with status }.setRegOrZr dst res next
    | .SDIV dst src1 src2 =>
      let val1 := s.regs.getRegOrZr src1
      let val2 := s.regs.getRegOrZr src2
      s.setRegOrZr dst (if val2 == 0 then (0 : w.type) else val1.sdiv val2) next
    | .UDIV dst src1 src2 =>
      let val1 := s.regs.getRegOrZr src1
      let val2 := s.regs.getRegOrZr src2
      s.setRegOrZr dst (if val2 == 0 then (0 : w.type) else val1 / val2) next
    | .MADD dst s1 s2 s3 =>
      s.setRegOrZr dst (s.regs.getRegOrZr s1 * s.regs.getRegOrZr s2 + s.regs.getRegOrZr s3) next
    | .MSUB dst s1 s2 s3 =>
      s.setRegOrZr dst (s.regs.getRegOrZr s3 - s.regs.getRegOrZr s1 * s.regs.getRegOrZr s2) next
    | .SMULH dst src1 src2 =>
      let prod := (s.regs.getRegOrZr src1).signed * (s.regs.getRegOrZr src2).signed
      let res := (BitVec.ofInt (RegWidth.W64.bits + RegWidth.W64.bits) prod).extractLsb'
        RegWidth.W64.bits RegWidth.W64.bits
      s.setRegOrZr dst res next
    | .UMULH dst src1 src2 =>
      let prod := (s.regs.getRegOrZr src1).unsigned * (s.regs.getRegOrZr src2).unsigned
      let res := (BitVec.ofInt (RegWidth.W64.bits + RegWidth.W64.bits) prod).extractLsb'
        RegWidth.W64.bits RegWidth.W64.bits
      s.setRegOrZr dst res next
    | .SMADDL dst s1 s2 s3 => maddl (· + ·) BitVec.signed BitVec.signed dst s1 s2 s3
    | .UMADDL dst s1 s2 s3 => maddl (· + ·) BitVec.unsigned BitVec.unsigned dst s1 s2 s3
    | .SMSUBL dst s1 s2 s3 => maddl (fun p v3 => v3 - p) BitVec.signed BitVec.signed dst s1 s2 s3
    | .UMSUBL dst s1 s2 s3 =>
      maddl (fun p v3 => v3 - p) BitVec.unsigned BitVec.unsigned dst s1 s2 s3
    -- 3. Logical & Bitwise
    | .AND_i dst s1 imm => logicImm (· &&& ·) dst s1 imm
    | .AND_s dst s1 s2 => aluZr (· &&& ·) dst s1 s2
    | .ANDS_i dst src1 imm =>
      let val1 := s.regs.getRegOrZr src1
      let val2 := BitVec.ofInt w.bits (Int64.toInt (imm.interp! p))
      let res := val1 &&& val2
      let flags := StatusFlags.from_result res { c := false, v := false }
      { s with status := flags }.setRegOrZr dst res next
    | .ANDS_s dst s1 s2 => logicsZr (· &&& ·) dst s1 s2
    | .ORR_i dst s1 imm => logicImm (· ||| ·) dst s1 imm
    | .ORR_s dst s1 s2 => aluZr (· ||| ·) dst s1 s2
    | .ORN_s dst s1 s2 => aluZr (fun a b => a ||| ~~~b) dst s1 s2
    | .EOR_i dst s1 imm => logicImm (· ^^^ ·) dst s1 imm
    | .EOR_s dst s1 s2 => aluZr (· ^^^ ·) dst s1 s2
    | .EON_s dst s1 s2 => aluZr (fun a b => a ^^^ ~~~b) dst s1 s2
    | .BIC_s dst s1 s2 => aluZr (fun a b => a &&& ~~~b) dst s1 s2
    | .BICS_s dst s1 s2 => logicsZr (fun a b => a &&& ~~~b) dst s1 s2
    -- 4. Bitfield, Bit Manipulation, Move-Wide & Variable Shifts
    | .BFM dst src immr imms =>
      s.setRegOrZr dst (evalBFM (s.regs.getRegOrZr dst) (s.regs.getRegOrZr src) immr imms) next
    | .SBFM dst src immr imms =>
      s.setRegOrZr dst (evalSBFM (s.regs.getRegOrZr src) immr imms) next
    | .UBFM dst src immr imms =>
      s.setRegOrZr dst (evalUBFM (s.regs.getRegOrZr src) immr imms) next
    | .CLZ dst src =>
      let val := s.regs.getRegOrZr src
      s.setRegOrZr dst val.clz next
    | .CLS dst src =>
      let val := s.regs.getRegOrZr src
      s.setRegOrZr dst ((if val.msb then (~~~val).clz else val.clz) - 1#w.bits) next
    | .RBIT dst src => s.setRegOrZr dst (s.regs.getRegOrZr src).reverse next
    | .REV dst src =>
      let val := s.regs.getRegOrZr src
      let res : w.type := match w, val with
        | .W32, v =>
          let step1 := ((v &&& 0x00FF00FF#32) <<< 8) ||| ((v &&& 0xFF00FF00#32) >>> 8)
          ((step1 &&& 0x0000FFFF#32) <<< 16) ||| ((step1 &&& 0xFFFF0000#32) >>> 16)
        | .W64, v =>
          let step1 :=
            ((v &&& 0x00FF00FF00FF00FF#64) <<< 8) ||| ((v &&& 0xFF00FF00FF00FF00#64) >>> 8)
          let step2 := ((step1 &&& 0x0000FFFF0000FFFF#64) <<< 16) |||
            ((step1 &&& 0xFFFF0000FFFF0000#64) >>> 16)
          ((step2 &&& 0x00000000FFFFFFFF#64) <<< 32) |||
            ((step2 &&& 0xFFFFFFFF00000000#64) >>> 32)
      s.setRegOrZr dst res next
    | .REV16 dst src =>
      let val := s.regs.getRegOrZr src
      let res := ((val &&& 0x00FF00FF00FF00FF#w.bits) <<< 8) |||
        ((val &&& 0xFF00FF00FF00FF00#w.bits) >>> 8)
      s.setRegOrZr dst res next
    | .REV32 dst src =>
      let val := s.regs.getRegOrZr src
      let step1 :=
        ((val &&& 0x00FF00FF00FF00FF#64) <<< 8) ||| ((val &&& 0xFF00FF00FF00FF00#64) >>> 8)
      let res :=
        ((step1 &&& 0x0000FFFF0000FFFF#64) <<< 16) ||| ((step1 &&& 0xFFFF0000FFFF0000#64) >>> 16)
      s.setRegOrZr dst res next
    | .EXTR dst src1 src2 lsb =>
      let val1 := s.regs.getRegOrZr src1
      let val2 := s.regs.getRegOrZr src2
      let lsb := lsb % w.bits
      s.setRegOrZr dst (if lsb == 0 then val2 else (val1 <<< (w.bits - lsb)) ||| (val2 >>> lsb))
        next
    | .MOVZ dst imm shift =>
      let val16 := (BitVec.ofInt w.bits (Int64.toInt (imm.interp! p))) &&& 0xFFFF#w.bits
      s.setRegOrZr dst (val16 <<< shift.toNat) next
    | .MOVK dst imm shift =>
      let oldVal := s.regs.getRegOrZr dst
      let mask := ~~~(0xFFFF#w.bits <<< shift.toNat)
      let val16 := (BitVec.ofInt w.bits (Int64.toInt (imm.interp! p))) &&& 0xFFFF#w.bits
      s.setRegOrZr dst ((oldVal &&& mask) ||| (val16 <<< shift.toNat)) next
    | .MOVN dst imm shift =>
      let val16 := (BitVec.ofInt w.bits (Int64.toInt (imm.interp! p))) &&& 0xFFFF#w.bits
      s.setRegOrZr dst (~~~(val16 <<< shift.toNat)) next
    | .LSLV dst s1 s2 => shiftV (· <<< ·) dst s1 s2
    | .LSRV dst s1 s2 => shiftV BitVec.ushiftRight dst s1 s2
    | .ASRV dst s1 s2 => shiftV BitVec.sshiftRight dst s1 s2
    | .RORV dst s1 s2 => shiftV BitVec.rotateRight dst s1 s2
    -- 5. Conditional Select & Conditional Compare
    | .CSEL dst s1 s2 cond => csel (fun x => x) dst s1 s2 cond
    | .CSINC dst s1 s2 cond => csel (· + 1#w.bits) dst s1 s2 cond
    | .CSINV dst s1 s2 cond => csel (~~~·) dst s1 s2 cond
    | .CSNEG dst s1 s2 cond => csel (-·) dst s1 s2 cond
    | .CCMP_reg s1 s2 nzcv cond =>
      ccmp (· - ·) StatusFlags.subs s1 (s.regs.getRegOrZr s2) nzcv cond
    | .CCMP_imm s1 imm nzcv cond =>
      ccmp (· - ·) StatusFlags.subs s1 (BitVec.ofNat w.bits imm) nzcv cond
    | .CCMN_reg s1 s2 nzcv cond =>
      ccmp (· + ·) StatusFlags.adds s1 (s.regs.getRegOrZr s2) nzcv cond
    | .CCMN_imm s1 imm nzcv cond =>
      ccmp (· + ·) StatusFlags.adds s1 (BitVec.ofNat w.bits imm) nzcv cond
    -- 6. PC-Relative Addressing, Control Flow & System Hints
    | .ADR dst target =>
      let val := match target with
        | .int64 imm => BitVec.ofInt 64 (Int64.toInt p.lower + Int64.toInt imm)
        | _ => BitVec.ofInt 64 (Int64.toInt (target.interp! p))
      s.setRegOrZr dst val next
    | .ADRP dst target =>
      let val := match target with
        | .int64 imm => BitVec.ofInt 64 (Int64.toInt p.lower + Int64.toInt imm)
        | _ => BitVec.ofInt 64 (Int64.toInt (target.interp! p))
      s.setRegOrZr dst (val &&& ~~~0xFFF#64) next
    | .B target => jmp (target.evalBranchTarget p) s
    | .B_cond cond target =>
      if cond.interp s.status then jmp (target.evalBranchTarget p) s else next s
    | .BL target =>
      s.setRegOrZr RegOrZr.X30 (BitVec.ofInt 64 (Int64.toInt p.upper)) fun s' =>
        jmp (target.evalBranchTarget p) s'
    | .BLR target =>
      let lr_val := BitVec.ofInt 64 (Int64.toInt p.upper)
      let target_val := Int64.ofInt (s.regs.getRegOrZr target).signed
      s.setRegOrZr RegOrZr.X30 lr_val fun s' => jmp target_val s'
    | .BR target => jmp (Int64.ofInt (s.regs.getRegOrZr target).signed) s
    | .RET target => jmp (Int64.ofInt (s.regs.getRegOrZr target).signed) s
    | .CBZ reg target =>
      let val := s.regs.getRegOrZr reg
      if val == 0 then jmp (target.evalBranchTarget p) s else next s
    | .CBNZ reg target =>
      let val := s.regs.getRegOrZr reg
      if val != 0 then jmp (target.evalBranchTarget p) s else next s
    | .TBZ reg bit target =>
      let val := s.regs.getRegOrZr reg
      if val.getLsbD bit == false then jmp (target.evalBranchTarget p) s
      else next s
    | .TBNZ reg bit target =>
      let val := s.regs.getRegOrZr reg
      if val.getLsbD bit == true then jmp (target.evalBranchTarget p) s
      else next s
    | .NOP => next s
    | .PRFM _ _ => next s
    -- A barrier orders a thread's accesses as other observers see them (`DMB`, `DSB`) or
    -- refetches its instructions (`ISB`); on one thread it does nothing, like `PRFM`.
    | .DMB _ | .DSB _ | .ISB => next s)
    (fun _ load dst src =>
      load src s p fun val s' => s'.setRegOrZr dst (val.zeroExtend RegWidth.W32.bits) next)
    (fun {_ rw} _ load dst src =>
      load src s p fun val s' => s'.setRegOrZr dst (val.signExtend rw.bits) next)
    (fun mw store src dst =>
      store dst s p ((s.regs.getRegOrZr src).take mw.bits) next)
    (fun op dst s1 s2 =>
      s.setRegOrSp dst (op (s.regs.getRegOrSp s1) (s2.interp s.regs p)) next)
    (fun op dst s1 s2 =>
      s.setRegOrZr dst (op (s.regs.getRegOrZr s1) (s2.interp s.regs p)) next)
    (fun op fl dst s1 s2 =>
      let val1 := s.regs.getRegOrSp s1
      let val2 := s2.interp s.regs p
      let res := op val1 val2
      { s with status := fl res val1 val2 }.setRegOrZr dst res next)
    (fun op fl dst s1 s2 =>
      let val1 := s.regs.getRegOrZr s1
      let val2 := s2.interp s.regs p
      let res := op val1 val2
      { s with status := fl res val1 val2 }.setRegOrZr dst res next)
    (fun {w} op dst s1 imm =>
      s.setRegOrSp dst
        (op (s.regs.getRegOrZr s1) (BitVec.ofInt w.bits (Int64.toInt (imm.interp! p)))) next)
    (fun op dst s1 s2 =>
      let res := op (s.regs.getRegOrZr s1) (s2.interp s.regs p)
      { s with status := StatusFlags.from_result res { c := false, v := false } }.setRegOrZr
        dst res next)
    (fun comb p32 p64 dst s1 s2 s3 =>
      let res := BitVec.ofInt RegWidth.W64.bits
        (comb (p32 (s.regs.getRegOrZr s1) * p32 (s.regs.getRegOrZr s2))
          (p64 (s.regs.getRegOrZr s3)))
      s.setRegOrZr dst res next)
    (fun {w} op dst s1 s2 =>
      s.setRegOrZr dst (op (s.regs.getRegOrZr s1) ((s.regs.getRegOrZr s2).toNat % w.bits)) next)
    (fun f dst s1 s2 cond =>
      let val := if cond.interp s.status then s.regs.getRegOrZr s1 else f (s.regs.getRegOrZr s2)
      s.setRegOrZr dst val next)
    (fun op fl s1 val2 nzcv cond =>
      let status' := if cond.interp s.status then
          let val1 := s.regs.getRegOrZr s1
          fl (op val1 val2) val1 val2
        else StatusFlags.ofNat nzcv
      next { s with status := status' })

@[kstep] def Instr.interp [Labels]
  (i : Instr) (s : MachineData) (p : Std.Rco Int64)
  (next : MachineData → Effects) (jmp : Int64 → MachineData → Effects) : Effects :=
  require_exec_access p (fun _unit =>
    Operation.interp (w := i.operation_size) i.operation p s next jmp)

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
    -- See comments in the X64 version
    if alignment == 0 then next s
    else if p.lower == p.upper then next s
    else match pad with
      | none => .unimplemented s!"Unimplemented: execution reached alignment padding with unspecified fill byte at {p.1}"
      | some _ => .unimplemented s!"Unimplemented: execution reached non-nop alignment padding at {p.1}"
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

theorem inert_of_size_zero {prog : Program} [layout : Layout prog] [Labels] {i : Nat}
    {d : Directive} (hd : prog[i]? = some d) (hz : layout.size i = 0) (s : MachineData)
    (p : Std.Rco Int64) (hp : p.lower = p.upper)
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

def Instr.fakeSize (_ : Instr) : Nat := 4

def Program.fakeLayout (prog : Program) : Executable :=
  let h := hash prog
  let layout : Layout prog := {
    start := h.toInt64 <<< 16
    instrSize i := match prog[i]? with
      | some (.instr instr) => instr.fakeSize
      | some (.nop (some sz)) => max 4 (((sz + 3) / 4) * 4)
      | _ => 4
    instrSize_pos i := by
      split
      · unfold Instr.fakeSize; omega
      · omega
      · omega
    alignSize i := match prog[i]? with
      | some (.align a _) => if a == 0 then 0 else ((hash (h, i)).toNat % a) * 4
      | _ => 0
  }
  layout.apply prog

abbrev eval (prog : Program) [layout : Layout prog] := Executable.eval prog.toExecutable

end

public meta section

deriving instance Lean.ToExpr for Reg64s
deriving instance Lean.ToExpr for StatusFlags

end

open Kraken (Labels label! Layout WellFormedLayout)

/-- info: Except.ok 58 -/
#guard_msgs in
#eval
  let prog := [
    .label "main",
    .instr ⟨.W64, .LDR .X1 (.addr { base := .SP, off := 0 })⟩,
    .instr ⟨.W64, .ADD_e .X1 .X1 0x10⟩,
    .instr ⟨.W64, .STR .X1 { base := .SP, off := 0 }⟩,
    .instr ⟨.W64, .LDR .X2 (.addr { base := .SP, off := 0 })⟩]
  let exe := Program.fakeLayout prog
  let := exe.labels
  let start := label! "main"
  let data : MachineData := { dmem := Mem.storeInt {} 0x100 8 42, regs := {SP := 0x100} }
  (Executable.eval exe {data, pc := start} (fun st => st.pc = exe.addrOf prog.length)).bind (fun s => .ok s.1.regs.X2)

/-- info: Except.ok (42, 264) -/
#guard_msgs in
#eval
  let prog := [
    .label "main",
    .instr ⟨.W64, .LDR .X1 (.addr { base := .SP, off := .imm { imm := 8, index := some .Pre } })⟩ ]
  let exe := Program.fakeLayout prog
  let := exe.labels
  let start := label! "main"
  let data : MachineData := { dmem := Mem.storeInt {} 0x108 8 42, regs := { SP := 0x100 } }
  (Executable.eval exe {data, pc := start} (fun st => st.pc = exe.addrOf prog.length)).bind (fun s => .ok (s.1.regs.X1, s.1.regs.SP))

/-- info: Except.ok (42, 264) -/
#guard_msgs in
#eval
  let prog := [
    .label "main",
    .instr ⟨.W64, .STR .X1 { base := .SP, off := .imm { imm := 8, index := some .Post } }⟩ ]
  let exe := Program.fakeLayout prog
  let := exe.labels
  let start := label! "main"
  let data : MachineData := { dmem := Mem.storeInt {} 0x100 8 0, regs := { SP := 0x100, X1 := 42 } }
  (Executable.eval exe {data, pc := start} (fun st => st.pc = exe.addrOf prog.length)).bind (fun s =>
    match Mem.loadInt s.1.dmem 0x100 8 with
    | some v => .ok (v, s.1.regs.SP)
    | none => .error "Memory store failed"
  )

end Kraken.AArch64
