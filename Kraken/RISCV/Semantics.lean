module

public import Kraken.RISCV.Syntax
meta import Kraken.RISCV.Syntax
import Kraken.Attribute
public import Kraken.Effects
meta import Kraken.Effects
public import Kraken.Mem
meta import Kraken.Mem
meta import Lean.Elab.Deriving.ToExpr

namespace Kraken.RISCV

@[expose] public section

-- Injective coercions only (matching AArch64/X64 Semantics)
attribute [-instance] BitVec.instNatCast
attribute [-instance] BitVec.instIntCast

/--
RISC-V general-purpose register file of literal bit-width `w` (`32` for RV32, `64` for RV64).
`x0` is omitted structurally so `x0 = 0` holds by construction without side invariants.
Uppercase field names `X1..X31` match AArch64 and avoid shadowing lowercase locals in `kprologue`.
-/
structure RegFile (w : Nat) where
  X1  : BitVec w := 0#w
  X2  : BitVec w := 0#w
  X3  : BitVec w := 0#w
  X4  : BitVec w := 0#w
  X5  : BitVec w := 0#w
  X6  : BitVec w := 0#w
  X7  : BitVec w := 0#w
  X8  : BitVec w := 0#w
  X9  : BitVec w := 0#w
  X10 : BitVec w := 0#w
  X11 : BitVec w := 0#w
  X12 : BitVec w := 0#w
  X13 : BitVec w := 0#w
  X14 : BitVec w := 0#w
  X15 : BitVec w := 0#w
  X16 : BitVec w := 0#w
  X17 : BitVec w := 0#w
  X18 : BitVec w := 0#w
  X19 : BitVec w := 0#w
  X20 : BitVec w := 0#w
  X21 : BitVec w := 0#w
  X22 : BitVec w := 0#w
  X23 : BitVec w := 0#w
  X24 : BitVec w := 0#w
  X25 : BitVec w := 0#w
  X26 : BitVec w := 0#w
  X27 : BitVec w := 0#w
  X28 : BitVec w := 0#w
  X29 : BitVec w := 0#w
  X30 : BitVec w := 0#w
  X31 : BitVec w := 0#w
  deriving Repr, BEq, DecidableEq, Hashable

@[kstep] def RegFile.get {w : Nat} (regs : RegFile w) (r : Reg) : BitVec w :=
  match r with
  | .x0  => 0#w
  | .x1  => regs.X1  | .x2  => regs.X2  | .x3  => regs.X3
  | .x4  => regs.X4  | .x5  => regs.X5  | .x6  => regs.X6  | .x7  => regs.X7
  | .x8  => regs.X8  | .x9  => regs.X9  | .x10 => regs.X10 | .x11 => regs.X11
  | .x12 => regs.X12 | .x13 => regs.X13 | .x14 => regs.X14 | .x15 => regs.X15
  | .x16 => regs.X16 | .x17 => regs.X17 | .x18 => regs.X18 | .x19 => regs.X19
  | .x20 => regs.X20 | .x21 => regs.X21 | .x22 => regs.X22 | .x23 => regs.X23
  | .x24 => regs.X24 | .x25 => regs.X25 | .x26 => regs.X26 | .x27 => regs.X27
  | .x28 => regs.X28 | .x29 => regs.X29 | .x30 => regs.X30 | .x31 => regs.X31

@[kstep] def RegFile.set {w : Nat} (regs : RegFile w) (r : Reg) (v : BitVec w) : RegFile w :=
  match r with
  | .x0  => regs
  | .x1  => { regs with X1  := v } | .x2  => { regs with X2  := v } | .x3  => { regs with X3  := v }
  | .x4  => { regs with X4  := v } | .x5  => { regs with X5  := v } | .x6  => { regs with X6  := v }
  | .x7  => { regs with X7  := v } | .x8  => { regs with X8  := v } | .x9  => { regs with X9  := v }
  | .x10 => { regs with X10 := v } | .x11 => { regs with X11 := v } | .x12 => { regs with X12 := v }
  | .x13 => { regs with X13 := v } | .x14 => { regs with X14 := v } | .x15 => { regs with X15 := v }
  | .x16 => { regs with X16 := v } | .x17 => { regs with X17 := v } | .x18 => { regs with X18 := v }
  | .x19 => { regs with X19 := v } | .x20 => { regs with X20 := v } | .x21 => { regs with X21 := v }
  | .x22 => { regs with X22 := v } | .x23 => { regs with X23 := v } | .x24 => { regs with X24 := v }
  | .x25 => { regs with X25 := v } | .x26 => { regs with X26 := v } | .x27 => { regs with X27 := v }
  | .x28 => { regs with X28 := v } | .x29 => { regs with X29 := v } | .x30 => { regs with X30 := v }
  | .x31 => { regs with X31 := v }

/-- Architectural RISC-V CSR file (machine-mode trap/status CSRs, VexRiscv custom external IRQ
mask `mim = 0xBC0` & pending `mip = 0xFC0`, and LR/SC reservation bit). Defaults to zero for all
user-mode executions. -/
structure CsrFile (w : Nat) where
  mstatus  : BitVec w := 0#w
  mie      : BitVec w := 0#w
  mtvec    : BitVec w := 0#w
  mscratch : BitVec w := 0#w
  mepc     : BitVec w := 0#w
  mcause   : BitVec w := 0#w
  mtval    : BitVec w := 0#w
  mim      : BitVec w := 0#w   -- VexRiscv custom CSR 0xBC0 (`mExtIrqMask`)
  mip      : BitVec w := 0#w   -- VexRiscv custom CSR 0xFC0 (`mExtIrqPending`)
  lrRes    : Bool     := false -- 1-bit addressless LR.W/SC.W reservation
  deriving Repr, BEq, DecidableEq, Hashable

/-- Whether CSR address `csr` is implemented in `CsrFile`. Unimplemented CSRs (e.g. `misa`,
`satp`, `mcycle`) trap instead of silently succeeding with `.done`. -/
@[kstep] def csrImplemented (csr : BitVec 12) : Bool :=
  csr == 0x300#12 || csr == 0x304#12 || csr == 0x305#12 ||
  csr == 0x340#12 || csr == 0x341#12 || csr == 0x342#12 || csr == 0x343#12 ||
  csr == 0xbc0#12 || csr == 0xfc0#12

/-- Privilege, implementation, and read-only accessibility check for CSR index `csr` under
privilege mode `priv` (RISC-V Privileged Spec §2.1: `csr[11:10] == 11` is read-only; `csr[9:8]`
encodes minimum privilege, `00 = U`, `11 = M`). -/
@[kstep] def csrAccessible (priv : PrivMode) (csr : BitVec 12)
    (isWrite : Bool := true) : Bool :=
  csrImplemented csr &&
  (!isWrite || !(csr.extractLsb' 10 2 == 3#2)) &&
  match priv with
  | .M => true
  | .U => csr.extractLsb' 8 2 == 0#2

/-- Read a CSR register from `CsrFile w`. -/
@[kstep] def CsrFile.read {w : Nat} (c : CsrFile w) (csr : BitVec 12) : BitVec w :=
  if csr == 0x300#12 then c.mstatus
  else if csr == 0x304#12 then c.mie
  else if csr == 0x305#12 then c.mtvec
  else if csr == 0x340#12 then c.mscratch
  else if csr == 0x341#12 then c.mepc
  else if csr == 0x342#12 then c.mcause
  else if csr == 0x343#12 then c.mtval
  else if csr == 0xbc0#12 then c.mim
  else if csr == 0xfc0#12 then c.mip
  else 0#w

/-- Write a CSR register in `CsrFile w`. -/
@[kstep] def CsrFile.write {w : Nat} (c : CsrFile w) (csr : BitVec 12) (v : BitVec w) : CsrFile w :=
  if csr == 0x300#12 then { c with mstatus := v }
  else if csr == 0x304#12 then { c with mie := v }
  else if csr == 0x305#12 then { c with mtvec := v }
  else if csr == 0x340#12 then { c with mscratch := v }
  else if csr == 0x341#12 then { c with mepc := v }
  else if csr == 0x342#12 then { c with mcause := v }
  else if csr == 0x343#12 then { c with mtval := v }
  else if csr == 0xbc0#12 then { c with mim := v }
  else c

/-- Evaluate a 32-bit RISC-V A-extension `AMO*.W` arithmetic/bitwise operation. -/
@[kstep] def AmoOp.eval (op : AmoOp) (oldVal srcVal : BitVec 32) : BitVec 32 :=
  match op with
  | .swap => srcVal
  | .add  => oldVal + srcVal
  | .xor  => oldVal ^^^ srcVal
  | .and  => oldVal &&& srcVal
  | .or   => oldVal ||| srcVal
  | .min  => if oldVal.slt srcVal then oldVal else srcVal
  | .max  => if oldVal.slt srcVal then srcVal else oldVal
  | .minu => if oldVal.ult srcVal then oldVal else srcVal
  | .maxu => if oldVal.ult srcVal then srcVal else oldVal

/-- Architectural data state of a `w`-bit RISC-V core (registers, partial byte-addressed memory,
and machine-mode CSR file). `csrs` defaults to `{}` for user-mode code. -/
structure MachineData (w : Nat) where
  regs : RegFile w := {}
  dmem : Mem w := ∅
  csrs : CsrFile w := {}
  deriving Repr, BEq, DecidableEq

abbrev MachineState (w : Nat) := Kraken.MachineState (MachineData w)

abbrev Effects (w : Nat) := Kraken.Effects (MachineData w) w

open Kraken (require_access Labels label!)
export Kraken.Effects (unimplemented gp_unaligned nonmem_load nonmem_store nonmem_rmw undefined
  require_read_access require_write_access require_exec_access)

/-- Natural alignment check for memory access width `mw` on a `w`-bit address.
Reduces to `true` definitionally for byte accesses (`W8`). -/
@[kstep, simp] def isAligned {w : Nat} (mw : MemWidth) (addr : BitVec w) : Bool :=
  match mw with
  | .W8  => true
  | .W16 => !addr.getLsbD 0
  | .W32 => addr.extractLsb' 0 2 == 0#2
  | .W64 => addr.extractLsb' 0 3 == 0#3

@[simp, grind =]
theorem isAligned_W8 {w : Nat} (addr : BitVec w) : isAligned .W8 addr = true := rfl

def MachineData.load {w : Nat} (s : MachineData w) (addr : BitVec w) (mw : MemWidth)
    (ret : mw.type → MachineData w → Effects w) : Effects w :=
  if !isAligned mw addr then
    .gp_unaligned addr mw.bytes
  else
    require_access .require_read_access addr (BitVec.ofNat w mw.bytes) fun _ =>
      match Mem.loadInt s.dmem addr mw.bytes with
      | .some i => ret (.ofInt mw.bits i) s
      | .none => .nonmem_load s.dmem addr mw.bytes fun bs dmem =>
          ret (.ofBytes mw.bits bs) { s with dmem }

def MachineData.store {w : Nat} (s : MachineData w) (addr : BitVec w) {mw : MemWidth}
    (v : mw.type) (ret : MachineData w → Effects w) : Effects w :=
  if !isAligned mw addr then
    .gp_unaligned addr mw.bytes
  else
    require_access .require_write_access addr (BitVec.ofNat w mw.bytes) fun _ =>
      match Mem.loadInt s.dmem addr mw.bytes with
      | .some _ => ret { s with dmem := Mem.storeInt s.dmem addr mw.bytes v.toInt }
      | .none => .nonmem_store s.dmem addr (v.toBytes mw.bytes) fun dmem => ret { s with dmem }

@[kstep] def MachineData.setReg {w : Nat} (s : MachineData w) (r : Reg) (v : BitVec w)
    (ret : MachineData w → Effects w) : Effects w :=
  ret { s with regs := s.regs.set r v }

/-- Evaluate a `ConstExpr` under ambient `Labels` and instruction byte span `p`.
`hi20` computes the 20-bit upper immediate adjusted for signed `lo12`, so
`((hi20 e << 12) + lo12 e) = e` modulo 2³² on RV32 (and exact on RV64 for `e ∈ [-2^31, 2^31 - 2^11)`). -/
@[kstep] def ConstExpr.interp! [Labels] : ConstExpr → Std.Rco Int64 → Int64
  | .label l, _ => label! l
  | .int64 i, _ => i
  | .before_current_instruction, r => r.lower
  | .after_current_instruction, r => r.upper
  | .add e1 e2, p => e1.interp! p + e2.interp! p
  | .sub e1 e2, p => e1.interp! p - e2.interp! p
  | .hi20 e, p =>
    let v32 : BitVec 32 := (e.interp! p).toBitVec.setWidth 32
    let hi : BitVec 20 := ((v32 + 0x800#32) >>> 12).setWidth 20
    Int64.ofNat hi.toNat
  | .lo12 e, p =>
    let lo : BitVec 12 := (e.interp! p).toBitVec.extractLsb' 0 12
    Int64.ofBitVec (lo.signExtend 64)

/-- Evaluate a PC-relative branch/jump target.
Numeric `.int64 imm` is treated as a PC-relative byte offset (`p.lower + imm`, matching Kraken's
AArch64/X64 convention); labels and compound expressions resolve directly via `ConstExpr.interp!`. -/
@[kstep] def ConstExpr.evalBranchTarget [Labels] (target : ConstExpr) (p : Std.Rco Int64) : Int64 :=
  match target with
  | .int64 imm => p.lower + imm
  | _ => target.interp! p

@[kstep] def MemExpr.eval [Labels] {w : Nat} (m : MemExpr) (regs : RegFile w)
    (p : Std.Rco Int64) : BitVec w :=
  regs.get m.base + (m.offset.interp! p).toBitVec.setWidth w

/-! ## M-Extension Arithmetic Helpers (RISC-V Unprivileged Spec §7.2 Table 7.1) -/

@[kstep] def rvMulh {w : Nat} (a b : BitVec w) : BitVec w :=
  (a.signExtend (w + w) * b.signExtend (w + w)).extractLsb' w w

@[kstep] def rvMulhsu {w : Nat} (a b : BitVec w) : BitVec w :=
  (a.signExtend (w + w) * b.zeroExtend (w + w)).extractLsb' w w

@[kstep] def rvMulhu {w : Nat} (a b : BitVec w) : BitVec w :=
  (a.zeroExtend (w + w) * b.zeroExtend (w + w)).extractLsb' w w

/-- Signed division with RISC-V non-trapping semantics: `DIV(a, 0) = -1`, `DIV(INT_MIN, -1) = INT_MIN`. -/
@[kstep] def rvDiv {w : Nat} (a b : BitVec w) : BitVec w :=
  if b == 0#w then BitVec.allOnes w
  else if a == BitVec.intMin w && b == BitVec.allOnes w then BitVec.intMin w
  else a.sdiv b

/-- Unsigned division with RISC-V non-trapping semantics: `DIVU(a, 0) = 2^w - 1`. -/
@[kstep] def rvDivu {w : Nat} (a b : BitVec w) : BitVec w :=
  if b == 0#w then BitVec.allOnes w
  else a / b

/-- Signed remainder with RISC-V non-trapping semantics: `REM(a, 0) = a`, `REM(INT_MIN, -1) = 0`. -/
@[kstep] def rvRem {w : Nat} (a b : BitVec w) : BitVec w :=
  if b == 0#w then a
  else if a == BitVec.intMin w && b == BitVec.allOnes w then 0#w
  else a.srem b

/-- Unsigned remainder with RISC-V non-trapping semantics: `REMU(a, 0) = a`. -/
@[kstep] def rvRemu {w : Nat} (a b : BitVec w) : BitVec w :=
  if b == 0#w then a
  else a % b

/-! ## Zbb Bit-Manipulation Helpers (RISC-V Bitmanip Spec v1.0) -/

/-- Count leading zeros from bit `k - 1` down to `0` (auxiliary for `rvClz`). -/
@[kstep] def rvClzAux {w : Nat} (a : BitVec w) : Nat → Nat
  | 0 => 0
  | k + 1 => if a.getLsbD k then 0 else 1 + rvClzAux a k

/-- `CLZ`: count leading zeros in `w`-bit word `a` (`0..w`; returns `w` when `a = 0`). -/
@[kstep] def rvClz {w : Nat} (a : BitVec w) : BitVec w :=
  BitVec.ofNat w (rvClzAux a w)

/-- Count trailing zeros from bit `i` upward over `rem` remaining bits (auxiliary for `rvCtz`). -/
@[kstep] def rvCtzAux {w : Nat} (a : BitVec w) (i : Nat) : Nat → Nat
  | 0 => 0
  | rem + 1 => if a.getLsbD i then 0 else 1 + rvCtzAux a (i + 1) rem

/-- `CTZ`: count trailing zeros in `w`-bit word `a` (`0..w`; returns `w` when `a = 0`). -/
@[kstep] def rvCtz {w : Nat} (a : BitVec w) : BitVec w :=
  BitVec.ofNat w (rvCtzAux a 0 w)

/-- Count set bits in `0 .. k - 1` (auxiliary for `rvCpop`). -/
@[kstep] def rvCpopAux {w : Nat} (a : BitVec w) : Nat → Nat
  | 0 => 0
  | k + 1 => (if a.getLsbD k then 1 else 0) + rvCpopAux a k

/-- `CPOP`: population count of `w`-bit word `a` (`0..w`). -/
@[kstep] def rvCpop {w : Nat} (a : BitVec w) : BitVec w :=
  BitVec.ofNat w (rvCpopAux a w)

/-- `ORC.B` byte accumulator over bytes `0 .. k - 1`. -/
@[kstep] def rvOrcBAux {w : Nat} (a : BitVec w) : Nat → BitVec w
  | 0 => 0#w
  | k + 1 =>
    let b := a.extractLsb' (k * 8) 8
    let byteMask : BitVec w := if b != 0#8 then (0xFF#8).zeroExtend w <<< (k * 8) else 0#w
    byteMask ||| rvOrcBAux a k

/-- `ORC.B`: set each byte to `0xFF` if any bit in that byte is `1`, else `0x00`. -/
@[kstep] def rvOrcB {w : Nat} (a : BitVec w) : BitVec w :=
  rvOrcBAux a (w / 8)

/-- `REV8` byte accumulator placing byte `nBytes - 1 - k` at byte `k`. -/
@[kstep] def rvRev8Aux {w : Nat} (a : BitVec w) (nBytes : Nat) : Nat → BitVec w
  | 0 => 0#w
  | k + 1 =>
    let srcByte := nBytes - 1 - k
    let b := a.extractLsb' (srcByte * 8) 8
    (b.zeroExtend w <<< (k * 8)) ||| rvRev8Aux a nBytes k

/-- `REV8`: reverse the byte order of a `w`-bit word (`w` a multiple of `8`). -/
@[kstep] def rvRev8 {w : Nat} (a : BitVec w) : BitVec w :=
  rvRev8Aux a (w / 8) (w / 8)

/-- Reverse the 8 bits of a single byte. -/
@[kstep] def rvBrevByte (b : BitVec 8) : BitVec 8 :=
  (b.extractLsb' 0 1 ++ b.extractLsb' 1 1 ++ b.extractLsb' 2 1 ++ b.extractLsb' 3 1 ++
   b.extractLsb' 4 1 ++ b.extractLsb' 5 1 ++ b.extractLsb' 6 1 ++ b.extractLsb' 7 1)

/-- `BREV8` byte accumulator over bytes `0 .. k - 1`. -/
@[kstep] def rvBrev8Aux {w : Nat} (a : BitVec w) : Nat → BitVec w
  | 0 => 0#w
  | k + 1 =>
    let b := rvBrevByte (a.extractLsb' (k * 8) 8)
    (b.zeroExtend w <<< (k * 8)) ||| rvBrev8Aux a k

/-- `BREV8` (`Zbkb`): reverse the bit order within each byte of `a`. -/
@[kstep] def rvBrev8 {w : Nat} (a : BitVec w) : BitVec w :=
  rvBrev8Aux a (w / 8)

/-- `ZIP` (`Zbkb`, RV32): interleave low 16 bits at even positions and high 16 bits at odd positions. -/
@[kstep] def rvZip32Aux (a : BitVec 32) : Nat → BitVec 32
  | 0 => 0#32
  | k + 1 =>
    let lo : BitVec 32 := if a.getLsbD k then 1#32 <<< (2 * k) else 0#32
    let hi : BitVec 32 := if a.getLsbD (16 + k) then 1#32 <<< (2 * k + 1) else 0#32
    lo ||| hi ||| rvZip32Aux a k

@[kstep] def rvZip32 (a : BitVec 32) : BitVec 32 := rvZip32Aux a 16

/-- `UNZIP` (`Zbkb`, RV32): gather even bits into low 16 bits and odd bits into high 16 bits. -/
@[kstep] def rvUnzip32Aux (a : BitVec 32) : Nat → BitVec 32
  | 0 => 0#32
  | k + 1 =>
    let lo : BitVec 32 := if a.getLsbD (2 * k) then 1#32 <<< k else 0#32
    let hi : BitVec 32 := if a.getLsbD (2 * k + 1) then 1#32 <<< (16 + k) else 0#32
    lo ||| hi ||| rvUnzip32Aux a k

@[kstep] def rvUnzip32 (a : BitVec 32) : BitVec 32 := rvUnzip32Aux a 16

/-- `PACK` (`Zbkb`): concatenate low `w/2` bits of `b` above low `w/2` bits of `a`. -/
@[kstep] def rvPack {w : Nat} (a b : BitVec w) : BitVec w :=
  let half := w / 2
  ((b.extractLsb' 0 half).zeroExtend w <<< half) ||| (a.extractLsb' 0 half).zeroExtend w

/-- `PACKH` (`Zbkb`): zero-extended `(b[7:0] ++ a[7:0])`. -/
@[kstep] def rvPackh {w : Nat} (a b : BitVec w) : BitVec w :=
  ((b.extractLsb' 0 8).zeroExtend w <<< 8) ||| (a.extractLsb' 0 8).zeroExtend w

/-- `CLMUL` (`Zbkc`) accumulator over bit positions `0 .. k - 1`. -/
@[kstep] def rvClmulAux {w : Nat} (a b : BitVec w) : Nat → BitVec w
  | 0 => 0#w
  | k + 1 => (if b.getLsbD k then a <<< k else 0#w) ^^^ rvClmulAux a b k

/-- `CLMUL` (`Zbkc`): low `w` bits of carryless (GF(2)[x]) product `a * b`. -/
@[kstep] def rvClmul {w : Nat} (a b : BitVec w) : BitVec w :=
  rvClmulAux a b w

/-- `CLMULH` (`Zbkc`) accumulator over bit positions `1 .. k`. -/
@[kstep] def rvClmulhAux {w : Nat} (a b : BitVec w) : Nat → BitVec w
  | 0 => 0#w
  | k + 1 =>
    let term := if k = 0 then 0#w else if b.getLsbD k then a >>> (w - k) else 0#w
    term ^^^ rvClmulhAux a b k

/-- `CLMULH` (`Zbkc`): high `w` bits of carryless (GF(2)[x]) product `a * b`. -/
@[kstep] def rvClmulh {w : Nat} (a b : BitVec w) : BitVec w :=
  rvClmulhAux a b w

/-- Apply a 32-bit RV64 `*W` register-register operation, sign-extending the 32-bit result to `cfg.bits`. -/
@[kstep] def evalWordOp (cfg : Config) (f : BitVec 32 → BitVec 32 → BitVec 32)
    (rd rs1 rs2 : Reg) (s : MachineData cfg.bits) (next : MachineData cfg.bits → Effects cfg.bits) :
    Effects cfg.bits :=
  match cfg.xlen with
  | .RV32 => .unimplemented "RV64-only 32-bit word instruction on RV32"
  | .RV64 =>
    let v1 := (s.regs.get rs1).setWidth 32
    let v2 := (s.regs.get rs2).setWidth 32
    s.setReg rd ((f v1 v2).signExtend cfg.bits) next

/-- Directive-level RISC-V operation semantics parameterized by `cfg : Config`.
Note: At the directive level, `pc` is an abstract `Int64` and label targets are passed directly
to `jmp` (matching AArch64/X64 so symbolic `kstep` proofs do not block on symbolic `startAddr`).
Byte-level PC bounds, wrapping, and `IALIGN` checks are enforced in `Kraken.RISCV.ByteSem.stepB`. -/
@[kstep] def Operation.interp [Labels] (cfg : Config) (op : Operation) (p : Std.Rco Int64)
    (s : MachineData cfg.bits) (next : MachineData cfg.bits → Effects cfg.bits)
    (jmp : Int64 → MachineData cfg.bits → Effects cfg.bits) : Effects cfg.bits :=
  match op with
  -- Upper immediates
  | .LUI rd imm =>
    let raw32 : BitVec 32 := ((imm.interp! p).toBitVec.setWidth 32) <<< 12
    s.setReg rd (raw32.signExtend cfg.bits) next
  | .AUIPC rd imm =>
    let pcWord : BitVec cfg.bits := p.lower.toBitVec.setWidth cfg.bits
    let raw32 : BitVec 32 := ((imm.interp! p).toBitVec.setWidth 32) <<< 12
    s.setReg rd (pcWord + raw32.signExtend cfg.bits) next
  -- Unconditional jumps
  | .JAL rd target =>
    let link : BitVec cfg.bits := p.upper.toBitVec.setWidth cfg.bits
    s.setReg rd link fun s' => jmp (target.evalBranchTarget p) s'
  | .JALR rd rs1 offset =>
    -- Read rs1 BEFORE writing rd (handles `jalr ra, 0(ra)`).
    let base := s.regs.get rs1
    let off := (offset.interp! p).toBitVec.setWidth cfg.bits
    let tgt : BitVec cfg.bits := (base + off) &&& ~~~1#(cfg.bits)
    let link : BitVec cfg.bits := p.upper.toBitVec.setWidth cfg.bits
    match cfg.hasC with
    | true =>
      s.setReg rd link fun s' => jmp (Int64.ofBitVec (tgt.zeroExtend 64)) s'
    | false =>
      if tgt.getLsbD 1 then .gp_unaligned tgt 4
      else s.setReg rd link fun s' => jmp (Int64.ofBitVec (tgt.zeroExtend 64)) s'
  -- Conditional branches
  | .BEQ rs1 rs2 target =>
    if s.regs.get rs1 == s.regs.get rs2 then jmp (target.evalBranchTarget p) s else next s
  | .BNE rs1 rs2 target =>
    if s.regs.get rs1 != s.regs.get rs2 then jmp (target.evalBranchTarget p) s else next s
  | .BLT rs1 rs2 target =>
    if (s.regs.get rs1).slt (s.regs.get rs2) then jmp (target.evalBranchTarget p) s else next s
  | .BGE rs1 rs2 target =>
    if !(s.regs.get rs1).slt (s.regs.get rs2) then jmp (target.evalBranchTarget p) s else next s
  | .BLTU rs1 rs2 target =>
    if (s.regs.get rs1).ult (s.regs.get rs2) then jmp (target.evalBranchTarget p) s else next s
  | .BGEU rs1 rs2 target =>
    if !(s.regs.get rs1).ult (s.regs.get rs2) then jmp (target.evalBranchTarget p) s else next s
  -- Loads
  | .LB rd src =>
    s.load (src.eval s.regs p) .W8 fun val s' => s'.setReg rd (val.signExtend cfg.bits) next
  | .LH rd src =>
    s.load (src.eval s.regs p) .W16 fun val s' => s'.setReg rd (val.signExtend cfg.bits) next
  | .LW rd src =>
    s.load (src.eval s.regs p) .W32 fun val s' => s'.setReg rd (val.signExtend cfg.bits) next
  | .LD rd src =>
    match cfg.xlen with
    | .RV32 => .unimplemented "LD is RV64-only"
    | .RV64 => s.load (src.eval s.regs p) .W64 fun val s' => s'.setReg rd (val.setWidth cfg.bits) next
  | .LBU rd src =>
    s.load (src.eval s.regs p) .W8 fun val s' => s'.setReg rd (val.zeroExtend cfg.bits) next
  | .LHU rd src =>
    s.load (src.eval s.regs p) .W16 fun val s' => s'.setReg rd (val.zeroExtend cfg.bits) next
  | .LWU rd src =>
    match cfg.xlen with
    | .RV32 => .unimplemented "LWU is RV64-only"
    | .RV64 => s.load (src.eval s.regs p) .W32 fun val s' => s'.setReg rd (val.zeroExtend cfg.bits) next
  -- Stores
  | .SB rs2 dst =>
    s.store (dst.eval s.regs p) (mw := .W8) ((s.regs.get rs2).setWidth 8) next
  | .SH rs2 dst =>
    s.store (dst.eval s.regs p) (mw := .W16) ((s.regs.get rs2).setWidth 16) next
  | .SW rs2 dst =>
    s.store (dst.eval s.regs p) (mw := .W32) ((s.regs.get rs2).setWidth 32) next
  | .SD rs2 dst =>
    match cfg.xlen with
    | .RV32 => .unimplemented "SD is RV64-only"
    | .RV64 => s.store (dst.eval s.regs p) (mw := .W64) ((s.regs.get rs2).setWidth 64) next
  -- Integer register-immediate
  | .ADDI rd rs1 imm =>
    let v1 := s.regs.get rs1
    let v2 := (imm.interp! p).toBitVec.setWidth cfg.bits
    s.setReg rd (v1 + v2) next
  | .SLTI rd rs1 imm =>
    let v1 := s.regs.get rs1
    let v2 := (imm.interp! p).toBitVec.setWidth cfg.bits
    s.setReg rd (if v1.slt v2 then 1#(cfg.bits) else 0#(cfg.bits)) next
  | .SLTIU rd rs1 imm =>
    let v1 := s.regs.get rs1
    let v2 := (imm.interp! p).toBitVec.setWidth cfg.bits
    s.setReg rd (if v1.ult v2 then 1#(cfg.bits) else 0#(cfg.bits)) next
  | .XORI rd rs1 imm =>
    let v1 := s.regs.get rs1
    let v2 := (imm.interp! p).toBitVec.setWidth cfg.bits
    s.setReg rd (v1 ^^^ v2) next
  | .ORI rd rs1 imm =>
    let v1 := s.regs.get rs1
    let v2 := (imm.interp! p).toBitVec.setWidth cfg.bits
    s.setReg rd (v1 ||| v2) next
  | .ANDI rd rs1 imm =>
    let v1 := s.regs.get rs1
    let v2 := (imm.interp! p).toBitVec.setWidth cfg.bits
    s.setReg rd (v1 &&& v2) next
  | .SLLI rd rs1 shamt =>
    match decide (shamt < cfg.bits) with
    | false => .unimplemented "SLLI shift amount out of range"
    | true => s.setReg rd (s.regs.get rs1 <<< shamt) next
  | .SRLI rd rs1 shamt =>
    match decide (shamt < cfg.bits) with
    | false => .unimplemented "SRLI shift amount out of range"
    | true => s.setReg rd ((s.regs.get rs1).ushiftRight shamt) next
  | .SRAI rd rs1 shamt =>
    match decide (shamt < cfg.bits) with
    | false => .unimplemented "SRAI shift amount out of range"
    | true => s.setReg rd ((s.regs.get rs1).sshiftRight shamt) next
  -- Integer register-immediate 32-bit (RV64I only)
  | .ADDIW rd rs1 imm =>
    match cfg.xlen with
    | .RV32 => .unimplemented "ADDIW is RV64-only"
    | .RV64 =>
      let v1 := (s.regs.get rs1).setWidth 32
      let v2 := (imm.interp! p).toBitVec.setWidth 32
      s.setReg rd ((v1 + v2).signExtend cfg.bits) next
  | .SLLIW rd rs1 shamt =>
    match cfg.xlen with
    | .RV32 => .unimplemented "SLLIW is RV64-only"
    | .RV64 =>
      match decide (shamt < 32) with
      | false => .unimplemented "SLLIW shift amount out of range"
      | true => s.setReg rd ((((s.regs.get rs1).setWidth 32) <<< shamt).signExtend cfg.bits) next
  | .SRLIW rd rs1 shamt =>
    match cfg.xlen with
    | .RV32 => .unimplemented "SRLIW is RV64-only"
    | .RV64 =>
      match decide (shamt < 32) with
      | false => .unimplemented "SRLIW shift amount out of range"
      | true => s.setReg rd ((((s.regs.get rs1).setWidth 32).ushiftRight shamt).signExtend cfg.bits) next
  | .SRAIW rd rs1 shamt =>
    match cfg.xlen with
    | .RV32 => .unimplemented "SRAIW is RV64-only"
    | .RV64 =>
      match decide (shamt < 32) with
      | false => .unimplemented "SRAIW shift amount out of range"
      | true => s.setReg rd ((((s.regs.get rs1).setWidth 32).sshiftRight shamt).signExtend cfg.bits) next
  -- Integer register-register
  | .ADD rd rs1 rs2 => s.setReg rd (s.regs.get rs1 + s.regs.get rs2) next
  | .SUB rd rs1 rs2 => s.setReg rd (s.regs.get rs1 - s.regs.get rs2) next
  | .SLL rd rs1 rs2 =>
    let sh := (s.regs.get rs2).toNat % cfg.bits
    s.setReg rd (s.regs.get rs1 <<< sh) next
  | .SLT rd rs1 rs2 =>
    s.setReg rd (if (s.regs.get rs1).slt (s.regs.get rs2) then 1#(cfg.bits) else 0#(cfg.bits)) next
  | .SLTU rd rs1 rs2 =>
    s.setReg rd (if (s.regs.get rs1).ult (s.regs.get rs2) then 1#(cfg.bits) else 0#(cfg.bits)) next
  | .XOR rd rs1 rs2 => s.setReg rd (s.regs.get rs1 ^^^ s.regs.get rs2) next
  | .SRL rd rs1 rs2 =>
    let sh := (s.regs.get rs2).toNat % cfg.bits
    s.setReg rd ((s.regs.get rs1).ushiftRight sh) next
  | .SRA rd rs1 rs2 =>
    let sh := (s.regs.get rs2).toNat % cfg.bits
    s.setReg rd ((s.regs.get rs1).sshiftRight sh) next
  | .OR  rd rs1 rs2 => s.setReg rd (s.regs.get rs1 ||| s.regs.get rs2) next
  | .AND rd rs1 rs2 => s.setReg rd (s.regs.get rs1 &&& s.regs.get rs2) next
  -- Integer register-register 32-bit (RV64I only)
  | .ADDW rd rs1 rs2 => evalWordOp cfg (· + ·) rd rs1 rs2 s next
  | .SUBW rd rs1 rs2 => evalWordOp cfg (· - ·) rd rs1 rs2 s next
  | .SLLW rd rs1 rs2 => evalWordOp cfg (fun a b => a <<< (b.toNat % 32)) rd rs1 rs2 s next
  | .SRLW rd rs1 rs2 => evalWordOp cfg (fun a b => a.ushiftRight (b.toNat % 32)) rd rs1 rs2 s next
  | .SRAW rd rs1 rs2 => evalWordOp cfg (fun a b => a.sshiftRight (b.toNat % 32)) rd rs1 rs2 s next
  -- M extension
  | .MUL rd rs1 rs2 =>
    match cfg.hasM with
    | false => .unimplemented "M extension disabled"
    | true => s.setReg rd (s.regs.get rs1 * s.regs.get rs2) next
  | .MULH rd rs1 rs2 =>
    match cfg.hasM with
    | false => .unimplemented "M extension disabled"
    | true => s.setReg rd (rvMulh (s.regs.get rs1) (s.regs.get rs2)) next
  | .MULHSU rd rs1 rs2 =>
    match cfg.hasM with
    | false => .unimplemented "M extension disabled"
    | true => s.setReg rd (rvMulhsu (s.regs.get rs1) (s.regs.get rs2)) next
  | .MULHU rd rs1 rs2 =>
    match cfg.hasM with
    | false => .unimplemented "M extension disabled"
    | true => s.setReg rd (rvMulhu (s.regs.get rs1) (s.regs.get rs2)) next
  | .DIV rd rs1 rs2 =>
    match cfg.hasM with
    | false => .unimplemented "M extension disabled"
    | true => s.setReg rd (rvDiv (s.regs.get rs1) (s.regs.get rs2)) next
  | .DIVU rd rs1 rs2 =>
    match cfg.hasM with
    | false => .unimplemented "M extension disabled"
    | true => s.setReg rd (rvDivu (s.regs.get rs1) (s.regs.get rs2)) next
  | .REM rd rs1 rs2 =>
    match cfg.hasM with
    | false => .unimplemented "M extension disabled"
    | true => s.setReg rd (rvRem (s.regs.get rs1) (s.regs.get rs2)) next
  | .REMU rd rs1 rs2 =>
    match cfg.hasM with
    | false => .unimplemented "M extension disabled"
    | true => s.setReg rd (rvRemu (s.regs.get rs1) (s.regs.get rs2)) next
  -- M extension 32-bit (RV64M only)
  | .MULW rd rs1 rs2 =>
    match cfg.hasM with
    | false => .unimplemented "M extension disabled"
    | true => evalWordOp cfg (· * ·) rd rs1 rs2 s next
  | .DIVW rd rs1 rs2 =>
    match cfg.hasM with
    | false => .unimplemented "M extension disabled"
    | true => evalWordOp cfg rvDiv rd rs1 rs2 s next
  | .DIVUW rd rs1 rs2 =>
    match cfg.hasM with
    | false => .unimplemented "M extension disabled"
    | true => evalWordOp cfg rvDivu rd rs1 rs2 s next
  | .REMW rd rs1 rs2 =>
    match cfg.hasM with
    | false => .unimplemented "M extension disabled"
    | true => evalWordOp cfg rvRem rd rs1 rs2 s next
  | .REMUW rd rs1 rs2 =>
    match cfg.hasM with
    | false => .unimplemented "M extension disabled"
    | true => evalWordOp cfg rvRemu rd rs1 rs2 s next
  -- Zbb extension (RISC-V Bitmanip Spec v1.0)
  | .ANDN rd rs1 rs2 =>
    match cfg.hasZbb with
    | false => .unimplemented "Zbb extension disabled"
    | true => s.setReg rd (s.regs.get rs1 &&& ~~~(s.regs.get rs2)) next
  | .ORN rd rs1 rs2 =>
    match cfg.hasZbb with
    | false => .unimplemented "Zbb extension disabled"
    | true => s.setReg rd (s.regs.get rs1 ||| ~~~(s.regs.get rs2)) next
  | .XNOR rd rs1 rs2 =>
    match cfg.hasZbb with
    | false => .unimplemented "Zbb extension disabled"
    | true => s.setReg rd (~~~(s.regs.get rs1 ^^^ s.regs.get rs2)) next
  | .CLZ rd rs1 =>
    match cfg.hasZbb with
    | false => .unimplemented "Zbb extension disabled"
    | true => s.setReg rd (rvClz (s.regs.get rs1)) next
  | .CTZ rd rs1 =>
    match cfg.hasZbb with
    | false => .unimplemented "Zbb extension disabled"
    | true => s.setReg rd (rvCtz (s.regs.get rs1)) next
  | .CPOP rd rs1 =>
    match cfg.hasZbb with
    | false => .unimplemented "Zbb extension disabled"
    | true => s.setReg rd (rvCpop (s.regs.get rs1)) next
  | .MAX rd rs1 rs2 =>
    match cfg.hasZbb with
    | false => .unimplemented "Zbb extension disabled"
    | true =>
      let v1 := s.regs.get rs1
      let v2 := s.regs.get rs2
      s.setReg rd (if v1.slt v2 then v2 else v1) next
  | .MAXU rd rs1 rs2 =>
    match cfg.hasZbb with
    | false => .unimplemented "Zbb extension disabled"
    | true =>
      let v1 := s.regs.get rs1
      let v2 := s.regs.get rs2
      s.setReg rd (if v1.ult v2 then v2 else v1) next
  | .MIN rd rs1 rs2 =>
    match cfg.hasZbb with
    | false => .unimplemented "Zbb extension disabled"
    | true =>
      let v1 := s.regs.get rs1
      let v2 := s.regs.get rs2
      s.setReg rd (if v1.slt v2 then v1 else v2) next
  | .MINU rd rs1 rs2 =>
    match cfg.hasZbb with
    | false => .unimplemented "Zbb extension disabled"
    | true =>
      let v1 := s.regs.get rs1
      let v2 := s.regs.get rs2
      s.setReg rd (if v1.ult v2 then v1 else v2) next
  | .SEXT_B rd rs1 =>
    match cfg.hasZbb with
    | false => .unimplemented "Zbb extension disabled"
    | true => s.setReg rd (((s.regs.get rs1).setWidth 8).signExtend cfg.bits) next
  | .SEXT_H rd rs1 =>
    match cfg.hasZbb with
    | false => .unimplemented "Zbb extension disabled"
    | true => s.setReg rd (((s.regs.get rs1).setWidth 16).signExtend cfg.bits) next
  | .ZEXT_H rd rs1 =>
    match cfg.hasZbb || cfg.hasZbkb with
    | false => .unimplemented "Zbb/Zbkb extension disabled"
    | true => s.setReg rd (((s.regs.get rs1).setWidth 16).zeroExtend cfg.bits) next
  | .ROL rd rs1 rs2 =>
    match cfg.hasZbb with
    | false => .unimplemented "Zbb extension disabled"
    | true =>
      let sh := (s.regs.get rs2).toNat % cfg.bits
      s.setReg rd ((s.regs.get rs1).rotateLeft sh) next
  | .ROR rd rs1 rs2 =>
    match cfg.hasZbb with
    | false => .unimplemented "Zbb extension disabled"
    | true =>
      let sh := (s.regs.get rs2).toNat % cfg.bits
      s.setReg rd ((s.regs.get rs1).rotateRight sh) next
  | .RORI rd rs1 shamt =>
    match cfg.hasZbb with
    | false => .unimplemented "Zbb extension disabled"
    | true =>
      match decide (shamt < cfg.bits) with
      | false => .unimplemented "RORI shift amount out of range"
      | true => s.setReg rd ((s.regs.get rs1).rotateRight shamt) next
  | .ORC_B rd rs1 =>
    match cfg.hasZbb with
    | false => .unimplemented "Zbb extension disabled"
    | true => s.setReg rd (rvOrcB (s.regs.get rs1)) next
  | .REV8 rd rs1 =>
    match cfg.hasZbb with
    | false => .unimplemented "Zbb extension disabled"
    | true => s.setReg rd (rvRev8 (s.regs.get rs1)) next
  -- Zba extension: address generation
  | .SH1ADD rd rs1 rs2 =>
    match cfg.hasZba with
    | false => .unimplemented "Zba extension disabled"
    | true => s.setReg rd ((s.regs.get rs1 <<< 1) + s.regs.get rs2) next
  | .SH2ADD rd rs1 rs2 =>
    match cfg.hasZba with
    | false => .unimplemented "Zba extension disabled"
    | true => s.setReg rd ((s.regs.get rs1 <<< 2) + s.regs.get rs2) next
  | .SH3ADD rd rs1 rs2 =>
    match cfg.hasZba with
    | false => .unimplemented "Zba extension disabled"
    | true => s.setReg rd ((s.regs.get rs1 <<< 3) + s.regs.get rs2) next
  -- Zbs extension: single-bit instructions
  | .BSET rd rs1 rs2 =>
    match cfg.hasZbs with
    | false => .unimplemented "Zbs extension disabled"
    | true =>
      let sh := (s.regs.get rs2).toNat % cfg.bits
      s.setReg rd (s.regs.get rs1 ||| (BitVec.ofNat cfg.bits 1 <<< sh)) next
  | .BCLR rd rs1 rs2 =>
    match cfg.hasZbs with
    | false => .unimplemented "Zbs extension disabled"
    | true =>
      let sh := (s.regs.get rs2).toNat % cfg.bits
      s.setReg rd (s.regs.get rs1 &&& ~~~(BitVec.ofNat cfg.bits 1 <<< sh)) next
  | .BINV rd rs1 rs2 =>
    match cfg.hasZbs with
    | false => .unimplemented "Zbs extension disabled"
    | true =>
      let sh := (s.regs.get rs2).toNat % cfg.bits
      s.setReg rd (s.regs.get rs1 ^^^ (BitVec.ofNat cfg.bits 1 <<< sh)) next
  | .BEXT rd rs1 rs2 =>
    match cfg.hasZbs with
    | false => .unimplemented "Zbs extension disabled"
    | true =>
      let sh := (s.regs.get rs2).toNat % cfg.bits
      s.setReg rd ((s.regs.get rs1 >>> sh) &&& BitVec.ofNat cfg.bits 1) next
  | .BSETI rd rs1 shamt =>
    match cfg.hasZbs with
    | false => .unimplemented "Zbs extension disabled"
    | true =>
      match decide (shamt < cfg.bits) with
      | false => .unimplemented "BSETI shift amount out of range"
      | true => s.setReg rd (s.regs.get rs1 ||| (BitVec.ofNat cfg.bits 1 <<< shamt)) next
  | .BCLRI rd rs1 shamt =>
    match cfg.hasZbs with
    | false => .unimplemented "Zbs extension disabled"
    | true =>
      match decide (shamt < cfg.bits) with
      | false => .unimplemented "BCLRI shift amount out of range"
      | true => s.setReg rd (s.regs.get rs1 &&& ~~~(BitVec.ofNat cfg.bits 1 <<< shamt)) next
  | .BINVI rd rs1 shamt =>
    match cfg.hasZbs with
    | false => .unimplemented "Zbs extension disabled"
    | true =>
      match decide (shamt < cfg.bits) with
      | false => .unimplemented "BINVI shift amount out of range"
      | true => s.setReg rd (s.regs.get rs1 ^^^ (BitVec.ofNat cfg.bits 1 <<< shamt)) next
  | .BEXTI rd rs1 shamt =>
    match cfg.hasZbs with
    | false => .unimplemented "Zbs extension disabled"
    | true =>
      match decide (shamt < cfg.bits) with
      | false => .unimplemented "BEXTI shift amount out of range"
      | true => s.setReg rd ((s.regs.get rs1 >>> shamt) &&& BitVec.ofNat cfg.bits 1) next
  -- Zbkb extension: scalar crypto bitmanip completion
  | .BREV8 rd rs1 =>
    match cfg.hasZbkb with
    | false => .unimplemented "Zbkb extension disabled"
    | true => s.setReg rd (rvBrev8 (s.regs.get rs1)) next
  | .ZIP rd rs1 =>
    match cfg.hasZbkb with
    | false => .unimplemented "Zbkb extension disabled"
    | true =>
      match cfg.xlen with
      | .RV32 => s.setReg rd ((rvZip32 ((s.regs.get rs1).setWidth 32)).zeroExtend cfg.bits) next
      | .RV64 => .unimplemented "ZIP requires RV32 + Zbkb"
  | .UNZIP rd rs1 =>
    match cfg.hasZbkb with
    | false => .unimplemented "Zbkb extension disabled"
    | true =>
      match cfg.xlen with
      | .RV32 => s.setReg rd ((rvUnzip32 ((s.regs.get rs1).setWidth 32)).zeroExtend cfg.bits) next
      | .RV64 => .unimplemented "UNZIP requires RV32 + Zbkb"
  | .PACK rd rs1 rs2 =>
    match cfg.hasZbkb with
    | false => .unimplemented "Zbkb extension disabled"
    | true => s.setReg rd (rvPack (s.regs.get rs1) (s.regs.get rs2)) next
  | .PACKH rd rs1 rs2 =>
    match cfg.hasZbkb with
    | false => .unimplemented "Zbkb extension disabled"
    | true => s.setReg rd (rvPackh (s.regs.get rs1) (s.regs.get rs2)) next
  -- Zbkc extension: carryless multiply
  | .CLMUL rd rs1 rs2 =>
    match cfg.hasZbkc with
    | false => .unimplemented "Zbkc extension disabled"
    | true => s.setReg rd (rvClmul (s.regs.get rs1) (s.regs.get rs2)) next
  | .CLMULH rd rs1 rs2 =>
    match cfg.hasZbkc with
    | false => .unimplemented "Zbkc extension disabled"
    | true => s.setReg rd (rvClmulh (s.regs.get rs1) (s.regs.get rs2)) next
  -- Zicond extension: integer conditional operations
  | .CZERO_EQZ rd rs1 rs2 =>
    match cfg.hasZicond with
    | false => .unimplemented "Zicond extension disabled"
    | true =>
      let res := if s.regs.get rs2 == BitVec.ofNat cfg.bits 0 then BitVec.ofNat cfg.bits 0 else s.regs.get rs1
      s.setReg rd res next
  | .CZERO_NEZ rd rs1 rs2 =>
    match cfg.hasZicond with
    | false => .unimplemented "Zicond extension disabled"
    | true =>
      let res := if s.regs.get rs2 != BitVec.ofNat cfg.bits 0 then BitVec.ofNat cfg.bits 0 else s.regs.get rs1
      s.setReg rd res next
  -- Memory ordering & environment
  | .FENCE _ _ => next s
  | .FENCE_I   => next s
  | .ECALL     => .unimplemented "ecall"
  | .EBREAK    => .unimplemented "ebreak"
  -- A extension (32-bit word atomics)
  | .LR_W rd rs1 =>
    match cfg.hasA with
    | false => .unimplemented "A extension disabled"
    | true =>
      s.load (s.regs.get rs1) .W32 fun val s' =>
        let s'' := { s' with csrs := { s'.csrs with lrRes := true } }
        s''.setReg rd (val.signExtend cfg.bits) next
  | .SC_W rd rs1 rs2 =>
    match cfg.hasA with
    | false => .unimplemented "A extension disabled"
    | true =>
      let addr := s.regs.get rs1
      if !isAligned .W32 addr then .gp_unaligned addr 4
      else if s.csrs.lrRes then
        s.store addr (mw := .W32) ((s.regs.get rs2).setWidth 32) fun s' =>
          let s'' := { s' with csrs := { s'.csrs with lrRes := false } }
          s''.setReg rd 0#(cfg.bits) next
      else
        let s' := { s with csrs := { s.csrs with lrRes := false } }
        s'.setReg rd 1#(cfg.bits) next
  | .AMO_W amo rd rs1 rs2 =>
    match cfg.hasA with
    | false => .unimplemented "A extension disabled"
    | true =>
      let addr := s.regs.get rs1
      let srcVal : BitVec 32 := (s.regs.get rs2).setWidth 32
      s.load addr .W32 fun oldVal s' =>
        let newVal := amo.eval oldVal srcVal
        s'.store addr (mw := .W32) newVal fun s'' =>
          s''.setReg rd (oldVal.signExtend cfg.bits) next
  -- Zicsr extension
  | .CSRRW rd rs1 csr =>
    match cfg.hasZicsr with
    | false => .unimplemented "Zicsr extension disabled"
    | true =>
      match csrAccessible cfg.priv csr true with
      | false => .unimplemented "CSR privilege violation"
      | true =>
        let oldVal := s.csrs.read csr
        let newVal := s.regs.get rs1
        let s' := { s with csrs := s.csrs.write csr newVal }
        s'.setReg rd oldVal next
  | .CSRRS rd rs1 csr =>
    match cfg.hasZicsr with
    | false => .unimplemented "Zicsr extension disabled"
    | true =>
      match csrAccessible cfg.priv csr (rs1 != .x0) with
      | false => .unimplemented "CSR privilege violation"
      | true =>
        let oldVal := s.csrs.read csr
        let s' :=
          if rs1 == .x0 then s
          else { s with csrs := s.csrs.write csr (oldVal ||| s.regs.get rs1) }
        s'.setReg rd oldVal next
  | .CSRRC rd rs1 csr =>
    match cfg.hasZicsr with
    | false => .unimplemented "Zicsr extension disabled"
    | true =>
      match csrAccessible cfg.priv csr (rs1 != .x0) with
      | false => .unimplemented "CSR privilege violation"
      | true =>
        let oldVal := s.csrs.read csr
        let s' :=
          if rs1 == .x0 then s
          else { s with csrs := s.csrs.write csr (oldVal &&& ~~~(s.regs.get rs1)) }
        s'.setReg rd oldVal next
  | .CSRRWI rd uimm csr =>
    match cfg.hasZicsr with
    | false => .unimplemented "Zicsr extension disabled"
    | true =>
      match csrAccessible cfg.priv csr true with
      | false => .unimplemented "CSR privilege violation"
      | true =>
        let oldVal := s.csrs.read csr
        let newVal : BitVec cfg.bits := BitVec.ofNat cfg.bits (uimm % 32)
        let s' := { s with csrs := s.csrs.write csr newVal }
        s'.setReg rd oldVal next
  | .CSRRSI rd uimm csr =>
    match cfg.hasZicsr with
    | false => .unimplemented "Zicsr extension disabled"
    | true =>
      match csrAccessible cfg.priv csr (uimm % 32 != 0) with
      | false => .unimplemented "CSR privilege violation"
      | true =>
        let oldVal := s.csrs.read csr
        let s' :=
          if uimm % 32 == 0 then s
          else { s with csrs := s.csrs.write csr (oldVal ||| BitVec.ofNat cfg.bits (uimm % 32)) }
        s'.setReg rd oldVal next
  | .CSRRCI rd uimm csr =>
    match cfg.hasZicsr with
    | false => .unimplemented "Zicsr extension disabled"
    | true =>
      match csrAccessible cfg.priv csr (uimm % 32 != 0) with
      | false => .unimplemented "CSR privilege violation"
      | true =>
        let oldVal := s.csrs.read csr
        let s' :=
          if uimm % 32 == 0 then s
          else { s with csrs := s.csrs.write csr (oldVal &&& ~~~(BitVec.ofNat cfg.bits (uimm % 32))) }
        s'.setReg rd oldVal next
  -- Machine-mode privileged & Bao1x cache-management
  | .MRET =>
    match cfg.priv with
    | .U => .unimplemented "MRET requires M-mode"
    | .M =>
      let ms := s.csrs.mstatus
      let mpp := (ms.ushiftRight 11) &&& 3#(cfg.bits)
      if mpp != 3#(cfg.bits) then
        .unimplemented "MRET to non-M privilege"
      else
        let mpie := (ms.ushiftRight 7) &&& 1#(cfg.bits)
        let ms' := (ms &&& ~~~(0x1888#(cfg.bits))) ||| (mpie <<< 3) ||| 0x80#(cfg.bits)
        let tgt := s.csrs.mepc &&& cfg.mepcMask
        let s' := { s with csrs := { s.csrs with mstatus := ms' } }
        jmp (Int64.ofBitVec (tgt.zeroExtend 64)) s'
  | .WFI =>
    match cfg.priv with
    | .U => .unimplemented "WFI requires M-mode"
    | .M => next s
  | .CFLUSH_D_L1 =>
    match cfg.hasCflush with
    | false => .unimplemented "cflush.d.l1 disabled"
    | true => next s

@[kstep] def Instr.interp [Labels] (cfg : Config) (i : Instr)
    (s : MachineData cfg.bits) (p : Std.Rco Int64)
    (next : MachineData cfg.bits → Effects cfg.bits)
    (jmp : Int64 → MachineData cfg.bits → Effects cfg.bits) : Effects cfg.bits :=
  require_exec_access p fun _ =>
    Operation.interp cfg i.op p s next jmp

@[kstep] def Directive.interp [Labels] (cfg : Config) (d : Directive)
    (s : MachineData cfg.bits) (p : Std.Rco Int64)
    (next : MachineData cfg.bits → Effects cfg.bits)
    (jmp : Int64 → MachineData cfg.bits → Effects cfg.bits) : Effects cfg.bits :=
  match d with
  | .label _ => next s
  | .instr i => i.interp cfg s p next jmp
  | .byteArray bs =>
    if bs.isEmpty then next s
    else .unimplemented s!"Unimplemented: execution reached data block at {p.1}"
  | .word 0 _ => next s
  | .word _ _ => .unimplemented s!"Unimplemented: execution reached data word at {p.1}"
  | .align alignment pad =>
    if alignment == 0 then next s
    else if p.lower == p.upper then next s
    else match pad with
      | none =>
        .unimplemented
          s!"Unimplemented: execution reached alignment padding with unspecified fill byte at {p.1}"
      | some _ =>
        .unimplemented s!"Unimplemented: execution reached non-nop alignment padding at {p.1}"
  | .nop _ => require_exec_access p (fun _ => next s)
  | .nops bytes =>
    if bytes == 0 then next s
    else require_exec_access p (fun _ => next s)

def Directives.interp [Labels] (cfg : Config)
    (ds : List (Kraken.Sized Directive)) (s : MachineData cfg.bits) (pc : Int64)
    (ret : Int64 → MachineData cfg.bits → Effects cfg.bits) : Effects cfg.bits :=
  match ds with
  | [] => ret pc s
  | { directive, size := sz } :: ds =>
    directive.interp cfg s (.mk pc (pc + .ofNat sz)) (jmp := ret)
      (next := fun s => interp cfg ds s (pc + .ofNat sz) ret)

open Kraken (Layout WellFormedLayout)

theorem inert_of_size_zero {prog : Program} [layout : Layout prog] [Labels] (cfg : Config)
    {i : Nat} {d : Directive} (hd : prog[i]? = some d) (hz : layout.size i = 0)
    (s : MachineData cfg.bits) (p : Std.Rco Int64) (hp : p.lower = p.upper)
    (next : MachineData cfg.bits → Effects cfg.bits)
    (jmp : Int64 → MachineData cfg.bits → Effects cfg.bits) :
    d.interp cfg s p next jmp = next s := by
  unfold Kraken.Layout.size at hz
  rw [hd] at hz
  cases d with
  | instr _ | nop _ => exact absurd hz (Nat.ne_of_gt (layout.instrSize_pos i))
  | label _ => rfl
  | byteArray bs => simp [Directive.interp, ByteArray.isEmpty, show bs.size = 0 from hz]
  | word bytes _ => simp [Directive.interp, show bytes = 0 from hz]
  | align _ _ => simp [Directive.interp, hp]
  | nops bytes => simp [Directive.interp, show bytes = 0 from hz]

def Executable.step (cfg : Config) (e : Executable) (s : MachineState cfg.bits)
    (ret : MachineState cfg.bits → Effects cfg.bits) : Effects cfg.bits :=
  let := e.labels
  Directives.interp cfg (e.directivesAtAddress s.pc) s.data s.pc fun pc s => ret ⟨s, pc⟩

/-! ## Concrete Evaluators for Testing -/

partial def Executable.eval (cfg : Config) (e : Executable) (s : MachineState cfg.bits)
    (until_ : MachineState cfg.bits → Bool) : Except String (MachineState cfg.bits) :=
  if until_ s then .ok s else do
    let s' ← (Executable.step cfg e s .done).run (hash s.1.regs)
    eval cfg e s' until_

def Instr.fakeSize (_ : Instr) : Nat := 4

def Program.fakeLayout (prog : Program) (start : Int64 := 0x10000) : Executable :=
  let layout : Layout prog := {
    start := start
    instrSize i := match prog[i]? with
      | some (.instr instr) => instr.fakeSize
      | _ => 4
    instrSize_pos i := by grind [Instr.fakeSize]
    alignSize _ := 0
  }
  layout.apply prog

/-- info: Except.ok 0x0000003a#32 -/
#guard_msgs in
#eval
  let prog : Program := [
    .label "main",
    .instr ⟨.LW .a0 { base := .sp, offset := 0 }⟩,
    .instr ⟨.ADDI .a0 .a0 0x10⟩,
    .instr ⟨.SW .a0 { base := .sp, offset := 0 }⟩,
    .instr ⟨.LW .a1 { base := .sp, offset := 0 }⟩]
  let exe := Program.fakeLayout prog
  let := exe.labels
  let start := label! "main"
  let data : MachineData 32 := { dmem := Mem.storeInt {} 0x100#32 4 42, regs := { X2 := 0x100#32 } }
  (Executable.eval .rv32im exe { data, pc := start }
    (fun st => st.pc == exe.addrOf prog.length)).map (·.data.regs.X11)

end

public meta section

deriving instance Lean.ToExpr for RegFile
deriving instance Lean.ToExpr for CsrFile

end

end Kraken.RISCV
