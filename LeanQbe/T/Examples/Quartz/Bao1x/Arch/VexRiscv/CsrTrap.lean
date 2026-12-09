/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Arch.Prelude
public import LeanQbe.T.Examples.Quartz.Bao1x.Arch.WfHelpers
public import LeanQbe.T.Examples.Quartz.Bao1x.Arch.VexRiscv.Types
meta import LeanQbe.T.Examples.Quartz.Elab.QuartzTermElab
meta import LeanQbe.T.Examples.Quartz.Elab.EnumElab
meta import LeanQbe.T.Examples.Quartz.Elab.StructElab

/-!
# VexRiscv Privileged CSR, Privilege Mode & Trap/`MRET`/`SRET` Subsystem (V2, `709` FF)
  (`LeanQbe.T.Examples.Quartz.Bao1x.Arch.VexRiscv.CsrTrap`)

Clean Stage 2/3 Quartz V2 architectural specification of the unified `709`-flop `VexRiscvAxi4`
privileged CSR, `satp`/`mstatus.{mxr,sum,mprv}` bank, interrupt controller, 4-stage exception
aggregator, and trap/`MRET`/`SRET` machine (`CsrFile` `590` FF + `CsrMicro` `119` FF = `709` FF):
- Totalized `quartz_enum!`s (`PrivMode` with `reserved2`, `IrqCode` with `reserved6..7`) plus
  `.isArch` predicates (Decision 8).
- Named 37-constructor `inductive CsrId` with shared `pack`/`unpack` helpers per multi-field CSR,
  OR-of-gated-terms `csrReadWord` (+ priority bit-9 SEIP RMW patch), paired M/S `TrapRegs`,
  `target := max(effPriv, delegTarget)` preserving `PrivMode.reserved2`, and per-field pre-state
  event-patch merge (`rst > csrWrite > xret > trap > hwTick`) preserving split-half `mcycle`/
  `minstret` updates and simultaneous `mretRaw ∧ sTrapEnter` independence (Decision 16, §5).
- Clean 4-wave exports (`csrTrapEarly`, `csrRmw`, `csrTrapNext` with explicit top-level `rst`).
- Strictly RTL + `.Wf` proofs (`<= std3`, `0` warnings, `0` `sorry`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Arch.VexRiscv.CsrTrap

open LeanQbe.T.Examples.Quartz
open LeanQbe.T.Examples.Quartz.Backend
open LeanQbe.T.Examples.Quartz.Elab
open LeanQbe.T.Examples.Quartz.Bao1x.Arch
open LeanQbe.T.Examples.Quartz.Bao1x.Arch.VexRiscv

public section

/-! ## 1. Totalized Hardware Enumerations & `709`-FF State Records (`CsrFile` 590 + `CsrMicro` 119)
-/

-- RISC-V Privilege levels (`U=0, S=1, reserved2=2, M=3`).
quartz_enum! (width := 2) PrivMode where
  | user       := 0
  | supervisor := 1
  | reserved2  := 2
  | machine    := 3

-- RISC-V 3-bit shifted interrupt priority code (`mcause/scause[3:0] = (IrqCode << 1) | 1`).
quartz_enum! (width := 3) IrqCode where
  | ssi       := 0
  | msi       := 1
  | sti       := 2
  | mti       := 3
  | sei       := 4
  | mei       := 5
  | reserved6 := 6
  | reserved7 := 7

-- 10-FF unified `mstatus`/`sstatus` architectural register (including Sv32 `mxr`/`sum`/`mprv`).
quartz_struct! MstatusStateRec where
  mpp  : PrivMode
  spp  : BitVec 1
  mie  : BitVec 1
  mpie : BitVec 1
  sie  : BitVec 1
  spie : BitVec 1
  mxr  : BitVec 1
  sum  : BitVec 1
  mprv : BitVec 1

-- 32-FF Sv32 `satp` register (`mode[31]`, `asid[30:22]`, `ppn[21:0]`).
quartz_struct! SatpStateRec where
  mode : BitVec 1
  asid : BitVec 9
  ppn  : BitVec 22

-- 133-FF paired M/S trap register bank (`tvec`, `epc`, `cause`, `tval`, `scratch`).
quartz_struct! TrapRegsRec where
  tvecBase  : BitVec 30
  tvecMode  : BitVec 2
  epc       : BitVec 32
  causeIrq  : BitVec 1
  causeCode : BitVec 4
  tval      : BitVec 32
  scratch   : BitVec 32

-- 112-FF external and standard interrupt CSR bank.
quartz_struct! IrqCsrsStateRec where
  extIrqPending : BitVec 32
  mExtIrqMask   : BitVec 32
  sExtIrqMask   : BitVec 32
  mideleg       : BitVec 3
  mie           : BitVec 3
  mip           : BitVec 3
  sie           : BitVec 3
  sip           : BitVec 4

-- 28-FF `misa` register (`base[31:30]`, `ext[25:0]`).
quartz_struct! MisaStateRec where
  base : BitVec 2
  ext  : BitVec 26

-- 590-FF architectural privileged CSR file (`2 + 10 + 32 + 12 + 2×133 + 112 + 28 + 128 = 590`).
quartz_struct! CsrFileRec where
  privilege : PrivMode
  mstatus   : MstatusStateRec
  satp      : SatpStateRec
  medeleg   : BitVec 12
  mTrap     : TrapRegsRec
  sTrap     : TrapRegsRec
  irqCsrs   : IrqCsrsStateRec
  misa      : MisaStateRec
  mcycle    : BitVec 64
  minstret  : BitVec 64

-- 5-FF latched highest-priority pending interrupt.
quartz_struct! PendingIrqStateRec where
  valid       : BitVec 1
  targetPrivM : BitVec 1
  code        : IrqCode

-- 44-FF 4-stage pipeline exception aggregator & 3-stage interrupt liberator state.
quartz_struct! ExcPipeStateRec where
  excValids    : BitVec 4
  excCode      : BitVec 4
  excBadAddr   : BitVec 32
  hadException : BitVec 1
  libPcValids  : BitVec 3

-- 119-FF microarchitectural CSR/trap pipeline state (`5 + 1 + 44 + 37 + 32 = 119`).
quartz_struct! CsrMicroRec where
  pendingIrq    : PendingIrqStateRec
  wfiWake       : BitVec 1
  excPipe       : ExcPipeStateRec
  csrDecOh      : BitVec 37
  pipelinedRead : BitVec 32

-- Unified 709-FF privileged CSR & trap state (`590 + 119 = 709`).
quartz_struct! CsrTrapStateRec where
  file  : CsrFileRec
  micro : CsrMicroRec

/-! ## 2. Four-Wave Cross-Unit & Kernel Interface Records (`quartz_struct!`) -/

-- WriteBack early trap/exception inputs for Wave 1.
quartz_struct! CsrWbEarlyInRec where
  isValid            : BitVec 1
  memEnable          : BitVec 1
  dcacheRedo         : BitVec 1
  envCtrl            : EnvCtrl
  inst29_28          : BitVec 2
  dcacheMmuException : BitVec 1
  dcacheAccessError  : BitVec 1
  dcacheUnaligned    : BitVec 1



-- Wave-2 Zicsr read-modify-write input (`CsrRmwIn`).
quartz_struct! CsrRmwInRec where
  csrDecOh    : BitVec 37
  sipSoftSeip : BitVec 1
  csrReadWord : BitVec 32
  src1        : BitVec 32
  funct3Lo2   : BitVec 2

-- Wave-2 Zicsr read-modify-write output (`CsrRmwOut`).
quartz_struct! CsrRmwOutRec where
  csrWdata : BitVec 32

-- Wave-3 precomputed pipeline stage control consumed by Wave 4 (`CsrStageCtrlIn`).
quartz_struct! CsrStageCtrlInRec where
  decStuck       : BitVec 1
  decFlushed     : BitVec 1
  exeStuck       : BitVec 1
  memStuck       : BitVec 1
  wbStuck        : BitVec 1
  memBranchFire  : BitVec 1
  exeEbreakFlush : BitVec 1

-- Decode-stage late inputs for Wave 4 exception pipe & Zicsr address decode latch.
quartz_struct! CsrDecodeNextInRec where
  inst             : BitVec 32
  liberatorReady   : BitVec 1
  instLegal        : BitVec 1
  iBusValid        : BitVec 1
  iBusCacheMiss    : BitVec 1
  iBusMmuRefilling : BitVec 1
  iBusMmuException : BitVec 1
  iBusError        : BitVec 1
  iBusPcHi         : BitVec 30

-- Execute-stage late inputs for Wave 4 CSR write fire & exception detection.
quartz_struct! CsrExecuteNextInRec where
  isValid    : BitVec 1
  isCsr      : BitVec 1
  csrReadOp  : BitVec 1
  csrWriteOp : BitVec 1
  envCtrl    : EnvCtrl
  inst       : BitVec 32

-- WriteBack-stage late inputs for Wave 4 trap frame & `minstret`.
quartz_struct! CsrWbNextInRec where
  isValid            : BitVec 1
  memWr              : BitVec 1
  pc                 : BitVec 32
  badAddr            : BitVec 32
  dcacheMmuException : BitVec 1
  dcacheUnaligned    : BitVec 1



-- Internal kernel input for `trapDetect`.
quartz_struct! TrapDetectInRec where
  effPriv        : PrivMode
  hadException   : BitVec 1
  irqValid       : BitVec 1
  irqTargetPrivM : BitVec 1
  excPend3_1     : BitVec 3
  libPcValid2    : BitVec 1
  dbgHalt        : BitVec 1
  dbgStep        : BitVec 1
  medeleg        : BitVec 12
  excCode        : BitVec 4
  wbValid        : BitVec 1
  wbMemEn        : BitVec 1
  dcWbRedo       : BitVec 1
  wbEnvCtrl      : EnvCtrl
  wbInst29_28    : BitVec 2

-- Internal kernel input for `irqArb`.
quartz_struct! IrqArbInRec where
  effPriv : PrivMode
  mMie    : BitVec 1
  sSie    : BitVec 1
  mideleg : BitVec 3
  mie     : BitVec 3
  mip     : BitVec 3
  sie     : BitVec 3
  sip     : BitVec 4

-- Internal kernel input for `csrReadWord`.
quartz_struct! CsrReadInRec where
  file     : CsrFileRec
  csrDecOh : BitVec 37

end

@[expose] public section

/-! ## 3. Architectural Predicates, QType Abbrevs & 37-Constructor `CsrId` Table -/

/-- Architectural (non-reserved) privilege encodings (`U`, `S`, `M`). -/
def PrivMode.isArch : PrivMode → Prop
  | .reserved2 => False
  | _          => True

/-- Architectural (non-reserved) interrupt priority codes (`ssi..mei`). -/
def IrqCode.isArch : IrqCode → Prop
  | .reserved6 | .reserved7 => False
  | _                       => True

abbrev MstatusState    : QType := MstatusStateRec.qtype
abbrev SatpState       : QType := SatpStateRec.qtype
abbrev TrapRegs        : QType := TrapRegsRec.qtype
abbrev IrqCsrsState    : QType := IrqCsrsStateRec.qtype
abbrev MisaState       : QType := MisaStateRec.qtype
abbrev CsrFile         : QType := CsrFileRec.qtype
abbrev PendingIrqState : QType := PendingIrqStateRec.qtype
abbrev ExcPipeState    : QType := ExcPipeStateRec.qtype
abbrev CsrMicro        : QType := CsrMicroRec.qtype
abbrev CsrTrapState    : QType := CsrTrapStateRec.qtype
abbrev CsrSel          : QType := .bits 37

abbrev CsrWbEarlyIn    : QType := CsrWbEarlyInRec.qtype
abbrev CsrTrapEarlyIn : QType := .struct "CsrTrapEarlyIn"
  [ ("st", CsrTrapState), ("debug", DebugCoreCtrl), ("exeValid", .bool)
  , ("exeEnvCtrl", EnvCtrl.qtype), ("wb", CsrWbEarlyIn) ]

abbrev TrapDetectOut : QType := .struct "TrapDetectOut"
  [ ("irqActive", .bool), ("asyncIrqFire", .bool), ("anyTrap", .bool)
  , ("mTrapEnter", .bool), ("sTrapEnter", .bool), ("wbIsXret", .bool)
  , ("mretRaw", .bool), ("sretRaw", .bool), ("wbRedo", .bool)
  , ("wbJump", WbRedirectOut) ]

abbrev CsrTrapEarlyOut : QType := .struct "CsrTrapEarlyOut"
  [ ("effPriv", PrivMode.qtype), ("mmuCsrView", MmuCsrView), ("inWfi", .bool)
  , ("csrReadWord", .bits 32), ("pipelinedCsrRead", .bits 32)
  , ("wbException", .bool), ("wbDcExc", .bool)
  , ("wbTrap", TrapDetectOut), ("wbJump", WbRedirectOut) ]
abbrev CsrRmwIn        : QType := CsrRmwInRec.qtype
abbrev CsrRmwOut       : QType := CsrRmwOutRec.qtype
abbrev CsrStageCtrlIn  : QType := CsrStageCtrlInRec.qtype
abbrev CsrDecodeNextIn : QType := CsrDecodeNextInRec.qtype
abbrev CsrExecuteNextIn : QType := CsrExecuteNextInRec.qtype
abbrev CsrWbNextIn     : QType := CsrWbNextInRec.qtype
abbrev CsrTrapNextIn : QType := .struct "CsrTrapNextIn"
  [ ("rst", .bool), ("st", CsrTrapState), ("early", CsrTrapEarlyOut)
  , ("rmw", CsrRmwOut), ("ctrl", CsrStageCtrlIn), ("extIrq", .bits 32)
  , ("dec", CsrDecodeNextIn), ("exe", CsrExecuteNextIn), ("wb", CsrWbNextIn)
  , ("debug", DebugCoreCtrl) ]
abbrev TrapDetectIn    : QType := TrapDetectInRec.qtype
abbrev IrqArbIn        : QType := IrqArbInRec.qtype
abbrev CsrReadIn       : QType := CsrReadInRec.qtype

/-- Complete 37-entry VexRiscv architectural CSR identifier enumeration (sorted by 12-bit address:
indices `0..25` are R/W `< 0xC00`; indices `26..36` are R/O `≥ 0xC00`). -/
inductive CsrId where
  | sstatus | sie | stvec | sscratch | sepc | scause | stval | sip | satp
  | mstatus | misa | medeleg | mideleg | mie | mtvec | mscratch | mepc | mcause | mtval | mip
  | sExtIrqMask | mcycle | minstret | mcycleh | minstreth | mExtIrqMask
  | cycle | instret | cycleh | instreth | customCc0 | sExtIrqPend
  | mvendorid | marchid | mimpid | mhartid | mExtIrqPend
  deriving DecidableEq, Repr

/-- Exact 12-bit RISC-V CSR address for each `CsrId`. -/
def CsrId.addr12 : CsrId → BitVec 12
  | .sstatus     => 0x100#12 | .sie         => 0x104#12 | .stvec       => 0x105#12
  | .sscratch    => 0x140#12 | .sepc        => 0x141#12 | .scause      => 0x142#12
  | .stval       => 0x143#12 | .sip         => 0x144#12 | .satp        => 0x180#12
  | .mstatus     => 0x300#12 | .misa        => 0x301#12 | .medeleg     => 0x302#12
  | .mideleg     => 0x303#12 | .mie         => 0x304#12 | .mtvec       => 0x305#12
  | .mscratch    => 0x340#12 | .mepc        => 0x341#12 | .mcause      => 0x342#12
  | .mtval       => 0x343#12 | .mip         => 0x344#12 | .sExtIrqMask => 0x9C0#12
  | .mcycle      => 0xB00#12 | .minstret    => 0xB02#12 | .mcycleh     => 0xB80#12
  | .minstreth   => 0xB82#12 | .mExtIrqMask => 0xBC0#12 | .cycle       => 0xC00#12
  | .instret     => 0xC02#12 | .cycleh      => 0xC80#12 | .instreth    => 0xC82#12
  | .customCc0   => 0xCC0#12 | .sExtIrqPend => 0xDC0#12 | .mvendorid   => 0xF11#12
  | .marchid     => 0xF12#12 | .mimpid      => 0xF13#12 | .mhartid     => 0xF14#12
  | .mExtIrqPend => 0xFC0#12

/-- Canonical sorted list of all 37 `CsrId`s (`idx 0..36`). -/
def CsrId.all : List CsrId :=
  [ .sstatus, .sie, .stvec, .sscratch, .sepc, .scause, .stval, .sip, .satp
  , .mstatus, .misa, .medeleg, .mideleg, .mie, .mtvec, .mscratch, .mepc, .mcause, .mtval, .mip
  , .sExtIrqMask, .mcycle, .minstret, .mcycleh, .minstreth, .mExtIrqMask
  , .cycle, .instret, .cycleh, .instreth, .customCc0, .sExtIrqPend
  , .mvendorid, .marchid, .mimpid, .mhartid, .mExtIrqPend ]

/-- Bit index `0..36` of each `CsrId` inside `CsrSel` (`BitVec 37`). -/
def CsrId.bitIdx : CsrId → Nat
  | .sstatus     => 0  | .sie         => 1  | .stvec       => 2  | .sscratch    => 3
  | .sepc        => 4  | .scause      => 5  | .stval       => 6  | .sip         => 7
  | .satp        => 8  | .mstatus     => 9  | .misa        => 10 | .medeleg     => 11
  | .mideleg     => 12 | .mie         => 13 | .mtvec       => 14 | .mscratch    => 15
  | .mepc        => 16 | .mcause      => 17 | .mtval       => 18 | .mip         => 19
  | .sExtIrqMask => 20 | .mcycle      => 21 | .minstret    => 22 | .mcycleh     => 23
  | .minstreth   => 24 | .mExtIrqMask => 25 | .cycle       => 26 | .instret     => 27
  | .cycleh      => 28 | .instreth    => 29 | .customCc0   => 30 | .sExtIrqPend => 31
  | .mvendorid   => 32 | .marchid     => 33 | .mimpid      => 34 | .mhartid     => 35
  | .mExtIrqPend => 36

/-- Taped-out CramSoC external IRQ pin mask (`{0..23, 30}`). -/
def cpuIrqPinMask : BitVec 32 := 0x40FFFFFF#32

/-! ## 4. Tier-1 Leaf `QExpr` Combinators & Multi-Field CSR `pack`/`unpack` -/

section Combinators
variable {var : QType → Type} {fn : QType → QType → Type}

/-- Zero-gate MSB-first 12-bit CSR address comparator packer (`cs.length` bits). -/
def evalZicsrDecodeMsb (addr : QExpr var fn (.bits 12)) :
    (cs : List CsrId) → QExpr var fn (.bits cs.length)
  | [] => .const 0#0
  | c :: rest =>
    .binop .app (evalZicsrDecodeMsb addr rest)
      (.binop .eqBits addr (.const c.addr12))

/-- Bitwise-OR reduction of a list of `w`-bit Quartz expressions. -/
def qOrList (w : Nat) : List (QExpr var fn (.bits w)) → QExpr var fn (.bits w)
  | [] => .const (BitVec.ofNat w 0)
  | [x] => x
  | x :: xs => .binop .or x (qOrList w xs)

/-- Select decoded one-hot bit for `id : CsrId` from `dec37 : CsrSel`. -/
@[reducible] def csel (dec37 : QExpr var fn CsrSel) (id : CsrId) : QExpr var fn .bool :=
  .unop (.slice id.bitIdx 1) dec37

/-- Single-view CSR write strobe `fire && csel dec37 id`. -/
@[reducible] def csrWr (fire : QExpr var fn .bool) (dec37 : QExpr var fn CsrSel) (id : CsrId) :
    QExpr var fn .bool :=
  (quartz| $fire && $csel($dec37, $id))

/-- Dual-view CSR write strobe `fire && (csel dec37 a || csel dec37 b)` (e.g. `mstatus`/`sstatus`).
-/
@[reducible] def csrWr2 (fire : QExpr var fn .bool) (dec37 : QExpr var fn CsrSel)
    (a b : CsrId) : QExpr var fn .bool :=
  (quartz| $fire && ($csel($dec37, $a) || $csel($dec37, $b)))

/-- One-hot gated 32-bit CSR read term (`sel ? val : 0`). -/
@[reducible] def muxWord (sel : QExpr var fn .bool) (v : QExpr var fn (.bits 32)) :
    QExpr var fn (.bits 32) :=
  (quartz| if $sel then $v else 0#32)

/-- Pack supervisor-visible `sstatus` view of unified `MstatusState`. -/
@[reducible] def packSstatus (ms : QExpr var fn MstatusState) : QExpr var fn (.bits 32) :=
  (quartz| 0#12 ++ $ms.mxr ++ $ms.sum ++ $ms.mprv ++ 0#8 ++
           $ms.spp ++ 0#2 ++ $ms.spie ++ 0#3 ++ $ms.sie ++ 0#1)

/-- Pack machine-only `mstatus` extension bits (`MPP`, `MPIE`, `MIE`). -/
@[reducible] def packMstatusEx (ms : QExpr var fn MstatusState) : QExpr var fn (.bits 32) :=
  (quartz| 0#19 ++ $ms.mpp ++ 0#3 ++ $ms.mpie ++ 0#3 ++ $ms.mie ++ 0#3)

/-- Pack `satp` (`mode[31] ++ asid[30:22] ++ ppn[21:0]`). -/
@[reducible] def packSatp (s : QExpr var fn SatpState) : QExpr var fn (.bits 32) :=
  (quartz| $s.mode ++ $s.asid ++ $s.ppn)

/-- Pack `mtvec`/`stvec` (`tvecBase ++ tvecMode`). -/
@[reducible] def packTvec (t : QExpr var fn TrapRegs) : QExpr var fn (.bits 32) :=
  (quartz| $t.tvecBase ++ $t.tvecMode)

/-- Pack `mcause`/`scause` (`causeIrq ++ 0#27 ++ causeCode`). -/
@[reducible] def packCause (t : QExpr var fn TrapRegs) : QExpr var fn (.bits 32) :=
  (quartz| $t.causeIrq ++ 0#27 ++ $t.causeCode)

/-- Pack `misa` (`base ++ 0#4 ++ ext`). -/
@[reducible] def packMisa (m : QExpr var fn MisaState) : QExpr var fn (.bits 32) :=
  (quartz| $m.base ++ 0#4 ++ $m.ext)

/-- Pack 3-bit supervisor interrupt bits (`[9, 5, 1]`) for `sie`/`sip`/`mideleg`. -/
@[reducible] def packSbits (v : QExpr var fn (.bits 3)) : QExpr var fn (.bits 32) :=
  (quartz| 0#22 ++ $v[2] ++ 0#3 ++ $v[1] ++ 0#3 ++ $v[0] ++ 0#1)

/-- Pack 3-bit machine interrupt bits (`[11, 7, 3]`) for `mie`/`mip`. -/
@[reducible] def packMbits (v : QExpr var fn (.bits 3)) : QExpr var fn (.bits 32) :=
  (quartz| 0#20 ++ $v[2] ++ 0#3 ++ $v[1] ++ 0#3 ++ $v[0] ++ 0#3)

/-- Unpack 3-bit supervisor interrupt bits (`[9, 5, 1]`) from CSR write data. -/
@[reducible] def unpackSbits (w : QExpr var fn (.bits 32)) : QExpr var fn (.bits 3) :=
  (quartz| $w[9] ++ $w[5] ++ $w[1])

/-- Unpack 3-bit machine interrupt bits (`[11, 7, 3]`) from CSR write data. -/
@[reducible] def unpackMbits (w : QExpr var fn (.bits 32)) : QExpr var fn (.bits 3) :=
  (quartz| $w[11] ++ $w[7] ++ $w[3])

/-- Pack 12 implemented `medeleg` bits into architectural bit positions. -/
@[reducible] def packMedeleg (med : QExpr var fn (.bits 12)) : QExpr var fn (.bits 32) :=
  (quartz| 0#16 ++ $med[11] ++ 0#1 ++ $med[10:9] ++ 0#2 ++ $med[8:3] ++ 0#1 ++ $med[2:0])

/-- Unpack 12 implemented `medeleg` bits from CSR write data. -/
@[reducible] def unpackMedeleg (w : QExpr var fn (.bits 32)) : QExpr var fn (.bits 12) :=
  (quartz| $w[15] ++ $w[13:12] ++ $w[9:4] ++ $w[2:0])

/-- Delegatable exception lookup matching `medeleg` (`12` implemented bits). -/
def medelegHit (med : QExpr var fn (.bits 12)) (code : QExpr var fn (.bits 4)) :
    QExpr var fn .bool :=
  (quartz|
    match $code with
    | 0#4  => $med[0]  | 1#4  => $med[1]  | 2#4  => $med[2]  | 4#4  => $med[3]
    | 5#4  => $med[4]  | 6#4  => $med[5]  | 7#4  => $med[6]  | 8#4  => $med[7]
    | 9#4  => $med[8]  | 12#4 => $med[9]  | 13#4 => $med[10] | 15#4 => $med[11]
    | _    => false)

/-- Per-field pre-state event-patch merge for `MIE`/`SIE` (`rst > csrWrite > xret > trap`). -/
@[reducible] def updStatusIe (rst wr wbit xret pie trapEnter cur : QExpr var fn .bool) :
    QExpr var fn .bool :=
  (quartz| if $rst then false else if $wr then $wbit else if $xret then $pie else if $trapEnter
    then false else $cur)

/-- Per-field pre-state event-patch merge for `MPIE`/`SPIE` (`rst > csrWrite > xret > trap`). -/
@[reducible] def updStatusPie (rst wr wbit xret trapEnter curIe curPie : QExpr var fn .bool) :
    QExpr var fn .bool :=
  (quartz| if $rst then false else if $wr then $wbit else if $xret then true else if $trapEnter
    then $curIe else $curPie)

/-- CEC guardrail (§5): split-half 64-bit counter update (`mcycle`/`minstret`) so writing one
32-bit half still allows `hwTick` (`+1`) on the other half in the same cycle. -/
@[reducible] def updCounter64 (rst wrHi wrLo : QExpr var fn .bool)
    (wdata : QExpr var fn (.bits 32)) (base : QExpr var fn (.bits 64)) : QExpr var fn (.bits 64) :=
  (quartz| if $rst then 0#64 else ((if $wrHi then $wdata else $base[63:32]) ++
    (if $wrLo then $wdata else $base[31:0])))

/-- Paired M/S `TrapRegs` next-state update (`hasTvecReset = true` for `mtvec`, `false` for
  `stvec`).
-/
@[reducible] def updateTrapRegs (hasTvecReset : Bool)
    (rst wrTvec wrEpc wrCause wrTval wrScratch trapEnter hadException : QExpr var fn .bool)
    (wdata wbPc excBadAddr : QExpr var fn (.bits 32))
    (trapCode4 : QExpr var fn (.bits 4))
    (cur : QExpr var fn TrapRegs) : QEExpr var fn TrapRegs :=
  let tvecBaseNext : QExpr var fn (.bits 30) :=
    if hasTvecReset then (quartz| if $rst then 0x18000000#30 else if $wrTvec
      then $wdata[31:2] else $cur.tvecBase)
    else                 (quartz| if $wrTvec then $wdata[31:2] else $cur.tvecBase)
  let tvecModeNext : QExpr var fn (.bits 2) :=
    if hasTvecReset then (quartz| if $rst then 0#2 else if $wrTvec
      then $wdata[1:0] else $cur.tvecMode)
    else                 (quartz| if $wrTvec then $wdata[1:0] else $cur.tvecMode)
  (quartz|
    { tvecBase  := $tvecBaseNext
    , tvecMode  := $tvecModeNext
    , epc       := if $wrEpc   then $wdata      else if $trapEnter then $wbPc else $cur.epc
    , causeIrq  :=
      if $wrCause then $wdata[31]  else if $trapEnter then !$hadException else $cur.causeIrq
    , causeCode :=
      if $wrCause then $wdata[3:0] else if $trapEnter then $trapCode4 else $cur.causeCode
    , tval      := if $wrTval  then $wdata
                   else if ($trapEnter && $hadException) then $excBadAddr else $cur.tval
    , scratch   := if $wrScratch then $wdata else $cur.scratch : TrapRegs })

end Combinators

/-! ## 5. Tier-2 Reusable `QEExpr` Architectural Kernels -/

/-- **Kernel A:** Zero-gate-packed 37-CSR Zicsr 12-bit address decoder (`CsrId.all`). -/
def zicsrDecode37Body {var fn} (addr : var (.bits 12)) : QEExpr var fn CsrSel :=
  .ret (evalZicsrDecodeMsb (.var addr) CsrId.all.reverse)

/-- **Kernel B:** WriteBack Trap Delegation (`target := max(effPriv, delegTarget)` preserving
`PrivMode.reserved2` exact behavior) & 5-way PC-Redirect strobe generator. -/
def trapDetectBody {var fn} (i : var TrapDetectIn) : QEExpr var fn TrapDetectOut :=
  (quartz|
    let irqActive    := i.irqValid && !(i.dbgHalt || i.dbgStep)
    let asyncIrqFire := irqActive && (i.excPend3_1 == 0#3) && i.libPcValid2
    let anyTrap      := i.hadException || asyncIrqFire
    let medHit       := $medelegHit(i.medeleg, i.excCode)
    let delegTarget  := if medHit then PrivMode.supervisor else PrivMode.machine
    -- CEC guardrail (§5): `target := max(effPriv, delegTarget)` preserves `PrivMode.reserved2`:
    -- when `effPriv = reserved2` and `medHit = true`, `target = reserved2`, so `target[1] = 1`
    -- (firing `doMTrapJump`), while `target == machine` and `target == supervisor` are both false!
    let target       := if i.hadException then
                          (if i.effPriv >= delegTarget then i.effPriv else delegTarget)
                        else
                          (if i.irqTargetPrivM then PrivMode.machine else PrivMode.supervisor)
    let tgtIsM       := target == PrivMode.machine
    let tgtIsS       := target == PrivMode.supervisor
    let tp1          := target[1]
    let wbIsXret     := i.wbValid && (i.wbEnvCtrl == EnvCtrl.xret)
    let xretV28      := wbIsXret && i.wbInst29_28[0]
    let mretRaw      := xretV28 && i.wbInst29_28[1]
    let sretRaw      := xretV28 && !i.wbInst29_28[1]
    let wbRedo       := i.wbValid && i.wbMemEn && i.dcWbRedo
    let csrJumpValid := (anyTrap || wbIsXret) && !wbRedo
    let redir : WbRedirectOut :=
      { doMTrapJump    := csrJumpValid && !xretV28 && tp1
      , doSTrapJump    := csrJumpValid && !xretV28 && tgtIsS
      , doMretJump     := csrJumpValid && mretRaw
      , doSretJump     := csrJumpValid && sretRaw
      , doWbPcRedoJump := wbRedo }
    { irqActive    := irqActive
    , asyncIrqFire := asyncIrqFire
    , anyTrap      := anyTrap
    , mTrapEnter   := anyTrap && tgtIsM
    , sTrapEnter   := anyTrap && tgtIsS
    , wbIsXret     := wbIsXret
    , mretRaw      := mretRaw
    , sretRaw      := sretRaw
    , wbRedo       := wbRedo
    , wbJump       := redir : TrapDetectOut })

/-- **Kernel C:** RISC-V Priv §3.1.9 M/S/U Interrupt Priority & Delegation Arbitrator
(`MEI (11) > MSI (3) > MTI (7) > SEI (9) > SSI (1) > STI (5)`). -/
def irqArbBody {var fn} (i : var IrqArbIn) : QEExpr var fn PendingIrqState :=
  (quartz|
    let mGlob  := (i.effPriv != PrivMode.machine) || i.mMie
    let sGlob  := (i.effPriv == PrivMode.user) || ((i.effPriv == PrivMode.supervisor) && i.sSie)
    let sipEff := (i.sip[2] || i.sip[3]) ++ i.sip[1:0]
    let mStd   := i.mip &&& i.mie
    let sEn    := sipEff &&& i.sie
    let mDelS  := sEn &&& (~~~i.mideleg)
    let sDelS  := sEn &&& i.mideleg
    let anyM   := mGlob && ((mStd != 0#3) || (mDelS != 0#3))
    let anyS   := sGlob && (sDelS != 0#3)
    let mCode  := if (mGlob && mStd[2]) then IrqCode.mei
                  else if (mGlob && mStd[0]) then IrqCode.msi
                  else if (mGlob && mStd[1]) then IrqCode.mti
                  else if (mGlob && mDelS[2]) then IrqCode.sei
                  else if (mGlob && mDelS[0]) then IrqCode.ssi
                  else IrqCode.sti
    let sCode  := if (sGlob && sDelS[2]) then IrqCode.sei
                  else if (sGlob && sDelS[0]) then IrqCode.ssi
                  else IrqCode.sti
    { valid := anyM || anyS, targetPrivM := anyM,
      code := if anyM then mCode else sCode : PendingIrqState })

/-- **Kernel D:** OR-of-gated-terms 37-CSR 32-bit Architectural Read Mux (`csrReadWord`). -/
def csrReadWordBody {var fn} (i : var CsrReadIn) : QEExpr var fn (.bits 32) :=
  (quartz|
    let cf := i.file; let ms := cf.mstatus; let ic := cf.irqCsrs
    let mt := cf.mTrap; let st := cf.sTrap; let oh := i.csrDecOh
    let sipEff    := (ic.sip[2] || ic.sip[3]) ++ ic.sip[1:0]
    let sstatusW  := $packSstatus(ms)
    let mstatusEx := $packMstatusEx(ms)
    let sieW      := $packSbits(ic.sie)
    let mieEx     := $packMbits(ic.mie)
    let sipW      := $packSbits(sipEff)
    let mipEx     := $packMbits(ic.mip)
    let midelegW  := $packSbits(ic.mideleg)
    let medelegW  := $packMedeleg(cf.medeleg)
    let constIdsW := 0#6 ++ $csel(oh, CsrId.customCc0) ++ 0#12 ++ $csel(oh,
      CsrId.customCc0) ++ 0#10 ++
                     ($csel(oh, CsrId.marchid) || $csel(oh, CsrId.mimpid)) ++
                     ($csel(oh, CsrId.mvendorid) || $csel(oh, CsrId.mimpid))
    $(qOrList 32
      [ muxWord (quartz| $csel(oh, CsrId.sstatus) || $csel(oh, CsrId.mstatus)) (quartz| sstatusW)
      , muxWord (quartz| $csel(oh, CsrId.mstatus)) (quartz| mstatusEx)
      , muxWord (quartz| $csel(oh, CsrId.sie) || $csel(oh, CsrId.mie)) (quartz| sieW)
      , muxWord (quartz| $csel(oh, CsrId.mie)) (quartz| mieEx)
      , muxWord (quartz| $csel(oh, CsrId.sip) || $csel(oh, CsrId.mip)) (quartz| sipW)
      , muxWord (quartz| $csel(oh, CsrId.mip)) (quartz| mipEx)
      , muxWord (quartz| $csel(oh, CsrId.stvec)) (quartz| $packTvec(st))
      , muxWord (quartz| $csel(oh, CsrId.sscratch)) (quartz| st.scratch)
      , muxWord (quartz| $csel(oh, CsrId.sepc)) (quartz| st.epc)
      , muxWord (quartz| $csel(oh, CsrId.scause)) (quartz| $packCause(st))
      , muxWord (quartz| $csel(oh, CsrId.stval)) (quartz| st.tval)
      , muxWord (quartz| $csel(oh, CsrId.satp)) (quartz| $packSatp(cf.satp))
      , muxWord (quartz| $csel(oh, CsrId.misa)) (quartz| $packMisa(cf.misa))
      , muxWord (quartz| $csel(oh, CsrId.medeleg)) (quartz| medelegW)
      , muxWord (quartz| $csel(oh, CsrId.mideleg)) (quartz| midelegW)
      , muxWord (quartz| $csel(oh, CsrId.mtvec)) (quartz| $packTvec(mt))
      , muxWord (quartz| $csel(oh, CsrId.mscratch)) (quartz| mt.scratch)
      , muxWord (quartz| $csel(oh, CsrId.mepc)) (quartz| mt.epc)
      , muxWord (quartz| $csel(oh, CsrId.mcause)) (quartz| $packCause(mt))
      , muxWord (quartz| $csel(oh, CsrId.mtval)) (quartz| mt.tval)
      , muxWord (quartz| $csel(oh, CsrId.sExtIrqMask)) (quartz| ic.sExtIrqMask)
      , muxWord (quartz| $csel(oh, CsrId.mExtIrqMask)) (quartz| ic.mExtIrqMask)
      , muxWord (quartz| $csel(oh, CsrId.sExtIrqPend)) (quartz| ic.extIrqPending &&& ic.sExtIrqMask)
      , muxWord (quartz| $csel(oh, CsrId.mExtIrqPend)) (quartz| ic.extIrqPending &&& ic.mExtIrqMask)
      , muxWord (quartz| $csel(oh, CsrId.mcycle) || $csel(oh,
        CsrId.cycle)) (quartz| cf.mcycle[31:0])
      , muxWord (quartz| $csel(oh, CsrId.mcycleh) || $csel(oh,
        CsrId.cycleh)) (quartz| cf.mcycle[63:32])
      , muxWord (quartz| $csel(oh, CsrId.minstret) || $csel(oh,
        CsrId.instret)) (quartz| cf.minstret[31:0])
      , muxWord (quartz| $csel(oh, CsrId.minstreth) || $csel(oh,
        CsrId.instreth)) (quartz| cf.minstret[63:32])
      , (quartz| constIdsW) ]))

/-! ## 6. Four-Wave Architectural Bodies (`Wave 1: csrTrapEarly`, `Wave 2: csrRmw`, `Wave 4:
  csrTrapNext`) -/

/-- **Wave 1 (`csrTrapEarlyBody`):** Pure state-only / early combinational view exposing
`effPriv`, `mmuCsrView` (`35`b), `inWfi`, `csrReadWord`, `pipelinedCsrRead`, `wbException`,
`wbDcExc`, `wbTrap`, and `wbJump` (`WbRedirectOut`). -/
def csrTrapEarlyBody {var fn}
    (rdFn : fn CsrReadIn (.bits 32)) (tdFn : fn TrapDetectIn TrapDetectOut)
    (i : var CsrTrapEarlyIn) : QEExpr var fn CsrTrapEarlyOut :=
  (quartz|
    let st  := i.st; let cf := st.file; let cm := st.micro
    let ms  := cf.mstatus; let ep := cm.excPipe; let pi := cm.pendingIrq
    let wb  := i.wb; let dbg := i.debug
    let effPriv := if dbg.godmode then PrivMode.machine else cf.privilege
    let mmuSatp : MmuSatp := { mode := cf.satp.mode, asid := cf.satp.asid, ppn := cf.satp.ppn }
    let mmuView : MmuCsrView :=
      { satp := mmuSatp, mxr := ms.mxr, sum := ms.sum, mprv := ms.mprv }
    let rdIn : CsrReadIn := { file := cf, csrDecOh := cm.csrDecOh }
    let csrReadW := rdFn(rdIn)
    let tdIn : TrapDetectIn :=
      { effPriv        := effPriv
      , hadException   := ep.hadException
      , irqValid       := pi.valid
      , irqTargetPrivM := pi.targetPrivM
      , excPend3_1     := ep.excValids[3:1]
      , libPcValid2    := ep.libPcValids[2]
      , dbgHalt        := dbg.haltIt
      , dbgStep        := dbg.stepIt
      , medeleg        := cf.medeleg
      , excCode        := ep.excCode
      , wbValid        := wb.isValid
      , wbMemEn        := wb.memEnable
      , dcWbRedo       := wb.dcacheRedo
      , wbEnvCtrl      := wb.envCtrl
      , wbInst29_28    := wb.inst29_28 }
    let td := tdFn(tdIn)
    let wbDcExc  := wb.isValid && wb.memEnable && !wb.dcacheRedo &&
                    (wb.dcacheMmuException || wb.dcacheAccessError || wb.dcacheUnaligned)
    let wbExcOut := !dbg.godmode && (wbDcExc || (ep.excValids[3] && !td.wbRedo))
    { effPriv          := effPriv
    , mmuCsrView       := mmuView
    , inWfi            := i.exeValid && (i.exeEnvCtrl == EnvCtrl.wfi)
    , csrReadWord      := csrReadW
    , pipelinedCsrRead := cm.pipelinedRead
    , wbException      := wbExcOut
    , wbDcExc          := wbDcExc
    , wbTrap           := td
    , wbJump           := td.wbJump : CsrTrapEarlyOut })

/-- **Wave 2 (`csrRmwBody`):** Zicsr Read-Modify-Write ALU with priority bit-9 SEIP RMW patch
(RISC-V Priv §3.1.9: software `sip.SEIP` latch read-back for CSRRS/CSRRC on `sip`/`mip`). -/
def csrRmwBody {var fn} (i : var CsrRmwIn) : QEExpr var fn CsrRmwOut :=
  (quartz|
    let oh      := i.csrDecOh
    let rtwBit9 := if ($csel(oh, CsrId.sip) || $csel(oh,
      CsrId.mip)) then i.sipSoftSeip else i.csrReadWord[9]
    let csrRtw  := i.csrReadWord[31:10] ++ rtwBit9 ++ i.csrReadWord[8:0]
    let wdata   := if i.funct3Lo2[1] then
                     (if i.funct3Lo2[0] then (csrRtw &&& ~~~i.src1) else (csrRtw ||| i.src1))
                   else i.src1
    { csrWdata := wdata : CsrRmwOut })

/-- **Wave 4 (`csrTrapNextBody`):** Pure synchronous next-state update for all `709` flops
(`CsrFile` 590 + `CsrMicro` 119), taking explicit top-level `rst : .bool` and Wave-3 `StageControl`.
-/
def csrTrapNextBody {var fn}
    (decFn : fn (.bits 12) CsrSel) (arbFn : fn IrqArbIn PendingIrqState)
    (arg : var CsrTrapNextIn) : QEExpr var fn CsrTrapState :=
  (quartz|
    let rst   := arg.rst
    let st    := arg.st; let cf := st.file; let cm := st.micro
    let ms    := cf.mstatus; let ic := cf.irqCsrs; let ep := cm.excPipe; let pi := cm.pendingIrq
    let oh    := cm.csrDecOh
    let early := arg.early; let wdata := arg.rmw.csrWdata
    let ctrl  := arg.ctrl; let dec := arg.dec; let exe := arg.exe; let wb := arg.wb;
      let dbg := arg.debug

    -- 1. Precomputed Wave-1 / Wave-3 control signals
    let effPriv     := early.effPriv
    let csrReadWord := early.csrReadWord
    let wt          := early.wbTrap
    let wbDcExc     := early.wbDcExc
    let wbExcOut    := early.wbException
    let exeNotStuck := !ctrl.exeStuck
    let memNotStuck := !ctrl.memStuck
    let wbNotStuck  := !ctrl.wbStuck

    -- 2. Execute-stage Zicsr privilege check & write strobe
    let csrPrivOk := effPriv >= exe.inst[29:28]
    let csrWrFire := exe.isValid && exeNotStuck && exe.isCsr && exe.csrWriteOp && csrPrivOk

    -- 3. `CsrFile` (`590` FF): Per-field pre-state event-patch merge (`rst > csrWrite > xret > trap
    -- > hwTick`)
    let wrMst     := $csrWr(csrWrFire, oh, CsrId.mstatus)
    let wrSst     := $csrWr2(csrWrFire, oh, CsrId.mstatus, CsrId.sstatus)
    let wrSatp    := $csrWr(csrWrFire, oh, CsrId.satp)
    let wMpp      := wdata[12:11]
    let clrMprv   := wt.sretRaw || (wt.mretRaw && (ms.mpp != PrivMode.machine))
    let privN     := if rst then PrivMode.machine
                     else if wt.mretRaw then ms.mpp
                     else if wt.sretRaw then (0#1 ++ ms.spp)
                     else if wt.mTrapEnter then PrivMode.machine
                     else if wt.sTrapEnter then PrivMode.supervisor
                     else cf.privilege
    let mstatusN : MstatusState :=
      { mpp  := if rst then PrivMode.machine
                else if wrMst && (wMpp != PrivMode.reserved2) then wMpp
                else if wt.mretRaw then PrivMode.user
                else if wt.mTrapEnter then effPriv
                else ms.mpp
      , spp  := if rst then true else if wrSst then wdata[8] else if wt.sretRaw then false
                else if wt.sTrapEnter then effPriv[0] else ms.spp
      , mie  := $updStatusIe(rst, wrMst, wdata[3], wt.mretRaw, ms.mpie, wt.mTrapEnter, ms.mie)
      , mpie := $updStatusPie(rst, wrMst, wdata[7], wt.mretRaw, wt.mTrapEnter, ms.mie, ms.mpie)
      , sie  := $updStatusIe(rst, wrSst, wdata[1], wt.sretRaw, ms.spie, wt.sTrapEnter, ms.sie)
      , spie := $updStatusPie(rst, wrSst, wdata[5], wt.sretRaw, wt.sTrapEnter, ms.sie, ms.spie)
      , mxr  := if rst then false else if wrSst then wdata[19] else ms.mxr
      , sum  := if rst then false else if wrSst then wdata[18] else ms.sum
      , mprv :=
        if rst then false else if wrSst then wdata[17] else if clrMprv then false else ms.mprv }
    let satpN : SatpState :=
      { mode := if rst then false else if wrSatp then wdata[31]    else cf.satp.mode
      , asid := if rst then 0#9   else if wrSatp then wdata[30:22] else cf.satp.asid
      , ppn  := if rst then 0#22  else if wrSatp then wdata[21:0]  else cf.satp.ppn }
    let medelegN  := if rst then 0#12 else if $csrWr(csrWrFire, oh,
      CsrId.medeleg) then $unpackMedeleg(wdata) else cf.medeleg
    let trapCode4 := if ep.hadException then ep.excCode else (pi.code ++ 1#1)
    let mTrapN    := $(updateTrapRegs true (quartz| rst)
                        (quartz| $csrWr(csrWrFire, oh, CsrId.mtvec))
                        (quartz| $csrWr(csrWrFire, oh, CsrId.mepc))
                        (quartz| $csrWr(csrWrFire, oh, CsrId.mcause))
                        (quartz| $csrWr(csrWrFire, oh, CsrId.mtval))
                        (quartz| $csrWr(csrWrFire, oh, CsrId.mscratch))
                        (quartz| wt.mTrapEnter) (quartz| ep.hadException)
                        (quartz| wdata) (quartz| wb.pc) (quartz| ep.excBadAddr)
                        (quartz| trapCode4) (quartz| cf.mTrap))
    let sTrapN    := $(updateTrapRegs false (quartz| rst)
                        (quartz| $csrWr(csrWrFire, oh, CsrId.stvec))
                        (quartz| $csrWr(csrWrFire, oh, CsrId.sepc))
                        (quartz| $csrWr(csrWrFire, oh, CsrId.scause))
                        (quartz| $csrWr(csrWrFire, oh, CsrId.stval))
                        (quartz| $csrWr(csrWrFire, oh, CsrId.sscratch))
                        (quartz| wt.sTrapEnter) (quartz| ep.hadException)
                        (quartz| wdata) (quartz| wb.pc) (quartz| ep.excBadAddr)
                        (quartz| trapCode4) (quartz| cf.sTrap))
    let w159      := $unpackSbits(wdata)
    let w37b      := $unpackMbits(wdata)
    let sipSoftNx := if rst then 0#3 else if $csrWr2(csrWrFire, oh, CsrId.mip,
      CsrId.sip) then w159 else ic.sip[2:0]
    let sipEff3   := (ic.sip[2] || ic.sip[3]) ++ ic.sip[1:0]
    let irqCsrsN : IrqCsrsState :=
      { extIrqPending := arg.extIrq &&& $(.const cpuIrqPinMask)
      , mExtIrqMask   := if rst then 0#32 else if $csrWr(csrWrFire, oh,
        CsrId.mExtIrqMask) then wdata else ic.mExtIrqMask
      , sExtIrqMask   := if rst then 0#32 else if $csrWr(csrWrFire, oh,
        CsrId.sExtIrqMask) then wdata else ic.sExtIrqMask
      , mideleg       := if rst then 0#3  else if $csrWr(csrWrFire, oh,
        CsrId.mideleg)     then w159  else ic.mideleg
      , mie           := if rst then 0#3  else if $csrWr(csrWrFire, oh,
        CsrId.mie)         then w37b  else ic.mie
      , mip           := ((ic.extIrqPending &&& ic.mExtIrqMask) != 0#32) ++ false ++
                         ($csrWr(csrWrFire, oh, CsrId.mip) && wdata[3])
      , sie           := if rst then 0#3  else if $csrWr2(csrWrFire, oh, CsrId.mie,
        CsrId.sie) then w159 else ic.sie
      , sip           := ((ic.extIrqPending &&& ic.sExtIrqMask) != 0#32) ++ sipSoftNx }
    let wrMisa := $csrWr(csrWrFire, oh, CsrId.misa)
    let misaN : MisaState :=
      { base := if rst then 1#2  else if wrMisa then wdata[31:30] else cf.misa.base
      , ext  := if rst then 0#26 else if wrMisa then wdata[25:0]  else cf.misa.ext }
    let wrCycHi      := $csrWr(csrWrFire, oh, CsrId.mcycleh)
    let wrCycLo      := $csrWr(csrWrFire, oh, CsrId.mcycle)
    let wrInstHi     := $csrWr(csrWrFire, oh, CsrId.minstreth)
    let wrInstLo     := $csrWr(csrWrFire, oh, CsrId.minstret)
    let mcycleInc    := cf.mcycle + 1#64
    let minstretBase :=
      if (wb.isValid && wbNotStuck && !wt.wbRedo &&
        !wbDcExc) then (cf.minstret + 1#64) else cf.minstret
    let fileN : CsrFile :=
      { privilege := privN
      , mstatus   := mstatusN
      , satp      := satpN
      , medeleg   := medelegN
      , mTrap     := mTrapN
      , sTrap     := sTrapN
      , irqCsrs   := irqCsrsN
      , misa      := misaN
      , mcycle    := $updCounter64(rst, wrCycHi, wrCycLo, wdata, mcycleInc)
      , minstret  := $updCounter64(rst, wrInstHi, wrInstLo, wdata, minstretBase) }

    -- 4. `CsrMicro` (`119` FF): IRQ Arbiter Latch, WFI Wake, Exception Pipe, Decode/Read Latches
    let arbIn : IrqArbIn :=
      { effPriv := effPriv, mMie := ms.mie, sSie := ms.sie
      , mideleg := ic.mideleg, mie := ic.mie, mip := ic.mip, sie := ic.sie, sip := ic.sip }
    let arb := arbFn(arbIn)
    let pendingIrqN : PendingIrqState :=
      { valid       := !rst && !(wt.asyncIrqFire && !ep.hadException) && arb.valid
      , targetPrivM := if arb.valid then arb.targetPrivM else pi.targetPrivM
      , code        := if arb.valid then arb.code        else pi.code }
    let wfiWakeN :=
      !rst && (((ic.mip &&& ic.mie) != 0#3) || ((sipEff3 &&& ic.sie) != 0#3) || dbg.haltIt)

    -- 5. 4-Stage Exception Aggregator & 3-Stage Interrupt Liberator (`excPipeShift`)
    let decIbusExc   := dec.iBusValid && !dec.iBusMmuRefilling &&
                        (dec.iBusMmuException || (dec.iBusError && !dec.iBusCacheMiss))
    let decExcNew    := decIbusExc || !dec.instLegal
    let csrIllegal   :=
      !csrPrivOk || !((oh[25:0] != 0#26) || (exe.csrReadOp && (oh[36:26] != 0#11)))
    let exeIsEcall   := exe.envCtrl == EnvCtrl.ecall
    let exeIsEbrk    := (exe.envCtrl == EnvCtrl.ebreak) && !(dbg.debugUsed && !dbg.disableEbreak)
    let exeExcNew    := exe.isValid && (
      (exe.isCsr && csrIllegal) || ((exe.envCtrl == EnvCtrl.xret) && !csrPrivOk) || exeIsEcall ||
        exeIsEbrk)
    let wbFlushPipe  := wt.anyTrap || wt.wbIsXret || wt.wbRedo
    let exeFlushPipe := wbFlushPipe || ctrl.memBranchFire || ctrl.exeEbreakFlush || wbDcExc
    let decPendEff   := (ep.excValids[0] || decExcNew) && !ctrl.decFlushed
    let exePendEff   := (ep.excValids[1] || exeExcNew) && !exeFlushPipe
    let memPendEff   := ep.excValids[2] && !wbFlushPipe && !wbDcExc
    let wbCode       := if wb.dcacheUnaligned then (false ++ true ++ wb.memWr ++ false)
                        else if wb.dcacheMmuException then (true ++ true ++ wb.memWr ++ true)
                        else (false ++ true ++ wb.memWr ++ true)
    let exeCode      :=
      if exeIsEcall then (true ++ false ++ effPriv[1] ++ (effPriv[0] || effPriv[1]))
                        else if exeIsEbrk then 3#4 else 2#4
    let decCode      := if decIbusExc then (if dec.iBusMmuException then 12#4 else 1#4) else 2#4
    let excCtxEn     := wbDcExc || exeExcNew || decExcNew
    let libAct       := wt.irqActive && dec.liberatorReady && !decExcNew && !ctrl.decFlushed
    let excPipeN : ExcPipeState :=
      { excValids    := if rst then 0#4 else
                          ((wbNotStuck && memNotStuck && memPendEff) ++
                           (if memNotStuck then (exeNotStuck && exePendEff) else memPendEff) ++
                           ((!exeNotStuck && exePendEff) || (!ctrl.decStuck && decPendEff)) ++
                           (ctrl.decStuck && decPendEff))
      , excCode      :=
        if excCtxEn then (if wbDcExc then wbCode else if exeExcNew
          then exeCode else decCode) else ep.excCode
      , excBadAddr   := if excCtxEn then
                          (if wbDcExc then wb.badAddr else if exeExcNew then exe.inst
                           else if decIbusExc then (dec.iBusPcHi ++ 0#2) else dec.inst)
                        else ep.excBadAddr
      , hadException := !rst && wbExcOut
      , libPcValids  := if rst then 0#3 else
                          ((libAct &&
                            (if wbNotStuck  then ep.libPcValids[1] else ep.libPcValids[2])) ++
                           (libAct &&
                             (if memNotStuck then ep.libPcValids[0] else ep.libPcValids[1])) ++
                           (libAct && (exeNotStuck || ep.libPcValids[0]))) }
    let microN : CsrMicro :=
      { pendingIrq    := pendingIrqN
      , wfiWake       := wfiWakeN
      , excPipe       := excPipeN
      , csrDecOh      := if exeNotStuck then decFn(dec.inst[31:20]) else oh
      , pipelinedRead := if memNotStuck then csrReadWord else cm.pipelinedRead }
    { file := fileN, micro := microN : CsrTrapState })

/-! ## 7. Tier-3 `QFns` Kernels, Standalone `QCombModule`s & Zero-Axiom `.Wf` Proofs (`<= std3`) -/

/-- Tier-3 `QFns` for 37-CSR Zicsr address decoder. -/
def zicsrDecode37Fn {var fn} : QFns var fn (.bits 12) CsrSel :=
  (quartz| fn zicsrDecode37 (addr : .bits 12) : CsrSel := $(zicsrDecode37Body addr))

/-- Tier-3 `QFns` for Wave-1 `CsrTrap` early combinational view (binds `csrReadWord`, `trapDetect`).
-/
def csrTrapEarlyFn {var fn} : QFns var fn CsrTrapEarlyIn CsrTrapEarlyOut :=
  (quartz|
    let fn csrReadWord (rIn : CsrReadIn) : .bits 32 := $(csrReadWordBody rIn)
    let fn trapDetect (tIn : TrapDetectIn) : TrapDetectOut := $(trapDetectBody tIn)
    fn csrTrapEarly (i : CsrTrapEarlyIn) : CsrTrapEarlyOut :=
      $(csrTrapEarlyBody csrReadWord trapDetect i))

/-- Tier-3 `QFns` for Wave-2 Zicsr RMW ALU (with bit-9 SEIP RMW patch). -/
def csrRmwFn {var fn} : QFns var fn CsrRmwIn CsrRmwOut :=
  (quartz| fn csrRmw (i : CsrRmwIn) : CsrRmwOut := $(csrRmwBody i))

/-- Tier-3 `QFns` for Wave-4 `CsrTrap` synchronous next-state update (`709` FF). -/
def csrTrapNextFn {var fn} : QFns var fn CsrTrapNextIn CsrTrapState :=
  (quartz|
    let fn zicsrDecode37 (addr : .bits 12) : CsrSel := $(zicsrDecode37Body addr)
    let fn irqArb (aIn : IrqArbIn) : PendingIrqState := $(irqArbBody aIn)
    fn csrTrapNext (arg : CsrTrapNextIn) : CsrTrapState :=
      $(csrTrapNextBody zicsrDecode37 irqArb arg))

/-- Standalone Wave-1 combinational `QCombModule` for `stepCpuAclk` composition. -/
def csrTrapEarlyMod : QCombModule CsrTrapEarlyIn CsrTrapEarlyOut where
  name := "csrTrapEarly"
  body := fun _ _ => csrTrapEarlyFn

/-- Standalone Wave-2 combinational `QCombModule` for `stepCpuAclk` composition. -/
def csrRmwMod : QCombModule CsrRmwIn CsrRmwOut where
  name := "csrRmw"
  body := fun _ _ => csrRmwFn

/-- Standalone Wave-4 synchronous-update `QCombModule` for `stepCpuAclk` composition. -/
def csrTrapNextMod : QCombModule CsrTrapNextIn CsrTrapState where
  name := "csrTrapNext"
  body := fun _ _ => csrTrapNextFn

/-- Exact `709`-FF zero-padding state partition certificate (`CsrFile 590 + CsrMicro 119 = 709`). -/
theorem csrTrapState_exact_709 :
    MstatusState.size = 10 ∧
    SatpState.size = 32 ∧
    TrapRegs.size = 133 ∧
    IrqCsrsState.size = 112 ∧
    MisaState.size = 28 ∧
    CsrFile.size = 590 ∧
    PendingIrqState.size = 5 ∧
    ExcPipeState.size = 44 ∧
    CsrMicro.size = 119 ∧
    CsrTrapState.size = 709 ∧
    CsrTrapState.wf = true ∧
    CsrTrapState.hasNoPadding = true ∧
    CsrTrapEarlyIn.wf = true ∧ CsrTrapEarlyIn.hasNoPadding = true ∧
    CsrTrapEarlyOut.wf = true ∧ CsrTrapEarlyOut.hasNoPadding = true ∧
    CsrRmwIn.wf = true ∧ CsrRmwIn.hasNoPadding = true ∧
    CsrRmwOut.wf = true ∧ CsrRmwOut.hasNoPadding = true ∧
    CsrTrapNextIn.wf = true ∧ CsrTrapNextIn.hasNoPadding = true := by
  decide

set_option maxHeartbeats 600000 in
theorem csrTrapEarlyMod_wf : csrTrapEarlyMod.Wf := by
  unfold QCombModule.Wf csrTrapEarlyMod csrTrapEarlyFn csrTrapEarlyBody csrReadWordBody
    trapDetectBody
  dsimp only [medelegHit, packSstatus, packMstatusEx, packSatp, packTvec, packCause, packMisa,
    packSbits, packMbits, packMedeleg, csel, muxWord, qOrList]
  quartz_wf

theorem csrRmwMod_wf : csrRmwMod.Wf := by
  unfold QCombModule.Wf csrRmwMod csrRmwFn csrRmwBody
  dsimp only [csel]
  quartz_wf

set_option maxHeartbeats 800000 in
theorem csrTrapNextMod_wf : csrTrapNextMod.Wf := by
  unfold QCombModule.Wf csrTrapNextMod csrTrapNextFn csrTrapNextBody zicsrDecode37Body irqArbBody
  dsimp only [evalZicsrDecodeMsb, CsrId.all, CsrId.addr12, CsrId.bitIdx,
    csel, csrWr, csrWr2, unpackSbits, unpackMbits, unpackMedeleg,
    updStatusIe, updStatusPie, updCounter64, updateTrapRegs, cpuIrqPinMask]
  quartz_wf

end

end LeanQbe.T.Examples.Quartz.Bao1x.Arch.VexRiscv.CsrTrap
