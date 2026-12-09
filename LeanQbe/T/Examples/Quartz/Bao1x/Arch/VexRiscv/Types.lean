/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Arch.Prelude
meta import LeanQbe.T.Examples.Quartz.Elab.QuartzTermElab
meta import LeanQbe.T.Examples.Quartz.Elab.EnumElab
meta import LeanQbe.T.Examples.Quartz.Elab.StructElab

/-!
# Shared VexRiscv Architectural Enums & Cross-Unit Types
(`LeanQbe.T.Examples.Quartz.Bao1x.Arch.VexRiscv.Types`)

Single source of truth for RISC-V RV32IMAC+Zkn+Sv32 hardware enumerations (`quartz_enum!`)
and shared architectural record schemas across all `LeanQbe.T.Examples.Quartz.Bao1x.Arch.VexRiscv.*`
units.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Arch.VexRiscv

open LeanQbe.T.Examples.Quartz
open LeanQbe.T.Examples.Quartz.Elab
open LeanQbe.T.Examples.Quartz.Bao1x.Arch

public section

/-! ## 1. Hardware Control & Privilege Enumerations (`quartz_enum!`) -/

-- RISC-V Privilege levels (`U=0, S=1, reserved2=2, M=3`).
quartz_enum! (width := 2) PrivMode where
  | user       := 0
  | supervisor := 1
  | reserved2  := 2
  | machine    := 3

-- `IntAluPlugin` primary output mux control.
quartz_enum! (width := 2) AluCtrl where
  | addSub    := 0
  | sltSltu   := 1
  | bitwise   := 2
  | reserved3 := 3

-- `IntAluPlugin` bitwise sub-operation.
quartz_enum! (width := 2) AluBitwiseCtrl where
  | xorOp     := 0
  | orOp      := 1
  | andOp     := 2
  | reserved3 := 3

-- `BranchPlugin` branch/jump control.
quartz_enum! (width := 2) BranchCtrl where
  | inc  := 0
  | b    := 1
  | jal  := 2
  | jalr := 3

-- `ShiftPlugin` single-barrel-shifter control.
quartz_enum! (width := 2) ShiftCtrl where
  | disable := 0
  | sll     := 1
  | srl     := 2
  | sra     := 3

-- `SrcPlugin` operand-1 source selector.
quartz_enum! (width := 2) Src1Ctrl where
  | rs1   := 0
  | imu   := 1
  | pcInc := 2
  | urs1  := 3

-- `SrcPlugin` operand-2 source selector.
quartz_enum! (width := 2) Src2Ctrl where
  | rs2 := 0
  | imi := 1
  | ims := 2
  | pc  := 3

-- `CsrPlugin` privileged environment control (`ECALL`/`EBREAK`/`MRET`/`SRET`/`WFI`).
quartz_enum! (width := 3) EnvCtrl where
  | none      := 0
  | xret      := 1
  | wfi       := 2
  | ecall     := 3
  | ebreak    := 4
  | reserved5 := 5
  | reserved6 := 6
  | reserved7 := 7

-- `MmuPlugin` Sv32 Page-Table Walker FSM state.
quartz_enum! (width := 3) PtwState where
  | idle      := 0
  | l1Cmd     := 1
  | l1Rsp     := 2
  | l0Cmd     := 3
  | l0Rsp     := 4
  | reserved5 := 5
  | reserved6 := 6
  | reserved7 := 7

-- `MulPlugin` RV32M `funct3[1:0]` mode.
quartz_enum! (width := 2) MulOp where
  | mul    := 0
  | mulh   := 1
  | mulhsu := 2
  | mulhu  := 3

/-! ## 2. Shared Cross-Unit Architectural Structs (`quartz_struct!`) -/

-- `4`-bit RV32 `Zknd`/`Zkne` AES control bundle `(mix, dec, bs)`.
quartz_struct! AesZknCtrlRec where
  mix : BitVec 1
  dec : BitVec 1
  bs  : BitVec 2

-- `100`-bit Stage-1→Stage-2 low partial products `(mul_hl, mul_lh, mul_ll)`.
quartz_struct! MulLowPartialsRec where
  mul_hl : BitVec 34
  mul_lh : BitVec 34
  mul_ll : BitVec 32

-- `132`-bit Stage-1→Stage-2 full partial products `(mul_hh, low)`.
quartz_struct! MulPartialsRec where
  mul_hh : BitVec 32
  low    : MulLowPartialsRec

-- `32`-bit hardware breakpoint descriptor `(valid, pc[31:1])`.
quartz_struct! HwBreakpointRec where
  valid : BitVec 1
  pcHi  : BitVec 31

-- `32`-bit Sv32 `satp` register view (`mode[31]`, `asid[30:22]`, `ppn[21:0]`).
quartz_struct! MmuSatpRec where
  mode : BitVec 1
  asid : BitVec 9
  ppn  : BitVec 22

-- `35`-bit CSR → MMU translation control view (`satp`, `mxr`, `sum`, `mprv`).
quartz_struct! MmuCsrViewRec where
  satp : MmuSatpRec
  mxr  : BitVec 1
  sum  : BitVec 1
  mprv : BitVec 1

-- `22`-bit Sv32 TLB tag (`valid, superPage, vpn1[9:0], vpn0[9:0]`).
quartz_struct! Sv32TagRec where
  valid     : BitVec 1
  superPage : BitVec 1
  vpn1      : BitVec 10
  vpn0      : BitVec 10

-- `47`-bit Sv32 TLB way entry (tag + physical PPN + R/W/X/U/exception flags).
quartz_struct! Sv32EntryRec where
  tag          : Sv32TagRec
  ppn1         : BitVec 10
  ppn0         : BitVec 10
  allowRead    : BitVec 1
  allowWrite   : BitVec 1
  allowExecute : BitVec 1
  allowUser    : BitVec 1
  exception    : BitVec 1

-- `5`-bit WriteBack trap / `MRET` / `SRET` / redo PC-redirect strobe bundle.
quartz_struct! WbRedirectOutRec where
  doMTrapJump    : BitVec 1
  doSTrapJump    : BitVec 1
  doMretJump     : BitVec 1
  doSretJump     : BitVec 1
  doWbPcRedoJump : BitVec 1

-- `5`-bit DebugPlugin → Core control bus.
quartz_struct! DebugCoreCtrlRec where
  debugUsed     : BitVec 1
  disableEbreak : BitVec 1
  godmode       : BitVec 1
  haltIt        : BitVec 1
  stepIt        : BitVec 1

end

@[expose] public section

/-! ## 3. Architectural-Encoding Predicates (`isArch`) & `QType` Aliases -/

/-- Architectural (non-reserved) privilege encodings (`U`, `S`, `M`). -/
def PrivMode.isArch : PrivMode → Prop
  | .reserved2 => False
  | _          => True

/-- Architectural `AluCtrl` encodings (excluding `reserved3`). -/
def AluCtrl.isArch : AluCtrl → Prop
  | .reserved3 => False
  | _          => True

/-- Architectural `AluBitwiseCtrl` encodings (excluding `reserved3`). -/
def AluBitwiseCtrl.isArch : AluBitwiseCtrl → Prop
  | .reserved3 => False
  | _          => True

/-- Architectural `EnvCtrl` encodings (`none..ebreak`, excluding `reserved5..7`). -/
def EnvCtrl.isArch : EnvCtrl → Prop
  | .reserved5 | .reserved6 | .reserved7 => False
  | _                                    => True

/-- Architectural `PtwState` encodings (`idle..l0Rsp`, excluding `reserved5..7`). -/
def PtwState.isArch : PtwState → Prop
  | .reserved5 | .reserved6 | .reserved7 => False
  | _                                    => True

abbrev AesZknCtrl     : QType := AesZknCtrlRec.qtype
abbrev MulLowPartials : QType := MulLowPartialsRec.qtype
abbrev MulPartials    : QType := MulPartialsRec.qtype
abbrev HwBreakpoint   : QType := HwBreakpointRec.qtype
abbrev MmuSatp        : QType := MmuSatpRec.qtype
abbrev MmuCsrView     : QType := MmuCsrViewRec.qtype
abbrev Sv32Tag        : QType := Sv32TagRec.qtype
abbrev Sv32Entry      : QType := Sv32EntryRec.qtype
abbrev WbRedirectOut  : QType := WbRedirectOutRec.qtype
abbrev DebugCoreCtrl  : QType := DebugCoreCtrlRec.qtype

end

end LeanQbe.T.Examples.Quartz.Bao1x.Arch.VexRiscv
