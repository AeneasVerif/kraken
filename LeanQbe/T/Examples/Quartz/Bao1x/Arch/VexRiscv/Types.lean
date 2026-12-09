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

end

@[expose] public section

/-! ## 2. Shared Cross-Unit Architectural Structs -/

/-- `4`-bit RV32 `Zknd`/`Zkne` AES control bundle `(mix, dec, bs)`. -/
abbrev AesZknCtrl : QType := .struct "AesZknCtrl"
  [ ("mix", .bool), ("dec", .bool), ("bs", .bits 2) ]

/-- `100`-bit Stage-1→Stage-2 low partial products `(mul_hl, mul_lh, mul_ll)`. -/
abbrev MulLowPartials : QType := .struct "MulLowPartials"
  [ ("mul_hl", .bits 34), ("mul_lh", .bits 34), ("mul_ll", .bits 32) ]

/-- `132`-bit Stage-1→Stage-2 full partial products `(mul_hh, low)`. -/
abbrev MulPartials : QType := .struct "MulPartials"
  [ ("mul_hh", .bits 32), ("low", MulLowPartials) ]

/-- `32`-bit hardware breakpoint descriptor `(valid, pc[31:1])`. -/
abbrev HwBreakpoint : QType := .struct "HwBreakpoint"
  [ ("valid", .bool), ("pcHi", .bits 31) ]

/-- `32`-bit Sv32 `satp` register view (`mode[31]`, `asid[30:22]`, `ppn[21:0]`). -/
abbrev MmuSatp : QType := .struct "MmuSatp"
  [ ("mode", .bool), ("asid", .bits 9), ("ppn", .bits 22) ]

/-- `35`-bit CSR → MMU translation control view (`satp`, `mxr`, `sum`, `mprv`). -/
abbrev MmuCsrView : QType := .struct "MmuCsrView"
  [ ("satp", MmuSatp), ("mxr", .bool), ("sum", .bool), ("mprv", .bool) ]

/-- `22`-bit Sv32 TLB tag (`valid, superPage, vpn1[9:0], vpn0[9:0]`). -/
abbrev Sv32Tag : QType := .struct "Sv32Tag"
  [ ("valid", .bool), ("superPage", .bool), ("vpn1", .bits 10), ("vpn0", .bits 10) ]

/-- `47`-bit Sv32 TLB way entry (tag + physical PPN + R/W/X/U/exception flags). -/
abbrev Sv32Entry : QType := .struct "Sv32Entry"
  [ ("tag", Sv32Tag)
  , ("ppn1", .bits 10), ("ppn0", .bits 10)
  , ("allowRead", .bool), ("allowWrite", .bool), ("allowExecute", .bool)
  , ("allowUser", .bool), ("exception", .bool) ]

/-- `5`-bit WriteBack trap / `MRET` / `SRET` / redo PC-redirect strobe bundle. -/
abbrev WbRedirectOut : QType := .struct "WbRedirectOut"
  [ ("doMTrapJump", .bool), ("doSTrapJump", .bool)
  , ("doMretJump", .bool), ("doSretJump", .bool), ("doWbPcRedoJump", .bool) ]

/-- `5`-bit DebugPlugin → Core control bus. -/
abbrev DebugCoreCtrl : QType := .struct "DebugCoreCtrl"
  [ ("debugUsed", .bool), ("disableEbreak", .bool), ("godmode", .bool)
  , ("haltIt", .bool), ("stepIt", .bool) ]

end

end LeanQbe.T.Examples.Quartz.Bao1x.Arch.VexRiscv
