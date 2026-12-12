/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Kraken.RISCV.Decode
public import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa.State

/-!
# Baochip-1x BIO Instruction Decoder & RTL Port Metadata (`BioIsa.Decode`)

Reuses `Kraken.RISCV.decode32 .RV32` and `Kraken.RISCV.decode16 .RV32` directly for
instruction decoding, restricting to the exact subset enabled in `bio_bdma.sv:1870-1902`
(`RV32I` + `C` + `Zmmul` + `FENCE`; no `DIV`/`REM`, no `FENCE.I`, no `CSR*`, no `AMO*`,
no `ECALL`/`EBREAK`/privileged ops).

Alongside the decoded `Kraken.RISCV.Instr`, `DecodedBioInstr` records the exact RTL
register-file port signals (`raddr1`, `raddr2`, `ren1`, `ren2`, `rd`) driven by
`picorv32.v:921-1189,1460-1469`, including the phantom-register fields responsible for
errata E1, E2, E3, and E4 (`ERRATA.md`).
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa

open Kraken.RISCV

/-! ## 1. BIO Supported Instruction Subset -/

/-- Whether a decoded `Kraken.RISCV.Operation` is supported by the Baochip-1x BIO
PicoRV32 configuration (`RV32I + C + Zmmul + FENCE`; all other ops trap). -/
@[expose] def isBioSupportedOp (op : Operation) : Bool :=
  match op with
  | .LUI _ _ | .AUIPC _ _
  | .JAL _ _ | .JALR _ _ _
  | .BEQ _ _ _ | .BNE _ _ _ | .BLT _ _ _ | .BGE _ _ _ | .BLTU _ _ _ | .BGEU _ _ _
  | .LB _ _ | .LH _ _ | .LW _ _ | .LBU _ _ | .LHU _ _
  | .SB _ _ | .SH _ _ | .SW _ _
  | .ADDI _ _ _ | .SLTI _ _ _ | .SLTIU _ _ _ | .XORI _ _ _ | .ORI _ _ _ | .ANDI _ _ _
  | .SLLI _ _ _ | .SRLI _ _ _ | .SRAI _ _ _
  | .ADD _ _ _ | .SUB _ _ _ | .SLL _ _ _ | .SLT _ _ _ | .SLTU _ _ _
  | .XOR _ _ _ | .SRL _ _ _ | .SRA _ _ _ | .OR _ _ _ | .AND _ _ _
  | .MUL _ _ _ | .MULH _ _ _ | .MULHSU _ _ _ | .MULHU _ _ _
  | .FENCE _ _ => true
  | _ => false

/-- Architectural destination register written by a supported BIO instruction (`none` for
branches, stores, and `FENCE` when `rd = x0`). -/
@[expose] def bioDestReg (op : Operation) (rawRd : Reg) : Option Reg :=
  match op with
  | .LUI rd _ | .AUIPC rd _ | .JAL rd _ | .JALR rd _ _
  | .LB rd _ | .LH rd _ | .LW rd _ | .LBU rd _ | .LHU rd _
  | .ADDI rd _ _ | .SLTI rd _ _ | .SLTIU rd _ _ | .XORI rd _ _ | .ORI rd _ _ | .ANDI rd _ _
  | .SLLI rd _ _ | .SRLI rd _ _ | .SRAI rd _ _
  | .ADD rd _ _ | .SUB rd _ _ | .SLL rd _ _ | .SLT rd _ _ | .SLTU rd _ _
  | .XOR rd _ _ | .SRL rd _ _ | .SRA rd _ _ | .OR rd _ _ | .AND rd _ _
  | .MUL rd _ _ | .MULH rd _ _ | .MULHSU rd _ _ | .MULHU rd _ _ =>
    if rd == .x0 then none else some rd
  | .FENCE _ _ =>
    if rawRd == .x0 then none else some rawRd
  | _ => none

/-- Whether an instruction is a 32-bit `JAL` (`instr_jal` skips `cpu_state_ld_rs1`,
`picorv32.v:1655-1658`). -/
@[expose] def isJalOp : Operation → Bool
  | .JAL _ _ => true
  | _        => false

/-- Whether `picorv32.v:1462-1465` asserts `ren2` for a supported instruction in
`cpu_state_ld_rs1` (`!is_slli_srli_srai && !is_jalr_addi_* && !is_lui_auipc_jal &&
!is_lb_lh_lw_lbu_lhu`). True for branches, stores, R-type ALU/MUL, and `FENCE` (E4). -/
@[expose] def opRen2 : Operation → Bool
  | .BEQ _ _ _ | .BNE _ _ _ | .BLT _ _ _ | .BGE _ _ _ | .BLTU _ _ _ | .BGEU _ _ _
  | .SB _ _ | .SH _ _ | .SW _ _
  | .ADD _ _ _ | .SUB _ _ _ | .SLL _ _ _ | .SLT _ _ _ | .SLTU _ _ _
  | .XOR _ _ _ | .SRL _ _ _ | .SRA _ _ _ | .OR _ _ _ | .AND _ _ _
  | .MUL _ _ _ | .MULH _ _ _ | .MULHSU _ _ _ | .MULHU _ _ _
  | .FENCE _ _ => true
  | _ => false

/-- Whether an instruction is a memory load (`LB/LH/LW/LBU/LHU`). -/
@[expose] def isLoadOp : Operation → Bool
  | .LB _ _ | .LH _ _ | .LW _ _ | .LBU _ _ | .LHU _ _ => true
  | _ => false

/-- Whether an instruction is one of the 4 Zmmul multiply instructions. -/
@[expose] def isMulOp : Operation → Bool
  | .MUL _ _ _ | .MULH _ _ _ | .MULHSU _ _ _ | .MULHU _ _ _ => true
  | _ => false

/-- Whether an instruction is `FENCE`. -/
@[expose] def isFenceOp : Operation → Bool
  | .FENCE _ _ => true
  | _ => false

/-! ## 2. Decoded BIO Instruction with Exact RTL Port Signals -/

/-- A decoded BIO instruction combining `Kraken.RISCV.Instr` with the exact RTL
`picorv32_regs_bio` read/write port signals (`picorv32.v:921-1089,1460-1469`). -/
structure DecodedBioInstr where
  /-- Canonical `Kraken.RISCV` instruction from `decode32 .RV32` / `decode16 .RV32`. -/
  instr        : Instr
  /-- Encoded byte length (`2` for RV32C, `4` for 32-bit). -/
  size         : Nat
  /-- Raw `raddr1` (`decoded_rs1`) presented to `picorv32_regs_bio`. -/
  raddr1       : Reg
  /-- Raw `raddr2` (`decoded_rs2`) presented to `picorv32_regs_bio`. -/
  raddr2       : Reg
  /-- Whether `ren1` is asserted during `cpu_state_ld_rs1` (`false` only for `JAL`/`C.JAL`/`C.J`).
  -/
  ren1         : Bool
  /-- Whether `ren2` is asserted during `cpu_state_ld_rs1` (`picorv32.v:1462-1465`). -/
  ren2         : Bool
  /-- Destination register (`none` if no writeback or `rd = x0`). -/
  rd           : Option Reg
  deriving Repr, BEq, DecidableEq

/-- Exact RTL `decoded_rs1` and `decoded_rs2` produced for a legal 16-bit RV32C halfword
(`picorv32.v:948-1088`), including `decoded_rs2 = c[6:2]` on `C.SLLI`/`C.SRLI`/`C.SRAI` (E2). -/
@[expose] def rvcDecodedRs (c : BitVec 16) : Reg × Reg :=
  let op   := c.extractLsb' 0 2
  let f3   := c.extractLsb' 13 3
  let rd5  := c.extractLsb' 7 5
  let rs25 := c.extractLsb' 2 5
  let rs1p := Reg.ofBitVec5 (1#2 ++ c.extractLsb' 7 3)
  let rs2p := Reg.ofBitVec5 (1#2 ++ c.extractLsb' 2 3)
  if op == 0#2 then
    if f3 == 0#3 then (.x2, .x0)                        -- C.ADDI4SPN
    else if f3 == 2#3 then (rs1p, .x0)                  -- C.LW
    else (rs1p, rs2p)                                   -- C.SW
  else if op == 1#2 then
    if f3 == 0#3 then (Reg.ofBitVec5 rd5, .x0)          -- C.NOP / C.ADDI
    else if f3 == 1#3 then (.x0, .x0)                   -- C.JAL
    else if f3 == 2#3 then (.x0, .x0)                   -- C.LI
    else if f3 == 3#3 then
      if rd5 == 2#5 then (.x2, .x0) else (.x0, .x0)     -- C.ADDI16SP / C.LUI
    else if f3 == 4#3 then
      let sub := c.extractLsb' 10 2
      if sub == 0#2 || sub == 1#2 then
        (rs1p, Reg.ofBitVec5 rs25)                      -- C.SRLI / C.SRAI (E2: rs2 = shamt!)
      else if sub == 2#2 then
        (rs1p, .x0)                                     -- C.ANDI
      else
        (rs1p, rs2p)                                    -- C.SUB / XOR / OR / AND
    else if f3 == 5#3 then (.x0, .x0)                   -- C.J
    else (rs1p, .x0)                                    -- C.BEQZ / C.BNEZ
  else
    -- op == 2#2
    if f3 == 0#3 then
      (Reg.ofBitVec5 rd5, Reg.ofBitVec5 rs25)           -- C.SLLI (E2: rs2 = shamt!)
    else if f3 == 2#3 then (.x2, .x0)                   -- C.LWSP
    else if f3 == 4#3 then
      if rs25 == 0#5 then (Reg.ofBitVec5 rd5, .x0)      -- C.JR / C.JALR
      else if c.getLsbD 12 then (Reg.ofBitVec5 rd5, Reg.ofBitVec5 rs25) -- C.ADD
      else (.x0, Reg.ofBitVec5 rs25)                    -- C.MV
    else (.x2, Reg.ofBitVec5 rs25)                      -- C.SWSP

/-- Decode an instruction fetched as `(lo16, full32)` using `Kraken.RISCV.decode32 .RV32`
(when `lo16[1:0] == 3#2`) or `Kraken.RISCV.decode16 .RV32` (when compressed).
Returns `none` on any illegal or BIO-unsupported instruction (which traps). -/
@[expose] def bioDecode (lo16 : BitVec 16) (full32 : BitVec 32) : Option DecodedBioInstr :=
  if lo16.extractLsb' 0 2 == 3#2 then
    match decode32 .RV32 full32 with
    | none => none
    | some ins =>
      if !isBioSupportedOp ins.op then none
      else
        let r1 := Reg.ofBitVec5 (rvRs1 full32)
        let r2 := Reg.ofBitVec5 (rvRs2 full32)
        let rawRd := Reg.ofBitVec5 (rvRd full32)
        some {
          instr  := ins
          size   := 4
          raddr1 := r1
          raddr2 := r2
          ren1   := !isJalOp ins.op
          ren2   := opRen2 ins.op
          rd     := bioDestReg ins.op rawRd
        }
  else
    match decode16 .RV32 lo16 with
    | none => none
    | some ins =>
      if !isBioSupportedOp ins.op then none
      else
        let (r1, r2) := rvcDecodedRs lo16
        some {
          instr  := ins
          size   := 2
          raddr1 := r1
          raddr2 := r2
          ren1   := !isJalOp ins.op
          ren2   := opRen2 ins.op
          rd     := bioDestReg ins.op .x0
        }

/-! ## 3. Exact `picorv32_regs_bio` Read-Side Effect Predicates -/

/-- Exact 4-bit `regfifo_rd` strobe computed by `picorv32_regs_bio` (`bio_bdma.sv:2172-2239`).
Notice E3: `raddr2` is evaluated second and overwrites `regfifo_rd[k]` with `ren2`, so if
`raddr1 == raddr2 ∈ x16..x19` and `ren2 = false`, the FIFO read strobe is cancelled to `0`. -/
@[expose] def bioFifoRdMask (d : DecodedBioInstr) : BitVec 4 :=
  let m1 : BitVec 4 :=
    match d.raddr1 with
    | .x16 => if d.ren1 then 0b0001#4 else 0#4
    | .x17 => if d.ren1 then 0b0010#4 else 0#4
    | .x18 => if d.ren1 then 0b0100#4 else 0#4
    | .x19 => if d.ren1 then 0b1000#4 else 0#4
    | _    => 0#4
  match d.raddr2 with
  | .x16 => if d.ren2 then m1 ||| 0b0001#4 else m1 &&& ~~~0b0001#4
  | .x17 => if d.ren2 then m1 ||| 0b0010#4 else m1 &&& ~~~0b0010#4
  | .x18 => if d.ren2 then m1 ||| 0b0100#4 else m1 &&& ~~~0b0100#4
  | .x19 => if d.ren2 then m1 ||| 0b1000#4 else m1 &&& ~~~0b1000#4
  | _    => m1

/-- Whether `picorv32_regs_bio` asserts `quanta_rd = 1` (`bio_bdma.sv:2197-2200,2240-2243`).
Not gated by `ren1`/`ren2` (E1/E2). -/
@[expose] def bioQuantaRd (d : DecodedBioInstr) : Bool :=
  d.raddr1 == .x20 || d.raddr2 == .x20

/-- Whether `picorv32_regs_bio` reads `x30` with read-enable asserted (`bio_bdma.sv:2128-2129`). -/
@[expose] def bioEventRd (d : DecodedBioInstr) : Bool :=
  (d.ren1 && d.raddr1 == .x30) || (d.ren2 && d.raddr2 == .x30)

/-- Whether a register index is a FIFO (`x16..x19`), returning its `FifoId`. -/
@[expose] def regToFifo? (r : Reg) : Option FifoId :=
  match r with
  | .x16 => some ⟨0, by decide⟩
  | .x17 => some ⟨1, by decide⟩
  | .x18 => some ⟨2, by decide⟩
  | .x19 => some ⟨3, by decide⟩
  | _    => none

/-- Whether a register index is volatile or side-effecting on read (`x16..x19`, `x21`,
`x30`, `x31`). Used to determine when a writeback-phase stall must latch `PendingWb`. -/
@[expose] def isVolatileOrSideEffectReg (r : Reg) : Bool :=
  match r with
  | .x16 | .x17 | .x18 | .x19 | .x21 | .x30 | .x31 => true
  | _ => false

/-! ## 4. Architectural Operand Helpers & 3-Tier Well-Formedness Hierarchy -/

/-- Architectural source registers `(rs1?, rs2?)` actually consumed by a supported BIO op.
Excludes phantom bitfields on `LUI`, `AUIPC`, `JAL`, `FENCE`, and I-type immediates. -/
@[expose] def opSrcRegs (op : Operation) : Option Reg × Option Reg :=
  match op with
  | .LUI _ _ | .AUIPC _ _ | .JAL _ _ | .FENCE _ _ => (none, none)
  | .JALR _ rs1 _
  | .ADDI _ rs1 _ | .SLTI _ rs1 _ | .SLTIU _ rs1 _
  | .XORI _ rs1 _ | .ORI _ rs1 _ | .ANDI _ rs1 _
  | .SLLI _ rs1 _ | .SRLI _ rs1 _ | .SRAI _ rs1 _ => (some rs1, none)
  | .LB _ src | .LH _ src | .LW _ src | .LBU _ src | .LHU _ src => (some src.base, none)
  | .BEQ rs1 rs2 _ | .BNE rs1 rs2 _ | .BLT rs1 rs2 _
  | .BGE rs1 rs2 _ | .BLTU rs1 rs2 _ | .BGEU rs1 rs2 _
  | .ADD _ rs1 rs2 | .SUB _ rs1 rs2 | .SLL _ rs1 rs2 | .SLT _ rs1 rs2 | .SLTU _ rs1 rs2
  | .XOR _ rs1 rs2 | .SRL _ rs1 rs2 | .SRA _ rs1 rs2 | .OR _ rs1 rs2 | .AND _ rs1 rs2
  | .MUL _ rs1 rs2 | .MULH _ rs1 rs2 | .MULHSU _ rs1 rs2 | .MULHU _ rs1 rs2 =>
    (some rs1, some rs2)
  | .SB rs2 dst | .SH rs2 dst | .SW rs2 dst => (some dst.base, some rs2)
  | _ => (none, none)

/-- Architectural destination register of a supported BIO op (`none` for branches, stores,
canonical `FENCE`, and `rd = x0`). -/
@[expose] def opArchRd (op : Operation) : Option Reg :=
  match op with
  | .FENCE _ _ => none
  | _          => bioDestReg op .x0

/-- Single-register FIFO read mask (`x16..x19` → bit `0..3`, all others → `0#4`). -/
@[expose] def fifoMaskOfReg (r : Reg) : BitVec 4 :=
  match r with
  | .x16 => 0b0001#4
  | .x17 => 0b0010#4
  | .x18 => 0b0100#4
  | .x19 => 0b1000#4
  | _    => 0#4

/-- Clean architectural FIFO read mask derived strictly from `opSrcRegs op` (no phantom bits). -/
@[expose] def archFifoRdMask (op : Operation) : BitVec 4 :=
  let (s1, s2) := opSrcRegs op
  (match s1 with | some r => fifoMaskOfReg r | none => 0#4) |||
  (match s2 with | some r => fifoMaskOfReg r | none => 0#4)

/-- Clean architectural `x30` event-read predicate derived strictly from `opSrcRegs op`. -/
@[expose] def archEventRd (op : Operation) : Bool :=
  let (s1, s2) := opSrcRegs op
  (s1 == some .x30) || (s2 == some .x30)

/-- Clean architectural volatile/side-effecting read predicate for Layer B (`stepCoreCleanOp`). -/
@[expose] def archHasSideEffectOrVolatileRead (op : Operation) : Bool :=
  let (s1, s2) := opSrcRegs op
  archFifoRdMask op != 0#4 ||
  (match s1 with | some r => isVolatileOrSideEffectReg r | none => false) ||
  (match s2 with | some r => isVolatileOrSideEffectReg r | none => false) ||
  isLoadOp op

/-- Whether the read/memory phase of `d` mutates shared state (genuine or phantom FIFO pop),
performs a genuine or phantom `x30` event wait (`bioEventRd`), or observes a volatile
architectural source (`x21`, `x30`, `x31`, or memory load).
Gated by `opSrcRegs` on non-FIFO/non-event volatile registers (`x21`, `x31`) so hazard-free
`LUI`/`AUIPC` with phantom `x21`/`x31` do not spuriously latch `PendingWb`. -/
@[expose] def hasSideEffectOrVolatileRead (d : DecodedBioInstr) : Bool :=
  let (s1, s2) := opSrcRegs d.instr.op
  bioFifoRdMask d != 0#4 ||
  bioEventRd d ||
  (match s1 with | some r => isVolatileOrSideEffectReg r | none => false) ||
  (match s2 with | some r => isVolatileOrSideEffectReg r | none => false) ||
  isLoadOp d.instr.op

/-- True iff every architectural source and destination register of `op` lies in `x0..x15`. -/
@[expose] def opUsesOnlyRv32eRegs (op : Operation) : Bool :=
  let (s1, s2) := opSrcRegs op
  (match opArchRd op with | none => true | some r => r.toNat < 16) &&
  (match s1 with | none => true | some r => r.toNat < 16) &&
  (match s2 with | none => true | some r => r.toNat < 16)

/-- **Tier 1 (Wave-2 L3 Hardware-Refinement Precondition):**
Minimum static condition under which fabricated silicon (`qBioCore` + `qBioBdma`) refines
single-step `BioIsa.stepCore` without cycle-count or undefined-value divergence.
Excludes:
- E2 / E9.2c: ungated multi-quantum `quanta_rd` (`raddr1 == x20 ∨ raddr2 == x20`, including
  RV32C shifts with `shamt = 20`).
- E4 (writeback): non-canonical `FENCE` with `rd ≠ x0` (writes `32'bx` `alu_out_q`).
- E5 (`MUL*`): `MUL*` with blocking FIFO (`x16..x19`) or event (`x30`) source operand
  (4-cycle `ld_rs1` multi-pop / mid-multiply `stalling_for_event` re-stall).
- E9.2a: dual distinct FIFO reads in one instruction (stall drains non-empty FIFO).
- E9.2b: combined FIFO read + `x30` event read (event stall drains FIFO every `aclk`). -/
@[expose] def bioRefinableInstr (d : DecodedBioInstr) : Bool :=
  let noQuantaRd := !bioQuantaRd d
  let noFenceWb  := !(isFenceOp d.instr.op && d.rd.isSome)
  let noMulBlocking :=
    if isMulOp d.instr.op then
      !(regToFifo? d.raddr1).isSome && !(regToFifo? d.raddr2).isSome &&
      d.raddr1 != .x30 && d.raddr2 != .x30
    else true
  let noDualDistinctFifo :=
    match regToFifo? d.raddr1, regToFifo? d.raddr2 with
    | some f1, some f2 => !(d.ren1 && d.ren2 && f1 != f2)
    | _, _ => true
  let noFifoAndEvent := !(bioFifoRdMask d != 0#4 && bioEventRd d)
  noQuantaRd && noFenceWb && noMulBlocking && noDualDistinctFifo && noFifoAndEvent

/-- **Tier 2 (Layer-B Clean BIO ISA Well-Formedness):**
`bioRefinableInstr` plus absence of all remaining PicoRV32/BIO phantom-register errata
(E1 phantom `rs1` on `LUI`/`AUIPC`, E3 `raddr2` FIFO-read clobber, E4 phantom operands on
`FENCE`). Every instruction satisfying `bioWellFormedInstr` obeys `stepCoreCleanOp`. -/
@[expose] def bioWellFormedInstr (d : DecodedBioInstr) : Bool :=
  let noUPhantom :=
    match d.instr.op with
    | .LUI _ _ | .AUIPC _ _ =>
      !(regToFifo? d.raddr1).isSome && d.raddr1 != .x30
    | _ => true
  let noClobber :=
    !(!d.ren2 && d.ren1 && d.raddr1 == d.raddr2 && (regToFifo? d.raddr1).isSome)
  let noFencePhantom :=
    if isFenceOp d.instr.op then
      !(regToFifo? d.raddr1).isSome && d.raddr1 != .x30 &&
      !(regToFifo? d.raddr2).isSome && d.raddr2 != .x30
    else true
  bioRefinableInstr d && noUPhantom && noClobber && noFencePhantom

/-- Backwards-compatible alias for Tier-2 errata-free BIO well-formedness. -/
abbrev bioNoPhantomHazard := bioWellFormedInstr

/-- **Tier 3 (Pure RV32E+C+Zmmul Compute Predicate):**
Errata-free BIO instruction touching strictly `x0..x15` (no BIO device registers `x16..x31`),
enabling direct 1-lemma simulation of `Kraken.RISCV.byteStep1 .rv32imc` (`KrakenBridge`). -/
@[expose] def isPureRv32eBioInstr (d : DecodedBioInstr) : Bool :=
  bioWellFormedInstr d && opUsesOnlyRv32eRegs d.instr.op

end LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa
