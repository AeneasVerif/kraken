/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Examples.Rv32iSpec
public import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Native.Std3Guard

/-!
# `TV0Bio` (`TinyVault-MCU/0-BIO`) Pure Architectural ISA Specification
(`LeanQbe.T.Examples.Quartz.TinySilicon.Tv0Bio.Spec`)

Pure Tier-0 (`<= std3`, `0` `sorry`, `0` warnings) golden ISA specification for **`TV0Bio`**:
- **Base ISA:** RV32E (16 general-purpose registers `x0..x15`, `x0 = 0`, little-endian, M-mode
  only), composing directly with `Quartz.Examples.Rv32iSpec.{AluOp, BranchOp}` for ALU and
  branch semantics.
- **Compressed Extension (`RVC` / `C`):** Complete 16-bit RV32EC instruction expander
  `rvcExpand : BitVec 16 → Option (BitVec 32)` covering Quadrants `00`, `01`, and `10`.
- **Baochip-Inspired `BIO-Light` Single-Cycle I/O Register Bank (`x20..x25`):**
  Zero inter-core FIFO RAM (tailored for single-core TinyTapeout / wafer.space silicon):
  - `x20` (`qwait` / `cycle`): read returns 32-bit `cycleCnt`; write sets quantum mask & enters
    deterministic quantum-wait until `(cycleCnt & mask) == 0`.
  - `x21` (`gpval`): 1-cycle GPIO read (`zext(32, bioIn)`) / masked output write.
  - `x22` (`gpset`): 1-cycle atomic set `bioOut |= (val[7:0] & bioMask)`.
  - `x23` (`gpclrn`): 1-cycle clear-on-0 `bioOut &= (val[7:0] | ~bioMask)`.
  - `x24` (`gpdir`): 1-cycle GPIO direction control (`bioDir := val[7:0]`).
  - `x25` (`gpmask`): 1-cycle write mask (`bioMask := val[7:0]`).
- **Fail-Closed `HALT` Discipline:** `ECALL`, `EBREAK`, illegal instructions, reserved register
  indices (`16..19`, `26..31`), and misaligned loads/stores/jumps enter an absorbing sticky
  `halted = true` state that only reset leaves.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.TinySilicon.Tv0Bio.Spec

open LeanQbe.T.Examples.Quartz.Examples.Rv32iSpec

@[expose] public section

/-! ## 1. Additional RV32E Opcodes & BIO-Light Register Constants -/

def opcLoad   : BitVec 7 := 0x03#7
def opcStore  : BitVec 7 := 0x23#7
def opcMiscM  : BitVec 7 := 0x0F#7
def opcSystem : BitVec 7 := 0x73#7

/-- BIO-Light register indices in the unused upper `x16..x31` space of `RV32E`. -/
def regBioQWait : BitVec 5 := 20#5
def regBioGpVal : BitVec 5 := 21#5
def regBioGpSet : BitVec 5 := 22#5
def regBioGpClr : BitVec 5 := 23#5
def regBioGpDir : BitVec 5 := 24#5
def regBioGpMsk : BitVec 5 := 25#5

/-- True iff 5-bit register index `r` is a valid RV32E GPR (`0..15`). -/
def isGprIdx (r : BitVec 5) : Bool := r.toNat < 16

/-- True iff 5-bit register index `r` is one of the 6 `BIO-Light` registers (`20..25`). -/
def isBioIdx (r : BitVec 5) : Bool := 20 ≤ r.toNat && r.toNat ≤ 25

/-- True iff 5-bit register index `r` is legal in `TV0Bio` (`x0..x15` or `x20..x25`). -/
def isLegalReg (r : BitVec 5) : Bool := isGprIdx r || isBioIdx r

/-! ## 2. Complete RV32EC Compressed (`16 → 32`) Instruction Expander -/

/-- Encode a standard 32-bit R-type RISC-V instruction. -/
def encR (f7 : BitVec 7) (rs2 rs1 : BitVec 5) (f3 : BitVec 3) (rd : BitVec 5)
    (opc : BitVec 7) : BitVec 32 :=
  f7 ++ rs2 ++ rs1 ++ f3 ++ rd ++ opc

/-- Encode a standard 32-bit I-type RISC-V instruction. -/
def encI (imm12 : BitVec 12) (rs1 : BitVec 5) (f3 : BitVec 3) (rd : BitVec 5)
    (opc : BitVec 7) : BitVec 32 :=
  imm12 ++ rs1 ++ f3 ++ rd ++ opc

/-- Encode a standard 32-bit S-type RISC-V instruction. -/
def encS (imm12 : BitVec 12) (rs2 rs1 : BitVec 5) (f3 : BitVec 3)
    (opc : BitVec 7) : BitVec 32 :=
  (imm12.extractLsb' 5 7) ++ rs2 ++ rs1 ++ f3 ++ (imm12.extractLsb' 0 5) ++ opc

/-- Encode a standard 32-bit B-type RISC-V branch instruction (imm13[0] = 0). -/
def encB (imm13 : BitVec 13) (rs2 rs1 : BitVec 5) (f3 : BitVec 3) : BitVec 32 :=
  (imm13.extractLsb' 12 1) ++ (imm13.extractLsb' 5 6) ++ rs2 ++ rs1 ++ f3 ++
    (imm13.extractLsb' 1 4) ++ (imm13.extractLsb' 11 1) ++ opcBranch

/-- Encode a standard 32-bit U-type RISC-V instruction (`LUI`/`AUIPC`). -/
def encU (imm20 : BitVec 20) (rd : BitVec 5) (opc : BitVec 7) : BitVec 32 :=
  imm20 ++ rd ++ opc

/-- Encode a standard 32-bit J-type RISC-V jump instruction (`JAL`, imm21[0] = 0). -/
def encJ (imm21 : BitVec 21) (rd : BitVec 5) : BitVec 32 :=
  (imm21.extractLsb' 20 1) ++ (imm21.extractLsb' 1 10) ++
    (imm21.extractLsb' 11 1) ++ (imm21.extractLsb' 12 8) ++ rd ++ opcJal

/-- Expand a 3-bit RVC prime register `r'` to `x8..x15`. -/
def rvcRegPrime (r3 : BitVec 3) : BitVec 5 := 1#2 ++ r3

/-- Complete RV32EC 16-bit compressed instruction expander (`rvcExpand`).
Returns `none` for Quadrant `11` (32-bit instructions) and illegal/reserved RVC encodings. -/
def rvcExpand (h : BitVec 16) : Option (BitVec 32) :=
  let q := h.extractLsb' 0 2
  let f3 := h.extractLsb' 13 3
  let rd5 := h.extractLsb' 7 5
  let rs2_5 := h.extractLsb' 2 5
  let rs1p := rvcRegPrime (h.extractLsb' 7 3)
  let rdp := rvcRegPrime (h.extractLsb' 2 3)
  if q == 0#2 then -- Quadrant 00: C.ADDI4SPN, C.LW, C.SW
    if f3 == 0#3 then -- C.ADDI4SPN: addi rd', x2, nzuimm[9:2]
      let imm12 : BitVec 12 :=
        0#2 ++ (h.extractLsb' 7 4) ++ (h.extractLsb' 11 2) ++
          (h.extractLsb' 5 1) ++ (h.extractLsb' 6 1) ++ 0#2
      if imm12 == 0#12 then none
      else some (encI imm12 2#5 0#3 rdp opcOpImm)
    else if f3 == 2#3 then -- C.LW: lw rd', uimm[6:2](rs1')
      let imm12 : BitVec 12 :=
        0#5 ++ (h.extractLsb' 5 1) ++ (h.extractLsb' 10 3) ++ (h.extractLsb' 6 1) ++ 0#2
      some (encI imm12 rs1p 2#3 rdp opcLoad)
    else if f3 == 6#3 then -- C.SW: sw rs2', uimm[6:2](rs1')
      let imm12 : BitVec 12 :=
        0#5 ++ (h.extractLsb' 5 1) ++ (h.extractLsb' 10 3) ++ (h.extractLsb' 6 1) ++ 0#2
      some (encS imm12 rdp rs1p 2#3 opcStore)
    else none
  else if q == 1#2 then
    -- Quadrant 01: C.ADDI/NOP, C.JAL, C.LI, C.ADDI16SP/C.LUI, ALU-imm/reg, C.J, C.BEQZ/BNEZ
    let imm6 : BitVec 6 := (h.extractLsb' 12 1) ++ (h.extractLsb' 2 5)
    let imm12S : BitVec 12 := imm6.signExtend 12
    let jOff12 : BitVec 12 :=
      (h.extractLsb' 12 1) ++ (h.extractLsb' 8 1) ++ (h.extractLsb' 9 2) ++
        (h.extractLsb' 6 1) ++ (h.extractLsb' 7 1) ++ (h.extractLsb' 2 1) ++
        (h.extractLsb' 11 1) ++ (h.extractLsb' 3 3) ++ 0#1
    let bOff9 : BitVec 9 :=
      (h.extractLsb' 12 1) ++ (h.extractLsb' 5 2) ++ (h.extractLsb' 2 1) ++
        (h.extractLsb' 10 2) ++ (h.extractLsb' 3 2) ++ 0#1
    if f3 == 0#3 then -- C.NOP / C.ADDI
      some (encI imm12S rd5 0#3 rd5 opcOpImm)
    else if f3 == 1#3 then -- C.JAL (RV32): jal x1, offset
      some (encJ (jOff12.signExtend 21) 1#5)
    else if f3 == 2#3 then -- C.LI: addi rd, x0, imm6
      some (encI imm12S 0#5 0#3 rd5 opcOpImm)
    else if f3 == 3#3 then
      if rd5 == 2#5 then -- C.ADDI16SP
        let nz10 : BitVec 10 :=
          (h.extractLsb' 12 1) ++ (h.extractLsb' 3 2) ++ (h.extractLsb' 5 1) ++
            (h.extractLsb' 2 1) ++ (h.extractLsb' 6 1) ++ 0#4
        if nz10 == 0#10 then none
        else some (encI (nz10.signExtend 12) 2#5 0#3 2#5 opcOpImm)
      else -- C.LUI (imm6 != 0)
        if imm6 == 0#6 then none
        else some (encU (imm6.signExtend 20) rd5 opcLui)
    else if f3 == 4#3 then -- C.SRLI, C.SRAI, C.ANDI, C.SUB/XOR/OR/AND
      let subOp := h.extractLsb' 10 2
      let shamt5 := h.extractLsb' 2 5
      let bit12 := h.extractLsb' 12 1
      if subOp == 0#2 then -- C.SRLI (bit12 must be 0 in RV32)
        if bit12 != 0#1 then none
        else some (encI (0#7 ++ shamt5) rs1p 5#3 rs1p opcOpImm)
      else if subOp == 1#2 then -- C.SRAI (bit12 must be 0 in RV32)
        if bit12 != 0#1 then none
        else some (encI (0x20#7 ++ shamt5) rs1p 5#3 rs1p opcOpImm)
      else if subOp == 2#2 then -- C.ANDI
        some (encI imm12S rs1p 7#3 rs1p opcOpImm)
      else -- subOp == 3#2: C.SUB/XOR/OR/AND (bit12 == 0)
        if bit12 != 0#1 then none
        else
          let op2 := h.extractLsb' 5 2
          if op2 == 0#2 then some (encR 0x20#7 rdp rs1p 0#3 rs1p opcOp) -- SUB
          else if op2 == 1#2 then some (encR 0x00#7 rdp rs1p 4#3 rs1p opcOp) -- XOR
          else if op2 == 2#2 then some (encR 0x00#7 rdp rs1p 6#3 rs1p opcOp) -- OR
          else some (encR 0x00#7 rdp rs1p 7#3 rs1p opcOp) -- AND
    else if f3 == 5#3 then -- C.J: jal x0, offset
      some (encJ (jOff12.signExtend 21) 0#5)
    else if f3 == 6#3 then -- C.BEQZ: beq rs1', x0, offset
      some (encB (bOff9.signExtend 13) 0#5 rs1p 0#3)
    else -- 7#3 C.BNEZ: bne rs1', x0, offset
      some (encB (bOff9.signExtend 13) 0#5 rs1p 1#3)
  else if q == 2#2 then -- Quadrant 10: C.SLLI, C.LWSP, C.JR/C.MV/C.EBREAK/C.JALR/C.ADD, C.SWSP
    let bit12 := h.extractLsb' 12 1
    if f3 == 0#3 then -- C.SLLI (bit12 == 0 in RV32)
      if bit12 != 0#1 then none
      else some (encI (0#7 ++ rs2_5) rd5 1#3 rd5 opcOpImm)
    else if f3 == 2#3 then -- C.LWSP (rd != 0)
      if rd5 == 0#5 then none
      else
        let imm12 : BitVec 12 :=
          0#4 ++ (h.extractLsb' 2 2) ++ (h.extractLsb' 12 1) ++ (h.extractLsb' 4 3) ++ 0#2
        some (encI imm12 2#5 2#3 rd5 opcLoad)
    else if f3 == 4#3 then
      if bit12 == 0#1 then
        if rs2_5 == 0#5 then -- C.JR (rs1 != 0)
          if rd5 == 0#5 then none
          else some (encI 0#12 rd5 0#3 0#5 opcJalr)
        else -- C.MV: add rd, x0, rs2 (reaches x20..x25 BIO registers!)
          some (encR 0#7 rs2_5 0#5 0#3 rd5 opcOp)
      else
        if rs2_5 == 0#5 then
          if rd5 == 0#5 then -- C.EBREAK
            some 0x00100073#32
          else -- C.JALR: jalr x1, 0(rs1)
            some (encI 0#12 rd5 0#3 1#5 opcJalr)
        else -- C.ADD: add rd, rd, rs2
          some (encR 0#7 rs2_5 rd5 0#3 rd5 opcOp)
    else if f3 == 6#3 then -- C.SWSP
      let imm12 : BitVec 12 :=
        0#4 ++ (h.extractLsb' 7 2) ++ (h.extractLsb' 9 4) ++ 0#2
      some (encS imm12 rs2_5 2#5 2#3 opcStore)
    else none
  else none -- Quadrant 11 (32-bit instruction)

/-! ## 3. Architectural State, BIO-Light Operations & Single-Step Semantics -/

/-- Architectural state of `TV0Bio` (`RV32EC` + `BIO-Light` single-cycle GPIO + sticky `HALT`). -/
structure Tv0ArchState where
  pc       : BitVec 32
  regs     : Fin 16 → BitVec 32
  halted   : Bool
  bioOut   : BitVec 8
  bioDir   : BitVec 8
  bioMask  : BitVec 8
  qwaitReq : Bool
  qwaitMsk : BitVec 4

/-- Architectural invariant: `x0 == 0` and `pc[0] == 0` (halfword-aligned for RVC). -/
def Tv0ArchState.wf (s : Tv0ArchState) : Prop :=
  s.regs ⟨0, by decide⟩ = 0#32 ∧ s.pc.getLsbD 0 = false

/-- Reset state of `TV0Bio` (`pc = 0`, all GPRs `0`, not halted, `bioMask = 0xFF`). -/
def Tv0ArchState.reset : Tv0ArchState where
  pc       := 0#32
  regs     := fun _ => 0#32
  halted   := false
  bioOut   := 0#8
  bioDir   := 0#8
  bioMask  := 0xFF#8
  qwaitReq := false
  qwaitMsk := 0#4

/-- Memory / bus access descriptor produced by one architectural instruction step. -/
structure Tv0MemOp where
  isLoad   : Bool := false
  isStore  : Bool := false
  addr     : BitVec 32 := 0#32
  wdata    : BitVec 32 := 0#32
  wstrb    : BitVec 4 := 0#4
  funct3   : BitVec 3 := 0#3
  deriving DecidableEq, Repr, Inhabited

/-- Read a register `r` (`x0..x15` GPR or `x20..x25` BIO-Light). -/
def readRegBio (s : Tv0ArchState) (bioIn : BitVec 8) (cycleCnt : BitVec 32)
    (r : BitVec 5) : BitVec 32 :=
  if h : r.toNat < 16 then
    if r == 0#5 then 0#32 else s.regs ⟨r.toNat, h⟩
  else if r == regBioQWait then cycleCnt
  else if r == regBioGpVal then bioIn.setWidth 32
  else if r == regBioGpSet then s.bioOut.setWidth 32
  else if r == regBioGpClr then s.bioOut.setWidth 32
  else if r == regBioGpDir then s.bioDir.setWidth 32
  else if r == regBioGpMsk then s.bioMask.setWidth 32
  else 0#32

/-- Write a register `rd` (`x1..x15` GPR or `x20..x25` BIO-Light single-cycle I/O). -/
def writeRegBio (s : Tv0ArchState) (rd : BitVec 5) (v : BitVec 32) : Tv0ArchState :=
  let v8 : BitVec 8 := v.extractLsb' 0 8
  if rd == 0#5 then s
  else if rd.toNat < 16 then
    { s with regs := fun i => if i.val == rd.toNat then v else s.regs i }
  else if rd == regBioQWait then
    { s with qwaitReq := true, qwaitMsk := v.extractLsb' 0 4 }
  else if rd == regBioGpVal then
    { s with bioOut := (s.bioOut &&& ~~~s.bioMask) ||| (v8 &&& s.bioMask) }
  else if rd == regBioGpSet then
    { s with bioOut := s.bioOut ||| (v8 &&& s.bioMask) }
  else if rd == regBioGpClr then
    { s with bioOut := s.bioOut &&& (v8 ||| ~~~s.bioMask) }
  else if rd == regBioGpDir then
    { s with bioDir := v8 }
  else if rd == regBioGpMsk then
    { s with bioMask := v8 }
  else s

/-- Extract and sign/zero-extend a loaded byte/halfword/word at byte offset `addr[1:0]`. -/
def extractLoadData (rdata : BitVec 32) (off : BitVec 2) (f3 : BitVec 3) : BitVec 32 :=
  let shifted := rdata >>> (off.toNat * 8)
  if f3 == 0#3 then (shifted.extractLsb' 0 8).signExtend 32   -- LB
  else if f3 == 1#3 then (shifted.extractLsb' 0 16).signExtend 32  -- LH
  else if f3 == 4#3 then (shifted.extractLsb' 0 8).setWidth 32     -- LBU
  else if f3 == 5#3 then (shifted.extractLsb' 0 16).setWidth 32    -- LHU
  else rdata                                                       -- LW

/-- Compute aligned store write-data and 4-bit byte strobe for `SB`/`SH`/`SW`. -/
def alignStoreData (wval : BitVec 32) (off : BitVec 2) (f3 : BitVec 3) :
    BitVec 32 × BitVec 4 :=
  let sh := off.toNat * 8
  if f3 == 0#3 then ((wval.extractLsb' 0 8).setWidth 32 <<< sh, 1#4 <<< off.toNat)
  else if f3 == 1#3 then ((wval.extractLsb' 0 16).setWidth 32 <<< sh, 3#4 <<< off.toNat)
  else (wval, 0xF#4)

/-- Check load/store natural alignment (`SB`/`LB`/`LBU` always aligned; `SH`/`LH`/`LHU` even;
`SW`/`LW` 4-byte aligned). -/
def memAligned (addr : BitVec 32) (f3 : BitVec 3) : Bool :=
  let lo2 := addr.extractLsb' 0 2
  if f3 == 0#3 || f3 == 4#3 then true
  else if f3 == 1#3 || f3 == 5#3 then lo2.extractLsb' 0 1 == 0#1
  else if f3 == 2#3 then lo2 == 0#2
  else false

/-- True iff `f3` is a valid RV32E load `funct3` (`0, 1, 2, 4, 5`). -/
def isValidLoadF3 (f3 : BitVec 3) : Bool :=
  f3 == 0#3 || f3 == 1#3 || f3 == 2#3 || f3 == 4#3 || f3 == 5#3

/-- True iff `f3` is a valid RV32E store `funct3` (`0, 1, 2`). -/
def isValidStoreF3 (f3 : BitVec 3) : Bool :=
  f3 == 0#3 || f3 == 1#3 || f3 == 2#3

/-- True iff `f3` is a valid RV32E branch `funct3` (`0, 1, 4, 5, 6, 7`). -/
def isValidBranchF3 (f3 : BitVec 3) : Bool :=
  f3 == 0#3 || f3 == 1#3 || f3 == 4#3 || f3 == 5#3 || f3 == 6#3 || f3 == 7#3

/-- Single-instruction architectural step of `TV0Bio` (`RV32EC` + `BIO-Light`).
Takes `(s, instr32, isCompressed, rdata, bioIn, cycleCnt)` where `instr32` is already expanded:
`isCompressed = true` sets `pcInc = 2` (else `4`); `instrValid = false` enters `HALT`. -/
noncomputable def tv0Step (s : Tv0ArchState) (instr : BitVec 32) (instrValid isCompressed : Bool)
    (rdata : BitVec 32) (bioIn : BitVec 8) (cycleCnt : BitVec 32) :
    Tv0ArchState × Tv0MemOp :=
  if s.halted then (s, {})
  else if !instrValid then ({ s with halted := true, qwaitReq := false }, {})
  else
    let s0 := { s with qwaitReq := false }
    let opc := instrOpcode instr
    let rd  := instrRd instr
    let f3  := instrFunct3 instr
    let rs1 := instrRs1 instr
    let rs2 := instrRs2 instr
    let f7  := instrFunct7 instr
    let pcInc : BitVec 32 := if isCompressed then 2#32 else 4#32
    let pcNextSeq := s.pc + pcInc
    let v1 := readRegBio s bioIn cycleCnt rs1
    let v2 := readRegBio s bioIn cycleCnt rs2
    let haltSt : Tv0ArchState × Tv0MemOp := ({ s0 with halted := true }, {})
    if opc == opcLui then
      if !isLegalReg rd then haltSt
      else ({ writeRegBio s0 rd (immU instr) with pc := pcNextSeq }, {})
    else if opc == opcAuipc then
      if !isLegalReg rd then haltSt
      else ({ writeRegBio s0 rd (s.pc + immU instr) with pc := pcNextSeq }, {})
    else if opc == opcJal then
      let tgt := s.pc + immJ instr
      if !isLegalReg rd || tgt.getLsbD 0 then haltSt
      else ({ writeRegBio s0 rd pcNextSeq with pc := tgt }, {})
    else if opc == opcJalr then
      let tgt := (v1 + immI instr) &&& 0xFFFFFFFE#32
      if f3 != 0#3 || !isLegalReg rs1 || !isLegalReg rd || tgt.getLsbD 0 then haltSt
      else ({ writeRegBio s0 rd pcNextSeq with pc := tgt }, {})
    else if opc == opcBranch then
      if !isValidBranchF3 f3 || !isLegalReg rs1 || !isLegalReg rs2 then haltSt
      else
        let taken := (BranchOp.ofBv f3).eval v1 v2
        let tgt := s.pc + immB instr
        if taken && tgt.getLsbD 0 then haltSt
        else ({ s0 with pc := if taken then tgt else pcNextSeq }, {})
    else if opc == opcLoad then
      let addr := v1 + immI instr
      if !isValidLoadF3 f3 || !isLegalReg rs1 || !isLegalReg rd || !memAligned addr f3 then
        haltSt
      else
        let ldVal := extractLoadData rdata (addr.extractLsb' 0 2) f3
        let mop : Tv0MemOp := { isLoad := true, addr := addr, funct3 := f3 }
        ({ writeRegBio s0 rd ldVal with pc := pcNextSeq }, mop)
    else if opc == opcStore then
      let addr := v1 + immS instr
      if !isValidStoreF3 f3 || !isLegalReg rs1 || !isLegalReg rs2 || !memAligned addr f3 then
        haltSt
      else
        let (wd, ws) := alignStoreData v2 (addr.extractLsb' 0 2) f3
        let mop : Tv0MemOp :=
          { isStore := true, addr := addr, wdata := wd, wstrb := ws, funct3 := f3 }
        ({ s0 with pc := pcNextSeq }, mop)
    else if opc == opcOpImm then
      let isShift := f3 == 1#3 || f3 == 5#3
      let shiftOk := (f3 == 1#3 && f7 == 0x00#7) ||
        (f3 == 5#3 && (f7 == 0x00#7 || f7 == 0x20#7))
      if !isLegalReg rs1 || !isLegalReg rd || (isShift && !shiftOk) then haltSt
      else
        let aluCode : BitVec 4 :=
          (if f3 == 5#3 && f7.getLsbD 5 then 1#1 else 0#1) ++ f3
        let res := (AluOp.ofBv aluCode).eval v1 (immI instr)
        ({ writeRegBio s0 rd res with pc := pcNextSeq }, {})
    else if opc == opcOp then
      let f7Ok := f7 == 0x00#7 || (f7 == 0x20#7 && (f3 == 0#3 || f3 == 5#3))
      if !isLegalReg rs1 || !isLegalReg rs2 || !isLegalReg rd || !f7Ok then haltSt
      else
        let aluCode : BitVec 4 := (if f7.getLsbD 5 then 1#1 else 0#1) ++ f3
        let res := (AluOp.ofBv aluCode).eval v1 v2
        ({ writeRegBio s0 rd res with pc := pcNextSeq }, {})
    else if opc == opcMiscM then
      if f3 == 0#3 then ({ s0 with pc := pcNextSeq }, {}) else haltSt
    else
      haltSt -- ECALL, EBREAK, and all other opcodes enter sticky HALT

/-! ## 4. Core Architectural Theorems (`<= std3`) -/

theorem tv0Reset_wf : Tv0ArchState.reset.wf := ⟨rfl, rfl⟩

theorem writeRegBio_x0_preserved (s : Tv0ArchState) (rd : BitVec 5) (v : BitVec 32)
    (hx0 : s.regs ⟨0, by decide⟩ = 0#32) :
    (writeRegBio s rd v).regs ⟨0, by decide⟩ = 0#32 := by
  unfold writeRegBio
  dsimp only
  split
  · exact hx0
  · rename_i h0
    split
    · have hne : (0 : Nat) ≠ rd.toNat := by
        intro hz
        apply h0
        have : rd = 0#5 := BitVec.eq_of_toNat_eq hz.symm
        simp [this]
      simp [hne]
      exact hx0
    · repeat (split <;> try exact hx0)

theorem tv0Step_halt_absorbing (s : Tv0ArchState) (instr : BitVec 32) (iv ic : Bool)
    (rdata : BitVec 32) (bioIn : BitVec 8) (cyc : BitVec 32) (hHalt : s.halted = true) :
    tv0Step s instr iv ic rdata bioIn cyc = (s, {}) := by
  simp [tv0Step, hHalt]

theorem rvcExpand_quad3_none (h : BitVec 16) (hq : h.extractLsb' 0 2 = 3#2) :
    rvcExpand h = none := by
  unfold rvcExpand
  simp [hq]

theorem bio_gpval_single_cycle (s : Tv0ArchState) (v : BitVec 32) :
    (writeRegBio s regBioGpVal v).bioOut =
      (s.bioOut &&& ~~~s.bioMask) ||| (v.extractLsb' 0 8 &&& s.bioMask) := by
  rfl

theorem bio_gpset_single_cycle (s : Tv0ArchState) (v : BitVec 32) :
    (writeRegBio s regBioGpSet v).bioOut =
      s.bioOut ||| (v.extractLsb' 0 8 &&& s.bioMask) := by
  rfl

theorem bio_gpclrn_clears_zeros (s : Tv0ArchState) (v : BitVec 32) :
    (writeRegBio s regBioGpClr v).bioOut =
      s.bioOut &&& (v.extractLsb' 0 8 ||| ~~~s.bioMask) := by
  rfl

#assert_std3 tv0Reset_wf
#assert_std3 writeRegBio_x0_preserved
#assert_std3 tv0Step_halt_absorbing
#assert_std3 rvcExpand_quad3_none
#assert_std3 bio_gpval_single_cycle
#assert_std3 bio_gpset_single_cycle
#assert_std3 bio_gpclrn_clears_zeros

end

end LeanQbe.T.Examples.Quartz.TinySilicon.Tv0Bio.Spec
