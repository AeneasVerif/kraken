module

public import Kraken.RISCV.Syntax

@[expose] public section

namespace Kraken.RISCV

/-!
# RISC-V Machine-Code Decoder (`RV32IM`, `RV64IM`, `Zifencei`, `RV32C`)

Pure, kernel-friendly (`<= std3`) bit-field extractors, 32-bit instruction decoder (`decode32`),
and 16-bit RV32C decompressor (`expandRvc` / `decode16`) matching the RISC-V Unprivileged ISA
Specification (base integer ISA, M extension, Zifencei, and Ch. 16 RV32C).
-/

/-! ## Major Opcodes -/

abbrev opLoad    : BitVec 7 := 0b0000011#7
abbrev opMiscMem : BitVec 7 := 0b0001111#7
abbrev opAmo     : BitVec 7 := 0b0101111#7
abbrev opImm     : BitVec 7 := 0b0010011#7
abbrev opAuipc   : BitVec 7 := 0b0010111#7
abbrev opImm32   : BitVec 7 := 0b0011011#7
abbrev opStore   : BitVec 7 := 0b0100011#7
abbrev opReg     : BitVec 7 := 0b0110011#7
abbrev opLui     : BitVec 7 := 0b0110111#7
abbrev opReg32   : BitVec 7 := 0b0111011#7
abbrev opBranch  : BitVec 7 := 0b1100011#7
abbrev opJalr    : BitVec 7 := 0b1100111#7
abbrev opJal     : BitVec 7 := 0b1101111#7
abbrev opSystem  : BitVec 7 := 0b1110011#7

/-! ## Canonical Format Encoders (Shared by RV32C Expansion and `Encode`) -/

def encR (f7 : BitVec 7) (rs2 rs1 : BitVec 5) (f3 : BitVec 3) (rd : BitVec 5) (op : BitVec 7) :
    BitVec 32 :=
  f7 ++ (rs2 ++ (rs1 ++ (f3 ++ (rd ++ op))))

def encI (imm12 : BitVec 12) (rs1 : BitVec 5) (f3 : BitVec 3) (rd : BitVec 5) (op : BitVec 7) :
    BitVec 32 :=
  imm12 ++ (rs1 ++ (f3 ++ (rd ++ op)))

def encS (imm12 : BitVec 12) (rs2 rs1 : BitVec 5) (f3 : BitVec 3) (op : BitVec 7) : BitVec 32 :=
  imm12.extractLsb' 5 7 ++ (rs2 ++ (rs1 ++ (f3 ++ (imm12.extractLsb' 0 5 ++ op))))

def encB (imm13 : BitVec 13) (rs2 rs1 : BitVec 5) (f3 : BitVec 3) : BitVec 32 :=
  imm13.extractLsb' 12 1 ++ (imm13.extractLsb' 5 6 ++ (rs2 ++ (rs1 ++ (f3 ++
    (imm13.extractLsb' 1 4 ++ (imm13.extractLsb' 11 1 ++ opBranch))))))

def encU (imm20 : BitVec 20) (rd : BitVec 5) (op : BitVec 7) : BitVec 32 :=
  imm20 ++ (rd ++ op)

def encJ (imm21 : BitVec 21) (rd : BitVec 5) : BitVec 32 :=
  imm21.extractLsb' 20 1 ++ (imm21.extractLsb' 1 10 ++ (imm21.extractLsb' 11 1 ++
    (imm21.extractLsb' 12 8 ++ (rd ++ opJal))))

/-! ## Canonical Bit-Field and Immediate Extractors -/

def rvOpcode (word : BitVec 32) : BitVec 7 := word.extractLsb' 0 7
def rvRd     (word : BitVec 32) : BitVec 5 := word.extractLsb' 7 5
def rvFunct3 (word : BitVec 32) : BitVec 3 := word.extractLsb' 12 3
def rvRs1    (word : BitVec 32) : BitVec 5 := word.extractLsb' 15 5
def rvRs2    (word : BitVec 32) : BitVec 5 := word.extractLsb' 20 5
def rvFunct7 (word : BitVec 32) : BitVec 7 := word.extractLsb' 25 7

/-- Sign-extended 12-bit I-type immediate (`word[31:20]`). -/
def rvImmI (word : BitVec 32) : Int64 :=
  Int64.ofBitVec ((word.extractLsb' 20 12).signExtend 64)

/-- Sign-extended 12-bit S-type immediate (`word[31:25] ++ word[11:7]`). -/
def rvImmS (word : BitVec 32) : Int64 :=
  let imm12 : BitVec 12 := word.extractLsb' 25 7 ++ word.extractLsb' 7 5
  Int64.ofBitVec (imm12.signExtend 64)

/-- Sign-extended 13-bit even B-type branch offset (`word[31|7|30:25|11:8] ++ 0`). -/
def rvImmB (word : BitVec 32) : Int64 :=
  let imm13 : BitVec 13 :=
    word.extractLsb' 31 1 ++ (word.extractLsb' 7 1 ++ (word.extractLsb' 25 6 ++
      (word.extractLsb' 8 4 ++ 0#1)))
  Int64.ofBitVec (imm13.signExtend 64)

/-- Unshifted 20-bit U-type upper immediate (`word[31:12]`), matching `Operation.LUI`/`AUIPC`
semantics which shift left by 12. -/
def rvImmU (word : BitVec 32) : Int64 :=
  Int64.ofNat (word.extractLsb' 12 20).toNat

/-- Sign-extended 21-bit even J-type jump offset (`word[31|19:12|20|30:21] ++ 0`). -/
def rvImmJ (word : BitVec 32) : Int64 :=
  let imm21 : BitVec 21 :=
    word.extractLsb' 31 1 ++ (word.extractLsb' 12 8 ++ (word.extractLsb' 20 1 ++
      (word.extractLsb' 21 10 ++ 0#1)))
  Int64.ofBitVec (imm21.signExtend 64)

/-! ## 32-Bit Instruction Decoder -/

def decodeBranch (word : BitVec 32) : Option Instr :=
  let rs1 := Reg.ofBitVec5 (rvRs1 word)
  let rs2 := Reg.ofBitVec5 (rvRs2 word)
  let tgt : ConstExpr := .int64 (rvImmB word)
  let f3  := rvFunct3 word
  if f3 == 0#3 then some ⟨.BEQ rs1 rs2 tgt⟩
  else if f3 == 1#3 then some ⟨.BNE rs1 rs2 tgt⟩
  else if f3 == 4#3 then some ⟨.BLT rs1 rs2 tgt⟩
  else if f3 == 5#3 then some ⟨.BGE rs1 rs2 tgt⟩
  else if f3 == 6#3 then some ⟨.BLTU rs1 rs2 tgt⟩
  else if f3 == 7#3 then some ⟨.BGEU rs1 rs2 tgt⟩
  else none

def decodeLoad (x : Xlen) (word : BitVec 32) : Option Instr :=
  let rd  := Reg.ofBitVec5 (rvRd word)
  let src : MemExpr := { base := Reg.ofBitVec5 (rvRs1 word), offset := .int64 (rvImmI word) }
  let f3  := rvFunct3 word
  if f3 == 0#3 then some ⟨.LB rd src⟩
  else if f3 == 1#3 then some ⟨.LH rd src⟩
  else if f3 == 2#3 then some ⟨.LW rd src⟩
  else if f3 == 3#3 then
    match x with
    | .RV64 => some ⟨.LD rd src⟩
    | .RV32 => none
  else if f3 == 4#3 then some ⟨.LBU rd src⟩
  else if f3 == 5#3 then some ⟨.LHU rd src⟩
  else if f3 == 6#3 then
    match x with
    | .RV64 => some ⟨.LWU rd src⟩
    | .RV32 => none
  else none

def decodeStore (x : Xlen) (word : BitVec 32) : Option Instr :=
  let rs2 := Reg.ofBitVec5 (rvRs2 word)
  let dst : MemExpr := { base := Reg.ofBitVec5 (rvRs1 word), offset := .int64 (rvImmS word) }
  let f3  := rvFunct3 word
  if f3 == 0#3 then some ⟨.SB rs2 dst⟩
  else if f3 == 1#3 then some ⟨.SH rs2 dst⟩
  else if f3 == 2#3 then some ⟨.SW rs2 dst⟩
  else if f3 == 3#3 then
    match x with
    | .RV64 => some ⟨.SD rs2 dst⟩
    | .RV32 => none
  else none

def decodeOpImm (x : Xlen) (word : BitVec 32) : Option Instr :=
  let rd  := Reg.ofBitVec5 (rvRd word)
  let rs1 := Reg.ofBitVec5 (rvRs1 word)
  let imm : ConstExpr := .int64 (rvImmI word)
  let f3  := rvFunct3 word
  let f7  := rvFunct7 word
  if f3 == 0#3 then some ⟨.ADDI rd rs1 imm⟩
  else if f3 == 2#3 then some ⟨.SLTI rd rs1 imm⟩
  else if f3 == 3#3 then some ⟨.SLTIU rd rs1 imm⟩
  else if f3 == 4#3 then some ⟨.XORI rd rs1 imm⟩
  else if f3 == 6#3 then some ⟨.ORI rd rs1 imm⟩
  else if f3 == 7#3 then some ⟨.ANDI rd rs1 imm⟩
  else if f3 == 1#3 then
    match x with
    | .RV32 =>
      if f7 == 0#7 then some ⟨.SLLI rd rs1 (word.extractLsb' 20 5).toNat⟩ else none
    | .RV64 =>
      if word.extractLsb' 26 6 == 0#6 then some ⟨.SLLI rd rs1 (word.extractLsb' 20 6).toNat⟩
      else none
  else if f3 == 5#3 then
    match x with
    | .RV32 =>
      if f7 == 0#7 then some ⟨.SRLI rd rs1 (word.extractLsb' 20 5).toNat⟩
      else if f7 == 0b0100000#7 then some ⟨.SRAI rd rs1 (word.extractLsb' 20 5).toNat⟩
      else none
    | .RV64 =>
      let f6 := word.extractLsb' 26 6
      let sh := (word.extractLsb' 20 6).toNat
      if f6 == 0#6 then some ⟨.SRLI rd rs1 sh⟩
      else if f6 == 0b010000#6 then some ⟨.SRAI rd rs1 sh⟩
      else none
  else none

def decodeOpImm32 (x : Xlen) (word : BitVec 32) : Option Instr :=
  match x with
  | .RV32 => none
  | .RV64 =>
    let rd  := Reg.ofBitVec5 (rvRd word)
    let rs1 := Reg.ofBitVec5 (rvRs1 word)
    let f3  := rvFunct3 word
    let f7  := rvFunct7 word
    if f3 == 0#3 then some ⟨.ADDIW rd rs1 (.int64 (rvImmI word))⟩
    else if f3 == 1#3 then
      if f7 == 0#7 then some ⟨.SLLIW rd rs1 (word.extractLsb' 20 5).toNat⟩ else none
    else if f3 == 5#3 then
      let sh := (word.extractLsb' 20 5).toNat
      if f7 == 0#7 then some ⟨.SRLIW rd rs1 sh⟩
      else if f7 == 0b0100000#7 then some ⟨.SRAIW rd rs1 sh⟩
      else none
    else none

def decodeOpReg (word : BitVec 32) : Option Instr :=
  let rd  := Reg.ofBitVec5 (rvRd word)
  let rs1 := Reg.ofBitVec5 (rvRs1 word)
  let rs2 := Reg.ofBitVec5 (rvRs2 word)
  let f3  := rvFunct3 word
  let f7  := rvFunct7 word
  if f7 == 0#7 then
    if f3 == 0#3 then some ⟨.ADD rd rs1 rs2⟩
    else if f3 == 1#3 then some ⟨.SLL rd rs1 rs2⟩
    else if f3 == 2#3 then some ⟨.SLT rd rs1 rs2⟩
    else if f3 == 3#3 then some ⟨.SLTU rd rs1 rs2⟩
    else if f3 == 4#3 then some ⟨.XOR rd rs1 rs2⟩
    else if f3 == 5#3 then some ⟨.SRL rd rs1 rs2⟩
    else if f3 == 6#3 then some ⟨.OR rd rs1 rs2⟩
    else some ⟨.AND rd rs1 rs2⟩
  else if f7 == 0b0100000#7 then
    if f3 == 0#3 then some ⟨.SUB rd rs1 rs2⟩
    else if f3 == 5#3 then some ⟨.SRA rd rs1 rs2⟩
    else none
  else if f7 == 1#7 then
    if f3 == 0#3 then some ⟨.MUL rd rs1 rs2⟩
    else if f3 == 1#3 then some ⟨.MULH rd rs1 rs2⟩
    else if f3 == 2#3 then some ⟨.MULHSU rd rs1 rs2⟩
    else if f3 == 3#3 then some ⟨.MULHU rd rs1 rs2⟩
    else if f3 == 4#3 then some ⟨.DIV rd rs1 rs2⟩
    else if f3 == 5#3 then some ⟨.DIVU rd rs1 rs2⟩
    else if f3 == 6#3 then some ⟨.REM rd rs1 rs2⟩
    else some ⟨.REMU rd rs1 rs2⟩
  else none

def decodeOpReg32 (x : Xlen) (word : BitVec 32) : Option Instr :=
  match x with
  | .RV32 => none
  | .RV64 =>
    let rd  := Reg.ofBitVec5 (rvRd word)
    let rs1 := Reg.ofBitVec5 (rvRs1 word)
    let rs2 := Reg.ofBitVec5 (rvRs2 word)
    let f3  := rvFunct3 word
    let f7  := rvFunct7 word
    if f7 == 0#7 then
      if f3 == 0#3 then some ⟨.ADDW rd rs1 rs2⟩
      else if f3 == 1#3 then some ⟨.SLLW rd rs1 rs2⟩
      else if f3 == 5#3 then some ⟨.SRLW rd rs1 rs2⟩
      else none
    else if f7 == 0b0100000#7 then
      if f3 == 0#3 then some ⟨.SUBW rd rs1 rs2⟩
      else if f3 == 5#3 then some ⟨.SRAW rd rs1 rs2⟩
      else none
    else if f7 == 1#7 then
      if f3 == 0#3 then some ⟨.MULW rd rs1 rs2⟩
      else if f3 == 4#3 then some ⟨.DIVW rd rs1 rs2⟩
      else if f3 == 5#3 then some ⟨.DIVUW rd rs1 rs2⟩
      else if f3 == 6#3 then some ⟨.REMW rd rs1 rs2⟩
      else if f3 == 7#3 then some ⟨.REMUW rd rs1 rs2⟩
      else none
    else none

def decodeMiscMem (word : BitVec 32) : Option Instr :=
  let f3 := rvFunct3 word
  if f3 == 0#3 then
    some ⟨.FENCE (word.extractLsb' 24 4) (word.extractLsb' 20 4)⟩
  else if f3 == 1#3 then
    some ⟨.FENCE_I⟩
  else if word == 0x0000500f#32 then
    some ⟨.CFLUSH_D_L1⟩
  else none

def decodeAmo (word : BitVec 32) : Option Instr :=
  let f3 := rvFunct3 word
  if f3 == 2#3 then
    let f5 := word.extractLsb' 27 5
    let rd := Reg.ofBitVec5 (rvRd word)
    let rs1 := Reg.ofBitVec5 (rvRs1 word)
    let rs2 := Reg.ofBitVec5 (rvRs2 word)
    if f5 == 0b00010#5 then
      if rvRs2 word == 0#5 then some ⟨.LR_W rd rs1⟩ else none
    else if f5 == 0b00011#5 then some ⟨.SC_W rd rs1 rs2⟩
    else if f5 == 0b00001#5 then some ⟨.AMO_W .swap rd rs1 rs2⟩
    else if f5 == 0b00000#5 then some ⟨.AMO_W .add rd rs1 rs2⟩
    else if f5 == 0b00100#5 then some ⟨.AMO_W .xor rd rs1 rs2⟩
    else if f5 == 0b01100#5 then some ⟨.AMO_W .and rd rs1 rs2⟩
    else if f5 == 0b01000#5 then some ⟨.AMO_W .or rd rs1 rs2⟩
    else if f5 == 0b10000#5 then some ⟨.AMO_W .min rd rs1 rs2⟩
    else if f5 == 0b10100#5 then some ⟨.AMO_W .max rd rs1 rs2⟩
    else if f5 == 0b11000#5 then some ⟨.AMO_W .minu rd rs1 rs2⟩
    else if f5 == 0b11100#5 then some ⟨.AMO_W .maxu rd rs1 rs2⟩
    else none
  else none

def decodeSystem (word : BitVec 32) : Option Instr :=
  let f3 := rvFunct3 word
  if f3 == 0#3 then
    if word == 0x00000073#32 then some ⟨.ECALL⟩
    else if word == 0x00100073#32 then some ⟨.EBREAK⟩
    else if word == 0x30200073#32 then some ⟨.MRET⟩
    else if word == 0x10500073#32 then some ⟨.WFI⟩
    else none
  else
    let rd := Reg.ofBitVec5 (rvRd word)
    let rs1Bits := rvRs1 word
    let rs1 := Reg.ofBitVec5 rs1Bits
    let csr := word.extractLsb' 20 12
    if f3 == 1#3 then some ⟨.CSRRW rd rs1 csr⟩
    else if f3 == 2#3 then some ⟨.CSRRS rd rs1 csr⟩
    else if f3 == 3#3 then some ⟨.CSRRC rd rs1 csr⟩
    else if f3 == 5#3 then some ⟨.CSRRWI rd rs1Bits.toNat csr⟩
    else if f3 == 6#3 then some ⟨.CSRRSI rd rs1Bits.toNat csr⟩
    else if f3 == 7#3 then some ⟨.CSRRCI rd rs1Bits.toNat csr⟩
    else none

/-- Decode a 32-bit RISC-V instruction word under integer width `x`.
Returns `none` on any reserved, illegal, or non-canonical encoding. -/
def decode32 (x : Xlen) (word : BitVec 32) : Option Instr :=
  let op := rvOpcode word
  if op == opLui then
    some ⟨.LUI (Reg.ofBitVec5 (rvRd word)) (.int64 (rvImmU word))⟩
  else if op == opAuipc then
    some ⟨.AUIPC (Reg.ofBitVec5 (rvRd word)) (.int64 (rvImmU word))⟩
  else if op == opJal then
    some ⟨.JAL (Reg.ofBitVec5 (rvRd word)) (.int64 (rvImmJ word))⟩
  else if op == opJalr then
    if rvFunct3 word == 0#3 then
      some ⟨.JALR (Reg.ofBitVec5 (rvRd word)) (Reg.ofBitVec5 (rvRs1 word)) (.int64 (rvImmI word))⟩
    else none
  else if op == opBranch then decodeBranch word
  else if op == opLoad then decodeLoad x word
  else if op == opStore then decodeStore x word
  else if op == opImm then decodeOpImm x word
  else if op == opImm32 then decodeOpImm32 x word
  else if op == opReg then decodeOpReg word
  else if op == opReg32 then decodeOpReg32 x word
  else if op == opMiscMem then decodeMiscMem word
  else if op == opAmo then decodeAmo word
  else if op == opSystem then decodeSystem word
  else none

/-! ## Zbb 32-Bit Instruction Decoder (RISC-V Bitmanip Spec v1.0) -/

/-- Decode a 32-bit `Zbb` bit-manipulation instruction under integer width `x`.
Disjoint from all encodings accepted by `decode32 x`. -/
def decode32Zbb (x : Xlen) (word : BitVec 32) : Option Instr :=
  let op  := rvOpcode word
  let rd  := Reg.ofBitVec5 (rvRd word)
  let rs1 := Reg.ofBitVec5 (rvRs1 word)
  let rs2 := Reg.ofBitVec5 (rvRs2 word)
  let f3  := rvFunct3 word
  let f7  := rvFunct7 word
  let imm12 := word.extractLsb' 20 12
  if op == opReg then
    if f7 == 0b0100000#7 then
      if f3 == 4#3 then some ⟨.XNOR rd rs1 rs2⟩
      else if f3 == 6#3 then some ⟨.ORN rd rs1 rs2⟩
      else if f3 == 7#3 then some ⟨.ANDN rd rs1 rs2⟩
      else none
    else if f7 == 0b0000101#7 then
      if f3 == 4#3 then some ⟨.MIN rd rs1 rs2⟩
      else if f3 == 5#3 then some ⟨.MINU rd rs1 rs2⟩
      else if f3 == 6#3 then some ⟨.MAX rd rs1 rs2⟩
      else if f3 == 7#3 then some ⟨.MAXU rd rs1 rs2⟩
      else none
    else if f7 == 0b0110000#7 then
      if f3 == 1#3 then some ⟨.ROL rd rs1 rs2⟩
      else if f3 == 5#3 then some ⟨.ROR rd rs1 rs2⟩
      else none
    else if f7 == 0b0000100#7 && f3 == 4#3 && rvRs2 word == 0#5 then
      match x with
      | .RV32 => some ⟨.ZEXT_H rd rs1⟩
      | .RV64 => none
    else none
  else if op == opReg32 then
    match x with
    | .RV32 => none
    | .RV64 =>
      if f7 == 0b0000100#7 && f3 == 4#3 && rvRs2 word == 0#5 then
        some ⟨.ZEXT_H rd rs1⟩
      else none
  else if op == opImm then
    if f3 == 1#3 then
      if imm12 == 0x600#12 then some ⟨.CLZ rd rs1⟩
      else if imm12 == 0x601#12 then some ⟨.CTZ rd rs1⟩
      else if imm12 == 0x602#12 then some ⟨.CPOP rd rs1⟩
      else if imm12 == 0x604#12 then some ⟨.SEXT_B rd rs1⟩
      else if imm12 == 0x605#12 then some ⟨.SEXT_H rd rs1⟩
      else none
    else if f3 == 5#3 then
      if imm12 == 0x287#12 then some ⟨.ORC_B rd rs1⟩
      else match x with
      | .RV32 =>
        if imm12 == 0x698#12 then some ⟨.REV8 rd rs1⟩
        else if f7 == 0b0110000#7 then some ⟨.RORI rd rs1 (word.extractLsb' 20 5).toNat⟩
        else none
      | .RV64 =>
        if imm12 == 0x6B8#12 then some ⟨.REV8 rd rs1⟩
        else if word.extractLsb' 26 6 == 0b011000#6 then
          some ⟨.RORI rd rs1 (word.extractLsb' 20 6).toNat⟩
        else none
    else none
  else none

/-- Decode ratified `Zba` 32-bit instructions (`SH1ADD`, `SH2ADD`, `SH3ADD`). -/
def decode32Zba (word : BitVec 32) : Option Instr :=
  let op  := rvOpcode word
  let rd  := Reg.ofBitVec5 (rvRd word)
  let rs1 := Reg.ofBitVec5 (rvRs1 word)
  let rs2 := Reg.ofBitVec5 (rvRs2 word)
  let f3  := rvFunct3 word
  let f7  := rvFunct7 word
  if op == opReg && f7 == 0b0010000#7 then
    if f3 == 2#3 then some ⟨.SH1ADD rd rs1 rs2⟩
    else if f3 == 4#3 then some ⟨.SH2ADD rd rs1 rs2⟩
    else if f3 == 6#3 then some ⟨.SH3ADD rd rs1 rs2⟩
    else none
  else none

/-- Decode ratified `Zbs` 32-bit instructions (`BCLR`/`BEXT`/`BINV`/`BSET` and `I` forms). -/
def decode32Zbs (x : Xlen) (word : BitVec 32) : Option Instr :=
  let op  := rvOpcode word
  let rd  := Reg.ofBitVec5 (rvRd word)
  let rs1 := Reg.ofBitVec5 (rvRs1 word)
  let rs2 := Reg.ofBitVec5 (rvRs2 word)
  let f3  := rvFunct3 word
  let f7  := rvFunct7 word
  if op == opReg then
    if f3 == 1#3 then
      if f7 == 0b0010100#7 then some ⟨.BSET rd rs1 rs2⟩
      else if f7 == 0b0100100#7 then some ⟨.BCLR rd rs1 rs2⟩
      else if f7 == 0b0110100#7 then some ⟨.BINV rd rs1 rs2⟩
      else none
    else if f3 == 5#3 && f7 == 0b0100100#7 then
      some ⟨.BEXT rd rs1 rs2⟩
    else none
  else if op == opImm then
    match x with
    | .RV32 =>
      let sh := (word.extractLsb' 20 5).toNat
      if f3 == 1#3 then
        if f7 == 0b0010100#7 then some ⟨.BSETI rd rs1 sh⟩
        else if f7 == 0b0100100#7 then some ⟨.BCLRI rd rs1 sh⟩
        else if f7 == 0b0110100#7 then some ⟨.BINVI rd rs1 sh⟩
        else none
      else if f3 == 5#3 && f7 == 0b0100100#7 then
        some ⟨.BEXTI rd rs1 sh⟩
      else none
    | .RV64 =>
      let sh := (word.extractLsb' 20 6).toNat
      let f6 := word.extractLsb' 26 6
      if f3 == 1#3 then
        if f6 == 0b001010#6 then some ⟨.BSETI rd rs1 sh⟩
        else if f6 == 0b010010#6 then some ⟨.BCLRI rd rs1 sh⟩
        else if f6 == 0b011010#6 then some ⟨.BINVI rd rs1 sh⟩
        else none
      else if f3 == 5#3 && f6 == 0b010010#6 then
        some ⟨.BEXTI rd rs1 sh⟩
      else none
  else none

/-- Decode ratified `Zbkb` 32-bit completion instructions (`BREV8`, `ZIP`, `UNZIP`, `PACK`, `PACKH`).
Note: `f7=0x04, f3=4, rs2=0` canonically decodes to `ZEXT_H` (exact RISC-V `pack rd, rs1, x0`
alias) so `decode32With` is strictly monotonic across `hasZbb` and `hasZbkb`. -/
def decode32Zbkb (x : Xlen) (word : BitVec 32) : Option Instr :=
  let op    := rvOpcode word
  let rd    := Reg.ofBitVec5 (rvRd word)
  let rs1   := Reg.ofBitVec5 (rvRs1 word)
  let rs2   := Reg.ofBitVec5 (rvRs2 word)
  let f3    := rvFunct3 word
  let f7    := rvFunct7 word
  let imm12 := word.extractLsb' 20 12
  if op == opReg && f7 == 0b0000100#7 then
    if f3 == 4#3 then
      match x with
      | .RV32 => if rvRs2 word == 0#5 then some ⟨.ZEXT_H rd rs1⟩ else some ⟨.PACK rd rs1 rs2⟩
      | .RV64 => some ⟨.PACK rd rs1 rs2⟩
    else if f3 == 7#3 then some ⟨.PACKH rd rs1 rs2⟩
    else none
  else if op == opImm then
    if f3 == 5#3 && imm12 == 0x687#12 then some ⟨.BREV8 rd rs1⟩
    else match x with
    | .RV32 =>
      if f3 == 1#3 && imm12 == 0x08F#12 then some ⟨.ZIP rd rs1⟩
      else if f3 == 5#3 && imm12 == 0x08F#12 then some ⟨.UNZIP rd rs1⟩
      else none
    | .RV64 => none
  else none

/-- Decode ratified `Zbkc` 32-bit carryless multiply instructions (`CLMUL`, `CLMULH`). -/
def decode32Zbkc (word : BitVec 32) : Option Instr :=
  let op  := rvOpcode word
  let rd  := Reg.ofBitVec5 (rvRd word)
  let rs1 := Reg.ofBitVec5 (rvRs1 word)
  let rs2 := Reg.ofBitVec5 (rvRs2 word)
  let f3  := rvFunct3 word
  let f7  := rvFunct7 word
  if op == opReg && f7 == 0b0000101#7 then
    if f3 == 1#3 then some ⟨.CLMUL rd rs1 rs2⟩
    else if f3 == 3#3 then some ⟨.CLMULH rd rs1 rs2⟩
    else none
  else none

/-- Decode ratified `Zicond` 32-bit conditional zero instructions (`CZERO.EQZ`, `CZERO.NEZ`). -/
def decode32Zicond (word : BitVec 32) : Option Instr :=
  let op  := rvOpcode word
  let rd  := Reg.ofBitVec5 (rvRd word)
  let rs1 := Reg.ofBitVec5 (rvRs1 word)
  let rs2 := Reg.ofBitVec5 (rvRs2 word)
  let f3  := rvFunct3 word
  let f7  := rvFunct7 word
  if op == opReg && f7 == 0b0000111#7 then
    if f3 == 5#3 then some ⟨.CZERO_EQZ rd rs1 rs2⟩
    else if f3 == 7#3 then some ⟨.CZERO_NEZ rd rs1 rs2⟩
    else none
  else none

/-- Configuration-aware 32-bit RISC-V decoder.
When all extension flags (`hasZbb`/`hasZba`/`hasZbs`/`hasZbkb`/`hasZbkc`/`hasZicond`) are `false`,
equals `decode32 cfg.xlen word` identically. -/
def decode32With (cfg : Config) (word : BitVec 32) : Option Instr :=
  (decode32 cfg.xlen word) <|>
  (if cfg.hasZbb then decode32Zbb cfg.xlen word else none) <|>
  (if cfg.hasZba then decode32Zba word else none) <|>
  (if cfg.hasZbs then decode32Zbs cfg.xlen word else none) <|>
  (if cfg.hasZbkb then decode32Zbkb cfg.xlen word else none) <|>
  (if cfg.hasZbkc then decode32Zbkc word else none) <|>
  (if cfg.hasZicond then decode32Zicond word else none)

theorem decode32With_of_decode32 (cfg : Config) (word : BitVec 32) (ins : Instr)
    (h : decode32 cfg.xlen word = some ins) : decode32With cfg word = some ins := by
  unfold decode32With
  rw [h]
  rfl

theorem decode32With_eq_decode32_of_false {cfg : Config} (h : cfg.hasExt32 = false)
    (word : BitVec 32) : decode32With cfg word = decode32 cfg.xlen word := by
  rcases cfg with ⟨x, m, c, zbb, zba, zbs, zbkb, zbkc, zic⟩
  simp only [Config.hasExt32, Bool.or_eq_false_iff] at h
  rcases h with ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩
  subst h1; subst h2; subst h3; subst h4; subst h5; subst h6
  unfold decode32With
  cases decode32 x word <;> rfl

/-! ## RV32C 16-Bit Compressed Instruction Expansion (RISC-V Unprivileged Spec Ch. 16) -/

/-- Legality predicate for 16-bit RV32C compressed instructions (all 27 RV32C integer forms). -/
def rvcLegal (c : BitVec 16) : Bool :=
  let op    := c.extractLsb' 0 2
  let f3    := c.extractLsb' 13 3
  let b12   := c.getLsbD 12
  let rdNz  := c.extractLsb' 7 5 != 0#5
  let rs2Nz := c.extractLsb' 2 5 != 0#5
  if op == 0#2 then
    if f3 == 0#3 then c.extractLsb' 5 8 != 0#8        -- C.ADDI4SPN (nzuimm != 0)
    else f3 == 2#3 || f3 == 6#3                       -- C.LW, C.SW
  else if op == 1#2 then
    if f3 == 3#3 then c.extractLsb' 12 1 ++ c.extractLsb' 2 5 != 0#6 -- C.ADDI16SP / C.LUI (rd=x0, nzimm≠0 is a legal HINT)
    else if f3 == 4#3 then (c.extractLsb' 10 2 == 2#2) || !b12 -- C.SRLI/SRAI/ANDI/CA-ALU
    else true                                         -- C.NOP/ADDI, C.JAL, C.LI, C.J, C.BEQZ, C.BNEZ
  else if op == 2#2 then
    if f3 == 0#3 then !b12                            -- C.SLLI (shamt[5] = 0)
    else if f3 == 2#3 then rdNz                       -- C.LWSP (rd != x0)
    else if f3 == 4#3 then b12 || rs2Nz || rdNz       -- C.JR/MV/EBREAK/JALR/ADD
    else f3 == 6#3                                    -- C.SWSP
  else false

/-- Expand a legal 16-bit compressed halfword into its canonical 32-bit RISC-V instruction.
Currently supports RV32C (`.RV32`); returns `none` on illegal RV32C words and on `.RV64`
(reserved for future RV64C expansion). -/
def expandRvc (x : Xlen) (c : BitVec 16) : Option (BitVec 32) :=
  match x with
  | .RV64 => none
  | .RV32 =>
    if !rvcLegal c then none
    else
      let op    := c.extractLsb' 0 2
      let f3    := c.extractLsb' 13 3
      let b12   := c.extractLsb' 12 1
      let rd    := c.extractLsb' 7 5
      let rs2   := c.extractLsb' 2 5
      let rs1p  := 1#2 ++ c.extractLsb' 7 3
      let rs2p  := 1#2 ++ c.extractLsb' 2 3
      let ciImm     := BitVec.signExtend 12 (b12 ++ rs2)
      let lwImm     := 0#5 ++ (c.extractLsb' 5 1 ++ (c.extractLsb' 10 3 ++ (c.extractLsb' 6 1 ++ 0#2)))
      let jImm21    := BitVec.signExtend 21
        (b12 ++ (c.extractLsb' 8 1 ++ (c.extractLsb' 9 2 ++ (c.extractLsb' 6 1 ++ (c.extractLsb' 7 1 ++
         (c.extractLsb' 2 1 ++ (c.extractLsb' 11 1 ++ (c.extractLsb' 3 3 ++ 0#1))))))))
      let addi4Imm  :=
        0#2 ++ (c.extractLsb' 7 4 ++ (c.extractLsb' 11 2 ++ (c.extractLsb' 5 1 ++ (c.extractLsb' 6 1 ++
          0#2))))
      let addi16Imm := BitVec.signExtend 8
        (b12 ++ (c.extractLsb' 3 2 ++ (c.extractLsb' 5 1 ++ (c.extractLsb' 2 1 ++
          c.extractLsb' 6 1)))) ++ 0#4
      let lwspImm   := 0#4 ++ (c.extractLsb' 2 2 ++ (b12 ++ (c.extractLsb' 4 3 ++ 0#2)))
      let swspImm   := 0#4 ++ (c.extractLsb' 7 2 ++ (c.extractLsb' 9 4 ++ 0#2))
      let bImm13    := BitVec.signExtend 13
        (b12 ++ (c.extractLsb' 5 2 ++ (c.extractLsb' 2 1 ++ (c.extractLsb' 10 2 ++
          (c.extractLsb' 3 2 ++ 0#1)))))
      let word :=
        if op == 0#2 then
          if f3 == 0#3 then encI addi4Imm 2#5 0#3 rs2p opImm          -- C.ADDI4SPN
          else if f3 == 2#3 then encI lwImm rs1p 2#3 rs2p opLoad      -- C.LW
          else encS lwImm rs2p rs1p 2#3 opStore                       -- C.SW
        else if op == 1#2 then
          if f3 == 0#3 then encI ciImm rd 0#3 rd opImm                -- C.NOP / C.ADDI
          else if f3 == 1#3 then encJ jImm21 1#5                      -- C.JAL
          else if f3 == 2#3 then encI ciImm 0#5 0#3 rd opImm          -- C.LI
          else if f3 == 3#3 then
            if rd == 2#5 then encI addi16Imm 2#5 0#3 2#5 opImm        -- C.ADDI16SP
            else encU (BitVec.signExtend 20 (b12 ++ rs2)) rd opLui    -- C.LUI
          else if f3 == 4#3 then
            let sub := c.extractLsb' 10 2
            if sub == 0#2 then encI (0#7 ++ rs2) rs1p 5#3 rs1p opImm            -- C.SRLI
            else if sub == 1#2 then encI (0b0100000#7 ++ rs2) rs1p 5#3 rs1p opImm -- C.SRAI
            else if sub == 2#2 then encI ciImm rs1p 7#3 rs1p opImm              -- C.ANDI
            else
              let c6_5 := c.extractLsb' 5 2
              let caF7 : BitVec 7 := if c6_5 == 0#2 then 0b0100000#7 else 0#7
              let caF3 : BitVec 3 :=
                if c6_5 == 0#2 then 0#3 else if c6_5 == 1#2 then 4#3 else if c6_5 == 2#2 then 6#3 else 7#3
              encR caF7 rs2p rs1p caF3 rs1p opReg                                -- C.SUB/XOR/OR/AND
          else if f3 == 5#3 then encJ jImm21 0#5                      -- C.J
          else encB bImm13 0#5 rs1p (BitVec.zeroExtend 3 (f3.extractLsb' 0 1))  -- C.BEQZ / C.BNEZ
        else if op == 2#2 then
          if f3 == 0#3 then encI (0#7 ++ rs2) rd 1#3 rd opImm         -- C.SLLI
          else if f3 == 2#3 then encI lwspImm 2#5 2#3 rd opLoad       -- C.LWSP
          else if f3 == 4#3 then
            if rs2 == 0#5 then
              if b12 != 0#1 then
                if rd != 0#5 then encI 0#12 rd 0#3 1#5 opJalr         -- C.JALR
                else 0x00100073#32                                    -- C.EBREAK
              else encI 0#12 rd 0#3 0#5 opJalr                        -- C.JR
            else encR 0#7 rs2 (if b12 != 0#1 then rd else 0#5) 0#3 rd opReg -- C.MV / C.ADD
          else encS swspImm rs2 2#5 2#3 opStore                       -- C.SWSP
        else 0#32
      some word

/-- Decode a 16-bit compressed RISC-V instruction by expanding via `expandRvc` and decoding with
`decode32`. -/
def decode16 (x : Xlen) (c : BitVec 16) : Option Instr :=
  (expandRvc x c).bind (decode32 x)

end Kraken.RISCV
