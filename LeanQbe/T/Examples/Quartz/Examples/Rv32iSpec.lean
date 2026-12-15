module

/-!
# RV32I Pure Architectural ISA Specification (`Init`-Only)

Pure Lean 4 specification of the RISC-V RV32I base integer subset (arithmetic/logic ALU,
6 branch comparators, instruction decoder/encoder, and `(pc, regs[32])` architectural state
with `x0 == 0` invariant). Depends only on Lean's `Init` library so downstream Quartz
implementations and netlist checks reference an audit-clean golden spec.
-/

set_option autoImplicit false

@[expose] public section

namespace LeanQbe.T.Examples.Quartz.Examples.Rv32iSpec

/-- RV32I ALU operation selector covering all 10 base register/immediate operations. -/
inductive AluOp where
  | add | sub | sll | slt | sltu | xor | srl | sra | or | and

/-- Canonical 4-bit `{funct7[5], funct3}` hardware encoding of an `AluOp`. -/
def AluOp.toBv (op : AluOp) : BitVec 4 :=
  AluOp.casesOn op 0x0#4 0x8#4 0x1#4 0x2#4 0x3#4 0x4#4 0x5#4 0xD#4 0x6#4 0x7#4

/-- Decode a 4-bit `{funct7[5], funct3}` encoding to an `AluOp`. -/
def AluOp.ofBv (code : BitVec 4) : AluOp :=
  if code == 0x8#4 then .sub
  else if code == 0x1#4 then .sll
  else if code == 0x2#4 then .slt
  else if code == 0x3#4 then .sltu
  else if code == 0x4#4 then .xor
  else if code == 0x5#4 then .srl
  else if code == 0xD#4 then .sra
  else if code == 0x6#4 then .or
  else if code == 0x7#4 then .and
  else .add

/-- RV32I pure 32-bit ALU evaluation semantics. Shift amounts mask to `b[4:0]`. -/
def AluOp.eval (op : AluOp) (a b : BitVec 32) : BitVec 32 :=
  let shamt := (b &&& 31#32).toNat
  AluOp.casesOn op (a + b) (a - b) (a <<< shamt) (if a.slt b then 1#32 else 0#32)
    (if a.ult b then 1#32 else 0#32) (a ^^^ b) (a >>> shamt) (a.sshiftRight shamt)
    (a ||| b) (a &&& b)

/-- RV32I branch comparison selector covering all 6 conditional branches. -/
inductive BranchOp where
  | beq | bne | blt | bge | bltu | bgeu

/-- Canonical 3-bit `funct3` encoding of a `BranchOp`. -/
def BranchOp.toBv (op : BranchOp) : BitVec 3 :=
  BranchOp.casesOn op 0#3 1#3 4#3 5#3 6#3 7#3

/-- Decode a 3-bit `funct3` encoding to a `BranchOp`. -/
def BranchOp.ofBv (f3 : BitVec 3) : BranchOp :=
  if f3 == 1#3 then .bne
  else if f3 == 4#3 then .blt
  else if f3 == 5#3 then .bge
  else if f3 == 6#3 then .bltu
  else if f3 == 7#3 then .bgeu
  else .beq

/-- RV32I branch comparison evaluation semantics. -/
def BranchOp.eval (op : BranchOp) (a b : BitVec 32) : Bool :=
  BranchOp.casesOn op (a == b) (a != b) (a.slt b) (b.sle a) (a.ult b) (b.ule a)

/-- Base RV32I major opcodes (`instr[6:0]`). -/
def opcOp : BitVec 7 := 0x33#7
/-- Base RV32I immediate ALU major opcode (`instr[6:0]`). -/
def opcOpImm : BitVec 7 := 0x13#7
/-- Base RV32I conditional branch major opcode (`instr[6:0]`). -/
def opcBranch : BitVec 7 := 0x63#7
/-- Base RV32I `LUI` major opcode (`instr[6:0]`). -/
def opcLui : BitVec 7 := 0x37#7
/-- Base RV32I `AUIPC` major opcode (`instr[6:0]`). -/
def opcAuipc : BitVec 7 := 0x17#7
/-- Base RV32I `JAL` major opcode (`instr[6:0]`). -/
def opcJal : BitVec 7 := 0x6F#7
/-- Base RV32I `JALR` major opcode (`instr[6:0]`). -/
def opcJalr : BitVec 7 := 0x67#7
/-- Base RV32I `LOAD` major opcode (`instr[6:0]`). -/
def opcLoad : BitVec 7 := 0x03#7
/-- Base RV32I `STORE` major opcode (`instr[6:0]`). -/
def opcStore : BitVec 7 := 0x23#7
/-- Base RV32I `MISC-MEM` (`FENCE`) major opcode (`instr[6:0]`). -/
def opcMiscMem : BitVec 7 := 0x0F#7
/-- Base RV32I `SYSTEM` (`ECALL`/`EBREAK`) major opcode (`instr[6:0]`). -/
def opcSystem : BitVec 7 := 0x73#7

/-- Exact encoding of RV32I `ECALL`. -/
def instrEcall : BitVec 32 := 0x00000073#32
/-- Exact encoding of RV32I `EBREAK`. -/
def instrEbreak : BitVec 32 := 0x00100073#32

/-- RISC-V `mcause` exception code `0`: Instruction address misaligned. -/
def mcauseInstrAddrMisaligned : BitVec 4 := 0#4
/-- RISC-V `mcause` exception code `2`: Illegal instruction. -/
def mcauseIllegalInstr : BitVec 4 := 2#4
/-- RISC-V `mcause` exception code `3`: Breakpoint (`EBREAK`). -/
def mcauseBreakpoint : BitVec 4 := 3#4
/-- RISC-V `mcause` exception code `4`: Load address misaligned. -/
def mcauseLoadAddrMisaligned : BitVec 4 := 4#4
/-- RISC-V `mcause` exception code `6`: Store/AMO address misaligned. -/
def mcauseStoreAddrMisaligned : BitVec 4 := 6#4
/-- RISC-V `mcause` exception code `11`: Environment call from M-mode (`ECALL`). -/
def mcauseEcallM : BitVec 4 := 11#4

/-- Extract 7-bit opcode (`instr[6:0]`). -/
@[inline] def instrOpcode (instr : BitVec 32) : BitVec 7 := instr.extractLsb' 0 7
/-- Extract 5-bit destination register index (`instr[11:7]`). -/
@[inline] def instrRd (instr : BitVec 32) : BitVec 5 := instr.extractLsb' 7 5
/-- Extract 3-bit `funct3` field (`instr[14:12]`). -/
@[inline] def instrFunct3 (instr : BitVec 32) : BitVec 3 := instr.extractLsb' 12 3
/-- Extract 5-bit first source register index (`instr[19:15]`). -/
@[inline] def instrRs1 (instr : BitVec 32) : BitVec 5 := instr.extractLsb' 15 5
/-- Extract 5-bit second source register index (`instr[24:20]`). -/
@[inline] def instrRs2 (instr : BitVec 32) : BitVec 5 := instr.extractLsb' 20 5
/-- Extract 7-bit `funct7` field (`instr[31:25]`). -/
@[inline] def instrFunct7 (instr : BitVec 32) : BitVec 7 := instr.extractLsb' 25 7

/-- Extract sign-extended 32-bit I-type immediate (`signExtend instr[31:20]`). -/
def immI (instr : BitVec 32) : BitVec 32 := (instr.extractLsb' 20 12).signExtend 32

/-- Extract sign-extended 32-bit S-type store offset (`signExtend {instr[31:25], instr[11:7]}`). -/
def immS (instr : BitVec 32) : BitVec 32 :=
  ((instr.extractLsb' 25 7) ++ (instr.extractLsb' 7 5)).signExtend 32

/-- Extract sign-extended 32-bit B-type branch offset. -/
def immB (instr : BitVec 32) : BitVec 32 :=
  let b12 : BitVec 1 := instr.extractLsb' 31 1
  let b11 : BitVec 1 := instr.extractLsb' 7 1
  let b10_5 : BitVec 6 := instr.extractLsb' 25 6
  let b4_1 : BitVec 4 := instr.extractLsb' 8 4
  let packed : BitVec 13 := (((b12 ++ b11) ++ b10_5) ++ b4_1) ++ 0#1
  packed.signExtend 32

/-- Extract 32-bit U-type upper immediate (`{instr[31:12], 12'b0}`). -/
def immU (instr : BitVec 32) : BitVec 32 := instr.extractLsb' 12 20 ++ 0#12

/-- Extract sign-extended 32-bit J-type jump offset. -/
def immJ (instr : BitVec 32) : BitVec 32 :=
  let j20 : BitVec 1 := instr.extractLsb' 31 1
  let j19_12 : BitVec 8 := instr.extractLsb' 12 8
  let j11 : BitVec 1 := instr.extractLsb' 20 1
  let j10_1 : BitVec 10 := instr.extractLsb' 21 10
  let packed : BitVec 21 := (((j20 ++ j19_12) ++ j11) ++ j10_1) ++ 0#1
  packed.signExtend 32

/-- Decoded control and operand fields for a 32-bit RV32I instruction. -/
structure DecodedInstr where
  aluOp    : AluOp
  branchOp : BranchOp
  useImm   : Bool
  isBranch : Bool
  isLui    : Bool
  isAuipc  : Bool
  isJal    : Bool
  isJalr   : Bool
  regWe    : Bool
  rd       : BitVec 5
  rs1      : BitVec 5
  rs2      : BitVec 5
  imm      : BitVec 32

/-- Pure combinational RV32I instruction decoder matching hardware bit slicing. -/
def decodeInstr (instr : BitVec 32) : DecodedInstr :=
  let opc := instrOpcode instr
  let rd := instrRd instr
  let f3 := instrFunct3 instr
  let rs1 := instrRs1 instr
  let rs2 := instrRs2 instr
  let f7 := instrFunct7 instr
  let isOp := opc == opcOp
  let isOpImm := opc == opcOpImm
  let isBranch := opc == opcBranch
  let isLui := opc == opcLui
  let isAuipc := opc == opcAuipc
  let isJal := opc == opcJal
  let isJalr := opc == opcJalr
  let f7Bit5 := f7.extractLsb' 5 1 == 1#1
  let useAlt := ((isOp && f3 == 0#3) || ((isOp || isOpImm) && f3 == 5#3)) && f7Bit5
  let aluCode : BitVec 4 := BitVec.ofBool useAlt ++ f3
  let aluOp := if isOp || isOpImm then AluOp.ofBv aluCode else .add
  let branchOp := if isBranch then BranchOp.ofBv f3 else .beq
  let regWe := (isOp || isOpImm || isLui || isAuipc || isJal || isJalr) && (rd != 0#5)
  let imm :=
    if isLui || isAuipc then immU instr
    else if isJal then immJ instr
    else if isBranch then immB instr
    else immI instr
  { aluOp, branchOp, useImm := isOpImm, isBranch, isLui, isAuipc, isJal, isJalr, regWe,
    rd, rs1, rs2, imm }

/-- Encode an R-type RV32I instruction from `{funct7, rs2, rs1, funct3, rd, opcode}`. -/
def encodeR (funct7 : BitVec 7) (rs2 rs1 : BitVec 5) (funct3 : BitVec 3) (rd : BitVec 5)
    (opcode : BitVec 7 := opcOp) : BitVec 32 :=
  ((((funct7 ++ rs2) ++ rs1) ++ funct3) ++ rd) ++ opcode

/-- Encode an I-type RV32I instruction from `{imm[11:0], rs1, funct3, rd, opcode}`. -/
def encodeI (imm12 : BitVec 12) (rs1 : BitVec 5) (funct3 : BitVec 3) (rd : BitVec 5)
    (opcode : BitVec 7 := opcOpImm) : BitVec 32 :=
  (((imm12 ++ rs1) ++ funct3) ++ rd) ++ opcode

/-- Encode a B-type RV32I branch instruction from 13-bit signed byte offset `imm13`. -/
def encodeB (imm13 : BitVec 13) (rs2 rs1 : BitVec 5) (funct3 : BitVec 3)
    (opcode : BitVec 7 := opcBranch) : BitVec 32 :=
  let b12 : BitVec 1 := imm13.extractLsb' 12 1
  let b10_5 : BitVec 6 := imm13.extractLsb' 5 6
  let b4_1 : BitVec 4 := imm13.extractLsb' 1 4
  let b11 : BitVec 1 := imm13.extractLsb' 11 1
  ((((((b12 ++ b10_5) ++ rs2) ++ rs1) ++ funct3) ++ b4_1) ++ b11) ++ opcode

/-- Encode a U-type RV32I instruction (`LUI`/`AUIPC`) from 20-bit upper immediate. -/
def encodeU (imm20 : BitVec 20) (rd : BitVec 5) (opcode : BitVec 7 := opcLui) : BitVec 32 :=
  (imm20 ++ rd) ++ opcode

/-- Encode a J-type RV32I `JAL` instruction from 21-bit signed byte offset `imm21`. -/
def encodeJ (imm21 : BitVec 21) (rd : BitVec 5) (opcode : BitVec 7 := opcJal) : BitVec 32 :=
  let j20 : BitVec 1 := imm21.extractLsb' 20 1
  let j10_1 : BitVec 10 := imm21.extractLsb' 1 10
  let j11 : BitVec 1 := imm21.extractLsb' 11 1
  let j19_12 : BitVec 8 := imm21.extractLsb' 12 8
  ((((j20 ++ j10_1) ++ j11) ++ j19_12) ++ rd) ++ opcode

/-- Encode an S-type RV32I `STORE` instruction from 12-bit signed byte offset `imm12`. -/
def encodeS (imm12 : BitVec 12) (rs2 rs1 : BitVec 5) (funct3 : BitVec 3)
    (opcode : BitVec 7 := opcStore) : BitVec 32 :=
  let hi : BitVec 7 := imm12.extractLsb' 5 7
  let lo : BitVec 5 := imm12.extractLsb' 0 5
  ((((hi ++ rs2) ++ rs1) ++ funct3) ++ lo) ++ opcode

/-- Encode an I-type RV32I `LOAD` instruction (`LB`/`LH`/`LW`/`LBU`/`LHU`). -/
def encodeLoad (imm12 : BitVec 12) (rs1 : BitVec 5) (funct3 : BitVec 3) (rd : BitVec 5) :
    BitVec 32 :=
  encodeI imm12 rs1 funct3 rd opcLoad

/-- Encode an RV32I `FENCE` instruction (`MISC-MEM`, `funct3 = 0`). -/
def encodeFence (fm pred succ : BitVec 4) (rs1 rd : BitVec 5) : BitVec 32 :=
  encodeI ((fm ++ pred) ++ succ) rs1 0#3 rd opcMiscMem

/-- Canonical RV32I architectural state: 32-bit PC and 32 general-purpose 32-bit registers. -/
structure Rv32iState where
  pc   : BitVec 32
  regs : Fin 32 → BitVec 32

/-- Power-on architectural reset state (`pc = 0`, all registers `0`). -/
def Rv32iState.init : Rv32iState := { pc := 0#32, regs := fun _ => 0#32 }
/-- Hardwired `x0 == 0` architectural invariant. -/
def Rv32iState.x0Zero (s : Rv32iState) : Prop := s.regs 0 = 0#32
/-- Architectural well-formedness predicate (`x0 == 0`). -/
abbrev Rv32iState.wf (s : Rv32iState) : Prop := s.x0Zero

/-- Read architectural register `idx`, forcing `x0` reads to `0`. -/
def readReg (regs : Fin 32 → BitVec 32) (idx : BitVec 5) : BitVec 32 :=
  if idx == 0#5 then 0#32 else regs ⟨idx.toNat, idx.isLt⟩

/-- Update architectural register `idx` with `v`, ignoring writes to `x0`. -/
def writeReg (regs : Fin 32 → BitVec 32) (idx : BitVec 5) (v : BitVec 32) :
    Fin 32 → BitVec 32 :=
  fun i => if idx != 0#5 && i.val == idx.toNat then v else regs i

/-- Observable single-cycle execution outputs matching the Quartz core ports. -/
structure Rv32iOut where
  pc          : BitVec 32
  nextPc      : BitVec 32
  aluOut      : BitVec 32
  wbData      : BitVec 32
  wbWe        : Bool
  wbRd        : BitVec 5
  branchTaken : Bool

/-- Single-cycle RV32I architectural execution step for one 32-bit instruction. -/
def Rv32iState.step (s : Rv32iState) (instr : BitVec 32) : Rv32iState × Rv32iOut :=
  let d := decodeInstr instr
  let rs1Val := readReg s.regs d.rs1
  let rs2Val := readReg s.regs d.rs2
  let aluB := if d.useImm then d.imm else rs2Val
  let aluRes := AluOp.eval d.aluOp rs1Val aluB
  let brTaken := d.isBranch && BranchOp.eval d.branchOp rs1Val rs2Val
  let pcPlus4 := s.pc + 4#32
  let wbData :=
    if d.isLui then d.imm
    else if d.isAuipc then s.pc + d.imm
    else if d.isJal || d.isJalr then pcPlus4
    else aluRes
  let nextPc :=
    if d.isJal then s.pc + d.imm
    else if d.isJalr then (rs1Val + d.imm) &&& ~~~1#32
    else if brTaken then s.pc + d.imm
    else pcPlus4
  let nextRegs := if d.regWe then writeReg s.regs d.rd wbData else s.regs
  let out : Rv32iOut :=
    { pc := s.pc, nextPc, aluOut := aluRes, wbData, wbWe := d.regWe, wbRd := d.rd,
      branchTaken := brTaken }
  ({ pc := nextPc, regs := nextRegs }, out)

/-- Synchronous-reset RV32I step matching the sequential hardware `QSeqModule` ports. -/
def Rv32iState.stepWithRst (s : Rv32iState) (rst : Bool) (instr : BitVec 32) :
    Rv32iState × Rv32iOut :=
  if rst then
    (Rv32iState.init,
      { pc := s.pc, nextPc := 0#32, aluOut := 0#32, wbData := 0#32,
        wbWe := false, wbRd := 0#5, branchTaken := false })
  else s.step instr

/-- Execute a list of `(rst, instr)` cycles from initial state `s0`. -/
def Rv32iState.runTrace (s0 : Rv32iState) : List (Bool × BitVec 32) → Rv32iState × List Rv32iOut
  | [] => (s0, [])
  | hd :: rest =>
      let p1 := s0.stepWithRst hd.1 hd.2
      let pf := Rv32iState.runTrace p1.1 rest
      (pf.1, p1.2 :: pf.2)

/-! ## Strict Full RV32I ISA: Memory Model, Exact Decoder, & Precise Traps -/

/-- Pure byte-addressed 32-bit little-endian memory (`addr → byte`). -/
abbrev Mem32 := BitVec 32 → BitVec 8
/-- All-zero initial 32-bit memory. -/
def Mem32.empty : Mem32 := fun _ => 0#8
/-- Read 1 byte from `mem` at `addr`. -/
@[inline] def readByte (mem : Mem32) (addr : BitVec 32) : BitVec 8 := mem addr
/-- Read 16-bit little-endian halfword from `mem` at `addr`. -/
def readHalf (mem : Mem32) (addr : BitVec 32) : BitVec 16 := mem (addr + 1#32) ++ mem addr
/-- Read 32-bit little-endian word from `mem` at `addr`. -/
def readWord (mem : Mem32) (addr : BitVec 32) : BitVec 32 :=
  ((mem (addr + 3#32) ++ mem (addr + 2#32)) ++ mem (addr + 1#32)) ++ mem addr
/-- Write 1 byte `v` into `mem` at `addr`. -/
def writeByte (mem : Mem32) (addr : BitVec 32) (v : BitVec 8) : Mem32 :=
  fun a => if a == addr then v else mem a
/-- Write 16-bit little-endian halfword `v` into `mem` at `addr`. -/
def writeHalf (mem : Mem32) (addr : BitVec 32) (v : BitVec 16) : Mem32 :=
  writeByte (writeByte mem addr (v.extractLsb' 0 8)) (addr + 1#32) (v.extractLsb' 8 8)
/-- Write 32-bit little-endian word `v` into `mem` at `addr`. -/
def writeWord (mem : Mem32) (addr : BitVec 32) (v : BitVec 32) : Mem32 :=
  let m1 := writeByte mem addr (v.extractLsb' 0 8)
  let m2 := writeByte m1 (addr + 1#32) (v.extractLsb' 8 8)
  let m3 := writeByte m2 (addr + 2#32) (v.extractLsb' 16 8)
  writeByte m3 (addr + 3#32) (v.extractLsb' 24 8)
/-- Fetch a 32-bit little-endian instruction word from `mem` at `pc`. -/
@[inline] def fetchInstr (mem : Mem32) (pc : BitVec 32) : BitVec 32 := readWord mem pc

/-- Format a 32-bit loaded word according to RV32I `LOAD` `funct3` (`LB`/`LH`/`LW`/`LBU`/`LHU`). -/
def memLoadExtract (f3 : BitVec 3) (word32 : BitVec 32) : BitVec 32 :=
  if f3 == 0#3 then (word32.extractLsb' 0 8).signExtend 32
  else if f3 == 1#3 then (word32.extractLsb' 0 16).signExtend 32
  else if f3 == 4#3 then (word32.extractLsb' 0 8).setWidth 32
  else if f3 == 5#3 then (word32.extractLsb' 0 16).setWidth 32
  else word32

/-- True iff a memory access of width `0=byte, 1=half, 2=word` at `addr` is misaligned. -/
def memAddrMisaligned (width : BitVec 2) (addr : BitVec 32) : Bool :=
  (width == 1#2 && (addr.extractLsb' 0 1 != 0#1)) ||
  (width == 2#2 && (addr.extractLsb' 0 2 != 0#2))

/-- Apply a store of width `0=SB, 1=SH, 2=SW` at `addr` with `val` to `mem`. -/
def memStoreWrite (mem : Mem32) (width : BitVec 2) (addr val : BitVec 32) : Mem32 :=
  if width == 0#2 then writeByte mem addr (val.extractLsb' 0 8)
  else if width == 1#2 then writeHalf mem addr (val.extractLsb' 0 16)
  else writeWord mem addr val

/-- Strict RV32I decoded instruction with full legality, memory, and system flags (zero illegal
instruction aliasing). -/
structure StrictDecodedRv32i where
  aluOp     : AluOp
  branchOp  : BranchOp
  useImm    : Bool
  isBranch  : Bool
  isLui     : Bool
  isAuipc   : Bool
  isJal     : Bool
  isJalr    : Bool
  isLoad    : Bool
  isStore   : Bool
  isFence   : Bool
  isEcall   : Bool
  isEbreak  : Bool
  isIllegal : Bool
  regWe     : Bool
  memFunct3 : BitVec 3
  rd        : BitVec 5
  rs1       : BitVec 5
  rs2       : BitVec 5
  imm       : BitVec 32

/-- Strict RV32I instruction decoder per RISC-V Unprivileged Spec Ch. 2:
rejects illegal `OP`/`OP-IMM` `funct7` values (e.g. `0x02`), `BRANCH` `f3 ∈ {2,3}`,
`JALR` `f3 ≠ 0`, invalid `LOAD`/`STORE`/`FENCE` `funct3`, and unknown `SYSTEM`/major opcodes. -/
def decodeRv32iStrict (instr : BitVec 32) : StrictDecodedRv32i :=
  let opc := instrOpcode instr
  let rd := instrRd instr
  let f3 := instrFunct3 instr
  let rs1 := instrRs1 instr
  let rs2 := instrRs2 instr
  let f7 := instrFunct7 instr
  let f7Zero := f7 == 0x00#7
  let f7Alt := f7 == 0x20#7
  let isOp := opc == opcOp
  let isOpImm := opc == opcOpImm
  let isOpValid := isOp &&
    (((f3 == 0#3 || f3 == 5#3) && (f7Zero || f7Alt)) || (f3 != 0#3 && f3 != 5#3 && f7Zero))
  let isOpImmValid := isOpImm &&
    (if f3 == 1#3 then f7Zero else if f3 == 5#3 then (f7Zero || f7Alt) else true)
  let isBranch := (opc == opcBranch) && (f3 != 2#3) && (f3 != 3#3)
  let isLui := opc == opcLui
  let isAuipc := opc == opcAuipc
  let isJal := opc == opcJal
  let isJalr := (opc == opcJalr) && (f3 == 0#3)
  let isLoad := (opc == opcLoad) &&
    (f3 == 0#3 || f3 == 1#3 || f3 == 2#3 || f3 == 4#3 || f3 == 5#3)
  let isStore := (opc == opcStore) && (f3 == 0#3 || f3 == 1#3 || f3 == 2#3)
  let isFence := (opc == opcMiscMem) && (f3 == 0#3)
  let isEcall := instr == instrEcall
  let isEbreak := instr == instrEbreak
  let isValid :=
    isOpValid || isOpImmValid || isBranch || isLui || isAuipc || isJal || isJalr ||
    isLoad || isStore || isFence || isEcall || isEbreak
  let isIllegal := !isValid
  let useAlt := ((isOpValid && f3 == 0#3) || ((isOpValid || isOpImmValid) && f3 == 5#3)) && f7Alt
  let aluCode : BitVec 4 := BitVec.ofBool useAlt ++ f3
  let aluOp := if isOpValid || isOpImmValid then AluOp.ofBv aluCode else .add
  let branchOp := if isBranch then BranchOp.ofBv f3 else .beq
  let regWe :=
    (isOpValid || isOpImmValid || isLui || isAuipc || isJal || isJalr || isLoad) && (rd != 0#5)
  let imm :=
    if isLui || isAuipc then immU instr
    else if isJal then immJ instr
    else if isBranch then immB instr
    else if isStore then immS instr
    else immI instr
  { aluOp, branchOp, useImm := isOpImmValid, isBranch, isLui, isAuipc, isJal, isJalr,
    isLoad, isStore, isFence, isEcall, isEbreak, isIllegal, regWe, memFunct3 := f3,
    rd, rs1, rs2, imm }

/-- Full architectural RV32 state including unified byte-addressed memory and trap CSRs. -/
structure Rv32FullState where
  pc      : BitVec 32
  regs    : Fin 32 → BitVec 32
  mem     : Mem32
  mtvec   : BitVec 32
  mepc    : BitVec 32
  mcause  : BitVec 4
  mtval   : BitVec 32
  trapped : Bool

/-- Power-on architectural reset state with configurable `mem` and trap vector `mtvec`. -/
def Rv32FullState.init (mem : Mem32 := Mem32.empty) (mtvec : BitVec 32 := 0#32) :
    Rv32FullState :=
  { pc := 0#32, regs := fun _ => 0#32, mem, mtvec, mepc := 0#32, mcause := 0#4,
    mtval := 0#32, trapped := false }

/-- Architectural `x0 == 0` well-formedness invariant on `Rv32FullState`. -/
def Rv32FullState.wf (s : Rv32FullState) : Prop := s.regs 0 = 0#32

/-- Full observable single-cycle execution outputs including memory bus and trap signals. -/
structure Rv32FullOut where
  pc          : BitVec 32
  nextPc      : BitVec 32
  aluOut      : BitVec 32
  wbData      : BitVec 32
  wbWe        : Bool
  wbRd        : BitVec 5
  branchTaken : Bool
  memReq      : Bool
  memWe       : Bool
  memAddr     : BitVec 32
  memWData    : BitVec 32
  memWidth    : BitVec 2
  trap        : Bool
  trapCause   : BitVec 4
  trapVal     : BitVec 32

/-- Reset-cycle output bundle for `Rv32FullOut`. -/
def Rv32FullOut.resetOut (pc : BitVec 32) : Rv32FullOut :=
  { pc, nextPc := 0#32, aluOut := 0#32, wbData := 0#32, wbWe := false, wbRd := 0#5,
    branchTaken := false, memReq := false, memWe := false, memAddr := 0#32,
    memWData := 0#32, memWidth := 0#2, trap := false, trapCause := 0#4, trapVal := 0#32 }

/-- Full strict single-cycle RV32I execution step with byte-addressed memory and precise traps
(instruction/load/store misalignment, illegal instruction, `ECALL`, `EBREAK`). -/
def Rv32FullState.step (s : Rv32FullState) (instr : BitVec 32) : Rv32FullState × Rv32FullOut :=
  let d := decodeRv32iStrict instr
  let rs1Val := readReg s.regs d.rs1
  let rs2Val := readReg s.regs d.rs2
  let aluB := if d.useImm then d.imm else rs2Val
  let aluRes := AluOp.eval d.aluOp rs1Val aluB
  let brTaken := d.isBranch && BranchOp.eval d.branchOp rs1Val rs2Val
  let pcPlus4 := s.pc + 4#32
  let memAddr := rs1Val + d.imm
  let memWidth : BitVec 2 := d.memFunct3.extractLsb' 0 2
  let jalTgt := s.pc + d.imm
  let jalrTgt := (rs1Val + d.imm) &&& ~~~1#32
  let rawNextPc :=
    if d.isJal then jalTgt
    else if d.isJalr then jalrTgt
    else if brTaken then jalTgt
    else pcPlus4
  let pcMisaligned := s.pc.extractLsb' 0 2 != 0#2
  let loadMisaligned := d.isLoad && memAddrMisaligned memWidth memAddr
  let storeMisaligned := d.isStore && memAddrMisaligned memWidth memAddr
  let tgtMisaligned := (d.isJal || d.isJalr || brTaken) && (rawNextPc.extractLsb' 0 2 != 0#2)
  let trap :=
    pcMisaligned || d.isIllegal || d.isEcall || d.isEbreak ||
    loadMisaligned || storeMisaligned || tgtMisaligned
  let trapCause : BitVec 4 :=
    if pcMisaligned then mcauseInstrAddrMisaligned
    else if d.isIllegal then mcauseIllegalInstr
    else if d.isEcall then mcauseEcallM
    else if d.isEbreak then mcauseBreakpoint
    else if loadMisaligned then mcauseLoadAddrMisaligned
    else if storeMisaligned then mcauseStoreAddrMisaligned
    else if tgtMisaligned then mcauseInstrAddrMisaligned
    else 0#4
  let trapVal : BitVec 32 :=
    if pcMisaligned then s.pc
    else if d.isIllegal then instr
    else if d.isEcall then 0#32
    else if d.isEbreak then s.pc
    else if loadMisaligned || storeMisaligned then memAddr
    else if tgtMisaligned then rawNextPc
    else 0#32
  let loadData := memLoadExtract d.memFunct3 (readWord s.mem memAddr)
  let wbData :=
    if d.isLui then d.imm
    else if d.isAuipc then s.pc + d.imm
    else if d.isJal || d.isJalr then pcPlus4
    else if d.isLoad then loadData
    else aluRes
  let effRegWe := !trap && d.regWe
  let effMemReq := !trap && (d.isLoad || d.isStore)
  let effMemWe := !trap && d.isStore
  let nextPc := if trap then s.mtvec else rawNextPc
  let nextRegs := if effRegWe then writeReg s.regs d.rd wbData else s.regs
  let nextMem := if effMemWe then memStoreWrite s.mem memWidth memAddr rs2Val else s.mem
  let nextMepc := if trap then s.pc else s.mepc
  let nextMcause := if trap then trapCause else s.mcause
  let nextMtval := if trap then trapVal else s.mtval
  let out : Rv32FullOut :=
    { pc := s.pc, nextPc, aluOut := aluRes, wbData, wbWe := effRegWe, wbRd := d.rd,
      branchTaken := !trap && brTaken, memReq := effMemReq, memWe := effMemWe, memAddr,
      memWData := rs2Val, memWidth, trap, trapCause, trapVal }
  ({ pc := nextPc, regs := nextRegs, mem := nextMem, mtvec := s.mtvec,
     mepc := nextMepc, mcause := nextMcause, mtval := nextMtval, trapped := trap }, out)

/-- Full single-cycle RV32I step fetching the instruction from `s.mem` at `s.pc`. -/
def Rv32FullState.stepFetch (s : Rv32FullState) : Rv32FullState × Rv32FullOut :=
  s.step (fetchInstr s.mem s.pc)

/-- Synchronous-reset full RV32I fetch-execute step (preserving `mem` and `mtvec` on reset). -/
def Rv32FullState.stepFetchWithRst (s : Rv32FullState) (rst : Bool) :
    Rv32FullState × Rv32FullOut :=
  if rst then (Rv32FullState.init s.mem s.mtvec, Rv32FullOut.resetOut s.pc) else s.stepFetch

end LeanQbe.T.Examples.Quartz.Examples.Rv32iSpec
end

public section

namespace LeanQbe.T.Examples.Quartz.Examples.Rv32iSpec

theorem aluOp_ofBv_toBv (op : AluOp) : AluOp.ofBv op.toBv = op := by cases op <;> rfl
theorem branchOp_ofBv_toBv (op : BranchOp) : BranchOp.ofBv op.toBv = op := by cases op <;> rfl

private theorem aluOp_toBv_inj {a b : AluOp} (h : a.toBv = b.toBv) : a = b := by
  have h' := congrArg AluOp.ofBv h; rwa [aluOp_ofBv_toBv, aluOp_ofBv_toBv] at h'

private theorem branchOp_toBv_inj {a b : BranchOp} (h : a.toBv = b.toBv) : a = b := by
  have h' := congrArg BranchOp.ofBv h; rwa [branchOp_ofBv_toBv, branchOp_ofBv_toBv] at h'

deriving instance DecidableEq for AluOp
def AluOp.reprPrec (op : AluOp) (_ : Nat) : Std.Format :=
  AluOp.casesOn op "AluOp.add" "AluOp.sub" "AluOp.sll" "AluOp.slt" "AluOp.sltu"
    "AluOp.xor" "AluOp.srl" "AluOp.sra" "AluOp.or" "AluOp.and"
def AluOp.default : AluOp := .add
instance instReprAluOp : Repr AluOp := ⟨AluOp.reprPrec⟩
instance instInhabitedAluOp : Inhabited AluOp := ⟨AluOp.default⟩

deriving instance DecidableEq for BranchOp
def BranchOp.reprPrec (op : BranchOp) (_ : Nat) : Std.Format :=
  BranchOp.casesOn op "BranchOp.beq" "BranchOp.bne" "BranchOp.blt"
    "BranchOp.bge" "BranchOp.bltu" "BranchOp.bgeu"
def BranchOp.default : BranchOp := .beq
instance instReprBranchOp : Repr BranchOp := ⟨BranchOp.reprPrec⟩
instance instInhabitedBranchOp : Inhabited BranchOp := ⟨BranchOp.default⟩

private def decodedInstrBeq (a b : DecodedInstr) : Bool :=
  (a.aluOp.toBv == b.aluOp.toBv) && (a.branchOp.toBv == b.branchOp.toBv) &&
  (a.useImm == b.useImm) && (a.isBranch == b.isBranch) && (a.isLui == b.isLui) &&
  (a.isAuipc == b.isAuipc) && (a.isJal == b.isJal) && (a.isJalr == b.isJalr) &&
  (a.regWe == b.regWe) && (a.rd == b.rd) && (a.rs1 == b.rs1) && (a.rs2 == b.rs2) &&
  (a.imm == b.imm)

private theorem decodedInstrBeq_iff (a b : DecodedInstr) : decodedInstrBeq a b = true ↔ a = b := by
  refine ⟨?_, fun h => by subst h; simp only [decodedInstrBeq, beq_self_eq_true, Bool.and_self]⟩
  cases a; cases b; dsimp only [decodedInstrBeq]; intro h
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  rcases h with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩, h11⟩, h12⟩, h13⟩
  cases aluOp_toBv_inj h1; cases branchOp_toBv_inj h2
  cases h3; cases h4; cases h5; cases h6; cases h7; cases h8; cases h9; cases h10
  cases h11; cases h12; cases h13; rfl

def DecodedInstr.decEq (a b : DecodedInstr) : Decidable (a = b) :=
  decidable_of_iff (decodedInstrBeq a b = true) (decodedInstrBeq_iff a b)
def DecodedInstr.reprPrec (d : DecodedInstr) (p : Nat) : Std.Format :=
  Repr.addAppParen
    s!"DecodedInstr({reprStr d.aluOp},{reprStr d.branchOp},{d.rd},{d.rs1},{d.rs2},{d.imm})" p
def DecodedInstr.default : DecodedInstr :=
  { aluOp := .add, branchOp := .beq, useImm := false, isBranch := false, isLui := false,
    isAuipc := false, isJal := false, isJalr := false, regWe := false,
    rd := 0#5, rs1 := 0#5, rs2 := 0#5, imm := 0#32 }
instance instDecidableEqDecodedInstr : DecidableEq DecodedInstr := DecodedInstr.decEq
instance instReprDecodedInstr : Repr DecodedInstr := ⟨DecodedInstr.reprPrec⟩
instance instInhabitedDecodedInstr : Inhabited DecodedInstr := ⟨DecodedInstr.default⟩

private def rv32iOutBeq (a b : Rv32iOut) : Bool :=
  (a.pc == b.pc) && (a.nextPc == b.nextPc) && (a.aluOut == b.aluOut) &&
  (a.wbData == b.wbData) && (a.wbWe == b.wbWe) && (a.wbRd == b.wbRd) &&
  (a.branchTaken == b.branchTaken)

private theorem rv32iOutBeq_iff (a b : Rv32iOut) : rv32iOutBeq a b = true ↔ a = b := by
  refine ⟨?_, fun h => by subst h; simp only [rv32iOutBeq, beq_self_eq_true, Bool.and_self]⟩
  cases a; cases b; dsimp only [rv32iOutBeq]; intro h
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  rcases h with ⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩
  cases h1; cases h2; cases h3; cases h4; cases h5; cases h6; cases h7; rfl

def Rv32iOut.decEq (a b : Rv32iOut) : Decidable (a = b) :=
  decidable_of_iff (rv32iOutBeq a b = true) (rv32iOutBeq_iff a b)
def Rv32iOut.reprPrec (o : Rv32iOut) (p : Nat) : Std.Format :=
  Repr.addAppParen s!"Rv32iOut({o.pc},{o.nextPc},{o.aluOut},{o.wbData},{o.wbWe},{o.wbRd})" p
def Rv32iOut.default : Rv32iOut :=
  { pc := 0#32, nextPc := 0#32, aluOut := 0#32, wbData := 0#32,
    wbWe := false, wbRd := 0#5, branchTaken := false }
instance instDecidableEqRv32iOut : DecidableEq Rv32iOut := Rv32iOut.decEq
instance instReprRv32iOut : Repr Rv32iOut := ⟨Rv32iOut.reprPrec⟩
instance instInhabitedRv32iOut : Inhabited Rv32iOut := ⟨Rv32iOut.default⟩

private def strictDecodedBeq (a b : StrictDecodedRv32i) : Bool :=
  (a.aluOp.toBv == b.aluOp.toBv) && (a.branchOp.toBv == b.branchOp.toBv) &&
  (a.useImm == b.useImm) && (a.isBranch == b.isBranch) && (a.isLui == b.isLui) &&
  (a.isAuipc == b.isAuipc) && (a.isJal == b.isJal) && (a.isJalr == b.isJalr) &&
  (a.isLoad == b.isLoad) && (a.isStore == b.isStore) && (a.isFence == b.isFence) &&
  (a.isEcall == b.isEcall) && (a.isEbreak == b.isEbreak) && (a.isIllegal == b.isIllegal) &&
  (a.regWe == b.regWe) && (a.memFunct3 == b.memFunct3) && (a.rd == b.rd) &&
  (a.rs1 == b.rs1) && (a.rs2 == b.rs2) && (a.imm == b.imm)

private theorem strictDecodedBeq_iff (a b : StrictDecodedRv32i) :
    strictDecodedBeq a b = true ↔ a = b := by
  refine ⟨?_, fun h => by subst h; simp only [strictDecodedBeq, beq_self_eq_true, Bool.and_self]⟩
  cases a; cases b; dsimp only [strictDecodedBeq]; intro h
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  rcases h with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩,
    h11⟩, h12⟩, h13⟩, h14⟩, h15⟩, h16⟩, h17⟩, h18⟩, h19⟩, h20⟩
  cases aluOp_toBv_inj h1; cases branchOp_toBv_inj h2
  cases h3; cases h4; cases h5; cases h6; cases h7; cases h8; cases h9; cases h10
  cases h11; cases h12; cases h13; cases h14; cases h15; cases h16; cases h17; cases h18
  cases h19; cases h20; rfl

def StrictDecodedRv32i.decEq (a b : StrictDecodedRv32i) : Decidable (a = b) :=
  decidable_of_iff (strictDecodedBeq a b = true) (strictDecodedBeq_iff a b)
def StrictDecodedRv32i.reprPrec (d : StrictDecodedRv32i) (p : Nat) : Std.Format :=
  Repr.addAppParen
    s!"StrictDecodedRv32i({reprStr d.aluOp},{d.isIllegal},{d.rd},{d.rs1},{d.rs2},{d.imm})" p
def StrictDecodedRv32i.default : StrictDecodedRv32i :=
  { aluOp := .add, branchOp := .beq, useImm := false, isBranch := false, isLui := false,
    isAuipc := false, isJal := false, isJalr := false, isLoad := false, isStore := false,
    isFence := false, isEcall := false, isEbreak := false, isIllegal := false, regWe := false,
    memFunct3 := 0#3, rd := 0#5, rs1 := 0#5, rs2 := 0#5, imm := 0#32 }
instance instDecidableEqStrictDecodedRv32i : DecidableEq StrictDecodedRv32i :=
  StrictDecodedRv32i.decEq
instance instReprStrictDecodedRv32i : Repr StrictDecodedRv32i := ⟨StrictDecodedRv32i.reprPrec⟩
instance instInhabitedStrictDecodedRv32i : Inhabited StrictDecodedRv32i :=
  ⟨StrictDecodedRv32i.default⟩

private def rv32FullOutBeq (a b : Rv32FullOut) : Bool :=
  (a.pc == b.pc) && (a.nextPc == b.nextPc) && (a.aluOut == b.aluOut) && (a.wbData == b.wbData) &&
  (a.wbWe == b.wbWe) && (a.wbRd == b.wbRd) && (a.branchTaken == b.branchTaken) &&
  (a.memReq == b.memReq) && (a.memWe == b.memWe) && (a.memAddr == b.memAddr) &&
  (a.memWData == b.memWData) && (a.memWidth == b.memWidth) && (a.trap == b.trap) &&
  (a.trapCause == b.trapCause) && (a.trapVal == b.trapVal)

private theorem rv32FullOutBeq_iff (a b : Rv32FullOut) : rv32FullOutBeq a b = true ↔ a = b := by
  refine ⟨?_, fun h => by subst h; simp only [rv32FullOutBeq, beq_self_eq_true, Bool.and_self]⟩
  cases a; cases b; dsimp only [rv32FullOutBeq]; intro h
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  rcases h with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩,
    h11⟩, h12⟩, h13⟩, h14⟩, h15⟩
  cases h1; cases h2; cases h3; cases h4; cases h5; cases h6; cases h7; cases h8
  cases h9; cases h10; cases h11; cases h12; cases h13; cases h14; cases h15; rfl

def Rv32FullOut.decEq (a b : Rv32FullOut) : Decidable (a = b) :=
  decidable_of_iff (rv32FullOutBeq a b = true) (rv32FullOutBeq_iff a b)
def Rv32FullOut.reprPrec (o : Rv32FullOut) (p : Nat) : Std.Format :=
  Repr.addAppParen
    s!"Rv32FullOut({o.pc},{o.nextPc},{o.aluOut},{o.wbData},{o.trap},{o.trapCause})" p
def Rv32FullOut.default : Rv32FullOut := Rv32FullOut.resetOut 0#32
instance instDecidableEqRv32FullOut : DecidableEq Rv32FullOut := Rv32FullOut.decEq
instance instReprRv32FullOut : Repr Rv32FullOut := ⟨Rv32FullOut.reprPrec⟩
instance instInhabitedRv32FullOut : Inhabited Rv32FullOut := ⟨Rv32FullOut.default⟩

theorem ofBool_bne_zero (c : Bool) : (BitVec.ofBool c != 0#1) = c := by cases c <;> rfl
theorem branchOp_eval_bne (a b : BitVec 32) :
    BranchOp.eval .bne a b = !BranchOp.eval .beq a b := rfl

theorem branchOp_eval_bge (a b : BitVec 32) :
    BranchOp.eval .bge a b = !BranchOp.eval .blt a b := by
  simp only [BranchOp.eval, BitVec.sle, BitVec.slt]
  by_cases h : a.toInt < b.toInt
  · simp [h, Int.not_le.mpr h]
  · simp [h, Int.not_lt.mp h]

theorem branchOp_eval_bgeu (a b : BitVec 32) :
    BranchOp.eval .bgeu a b = !BranchOp.eval .bltu a b := by
  simp only [BranchOp.eval, BitVec.ule, BitVec.ult]
  by_cases h : a.toNat < b.toNat
  · simp [h, Nat.not_le.mpr h]
  · simp [h, Nat.not_lt.mp h]

theorem readReg_zero (regs : Fin 32 → BitVec 32) : readReg regs 0#5 = 0#32 := rfl

theorem writeReg_zero (regs : Fin 32 → BitVec 32) (idx : BitVec 5) (v : BitVec 32) :
    (writeReg regs idx v) 0 = regs 0 := by
  by_cases hidx : idx = 0#5
  · subst hidx; rfl
  · have h0ne : (0 : Nat) ≠ idx.toNat := fun h =>
      hidx (BitVec.eq_of_toNat_eq (by simpa using h.symm))
    simp [writeReg, h0ne]

theorem writeReg_read_self (regs : Fin 32 → BitVec 32) (idx : BitVec 5) (v : BitVec 32)
    (hidx : idx ≠ 0#5) : readReg (writeReg regs idx v) idx = v := by
  simp [readReg, writeReg, beq_false_of_ne hidx, bne_iff_ne.mpr hidx]

theorem writeReg_read_other (regs : Fin 32 → BitVec 32) (idx j : BitVec 5) (v : BitVec 32)
    (hneq : j ≠ idx) : readReg (writeReg regs idx v) j = readReg regs j := by
  by_cases hj : j = 0#5
  · subst hj; rfl
  · have hv : j.toNat ≠ idx.toNat := fun h => hneq (BitVec.eq_of_toNat_eq h)
    simp [readReg, writeReg, beq_false_of_ne hj, hv]

theorem Rv32iState.init_wf : Rv32iState.init.wf := rfl

theorem Rv32iState.step_preserves_wf {s : Rv32iState} (hwf : s.wf) (instr : BitVec 32) :
    (s.step instr).1.wf := by
  dsimp [Rv32iState.wf, Rv32iState.x0Zero, Rv32iState.step] at hwf ⊢
  split
  · exact (writeReg_zero _ _ _).trans hwf
  · exact hwf

theorem Rv32iState.stepWithRst_preserves_wf {s : Rv32iState} (hwf : s.wf) (rst : Bool)
    (instr : BitVec 32) : (s.stepWithRst rst instr).1.wf := by
  cases rst
  · exact Rv32iState.step_preserves_wf hwf instr
  · exact Rv32iState.init_wf

theorem Rv32iState.runTrace_preserves_wf {s0 : Rv32iState} (hwf : s0.wf)
    (trace : List (Bool × BitVec 32)) : (Rv32iState.runTrace s0 trace).1.wf := by
  induction trace generalizing s0 with
  | nil => exact hwf
  | cons hd _ ih => exact ih (Rv32iState.stepWithRst_preserves_wf hwf hd.1 hd.2)

private theorem extract_append_eq_lo {n m : Nat} (x : BitVec n) (y : BitVec m) :
    BitVec.extractLsb' 0 m (x ++ y) = y := by
  ext i hi; simp [BitVec.getLsbD_append, hi]

private theorem extract_append_hi {n m s l : Nat} (h : m ≤ s) (x : BitVec n) (y : BitVec m) :
    BitVec.extractLsb' s l (x ++ y) = BitVec.extractLsb' (s - m) l x := by
  ext i hi
  have hn : ¬(s + i < m) := Nat.not_lt.mpr (Nat.le_trans h (Nat.le_add_right s i))
  simp [BitVec.getElem_extractLsb', BitVec.getLsbD_append, hn, (Nat.sub_add_comm h).symm]

private theorem extract_self {n : Nat} (x : BitVec n) : BitVec.extractLsb' 0 n x = x := by
  ext i hi; simp

private theorem extract_append_extract {w s n m : Nat} (x : BitVec w) :
    x.extractLsb' (s + m) n ++ x.extractLsb' s m = x.extractLsb' s (n + m) := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  rw [BitVec.getLsbD_append]
  by_cases hlt : i < m
  · simp [hlt, Nat.lt_of_lt_of_le hlt (Nat.le_add_left m n)]
  · have hge : m ≤ i := Nat.le_of_not_lt hlt
    have hsub : i - m < n := Nat.sub_lt_left_of_lt_add hge (Nat.add_comm n m ▸ hi)
    simp [hlt, hsub, hi, Nat.add_assoc, Nat.add_sub_of_le hge]

private theorem append_extract_split {n m : Nat} (x : BitVec (n + m)) :
    x.extractLsb' m n ++ x.extractLsb' 0 m = x := by
  have h := (extract_append_extract (s := 0) (n := n) (m := m) x).trans (extract_self x)
  rwa [Nat.zero_add] at h

theorem decode_encodeR_fields (funct7 : BitVec 7) (rs2 rs1 : BitVec 5) (funct3 : BitVec 3)
    (rd : BitVec 5) :
    let w := encodeR funct7 rs2 rs1 funct3 rd
    instrOpcode w = opcOp ∧ instrRd w = rd ∧ instrFunct3 w = funct3 ∧
      instrRs1 w = rs1 ∧ instrRs2 w = rs2 ∧ instrFunct7 w = funct7 := by
  dsimp [encodeR, instrOpcode, instrRd, instrFunct3, instrRs1, instrRs2, instrFunct7]
  refine ⟨extract_append_eq_lo _ _, ?_, ?_, ?_, ?_, ?_⟩
  · rw [extract_append_hi (by decide)]; exact extract_append_eq_lo _ _
  · repeat (rw [extract_append_hi (by decide)])
    exact extract_append_eq_lo _ _
  · repeat (rw [extract_append_hi (by decide)])
    exact extract_append_eq_lo _ _
  · repeat (rw [extract_append_hi (by decide)])
    exact extract_append_eq_lo _ _
  · repeat (rw [extract_append_hi (by decide)])
    exact extract_self _

theorem decode_encodeI_fields (imm12 : BitVec 12) (rs1 : BitVec 5) (funct3 : BitVec 3)
    (rd : BitVec 5) :
    let w := encodeI imm12 rs1 funct3 rd
    instrOpcode w = opcOpImm ∧ instrRd w = rd ∧ instrFunct3 w = funct3 ∧
      instrRs1 w = rs1 ∧ (w.extractLsb' 20 12 = imm12) := by
  dsimp [encodeI, instrOpcode, instrRd, instrFunct3, instrRs1]
  refine ⟨extract_append_eq_lo _ _, ?_, ?_, ?_, ?_⟩
  · rw [extract_append_hi (by decide)]; exact extract_append_eq_lo _ _
  · repeat (rw [extract_append_hi (by decide)])
    exact extract_append_eq_lo _ _
  · repeat (rw [extract_append_hi (by decide)])
    exact extract_append_eq_lo _ _
  · repeat (rw [extract_append_hi (by decide)])
    exact extract_self _

theorem decode_encodeU_fields (imm20 : BitVec 20) (rd : BitVec 5) :
    let w := encodeU imm20 rd
    instrOpcode w = opcLui ∧ instrRd w = rd ∧ immU w = imm20 ++ 0#12 := by
  dsimp [encodeU, instrOpcode, instrRd, immU]
  refine ⟨extract_append_eq_lo _ _, ?_, ?_⟩
  · rw [extract_append_hi (by decide)]; exact extract_append_eq_lo _ _
  · congr 1
    repeat (rw [extract_append_hi (by decide)])
    exact extract_self _

theorem decode_encodeS_fields (imm12 : BitVec 12) (rs2 rs1 : BitVec 5) (funct3 : BitVec 3) :
    let w := encodeS imm12 rs2 rs1 funct3
    instrOpcode w = opcStore ∧ instrRd w = imm12.extractLsb' 0 5 ∧
      instrFunct3 w = funct3 ∧ instrRs1 w = rs1 ∧ instrRs2 w = rs2 ∧
      instrFunct7 w = imm12.extractLsb' 5 7 ∧ immS w = imm12.signExtend 32 := by
  have hlo : BitVec.extractLsb' 7 5 (encodeS imm12 rs2 rs1 funct3) = imm12.extractLsb' 0 5 := by
    dsimp only [encodeS]; rw [extract_append_hi (by decide)]; exact extract_append_eq_lo _ _
  have hhi : BitVec.extractLsb' 25 7 (encodeS imm12 rs2 rs1 funct3) = imm12.extractLsb' 5 7 := by
    dsimp only [encodeS]; repeat (rw [extract_append_hi (by decide)])
    exact extract_self _
  refine ⟨extract_append_eq_lo _ _, hlo, ?_, ?_, ?_, hhi, ?_⟩
  · dsimp only [encodeS, instrFunct3]; repeat (rw [extract_append_hi (by decide)])
    exact extract_append_eq_lo _ _
  · dsimp only [encodeS, instrRs1]; repeat (rw [extract_append_hi (by decide)])
    exact extract_append_eq_lo _ _
  · dsimp only [encodeS, instrRs2]; repeat (rw [extract_append_hi (by decide)])
    exact extract_append_eq_lo _ _
  · dsimp only [immS]; rw [hhi, hlo, append_extract_split (n := 7) (m := 5) imm12]

theorem readByte_writeByte_same (mem : Mem32) (addr : BitVec 32) (v : BitVec 8) :
    readByte (writeByte mem addr v) addr = v := by simp [readByte, writeByte]

private theorem add_ne_of_small {a k₁ k₂ : BitVec 32} (hk : k₁ ≠ k₂) : a + k₁ ≠ a + k₂ := by
  intro heq; apply hk; simpa using congrArg (fun x => x - a) heq

theorem readHalf_writeHalf_same (mem : Mem32) (addr : BitVec 32) (v : BitVec 16) :
    readHalf (writeHalf mem addr v) addr = v := by
  have h01 : addr ≠ addr + 1#32 := by
    have h := add_ne_of_small (a := addr) (k₁ := 0#32) (k₂ := 1#32) (by decide)
    rwa [BitVec.add_zero] at h
  simp only [readHalf, writeHalf, writeByte, beq_self_eq_true, ↓reduceIte,
    beq_false_of_ne h01, Bool.false_eq_true]
  exact append_extract_split (n := 8) (m := 8) v

theorem readWord_writeWord_same (mem : Mem32) (addr : BitVec 32) (v : BitVec 32) :
    readWord (writeWord mem addr v) addr = v := by
  have hne (k₁ k₂ : BitVec 32) (h : k₁ ≠ k₂) : (addr + k₁ == addr + k₂) = false :=
    beq_false_of_ne (add_ne_of_small h)
  have h01 : (addr == addr + 1#32) = false := by
    have h := hne 0#32 1#32 (by decide); rwa [BitVec.add_zero] at h
  have h02 : (addr == addr + 2#32) = false := by
    have h := hne 0#32 2#32 (by decide); rwa [BitVec.add_zero] at h
  have h03 : (addr == addr + 3#32) = false := by
    have h := hne 0#32 3#32 (by decide); rwa [BitVec.add_zero] at h
  have h12 : (addr + 1#32 == addr + 2#32) = false := hne 1#32 2#32 (by decide)
  have h13 : (addr + 1#32 == addr + 3#32) = false := hne 1#32 3#32 (by decide)
  have h23 : (addr + 2#32 == addr + 3#32) = false := hne 2#32 3#32 (by decide)
  simp only [readWord, writeWord, writeByte, beq_self_eq_true, ↓reduceIte,
    h01, h02, h03, h12, h13, h23, Bool.false_eq_true]
  rw [extract_append_extract (s := 16) (n := 8) (m := 8) v,
      extract_append_extract (s := 8) (n := 16) (m := 8) v,
      extract_append_extract (s := 0) (n := 24) (m := 8) v]
  exact extract_self v

theorem decodeRv32iStrict_illegal_op_f7 (rs2 rs1 : BitVec 5) (f3 : BitVec 3) (rd : BitVec 5) :
    let d := decodeRv32iStrict (encodeR 0x02#7 rs2 rs1 f3 rd opcOp)
    d.isIllegal = true ∧ d.regWe = false := by
  have ⟨hopc, _, hf3, _, _, hf7⟩ := decode_encodeR_fields 0x02#7 rs2 rs1 f3 rd
  have hneEcall : encodeR 0x02#7 rs2 rs1 f3 rd opcOp ≠ instrEcall := fun h => by
    have := congrArg instrOpcode h; rw [hopc] at this; cases this
  have hneEbreak : encodeR 0x02#7 rs2 rs1 f3 rd opcOp ≠ instrEbreak := fun h => by
    have := congrArg instrOpcode h; rw [hopc] at this; cases this
  dsimp only [decodeRv32iStrict]
  rw [hopc, hf3, hf7, beq_false_of_ne hneEcall, beq_false_of_ne hneEbreak]
  cases (f3 == 0#3 || f3 == 5#3) <;> cases (f3 != 0#3 && f3 != 5#3) <;> exact ⟨rfl, rfl⟩

theorem decodeRv32iStrict_illegal_branch_f3 (imm13 : BitVec 13) (rs2 rs1 : BitVec 5)
    (f3 : BitVec 3) (hf3Bad : f3 = 2#3 ∨ f3 = 3#3) :
    let d := decodeRv32iStrict (encodeB imm13 rs2 rs1 f3 opcBranch)
    d.isIllegal = true ∧ d.isBranch = false := by
  have hopc : instrOpcode (encodeB imm13 rs2 rs1 f3 opcBranch) = opcBranch :=
    extract_append_eq_lo _ _
  have hf3 : instrFunct3 (encodeB imm13 rs2 rs1 f3 opcBranch) = f3 := by
    dsimp [encodeB, instrFunct3]; repeat (rw [extract_append_hi (by decide)])
    exact extract_append_eq_lo _ _
  have hneEcall : encodeB imm13 rs2 rs1 f3 opcBranch ≠ instrEcall := fun h => by
    have := congrArg instrOpcode h; rw [hopc] at this; cases this
  have hneEbreak : encodeB imm13 rs2 rs1 f3 opcBranch ≠ instrEbreak := fun h => by
    have := congrArg instrOpcode h; rw [hopc] at this; cases this
  dsimp only [decodeRv32iStrict]
  rw [hopc, hf3, beq_false_of_ne hneEcall, beq_false_of_ne hneEbreak]
  rcases hf3Bad with rfl | rfl <;> exact ⟨rfl, rfl⟩

theorem decodeRv32iStrict_illegal_jalr_f3 (imm12 : BitVec 12) (rs1 rd : BitVec 5)
    (f3 : BitVec 3) (hf3Nz : f3 ≠ 0#3) :
    let d := decodeRv32iStrict (encodeI imm12 rs1 f3 rd opcJalr)
    d.isIllegal = true ∧ d.isJalr = false ∧ d.regWe = false := by
  have hopc : instrOpcode (encodeI imm12 rs1 f3 rd opcJalr) = opcJalr :=
    extract_append_eq_lo _ _
  have hf3 : instrFunct3 (encodeI imm12 rs1 f3 rd opcJalr) = f3 := by
    dsimp [encodeI, instrFunct3]; repeat (rw [extract_append_hi (by decide)])
    exact extract_append_eq_lo _ _
  have hneEcall : encodeI imm12 rs1 f3 rd opcJalr ≠ instrEcall := fun h => by
    have := congrArg instrOpcode h; rw [hopc] at this; cases this
  have hneEbreak : encodeI imm12 rs1 f3 rd opcJalr ≠ instrEbreak := fun h => by
    have := congrArg instrOpcode h; rw [hopc] at this; cases this
  dsimp only [decodeRv32iStrict]
  rw [hopc, hf3, beq_false_of_ne hf3Nz, beq_false_of_ne hneEcall, beq_false_of_ne hneEbreak]
  exact ⟨rfl, rfl, rfl⟩

theorem Rv32FullState.init_wf (mem : Mem32 := Mem32.empty) (mtvec : BitVec 32 := 0#32) :
    (Rv32FullState.init mem mtvec).wf := rfl

private theorem ite_writeReg_zero (c : Bool) (regs : Fin 32 → BitVec 32) (rd : BitVec 5)
    (v : BitVec 32) (h : regs 0 = 0#32) : (if c then writeReg regs rd v else regs) 0 = 0#32 := by
  cases c
  · exact h
  · exact (writeReg_zero regs rd v).trans h

theorem Rv32FullState.step_preserves_wf {s : Rv32FullState} (hwf : s.wf) (instr : BitVec 32) :
    (s.step instr).1.wf :=
  ite_writeReg_zero _ s.regs _ _ hwf

theorem Rv32FullState.stepFetch_preserves_wf {s : Rv32FullState} (hwf : s.wf) :
    s.stepFetch.1.wf :=
  Rv32FullState.step_preserves_wf hwf (fetchInstr s.mem s.pc)

theorem Rv32FullState.step_trap_no_side_effects (s : Rv32FullState) (instr : BitVec 32)
    (htrap : (s.step instr).2.trap = true) :
    (s.step instr).1.regs = s.regs ∧
    (s.step instr).1.mem = s.mem ∧
    (s.step instr).1.pc = s.mtvec ∧
    (s.step instr).1.mepc = s.pc ∧
    (s.step instr).1.mcause = (s.step instr).2.trapCause ∧
    (s.step instr).2.wbWe = false ∧
    (s.step instr).2.memWe = false := by
  dsimp only [Rv32FullState.step] at htrap ⊢
  rw [htrap]
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

end LeanQbe.T.Examples.Quartz.Examples.Rv32iSpec
end
