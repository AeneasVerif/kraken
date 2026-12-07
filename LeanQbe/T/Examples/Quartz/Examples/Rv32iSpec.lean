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
  | add
  | sub
  | sll
  | slt
  | sltu
  | xor
  | srl
  | sra
  | or
  | and
  deriving DecidableEq, Repr, Inhabited

/-- Canonical 4-bit `{funct7[5], funct3}` hardware encoding of an `AluOp`. -/
def AluOp.toBv : AluOp → BitVec 4
  | .add  => 0x0#4
  | .sub  => 0x8#4
  | .sll  => 0x1#4
  | .slt  => 0x2#4
  | .sltu => 0x3#4
  | .xor  => 0x4#4
  | .srl  => 0x5#4
  | .sra  => 0xD#4
  | .or   => 0x6#4
  | .and  => 0x7#4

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
  match op with
  | .add  => a + b
  | .sub  => a - b
  | .sll  => a <<< shamt
  | .slt  => if a.slt b then 1#32 else 0#32
  | .sltu => if a.ult b then 1#32 else 0#32
  | .xor  => a ^^^ b
  | .srl  => a >>> shamt
  | .sra  => a.sshiftRight shamt
  | .or   => a ||| b
  | .and  => a &&& b

/-- RV32I branch comparison selector covering all 6 conditional branches. -/
inductive BranchOp where
  | beq
  | bne
  | blt
  | bge
  | bltu
  | bgeu
  deriving DecidableEq, Repr, Inhabited

/-- Canonical 3-bit `funct3` encoding of a `BranchOp`. -/
def BranchOp.toBv : BranchOp → BitVec 3
  | .beq  => 0#3
  | .bne  => 1#3
  | .blt  => 4#3
  | .bge  => 5#3
  | .bltu => 6#3
  | .bgeu => 7#3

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
  match op with
  | .beq  => a == b
  | .bne  => a != b
  | .blt  => a.slt b
  | .bge  => b.sle a
  | .bltu => a.ult b
  | .bgeu => b.ule a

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
def immI (instr : BitVec 32) : BitVec 32 :=
  (instr.extractLsb' 20 12).signExtend 32

/-- Extract sign-extended 32-bit B-type branch offset. -/
def immB (instr : BitVec 32) : BitVec 32 :=
  let b12 : BitVec 1 := instr.extractLsb' 31 1
  let b11 : BitVec 1 := instr.extractLsb' 7 1
  let b10_5 : BitVec 6 := instr.extractLsb' 25 6
  let b4_1 : BitVec 4 := instr.extractLsb' 8 4
  let packed : BitVec 13 := (((b12 ++ b11) ++ b10_5) ++ b4_1) ++ 0#1
  packed.signExtend 32

/-- Extract 32-bit U-type upper immediate (`{instr[31:12], 12'b0}`). -/
def immU (instr : BitVec 32) : BitVec 32 :=
  instr.extractLsb' 12 20 ++ 0#12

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
  deriving DecidableEq, Repr, Inhabited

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
  { aluOp := aluOp
    branchOp := branchOp
    useImm := isOpImm
    isBranch := isBranch
    isLui := isLui
    isAuipc := isAuipc
    isJal := isJal
    isJalr := isJalr
    regWe := regWe
    rd := rd
    rs1 := rs1
    rs2 := rs2
    imm := imm }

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

/-- Canonical RV32I architectural state: 32-bit PC and 32 general-purpose 32-bit registers. -/
structure Rv32iState where
  pc   : BitVec 32
  regs : Fin 32 → BitVec 32

/-- Power-on architectural reset state (`pc = 0`, all registers `0`). -/
def Rv32iState.init : Rv32iState :=
  { pc := 0#32, regs := fun _ => 0#32 }

/-- Hardwired `x0 == 0` architectural invariant. -/
def Rv32iState.x0Zero (s : Rv32iState) : Prop :=
  s.regs 0 = 0#32

/-- Architectural well-formedness predicate (`x0 == 0`). -/
abbrev Rv32iState.wf (s : Rv32iState) : Prop :=
  s.x0Zero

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
  deriving DecidableEq, Repr, Inhabited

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
    { pc := s.pc
      nextPc := nextPc
      aluOut := aluRes
      wbData := wbData
      wbWe := d.regWe
      wbRd := d.rd
      branchTaken := brTaken }
  ({ pc := nextPc, regs := nextRegs }, out)

/-- Synchronous-reset RV32I step matching the sequential hardware `QSeqModule` ports. -/
def Rv32iState.stepWithRst (s : Rv32iState) (rst : Bool) (instr : BitVec 32) :
    Rv32iState × Rv32iOut :=
  if rst then
    (Rv32iState.init,
      { pc := s.pc
        nextPc := 0#32
        aluOut := 0#32
        wbData := 0#32
        wbWe := false
        wbRd := 0#5
        branchTaken := false })
  else
    s.step instr

/-- Execute a list of `(rst, instr)` cycles from initial state `s0`. -/
def Rv32iState.runTrace (s0 : Rv32iState) :
    List (Bool × BitVec 32) → Rv32iState × List Rv32iOut
  | [] => (s0, [])
  | (rst, instr) :: rest =>
      let (s1, o1) := s0.stepWithRst rst instr
      let (sf, os) := Rv32iState.runTrace s1 rest
      (sf, o1 :: os)

end LeanQbe.T.Examples.Quartz.Examples.Rv32iSpec

public section

namespace LeanQbe.T.Examples.Quartz.Examples.Rv32iSpec

theorem ofBool_bne_zero (c : Bool) : (BitVec.ofBool c != 0#1) = c := by
  cases c <;> rfl

theorem aluOp_ofBv_toBv (op : AluOp) : AluOp.ofBv op.toBv = op := by
  cases op <;> rfl

theorem branchOp_ofBv_toBv (op : BranchOp) : BranchOp.ofBv op.toBv = op := by
  cases op <;> rfl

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
  · have hpos : idx.toNat ≠ 0 := fun hz =>
      hidx (BitVec.eq_of_toNat_eq (by simpa using hz))
    have h0ne : (0 : Nat) ≠ idx.toNat := fun h => hpos h.symm
    simp [writeReg, h0ne]

theorem writeReg_read_self (regs : Fin 32 → BitVec 32) (idx : BitVec 5) (v : BitVec 32)
    (hidx : idx ≠ 0#5) :
    readReg (writeReg regs idx v) idx = v := by
  have hbeq : (idx == 0#5) = false := beq_false_of_ne hidx
  have hbne : (idx != 0#5) = true := bne_iff_ne.mpr hidx
  simp [readReg, writeReg, hbeq, hbne]

theorem writeReg_read_other (regs : Fin 32 → BitVec 32) (idx j : BitVec 5) (v : BitVec 32)
    (hneq : j ≠ idx) :
    readReg (writeReg regs idx v) j = readReg regs j := by
  by_cases hj : j = 0#5
  · subst hj; rfl
  · have hj0 : (j == 0#5) = false := beq_false_of_ne hj
    have hv : j.toNat ≠ idx.toNat := fun h =>
      hneq (BitVec.eq_of_toNat_eq h)
    simp [readReg, writeReg, hj0, hv]

theorem Rv32iState.init_wf : Rv32iState.init.wf := rfl

theorem Rv32iState.step_preserves_wf {s : Rv32iState} (hwf : s.wf) (instr : BitVec 32) :
    (s.step instr).1.wf := by
  dsimp [Rv32iState.wf, Rv32iState.x0Zero, Rv32iState.step] at hwf ⊢
  split
  · simpa [writeReg_zero] using hwf
  · exact hwf

theorem Rv32iState.stepWithRst_preserves_wf {s : Rv32iState} (hwf : s.wf) (rst : Bool)
    (instr : BitVec 32) :
    (s.stepWithRst rst instr).1.wf := by
  cases rst
  · simpa [Rv32iState.stepWithRst] using Rv32iState.step_preserves_wf hwf instr
  · exact Rv32iState.init_wf

theorem Rv32iState.runTrace_preserves_wf {s0 : Rv32iState} (hwf : s0.wf)
    (trace : List (Bool × BitVec 32)) :
    (Rv32iState.runTrace s0 trace).1.wf := by
  induction trace generalizing s0 with
  | nil => exact hwf
  | cons hd tl ih =>
      rcases hd with ⟨rst, instr⟩
      dsimp [Rv32iState.runTrace]
      exact ih (Rv32iState.stepWithRst_preserves_wf hwf rst instr)

private theorem extract_append_eq_lo {n m : Nat} (x : BitVec n) (y : BitVec m) :
    BitVec.extractLsb' 0 m (x ++ y) = y := by
  ext i hi
  simp [BitVec.getLsbD_append, hi]

private theorem extract_append_hi {n m s l : Nat} (h : m ≤ s) (x : BitVec n) (y : BitVec m) :
    BitVec.extractLsb' s l (x ++ y) = BitVec.extractLsb' (s - m) l x := by
  ext i hi
  have hn : ¬(s + i < m) := by omega
  simp [BitVec.getElem_extractLsb', BitVec.getLsbD_append, hn,
    show s + i - m = (s - m) + i by omega]

private theorem extract_self {n : Nat} (x : BitVec n) :
    BitVec.extractLsb' 0 n x = x := by
  ext i hi
  simp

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

end LeanQbe.T.Examples.Quartz.Examples.Rv32iSpec
