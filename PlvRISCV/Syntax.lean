module

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# MIT PLV `riscv-coq` Syntax (`Spec/Decode.v`, `Spec/Machine.v`)

Faithful Lean 4 translation of the instruction AST and machine enumerations from
`github.com/mit-plv/riscv-coq` (`src/riscv/Spec/Decode.v` and `src/riscv/Spec/Machine.v`).
-/

@[expose] public section

namespace PlvRISCV

/-- Register index (`Register := Z` in `Decode.v`, restricted to `0..31` in execution). -/
abbrev Register := Int

/-- Machine integer (`MachineInt := Z` in `Utility.v`). -/
abbrev MachineInt := Int

/-- Supported ISA variants (`InstructionSet` in `Decode.v`). -/
inductive InstructionSet
  | RV32I | RV32IM | RV32IA | RV32IMA | RV32IF | RV32IMF | RV32IAF | RV32IMAF
  | RV64I | RV64IM | RV64IA | RV64IMA | RV64IF | RV64IMF | RV64IAF | RV64IMAF
  deriving DecidableEq, Repr, Inhabited

/-- Privilege modes (`PrivMode` in `Machine.v`). -/
inductive PrivMode
  | User
  | Supervisor
  | Machine
  deriving DecidableEq, Repr, Inhabited

/-- Memory access type (`AccessType` in `Machine.v`). -/
inductive AccessType
  | Instr
  | Load
  | Store
  deriving DecidableEq, Repr, Inhabited

/-- Memory source type (`SourceType` in `Machine.v`). -/
inductive SourceType
  | VirtualMemory
  | Fetch
  | Execute
  deriving DecidableEq, Repr, Inhabited

/-- Base RV32I/RV64I instructions (`InstructionI` in `Decode.v`). -/
inductive InstructionI
  | Lb (rd rs1 : Register) (oimm12 : MachineInt)
  | Lh (rd rs1 : Register) (oimm12 : MachineInt)
  | Lw (rd rs1 : Register) (oimm12 : MachineInt)
  | Lbu (rd rs1 : Register) (oimm12 : MachineInt)
  | Lhu (rd rs1 : Register) (oimm12 : MachineInt)
  | Fence (pred succ : MachineInt)
  | Fence_i
  | Addi (rd rs1 : Register) (imm12 : MachineInt)
  | Slli (rd rs1 : Register) (shamt6 : Int)
  | Slti (rd rs1 : Register) (imm12 : MachineInt)
  | Sltiu (rd rs1 : Register) (imm12 : MachineInt)
  | Xori (rd rs1 : Register) (imm12 : MachineInt)
  | Ori (rd rs1 : Register) (imm12 : MachineInt)
  | Andi (rd rs1 : Register) (imm12 : MachineInt)
  | Srli (rd rs1 : Register) (shamt6 : Int)
  | Srai (rd rs1 : Register) (shamt6 : Int)
  | Auipc (rd : Register) (oimm20 : MachineInt)
  | Sb (rs1 rs2 : Register) (simm12 : MachineInt)
  | Sh (rs1 rs2 : Register) (simm12 : MachineInt)
  | Sw (rs1 rs2 : Register) (simm12 : MachineInt)
  | Add (rd rs1 rs2 : Register)
  | Sub (rd rs1 rs2 : Register)
  | Sll (rd rs1 rs2 : Register)
  | Slt (rd rs1 rs2 : Register)
  | Sltu (rd rs1 rs2 : Register)
  | Xor (rd rs1 rs2 : Register)
  | Srl (rd rs1 rs2 : Register)
  | Sra (rd rs1 rs2 : Register)
  | Or (rd rs1 rs2 : Register)
  | And (rd rs1 rs2 : Register)
  | Lui (rd : Register) (imm20 : MachineInt)
  | Beq (rs1 rs2 : Register) (sbimm12 : MachineInt)
  | Bne (rs1 rs2 : Register) (sbimm12 : MachineInt)
  | Blt (rs1 rs2 : Register) (sbimm12 : MachineInt)
  | Bge (rs1 rs2 : Register) (sbimm12 : MachineInt)
  | Bltu (rs1 rs2 : Register) (sbimm12 : MachineInt)
  | Bgeu (rs1 rs2 : Register) (sbimm12 : MachineInt)
  | Jalr (rd rs1 : Register) (oimm12 : MachineInt)
  | Jal (rd : Register) (jimm20 : MachineInt)
  | InvalidI
  deriving DecidableEq, Repr, Inhabited

/-- RV64I-only 64-bit & 32-bit word instructions (`InstructionI64` in `Decode.v`). -/
inductive InstructionI64
  | Ld (rd rs1 : Register) (oimm12 : MachineInt)
  | Lwu (rd rs1 : Register) (oimm12 : MachineInt)
  | Addiw (rd rs1 : Register) (imm12 : MachineInt)
  | Slliw (rd rs1 : Register) (shamt5 : Int)
  | Srliw (rd rs1 : Register) (shamt5 : Int)
  | Sraiw (rd rs1 : Register) (shamt5 : Int)
  | Sd (rs1 rs2 : Register) (simm12 : MachineInt)
  | Addw (rd rs1 rs2 : Register)
  | Subw (rd rs1 rs2 : Register)
  | Sllw (rd rs1 rs2 : Register)
  | Srlw (rd rs1 rs2 : Register)
  | Sraw (rd rs1 rs2 : Register)
  | InvalidI64
  deriving DecidableEq, Repr, Inhabited

/-- M-extension instructions (`InstructionM` in `Decode.v`). -/
inductive InstructionM
  | Mul (rd rs1 rs2 : Register)
  | Mulh (rd rs1 rs2 : Register)
  | Mulhsu (rd rs1 rs2 : Register)
  | Mulhu (rd rs1 rs2 : Register)
  | Div (rd rs1 rs2 : Register)
  | Divu (rd rs1 rs2 : Register)
  | Rem (rd rs1 rs2 : Register)
  | Remu (rd rs1 rs2 : Register)
  | InvalidM
  deriving DecidableEq, Repr, Inhabited

/-- RV64M 32-bit word instructions (`InstructionM64` in `Decode.v`). -/
inductive InstructionM64
  | Mulw (rd rs1 rs2 : Register)
  | Divw (rd rs1 rs2 : Register)
  | Divuw (rd rs1 rs2 : Register)
  | Remw (rd rs1 rs2 : Register)
  | Remuw (rd rs1 rs2 : Register)
  | InvalidM64
  deriving DecidableEq, Repr, Inhabited

/-- Top-level decoded instruction (`Instruction` in `Decode.v`, IM64 core + invalid). -/
inductive Instruction
  | IInstruction (i : InstructionI)
  | MInstruction (i : InstructionM)
  | I64Instruction (i : InstructionI64)
  | M64Instruction (i : InstructionM64)
  | InvalidInstruction (raw : Int)
  deriving DecidableEq, Repr, Inhabited

end PlvRISCV
