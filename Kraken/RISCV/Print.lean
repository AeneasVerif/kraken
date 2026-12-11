module

public import Kraken.RISCV.Syntax
meta import Kraken.RISCV.Syntax

@[expose] public section
/-!
# RISC-V printer
Prints Kraken RISC-V syntax in the canonical GNU RISC-V assembly dialect accepted by
`riscv64-linux-gnu-as` and `Kraken.RISCV.Parser`.
-/
namespace Kraken.RISCV.Print

def reg (r : Reg) : String :=
  s!"x{r.toNat}"

def constRaw : ConstExpr → String
  | .label l => l
  | .int64 i => toString i
  | .hi20 e => s!"%hi({constRaw e})"
  | .lo12 e => s!"%lo({constRaw e})"
  | .before_current_instruction | .after_current_instruction => "."
  | .add a b => s!"({constRaw a} + {constRaw b})"
  | .sub a b => s!"({constRaw a} - {constRaw b})"

def mem (m : MemExpr) : String :=
  s!"{constRaw m.offset}({reg m.base})"

/-- Format a 4-bit `fence` predecessor/successor mask as an `iorw` subset string, or `"0"` when
    empty (`0#4`). Note: `"0"` round-trips through `Kraken.RISCV.Parser`, whereas GNU `as`/Clang
    only accept nonzero `iorw` masks on `fence` (use `pause` for `FENCE 0x1#4 0x0#4`). -/
def fenceBits (b : BitVec 4) : String :=
  let s :=
    (if b.getLsbD 3 then "i" else "") ++
    (if b.getLsbD 2 then "o" else "") ++
    (if b.getLsbD 1 then "r" else "") ++
    (if b.getLsbD 0 then "w" else "")
  if s.isEmpty then "0" else s

def operation (op : Operation) : String :=
  let two (mn a b : String) := s!"{mn} {a}, {b}"
  let three (mn a b c : String) := s!"{mn} {a}, {b}, {c}"
  match op with
  -- Upper immediates
  | .LUI rd imm => two "lui" (reg rd) (constRaw imm)
  | .AUIPC rd imm => two "auipc" (reg rd) (constRaw imm)
  -- Unconditional jumps
  | .JAL rd target => two "jal" (reg rd) (constRaw target)
  | .JALR rd rs1 offset => two "jalr" (reg rd) (mem { base := rs1, offset })
  -- Conditional branches
  | .BEQ rs1 rs2 target => three "beq" (reg rs1) (reg rs2) (constRaw target)
  | .BNE rs1 rs2 target => three "bne" (reg rs1) (reg rs2) (constRaw target)
  | .BLT rs1 rs2 target => three "blt" (reg rs1) (reg rs2) (constRaw target)
  | .BGE rs1 rs2 target => three "bge" (reg rs1) (reg rs2) (constRaw target)
  | .BLTU rs1 rs2 target => three "bltu" (reg rs1) (reg rs2) (constRaw target)
  | .BGEU rs1 rs2 target => three "bgeu" (reg rs1) (reg rs2) (constRaw target)
  -- Loads
  | .LB rd src => two "lb" (reg rd) (mem src)
  | .LH rd src => two "lh" (reg rd) (mem src)
  | .LW rd src => two "lw" (reg rd) (mem src)
  | .LD rd src => two "ld" (reg rd) (mem src)
  | .LBU rd src => two "lbu" (reg rd) (mem src)
  | .LHU rd src => two "lhu" (reg rd) (mem src)
  | .LWU rd src => two "lwu" (reg rd) (mem src)
  -- Stores
  | .SB rs2 dst => two "sb" (reg rs2) (mem dst)
  | .SH rs2 dst => two "sh" (reg rs2) (mem dst)
  | .SW rs2 dst => two "sw" (reg rs2) (mem dst)
  | .SD rs2 dst => two "sd" (reg rs2) (mem dst)
  -- Integer register-immediate
  | .ADDI rd rs1 imm => three "addi" (reg rd) (reg rs1) (constRaw imm)
  | .SLTI rd rs1 imm => three "slti" (reg rd) (reg rs1) (constRaw imm)
  | .SLTIU rd rs1 imm => three "sltiu" (reg rd) (reg rs1) (constRaw imm)
  | .XORI rd rs1 imm => three "xori" (reg rd) (reg rs1) (constRaw imm)
  | .ORI rd rs1 imm => three "ori" (reg rd) (reg rs1) (constRaw imm)
  | .ANDI rd rs1 imm => three "andi" (reg rd) (reg rs1) (constRaw imm)
  | .SLLI rd rs1 shamt => three "slli" (reg rd) (reg rs1) (toString shamt)
  | .SRLI rd rs1 shamt => three "srli" (reg rd) (reg rs1) (toString shamt)
  | .SRAI rd rs1 shamt => three "srai" (reg rd) (reg rs1) (toString shamt)
  -- Integer register-immediate 32-bit (RV64I only)
  | .ADDIW rd rs1 imm => three "addiw" (reg rd) (reg rs1) (constRaw imm)
  | .SLLIW rd rs1 shamt => three "slliw" (reg rd) (reg rs1) (toString shamt)
  | .SRLIW rd rs1 shamt => three "srliw" (reg rd) (reg rs1) (toString shamt)
  | .SRAIW rd rs1 shamt => three "sraiw" (reg rd) (reg rs1) (toString shamt)
  -- Integer register-register
  | .ADD rd rs1 rs2 => three "add" (reg rd) (reg rs1) (reg rs2)
  | .SUB rd rs1 rs2 => three "sub" (reg rd) (reg rs1) (reg rs2)
  | .SLL rd rs1 rs2 => three "sll" (reg rd) (reg rs1) (reg rs2)
  | .SLT rd rs1 rs2 => three "slt" (reg rd) (reg rs1) (reg rs2)
  | .SLTU rd rs1 rs2 => three "sltu" (reg rd) (reg rs1) (reg rs2)
  | .XOR rd rs1 rs2 => three "xor" (reg rd) (reg rs1) (reg rs2)
  | .SRL rd rs1 rs2 => three "srl" (reg rd) (reg rs1) (reg rs2)
  | .SRA rd rs1 rs2 => three "sra" (reg rd) (reg rs1) (reg rs2)
  | .OR rd rs1 rs2 => three "or" (reg rd) (reg rs1) (reg rs2)
  | .AND rd rs1 rs2 => three "and" (reg rd) (reg rs1) (reg rs2)
  -- Integer register-register 32-bit (RV64I only)
  | .ADDW rd rs1 rs2 => three "addw" (reg rd) (reg rs1) (reg rs2)
  | .SUBW rd rs1 rs2 => three "subw" (reg rd) (reg rs1) (reg rs2)
  | .SLLW rd rs1 rs2 => three "sllw" (reg rd) (reg rs1) (reg rs2)
  | .SRLW rd rs1 rs2 => three "srlw" (reg rd) (reg rs1) (reg rs2)
  | .SRAW rd rs1 rs2 => three "sraw" (reg rd) (reg rs1) (reg rs2)
  -- M extension: multiply and divide
  | .MUL rd rs1 rs2 => three "mul" (reg rd) (reg rs1) (reg rs2)
  | .MULH rd rs1 rs2 => three "mulh" (reg rd) (reg rs1) (reg rs2)
  | .MULHSU rd rs1 rs2 => three "mulhsu" (reg rd) (reg rs1) (reg rs2)
  | .MULHU rd rs1 rs2 => three "mulhu" (reg rd) (reg rs1) (reg rs2)
  | .DIV rd rs1 rs2 => three "div" (reg rd) (reg rs1) (reg rs2)
  | .DIVU rd rs1 rs2 => three "divu" (reg rd) (reg rs1) (reg rs2)
  | .REM rd rs1 rs2 => three "rem" (reg rd) (reg rs1) (reg rs2)
  | .REMU rd rs1 rs2 => three "remu" (reg rd) (reg rs1) (reg rs2)
  -- M extension 32-bit (RV64M only)
  | .MULW rd rs1 rs2 => three "mulw" (reg rd) (reg rs1) (reg rs2)
  | .DIVW rd rs1 rs2 => three "divw" (reg rd) (reg rs1) (reg rs2)
  | .DIVUW rd rs1 rs2 => three "divuw" (reg rd) (reg rs1) (reg rs2)
  | .REMW rd rs1 rs2 => three "remw" (reg rd) (reg rs1) (reg rs2)
  | .REMUW rd rs1 rs2 => three "remuw" (reg rd) (reg rs1) (reg rs2)
  -- Memory ordering and environment
  | .FENCE pred succ => two "fence" (fenceBits pred) (fenceBits succ)
  | .FENCE_I => "fence.i"
  | .ECALL => "ecall"
  | .EBREAK => "ebreak"
  -- A extension (32-bit word atomics)
  | .LR_W rd rs1 => two "lr.w" (reg rd) s!"({reg rs1})"
  | .SC_W rd rs1 rs2 => three "sc.w" (reg rd) (reg rs2) s!"({reg rs1})"
  | .AMO_W amo rd rs1 rs2 =>
    let mn := match amo with
      | .swap => "amoswap.w" | .add => "amoadd.w" | .xor => "amoxor.w"
      | .and => "amoand.w" | .or => "amoor.w" | .min => "amomin.w"
      | .max => "amomax.w" | .minu => "amominu.w" | .maxu => "amomaxu.w"
    three mn (reg rd) (reg rs2) s!"({reg rs1})"
  -- Zicsr extension
  | .CSRRW rd rs1 csr => three "csrrw" (reg rd) (toString csr.toNat) (reg rs1)
  | .CSRRS rd rs1 csr => three "csrrs" (reg rd) (toString csr.toNat) (reg rs1)
  | .CSRRC rd rs1 csr => three "csrrc" (reg rd) (toString csr.toNat) (reg rs1)
  | .CSRRWI rd uimm csr => three "csrrwi" (reg rd) (toString csr.toNat) (toString uimm)
  | .CSRRSI rd uimm csr => three "csrrsi" (reg rd) (toString csr.toNat) (toString uimm)
  | .CSRRCI rd uimm csr => three "csrrci" (reg rd) (toString csr.toNat) (toString uimm)
  -- Machine-mode privileged & Bao1x cache-management
  | .MRET => "mret"
  | .WFI => "wfi"
  | .CFLUSH_D_L1 => "cflush.d.l1"

def instr (i : Instr) : String := operation i.op

/-- The assembler directive for a data word of `bytes` bytes, in the GNU RISC-V spelling.
Sizes without a dedicated directive use the GNU `.<n>byte` spelling. -/
def dataWordDirective : Nat → String
  | 1 => ".byte" | 2 => ".half" | 4 => ".word" | 8 => ".dword"
  | n => s!".{n}byte"

def directive : Directive → String
  | .instr i => instr i
  | .label l => s!"{l}:"
  | .byteArray bs => ".byte " ++ ", ".intercalate (bs.toList.map toString)
  | .word n e => s!"{dataWordDirective n} {constRaw e}"

end Kraken.RISCV.Print

namespace Kraken.RISCV

instance : ToString Instr := ⟨Print.instr⟩
instance : ToString Directive := ⟨Print.directive⟩

/-- Print a program in RISC-V assembly syntax, one directive per line. -/
def print (p : Program) : String :=
  "\n".intercalate (p.map Print.directive)

end Kraken.RISCV

end

section
open Kraken.RISCV Kraken.RISCV.Print

#guard operation (.ADDI .x1 .x2 42) == "addi x1, x2, 42"
#guard operation (.LW .x10 { base := .x2, offset := 8 }) == "lw x10, 8(x2)"
#guard operation (.SW .x10 { base := .x2 }) == "sw x10, 0(x2)"
#guard operation (.JAL .x1 "target") == "jal x1, target"
#guard operation (.JALR .x0 .x1 0) == "jalr x0, 0(x1)"
#guard operation (.BEQ .x1 .x2 "target") == "beq x1, x2, target"
#guard operation (.FENCE 0xF#4 0xF#4) == "fence iorw, iorw"
#guard operation (.FENCE 0x3#4 0x0#4) == "fence rw, 0"
#guard operation .FENCE_I == "fence.i"
#guard operation .ECALL == "ecall"
#guard operation .EBREAK == "ebreak"
#guard constRaw (.hi20 (.label "sym")) == "%hi(sym)"
#guard constRaw (.lo12 (.label "sym")) == "%lo(sym)"
#guard constRaw (.add (.label "a") (.sub .before_current_instruction (.int64 4))) == "(a + (. - 4))"
#guard print [.label "main", .instr ⟨.ADDI .x1 .x0 1⟩, .word 4 (.label "main")] ==
  "main:\naddi x1, x0, 1\n.word main"

end
