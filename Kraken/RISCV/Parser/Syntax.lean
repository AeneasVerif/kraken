module

public import Kraken.Parser
public meta import Kraken.Parser

open Lean Kraken.Parser

namespace Kraken.RISCV.Parser

-- ============================================================================
-- Operand Syntax Categories & Productions
-- ============================================================================

/-- RISC-V general-purpose register (`x0`..`x31` and ABI aliases `zero`, `ra`, `sp`, `gp`, `tp`,
    `t0`..`t6`, `s0`..`s11`, `fp`, `a0`..`a7`). -/
declare_syntax_cat riscv_reg (behavior := both)

declare_affixes xreg_idx
  | "0"  | "1"  | "2"  | "3"  | "4"  | "5"  | "6"  | "7"
  | "8"  | "9"  | "10" | "11" | "12" | "13" | "14" | "15"
  | "16" | "17" | "18" | "19" | "20" | "21" | "22" | "23"
  | "24" | "25" | "26" | "27" | "28" | "29" | "30" | "31"

declare_affixes t_idx
  | "0" | "1" | "2" | "3" | "4" | "5" | "6"

declare_affixes s_idx
  | "0" | "1" | "2" | "3" | "4" | "5"
  | "6" | "7" | "8" | "9" | "10" | "11"

declare_affixes a_idx
  | "0" | "1" | "2" | "3" | "4" | "5" | "6" | "7"

/-- General-purpose register (`x0`..`x31`). -/
syntax_affixed (suffixes := xreg_idx) "x" : riscv_reg
/-- Temporary register (`t0`..`t2` = `x5`..`x7`, `t3`..`t6` = `x28`..`x31`). -/
syntax_affixed (suffixes := t_idx) "t" : riscv_reg
/-- Saved register (`s0`..`s1` = `x8`..`x9`, `s2`..`s11` = `x18`..`x27`). -/
syntax_affixed (suffixes := s_idx) "s" : riscv_reg
/-- Function argument / return value register (`a0`..`a7` = `x10`..`x17`). -/
syntax_affixed (suffixes := a_idx) "a" : riscv_reg
/-- Hardwired zero register (`x0`). -/
syntax &"zero" : riscv_reg
/-- Return address register (`x1`). -/
syntax &"ra" : riscv_reg
/-- Stack pointer register (`x2`). -/
syntax &"sp" : riscv_reg
/-- Global pointer register (`x3`). -/
syntax &"gp" : riscv_reg
/-- Thread pointer register (`x4`). -/
syntax &"tp" : riscv_reg
/-- Frame pointer register (alias of `s0` / `x8`). -/
syntax &"fp" : riscv_reg
/-- Antiquotation of a register (`Kraken.RISCV.Reg`). -/
syntax "❰" term "❱" : riscv_reg

/-- RISC-V assembly identifier other than a register name (`main`, `.LBB0_1`, `aa.1.aa.1`,
    `.L.str.1.llvm.12345`, `a0.1`, `sp.save`). Dotted identifiers starting with a register name
    (such as `a0.1` or `sp.save`) are permitted as identifiers without interfering with register
    parsing. -/
declare_syntax_cat riscv_ident
syntax (name := riscv_ident__) notFollowedBy(riscv_reg notFollowedBy(noWs ".")) asmIdentToken : riscv_ident

/-- RISC-V label, declared (`main:`) or referred to by a relocation (`%hi(main)`, `%lo(main)`). -/
declare_syntax_cat riscv_label
syntax riscv_ident : riscv_label
/-- Antiquotation of a label (`Kraken.RISCV.Label`). -/
syntax "❰" term "❱" : riscv_label

/-- RISC-V integer literal with optional sign (`16`, `-8`, `+8`, `0x10`). -/
declare_syntax_cat riscv_int
syntax num : riscv_int
syntax "-" num : riscv_int
syntax "+" num : riscv_int

/-- RISC-V integer immediate (`16`, `-8`, `0x10`, or `#❰t❱` antiquotation for `Nat` shift amounts
    or `Int64` immediates). -/
declare_syntax_cat riscv_imm
syntax riscv_int : riscv_imm
/-- Antiquotation of an integer immediate (`Nat` for shift amounts, `Int64` otherwise). -/
syntax "#" "❰" term "❱" : riscv_imm

/-- RISC-V constant expression: integer immediate, relocation modifier applied to a label
    (`%hi(sym)`, `%lo(sym)`), symbol identifier, or `❰t❱` antiquotation (`ConstExpr`). -/
declare_syntax_cat riscv_const
syntax riscv_imm : riscv_const
syntax "%" noWs riscv_ident "(" riscv_label ")" : riscv_const
syntax riscv_ident : riscv_const
/-- Antiquotation of a constant expression (`Kraken.RISCV.ConstExpr`, into which `Label` and
    `Int64` coerce). -/
syntax "❰" term "❱" : riscv_const

/-- RISC-V memory addressing operand (`offset(base)`, `(base)`, or `❰t❱` antiquotation). -/
declare_syntax_cat riscv_mem
syntax (riscv_const)? "(" riscv_reg ")" : riscv_mem
/-- Antiquotation of a memory operand (`Kraken.RISCV.MemExpr`). -/
syntax "❰" term "❱" : riscv_mem

/-- RISC-V `fence` predecessor/successor ordering specification (non-empty `iorw` subset, 4-bit
    integer `0..15`, or `❰t❱` antiquotation for `BitVec 4`). -/
declare_syntax_cat riscv_fence_bits
syntax riscv_ident : riscv_fence_bits
syntax num : riscv_fence_bits
/-- Antiquotation of fence ordering bits (`BitVec 4`). -/
syntax "❰" term "❱" : riscv_fence_bits

-- ============================================================================
-- Instruction Mnemonic Categories
-- ============================================================================

/-- Upper-immediate mnemonics taking `(rd, imm)`. -/
declare_syntax_cat riscv_u_op (behavior := both)
/-- Load upper immediate (`rd ← sext(imm[19:0] << 12)`). -/
syntax &"lui" : riscv_u_op
/-- Add upper immediate to PC (`rd ← pc + sext(imm[19:0] << 12)`). -/
syntax &"auipc" : riscv_u_op

/-- Two-register conditional branch mnemonics taking `(rs1, rs2, target)`. -/
declare_syntax_cat riscv_branch_op (behavior := both)
/-- Branch if equal (`rs1 == rs2`). -/
syntax &"beq" : riscv_branch_op
/-- Branch if not equal (`rs1 != rs2`). -/
syntax &"bne" : riscv_branch_op
/-- Branch if less than, signed (`rs1 <s rs2`). -/
syntax &"blt" : riscv_branch_op
/-- Branch if greater than or equal, signed (`rs1 >=s rs2`). -/
syntax &"bge" : riscv_branch_op
/-- Branch if less than, unsigned (`rs1 <u rs2`). -/
syntax &"bltu" : riscv_branch_op
/-- Branch if greater than or equal, unsigned (`rs1 >=u rs2`). -/
syntax &"bgeu" : riscv_branch_op
/-- Pseudo-instruction: branch if greater than, signed (`blt rs2, rs1, target`). -/
syntax &"bgt" : riscv_branch_op
/-- Pseudo-instruction: branch if less than or equal, signed (`bge rs2, rs1, target`). -/
syntax &"ble" : riscv_branch_op
/-- Pseudo-instruction: branch if greater than, unsigned (`bltu rs2, rs1, target`). -/
syntax &"bgtu" : riscv_branch_op
/-- Pseudo-instruction: branch if less than or equal, unsigned (`bgeu rs2, rs1, target`). -/
syntax &"bleu" : riscv_branch_op

/-- Zero-comparing conditional branch pseudo-instruction mnemonics taking `(rs, target)`. -/
declare_syntax_cat riscv_branchz_op (behavior := both)
/-- Pseudo-instruction: branch if equal to zero (`beq rs, x0, target`). -/
syntax &"beqz" : riscv_branchz_op
/-- Pseudo-instruction: branch if not equal to zero (`bne rs, x0, target`). -/
syntax &"bnez" : riscv_branchz_op
/-- Pseudo-instruction: branch if less than or equal to zero (`bge x0, rs, target`). -/
syntax &"blez" : riscv_branchz_op
/-- Pseudo-instruction: branch if greater than or equal to zero (`bge rs, x0, target`). -/
syntax &"bgez" : riscv_branchz_op
/-- Pseudo-instruction: branch if less than zero (`blt rs, x0, target`). -/
syntax &"bltz" : riscv_branchz_op
/-- Pseudo-instruction: branch if greater than zero (`blt x0, rs, target`). -/
syntax &"bgtz" : riscv_branchz_op

/-- Load mnemonics taking `(rd, mem)`. -/
declare_syntax_cat riscv_load_op (behavior := both)
/-- Load signed byte. -/
syntax &"lb" : riscv_load_op
/-- Load signed halfword. -/
syntax &"lh" : riscv_load_op
/-- Load signed word. -/
syntax &"lw" : riscv_load_op
/-- Load doubleword (RV64I). -/
syntax &"ld" : riscv_load_op
/-- Load unsigned byte. -/
syntax &"lbu" : riscv_load_op
/-- Load unsigned halfword. -/
syntax &"lhu" : riscv_load_op
/-- Load unsigned word (RV64I). -/
syntax &"lwu" : riscv_load_op

/-- Store mnemonics taking `(rs2, mem)`. -/
declare_syntax_cat riscv_store_op (behavior := both)
/-- Store byte. -/
syntax &"sb" : riscv_store_op
/-- Store halfword. -/
syntax &"sh" : riscv_store_op
/-- Store word. -/
syntax &"sw" : riscv_store_op
/-- Store doubleword (RV64I). -/
syntax &"sd" : riscv_store_op

/-- Integer register-immediate ALU mnemonics taking `(rd, rs1, const)`. -/
declare_syntax_cat riscv_alu_imm_op (behavior := both)
/-- Add immediate. -/
syntax &"addi" : riscv_alu_imm_op
/-- Set if less than immediate, signed. -/
syntax &"slti" : riscv_alu_imm_op
/-- Set if less than immediate, unsigned. -/
syntax &"sltiu" : riscv_alu_imm_op
/-- Bitwise XOR immediate. -/
syntax &"xori" : riscv_alu_imm_op
/-- Bitwise OR immediate. -/
syntax &"ori" : riscv_alu_imm_op
/-- Bitwise AND immediate. -/
syntax &"andi" : riscv_alu_imm_op
/-- Add 32-bit word immediate, sign-extended (RV64I). -/
syntax &"addiw" : riscv_alu_imm_op

/-- Immediate shift mnemonics taking `(rd, rs1, shamt)`. -/
declare_syntax_cat riscv_shift_imm_op (behavior := both)
/-- Shift left logical immediate. -/
syntax &"slli" : riscv_shift_imm_op
/-- Shift right logical immediate. -/
syntax &"srli" : riscv_shift_imm_op
/-- Shift right arithmetic immediate. -/
syntax &"srai" : riscv_shift_imm_op
/-- Shift left logical 32-bit word immediate (RV64I). -/
syntax &"slliw" : riscv_shift_imm_op
/-- Shift right logical 32-bit word immediate (RV64I). -/
syntax &"srliw" : riscv_shift_imm_op
/-- Shift right arithmetic 32-bit word immediate (RV64I). -/
syntax &"sraiw" : riscv_shift_imm_op
/-- Rotate right immediate (Zbb). -/
syntax &"rori" : riscv_shift_imm_op
/-- Single-bit clear immediate (Zbs). -/
syntax &"bclri" : riscv_shift_imm_op
/-- Single-bit extract immediate (Zbs). -/
syntax &"bexti" : riscv_shift_imm_op
/-- Single-bit invert immediate (Zbs). -/
syntax &"binvi" : riscv_shift_imm_op
/-- Single-bit set immediate (Zbs). -/
syntax &"bseti" : riscv_shift_imm_op

/-- Three-register ALU and M-extension mnemonics taking `(rd, rs1, rs2)`. -/
declare_syntax_cat riscv_rrr_op (behavior := both)
/-- Add. -/
syntax &"add" : riscv_rrr_op
/-- Subtract. -/
syntax &"sub" : riscv_rrr_op
/-- Shift left logical. -/
syntax &"sll" : riscv_rrr_op
/-- Set if less than, signed. -/
syntax &"slt" : riscv_rrr_op
/-- Set if less than, unsigned. -/
syntax &"sltu" : riscv_rrr_op
/-- Bitwise XOR. -/
syntax &"xor" : riscv_rrr_op
/-- Shift right logical. -/
syntax &"srl" : riscv_rrr_op
/-- Shift right arithmetic. -/
syntax &"sra" : riscv_rrr_op
/-- Bitwise OR. -/
syntax &"or" : riscv_rrr_op
/-- Bitwise AND. -/
syntax &"and" : riscv_rrr_op
/-- Add 32-bit word, sign-extended (RV64I). -/
syntax &"addw" : riscv_rrr_op
/-- Subtract 32-bit word, sign-extended (RV64I). -/
syntax &"subw" : riscv_rrr_op
/-- Shift left logical 32-bit word (RV64I). -/
syntax &"sllw" : riscv_rrr_op
/-- Shift right logical 32-bit word (RV64I). -/
syntax &"srlw" : riscv_rrr_op
/-- Shift right arithmetic 32-bit word (RV64I). -/
syntax &"sraw" : riscv_rrr_op
/-- Multiply low bits (M extension). -/
syntax &"mul" : riscv_rrr_op
/-- Multiply high signed × signed (M extension). -/
syntax &"mulh" : riscv_rrr_op
/-- Multiply high signed × unsigned (M extension). -/
syntax &"mulhsu" : riscv_rrr_op
/-- Multiply high unsigned × unsigned (M extension). -/
syntax &"mulhu" : riscv_rrr_op
/-- Signed division (M extension). -/
syntax &"div" : riscv_rrr_op
/-- Unsigned division (M extension). -/
syntax &"divu" : riscv_rrr_op
/-- Signed remainder (M extension). -/
syntax &"rem" : riscv_rrr_op
/-- Unsigned remainder (M extension). -/
syntax &"remu" : riscv_rrr_op
/-- Multiply 32-bit word, sign-extended (RV64M). -/
syntax &"mulw" : riscv_rrr_op
/-- Signed 32-bit word division, sign-extended (RV64M). -/
syntax &"divw" : riscv_rrr_op
/-- Unsigned 32-bit word division, sign-extended (RV64M). -/
syntax &"divuw" : riscv_rrr_op
/-- Signed 32-bit word remainder, sign-extended (RV64M). -/
syntax &"remw" : riscv_rrr_op
/-- Unsigned 32-bit word remainder, sign-extended (RV64M). -/
syntax &"remuw" : riscv_rrr_op
/-- Bitwise AND with negated second operand (Zbb). -/
syntax &"andn" : riscv_rrr_op
/-- Bitwise OR with negated second operand (Zbb). -/
syntax &"orn" : riscv_rrr_op
/-- Bitwise XNOR (Zbb). -/
syntax &"xnor" : riscv_rrr_op
/-- Signed maximum (Zbb). -/
syntax &"max" : riscv_rrr_op
/-- Unsigned maximum (Zbb). -/
syntax &"maxu" : riscv_rrr_op
/-- Signed minimum (Zbb). -/
syntax &"min" : riscv_rrr_op
/-- Unsigned minimum (Zbb). -/
syntax &"minu" : riscv_rrr_op
/-- Rotate left (Zbb). -/
syntax &"rol" : riscv_rrr_op
/-- Rotate right (Zbb). -/
syntax &"ror" : riscv_rrr_op
/-- Shift left by 1 and add (Zba). -/
syntax &"sh1add" : riscv_rrr_op
/-- Shift left by 2 and add (Zba). -/
syntax &"sh2add" : riscv_rrr_op
/-- Shift left by 3 and add (Zba). -/
syntax &"sh3add" : riscv_rrr_op
/-- Single-bit clear (Zbs). -/
syntax &"bclr" : riscv_rrr_op
/-- Single-bit extract (Zbs). -/
syntax &"bext" : riscv_rrr_op
/-- Single-bit invert (Zbs). -/
syntax &"binv" : riscv_rrr_op
/-- Single-bit set (Zbs). -/
syntax &"bset" : riscv_rrr_op
/-- Pack low halves of registers (Zbkb). -/
syntax &"pack" : riscv_rrr_op
/-- Pack low bytes of registers (Zbkb). -/
syntax &"packh" : riscv_rrr_op
/-- Carryless multiply low (Zbkc). -/
syntax &"clmul" : riscv_rrr_op
/-- Carryless multiply high (Zbkc). -/
syntax &"clmulh" : riscv_rrr_op
/-- Conditional zero if rs2 == 0 (Zicond). -/
syntax_affixed "czero.eqz" : riscv_rrr_op
/-- Conditional zero if rs2 != 0 (Zicond). -/
syntax_affixed "czero.nez" : riscv_rrr_op

/-- Two-register pseudo-instruction mnemonics taking `(rd, rs)`. -/
declare_syntax_cat riscv_rr_pseudo_op (behavior := both)
/-- Move register (`addi rd, rs, 0`). -/
syntax &"mv" : riscv_rr_pseudo_op
/-- Bitwise NOT (`xori rd, rs, -1`). -/
syntax &"not" : riscv_rr_pseudo_op
/-- Two's-complement negate (`sub rd, x0, rs`). -/
syntax &"neg" : riscv_rr_pseudo_op
/-- Two's-complement 32-bit word negate (`subw rd, x0, rs`, RV64I). -/
syntax &"negw" : riscv_rr_pseudo_op
/-- Sign-extend 32-bit word to 64 bits (`addiw rd, rs, 0`, RV64I). -/
syntax_affixed "sext.w" : riscv_rr_pseudo_op
/-- Set if equal to zero (`sltiu rd, rs, 1`). -/
syntax &"seqz" : riscv_rr_pseudo_op
/-- Set if not equal to zero (`sltu rd, x0, rs`). -/
syntax &"snez" : riscv_rr_pseudo_op
/-- Set if less than zero (`slt rd, rs, x0`). -/
syntax &"sltz" : riscv_rr_pseudo_op
/-- Set if greater than zero (`slt rd, x0, rs`). -/
syntax &"sgtz" : riscv_rr_pseudo_op
/-- Count leading zeros (Zbb). -/
syntax &"clz" : riscv_rr_pseudo_op
/-- Count trailing zeros (Zbb). -/
syntax &"ctz" : riscv_rr_pseudo_op
/-- Population count (Zbb). -/
syntax &"cpop" : riscv_rr_pseudo_op
/-- Sign-extend byte (Zbb). -/
syntax_affixed "sext.b" : riscv_rr_pseudo_op
/-- Sign-extend halfword (Zbb). -/
syntax_affixed "sext.h" : riscv_rr_pseudo_op
/-- Zero-extend halfword (Zbb). -/
syntax_affixed "zext.h" : riscv_rr_pseudo_op
/-- Bitwise OR-combine byte (Zbb). -/
syntax_affixed "orc.b" : riscv_rr_pseudo_op
/-- Byte-reverse (Zbb). -/
syntax &"rev8" : riscv_rr_pseudo_op
/-- Bit-reverse each byte (Zbkb). -/
syntax &"brev8" : riscv_rr_pseudo_op
/-- Bit interleave (Zbkb, RV32). -/
syntax &"zip" : riscv_rr_pseudo_op
/-- Bit deinterleave (Zbkb, RV32). -/
syntax &"unzip" : riscv_rr_pseudo_op

/-- Instruction-cache fence mnemonic (`fence.i`, Zifencei). -/
declare_syntax_cat riscv_fence_i_op (behavior := both)
/-- Synchronize instruction and data streams (Zifencei). -/
syntax_affixed "fence.i" : riscv_fence_i_op

/-- TSO memory ordering fence mnemonic (`fence.tso`, Ztso). -/
declare_syntax_cat riscv_fence_tso_op (behavior := both)
/-- Total Store Ordering fence (`FENCE 0x3#4 0x3#4`). -/
syntax_affixed "fence.tso" : riscv_fence_tso_op

/-- Load-reserved word mnemonic (`lr.w`, RV32A). -/
declare_syntax_cat riscv_lr_w_op (behavior := both)
syntax_affixed "lr.w" : riscv_lr_w_op

/-- Store-conditional word mnemonic (`sc.w`, RV32A). -/
declare_syntax_cat riscv_sc_w_op (behavior := both)
syntax_affixed "sc.w" : riscv_sc_w_op

/-- Atomic memory operation word mnemonics (`amo*.w`, RV32A). -/
declare_syntax_cat riscv_amo_w_op (behavior := both)
syntax_affixed "amoswap.w" : riscv_amo_w_op
syntax_affixed "amoadd.w" : riscv_amo_w_op
syntax_affixed "amoxor.w" : riscv_amo_w_op
syntax_affixed "amoand.w" : riscv_amo_w_op
syntax_affixed "amoor.w" : riscv_amo_w_op
syntax_affixed "amomin.w" : riscv_amo_w_op
syntax_affixed "amomax.w" : riscv_amo_w_op
syntax_affixed "amominu.w" : riscv_amo_w_op
syntax_affixed "amomaxu.w" : riscv_amo_w_op

/-- Zicsr register-operand mnemonics (`csrrw`, `csrrs`, `csrrc`). -/
declare_syntax_cat riscv_csr_reg_op (behavior := both)
syntax &"csrrw" : riscv_csr_reg_op
syntax &"csrrs" : riscv_csr_reg_op
syntax &"csrrc" : riscv_csr_reg_op

/-- Zicsr immediate-operand mnemonics (`csrrwi`, `csrrsi`, `csrrci`). -/
declare_syntax_cat riscv_csr_imm_op (behavior := both)
syntax &"csrrwi" : riscv_csr_imm_op
syntax &"csrrsi" : riscv_csr_imm_op
syntax &"csrrci" : riscv_csr_imm_op

/-- Bao1x L1 data-cache flush mnemonic (`cflush.d.l1`). -/
declare_syntax_cat riscv_cflush_op (behavior := both)
syntax_affixed "cflush.d.l1" : riscv_cflush_op

-- ============================================================================
-- Instruction, Directive & Program Syntax
-- ============================================================================

/-- RISC-V instruction statement with instruction-specific arity and operand categories.
    Note: multi-instruction pseudo-instructions such as `la` (which expands to `auipc` + `addi`)
    are intentionally not single-instruction forms; write the two instructions explicitly with
    `%hi`/`%lo` or `auipc`/`addi`. -/
declare_syntax_cat riscv_instr (behavior := both)
-- Upper immediates
syntax withPosition(riscv_u_op ppSpace lineEq riscv_reg ", " lineEq riscv_const) : riscv_instr
-- Jumps and jump pseudo-instructions
syntax withPosition(&"jal" ppSpace lineEq riscv_reg ", " lineEq riscv_const) : riscv_instr
syntax withPosition(&"jal" ppSpace lineEq riscv_const) : riscv_instr
syntax withPosition(&"jalr" ppSpace lineEq riscv_reg ", " lineEq riscv_const "(" riscv_reg ")") : riscv_instr
syntax withPosition(&"jalr" ppSpace lineEq riscv_reg ", " lineEq "(" riscv_reg ")") : riscv_instr
syntax withPosition(&"jalr" ppSpace lineEq riscv_reg ", " lineEq riscv_reg ", " lineEq riscv_const) : riscv_instr
syntax withPosition(&"jalr" ppSpace lineEq riscv_reg ", " lineEq riscv_reg) : riscv_instr
syntax withPosition(&"jalr" ppSpace lineEq riscv_reg) : riscv_instr
syntax withPosition(&"j" ppSpace lineEq riscv_const) : riscv_instr
syntax withPosition(&"jr" ppSpace lineEq riscv_const "(" riscv_reg ")") : riscv_instr
syntax withPosition(&"jr" ppSpace lineEq "(" riscv_reg ")") : riscv_instr
syntax withPosition(&"jr" ppSpace lineEq riscv_reg) : riscv_instr
syntax &"ret" : riscv_instr
/-- Single-instruction near-call pseudo-instruction (`call target` elaborates to `jal ra, target`).
    Unlike GNU `as`'s two-instruction `auipc` + `jalr` expansion for arbitrary 32-bit PC-relative
    targets, Kraken models `call` as a single `JAL x1 target` instruction; write `auipc` + `jalr`
    explicitly for far calls. -/
syntax withPosition(&"call" ppSpace lineEq riscv_const) : riscv_instr
-- Branches
syntax withPosition(riscv_branch_op ppSpace lineEq riscv_reg ", " lineEq riscv_reg ", " lineEq riscv_const) : riscv_instr
syntax withPosition(riscv_branchz_op ppSpace lineEq riscv_reg ", " lineEq riscv_const) : riscv_instr
-- Loads & stores
syntax withPosition(riscv_load_op ppSpace lineEq riscv_reg ", " lineEq riscv_mem) : riscv_instr
syntax withPosition(riscv_store_op ppSpace lineEq riscv_reg ", " lineEq riscv_mem) : riscv_instr
-- ALU & M extension
syntax withPosition(riscv_alu_imm_op ppSpace lineEq riscv_reg ", " lineEq riscv_reg ", " lineEq riscv_const) : riscv_instr
syntax withPosition(riscv_shift_imm_op ppSpace lineEq riscv_reg ", " lineEq riscv_reg ", " lineEq riscv_imm) : riscv_instr
syntax withPosition(riscv_rrr_op ppSpace lineEq riscv_reg ", " lineEq riscv_reg ", " lineEq riscv_reg) : riscv_instr
-- Single-instruction pseudo-instructions
syntax withPosition(riscv_rr_pseudo_op ppSpace lineEq riscv_reg ", " lineEq riscv_reg) : riscv_instr
syntax withPosition(&"li" ppSpace lineEq riscv_reg ", " lineEq riscv_imm) : riscv_instr
syntax &"nop" : riscv_instr
-- Memory ordering & environment
syntax withPosition(&"fence" (ppSpace lineEq riscv_fence_bits ", " lineEq riscv_fence_bits)?) : riscv_instr
syntax riscv_fence_i_op : riscv_instr
syntax riscv_fence_tso_op : riscv_instr
syntax &"pause" : riscv_instr
syntax &"ecall" : riscv_instr
syntax &"ebreak" : riscv_instr
-- A extension (32-bit word atomics)
syntax withPosition(riscv_lr_w_op ppSpace lineEq riscv_reg ", " lineEq "(" riscv_reg ")") : riscv_instr
syntax withPosition(riscv_sc_w_op ppSpace lineEq riscv_reg ", " lineEq riscv_reg ", " lineEq "(" riscv_reg ")") : riscv_instr
syntax withPosition(riscv_amo_w_op ppSpace lineEq riscv_reg ", " lineEq riscv_reg ", " lineEq "(" riscv_reg ")") : riscv_instr
-- Zicsr extension
syntax withPosition(riscv_csr_reg_op ppSpace lineEq riscv_reg ", " lineEq riscv_imm ", " lineEq riscv_reg) : riscv_instr
syntax withPosition(riscv_csr_imm_op ppSpace lineEq riscv_reg ", " lineEq riscv_imm ", " lineEq riscv_imm) : riscv_instr
-- Machine-mode privileged & Bao1x cache-management
syntax &"mret" : riscv_instr
syntax &"wfi" : riscv_instr
syntax riscv_cflush_op : riscv_instr

/-- RISC-V directive (label declaration, instruction, or Lean term antiquotation). -/
declare_syntax_cat riscv_directive (behavior := both)
/-- Label declaration (`main:`, `❰lbl❱:`). -/
syntax atomic(riscv_label ":") ";"? : riscv_directive
/-- Instruction terminated by `;` (allowing multiple instructions on one line). -/
syntax riscv_instr ";" : riscv_directive
/-- Instruction, alone on its line. -/
syntax withPosition(riscv_instr notFollowedBy(lineEq (riscv_ident <|> riscv_reg <|> "," <|> riscv_imm <|> ";" <|> "%" <|> "("))) : riscv_directive
/-- Antiquotation of a directive (`Kraken.RISCV.Directive`). -/
syntax "❰" term "❱" ";"? : riscv_directive

/-- RISC-V assembly program (sequence of directives). -/
declare_syntax_cat riscv_prog (behavior := both)
syntax ppDedent((ppLine riscv_directive)*) : riscv_prog

-- ============================================================================
-- Scoped Term Embeddings
-- ============================================================================

/-- Embedding of directives (`⸨dir| addi a0, a1, 1 ⸩ : Kraken.RISCV.Directive`). -/
scoped syntax "⸨dir| " riscv_directive " ⸩" : term

/-- Inline unquoted RISC-V assembly block (`⸨prog| ...⸩ : Kraken.RISCV.Program`). -/
scoped syntax "⸨prog|" riscv_prog "⸩" : term

/-- Embedding of instructions (`⸨instr| addi a0, a1, 1 ⸩ : Kraken.RISCV.Instr`). -/
scoped syntax "⸨instr| " riscv_instr " ⸩" : term

/-- Embedding of memory operands (`⸨mem| 8(sp) ⸩ : Kraken.RISCV.MemExpr`). -/
scoped syntax "⸨mem| " riscv_mem " ⸩" : term

/-- Embedding of registers (`⸨reg| a0 ⸩ : Kraken.RISCV.Reg`). -/
scoped syntax "⸨reg| " riscv_reg " ⸩" : term

/-- Embedding of constant expressions (`⸨const| %lo(sym) ⸩ : Kraken.RISCV.ConstExpr`). -/
scoped syntax "⸨const| " riscv_const " ⸩" : term

end Kraken.RISCV.Parser
