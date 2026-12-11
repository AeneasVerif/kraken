module

/-
  RISC-V Parser Tests
  Uses #guard_msgs to verify RISC-V parser output against expected results.
-/

public import Lean
public meta import Lean
public import Kraken.RISCV.Parser
public meta import Kraken.RISCV.Parser

section Tests
open Kraken hiding Directive Label
open Kraken.RISCV
open Kraken.RISCV.Parser

-- ============================================================================
-- 1. Registers: All 32 Numeric (x0..x31) and ABI Names
-- ============================================================================

-- All 32 numeric registers (x0..x31) delaborate to their canonical ABI names.
/--
info: ⸨prog|
  add zero, ra, sp
  add gp, tp, t0
  add t1, t2, s0
  add s1, a0, a1
  add a2, a3, a4
  add a5, a6, a7
  add s2, s3, s4
  add s5, s6, s7
  add s8, s9, s10
  add s11, t3, t4
  add t5, t6, zero⸩ : List Directive
-/
#guard_msgs (whitespace := lax) in
#check ⸨prog|
  add x0, x1, x2
  add x3, x4, x5
  add x6, x7, x8
  add x9, x10, x11
  add x12, x13, x14
  add x15, x16, x17
  add x18, x19, x20
  add x21, x22, x23
  add x24, x25, x26
  add x27, x28, x29
  add x30, x31, x0
⸩

-- All ABI register names (zero, ra, sp, gp, tp, t0..t6, s0..s11, fp, a0..a7).
/--
info: ⸨prog|
  add zero, ra, sp
  add gp, tp, t0
  add t1, t2, t3
  add t4, t5, t6
  add s0, s0, s1
  add s2, s3, s4
  add s5, s6, s7
  add s8, s9, s10
  add s11, a0, a1
  add a2, a3, a4
  add a5, a6, a7⸩ : List Directive
-/
#guard_msgs (whitespace := lax) in
#check ⸨prog|
  add zero, ra, sp
  add gp, tp, t0
  add t1, t2, t3
  add t4, t5, t6
  add s0, fp, s1
  add s2, s3, s4
  add s5, s6, s7
  add s8, s9, s10
  add s11, a0, a1
  add a2, a3, a4
  add a5, a6, a7
⸩

theorem test_all_numeric_regs :
  [⸨reg| x0 ⸩,  ⸨reg| x1 ⸩,  ⸨reg| x2 ⸩,  ⸨reg| x3 ⸩,
   ⸨reg| x4 ⸩,  ⸨reg| x5 ⸩,  ⸨reg| x6 ⸩,  ⸨reg| x7 ⸩,
   ⸨reg| x8 ⸩,  ⸨reg| x9 ⸩,  ⸨reg| x10 ⸩, ⸨reg| x11 ⸩,
   ⸨reg| x12 ⸩, ⸨reg| x13 ⸩, ⸨reg| x14 ⸩, ⸨reg| x15 ⸩,
   ⸨reg| x16 ⸩, ⸨reg| x17 ⸩, ⸨reg| x18 ⸩, ⸨reg| x19 ⸩,
   ⸨reg| x20 ⸩, ⸨reg| x21 ⸩, ⸨reg| x22 ⸩, ⸨reg| x23 ⸩,
   ⸨reg| x24 ⸩, ⸨reg| x25 ⸩, ⸨reg| x26 ⸩, ⸨reg| x27 ⸩,
   ⸨reg| x28 ⸩, ⸨reg| x29 ⸩, ⸨reg| x30 ⸩, ⸨reg| x31 ⸩] =
  [.x0,  .x1,  .x2,  .x3,  .x4,  .x5,  .x6,  .x7,
   .x8,  .x9,  .x10, .x11, .x12, .x13, .x14, .x15,
   .x16, .x17, .x18, .x19, .x20, .x21, .x22, .x23,
   .x24, .x25, .x26, .x27, .x28, .x29, .x30, .x31] := rfl

theorem test_all_abi_regs :
  [⸨reg| zero ⸩, ⸨reg| ra ⸩,  ⸨reg| sp ⸩,  ⸨reg| gp ⸩,
   ⸨reg| tp ⸩,   ⸨reg| t0 ⸩,  ⸨reg| t1 ⸩,  ⸨reg| t2 ⸩,
   ⸨reg| s0 ⸩,   ⸨reg| fp ⸩,  ⸨reg| s1 ⸩,  ⸨reg| a0 ⸩,
   ⸨reg| a1 ⸩,   ⸨reg| a2 ⸩,  ⸨reg| a3 ⸩,  ⸨reg| a4 ⸩,
   ⸨reg| a5 ⸩,   ⸨reg| a6 ⸩,  ⸨reg| a7 ⸩,  ⸨reg| s2 ⸩,
   ⸨reg| s3 ⸩,   ⸨reg| s4 ⸩,  ⸨reg| s5 ⸩,  ⸨reg| s6 ⸩,
   ⸨reg| s7 ⸩,   ⸨reg| s8 ⸩,  ⸨reg| s9 ⸩,  ⸨reg| s10 ⸩,
   ⸨reg| s11 ⸩,  ⸨reg| t3 ⸩,  ⸨reg| t4 ⸩,  ⸨reg| t5 ⸩,
   ⸨reg| t6 ⸩] =
  [.x0,  .x1,  .x2,  .x3,  .x4,  .x5,  .x6,  .x7,
   .x8,  .x8,  .x9,  .x10, .x11, .x12, .x13, .x14,
   .x15, .x16, .x17, .x18, .x19, .x20, .x21, .x22,
   .x23, .x24, .x25, .x26, .x27, .x28, .x29, .x30,
   .x31] := rfl

-- ============================================================================
-- 2. Upper Immediates (LUI, AUIPC)
-- ============================================================================

/--
info: ⸨prog|
  lui a0, 74565
  auipc a1, 4096⸩ : List Directive
-/
#guard_msgs (whitespace := lax) in
#check ⸨prog|
  lui a0, 0x12345
  auipc a1, 0x1000
⸩

-- ============================================================================
-- 3. Unconditional Jumps (JAL, JALR)
-- ============================================================================

/--
info: ⸨prog|
  jal ra, target
  jal zero, -16⸩ : List Directive
-/
#guard_msgs (whitespace := lax) in
#check ⸨prog|
  jal ra, target
  jal x0, -16
⸩

/--
info: ⸨prog|
  jalr a0, 8(t0)
  jalr a1, 0(t1)
  jalr a2, -16(sp)⸩ : List Directive
-/
#guard_msgs (whitespace := lax) in
#check ⸨prog|
  jalr a0, 8(t0)
  jalr a1, (t1)
  jalr a2, sp, -16
⸩

-- ============================================================================
-- 4. Conditional Branches (BEQ, BNE, BLT, BGE, BLTU, BGEU)
-- ============================================================================

/--
info: ⸨prog|
  beq a0, a1, L1
  bne a0, a1, L2
  blt a0, a1, L3
  bge a0, a1, L4
  bltu a0, a1, L5
  bgeu a0, a1, L6⸩ : List Directive
-/
#guard_msgs (whitespace := lax) in
#check ⸨prog|
  beq a0, a1, L1
  bne a0, a1, L2
  blt a0, a1, L3
  bge a0, a1, L4
  bltu a0, a1, L5
  bgeu a0, a1, L6
⸩

-- ============================================================================
-- 5. Loads (LB, LH, LW, LD, LBU, LHU, LWU)
-- ============================================================================

/--
info: ⸨prog|
  lb a0, 0(sp)
  lh a1, 2(sp)
  lw a2, 4(sp)
  ld a3, 8(sp)
  lbu a4, -1(s0)
  lhu a5, 0(t0)
  lwu a6, 16(t1)⸩ : List Directive
-/
#guard_msgs (whitespace := lax) in
#check ⸨prog|
  lb a0, 0(sp)
  lh a1, 2(sp)
  lw a2, 4(sp)
  ld a3, 8(sp)
  lbu a4, -1(fp)
  lhu a5, (t0)
  lwu a6, 0x10(t1)
⸩

-- ============================================================================
-- 6. Stores (SB, SH, SW, SD)
-- ============================================================================

/--
info: ⸨prog|
  sb a0, 0(sp)
  sh a1, 2(sp)
  sw a2, -4(sp)
  sd a3, 0(s0)⸩ : List Directive
-/
#guard_msgs (whitespace := lax) in
#check ⸨prog|
  sb a0, 0(sp)
  sh a1, 2(sp)
  sw a2, -4(sp)
  sd a3, (fp)
⸩

-- ============================================================================
-- 7. Integer Register-Immediate (ADDI, SLTI, SLTIU, XORI, ORI, ANDI, SLLI, SRLI, SRAI)
-- ============================================================================

/--
info: ⸨prog|
  addi a0, a1, 42
  slti a0, a1, -1
  sltiu a0, a1, 1
  xori a0, a1, 1365
  ori a0, a1, 240
  andi a0, a1, 2047
  slli a0, a1, 0
  slli a0, a1, 63
  srli a0, a1, 5
  srai a0, a1, 31⸩ : List Directive
-/
#guard_msgs (whitespace := lax) in
#check ⸨prog|
  addi a0, a1, 42
  slti a0, a1, -1
  sltiu a0, a1, 1
  xori a0, a1, 0x555
  ori a0, a1, 0x0f0
  andi a0, a1, 0x7ff
  slli a0, a1, 0
  slli a0, a1, 63
  srli a0, a1, 5
  srai a0, a1, 31
⸩

-- ============================================================================
-- 8. RV64I 32-bit Word Register-Immediate (ADDIW, SLLIW, SRLIW, SRAIW)
-- ============================================================================

/--
info: ⸨prog|
  addiw a0, a1, -5
  slliw a0, a1, 0
  srliw a0, a1, 15
  sraiw a0, a1, 31⸩ : List Directive
-/
#guard_msgs (whitespace := lax) in
#check ⸨prog|
  addiw a0, a1, -5
  slliw a0, a1, 0
  srliw a0, a1, 15
  sraiw a0, a1, 31
⸩

-- ============================================================================
-- 9. Integer Register-Register (ADD, SUB, SLL, SLT, SLTU, XOR, SRL, SRA, OR, AND)
-- ============================================================================

/--
info: ⸨prog|
  add a0, a1, a2
  sub a0, a1, a2
  sll a0, a1, a2
  slt a0, a1, a2
  sltu a0, a1, a2
  xor a0, a1, a2
  srl a0, a1, a2
  sra a0, a1, a2
  or a0, a1, a2
  and a0, a1, a2⸩ : List Directive
-/
#guard_msgs (whitespace := lax) in
#check ⸨prog|
  add a0, a1, a2
  sub a0, a1, a2
  sll a0, a1, a2
  slt a0, a1, a2
  sltu a0, a1, a2
  xor a0, a1, a2
  srl a0, a1, a2
  sra a0, a1, a2
  or a0, a1, a2
  and a0, a1, a2
⸩

-- ============================================================================
-- 10. RV64I 32-bit Word Register-Register (ADDW, SUBW, SLLW, SRLW, SRAW)
-- ============================================================================

/--
info: ⸨prog|
  addw a0, a1, a2
  subw a0, a1, a2
  sllw a0, a1, a2
  srlw a0, a1, a2
  sraw a0, a1, a2⸩ : List Directive
-/
#guard_msgs (whitespace := lax) in
#check ⸨prog|
  addw a0, a1, a2
  subw a0, a1, a2
  sllw a0, a1, a2
  srlw a0, a1, a2
  sraw a0, a1, a2
⸩

-- ============================================================================
-- 11. M Extension (MUL, MULH, MULHSU, MULHU, DIV, DIVU, REM, REMU)
--     and RV64M Word (MULW, DIVW, DIVUW, REMW, REMUW)
-- ============================================================================

/--
info: ⸨prog|
  mul a0, a1, a2
  mulh a0, a1, a2
  mulhsu a0, a1, a2
  mulhu a0, a1, a2
  div a0, a1, a2
  divu a0, a1, a2
  rem a0, a1, a2
  remu a0, a1, a2
  mulw a0, a1, a2
  divw a0, a1, a2
  divuw a0, a1, a2
  remw a0, a1, a2
  remuw a0, a1, a2⸩ : List Directive
-/
#guard_msgs (whitespace := lax) in
#check ⸨prog|
  mul a0, a1, a2
  mulh a0, a1, a2
  mulhsu a0, a1, a2
  mulhu a0, a1, a2
  div a0, a1, a2
  divu a0, a1, a2
  rem a0, a1, a2
  remu a0, a1, a2
  mulw a0, a1, a2
  divw a0, a1, a2
  divuw a0, a1, a2
  remw a0, a1, a2
  remuw a0, a1, a2
⸩

-- ============================================================================
-- 12. Memory ordering & environment (FENCE, FENCE.I, FENCE.TSO, PAUSE, ECALL, EBREAK)
-- ============================================================================

/--
info: ⸨prog|
  fence
  fence
  fence rw, rw
  fence r, w
  fence i, o
  fence 0, iorw
  fence 0, 0
  fence rw, rw
  fence w, 0
  fence.i
  ecall
  ebreak⸩ : List Directive
-/
#guard_msgs (whitespace := lax) in
#check ⸨prog|
  fence
  fence iorw, iorw
  fence rw, rw
  fence r, w
  fence i, o
  fence 0, 15
  fence 0, 0
  fence.tso
  pause
  fence.i
  ecall
  ebreak
⸩

-- ============================================================================
-- 13. All Pseudo-Instructions
-- ============================================================================

-- nop, mv, not, neg, negw, sext.w, seqz, snez, sltz, sgtz
/--
info: ⸨prog|
  nop
  addi a0, a1, 0
  xori a0, a1, -1
  sub a0, zero, a1
  subw a0, zero, a1
  addiw a0, a1, 0
  sltiu a0, a1, 1
  sltu a0, zero, a1
  slt a0, a1, zero
  slt a0, zero, a1⸩ : List Directive
-/
#guard_msgs (whitespace := lax) in
#check ⸨prog|
  nop
  mv a0, a1
  not a0, a1
  neg a0, a1
  negw a0, a1
  sext.w a0, a1
  seqz a0, a1
  snez a0, a1
  sltz a0, a1
  sgtz a0, a1
⸩

-- Zero-comparing branch pseudos: beqz, bnez, blez, bgez, bltz, bgtz
/--
info: ⸨prog|
  beq a0, zero, target
  bne a0, zero, target
  bge zero, a0, target
  bge a0, zero, target
  blt a0, zero, target
  blt zero, a0, target⸩ : List Directive
-/
#guard_msgs (whitespace := lax) in
#check ⸨prog|
  beqz a0, target
  bnez a0, target
  blez a0, target
  bgez a0, target
  bltz a0, target
  bgtz a0, target
⸩

-- Reversed-operand branch pseudos: bgt, ble, bgtu, bleu
/--
info: ⸨prog|
  blt a1, a0, target
  bge a1, a0, target
  bltu a1, a0, target
  bgeu a1, a0, target⸩ : List Directive
-/
#guard_msgs (whitespace := lax) in
#check ⸨prog|
  bgt a0, a1, target
  ble a0, a1, target
  bgtu a0, a1, target
  bleu a0, a1, target
⸩

-- Jump & call pseudos: j, jal target, jr, jr off(rs1), jalr rs, jalr rd, rs1,
-- jalr rd, off(rs1), jalr rd, rs1, off, ret, call
/--
info: ⸨prog|
  jal zero, target
  jal ra, target
  jalr zero, 0(t0)
  jalr zero, 4(t0)
  jalr zero, 0(t1)
  ret
  jalr ra, 0(t1)
  jalr a0, 0(t2)
  jalr a0, 12(t2)
  jalr a1, -4(t3)
  ret
  jal ra, helper⸩ : List Directive
-/
#guard_msgs (whitespace := lax) in
#check ⸨prog|
  j target
  jal target
  jr t0
  jr 4(t0)
  jr (t1)
  jr ra
  jalr t1
  jalr a0, t2
  jalr a0, 12(t2)
  jalr a1, t3, -4
  ret
  call helper
⸩

-- Single-instruction li: 12-bit signed ADDI immediates [-2048, 2047] and LUI immediates
-- (multiples of 4096 in [-2^31, 2^31 - 4096]).
/--
info: ⸨prog|
  addi a0, zero, 0
  addi a1, zero, 2047
  addi a2, zero, -2048
  addi a3, zero, 255
  lui a0, 1
  lui a1, 1048575
  lui a2, 524288
  lui a3, 524287⸩ : List Directive
-/
#guard_msgs (whitespace := lax) in
#check ⸨prog|
  li a0, 0
  li a1, 2047
  li a2, -2048
  li a3, 0xff
  li a0, 0x1000
  li a1, -4096
  li a2, -2147483648
  li a3, 0x7ffff000
⸩

-- Verify exact AST expansions for nop and ret (whose delaboration re-sugars them).
theorem test_nop_ret_ast :
  ⸨prog|
    nop
    ret
  ⸩ = [
    Directive.instr ⟨.ADDI .x0 .x0 (.int64 0)⟩,
    Directive.instr ⟨.JALR .x0 .x1 (.int64 0)⟩
  ] := rfl

-- ============================================================================
-- 14. Relocations, Negative & Hex/Binary/Octal Immediates, Labels & Comments
-- ============================================================================

-- Relocations: %hi(sym), %lo(sym), %lo(sym)(t0)
/--
info: ⸨prog|
  lui t0, %hi(sym)
  addi t0, t0, %lo(sym)
  lw a0, %lo(sym)(t0)
  sw a1, %lo(sym)(t0)
  jalr ra, %lo(sym)(t0)⸩ : List Directive
-/
#guard_msgs (whitespace := lax) in
#check ⸨prog|
  lui t0, %hi(sym)
  addi t0, t0, %lo(sym)
  lw a0, %lo(sym)(t0)
  sw a1, %lo(sym)(t0)
  jalr ra, %lo(sym)(t0)
⸩

-- Negative, signed positive, hex, binary, and octal immediates
/--
info: ⸨prog|
  addi a0, a1, -16
  addi a0, a1, 8
  addi a0, a1, 31
  addi a0, a1, -16
  addi a0, a1, 10
  addi a0, a1, 27
  lw a2, -16(sp)⸩ : List Directive
-/
#guard_msgs (whitespace := lax) in
#check ⸨prog|
  addi a0, a1, -16
  addi a0, a1, +8
  addi a0, a1, 0x1f
  addi a0, a1, -0x10
  addi a0, a1, 0b1010
  addi a0, a1, 033
  lw a2, -0x10(sp)
⸩

-- Labels (including dotted LLVM/GCC local labels `.LBB0_1:`) and semicolons
/--
info: ⸨prog|
  main:
  .LBB0_1:
  addi a0, a0, 1
  bne a0, zero, .LBB0_1
  aa.1.aa.1:
  lui t0, %hi(.L.str.1.llvm.12345)
  addi t0, t0, %lo(.L.str.1.llvm.12345)
  ret⸩ : List Directive
-/
#guard_msgs (whitespace := lax) in
#check ⸨prog|
  main:
  .LBB0_1:
    addi a0, a0, 1; bne a0, zero, .LBB0_1
  aa.1.aa.1:
    lui t0, %hi(.L.str.1.llvm.12345)
    addi t0, t0, %lo(.L.str.1.llvm.12345)
    ret
⸩

theorem test_complex_labels :
  ⸨prog|
    .LBB0_1:
      j .L.str.1.llvm.12345
    a0.1:
      bne a0, zero, sp.save
    sp.save:
      jal a0.1
  ⸩ = [
    Directive.label ".LBB0_1",
    Directive.instr ⟨.JAL .x0 (.label ".L.str.1.llvm.12345")⟩,
    Directive.label "a0.1",
    Directive.instr ⟨.BNE .x10 .x0 (.label "sp.save")⟩,
    Directive.label "sp.save",
    Directive.instr ⟨.JAL .x1 (.label "a0.1")⟩
  ] := rfl

section elab_and_include

local elab "elabRiscv% " s:str : term => elabRiscv s.getString
local elab "elabRiscvStripped% " s:str : term => elabRiscv (stripRiscvDirectives s.getString)

-- String parser supports GNU `#` and `//` line comments and matches `⸨prog| ...⸩`.
theorem test_elabRiscv_comments :
  ⸨prog|
    main:
      addi a0, a0, 1
      ret
  ⸩ = elabRiscv% "# entry\nmain:\n  addi a0, a0, 1 // increment\n  ret # done" := rfl

-- Tab-indented compiler output and `.ident "..."` lines containing `:` are preprocessed cleanly.
theorem test_elabRiscv_tabs_and_ident :
  ⸨prog|
    foo:
      addi a0, a1, 1
      ret
  ⸩ = elabRiscvStripped%
    "\t.text\n\t.globl\tfoo\n\t.ident\t\"GCC: (Ubuntu 13.2.0) 13.2.0\"\nfoo:\n\taddi\ta0, a1, 1\n\tret\n" := rfl

-- `include_riscv` loads an assembly file from disk.
example : (include_riscv "Kraken/RISCV/Test/asm/test_alu.S").head? =
    some (Directive.instr ⟨.LUI .x5 (.int64 0x12345)⟩) := rfl

-- ============================================================================
-- 15. Error Cases
-- ============================================================================

-- `li` immediate bounds: neither 12-bit signed [-2048, 2047] nor LUI multiple of 4096
/-- error: li immediate 2048 requires multiple instructions (must be in [-2048, 2047] or a multiple of 4096 in [-2147483648, 2147479552]) -/
#guard_msgs in
#check ⸨prog| li a0, 2048 ⸩

/-- error: li immediate -2049 requires multiple instructions (must be in [-2048, 2047] or a multiple of 4096 in [-2147483648, 2147479552]) -/
#guard_msgs in
#check ⸨prog| li a0, -2049 ⸩

/-- error: li immediate 4097 requires multiple instructions (must be in [-2048, 2047] or a multiple of 4096 in [-2147483648, 2147479552]) -/
#guard_msgs in
#check ⸨prog| li a0, 0x1001 ⸩

-- 64-bit shift immediate bounds [0, 63]
/-- error: slli shift amount 64 out of range [0, 63] -/
#guard_msgs in
#check ⸨prog| slli a0, a1, 64 ⸩

/-- error: srli shift amount 64 out of range [0, 63] -/
#guard_msgs in
#check ⸨prog| srli a0, a1, 64 ⸩

/-- error: srai shift amount 64 out of range [0, 63] -/
#guard_msgs in
#check ⸨prog| srai a0, a1, 64 ⸩

/-- error: expected non-negative immediate, got -1 -/
#guard_msgs in
#check ⸨prog| slli a0, a1, -1 ⸩

-- 32-bit word shift immediate bounds [0, 31]
/-- error: slliw shift amount 32 out of range [0, 31] -/
#guard_msgs in
#check ⸨prog| slliw a0, a1, 32 ⸩

/-- error: srliw shift amount 32 out of range [0, 31] -/
#guard_msgs in
#check ⸨prog| srliw a0, a1, 32 ⸩

/-- error: sraiw shift amount 32 out of range [0, 31] -/
#guard_msgs in
#check ⸨prog| sraiw a0, a1, 32 ⸩

-- Invalid `fence` ordering specifications
/-- error: invalid fence bit 'x' in 'xyz' (expected subset of iorw) -/
#guard_msgs in
#check ⸨prog| fence xyz, rw ⸩

/-- error: duplicate fence bit 'r' in 'rr' -/
#guard_msgs in
#check ⸨prog| fence rr, w ⸩

/-- error: fence ordering 16 out of range [0, 15] -/
#guard_msgs in
#check ⸨prog| fence 16, 0 ⸩

-- Unknown relocation modifier
/-- error: unknown relocation modifier: %pcrel_hi -/
#guard_msgs in
#check ⸨prog| lui a0, %pcrel_hi(sym) ⸩

-- 64-bit integer overflow
/-- error: integer 18446744073709551616 out of 64-bit range -/
#guard_msgs in
#check ⸨prog| addi a0, a1, 0x10000000000000000 ⸩

-- General syntax errors via string parser
/-- error: <input>:1:0: expected end of input -/
#guard_msgs in
#check elabRiscv% "foobar a0, a1"

/-- error: <input>:1:11: unexpected end of input; expected ',' -/
#guard_msgs in
#check elabRiscv% "addi a0, a1"

/-- error: <input>:1:4: unexpected element; expected ';' -/
#guard_msgs in
#check elabRiscv% "nop extra"

-- RV32A atomics, Zicsr, M-mode privileged, and Bao1x cache-flush round-trip
example : elabRiscv% "
  lr.w a0, (a1)
  sc.w a0, a2, (a1)
  amoswap.w a0, a2, (a1)
  amoadd.w a0, a2, (a1)
  amoxor.w a0, a2, (a1)
  amoand.w a0, a2, (a1)
  amoor.w a0, a2, (a1)
  amomin.w a0, a2, (a1)
  amomax.w a0, a2, (a1)
  amominu.w a0, a2, (a1)
  amomaxu.w a0, a2, (a1)
  csrrw a0, 768, a1
  csrrs a0, 772, a1
  csrrc a0, 773, a1
  csrrwi a0, 832, 7
  csrrsi a0, 3008, 15
  csrrci a0, 3008, 0
  mret
  wfi
  cflush.d.l1
" = [
  .instr ⟨.LR_W .a0 .a1⟩,
  .instr ⟨.SC_W .a0 .a1 .a2⟩,
  .instr ⟨.AMO_W .swap .a0 .a1 .a2⟩,
  .instr ⟨.AMO_W .add .a0 .a1 .a2⟩,
  .instr ⟨.AMO_W .xor .a0 .a1 .a2⟩,
  .instr ⟨.AMO_W .and .a0 .a1 .a2⟩,
  .instr ⟨.AMO_W .or .a0 .a1 .a2⟩,
  .instr ⟨.AMO_W .min .a0 .a1 .a2⟩,
  .instr ⟨.AMO_W .max .a0 .a1 .a2⟩,
  .instr ⟨.AMO_W .minu .a0 .a1 .a2⟩,
  .instr ⟨.AMO_W .maxu .a0 .a1 .a2⟩,
  .instr ⟨.CSRRW .a0 .a1 0x300#12⟩,
  .instr ⟨.CSRRS .a0 .a1 0x304#12⟩,
  .instr ⟨.CSRRC .a0 .a1 0x305#12⟩,
  .instr ⟨.CSRRWI .a0 7 0x340#12⟩,
  .instr ⟨.CSRRSI .a0 15 0xbc0#12⟩,
  .instr ⟨.CSRRCI .a0 0 0xbc0#12⟩,
  .instr ⟨.MRET⟩,
  .instr ⟨.WFI⟩,
  .instr ⟨.CFLUSH_D_L1⟩
] := rfl

end elab_and_include

end Tests
