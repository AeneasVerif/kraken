module

/-
  Round-trip tests for the RISC-V printer: `parse (print p) = .ok p` for programs
  `p` produced by `parse`.
-/

import Kraken.RISCV.Parser
meta import Kraken.RISCV.Parser
import Kraken.RISCV.Print
meta import Kraken.RISCV.Print

open Lean Meta Kraken.RISCV Kraken.RISCV.Parser Kraken.Parser

/-- `s` parses, and printing the result then re-parsing gives the same program. -/
def roundtrips (s : String) : MetaM Bool := do
  let p ← Meta.parse s
  let p' ← Meta.parse (print p)
  return p' == p

/-- One line per `Operation` constructor, operand form, and pseudo-instruction. -/
def corpus : List String := [
  -- upper immediates
  "lui a0, 0x12345", "lui t0, %hi(sym)", "auipc a1, 0", "auipc t1, %hi(sym)",
  -- unconditional jumps and jump pseudo-instructions
  "jal ra, target", "jal x0, -16", "jal target", "j target", "call helper",
  "jalr x0, 0(x1)", "jalr a0, 16(t0)", "jalr a0, -8(sp)", "jalr a0, (t0)",
  "jalr a0, t0, 4", "jalr a0, t0", "jalr a0, %lo(sym)(t0)", "jalr t0",
  "jr t0", "jr 4(t0)", "jr (t0)", "ret",
  -- conditional branches and branch pseudo-instructions
  "beq a0, a1, target", "bne a0, a1, target", "blt a0, a1, target",
  "bge a0, a1, target", "bltu a0, a1, target", "bgeu a0, a1, target",
  "beq x1, x2, -16", "bne x3, x4, 32",
  "beqz a0, target", "bnez a0, target", "blez a0, target",
  "bgez a0, target", "bltz a0, target", "bgtz a0, target",
  "bgt a0, a1, target", "ble a0, a1, target", "bgtu a0, a1, target", "bleu a0, a1, target",
  -- loads (all widths and addressing forms)
  "lb a0, 0(sp)", "lh a1, 2(sp)", "lw a2, 8(sp)", "ld a3, -16(fp)",
  "lbu a4, (t0)", "lhu a5, 0x10(t1)", "lwu a6, %lo(sym)(t0)",
  -- stores (all widths and addressing forms)
  "sb a0, 0(sp)", "sh a1, -2(sp)", "sw a2, (t0)", "sd a3, %lo(sym)(t0)",
  -- integer register-immediate
  "addi a0, a1, 42", "addi sp, sp, -16", "addi t0, t0, %lo(sym)",
  "slti a0, a1, -1", "sltiu a0, a1, 1",
  "xori a0, a1, 0x555", "ori a0, a1, 0xff", "andi a0, a1, 0x7ff",
  "slli a0, a1, 0", "slli a0, a1, 63", "srli a0, a1, 5", "srai a0, a1, 31",
  -- RV64I 32-bit word register-immediate
  "addiw a0, a1, -5", "slliw a0, a1, 0", "srliw a0, a1, 15", "sraiw a0, a1, 31",
  -- integer register-register
  "add a0, a1, a2", "sub a0, a1, a2", "sll a0, a1, a2", "slt a0, a1, a2", "sltu a0, a1, a2",
  "xor a0, a1, a2", "srl a0, a1, a2", "sra a0, a1, a2", "or a0, a1, a2", "and a0, a1, a2",
  -- RV64I 32-bit word register-register
  "addw a0, a1, a2", "subw a0, a1, a2", "sllw a0, a1, a2", "srlw a0, a1, a2", "sraw a0, a1, a2",
  -- M extension
  "mul a0, a1, a2", "mulh a0, a1, a2", "mulhsu a0, a1, a2", "mulhu a0, a1, a2",
  "div a0, a1, a2", "divu a0, a1, a2", "rem a0, a1, a2", "remu a0, a1, a2",
  -- RV64M 32-bit word M extension
  "mulw a0, a1, a2", "divw a0, a1, a2", "divuw a0, a1, a2", "remw a0, a1, a2", "remuw a0, a1, a2",
  -- single-instruction pseudo-instructions
  "nop", "mv a0, a1", "not a0, a1", "neg a0, a1", "negw a0, a1", "sext.w a0, a1",
  "seqz a0, a1", "snez a0, a1", "sltz a0, a1", "sgtz a0, a1",
  "li a0, -2048", "li a1, 2047", "li a2, 0x1000", "li a3, -4096",
  -- memory ordering and environment
  "fence", "fence iorw, iorw", "fence rw, rw", "fence r, w", "fence i, o",
  "fence 0, 15", "fence 0, 0", "fence.tso", "pause", "fence.i", "ecall", "ebreak",
  -- labels (including dotted register-prefix labels) and multi-line programs
  "foo:\nbar: ret\n\n.LBB0_1:\n  addi a0, zero, 1\na0.1:\n  j sp.save\nsp.save:\n  ret"
]

/-- info: [] -/
#guard_msgs in
#eval corpus.filterM (fun s => (!·) <$> roundtrips s)

-- Printed form is canonical GNU RISC-V assembly (numeric registers, expanded pseudos).
run_meta do
  let p ← Meta.parse "mv a0, a1\nret"
  assert! print p == "addi x10, x11, 0\njalr x0, 0(x1)"

run_meta do
  let p ← Meta.parse "foo: nop\nnot s0, fp\nbeqz t0, .LBB0_1\nbgt a0, a1, foo\nlw a0, (sp)"
  assert! print p ==
    "foo:\naddi x0, x0, 0\nxori x8, x8, -1\nbeq x5, x0, .LBB0_1\nblt x11, x10, foo\nlw x10, 0(x2)"

run_meta do
  let p ← Meta.parse "lui t0, %hi(sym)\naddi t0, t0, %lo(sym)\nlw a0, %lo(sym)(t0)\nfence\nfence rw, 0"
  assert! print p ==
    "lui x5, %hi(sym)\naddi x5, x5, %lo(sym)\nlw x10, %lo(sym)(x5)\nfence iorw, iorw\nfence rw, 0"

run_meta do
  let p ← Meta.parse "j loop\ncall helper\njalr a0, t0, 8"
  assert! print p == "jal x0, loop\njal x1, helper\njalr x10, 8(x5)"

run_meta do
  let asm := "\t.text\n\t.globl\tfoo\n\t.align 2\n\t.ident\t\"GCC: (Ubuntu) 13.2.0\"\nfoo:\n.LBB0_1:\n\tmv\ta0, a1\n\tret\n"
  assert! ← roundtrips (stripRiscvDirectives asm)
  let p ← Meta.parse (stripRiscvDirectives asm)
  assert! print p == "foo:\n.LBB0_1:\naddi x10, x11, 0\njalr x0, 0(x1)"

-- Every program in the hardware test corpus round-trips.
run_meta do
  let mut count := 0
  for f in ← System.FilePath.readDir "Kraken/RISCV/Test/asm" do
    if f.path.extension == some "S" then
      count := count + 1
      unless ← roundtrips (stripRiscvDirectives (← IO.FS.readFile f.path)) do
        throwError s!"{f.path} does not round-trip"
  if count == 0 then
    throwError "no .S test files found in Kraken/RISCV/Test/asm"
