module

/-
  Embedding Tests: standalone embeddings of the elements of a RISC-V program
  (`⸨instr|`, `⸨mem|`, `⸨reg|`, `⸨const|`, `⸨dir|`, `⸨prog|`), antiquotations,
  composition, and delaboration.
-/

import Kraken.RISCV.Parser

section Tests
open Kraken hiding Directive Label
open Kraken.RISCV
open Kraken.RISCV.Parser

-- ============================================================================
-- 1. Standalone Embeddings
-- ============================================================================

-- Instructions (`⸨instr| ... ⸩`)
/-- info: ⸨instr| addi a0, a1, 1 ⸩ : Instr -/
#guard_msgs in
#check ⸨instr| addi a0, a1, 1 ⸩

/-- info: ⸨instr| lw a0, 8(sp) ⸩ : Instr -/
#guard_msgs in
#check ⸨instr| lw a0, 8(sp) ⸩

/-- info: ⸨instr| bne t0, t1, loop ⸩ : Instr -/
#guard_msgs in
#check ⸨instr| bne t0, t1, loop ⸩

/-- info: ⸨instr| addi a0, a1, 0 ⸩ : Instr -/
#guard_msgs in
#check ⸨instr| mv a0, a1 ⸩

/-- info: ⸨instr| ret ⸩ : Instr -/
#guard_msgs in
#check ⸨instr| ret ⸩

/-- info: ⸨instr| nop ⸩ : Instr -/
#guard_msgs in
#check ⸨instr| nop ⸩

/-- info: ⸨instr| fence ⸩ : Instr -/
#guard_msgs in
#check ⸨instr| fence ⸩

/-- info: ⸨instr| fence rw, 0 ⸩ : Instr -/
#guard_msgs in
#check ⸨instr| fence rw, 0 ⸩

/-- info: ⸨instr| fence.i ⸩ : Instr -/
#guard_msgs in
#check ⸨instr| fence.i ⸩

/-- info: ⸨instr| ecall ⸩ : Instr -/
#guard_msgs in
#check ⸨instr| ecall ⸩

/-- info: ⸨instr| ebreak ⸩ : Instr -/
#guard_msgs in
#check ⸨instr| ebreak ⸩

-- Memory operands (`⸨mem| ... ⸩`)
/-- info: ⸨mem| 0(sp) ⸩ : MemExpr -/
#guard_msgs in
#check ⸨mem| (sp) ⸩

/-- info: ⸨mem| 8(sp) ⸩ : MemExpr -/
#guard_msgs in
#check ⸨mem| 8(sp) ⸩

/-- info: ⸨mem| -16(s0) ⸩ : MemExpr -/
#guard_msgs in
#check ⸨mem| -16(fp) ⸩

/-- info: ⸨mem| %lo(sym)(t0) ⸩ : MemExpr -/
#guard_msgs in
#check ⸨mem| %lo(sym)(t0) ⸩

example : ⸨mem| (sp) ⸩ = ⸨mem| 0(x2) ⸩ := rfl

-- Registers (`⸨reg| ... ⸩`)
/-- info: ⸨reg| a0 ⸩ : Reg -/
#guard_msgs in
#check ⸨reg| a0 ⸩

/-- info: ⸨reg| a0 ⸩ : Reg -/
#guard_msgs in
#check ⸨reg| x10 ⸩

/-- info: ⸨reg| zero ⸩ : Reg -/
#guard_msgs in
#check ⸨reg| x0 ⸩

/-- info: ⸨reg| s0 ⸩ : Reg -/
#guard_msgs in
#check ⸨reg| fp ⸩

/-- info: ⸨reg| t6 ⸩ : Reg -/
#guard_msgs in
#check ⸨reg| x31 ⸩

example : ⸨reg| x8 ⸩ = ⸨reg| fp ⸩ := rfl

-- Constant expressions (`⸨const| ... ⸩`)
/-- info: ⸨const| 42 ⸩ : ConstExpr -/
#guard_msgs in
#check ⸨const| 42 ⸩

/-- info: ⸨const| -1 ⸩ : ConstExpr -/
#guard_msgs in
#check ⸨const| -1 ⸩

/-- info: ⸨const| 16 ⸩ : ConstExpr -/
#guard_msgs in
#check ⸨const| 0x10 ⸩

/-- info: ⸨const| sym ⸩ : ConstExpr -/
#guard_msgs in
#check ⸨const| sym ⸩

/-- info: ⸨const| .LBB0_1 ⸩ : ConstExpr -/
#guard_msgs in
#check ⸨const| .LBB0_1 ⸩

/-- info: ⸨const| %hi(sym) ⸩ : ConstExpr -/
#guard_msgs in
#check ⸨const| %hi(sym) ⸩

/-- info: ⸨const| %lo(sym) ⸩ : ConstExpr -/
#guard_msgs in
#check ⸨const| %lo(sym) ⸩

-- Directives (`⸨dir| ... ⸩`) and sized directive unexpander
/-- info: ⸨dir| addi a0, a1, 1 ⸩ : Kraken.Directive Instr ConstExpr -/
#guard_msgs in
#check ⸨dir| addi a0, a1, 1 ⸩

/-- info: ⸨dir| main: ⸩ : Kraken.Directive Instr ConstExpr -/
#guard_msgs in
#check ⸨dir| main: ⸩

/-- info: ⸨dir| .LBB0_1: ⸩ : Kraken.Directive Instr ConstExpr -/
#guard_msgs in
#check ⸨dir| .LBB0_1: ⸩

/-- info: ⸨dir 1| addi a0, a0, 1 ⸩ : Sized Directive -/
#guard_msgs (whitespace := lax) in
variable {p : Program} [l : Kraken.Layout p] in
#check ({ directive := ⸨dir| addi a0, a0, 1 ⸩, size := l.size 1 } : Sized Directive)

-- Programs (`⸨prog| ... ⸩`)
/--
info: ⸨prog|
  main:
  addi a0, a1, 1
  ret⸩ : List Directive
-/
#guard_msgs in
#check ⸨prog|
  main:
    addi a0, a1, 1
    ret
⸩

-- ============================================================================
-- 2. Antiquotations and Composition
-- ============================================================================

section antiquotations

variable (r r1 r2 : Reg) (m : MemExpr) (c : ConstExpr) (lbl : Kraken.RISCV.Label)
  (n : Nat) (k : Int64) (fb : BitVec 4) (i : Instr) (d : Directive) (rest : List Directive)

/-- info: r : Reg -/
#guard_msgs in
#check ⸨reg| ❰r❱ ⸩

/-- info: m : MemExpr -/
#guard_msgs in
#check ⸨mem| ❰m❱ ⸩

/-- info: ⸨mem| ❰c❱(❰r❱) ⸩ : MemExpr -/
#guard_msgs in
#check ⸨mem| ❰c❱(❰r❱) ⸩

/-- info: ⸨mem| #❰k❱(sp) ⸩ : MemExpr -/
#guard_msgs in
#check ⸨mem| #❰k❱(sp) ⸩

/-- info: ⸨mem| %lo(❰lbl❱)(❰r❱) ⸩ : MemExpr -/
#guard_msgs in
#check ⸨mem| %lo(❰lbl❱)(❰r❱) ⸩

/-- info: c : ConstExpr -/
#guard_msgs in
#check ⸨const| ❰c❱ ⸩

/-- info: ⸨const| %hi(❰lbl❱) ⸩ : ConstExpr -/
#guard_msgs in
#check ⸨const| %hi(❰lbl❱) ⸩

/-- info: ⸨const| %lo(❰lbl❱) ⸩ : ConstExpr -/
#guard_msgs in
#check ⸨const| %lo(❰lbl❱) ⸩

/-- info: ⸨instr| lw ❰r❱, ❰m❱ ⸩ : Instr -/
#guard_msgs in
#check ⸨instr| lw ❰r❱, ❰m❱ ⸩

/-- info: ⸨instr| addi ❰r❱, ❰r1❱, ❰c❱ ⸩ : Instr -/
#guard_msgs in
#check ⸨instr| addi ❰r❱, ❰r1❱, ❰c❱ ⸩

/-- info: ⸨instr| addi ❰r❱, zero, #❰k❱ ⸩ : Instr -/
#guard_msgs in
#check ⸨instr| li ❰r❱, #❰k❱ ⸩

/-- info: ⸨instr| slli ❰r❱, ❰r1❱, #❰n❱ ⸩ : Instr -/
#guard_msgs in
#check ⸨instr| slli ❰r❱, ❰r1❱, #❰n❱ ⸩

/-- info: ⸨instr| beq ❰r1❱, ❰r2❱, ❰lbl❱ ⸩ : Instr -/
#guard_msgs in
#check ⸨instr| beq ❰r1❱, ❰r2❱, ❰lbl❱ ⸩

/-- info: ⸨instr| fence ❰fb❱, rw ⸩ : Instr -/
#guard_msgs in
#check ⸨instr| fence ❰fb❱, rw ⸩

/-- info: d : Directive -/
#guard_msgs in
#check ⸨dir| ❰d❱ ⸩

/-- info: ⸨dir| ❰lbl❱: ⸩ : Kraken.Directive Instr ConstExpr -/
#guard_msgs in
#check ⸨dir| ❰lbl❱: ⸩

/--
info: ⸨prog|
  ❰lbl❱:
  lui ❰r❱, %hi(❰lbl❱)
  addi ❰r❱, ❰r❱, %lo(❰lbl❱)
  slli ❰r❱, ❰r❱, #❰n❱
  lw ❰r❱, ❰m❱
  ❰Directive.instr i❱
  ❰d❱
  ret⸩ : List Directive
-/
#guard_msgs in
#check ⸨prog|
  ❰lbl❱:
    lui ❰r❱, %hi(❰lbl❱)
    addi ❰r❱, ❰r❱, %lo(❰lbl❱)
    slli ❰r❱, ❰r❱, #❰n❱
    lw ❰r❱, ❰m❱
    ❰.instr i❱
    ❰d❱
    ret
⸩

-- Embeddings compose with each other through antiquotations.
/-- info: ⸨instr| lw ❰r❱, 8(sp) ⸩ : Instr -/
#guard_msgs in
#check ⸨instr| lw ❰r❱, ❰⸨mem| 8(sp) ⸩❱ ⸩

/-- info: ⸨instr| lw a0, 8(sp) ⸩ : Instr -/
#guard_msgs in
#check ⸨instr| lw ❰⸨reg| a0 ⸩❱, ❰⸨mem| 8(sp) ⸩❱ ⸩

/-- info: ⸨instr| lui t0, %hi(sym) ⸩ : Instr -/
#guard_msgs in
#check ⸨instr| lui ❰⸨reg| t0 ⸩❱, ❰⸨const| %hi(sym) ⸩❱ ⸩

/--
info: ⸨prog|
  main:
  addi a0, a1, 0⸩ : List Directive
-/
#guard_msgs in
#check ⸨prog|
  ❰⸨dir| main: ⸩❱
  ❰.instr ⸨instr| mv a0, a1 ⸩❱
⸩

-- Type errors inside antiquotations fail cleanly.
/--
error: Type mismatch
  true
has type
  Bool
but is expected to have type
  Reg
-/
#guard_msgs in
#check ⸨reg| ❰true❱ ⸩

/--
error: Type mismatch
  lbl
has type
  Label
but is expected to have type
  Nat
-/
#guard_msgs in
#check ⸨instr| slli a0, a1, #❰lbl❱ ⸩

-- ============================================================================
-- 3. Delaboration of Raw AST Terms
-- ============================================================================

/-- info: ⸨reg| a0 ⸩ : Reg -/
#guard_msgs in
#check (Reg.x10 : Reg)

/-- info: ⸨reg| s0 ⸩ : Reg -/
#guard_msgs in
#check (Reg.fp : Reg)

/-- info: ⸨mem| 8(sp) ⸩ : MemExpr -/
#guard_msgs in
#check (MemExpr.mk .x2 (.int64 8) : MemExpr)

/-- info: ⸨const| -4 ⸩ : ConstExpr -/
#guard_msgs in
#check (ConstExpr.int64 (-4) : ConstExpr)

/-- info: ⸨const| foo ⸩ : ConstExpr -/
#guard_msgs in
#check (ConstExpr.label "foo" : ConstExpr)

/-- info: ⸨const| %hi(sym) ⸩ : ConstExpr -/
#guard_msgs in
#check (ConstExpr.hi20 (.label "sym") : ConstExpr)

/-- info: ⸨const| %lo(sym) ⸩ : ConstExpr -/
#guard_msgs in
#check (ConstExpr.lo12 (.label "sym") : ConstExpr)

-- Non-canonical expressions and register-named labels fall back to `❰...❱` inside instructions.
/-- info: ⸨instr| addi a0, a1, ❰⸨const| a ⸩.add (⸨const| 4 ⸩)❱ ⸩ : Instr -/
#guard_msgs in
#check (Instr.mk (.ADDI .x10 .x11 (.add (.label "a") (.int64 4))) : Instr)

/-- info: ⸨instr| jal zero, ❰"a0"❱ ⸩ : Instr -/
#guard_msgs in
#check (Instr.mk (.JAL .x0 (.label "a0")) : Instr)

-- Canonical instruction delaborations (`nop`, `ret`, `fence`, `fence.i`).
/-- info: ⸨instr| nop ⸩ : Instr -/
#guard_msgs in
#check (Instr.mk (.ADDI .x0 .x0 (.int64 0)) : Instr)

/-- info: ⸨instr| ret ⸩ : Instr -/
#guard_msgs in
#check (Instr.mk (.JALR .x0 .x1 (.int64 0)) : Instr)

/-- info: ⸨instr| fence ⸩ : Instr -/
#guard_msgs in
#check (Instr.mk (.FENCE 0xF#4 0xF#4) : Instr)

/-- info: ⸨instr| fence rw, 0 ⸩ : Instr -/
#guard_msgs in
#check (Instr.mk (.FENCE 0x3#4 0x0#4) : Instr)

/-- info: ⸨instr| fence.i ⸩ : Instr -/
#guard_msgs in
#check (Instr.mk .FENCE_I : Instr)

-- Raw directives and open program tail (`⸨prog| ...⸩ ++ rest`).
/-- info: ⸨dir| hi: ⸩ : Kraken.Directive Instr ConstExpr -/
#guard_msgs in
#check (Directive.label "hi" : Directive)

/-- info: ⸨dir| add a0, a1, a2 ⸩ : Kraken.Directive Instr ConstExpr -/
#guard_msgs in
#check (Directive.instr ⟨.ADD .x10 .x11 .x12⟩ : Directive)

/--
info: ⸨prog|
    addi a0, a1, 1⸩ ++
  rest : List (Kraken.Directive Instr ConstExpr)
-/
#guard_msgs in
#check (Directive.instr ⟨.ADDI .x10 .x11 (.int64 1)⟩ :: rest)

end antiquotations

end Tests
