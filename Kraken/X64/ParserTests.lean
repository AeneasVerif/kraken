module

/-
  Parser Tests - Extracted from Parser.lean
  Uses #guard_msgs to verify parser output against expected results.
-/

public import Lean
public meta import Lean
public import Kraken.X64.Parser
public meta import Kraken.X64.Parser
import Kraken.X64.PrintATT
meta import Kraken.X64.PrintATT

section Tests
open Lean Meta Kraken.X64 Kraken.X64.Parser

open Instr Operand Reg
open Kraken hiding Directive Label

-- Test: Simple instruction
/--
info: ⸨prog|
  addq %rax, %rbx⸩ : List Directive
-/
#guard_msgs (whitespace := lax) in
#check ⸨prog| addq %rax, %rbx ⸩

-- Test: Immediate operand
/--
info: ⸨prog|
  movq $42, %rax⸩ : List Directive
-/
#guard_msgs (whitespace := lax) in
#check ⸨prog| movq $42, %rax ⸩
-- Expected: [.Instr { address_size := .W64, operation_size := .W64, operation := .mov (.Reg (.low .rax .W64)) (.imm 42) }]

/--
info: ⸨prog|
  movq $0, %rax⸩ : List Directive
-/
#guard_msgs (whitespace := lax) in
#check ⸨prog| movq $0, %rax ⸩

/--
info: ⸨prog|
  pushq $0⸩ : List Directive
-/
#guard_msgs (whitespace := lax) in
#check ⸨prog| pushq $0x0 ⸩

/--
info: ⸨prog|
  pushq $0⸩ : List Directive
-/
#guard_msgs (whitespace := lax) in
#check ⸨prog| pushq $0 ⸩

-- Test: unsuffixed push and pop take their width from a register, else 64 bits
/--
info: ⸨prog|
  pushw %ax⸩ : List Directive
-/
#guard_msgs (whitespace := lax) in
#check ⸨prog| push %ax ⸩

/--
info: ⸨prog|
  pushq $1⸩ : List Directive
-/
#guard_msgs (whitespace := lax) in
#check ⸨prog| push $1 ⸩

/--
info: ⸨prog|
  pushq (%rax)⸩ : List Directive
-/
#guard_msgs (whitespace := lax) in
#check ⸨prog| push (%rax) ⸩

/--
info: ⸨prog|
  popw %ax⸩ : List Directive
-/
#guard_msgs (whitespace := lax) in
#check ⸨prog| pop %ax ⸩

/--
info: ⸨prog|
  popq (%rax)⸩ : List Directive
-/
#guard_msgs (whitespace := lax) in
#check ⸨prog| pop (%rax) ⸩

-- Test: Memory operand with displacement
/--
info: ⸨prog|
  movq 8(%rsp), %rax⸩ : List Directive
-/
#guard_msgs (whitespace := lax) in
#check ⸨prog| movq 8(%rsp), %rax ⸩
-- Expected: [.Instr { address_size := .W64, operation_size := .W64, operation := .mov (.Reg (.low .rax .W64)) (.mem .rsp .none 1 8) }]

-- Test: Memory operand with index and scale
/--
info: ⸨prog|
  movq (%rsi, %r15, 8), %rax⸩ : List Directive
-/
#guard_msgs (whitespace := lax) in
#check ⸨prog| movq (%rsi, %r15, 8), %rax ⸩
-- Expected: [.Instr { address_size := .W64, operation_size := .W64, operation := .mov (.Reg (.low .rax .W64)) (.mem .rsi (some .r15) 8 0) }]

-- Test: a leading 0 marks an octal number, as in GNU as
/--
info: ⸨prog|
  movq $27, %rax⸩ : List Directive
-/
#guard_msgs (whitespace := lax) in
#check ⸨prog| movq $033, %rax ⸩

/--
info: ⸨prog|
  movq -8(%rsi, %r15, 8), %rax⸩ : List Directive
-/
#guard_msgs (whitespace := lax) in
#check ⸨prog| movq -010(%rsi, %r15, 010), %rax ⸩

-- Test: movsx/movzx with a memory source, movslq and movsxd
/--
info: ⸨prog|
  movsbw (%rax), %bx⸩ : List Directive
-/
#guard_msgs (whitespace := lax) in
#check ⸨prog| movsbw (%rax), %bx ⸩

/--
info: ⸨prog|
  movsbl (%rax), %ebx⸩ : List Directive
-/
#guard_msgs (whitespace := lax) in
#check ⸨prog| movsbl (%rax), %ebx ⸩

/--
info: ⸨prog|
  movslq (%rax), %rbx⸩ : List Directive
-/
#guard_msgs (whitespace := lax) in
#check ⸨prog| movslq (%rax), %rbx ⸩

/--
info: ⸨prog|
  movsx %eax, %rbx⸩ : List Directive
-/
#guard_msgs (whitespace := lax) in
#check ⸨prog| movslq %eax, %rbx ⸩

/--
info: ⸨prog|
  movslq (%rax), %rbx⸩ : List Directive
-/
#guard_msgs (whitespace := lax) in
#check ⸨prog| movsxd (%rax), %rbx ⸩

/--
info: ⸨prog|
  movsx %eax, %rbx⸩ : List Directive
-/
#guard_msgs (whitespace := lax) in
#check ⸨prog| movsxd %eax, %rbx ⸩

/--
info: ⸨prog|
  movzbl (%rax), %ebx⸩ : List Directive
-/
#guard_msgs (whitespace := lax) in
#check ⸨prog| movzbl (%rax), %ebx ⸩

-- Test: Labeled instruction
/--
info: ⸨prog|
  loop:
  addq $1, %rcx⸩ : List Directive
-/
#guard_msgs (whitespace := lax) in
#check ⸨prog| loop: addq $1, %rcx ⸩
-- Expected: [.Label "loop", .Instr { address_size := .W64, operation_size := .W64, operation := .add (.Reg (.low .rcx .W64)) (.imm 1) }]

-- Test: Conditional jump
/--
info: ⸨prog|
  jnz loop⸩ : List Directive
-/
#guard_msgs (whitespace := lax) in
#check ⸨prog| jnz loop ⸩
-- Expected: [.Instr { address_size := .W64, operation_size := .W64, operation := .jcc .nz "loop" }]

-- Symbol operands, as in GNU as: a bare symbol is a memory operand at that
-- absolute address (a load, not the address), `$sym` is the symbol's address
-- as an immediate, and `sym(%rip)` / `sym(%reg)` are memory operands with a
-- symbolic displacement.
/--
info: ⸨prog|
  movq sym, %rax⸩ : List Directive
-/
#guard_msgs (whitespace := lax) in
#check ⸨prog| movq sym, %rax ⸩

/--
info: ⸨prog|
  movq $sym, %rax⸩ : List Directive
-/
#guard_msgs (whitespace := lax) in
#check ⸨prog| movq $sym, %rax ⸩

/--
info: ⸨prog|
  movq $sym+8, %rax⸩ : List Directive
-/
#guard_msgs (whitespace := lax) in
#check ⸨prog| movq $sym+8, %rax ⸩

/--
info: ⸨prog|
  movq sym(%rip), %rax⸩ : List Directive
-/
#guard_msgs (whitespace := lax) in
#check ⸨prog| movq sym(%rip), %rax ⸩

/--
info: ⸨prog|
  movq sym+8(%rip), %rax⸩ : List Directive
-/
#guard_msgs (whitespace := lax) in
#check ⸨prog| movq sym+8(%rip), %rax ⸩

/--
info: ⸨prog|
  movq sym(%rax), %rbx⸩ : List Directive
-/
#guard_msgs (whitespace := lax) in
#check ⸨prog| movq sym(%rax), %rbx ⸩

/--
info: ⸨prog|
  movq sym-8(%rax, %rcx, 4), %rbx⸩ : List Directive
-/
#guard_msgs (whitespace := lax) in
#check ⸨prog| movq sym-8(%rax,%rcx,4), %rbx ⸩

/--
info: ⸨prog|
  addq %rax, sym⸩ : List Directive
-/
#guard_msgs (whitespace := lax) in
#check ⸨prog| addq %rax, sym ⸩

/--
info: ⸨prog|
  movups sym(%rip), %xmm0⸩ : List Directive
-/
#guard_msgs (whitespace := lax) in
#check ⸨prog| movups sym(%rip), %xmm0 ⸩

-- Neighbouring forms: lea, branch targets, numeric
-- RIP-relative offsets.
/--
info: ⸨prog|
  lea sym(%rip), %rax⸩ : List Directive
-/
#guard_msgs (whitespace := lax) in
#check ⸨prog| leaq sym(%rip), %rax ⸩

/--
info: ⸨prog|
  lea sym(%rax), %rax⸩ : List Directive
-/
#guard_msgs (whitespace := lax) in
#check ⸨prog| leaq sym(%rax), %rax ⸩

/--
info: ⸨prog|
  jmp sym⸩ : List Directive
-/
#guard_msgs (whitespace := lax) in
#check ⸨prog| jmp sym ⸩

/--
info: ⸨prog|
  call sym⸩ : List Directive
-/
#guard_msgs (whitespace := lax) in
#check ⸨prog| call sym ⸩

/--
info: ⸨prog|
  movq 8(%rip), %rax⸩ : List Directive
-/
#guard_msgs (whitespace := lax) in
#check ⸨prog| movq 8(%rip), %rax ⸩

-- Like a bare symbol, a bare number is a memory operand at that absolute
-- address (`as`: `mov 0x1,%rax`, `xor %rax,0x1`).
/--
info: ⸨prog|
  movq 1, %rax⸩ : List Directive
-/
#guard_msgs (whitespace := lax) in
#check ⸨prog| movq 1, %rax ⸩

/--
info: ⸨prog|
  xorq %rax, 1⸩ : List Directive
-/
#guard_msgs (whitespace := lax) in
#check ⸨prog| xorq %rax, 1 ⸩

-- Test: Multi-line program
/--
info: ⸨prog|
  movq $0, %rax
  loop:
  addq $1, %rax
  cmpq $10, %rax
  jnz loop⸩ : List Directive
-/
#guard_msgs (whitespace := lax) in
#check ⸨prog|
  movq $0, %rax
loop:
  addq $1, %rax
  cmpq $10, %rax
  jne loop
⸩

-- Test: Negative immediate
/--
info: ⸨prog|
  addq $-1, %rax⸩ : List Directive
-/
#guard_msgs (whitespace := lax) in
#check ⸨prog| addq $-1, %rax ⸩

-- Test: Hex immediate
/--
info: ⸨prog|
  movq $255, %rax⸩ : List Directive
-/
#guard_msgs (whitespace := lax) in
#check ⸨prog| movq $0xff, %rax ⸩

-- Test: mulx instruction
/--
info: ⸨prog|
  mulx %r8, %r9, %r10⸩ : List Directive
-/
#guard_msgs (whitespace := lax) in
#check ⸨prog| mulxq %r8, %r9, %r10 ⸩

-- Test: xor for zeroing
/--
info: ⸨prog|
  xorq %rax, %rax⸩ : List Directive
-/
#guard_msgs (whitespace := lax) in
#check ⸨prog| xorq %rax, %rax ⸩

-- Test: lea with complex addressing
/--
info: ⸨prog|
  lea 16(%rbp, %rcx, 4), %rax⸩ : List Directive
-/
#guard_msgs (whitespace := lax) in
#check ⸨prog| leaq 16(%rbp, %rcx, 4), %rax ⸩

-- Test: an index register with no base register
/--
info: ⸨prog|
  lea (, %rax, 8), %rdx⸩ : List Directive
-/
#guard_msgs (whitespace := lax) in
#check ⸨prog| leaq (, %rax, 8), %rdx ⸩

/--
info: ⸨prog|
  movq 16(, %rcx, 4), %rax⸩ : List Directive
-/
#guard_msgs (whitespace := lax) in
#check ⸨prog| movq 16(,%rcx,4), %rax ⸩

-- Test: with no base, an index that is not a literal `none` must not be dropped
/--
info: regular Width.W64 Width.W64 (Operation.lea (⸨reg| %rdx ⸩) { base := none, idx := i, disp := ⸨const| 5 ⸩ }) : Instr
-/
#guard_msgs in
variable (i : Option AddrIndex) in
#check (Instr.regular .W64 .W64 (.lea (.low .rdx .W64) ⟨none, i, .int64 5⟩) : Instr)

/--
info: ⸨prog|
  lea 16(%ebp, %ecx, 4), %rax⸩ : List Directive
-/
#guard_msgs (whitespace := lax) in
#check ⸨prog| leaq 16(%ebp, %ecx, 4), %rax ⸩

section data_words

/--
info: ⸨prog|
  .long end-start⸩ : List Directive
-/
#guard_msgs (whitespace := lax) in
#check ⸨prog| .long end - start ⸩

/--
info: ⸨prog|
  .quad sym⸩ : List Directive
-/
#guard_msgs (whitespace := lax) in
#check ⸨prog| .quad sym ⸩

/--
info: ⸨prog|
  .short 7⸩ : List Directive
-/
#guard_msgs (whitespace := lax) in
#check ⸨prog| .short 7 ⸩

/--
info: ⸨prog|
  .long sym+8⸩ : List Directive
-/
#guard_msgs (whitespace := lax) in
#check ⸨prog| .long sym+8 ⸩

/--
info: ⸨prog|
  .quad -1⸩ : List Directive
-/
#guard_msgs (whitespace := lax) in
#check ⸨prog| .quad -1 ⸩

/--
info: ⸨prog|
  movq $b-a, %rax⸩ : List Directive
-/
#guard_msgs (whitespace := lax) in
#check ⸨prog| movq $b-a, %rax ⸩

-- A label that begins with a directive word is still a label.
/--
info: ⸨prog|
  .longest:
  nop⸩ : List Directive
-/
#guard_msgs (whitespace := lax) in
#check ⸨prog|
.longest:
  nop
⸩

-- The jump table of clang's `sel` (as in `PrintATTTests.jumpTable`) elaborates to the same words as
-- the combinator parser produces.
#guard (⸨prog|
sel:
  cmpl $2, %edi
  ja .Ldefault
  movl %edi, %eax
  leaq .LJTI0_0(%rip), %rcx
  movslq (%rcx,%rax,4), %rax
  addq %rcx, %rax
  jmp %rax
.Lcase0:
  movl $10, %eax
  ret
.Lcase1:
  movl $20, %eax
  ret
.Lcase2:
  movl $30, %eax
  ret
.Ldefault:
  xorl %eax, %eax
  ret
  .align 4
.LJTI0_0:
  .long .Lcase0 - .LJTI0_0
  .long .Lcase1 - .LJTI0_0
  .long .Lcase2 - .LJTI0_0
⸩ : Program).drop 22 ==
  [0, 1, 2].map (fun k => .word 4 (.sub (.label s!".Lcase{k}") (.label ".LJTI0_0")))

/-- Printing `p` in AT&T syntax and reading it back with the combinator parser gives `p`. -/
def agreesWithCombinatorParser (p : Program) : MetaM Bool := do
  return (← Kraken.X64.Parser.Meta.parse (Kraken.X64.toATT p)) == p

run_meta do
  assert! ← [⸨prog| .long end - start ⸩, ⸨prog| .quad sym ⸩, ⸨prog| .short 7 ⸩, ⸨prog| .long sym+8 ⸩,
    ⸨prog| .quad -1 ⸩, ⸨prog| movq $b-a, %rax ⸩, ⸨prog|
.longest:
  nop
⸩].allM agreesWithCombinatorParser

end data_words

section error_reporting

local elab "elabX64% " s:str : term => elabX64 s.getString

/-- error: <input>:1:5: unexpected end of input -/
#guard_msgs in
#check elabX64% ".long"

/-- error: <input>:1:12: expected x64_reg_name -/
#guard_msgs in
#check elabX64% "xorq %rax, %unlikely"

/-- error: type error: w64 != w32 -/
#guard_msgs in
#check ⸨prog| mov (%rax, %ebx), %rax ⸩

/-- error: can't have two memory operands -/
#guard_msgs in
#check ⸨prog| mov (%rax), (%rax) ⸩

/-- error: high byte register cannot be used for an addrexpr -/
#guard_msgs in
#check ⸨prog| mov $2, (%ah) ⸩

/-- error: <input>:1:9: unexpected end of input; expected ',' -/
#guard_msgs in
#check elabX64% "addq %rax"

/-- error: expected register or memory operand, got $ -/
#guard_msgs in
#check ⸨prog| xorq %rax, $1 ⸩

/-- error: can't have two memory operands -/
#guard_msgs in
#check ⸨prog| movq sym, sym2 ⸩

/-- error: absolute branch targets are not supported -/
#guard_msgs in
#check ⸨prog| jmp 0x10 ⸩

/-- error: <input>:1:4: unexpected end of input -/
#guard_msgs in
#check elabX64% "addq"

/-- error: <input>:3:2: expected ',' -/
#guard_msgs in
#check elabX64% "
  addq %rax
  cmpq $10, %rax
"

/-- error: type error: w64 != w32 -/
#guard_msgs in
#check ⸨prog| movq %eax, %rbx ⸩

/-- error: invalid scale 3, must be 1, 2, 4, or 8 -/
#guard_msgs in
#check ⸨prog| movq (%rax, %rcx, 3), %rbx ⸩

/-- error: <input>:1:16: unexpected element; expected ';' -/
#guard_msgs in
#check elabX64% "movq %rax, %rbx garbage"

/-- error: <input>:1:9: unexpected element; expected ';' -/
#guard_msgs in
#check elabX64% "shlq %rcx, %rax"

/-- error: <input>:1:0: expected end of input -/
#guard_msgs in
#check elabX64% "foo\n:"

end error_reporting

section syntax_cat_and_include

/--
info: ⸨prog|
  loop:
  addq $1, %rax
  jnz loop⸩ : List Directive
-/
#guard_msgs in
#check ⸨prog|
  loop:
    addq $1, %rax
    jnz loop
⸩

/--
info: ⸨prog|
  nop⸩ : List Directive
-/
#guard_msgs in
#check include_x64 "Kraken/X64/Test/asm/test_nop.S"

local elab "elabX64% " s:str : term => elabX64 s.getString

-- Tabs, as in compiler output, are whitespace: before a mnemonic, after it, and after a label.
theorem test_x64_tabs :
    elabX64% "\tmovq\t%rax,\t%rbx\nfoo:\tnop\t# comment" = ⸨prog|
      movq %rax, %rbx
    foo:
      nop
    ⸩ := rfl

-- Tabs in the literals of antiquotations are kept.
theorem test_x64_tabs_antiquot :
    elabX64% "❰Kraken.Directive.label \"a\tb\"❱\n\tnop" =
      [Kraken.Directive.label "a\tb", ⸨dir| nop ⸩] := rfl

/--
info: ⸨prog|
  aa.1.aa.1:
  jmp .L.str.1.llvm.12345⸩ : List Directive
-/
#guard_msgs in
#check ⸨prog|
  aa.1.aa.1:
    jmp .L.str.1.llvm.12345
⸩

/-- info: ⸨dir| addq $1, %rax ⸩ : Kraken.Directive Instr ConstExpr -/
#guard_msgs in
#check ⸨dir| addq $1, %rax ⸩

/-- info: ⸨dir 1| addq $1, %rax ⸩ : Sized Directive -/
#guard_msgs (whitespace := lax) in
variable {p : Program} [l : Kraken.Layout p] in
#check ({directive := ⸨dir| addq $1, %rax ⸩, size := l.size 1} : Sized Directive)

/--
info: ⸨prog|
  tzcnt %rax, %rbx
  lzcnt %rax, %rcx
  bsf %eax, %ecx
  bsr %eax, %ecx
  popcnt %rax, %rbx
  btq $3, %rax
  btsq $3, %rax
  btrq $3, %rax
  btcq $3, %rax
  btb $3, %al
  btcb $3, %al
  xchgq %rax, (%rsp)
  xchgq %rax, (%rsp)
  rorx $7, %rax, %rbx
  shlx %rcx, (%rsp), %rax
  shrx %ecx, %eax, %edx
  sarx %rcx, %rax, %rbx
  andn (%rsp), %rax, %rbx
  andn %ecx, %eax, %edx
  bextr %rcx, (%rsp), %rax
  bextr %ecx, %eax, %edx
  blsi (%rsp), %rax
  blsmsk %eax, %ebx
  blsr %rcx, %rdx
  bzhi %rcx, (%rsp), %rax
  bzhi %ecx, %eax, %edx
  pdep (%rsp), %rax, %rbx
  pdep %ecx, %eax, %edx
  pext (%rsp), %rax, %rbx
  pext %ecx, %eax, %edx
  vmovaps %ymm0, %ymm1
  vmovdqa %ymm3, %ymm4
  vmovdqu (%rsp), %zmm6
  vzeroupper⸩ : List Directive
-/
#guard_msgs (whitespace := lax) in
#check ⸨prog|
  tzcnt %rax, %rbx
  lzcnt %rax, %rcx
  bsf %eax, %ecx
  bsr %eax, %ecx
  popcnt %rax, %rbx
  btq $3, %rax
  btsq $3, %rax
  btrq $3, %rax
  btcq $3, %rax
  bt $3, %al
  btcb $3, %al
  xchgq %rax, (%rsp)
  xchgq (%rsp), %rax
  rorx $7, %rax, %rbx
  shlx %rcx, (%rsp), %rax
  shrx %ecx, %eax, %edx
  sarx %rcx, %rax, %rbx
  andnq (%rsp), %rax, %rbx
  andnl %ecx, %eax, %edx
  bextrq %rcx, (%rsp), %rax
  bextrl %ecx, %eax, %edx
  blsiq (%rsp), %rax
  blsmskl %eax, %ebx
  blsrq %rcx, %rdx
  bzhiq %rcx, (%rsp), %rax
  bzhil %ecx, %eax, %edx
  pdepq (%rsp), %rax, %rbx
  pdepl %ecx, %eax, %edx
  pextq (%rsp), %rax, %rbx
  pextl %ecx, %eax, %edx
  vmovaps %ymm0, %ymm1
  vmovdqa %ymm3, %ymm4
  vmovdqu (%rsp), %zmm6
  vzeroupper
⸩

end syntax_cat_and_include

section antiquotations

variable {w : Width} (r : Reg w) (q : Reg .W64) (r64 : Reg64) (v : AvxReg .W256)

-- Test: an antiquoted register decides the width of its instruction, which may be a variable
/--
info: ⸨prog|
  add $2, %❰r❱⸩ : List Directive
-/
#guard_msgs in
#check ⸨prog| add $2, %❰r❱ ⸩

-- Test: antiquoted and concrete registers unify
/--
info: ⸨prog|
  movq %rax, %❰q❱⸩ : List Directive
-/
#guard_msgs in
#check ⸨prog| mov %rax, %❰q❱ ⸩

-- Test: a width suffix must agree with the antiquoted register's width
/--
error: Type mismatch
  r
has type
  Reg w
but is expected to have type
  Reg Width.W64
-/
#guard_msgs in
#check ⸨prog| addq $1, %❰r❱ ⸩

/-- error: type error: w != w32 -/
#guard_msgs in
#check ⸨prog| add %❰r❱, %eax ⸩

-- Test: in address positions, antiquotations denote `Reg64`
/--
info: ⸨prog|
  movq 8(%❰r64❱, %rax, 4), %rcx⸩ : List Directive
-/
#guard_msgs in
#check ⸨prog| mov 8(%❰r64❱, %rax, 4), %rcx ⸩

-- Test: AVX registers
/--
info: ⸨prog|
  vmovups (%rax), %❰v❱⸩ : List Directive
-/
#guard_msgs in
#check ⸨prog| vmovups (%rax), %❰v❱ ⸩

-- Test: a width that no operand or suffix determines is an error
/-- error: could not infer operand width -/
#guard_msgs in
#check ⸨prog| add $1, (%rax) ⸩

-- Test: the source of a widening move must be narrower than its destination
/-- error: source width w64 must be narrower than destination width w16 -/
#guard_msgs in
#check ⸨prog| movsx %rax, %bx ⸩

-- Test: antiquotations for operands, instructions and directives
variable (o : Operand .W32) (rm : RegOrMem w) (av : AvxRegOrMem .W128) (rt : RelRegOrMem) (i : Instr) (d : Directive)

/--
info: ⸨prog|
  addl ❰o❱, %eax⸩ : List Directive
-/
#guard_msgs in
#check ⸨prog| add ❰o❱, %eax ⸩

/--
info: ⸨prog|
  inc ❰rm❱⸩ : List Directive
-/
#guard_msgs in
#check ⸨prog| inc ❰rm❱ ⸩

/--
info: ⸨prog|
  movaps ❰av❱, %xmm1⸩ : List Directive
-/
#guard_msgs in
#check ⸨prog| movaps ❰av❱, %xmm1 ⸩

/--
info: ⸨prog|
  jmp ❰rt❱⸩ : List Directive
-/
#guard_msgs in
#check ⸨prog| jmp ❰rt❱ ⸩

/--
info: ⸨prog|
  ❰Directive.instr i❱
  ❰d❱
  ret⸩ : List Directive
-/
#guard_msgs in
#check ⸨prog| ❰.instr i❱; ❰d❱; ret ⸩

/--
info: ⸨prog|
  foo:
  ret⸩ : List Directive
-/
#guard_msgs in
#check ⸨prog| ❰.label "foo"❱; ❰.instr <| .regular .W64 .W64 .ret❱ ⸩

-- Test: label antiquotations (`x64_ident`)
variable (lbl : Kraken.Label)

/--
info: ⸨prog|
  ❰lbl❱:
  ret⸩ : List Directive
-/
#guard_msgs in
#check ⸨prog| ❰lbl❱: ret ⸩

/--
info: ⸨prog|
  jz ❰lbl❱⸩ : List Directive
-/
#guard_msgs in
#check ⸨prog| jz ❰lbl❱ ⸩

/--
info: ⸨prog|
  movq $❰lbl❱, %rax⸩ : List Directive
-/
#guard_msgs in
#check ⸨prog| movq $❰lbl❱, %rax ⸩

/--
info: ⸨prog|
  movq $❰lbl❱+8, %rax⸩ : List Directive
-/
#guard_msgs in
#check ⸨prog| movq $❰lbl❱+8, %rax ⸩

/--
info: ⸨prog|
  movq $❰lbl❱-8, %rax⸩ : List Directive
-/
#guard_msgs in
#check ⸨prog| movq $❰lbl❱-8, %rax ⸩

/--
info: ⸨prog|
  lea ❰lbl❱(%rip), %rax⸩ : List Directive
-/
#guard_msgs in
#check ⸨prog| leaq ❰lbl❱(%rip), %rax ⸩

/--
info: ⸨prog|
  movq ❰lbl❱+8(%rip), %rax⸩ : List Directive
-/
#guard_msgs in
#check ⸨prog| movq ❰lbl❱+8(%rip), %rax ⸩

/--
info: ⸨prog|
  movq ❰lbl❱-8(%rax, %rcx, 4), %rdx⸩ : List Directive
-/
#guard_msgs in
#check ⸨prog| movq ❰lbl❱-8(%rax, %rcx, 4), %rdx ⸩

/--
info: ⸨prog|
  movq ❰lbl❱+8, %rax⸩ : List Directive
-/
#guard_msgs in
#check ⸨prog| movq ❰lbl❱+8, %rax ⸩

/--
info: ⸨prog|
  .long ❰lbl❱-start⸩ : List Directive
-/
#guard_msgs in
#check ⸨prog| .long ❰lbl❱ - start ⸩

/--
error: Type mismatch
  r
has type
  Reg w
but is expected to have type
  Label
-/
#guard_msgs in
#check ⸨prog| jz ❰r❱ ⸩

-- Test: `Int64` / `ConstExpr` antiquotations (`x64_const` and `x64_operand`)
variable (imm : Int64) (ce : ConstExpr)

/--
info: ⸨prog|
  movq $❰imm❱, %rax⸩ : List Directive
-/
#guard_msgs in
#check ⸨prog| mov $❰imm❱, %rax ⸩

/--
info: ⸨prog|
  movq $❰imm❱, %rax⸩ : List Directive
-/
#guard_msgs in
#check ⸨prog| mov ❰imm❱, %rax ⸩

/--
info: ⸨prog|
  movl $❰imm❱, %eax⸩ : List Directive
-/
#guard_msgs in
#check ⸨prog| mov ❰imm❱, %eax ⸩

/--
info: ⸨prog|
  pushq $❰imm❱⸩ : List Directive
-/
#guard_msgs in
#check ⸨prog| push ❰imm❱ ⸩

/--
info: ⸨prog|
  movq ❰imm❱(%rsp), %rax⸩ : List Directive
-/
#guard_msgs in
#check ⸨prog| movq ❰imm❱(%rsp), %rax ⸩

/--
info: ⸨prog|
  movq ❰imm❱(%rip), %rax⸩ : List Directive
-/
#guard_msgs in
#check ⸨prog| movq ❰imm❱(%rip), %rax ⸩

/--
info: ⸨prog|
  movq $❰ce❱, %rax⸩ : List Directive
-/
#guard_msgs in
#check ⸨prog| mov $❰ce❱, %rax ⸩

end antiquotations

-- Test: flag control instructions (`cld`/`std`), string parser and `⸨prog| ⸩` syntax
/--
info: ⸨prog|
  cld
  std⸩ : List Directive
-/
#guard_msgs (whitespace := lax) in
#check ⸨prog|
cld
std
⸩

/--
info: ⸨prog|
  cld
  std⸩ : List Directive
-/
#guard_msgs (whitespace := lax) in
#check ⸨prog| cld; std ⸩

-- Test: `jrcxz`/`jecxz`/`jcxz` pick the address size from the mnemonic
/--
info: ⸨prog|
  jrcxz l
  jecxz l
  jcxz l⸩ : List Directive
-/
#guard_msgs (whitespace := lax) in
#check ⸨prog| jrcxz l; jecxz l; jcxz l ⸩

section
variable (lbl : Kraken.Label)

/--
info: ⸨prog|
  jrcxz ❰lbl❱
  jecxz ❰lbl❱
  jcxz ❰lbl❱⸩ : List Directive
-/
#guard_msgs (whitespace := lax) in
#check ⸨prog| jrcxz ❰lbl❱; jecxz ❰lbl❱; jcxz ❰lbl❱ ⸩

-- Test: `loop*`/`loope*`/`loopne*` and 32-bit/16-bit address-size forms
/--
info: ⸨prog|
  loop l
  loope l
  loopne l
  loopl l
  loopel l
  loopnel l
  loopw l
  loopew l
  loopnew l⸩ : List Directive
-/
#guard_msgs (whitespace := lax) in
#check ⸨prog| loop l; loope l; loopne l; loopl l; loopel l; loopnel l; loopw l; loopew l; loopnew l ⸩

/--
info: ⸨prog|
  loop ❰lbl❱
  loopl ❰lbl❱
  loopel ❰lbl❱
  loopnel ❰lbl❱
  loopw ❰lbl❱
  loopew ❰lbl❱
  loopnew ❰lbl❱⸩ : List Directive
-/
#guard_msgs (whitespace := lax) in
#check ⸨prog| loop ❰lbl❱; loopl ❰lbl❱; loopel ❰lbl❱; loopnel ❰lbl❱; loopw ❰lbl❱; loopew ❰lbl❱; loopnew ❰lbl❱ ⸩
end

#guard ⸨instr| loopq l ⸩ = ⸨instr| loop l ⸩
#guard ⸨instr| loopz l ⸩ = ⸨instr| loope l ⸩
#guard ⸨instr| loopnz l ⸩ = ⸨instr| loopne l ⸩
#guard ⸨instr| loopzq l ⸩ = ⸨instr| loope l ⸩
#guard ⸨instr| loopnzq l ⸩ = ⸨instr| loopne l ⸩
#guard ⸨instr| loopzl l ⸩ = ⸨instr| loopel l ⸩
#guard ⸨instr| loopnzl l ⸩ = ⸨instr| loopnel l ⸩
#guard ⸨instr| loopzw l ⸩ = ⸨instr| loopew l ⸩
#guard ⸨instr| loopnzw l ⸩ = ⸨instr| loopnew l ⸩
#guard ⸨instr| addr32 loop l ⸩ = ⸨instr| loopl l ⸩
#guard ⸨instr| addr32 loope l ⸩ = ⸨instr| loopel l ⸩
#guard ⸨instr| addr32 loopne l ⸩ = ⸨instr| loopnel l ⸩

/-- error: cannot combine addr32 with 'l' suffix -/
#guard_msgs in
#check ⸨prog| addr32 loopl l ⸩

section string_instructions

run_meta do
  assert! ← [
    ⸨prog|
movsb
movsq
rep movsb
rep movsl
stosw
rep stosb
rep stosq
⸩,
    ⸨prog|
addr32 movsb
addr32 rep movsq
addr32 stosl
addr32 rep stosw
⸩
  ].allM agreesWithCombinatorParser

#guard ⸨instr| addr32 rep movsb ⸩ = Instr.regular .W32 .W8 (.movs true)
#guard ⸨instr| stosq ⸩ = Instr.regular .W64 .W64 (.stos false)

/--
info: ⸨prog|
  rep movsb
  movsq
  addr32 rep stosl
  addr32 stosw⸩ : List Directive
-/
#guard_msgs in
#check ⸨prog|
  rep movsb
  movsq
  addr32 rep stosl
  addr32 stosw
⸩

end string_instructions

section sse_and_vex

run_meta do
  assert! ← [
    ⸨prog|
movdqu (%rsp), %xmm0
movdqa %xmm1, 16(%rsp)
paddd (%rax), %xmm2
pshufb %xmm3, %xmm4
⸩,
    ⸨prog|
pshufd $0x1b, %xmm5, %xmm6
palignr $8, (%rsp), %xmm7
pblendw $0xf0, %xmm8, %xmm9
⸩,
    ⸨prog|
vmovdqu (%rsp), %ymm0
vmovd %eax, %xmm0
vmovd %xmm1, 16(%rsp)
vmovq %rax, %xmm0
vmovq %xmm3, %xmm2
vmovq %xmm1, 24(%rsp)
vzeroupper
⸩,
    ⸨prog|
seto %al
setno %bl
sets %cl
setns %dl
setp %sil
setnp %dil
setge %r8b
setg %r9b
⸩,
    ⸨prog|
sha256rnds2 %xmm0, %xmm2, %xmm1
sha256rnds2 (%rax), %xmm3
sha256rnds2 %xmm0, %xmm4
sha256msg1 %xmm4, %xmm5
sha256msg2 16(%rsp), %xmm6
⸩,
    ⸨prog|
vmovdqu32 (%rsp), %zmm0
vmovdqa32 %zmm1, 64(%rsp)
vpaddd %zmm2, %zmm3, %zmm4
vpaddd (%rax), %ymm5, %ymm6
vprord $7, %zmm7, %zmm8
vpsrld $3, %xmm9, %xmm10
vpternlogd $0xca, %zmm11, %zmm12, %zmm13
vpternlogd $0x96, 64(%rsp), %zmm14, %zmm31
⸩,
    ⸨prog|
vpshufb %zmm0, %zmm1, %zmm2
vpshufb (%rax), %ymm3, %ymm4
vshufps $0x44, %zmm5, %zmm6, %zmm7
vshufps $0xdd, 64(%rsp), %xmm8, %xmm9
vpermi2q %zmm10, %zmm11, %zmm12
vpermi2d (%rsp), %zmm13, %zmm24
vinserti64x4 $1, %ymm14, %zmm15, %zmm16
vinserti64x4 $0, 32(%rsp), %zmm17, %zmm18
⸩,
    ⸨prog|
vpslld $3, %xmm1, %xmm2
vpslld $10, (%rsp), %ymm3
vpslld $31, %zmm4, %zmm5
vpsllw $3, %xmm1, %xmm2
vpsllq $63, (%rsp), %zmm3
vpslld %xmm1, %ymm2, %ymm3
vpsllq (%rax), %zmm4, %zmm5
vpsrlw $3, %xmm1, %xmm2
vpsrlq $63, (%rsp), %zmm3
vpsrld %xmm1, %ymm2, %ymm3
vpsrlq (%rax), %zmm4, %zmm5
vprorq $7, %zmm7, %zmm8
vprorq $63, (%rsp), %ymm9
paddb (%rax), %xmm2
paddw %xmm3, %xmm4
paddq %xmm5, %xmm6
vpaddb %ymm1, %ymm2, %ymm3
vpaddw (%rax), %zmm4, %zmm5
vpaddq %xmm6, %xmm7, %xmm8
vpermi2w %zmm1, %zmm2, %zmm3
vpermi2b (%rax), %ymm4, %ymm5
pand (%rax), %xmm2
pandn %xmm3, %xmm4
por 16(%rsp), %xmm5
pxor %xmm0, %xmm1
pslld $3, %xmm1
psllq %xmm2, %xmm3
psllw (%rax), %xmm4
psrld $31, %xmm5
psrlw %xmm6, %xmm7
psrlq 16(%rsp), %xmm8
vmovdqa (%rsp), %xmm0
vmovdqa %ymm1, 32(%rsp)
vmovdqa %ymm2, %ymm3
vpand %xmm0, %xmm1, %xmm2
vpandn (%rax), %ymm3, %ymm4
vpor %ymm5, %ymm6, %ymm7
vpxor 32(%rsp), %xmm8, %xmm15
punpcklbw %xmm1, %xmm2
punpcklwd (%rax), %xmm3
punpckldq %xmm4, %xmm5
punpcklqdq 16(%rsp), %xmm6
punpckhbw (%rax), %xmm7
punpckhwd %xmm8, %xmm9
punpckhdq 16(%rsp), %xmm10
punpckhqdq %xmm11, %xmm12
vpunpcklbw %xmm1, %xmm2, %xmm3
vpunpcklwd (%rax), %ymm4, %ymm5
vpunpckldq %zmm6, %zmm7, %zmm8
vpunpcklqdq 32(%rsp), %ymm9, %ymm10
vpunpckhbw %zmm1, %zmm2, %zmm3
vpunpckhwd %ymm4, %ymm5, %ymm6
vpunpckhdq (%rax), %xmm7, %xmm8
vpunpckhqdq %ymm9, %ymm10, %ymm11
vperm2i128 $0x20, %ymm1, %ymm2, %ymm3
vperm2i128 $0x31, (%rax), %ymm4, %ymm5
pclmulqdq $0x00, %xmm1, %xmm2
pclmulqdq $0x11, 16(%rsp), %xmm3
vpclmulqdq $0x01, %xmm1, %xmm2, %xmm3
vpclmulqdq $0x10, (%rax), %ymm4, %ymm5
vpclmulqdq $0x11, %zmm6, %zmm7, %zmm31
vpbroadcastb %xmm1, %xmm2
vpbroadcastw (%rax), %ymm3
vpbroadcastd %eax, %ymm4
vpbroadcastq %rax, %zmm5
vbroadcasti128 (%rsp), %ymm6
vbroadcasti32x4 16(%rax), %ymm7
vbroadcasti32x4 (%rsp), %zmm8
vbroadcasti64x2 (%rax), %ymm9
vbroadcasti64x2 32(%rsp), %zmm10
vbroadcasti32x8 (%rax), %zmm11
vbroadcasti64x4 64(%rsp), %zmm12
⸩
  ].allM agreesWithCombinatorParser

/-- error: vmovd takes no two xmm operands -/
#guard_msgs in
#check ⸨prog| vmovd %xmm0, %xmm1 ⸩

/-- error: the implicit operand of sha256rnds2 is %xmm0 -/
#guard_msgs in
#check ⸨prog| sha256rnds2 %xmm1, %xmm2, %xmm3 ⸩

/-- error: type error: w128 != w256 -/
#guard_msgs in
#check ⸨prog| sha256msg1 %ymm1, %ymm2 ⸩

-- An operation width other than the SHA operands' 128 bits is not canonical and prints as a term.
/--
info: ⸨prog|
  ❰Directive.instr
      (avx Width.W64 AvxWidth.W256 (AvxOperation.sha256msg1 ↑(⸨reg| %xmm1 ⸩) ↑(⸨reg| %xmm2 ⸩)))❱⸩ : List Directive
-/
#guard_msgs in
#check ([.instr (.avx .W64 .W256 (.sha256msg1 (.avx (.xmm .mm1)) (.avx (.xmm .mm2))))] : Program)

/-- error: type error: w256 != w512 -/
#guard_msgs in
#check ⸨prog| vinserti64x4 $1, %zmm14, %zmm15, %zmm16 ⸩

/--
info: ⸨prog|
  vmovd %eax, %xmm0
  vmovq %xmm0, 24(%rsp)
  pshufd $27, %xmm5, %xmm6
  vzeroupper
  sha256rnds2 %xmm0, %xmm2, %xmm1
  sha256msg1 %xmm4, %xmm5
  sha256msg2 16(%rsp), %xmm6
  vmovdqu32 (%rsp), %zmm0
  vmovdqa32 %zmm1, 64(%rsp)
  vpaddd %zmm2, %zmm3, %zmm4
  vprord $7, %zmm7, %zmm8
  vpsrld $3, %xmm9, %xmm10
  vpternlogd $202, %zmm11, %zmm12, %zmm13
  vpermi2q %zmm10, %zmm11, %zmm12
  vinserti64x4 $1, 32(%rsp), %zmm15, %zmm16⸩ : List Directive
-/
#guard_msgs in
#check ⸨prog|
  vmovd %eax, %xmm0
  vmovq %xmm0, 24(%rsp)
  pshufd $0x1b, %xmm5, %xmm6
  vzeroupper
  sha256rnds2 %xmm0, %xmm2, %xmm1
  sha256msg1 %xmm4, %xmm5
  sha256msg2 16(%rsp), %xmm6
  vmovdqu32 (%rsp), %zmm0
  vmovdqa32 %zmm1, 64(%rsp)
  vpaddd %zmm2, %zmm3, %zmm4
  vprord $7, %zmm7, %zmm8
  vpsrld $3, %xmm9, %xmm10
  vpternlogd $0xca, %zmm11, %zmm12, %zmm13
  vpermi2q %zmm10, %zmm11, %zmm12
  vinserti64x4 $1, 32(%rsp), %zmm15, %zmm16
⸩

variable (rest : List Directive) in
/--
info: ⸨prog|
    addq $1, %rax⸩ ++
  rest : List (Kraken.Directive Instr ConstExpr)
-/
#guard_msgs in
#check (⸨dir| addq $1, %rax ⸩ :: rest)

/--
info: ⸨prog|
  movd %eax, %xmm0
  movd 4(%rsp), %xmm1
  movd %xmm1, %r8d
  movq %rax, %xmm2
  movq %xmm2, 24(%rsp)
  pcmpeqb %xmm7, %xmm8
  pcmpeqw 16(%rsp), %xmm9
  pcmpeqd %xmm7, %xmm8
  pcmpeqd 16(%rsp), %xmm9
  pcmpeqq %xmm1, %xmm2
  vpcmpeqb %ymm7, %ymm8, %ymm9
  vpcmpeqw (%rax), %xmm1, %xmm2
  vpcmpeqd %ymm7, %ymm8, %ymm9
  vpcmpeqd (%rax), %xmm1, %xmm2
  vpcmpeqq %ymm3, %ymm4, %ymm5
  vpermb %xmm1, %xmm2, %xmm3
  vpermw (%rsi), %ymm4, %ymm5
  vpermd %ymm10, %ymm11, %ymm12
  vpermd (%rsi), %ymm2, %ymm3
  vpermq %zmm10, %zmm11, %zmm12⸩ : List Directive
-/
#guard_msgs in
#check ⸨prog|
  movd %eax, %xmm0
  movd 4(%rsp), %xmm1
  movd %xmm1, %r8d
  movq %rax, %xmm2
  movq %xmm2, 24(%rsp)
  pcmpeqb %xmm7, %xmm8
  pcmpeqw 16(%rsp), %xmm9
  pcmpeqd %xmm7, %xmm8
  pcmpeqd 16(%rsp), %xmm9
  pcmpeqq %xmm1, %xmm2
  vpcmpeqb %ymm7, %ymm8, %ymm9
  vpcmpeqw (%rax), %xmm1, %xmm2
  vpcmpeqd %ymm7, %ymm8, %ymm9
  vpcmpeqd (%rax), %xmm1, %xmm2
  vpcmpeqq %ymm3, %ymm4, %ymm5
  vpermb %xmm1, %xmm2, %xmm3
  vpermw (%rsi), %ymm4, %ymm5
  vpermd %ymm10, %ymm11, %ymm12
  vpermd (%rsi), %ymm2, %ymm3
  vpermq %zmm10, %zmm11, %zmm12
⸩

end sse_and_vex

section prefetch_instructions

#guard ⸨prog|
    prefetcht0 (%rax)
    prefetcht1 64(%rsi, %rcx, 4)
    prefetcht2 (%eax)
    prefetchnta sym(%rip)
    prefetcht0 16(, %rdx, 8)
    prefetchnta 4096
  ⸩ = [
    .instr (.regular .W64 .W64 (.prefetch .t0 ⟨some (.reg .rax), none, .int64 0⟩)),
    .instr (.regular .W64 .W64 (.prefetch .t1 ⟨some (.reg .rsi), some ⟨.rcx, .W32⟩, .int64 64⟩)),
    .instr (.regular .W32 .W64 (.prefetch .t2 ⟨some (.reg .rax), none, .int64 0⟩)),
    .instr (.regular .W64 .W64
      (.prefetch .nta ⟨some .rip, none, .sub (.label "sym") .after_current_instruction⟩)),
    .instr (.regular .W64 .W64 (.prefetch .t0 ⟨none, some ⟨.rdx, .W64⟩, .int64 16⟩)),
    .instr (.regular .W64 .W64 (.prefetch .nta ⟨none, none, .int64 4096⟩))
  ]

run_meta do
  let p : Program := ⸨prog|
    prefetcht0 (%rax)
    prefetcht1 64(%rsi, %rcx, 4)
    prefetcht2 (%eax)
    prefetchnta sym(%rip)
    prefetcht0 16(, %rdx, 8)
    prefetchnta 4096
  ⸩
  assert! ← agreesWithCombinatorParser p
  let printed := (← PrettyPrinter.ppExpr (toExpr p)).pretty
  assert! printed == "⸨prog|\n  prefetcht0 (%rax)\n  prefetcht1 64(%rsi, %rcx, 4)\n  prefetcht2 (%eax)\n  prefetchnta sym(%rip)\n  prefetcht0 16(, %rdx, 8)\n  prefetchnta 4096⸩"

end prefetch_instructions

#guard ⸨instr| divq %rcx ⸩ = Instr.regular .W64 .W64 (.div (.reg (.low .rcx .W64)))
#guard ⸨instr| idivb 8(%rsp) ⸩ = Instr.regular .W64 .W8 (.idiv (.mem { base := some (.reg .rsp), idx := none, disp := .int64 8 }))
#guard ⸨instr| idiv %r9w ⸩ = Instr.regular .W64 .W16 (.idiv (.reg (.low .r9 .W16)))

run_meta do
  let checkDelab (stx : TSyntax `term) (expected : String) : Elab.Term.TermElabM Unit := do
    let e ← Elab.Term.elabTerm stx none
    assert! (← PrettyPrinter.ppExpr e).pretty == expected
  Elab.Term.TermElabM.run' do
    checkDelab (← `(⸨prog| divq %rcx ⸩)) "⸨prog|\n  divq %rcx⸩"
    checkDelab (← `(⸨prog| idivb 8(%rsp) ⸩)) "⸨prog|\n  idivb 8(%rsp)⸩"
    checkDelab (← `(⸨prog| idiv %r9w ⸩)) "⸨prog|\n  idivw %r9w⸩"
  assert! ← [⸨prog|
    divq %rcx
    divl %eax
    divw 8(%rsp)
    divb %ah
    idivq (%rsp)
    idiv %r9w
    idivb 8(%rsp)
  ⸩].allM agreesWithCombinatorParser
  for text in ["divq %esi", "divl %rsi", "idivq %esi", "idivw %al"] do
    let accepted ← try
      let _ ← Kraken.X64.Parser.Meta.parse text
      pure true
    catch _ => pure false
    assert! !accepted

section avx2_bitwise

#guard ⸨instr| vpsllw $3, %xmm1, %xmm2 ⸩ =
  Instr.avx .W64 .W128 (.vpsll .W16 (.avx (.xmm .mm2)) (.avx (.xmm .mm1)) (.imm8 (.int64 3)))
#guard ⸨instr| vpslld %xmm1, %ymm2, %ymm3 ⸩ =
  Instr.avx .W64 .W256 (.vpsll .W32 (.avx (.ymm .mm3)) (.avx (.ymm .mm2)) (.regOrMem (.avx (.xmm .mm1))))
#guard ⸨instr| vpsllq (%rax), %zmm4, %zmm5 ⸩ =
  Instr.avx .W64 .W512 (.vpsll .W64 (.avx (.zmm .mm5)) (.avx (.zmm .mm4))
    (.regOrMem (.mem { base := some (.reg .rax), idx := none, disp := .int64 0 })))
#guard ⸨instr| vpsrlw %xmm1, %ymm2, %ymm3 ⸩ =
  Instr.avx .W64 .W256 (.vpsrl .W16 (.avx (.ymm .mm3)) (.avx (.ymm .mm2)) (.regOrMem (.avx (.xmm .mm1))))

/-- error: type error: w128 != w256 -/
#guard_msgs in
#check ⸨prog| vpslld %ymm1, %ymm2, %ymm3 ⸩

/--
info: ⸨prog|
  vpslld $10, (%rsp), %ymm3
  vpsllw %xmm1, %ymm2, %ymm3
  vpsllq (%rax), %zmm4, %zmm5
  vpsrlq $1, %xmm6, %xmm7
  vmovdqa %ymm1, 32(%rsp)
  vpandn (%rax), %ymm3, %ymm4
  vpxor %xmm0, %xmm1, %xmm2⸩ : List Directive
-/
#guard_msgs in
#check ⸨prog|
  vpslld $10, (%rsp), %ymm3
  vpsllw %xmm1, %ymm2, %ymm3
  vpsllq (%rax), %zmm4, %zmm5
  vpsrlq $1, %xmm6, %xmm7
  vmovdqa %ymm1, 32(%rsp)
  vpandn (%rax), %ymm3, %ymm4
  vpxor %xmm0, %xmm1, %xmm2
⸩

end avx2_bitwise

section packed_lanes

#guard ⸨instr| vprorq $7, %zmm7, %zmm8 ⸩ =
  Instr.avx .W64 .W512 (.vpror .W64 (.avx (.zmm .mm8)) (.avx (.zmm .mm7)) (.int64 7))
#guard ⸨instr| paddq %xmm5, %xmm6 ⸩ =
  Instr.avx .W64 .W128 (.padd .W64 (.avx (.xmm .mm6)) (.avx (.xmm .mm5)))
#guard ⸨instr| vpaddb %ymm1, %ymm2, %ymm3 ⸩ =
  Instr.avx .W64 .W256 (.vpadd .W8 (.avx (.ymm .mm3)) (.avx (.ymm .mm2)) (.avx (.ymm .mm1)))
#guard ⸨instr| pslld $3, %xmm1 ⸩ =
  Instr.avx .W64 .W128 (.psll .W32 (.avx (.xmm .mm1)) (.imm8 (.int64 3)))
#guard ⸨instr| psrlq %xmm2, %xmm3 ⸩ =
  Instr.avx .W64 .W128 (.psrl .W64 (.avx (.xmm .mm3)) (.regOrMem (.avx (.xmm .mm2))))
#guard ⸨instr| vpermi2w %zmm1, %zmm2, %zmm3 ⸩ =
  Instr.avx .W64 .W512 (.vpermi2 .W16 (.avx (.zmm .mm3)) (.avx (.zmm .mm2)) (.avx (.zmm .mm1)))
#guard ⸨instr| movd %eax, %xmm0 ⸩ =
  Instr.avx .W64 .W128 (.movToAvx .W32 (.xmm .mm0) (.reg (.low .rax .W32)))
#guard ⸨instr| movq %xmm2, %rax ⸩ =
  Instr.avx .W64 .W128 (.movFromAvx .W64 (.reg (.low .rax .W64)) (.xmm .mm2))
#guard ⸨instr| pcmpeqb %xmm1, %xmm2 ⸩ =
  Instr.avx .W64 .W128 (.pcmpeq .W8 (.avx (.xmm .mm2)) (.avx (.xmm .mm1)))
#guard ⸨instr| pcmpeqw %xmm1, %xmm2 ⸩ =
  Instr.avx .W64 .W128 (.pcmpeq .W16 (.avx (.xmm .mm2)) (.avx (.xmm .mm1)))
#guard ⸨instr| pcmpeqd %xmm1, %xmm2 ⸩ =
  Instr.avx .W64 .W128 (.pcmpeq .W32 (.avx (.xmm .mm2)) (.avx (.xmm .mm1)))
#guard ⸨instr| pcmpeqq %xmm1, %xmm2 ⸩ =
  Instr.avx .W64 .W128 (.pcmpeq .W64 (.avx (.xmm .mm2)) (.avx (.xmm .mm1)))
#guard ⸨instr| vpcmpeqb %ymm1, %ymm2, %ymm3 ⸩ =
  Instr.avx .W64 .W256 (.vpcmpeq .W8 (.avx (.ymm .mm3)) (.avx (.ymm .mm2)) (.avx (.ymm .mm1)))
#guard ⸨instr| vpcmpeqq %xmm1, %xmm2, %xmm3 ⸩ =
  Instr.avx .W64 .W128 (.vpcmpeq .W64 (.avx (.xmm .mm3)) (.avx (.xmm .mm2)) (.avx (.xmm .mm1)))
#guard ⸨instr| vpermb %xmm1, %xmm2, %xmm3 ⸩ =
  Instr.avx .W64 .W128 (.vperm .W8 (.avx (.xmm .mm3)) (.avx (.xmm .mm2)) (.avx (.xmm .mm1)))
#guard ⸨instr| vpermq %zmm1, %zmm2, %zmm3 ⸩ =
  Instr.avx .W64 .W512 (.vperm .W64 (.avx (.zmm .mm3)) (.avx (.zmm .mm2)) (.avx (.zmm .mm1)))

/--
info: ⸨prog|
  vprord $7, %zmm7, %zmm8
  vprorq $63, (%rsp), %ymm9
  paddw %xmm3, %xmm4
  vpaddb %ymm1, %ymm2, %ymm3
  vpermi2b (%rax), %ymm4, %ymm5
  pandn %xmm3, %xmm4
  pxor (%rax), %xmm1
  psllw (%rax), %xmm4
  psrld $31, %xmm5⸩ : List Directive
-/
#guard_msgs in
#check ⸨prog|
  vprord $7, %zmm7, %zmm8
  vprorq $63, (%rsp), %ymm9
  paddw %xmm3, %xmm4
  vpaddb %ymm1, %ymm2, %ymm3
  vpermi2b (%rax), %ymm4, %ymm5
  pandn %xmm3, %xmm4
  pxor (%rax), %xmm1
  psllw (%rax), %xmm4
  psrld $31, %xmm5
⸩

end packed_lanes

section unpack

#guard ⸨instr| punpcklbw %xmm1, %xmm2 ⸩ =
  Instr.avx .W64 .W128 (.punpckl .W8 (.avx (.xmm .mm2)) (.avx (.xmm .mm1)))
#guard ⸨instr| punpckhqdq (%rax), %xmm3 ⸩ =
  Instr.avx .W64 .W128 (.punpckh .W64 (.avx (.xmm .mm3))
    (.mem { base := some (.reg .rax), idx := none, disp := .int64 0 }))
#guard ⸨instr| vpunpcklwd %ymm1, %ymm2, %ymm3 ⸩ =
  Instr.avx .W64 .W256 (.vpunpckl .W16 (.avx (.ymm .mm3)) (.avx (.ymm .mm2)) (.avx (.ymm .mm1)))
#guard ⸨instr| vpunpckhdq %zmm1, %zmm2, %zmm3 ⸩ =
  Instr.avx .W64 .W512 (.vpunpckh .W32 (.avx (.zmm .mm3)) (.avx (.zmm .mm2)) (.avx (.zmm .mm1)))
#guard ⸨instr| vperm2i128 $0x20, (%rax), %ymm2, %ymm3 ⸩ =
  Instr.avx .W64 .W256 (.vperm2i128 (.avx (.ymm .mm3)) (.avx (.ymm .mm2))
    (.mem { base := some (.reg .rax), idx := none, disp := .int64 0 }) (.int64 0x20))

/-- error: type error: w256 != w128 -/
#guard_msgs in
#check ⸨prog| vperm2i128 $0x20, %xmm1, %xmm2, %xmm3 ⸩

/--
info: ⸨prog|
  punpcklbw %xmm1, %xmm2
  punpckldq (%rax), %xmm3
  punpckhwd %xmm4, %xmm5
  punpckhqdq 16(%rsp), %xmm6
  vpunpcklwd (%rax), %ymm4, %ymm5
  vpunpcklqdq %zmm6, %zmm7, %zmm8
  vpunpckhbw %xmm1, %xmm2, %xmm3
  vpunpckhdq 32(%rsp), %ymm9, %ymm10
  vperm2i128 $49, (%rax), %ymm4, %ymm5⸩ : List Directive
-/
#guard_msgs in
#check ⸨prog|
  punpcklbw %xmm1, %xmm2
  punpckldq (%rax), %xmm3
  punpckhwd %xmm4, %xmm5
  punpckhqdq 16(%rsp), %xmm6
  vpunpcklwd (%rax), %ymm4, %ymm5
  vpunpcklqdq %zmm6, %zmm7, %zmm8
  vpunpckhbw %xmm1, %xmm2, %xmm3
  vpunpckhdq 32(%rsp), %ymm9, %ymm10
  vperm2i128 $0x31, (%rax), %ymm4, %ymm5
⸩

end unpack

section clmul

#guard ⸨instr| pclmulqdq $0x10, (%rax), %xmm1 ⸩ =
  Instr.avx .W64 .W128 (.pclmulqdq (.avx (.xmm .mm1))
    (.mem { base := some (.reg .rax), idx := none, disp := .int64 0 }) (.int64 0x10))
#guard ⸨instr| vpclmulqdq $0x01, %xmm1, %xmm2, %xmm3 ⸩ =
  Instr.avx .W64 .W128 (.vpclmulqdq (.avx (.xmm .mm3)) (.avx (.xmm .mm2)) (.avx (.xmm .mm1)) (.int64 0x01))
#guard ⸨instr| vpclmulqdq $0x11, (%rax), %zmm2, %zmm3 ⸩ =
  Instr.avx .W64 .W512 (.vpclmulqdq (.avx (.zmm .mm3)) (.avx (.zmm .mm2))
    (.mem { base := some (.reg .rax), idx := none, disp := .int64 0 }) (.int64 0x11))

/-- error: type error: w128 != w256 -/
#guard_msgs in
#check ⸨prog| vpclmulqdq $0x00, %xmm1, %xmm2, %ymm3 ⸩

/--
info: ⸨prog|
  pclmulqdq $0, %xmm1, %xmm2
  pclmulqdq $17, 16(%rsp), %xmm3
  vpclmulqdq $1, %xmm4, %xmm5, %xmm6
  vpclmulqdq $16, (%rax), %ymm7, %ymm8
  vpclmulqdq $17, %zmm9, %zmm10, %zmm31⸩ : List Directive
-/
#guard_msgs in
#check ⸨prog|
  pclmulqdq $0x00, %xmm1, %xmm2
  pclmulqdq $0x11, 16(%rsp), %xmm3
  vpclmulqdq $0x01, %xmm4, %xmm5, %xmm6
  vpclmulqdq $0x10, (%rax), %ymm7, %ymm8
  vpclmulqdq $0x11, %zmm9, %zmm10, %zmm31
⸩

end clmul

section broadcast

#guard ⸨instr| vpbroadcastb %xmm1, %ymm2 ⸩ =
  Instr.avx .W64 .W256 (.vpbroadcast .W8 (.ymm .mm2) (.avx (.xmm .mm1)))
#guard ⸨instr| vpbroadcastb %eax, %zmm3 ⸩ =
  Instr.avx .W64 .W512 (.vpbroadcast .W8 (.zmm .mm3) (.reg (.low .rax .W32)))
#guard ⸨instr| vpbroadcastw (%rax), %xmm4 ⸩ =
  Instr.avx .W64 .W128 (.vpbroadcast .W16 (.xmm .mm4)
    (.mem { base := some (.reg .rax), idx := none, disp := .int64 0 }))
#guard ⸨instr| vpbroadcastq %rax, %zmm5 ⸩ =
  Instr.avx .W64 .W512 (.vpbroadcast .W64 (.zmm .mm5) (.reg (.low .rax .W64)))
#guard ⸨instr| vbroadcasti128 16(%rsp), %ymm6 ⸩ =
  Instr.avx .W64 .W256 (.vbroadcasti128 none (.ymm .mm6)
    { base := some (.reg .rsp), idx := none, disp := .int64 16 })
#guard ⸨instr| vbroadcasti32x4 (%rax), %zmm7 ⸩ =
  Instr.avx .W64 .W512 (.vbroadcasti128 (some .W32) (.zmm .mm7)
    { base := some (.reg .rax), idx := none, disp := .int64 0 })
#guard ⸨instr| vbroadcasti64x2 (%rax), %ymm8 ⸩ =
  Instr.avx .W64 .W256 (.vbroadcasti128 (some .W64) (.ymm .mm8)
    { base := some (.reg .rax), idx := none, disp := .int64 0 })
#guard ⸨instr| vbroadcasti32x8 (%rax), %zmm9 ⸩ =
  Instr.avx .W64 .W512 (.vbroadcasti256 .W32 (.zmm .mm9)
    { base := some (.reg .rax), idx := none, disp := .int64 0 })
#guard ⸨instr| vbroadcasti64x4 32(%rsp), %zmm10 ⸩ =
  Instr.avx .W64 .W512 (.vbroadcasti256 .W64 (.zmm .mm10)
    { base := some (.reg .rsp), idx := none, disp := .int64 32 })

/-- error: type error: w128 != w256 -/
#guard_msgs in
#check ⸨prog| vpbroadcastb %ymm1, %ymm2 ⸩

/-- error: type error: w32 != w8 -/
#guard_msgs in
#check ⸨prog| vpbroadcastb %al, %ymm2 ⸩

/-- error: type error: w32 != w64 -/
#guard_msgs in
#check ⸨prog| vpbroadcastd %rax, %ymm2 ⸩

/-- error: type error: w64 != w32 -/
#guard_msgs in
#check ⸨prog| vpbroadcastq %eax, %ymm2 ⸩

/-- error: type error: w256 != w128 -/
#guard_msgs in
#check ⸨prog| vbroadcasti128 (%rax), %xmm0 ⸩

/-- error: type error: w256 != w512 -/
#guard_msgs in
#check ⸨prog| vbroadcasti128 (%rax), %zmm0 ⸩

/-- error: type error: w512 != w256 -/
#guard_msgs in
#check ⸨prog| vbroadcasti32x8 (%rax), %ymm0 ⸩

/-- error: type error: w512 != w256 -/
#guard_msgs in
#check ⸨prog| vbroadcasti64x4 (%rax), %ymm0 ⸩

/--
info: ⸨prog|
  vpbroadcastb %xmm1, %xmm2
  vpbroadcastb %eax, %ymm3
  vpbroadcastw (%rax), %ymm4
  vpbroadcastd %edx, %zmm5
  vpbroadcastq %rax, %zmm6
  vpbroadcastq 8(%rsp), %zmm31
  vbroadcasti128 (%rsp), %ymm7
  vbroadcasti32x4 16(%rax), %ymm8
  vbroadcasti32x4 (%rsp), %zmm9
  vbroadcasti64x2 (%rax), %ymm10
  vbroadcasti64x2 32(%rsp), %zmm11
  vbroadcasti32x8 (%rax), %zmm12
  vbroadcasti64x4 64(%rsp), %zmm13⸩ : List _root_.Directive
-/
#guard_msgs in
#check ⸨prog|
  vpbroadcastb %xmm1, %xmm2
  vpbroadcastb %eax, %ymm3
  vpbroadcastw (%rax), %ymm4
  vpbroadcastd %edx, %zmm5
  vpbroadcastq %rax, %zmm6
  vpbroadcastq 8(%rsp), %zmm31
  vbroadcasti128 (%rsp), %ymm7
  vbroadcasti32x4 16(%rax), %ymm8
  vbroadcasti32x4 (%rsp), %zmm9
  vbroadcasti64x2 (%rax), %ymm10
  vbroadcasti64x2 32(%rsp), %zmm11
  vbroadcasti32x8 (%rax), %zmm12
  vbroadcasti64x4 64(%rsp), %zmm13
⸩

/--
info: fun r g s =>
  ⸨prog|
    vpbroadcastd %❰r❱, %ymm0
    vpbroadcastd %❰g❱, %ymm1
    vpbroadcastw ❰s❱, %xmm2⸩ : AvxReg AvxWidth.W128 → Reg Width.W32 → BroadcastSrc Width.W16 → List _root_.Directive
-/
#guard_msgs in
#check fun (r : AvxReg .W128) (g : Reg .W32) (s : BroadcastSrc .W16) => ⸨prog|
  vpbroadcastd %❰r❱, %ymm0
  vpbroadcastd %❰g❱, %ymm1
  vpbroadcastw ❰s❱, %xmm2
⸩

end broadcast

section nop_and_align

#guard ⸨prog|
    nop
    nop 5
    nop (%rax)
    nopl (%rax)
    nopw 0(%rax, %rax, 1)
    nop %eax
    nopq %rax
    .align 16
    .align 16, 0x90
    .nop
    .nop 4
    .nops 5
    .nops 0
  ⸩ = [
    .instr (.regular .W64 .W64 .nop),
    .instr (.regular .W64 .W64 .nop),
    .instr (.regular .W64 .W64 .nop),
    .instr (.regular .W64 .W64 .nop),
    .instr (.regular .W64 .W64 .nop),
    .instr (.regular .W64 .W64 .nop),
    .instr (.regular .W64 .W64 .nop),
    .align 16 none,
    .align 16 (some 0x90),
    .nop none,
    .nop (some 4),
    .nops 5,
    .nops 0
  ]

#guard ⸨instr| nop ⸩ = Instr.regular .W64 .W64 .nop
#guard ⸨instr| nopl (%rax) ⸩ = Instr.regular .W64 .W64 .nop
#guard ⸨dir| .align 16 ⸩ = .align 16 none
#guard ⸨dir| .align 16, 0x90 ⸩ = .align 16 (some 0x90)
#guard ⸨dir| .nop ⸩ = .nop none
#guard ⸨dir| .nop 4 ⸩ = .nop (some 4)
#guard ⸨dir| .nops 5 ⸩ = .nops 5

/--
info: ⸨prog|
  nop
  nop
  .align 16
  .align 16, 144
  .nop
  .nop 4
  .nops 5
  .align_lbl:
  .nop_lbl:
  .nops_lbl:
  ret⸩ : List Directive
-/
#guard_msgs in
#check ⸨prog|
  nop
  nopl 0(%rax, %rax, 1)
  .align 16
  .align 16, 0x90
  .nop
  .nop 4
  .nops 5
.align_lbl:
.nop_lbl:
.nops_lbl:
  ret
⸩

run_meta do
  assert! ← [⸨prog|
    nop
    .align 16
    .align 16, 0x90
    .nop
    .nop 4
    .nops 5
    .nops 0
  ⸩].allM agreesWithCombinatorParser

local elab "elabX64Nop% " s:str : term => elabX64 s.getString

/-- error: <input>:1:5: unexpected element; expected ';' or numeral -/
#guard_msgs in
#check elabX64Nop% ".nop foo"

/-- error: <input>:1:5: unexpected end of input; expected numeral -/
#guard_msgs in
#check elabX64Nop% ".nops"

/-- error: <input>:1:6: unexpected end of input; expected numeral -/
#guard_msgs in
#check elabX64Nop% ".align"

/-- error: <input>:1:4: unexpected end of input -/
#guard_msgs in
#check elabX64Nop% "nopw"

/-- error: <input>:1:4: unexpected element; expected ';' -/
#guard_msgs in
#check elabX64Nop% "nop $1"

end nop_and_align

section starred_indirect_targets

example : ⸨prog|
  call *%rax
  callq *(%rsp)
  call *foo(%rip)
  jmp *%r11
  jmpq *8(%rax)
  jmp *-8(%rsp)
  jmp *(, %rax, 8)
  jmp *(%eax)
  jmp *4096
  jmp *sym ⸩ =
  [.instr (.regular .W64 .W64 (.call (.reg .rax))),
   .instr (.regular .W64 .W64 (.call (.mem ⟨some (.reg .rsp), none, .int64 0⟩))),
   .instr (.regular .W64 .W64 (.call (.mem ⟨some .rip, none, .sub (.label "foo") .after_current_instruction⟩))),
   .instr (.regular .W64 .W64 (.jmp (.reg .r11))),
   .instr (.regular .W64 .W64 (.jmp (.mem ⟨some (.reg .rax), none, .int64 8⟩))),
   .instr (.regular .W64 .W64 (.jmp (.mem ⟨some (.reg .rsp), none, .int64 (-8)⟩))),
   .instr (.regular .W64 .W64 (.jmp (.mem ⟨none, some ⟨.rax, .W64⟩, .int64 0⟩))),
   .instr (.regular .W32 .W64 (.jmp (.mem ⟨some (.reg .rax), none, .int64 0⟩))),
   .instr (.regular .W64 .W64 (.jmp (.mem ⟨none, none, .int64 4096⟩))),
   .instr (.regular .W64 .W64 (.jmp (.mem ⟨none, none, .label "sym"⟩)))] := rfl

example : ⸨prog|
  call %rax
  callq (%rsp)
  call foo(%rip)
  jmp %r11
  jmpq 8(%rax)
  jmp -8(%rsp)
  jmp (, %rax, 8) ⸩ = ⸨prog|
  call *%rax
  call *(%rsp)
  call *foo(%rip)
  jmp *%r11
  jmp *8(%rax)
  jmp *-8(%rsp)
  jmp *(, %rax, 8) ⸩ := rfl

run_meta do
  let e ← (elabX64 "
    call %rax
    callq (%rsp)
    call foo(%rip)
    jmp %r11
    jmpq 8(%rax)
    jmp *-8(%rsp)
    jmp (, %rax, 8)
    jmp *(%eax)
    jmp *4096
    jmp *sym
    call sym
    jmp sym
  ").run'
  let actual := (← PrettyPrinter.ppExpr e).pretty
  let expected := "⸨prog|\n  call *%rax\n  call *(%rsp)\n  call *foo(%rip)\n  jmp *%r11\n  jmp *8(%rax)\n  jmp *-8(%rsp)\n  jmp *(, %rax, 8)\n  jmp *(%eax)\n  jmp *4096\n  jmp *sym\n  call sym\n  jmp sym⸩"
  unless actual == expected do
    throwError s!"unexpected delaboration:\n{actual}"

run_meta do
  for (src, expected) in [
    ("call 0x10", "absolute branch targets are not supported"),
    ("jmp 0x10", "absolute branch targets are not supported"),
    ("jmp *%eax", "expected a 64-bit register in relative addressing position")
  ] do
    let err? ← try
      let _ ← (elabX64 src).run'
      pure none
    catch e =>
      pure (some (← e.toMessageData.toString))
    unless err? == some expected do
      throwError s!"{src}: expected {repr expected}, got {repr err?}"

run_meta do
  assert! ← [⸨prog|
    call *%rax
    call *(%rsp)
    call *foo(%rip)
    jmp *%r11
    jmp *8(%rax)
    jmp *-8(%rsp)
    jmp *(, %rax, 8)
    jmp *(%eax)
    jmp *4096
    jmp *sym
  ⸩].allM agreesWithCombinatorParser

end starred_indirect_targets

end Tests
