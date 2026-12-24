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

/-- error: <input>:1:0: expected end of input -/
#guard_msgs in
#check elabX64% "vpternlogb $0, %zmm1, %zmm2, %zmm3"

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
  cbw
  cbw
  cwde
  cwde
  cdqe
  cdqe
  cwd
  cwd
  cdq
  cdq
  cqo
  cqo
  movbew (%rsp), %ax
  movbew %ax, (%rsp)
  movbel (%rsp), %eax
  movbel %eax, (%rsp)
  movbeq (%rsp), %rax
  movbeq %rax, (%rsp)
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
  cbw
  cbtw
  cwde
  cwtl
  cdqe
  cltq
  cwd
  cwtd
  cdq
  cltd
  cqo
  cqto
  movbe (%rsp), %ax
  movbew %ax, (%rsp)
  movbe (%rsp), %eax
  movbel %eax, (%rsp)
  movbe (%rsp), %rax
  movbeq %rax, (%rsp)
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
vpternlogq $0x96, %zmm1, %zmm2, %zmm3
vpternlogq $0xe8, 32(%rsp), %ymm4, %ymm5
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
  pcmpgtb %xmm7, %xmm8
  pcmpgtw 16(%rsp), %xmm9
  pcmpgtd %xmm7, %xmm8
  pcmpgtq %xmm1, %xmm2
  vpcmpeqb %ymm7, %ymm8, %ymm9
  vpcmpeqw (%rax), %xmm1, %xmm2
  vpcmpeqd %ymm7, %ymm8, %ymm9
  vpcmpeqd (%rax), %xmm1, %xmm2
  vpcmpeqq %ymm3, %ymm4, %ymm5
  vpcmpgtb %ymm7, %ymm8, %ymm9
  vpcmpgtw (%rax), %xmm1, %xmm2
  vpcmpgtd %ymm7, %ymm8, %ymm9
  vpcmpgtq %ymm3, %ymm4, %ymm5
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
  pcmpgtb %xmm7, %xmm8
  pcmpgtw 16(%rsp), %xmm9
  pcmpgtd %xmm7, %xmm8
  pcmpgtq %xmm1, %xmm2
  vpcmpeqb %ymm7, %ymm8, %ymm9
  vpcmpeqw (%rax), %xmm1, %xmm2
  vpcmpeqd %ymm7, %ymm8, %ymm9
  vpcmpeqd (%rax), %xmm1, %xmm2
  vpcmpeqq %ymm3, %ymm4, %ymm5
  vpcmpgtb %ymm7, %ymm8, %ymm9
  vpcmpgtw (%rax), %xmm1, %xmm2
  vpcmpgtd %ymm7, %ymm8, %ymm9
  vpcmpgtq %ymm3, %ymm4, %ymm5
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
#guard ⸨instr| vpternlogq $0x96, %zmm1, %zmm2, %zmm3 ⸩ =
  Instr.avx .W64 .W512 (.vpternlog .W64 (.avx (.zmm .mm3)) (.avx (.zmm .mm2)) (.avx (.zmm .mm1)) (.int64 0x96))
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
  Instr.avx .W64 .W128 (.pcmp .eq .signed .W8 (.avx (.xmm .mm2)) (.avx (.xmm .mm1)))
#guard ⸨instr| pcmpeqw %xmm1, %xmm2 ⸩ =
  Instr.avx .W64 .W128 (.pcmp .eq .signed .W16 (.avx (.xmm .mm2)) (.avx (.xmm .mm1)))
#guard ⸨instr| pcmpeqd %xmm1, %xmm2 ⸩ =
  Instr.avx .W64 .W128 (.pcmp .eq .signed .W32 (.avx (.xmm .mm2)) (.avx (.xmm .mm1)))
#guard ⸨instr| pcmpeqq %xmm1, %xmm2 ⸩ =
  Instr.avx .W64 .W128 (.pcmp .eq .signed .W64 (.avx (.xmm .mm2)) (.avx (.xmm .mm1)))
#guard ⸨instr| pcmpgtb %xmm1, %xmm2 ⸩ =
  Instr.avx .W64 .W128 (.pcmp .gt .signed .W8 (.avx (.xmm .mm2)) (.avx (.xmm .mm1)))
#guard ⸨instr| pcmpgtq %xmm1, %xmm2 ⸩ =
  Instr.avx .W64 .W128 (.pcmp .gt .signed .W64 (.avx (.xmm .mm2)) (.avx (.xmm .mm1)))
#guard ⸨instr| vpcmpeqb %ymm1, %ymm2, %ymm3 ⸩ =
  Instr.avx .W64 .W256 (.vpcmp .eq .signed .W8 (.avx (.ymm .mm3)) (.avx (.ymm .mm2)) (.avx (.ymm .mm1)))
#guard ⸨instr| vpcmpeqq %xmm1, %xmm2, %xmm3 ⸩ =
  Instr.avx .W64 .W128 (.vpcmp .eq .signed .W64 (.avx (.xmm .mm3)) (.avx (.xmm .mm2)) (.avx (.xmm .mm1)))
#guard ⸨instr| vpcmpgtb %ymm1, %ymm2, %ymm3 ⸩ =
  Instr.avx .W64 .W256 (.vpcmp .gt .signed .W8 (.avx (.ymm .mm3)) (.avx (.ymm .mm2)) (.avx (.ymm .mm1)))
#guard ⸨instr| vpcmpgtq %xmm1, %xmm2, %xmm3 ⸩ =
  Instr.avx .W64 .W128 (.vpcmp .gt .signed .W64 (.avx (.xmm .mm3)) (.avx (.xmm .mm2)) (.avx (.xmm .mm1)))
#guard ⸨instr| vpermb %xmm1, %xmm2, %xmm3 ⸩ =
  Instr.avx .W64 .W128 (.vperm .W8 (.avx (.xmm .mm3)) (.avx (.xmm .mm2)) (.avx (.xmm .mm1)))
#guard ⸨instr| vpermq %zmm1, %zmm2, %zmm3 ⸩ =
  Instr.avx .W64 .W512 (.vperm .W64 (.avx (.zmm .mm3)) (.avx (.zmm .mm2)) (.avx (.zmm .mm1)))

/--
info: ⸨prog|
  vprord $7, %zmm7, %zmm8
  vprorq $63, (%rsp), %ymm9
  vpternlogq $232, 32(%rsp), %ymm4, %ymm5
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
  vpternlogq $0xe8, 32(%rsp), %ymm4, %ymm5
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

section opmask_moves

#guard ⸨instr| kmovw %eax, %k0 ⸩ = Instr.regular .W64 .W16 (.kmov (.k .k0) (.reg .rax))
#guard ⸨instr| kmovw %eax, %k1 ⸩ = Instr.regular .W64 .W16 (.kmov (.k .k1) (.reg .rax))
#guard ⸨instr| kmovq %k2, %r9 ⸩ = Instr.regular .W64 .W64 (.kmov (.reg .r9) (.k .k2))
#guard ⸨instr| kmovb %k7, 8(%rsp) ⸩ =
  Instr.regular .W64 .W8 (.kmov (.mem { base := some (.reg .rsp), idx := none, disp := .int64 8 }) (.k .k7))

/-- error: type error: w64 != w32 -/
#guard_msgs in
#check ⸨prog| kmovw %rax, %k1 ⸩

/--
info: ⸨prog|
  kmovw %eax, %k0
  kmovq %k2, %r9
  kmovb (%rsp), %k3
  kmovd %k4, 8(%rsp)
  kmovq %k5, %k6⸩ : List Directive
-/
#guard_msgs in
#check ⸨prog|
  kmovw %eax, %k0
  kmovq %k2, %r9
  kmovb (%rsp), %k3
  kmovd %k4, 8(%rsp)
  kmovq %k5, %k6
⸩

run_meta do
  assert! ← [⸨prog|
    kmovw %eax, %k0
    kmovw %eax, %k1
    kmovq %k2, %r9
    kmovb (%rsp), %k3
    kmovd %k4, 8(%rsp)
    kmovq %k5, %k6
    kmovb %k7, %ecx
  ⸩].allM agreesWithCombinatorParser

end opmask_moves

section writemasks

#guard ⸨instr| vpslld $3, %zmm0, %zmm1{%k1} ⸩ =
  Instr.avx .W64 .W512 (.vpsll .W32 (.avx (.zmm .mm1)) (.avx (.zmm .mm0)) (.imm8 (.int64 3)) (.merge .k1))
#guard ⸨instr| vpsrlq (%rax), %ymm2, %ymm3{%k7}{z} ⸩ =
  Instr.avx .W64 .W256 (.vpsrl .W64 (.avx (.ymm .mm3)) (.avx (.ymm .mm2))
    (.regOrMem (.mem { base := some (.reg .rax), idx := none, disp := .int64 0 })) (.zero .k7))
#guard ⸨instr| vprorq $7, %zmm7, %zmm8{%k2} ⸩ =
  Instr.avx .W64 .W512 (.vpror .W64 (.avx (.zmm .mm8)) (.avx (.zmm .mm7)) (.int64 7) (.merge .k2))
#guard ⸨instr| vpaddb %ymm1, %ymm2, %ymm3{%k3}{z} ⸩ =
  Instr.avx .W64 .W256 (.vpadd .W8 (.avx (.ymm .mm3)) (.avx (.ymm .mm2)) (.avx (.ymm .mm1)) (.zero .k3))
#guard ⸨instr| vpaddb %ymm1, %ymm2, %ymm3 {%k3} {z} ⸩ =
  ⸨instr| vpaddb %ymm1, %ymm2, %ymm3{%k3}{z} ⸩
#guard ⸨instr| vpermb %xmm1, %xmm2, %xmm3{%k5} ⸩ =
  Instr.avx .W64 .W128 (.vperm .W8 (.avx (.xmm .mm3)) (.avx (.xmm .mm2)) (.avx (.xmm .mm1)) (.merge .k5))
#guard ⸨instr| vpermi2w %zmm1, %zmm2, %zmm3{%k4} ⸩ =
  Instr.avx .W64 .W512 (.vpermi2 .W16 (.avx (.zmm .mm3)) (.avx (.zmm .mm2)) (.avx (.zmm .mm1)) (.merge .k4))
#guard ⸨instr| vpunpcklwd %ymm1, %ymm2, %ymm3{%k6} ⸩ =
  Instr.avx .W64 .W256 (.vpunpckl .W16 (.avx (.ymm .mm3)) (.avx (.ymm .mm2)) (.avx (.ymm .mm1)) (.merge .k6))
#guard ⸨instr| vpunpckhdq %zmm1, %zmm2, %zmm3{%k7}{z} ⸩ =
  Instr.avx .W64 .W512 (.vpunpckh .W32 (.avx (.zmm .mm3)) (.avx (.zmm .mm2)) (.avx (.zmm .mm1)) (.zero .k7))
#guard ⸨instr| vpternlogd $0xca, %zmm11, %zmm12, %zmm13{%k1} ⸩ =
  Instr.avx .W64 .W512 (.vpternlog .W32 (.avx (.zmm .mm13)) (.avx (.zmm .mm12)) (.avx (.zmm .mm11)) (.int64 0xca)
    (.merge .k1))
#guard ⸨instr| vpternlogq $0x96, (%rsp){1to8}, %zmm12, %zmm13{%k2}{z} ⸩ =
  Instr.avx .W64 .W512 (.vpternlog .W64 (.avx (.zmm .mm13)) (.avx (.zmm .mm12))
    (.bcst .W64 { base := some (.reg .rsp), idx := none, disp := .int64 0 }) (.int64 0x96) (.zero .k2))
#guard ⸨instr| vinserti64x4 $1, %ymm14, %zmm15, %zmm16{%k2}{z} ⸩ =
  Instr.avx .W64 .W512 (.vinserti64x4 (.avx (.zmm .mm16)) (.avx (.zmm .mm15)) (.avx (.ymm .mm14)) (.int64 1)
    (.zero .k2))
#guard ⸨instr| vmovdqu64 (%rsp), %zmm4{%k1} ⸩ =
  Instr.avx .W64 .W512 (.vmovdqu (.avx (.zmm .mm4))
    (.mem { base := some (.reg .rsp), idx := none, disp := .int64 0 }) (some .W64) (.merge .k1))
#guard ⸨instr| vmovaps %ymm1, 32(%rsp){%k2} ⸩ =
  Instr.avx .W64 .W256 (.vmovaps (.mem { base := some (.reg .rsp), idx := none, disp := .int64 32 })
    (.avx (.ymm .mm1)) (.merge .k2))
#guard ⸨instr| vmovdqa64 %zmm1, %zmm2 ⸩ =
  Instr.avx .W64 .W512 (.vmovdqa (.avx (.zmm .mm2)) (.avx (.zmm .mm1)) (some .W64) .none)
#guard ⸨instr| vmovdqa %ymm1, %ymm2 ⸩ =
  Instr.avx .W64 .W256 (.vmovdqa (.avx (.ymm .mm2)) (.avx (.ymm .mm1)))
#guard ⸨instr| vpand %ymm1, %ymm2, %ymm3 ⸩ =
  Instr.avx .W64 .W256 (.vpand (.avx (.ymm .mm3)) (.avx (.ymm .mm2)) (.avx (.ymm .mm1)))
#guard ⸨instr| vpandd (%rax){1to8}, %ymm2, %ymm3{%k1}{z} ⸩ =
  Instr.avx .W64 .W256 (.vpand (.avx (.ymm .mm3)) (.avx (.ymm .mm2))
    (.bcst .W32 { base := some (.reg .rax), idx := none, disp := .int64 0 }) (some .W32) (.zero .k1))
#guard ⸨instr| vpandq 8(%rax){1to8}, %zmm2, %zmm3{%k3} ⸩ =
  Instr.avx .W64 .W512 (.vpand (.avx (.zmm .mm3)) (.avx (.zmm .mm2))
    (.bcst .W64 { base := some (.reg .rax), idx := none, disp := .int64 8 }) (some .W64) (.merge .k3))
#guard ⸨instr| vpandnd (%rax){1to4}, %xmm2, %xmm3 ⸩ =
  Instr.avx .W64 .W128 (.vpandn (.avx (.xmm .mm3)) (.avx (.xmm .mm2))
    (.bcst .W32 { base := some (.reg .rax), idx := none, disp := .int64 0 }) (some .W32) .none)
#guard ⸨instr| vporq (%rax){1to2}, %xmm2, %xmm3{%k4} ⸩ =
  Instr.avx .W64 .W128 (.vpor (.avx (.xmm .mm3)) (.avx (.xmm .mm2))
    (.bcst .W64 { base := some (.reg .rax), idx := none, disp := .int64 0 }) (some .W64) (.merge .k4))
#guard ⸨instr| vpxord (%rax){1to16}, %zmm2, %zmm3{%k5}{z} ⸩ =
  Instr.avx .W64 .W512 (.vpxor (.avx (.zmm .mm3)) (.avx (.zmm .mm2))
    (.bcst .W32 { base := some (.reg .rax), idx := none, disp := .int64 0 }) (some .W32) (.zero .k5))

/-- error: this instruction takes no writemask -/
#guard_msgs in
#check ⸨prog| vmovdqu %ymm1, %ymm2{%k1} ⸩

/-- error: this instruction takes no writemask -/
#guard_msgs in
#check ⸨prog| vpxor %xmm0, %xmm1, %xmm2{%k1} ⸩

/-- error: this instruction takes no writemask -/
#guard_msgs in
#check ⸨prog| vpcmpeqd %ymm0, %ymm1, %ymm2{%k1} ⸩

/-- error: this instruction takes no writemask -/
#guard_msgs in
#check ⸨prog| vperm2i128 $0x20, %ymm0, %ymm1, %ymm2{%k1} ⸩

/-- error: this instruction takes no writemask -/
#guard_msgs in
#check ⸨prog| vpclmulqdq $0x01, %xmm0, %xmm1, %xmm2{%k1} ⸩

/-- error: opmask register %k0 cannot be used as a writemask -/
#guard_msgs in
#check ⸨prog| vpaddd %zmm0, %zmm1, %zmm2{%k0} ⸩

/-- error: opmask register %k0 cannot be used as a writemask -/
#guard_msgs in
#check ⸨prog| vpaddd %zmm0, %zmm1, %zmm2{%k0}{z} ⸩

/-- error: broadcast multiplier must be 1 -/
#guard_msgs in
#check ⸨prog| vpaddd (%rax){2to8}, %ymm1, %ymm2 ⸩

/-- error: embedded broadcast cannot be used on a destination operand -/
#guard_msgs in
#check ⸨prog| vmovups %zmm0, (%rax){1to16} ⸩

/-- error: invalid broadcast {1to2} for w512 operand -/
#guard_msgs in
#check ⸨prog| vpaddd (%rax){1to2}, %zmm1, %zmm2 ⸩

/--
info: ⸨prog|
  vpslld $3, %zmm0, %zmm1{%k1}
  vpsrlw %xmm4, %ymm2, %ymm3{%k7}{z}
  vprord $7, (%rax), %zmm8{%k2}
  vpaddq %xmm6, %xmm7, %xmm8{%k3}{z}
  vpermb %xmm1, %xmm2, %xmm3{%k5}
  vpermi2b (%rax), %ymm4, %ymm5{%k4}
  vpunpcklbw %xmm1, %xmm2, %xmm3{%k6}
  vpunpckhqdq %zmm1, %zmm2, %zmm3{%k7}{z}
  vpternlogd $202, %zmm11, %zmm12, %zmm13{%k1}{z}
  vpshufb (%rax), %xmm3, %xmm4{%k5}
  vshufps $221, 64(%rsp), %xmm8, %xmm9{%k6}{z}
  vinserti64x4 $1, %ymm14, %zmm15, %zmm16{%k2}
  vmovups (%rsp), %zmm0{%k1}{z}
  vmovaps %ymm1, 32(%rsp){%k2}
  vmovdqu8 %xmm2, %xmm3{%k3}
  vmovdqa64 (%rsp), %zmm4{%k4}{z}
  vpandd (%rax){1to8}, %ymm1, %ymm2{%k1}
  vpandq 8(%rax){1to8}, %zmm1, %zmm2{%k2}{z}
  vpandnd (%rax){1to4}, %xmm1, %xmm2
  vpord (%rax){1to16}, %zmm1, %zmm2{%k3}
  vpxorq (%rax){1to2}, %xmm1, %xmm2{%k4}{z}
  vpternlogq $202, (%rsp){1to4}, %ymm1, %ymm2{%k5}⸩ : List Directive
-/
#guard_msgs in
#check ⸨prog|
  vpslld $3, %zmm0, %zmm1{%k1}
  vpsrlw %xmm4, %ymm2, %ymm3{%k7}{z}
  vprord $7, (%rax), %zmm8{%k2}
  vpaddq %xmm6, %xmm7, %xmm8{%k3}{z}
  vpermb %xmm1, %xmm2, %xmm3{%k5}
  vpermi2b (%rax), %ymm4, %ymm5{%k4}
  vpunpcklbw %xmm1, %xmm2, %xmm3{%k6}
  vpunpckhqdq %zmm1, %zmm2, %zmm3{%k7}{z}
  vpternlogd $202, %zmm11, %zmm12, %zmm13{%k1}{z}
  vpshufb (%rax), %xmm3, %xmm4{%k5}
  vshufps $221, 64(%rsp), %xmm8, %xmm9{%k6}{z}
  vinserti64x4 $1, %ymm14, %zmm15, %zmm16{%k2}
  vmovups (%rsp), %zmm0{%k1}{z}
  vmovaps %ymm1, 32(%rsp){%k2}
  vmovdqu8 %xmm2, %xmm3{%k3}
  vmovdqa64 (%rsp), %zmm4{%k4}{z}
  vpandd (%rax){1to8}, %ymm1, %ymm2{%k1}
  vpandq 8(%rax){1to8}, %zmm1, %zmm2{%k2}{z}
  vpandnd (%rax){1to4}, %xmm1, %xmm2
  vpord (%rax){1to16}, %zmm1, %zmm2{%k3}
  vpxorq (%rax){1to2}, %xmm1, %xmm2{%k4}{z}
  vpternlogq $202, (%rsp){1to4}, %ymm1, %ymm2{%k5}
⸩

run_meta do
  assert! ← [⸨prog|
    vpsllw $3, %xmm1, %xmm2{%k1}
    vpsllw $3, %xmm1, %xmm2{%k7}{z}
    vpslld $3, (%rsp), %ymm3{%k1}
    vpslld $3, (%rsp), %ymm3{%k7}{z}
    vpsllq $3, %zmm4, %zmm5{%k1}
    vpsllq $3, %zmm4, %zmm5{%k7}{z}
    vpsllw %xmm1, %ymm2, %ymm3{%k1}
    vpsllw %xmm1, %ymm2, %ymm3{%k7}{z}
    vpslld %xmm1, %zmm2, %zmm3{%k1}
    vpslld %xmm1, %zmm2, %zmm3{%k7}{z}
    vpsllq %xmm1, %xmm2, %xmm3{%k1}
    vpsllq %xmm1, %xmm2, %xmm3{%k7}{z}
    vpsllw (%rax), %zmm4, %zmm5{%k1}
    vpsllw (%rax), %zmm4, %zmm5{%k7}{z}
    vpslld (%rax), %xmm4, %xmm5{%k1}
    vpslld (%rax), %xmm4, %xmm5{%k7}{z}
    vpsllq (%rax), %ymm4, %ymm5{%k1}
    vpsllq (%rax), %ymm4, %ymm5{%k7}{z}
    vpsrlw $3, %xmm1, %xmm2{%k1}
    vpsrlw $3, %xmm1, %xmm2{%k7}{z}
    vpsrld $3, (%rsp), %ymm3{%k1}
    vpsrld $3, (%rsp), %ymm3{%k7}{z}
    vpsrlq $3, %zmm4, %zmm5{%k1}
    vpsrlq $3, %zmm4, %zmm5{%k7}{z}
    vpsrlw %xmm1, %ymm2, %ymm3{%k1}
    vpsrlw %xmm1, %ymm2, %ymm3{%k7}{z}
    vpsrld %xmm1, %zmm2, %zmm3{%k1}
    vpsrld %xmm1, %zmm2, %zmm3{%k7}{z}
    vpsrlq %xmm1, %xmm2, %xmm3{%k1}
    vpsrlq %xmm1, %xmm2, %xmm3{%k7}{z}
    vpsrlw (%rax), %zmm4, %zmm5{%k1}
    vpsrlw (%rax), %zmm4, %zmm5{%k7}{z}
    vpsrld (%rax), %xmm4, %xmm5{%k1}
    vpsrld (%rax), %xmm4, %xmm5{%k7}{z}
    vpsrlq (%rax), %ymm4, %ymm5{%k1}
    vpsrlq (%rax), %ymm4, %ymm5{%k7}{z}
    vprord $7, %zmm7, %zmm8{%k1}
    vprord $7, %zmm7, %zmm8{%k7}{z}
    vprorq $63, (%rsp), %ymm9{%k1}
    vprorq $63, (%rsp), %ymm9{%k7}{z}
    vprorq $1, %xmm1, %xmm2{%k1}
    vprorq $1, %xmm1, %xmm2{%k7}{z}
    vpaddb %ymm1, %ymm2, %ymm3{%k1}
    vpaddb %ymm1, %ymm2, %ymm3{%k7}{z}
    vpaddw (%rax), %zmm4, %zmm5{%k1}
    vpaddw (%rax), %zmm4, %zmm5{%k7}{z}
    vpaddd %zmm2, %zmm3, %zmm4{%k1}
    vpaddd %zmm2, %zmm3, %zmm4{%k7}{z}
    vpaddq %xmm6, %xmm7, %xmm8{%k1}
    vpaddq %xmm6, %xmm7, %xmm8{%k7}{z}
    vpermb %xmm1, %xmm2, %xmm3{%k1}
    vpermb %xmm1, %xmm2, %xmm3{%k7}{z}
    vpermw (%rsi), %ymm4, %ymm5{%k1}
    vpermw (%rsi), %ymm4, %ymm5{%k7}{z}
    vpermd %zmm1, %zmm2, %zmm3{%k1}
    vpermd %zmm1, %zmm2, %zmm3{%k7}{z}
    vpermq (%rsi), %ymm4, %ymm5{%k1}
    vpermq (%rsi), %ymm4, %ymm5{%k7}{z}
    vpermi2b (%rax), %ymm4, %ymm5{%k1}
    vpermi2b (%rax), %ymm4, %ymm5{%k7}{z}
    vpermi2w %zmm1, %zmm2, %zmm3{%k1}
    vpermi2w %zmm1, %zmm2, %zmm3{%k7}{z}
    vpermi2d (%rsp), %zmm13, %zmm24{%k1}
    vpermi2d (%rsp), %zmm13, %zmm24{%k7}{z}
    vpermi2q %xmm10, %xmm11, %xmm12{%k1}
    vpermi2q %xmm10, %xmm11, %xmm12{%k7}{z}
    vpunpcklbw %xmm1, %xmm2, %xmm3{%k1}
    vpunpcklbw %xmm1, %xmm2, %xmm3{%k7}{z}
    vpunpcklwd (%rax), %ymm4, %ymm5{%k1}
    vpunpcklwd (%rax), %ymm4, %ymm5{%k7}{z}
    vpunpckldq %zmm6, %zmm7, %zmm8{%k1}
    vpunpckldq %zmm6, %zmm7, %zmm8{%k7}{z}
    vpunpcklqdq 32(%rsp), %ymm9, %ymm10{%k1}
    vpunpcklqdq 32(%rsp), %ymm9, %ymm10{%k7}{z}
    vpunpckhbw %zmm1, %zmm2, %zmm3{%k1}
    vpunpckhbw %zmm1, %zmm2, %zmm3{%k7}{z}
    vpunpckhwd %ymm4, %ymm5, %ymm6{%k1}
    vpunpckhwd %ymm4, %ymm5, %ymm6{%k7}{z}
    vpunpckhdq (%rax), %xmm7, %xmm8{%k1}
    vpunpckhdq (%rax), %xmm7, %xmm8{%k7}{z}
    vpunpckhqdq %ymm9, %ymm10, %ymm11{%k1}
    vpunpckhqdq %ymm9, %ymm10, %ymm11{%k7}{z}
    vpternlogd $0xca, %zmm11, %zmm12, %zmm13{%k1}
    vpternlogd $0xca, %zmm11, %zmm12, %zmm13{%k7}{z}
    vpternlogd $0x96, 64(%rsp), %ymm14, %ymm31{%k1}
    vpternlogd $0x96, 64(%rsp), %ymm14, %ymm31{%k7}{z}
    vpshufb %zmm0, %zmm1, %zmm2{%k1}
    vpshufb %zmm0, %zmm1, %zmm2{%k7}{z}
    vpshufb (%rax), %xmm3, %xmm4{%k1}
    vpshufb (%rax), %xmm3, %xmm4{%k7}{z}
    vshufps $0x44, %zmm5, %zmm6, %zmm7{%k1}
    vshufps $0x44, %zmm5, %zmm6, %zmm7{%k7}{z}
    vshufps $0xdd, 64(%rsp), %xmm8, %xmm9{%k1}
    vshufps $0xdd, 64(%rsp), %xmm8, %xmm9{%k7}{z}
    vinserti64x4 $1, %ymm14, %zmm15, %zmm16{%k1}
    vinserti64x4 $1, %ymm14, %zmm15, %zmm16{%k7}{z}
    vinserti64x4 $0, 32(%rsp), %zmm17, %zmm18{%k1}
    vinserti64x4 $0, 32(%rsp), %zmm17, %zmm18{%k7}{z}
    vmovups (%rsp), %zmm0{%k1}
    vmovups (%rsp), %zmm0{%k7}{z}
    vmovups %ymm1, 32(%rsp){%k1}
    vmovups %xmm2, %xmm3{%k1}
    vmovups %xmm2, %xmm3{%k7}{z}
    vmovaps (%rsp), %zmm0{%k1}
    vmovaps (%rsp), %zmm0{%k7}{z}
    vmovaps %ymm1, 32(%rsp){%k1}
    vmovaps %xmm2, %xmm3{%k1}
    vmovaps %xmm2, %xmm3{%k7}{z}
    vmovdqu8 (%rsp), %zmm0{%k1}
    vmovdqu8 (%rsp), %zmm0{%k7}{z}
    vmovdqu16 %ymm1, 32(%rsp){%k1}
    vmovdqu32 %xmm2, %xmm3{%k1}
    vmovdqu32 %xmm2, %xmm3{%k7}{z}
    vmovdqu64 (%rsp), %zmm4{%k1}
    vmovdqu64 (%rsp), %zmm4{%k7}{z}
    vmovdqa32 (%rsp), %zmm0{%k1}
    vmovdqa32 (%rsp), %zmm0{%k7}{z}
    vmovdqa64 %ymm1, 32(%rsp){%k1}
    vmovdqa32 %xmm2, %xmm3{%k1}
    vmovdqa32 %xmm2, %xmm3{%k7}{z}
  ⸩].allM agreesWithCombinatorParser

end writemasks

section vpcmp_opmask

#guard ⸨instr| vpcmpeqb %zmm1, %zmm2, %k0 ⸩ =
  Instr.avx .W64 .W512 (.vpcmp .eq .signed .W8 (.k .k0) (.avx (.zmm .mm2)) (.avx (.zmm .mm1)))
#guard ⸨instr| vpcmpltub %ymm1, %ymm2, %k1{%k2} ⸩ =
  Instr.avx .W64 .W256 (.vpcmp .lt .unsigned .W8 (.k .k1) (.avx (.ymm .mm2)) (.avx (.ymm .mm1)) (some .k2))
#guard ⸨instr| vpcmplew (%rax), %xmm2, %k3 ⸩ =
  Instr.avx .W64 .W128 (.vpcmp .le .signed .W16 (.k .k3) (.avx (.xmm .mm2))
    (.mem { base := some (.reg .rax), idx := none, disp := .int64 0 }))
#guard ⸨instr| vpcmpnequw %zmm1, %zmm2, %k4{%k5} ⸩ =
  Instr.avx .W64 .W512 (.vpcmp .neq .unsigned .W16 (.k .k4) (.avx (.zmm .mm2)) (.avx (.zmm .mm1)) (some .k5))
#guard ⸨instr| vpcmpnltd 8(%rsp){1to16}, %zmm2, %k6{%k7} ⸩ =
  Instr.avx .W64 .W512 (.vpcmp .nlt .signed .W32 (.k .k6) (.avx (.zmm .mm2))
    (.bcst .W32 { base := some (.reg .rsp), idx := none, disp := .int64 8 }) (some .k7))
#guard ⸨instr| vpcmpnleuq (%rax){1to2}, %xmm2, %k0{%k1} ⸩ =
  Instr.avx .W64 .W128 (.vpcmp .nle .unsigned .W64 (.k .k0) (.avx (.xmm .mm2))
    (.bcst .W64 { base := some (.reg .rax), idx := none, disp := .int64 0 }) (some .k1))
#guard ⸨instr| vpcmpgtd %zmm1, %zmm2, %k1 ⸩ = ⸨instr| vpcmpnled %zmm1, %zmm2, %k1 ⸩

/-- error: this comparison requires an opmask destination -/
#guard_msgs in
#check ⸨prog| vpcmpltd %ymm1, %ymm2, %ymm3 ⸩

/-- error: this comparison requires an opmask destination -/
#guard_msgs in
#check ⸨prog| vpcmpequd %ymm1, %ymm2, %ymm3 ⸩

/-- error: this comparison requires an opmask destination -/
#guard_msgs in
#check ⸨prog| vpcmpnled %ymm1, %ymm2, %ymm3 ⸩

/-- error: zeroing masking is not supported on opmask-destination comparisons -/
#guard_msgs in
#check ⸨prog| vpcmpltd %zmm1, %zmm2, %k1{%k2}{z} ⸩

/-- error: opmask register %k0 cannot be used as a writemask -/
#guard_msgs in
#check ⸨prog| vpcmpltd %zmm1, %zmm2, %k1{%k0} ⸩

/--
info: ⸨prog|
  vpcmpeqb %zmm1, %zmm2, %k0
  vpcmpltub %ymm1, %ymm2, %k1{%k2}
  vpcmplew (%rax), %xmm2, %k3
  vpcmpnequw %zmm1, %zmm2, %k4{%k5}
  vpcmpnltd 8(%rsp){1to16}, %zmm2, %k6{%k7}
  vpcmpnleuq (%rax){1to2}, %xmm2, %k0{%k1}
  vpcmpgtd %zmm1, %zmm2, %k1⸩ : List Directive
-/
#guard_msgs in
#check ⸨prog|
  vpcmpeqb %zmm1, %zmm2, %k0
  vpcmpltub %ymm1, %ymm2, %k1{%k2}
  vpcmplew (%rax), %xmm2, %k3
  vpcmpnequw %zmm1, %zmm2, %k4{%k5}
  vpcmpnltd 8(%rsp){1to16}, %zmm2, %k6{%k7}
  vpcmpnleuq (%rax){1to2}, %xmm2, %k0{%k1}
  vpcmpnled %zmm1, %zmm2, %k1
⸩

run_meta do
  assert! ← [⸨prog|
    vpcmpeqb %zmm1, %zmm2, %k0
    vpcmpltb %ymm1, %ymm2, %k1
    vpcmpleb (%rax), %xmm2, %k2{%k3}
    vpcmpneqb %zmm1, %zmm2, %k3
    vpcmpnltb %ymm1, %ymm2, %k4{%k5}
    vpcmpnleb %xmm1, %xmm2, %k5
    vpcmpgtb %zmm1, %zmm2, %k6{%k7}
    vpcmpequb %zmm1, %zmm2, %k0{%k1}
    vpcmpltub %ymm1, %ymm2, %k1
    vpcmpleub %xmm1, %xmm2, %k2{%k3}
    vpcmpnequb (%rax), %zmm2, %k3
    vpcmpnltub %ymm1, %ymm2, %k4{%k5}
    vpcmpnleub %xmm1, %xmm2, %k5
    vpcmpltw %zmm1, %zmm2, %k1{%k2}
    vpcmpnleuw (%rax), %ymm2, %k3
    vpcmpltd 8(%rsp){1to16}, %zmm2, %k4{%k5}
    vpcmpnleud (%rax){1to4}, %xmm2, %k6
    vpcmpleq 16(%rsp){1to8}, %zmm2, %k7{%k1}
    vpcmpnltuq (%rax){1to2}, %xmm2, %k0{%k2}
  ⸩].allM agreesWithCombinatorParser

end vpcmp_opmask

end Tests
