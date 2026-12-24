module

/-
  Round-trip tests for the AT&T printer: `parse (toATT p) = .ok p` for programs
  `p` produced by `parse`.
-/

import Kraken.X64.Parser
meta import Kraken.X64.Parser
import Kraken.X64.PrintATT
meta import Kraken.X64.PrintATT
import Kraken.X64.Semantics
meta import Kraken.X64.Semantics

open Lean Meta Kraken.X64 Kraken.X64.Parser Kraken.Parser

/-- `s` parses, and printing the result then re-parsing gives the same program. -/
def roundtrips (s : String) : MetaM Bool := do
  let p ← Meta.parse s
  let p' ← Meta.parse (toATT p)
  return p' == p

/-- clang `-O2` output for `switch (x) { case 0: return 10; case 1: return 20; case 2: return 30;
default: return 0; }`, with its jump table behind the code. -/
def jumpTable : String :=
  "sel:\n  cmpl $2, %edi\n  ja .Ldefault\n  movl %edi, %eax\n  leaq .LJTI0_0(%rip), %rcx\n  movslq (%rcx,%rax,4), %rax\n  addq %rcx, %rax\n  jmp %rax\n.Lcase0:\n  movl $10, %eax\n  ret\n.Lcase1:\n  movl $20, %eax\n  ret\n.Lcase2:\n  movl $30, %eax\n  ret\n.Ldefault:\n  xorl %eax, %eax\n  ret\n  .align 4\n.LJTI0_0:\n  .long .Lcase0 - .LJTI0_0\n  .long .Lcase1 - .LJTI0_0\n  .long .Lcase2 - .LJTI0_0\n"

/-- One line per `Operation`/`AvxOperation` constructor and operand form. -/
def corpus : List String := [
  -- data movement, all widths and operand kinds
  "movq $42, %rax", "movl $-1, %r9d", "movw %ax, %r15w", "movb %ah, %sil",
  "movabsq $0xFFFFFFFFFFFFFFFF, %rdx", "movq $-9223372036854775808, %rdx",
  "movq sym, %rax", "movq $sym+8, %rax", "movq sym-4(%rax), %rcx", "addq 16, %rax", "pushq sym",
  "movq 8(%rsp), %rax", "movq %rax, -16(%rbp,%rcx,8)",
  "movb $1, (%eax)", "movl %eax, 4(%r8d,%r9d,2)", "movq (%rax,%rbx), %rcx",
  "movq 8(%rip), %rax", "movsx %al, %ecx", "movzx %bx, %rdx", "movsbq %al, %rax",
  "movzwl %cx, %edx", "movsbl (%rsp), %ecx", "movzwq 8(%rax), %rdx", "movslq (%rax), %rbx",
  "movsxd %eax, %rbx", "pushq %rbx", "pushq $7", "pushw (%rsp)", "popq %rax", "popq 8(%rsp)",
  "sete %al", "setnz 3(%rsp)", "setb %dh", "setae %bl", "seta %cl", "setbe %al",
  "setl %al", "setle %al", "seto %al", "setno %al", "sets %al", "setns %al",
  "setp %al", "setnp %al", "setge %al", "setg %al",
  "cmovz %rax, %rbx", "cmovl (%rsp), %ecx", "cmovge %rax, %rbx", "cmovg (%rsp), %ecx",
  "movsb", "movsq", "rep movsb", "rep movsl", "stosw", "rep stosb", "rep stosq",
  "addr32 movsb", "addr32 rep movsq", "addr32 stosl", "addr32 rep stosw",
  -- arithmetic
  "leaq 8(%rax,%rbx,4), %rcx", "leal (%eax), %ecx", "lea sym(%rip), %rax",
  "leaq (,%rax,8), %rdx", "movq 16(,%rcx,4), %rax", "leal sym(,%ebx,2), %ecx",
  "addq $1, %rax", "addb %al, (%rsp)", "adcl (%rsp), %eax", "adcx %rax, %rbx",
  "adox (%rsp), %ecx", "incq %rax", "incb (%rsp)", "decw %ax", "negl %eax",
  "subq %rax, %rbx", "sbbb $1, %al", "cmpq $0, (%rsp)", "cmpl %eax, %ebx",
  "mulq %rbx", "mulb (%rsp)", "mulx %rax, %rbx, %rcx", "mulxl (%rsp), %eax, %ebx",
  "imulq %rbx", "imulw %ax, %bx", "imulq (%rsp), %rbx", "imulq $3, %rax, %rbx",
  "imull $-3, (%rsp), %eax",
  "divq %rbx", "div %ecx", "divw 8(%rsp)", "divb %ah", "idivq (%rsp)", "idiv %r8b", "idivl %eax",
  "idivw %dx",
  -- bitwise
  "testq $1, %rax", "testb %al, (%rsp)", "andq %rax, %rbx", "notq %rax",
  "orw $5, %ax", "xorl %eax, %eax",
  "shlq %rax", "shlq $3, %rax", "shlb %cl, (%rsp)", "salq $1, %rax",
  "shrw $2, %ax", "sarl %cl, %eax", "shldq $4, %rax, %rbx", "shrd %cl, %ax, (%rsp)",
  "rolq $1, %rax", "rorb %cl, %al", "rclq $1, %rax", "rcrl %cl, (%rsp)",
  "bswap %eax", "bswapq %rax",
  "tzcnt %rax, %rbx", "tzcntl (%rsp), %eax", "lzcnt %rcx, %rdx", "bsf %eax, %ecx", "bsr %eax, %ecx",
  "popcnt %rax, %rbx", "btq $3, %rax", "btl $3, (%rsp)", "btsq $3, %rax",
  "btsw $3, (%rsp)", "btrq $3, %rax", "btrw $3, (%rsp)", "btcq $3, %rax", "btcl %eax, (%rsp)",
  "bt $3, %al", "btsb $3, %al", "btrb $3, %al", "btcb $3, %al", "xchgq %rax, (%rsp)",
  "rorx $7, %rax, %rbx", "shlx %rcx, (%rsp), %rax", "shrx %ecx, %eax, %edx", "sarx %rcx, %rax, %rbx",
  "andn (%rsp), %rax, %rbx", "andn %ecx, %eax, %edx", "bextr %rcx, (%rsp), %rax", "bextr %ecx, %eax, %edx",
  "blsi (%rsp), %rax", "blsi %eax, %ebx", "blsmsk (%rsp), %rax", "blsmsk %eax, %ebx",
  "blsr (%rsp), %rax", "blsr %eax, %ebx", "bzhi %rcx, (%rsp), %rax", "bzhi %ecx, %eax, %edx",
  "pdep (%rsp), %rax, %rbx", "pdep %ecx, %eax, %edx", "pext (%rsp), %rax, %rbx", "pext %ecx, %eax, %edx",
  -- flag control
  "cld", "std",
  -- byte-swapping move
  "movbew (%rsp), %ax", "movbew %ax, (%rsp)", "movbel (%rsp), %eax", "movbel %eax, (%rsp)",
  "movbeq (%rsp), %rax", "movbeq %rax, (%rsp)", "movbe 3(%rsp), %rbx", "movbe %rbx, 3(%rsp)",
  -- sign extension of rax / rdx:rax
  "cbw", "cwde", "cdqe", "cwd", "cdq", "cqo",
  -- control flow
  "foo:\n  jmp foo", "je foo", "jne .L1", "jb foo", "jae foo", "ja foo", "jbe foo",
  "jl foo", "jle foo", "jrcxz foo", "jecxz foo", "jcxz foo",
  "loop foo", "loope foo", "loopne foo", "loopl foo", "loopel foo", "loopnel foo",
  "loopw foo", "loopew foo", "loopnew foo",
  "call foo", "call %rax", "call *%rax", "call *(%rsp)", "call *foo(%rip)",
  "jmp %rax", "jmp *%rax", "jmp *8(%rax)", "jmp *-8(%rsp)", "jmp *(,%rax,8)", "jmp *(%eax)", "jmp *4096", "jmp *sym",
  "jmp 8(%rax)", "call (%rsp)", "ret", "nop", "nop 5", "nopl (%rax)", "nopw 0(%rax,%rax,1)",
  "nop %eax", ".align 16", ".align 16, 0x90", ".nop", ".nop 4", ".nops 5", ".nops 0",
  "a:\nb: ret\n\nc:",
  "prefetcht0 (%rax)", "prefetcht1 64(%rsi,%rcx,4)", "prefetcht2 (%eax)",
  "prefetchnta sym(%rip)", "prefetcht0 16(,%rdx,8)", "prefetchnta 4096",
  -- AVX
  "movups %xmm0, %xmm1", "vmovups (%rsp), %ymm2", "vmovups %zmm31, 64(%rsp)",
  "movaps %xmm3, %xmm4", "vmovaps %ymm0, %ymm1",
  "vmovdqa %ymm3, %ymm4", "vmovdqu (%rsp), %zmm6",
  "addps (%rax), %xmm5", "subps %xmm6, %xmm7",
  "movdqu (%rsp), %xmm0", "movdqa %xmm1, 16(%rsp)", "movd %edx, %xmm1", "movd %xmm1, %edx",
  "movd 4(%rsp), %xmm2", "movd %xmm2, (%rsp)", "movq %rdi, %xmm0", "movq %xmm3, %rsi",
  "movq 8(%rsp), %xmm4", "movq %xmm4, (%rsp)",
  "paddd (%rax), %xmm2", "pcmpeqb %xmm1, %xmm2", "pcmpeqw (%rax), %xmm3",
  "pcmpeqd %xmm1, %xmm13", "pcmpeqd 16(%rsp), %xmm2", "pcmpeqq %xmm4, %xmm5",
  "pcmpgtb %xmm1, %xmm2", "pcmpgtw (%rax), %xmm3", "pcmpgtd %xmm1, %xmm13", "pcmpgtq %xmm4, %xmm5",
  "pshufb %xmm3, %xmm4",
  "pshufd $0x1b, %xmm5, %xmm6", "palignr $8, (%rsp), %xmm7", "pblendw $0xf0, %xmm8, %xmm9",
  "vmovdqu (%rsp), %xmm0", "vmovdqu %ymm1, 32(%rsp)", "vmovdqu %ymm2, %ymm3",
  "vmovd %eax, %xmm4", "vmovd 4(%rsp), %xmm5", "vmovd %xmm6, %r9d", "vmovd %xmm7, (%rsp)",
  "vmovq %rax, %xmm8", "vmovq 8(%rsp), %xmm9", "vmovq %xmm10, %rbx", "vmovq %xmm11, (%rsp)",
  "vmovq %xmm12, %xmm13", "vzeroupper",
  "sha256rnds2 %xmm0, %xmm2, %xmm1", "sha256rnds2 (%rax), %xmm3", "sha256rnds2 %xmm0, %xmm4", "sha256msg1 %xmm4, %xmm5",
  "sha256msg2 16(%rsp), %xmm6",
  "vmovdqu32 (%rsp), %zmm0", "vmovdqa32 %zmm1, 64(%rsp)", "vmovdqu8 %xmm0, %xmm1", "vmovdqu16 (%rsp), %ymm2",
  "vmovdqu64 %zmm3, 64(%rsp)", "vmovdqa64 %zmm4, %zmm5", "vpaddd %zmm2, %zmm3, %zmm4",
  "vpaddd (%rax), %ymm5, %ymm6", "vpcmpeqb %xmm1, %xmm2, %xmm3", "vpcmpeqw (%rax), %ymm4, %ymm5",
  "vpcmpeqd %ymm1, %ymm7, %ymm8", "vpcmpeqd (%rax), %xmm1, %xmm2", "vpcmpeqq %ymm6, %ymm7, %ymm8",
  "vpcmpgtb %xmm1, %xmm2, %xmm3", "vpcmpgtw (%rax), %ymm4, %ymm5",
  "vpcmpgtd %ymm1, %ymm7, %ymm8", "vpcmpgtq %ymm6, %ymm7, %ymm8",
  "vpcmpeqb %zmm1, %zmm2, %k0", "vpcmpltb %ymm1, %ymm2, %k1{%k2}",
  "vpcmplew (%rax), %xmm2, %k3", "vpcmpneqd 8(%rsp){1to16}, %zmm2, %k4{%k5}",
  "vpcmpnltq (%rax){1to4}, %ymm2, %k6", "vpcmpnleb %zmm1, %zmm2, %k7{%k1}",
  "vpcmpgtq %zmm1, %zmm2, %k1", "vpcmpequb %zmm1, %zmm2, %k0{%k1}",
  "vpcmpltuw (%rax), %ymm2, %k2", "vpcmpleud (%rax){1to8}, %ymm2, %k3{%k4}",
  "vpcmpnequq %xmm1, %xmm2, %k5", "vpcmpnltud (%rax){1to4}, %xmm2, %k6{%k7}",
  "vpcmpnleuq (%rax){1to2}, %xmm2, %k0{%k2}",
  "vpermb %xmm1, %xmm2, %xmm3", "vpermw (%rsi), %ymm4, %ymm5",
  "vpermd %ymm1, %ymm2, %ymm3", "vpermd (%rsi), %ymm2, %ymm3", "vpermd %zmm1, %zmm2, %zmm3",
  "vpermq %ymm1, %ymm2, %ymm3", "vpermq (%rsi), %zmm4, %zmm5",
  "vprord $7, %zmm7, %zmm8", "vpsrld $3, %xmm9, %xmm10",
  "vpternlogd $0xca, %zmm11, %zmm12, %zmm13", "vpternlogd $0x96, 64(%rsp), %zmm14, %zmm31",
  "vpshufb %zmm0, %zmm1, %zmm2", "vpshufb (%rax), %ymm3, %ymm4", "vshufps $0x44, %zmm5, %zmm6, %zmm7",
  "vshufps $0xdd, 64(%rsp), %xmm8, %xmm9", "vpermi2q %zmm10, %zmm11, %zmm12", "vpermi2d (%rsp), %zmm13, %zmm24",
  "vinserti64x4 $1, %ymm14, %zmm15, %zmm16", "vinserti64x4 $0, 32(%rsp), %zmm17, %zmm18",
  "vpslld $3, %xmm1, %xmm2", "vpslld $10, (%rsp), %ymm3", "vpslld $31, %zmm4, %zmm5",
  "vpsllw $3, %xmm1, %xmm2", "vpsllq $63, (%rsp), %zmm3", "vpslld %xmm1, %ymm2, %ymm3",
  "vpsllq (%rax), %zmm4, %zmm5",
  "vpsrlw $3, %xmm1, %xmm2", "vpsrlq $63, (%rsp), %zmm3", "vpsrld %xmm1, %ymm2, %ymm3",
  "vpsrlq (%rax), %zmm4, %zmm5",
  "vprorq $7, %zmm7, %zmm8", "vprorq $63, (%rsp), %ymm9",
  "vpternlogq $0x96, %zmm1, %zmm2, %zmm3", "vpternlogq $0xe8, 32(%rsp), %ymm4, %ymm5",
  "paddb (%rax), %xmm2", "paddw %xmm3, %xmm4", "paddq %xmm5, %xmm6",
  "vpaddb %ymm1, %ymm2, %ymm3", "vpaddw (%rax), %zmm4, %zmm5", "vpaddq %xmm6, %xmm7, %xmm8",
  "vpermi2w %zmm1, %zmm2, %zmm3", "vpermi2b (%rax), %ymm4, %ymm5",
  "pand (%rax), %xmm2", "pandn %xmm3, %xmm4", "por 16(%rsp), %xmm5", "pxor %xmm0, %xmm1",
  "pslld $3, %xmm1", "psllq %xmm2, %xmm3", "psllw (%rax), %xmm4", "psrld $31, %xmm5",
  "psrlw %xmm6, %xmm7", "psrlq 16(%rsp), %xmm8",
  "vmovdqa (%rsp), %xmm0", "vmovdqa %ymm1, 32(%rsp)", "vmovdqa %ymm2, %ymm3",
  "vpand %xmm0, %xmm1, %xmm2", "vpandn (%rax), %ymm3, %ymm4", "vpor %ymm5, %ymm6, %ymm7",
  "vpxor 32(%rsp), %xmm8, %xmm15",
  "punpcklbw %xmm1, %xmm2", "punpcklwd (%rax), %xmm3", "punpckldq %xmm4, %xmm5",
  "punpcklqdq 16(%rsp), %xmm6", "punpckhbw (%rax), %xmm7", "punpckhwd %xmm8, %xmm9",
  "punpckhdq 16(%rsp), %xmm10", "punpckhqdq %xmm11, %xmm12",
  "vpunpcklbw %xmm1, %xmm2, %xmm3", "vpunpcklwd (%rax), %ymm4, %ymm5", "vpunpckldq %zmm6, %zmm7, %zmm8",
  "vpunpcklqdq 32(%rsp), %ymm9, %ymm10", "vpunpckhbw %zmm1, %zmm2, %zmm3", "vpunpckhwd %ymm4, %ymm5, %ymm6",
  "vpunpckhdq (%rax), %xmm7, %xmm8", "vpunpckhqdq %ymm9, %ymm10, %ymm11",
  "vperm2i128 $0x20, %ymm1, %ymm2, %ymm3", "vperm2i128 $0x31, (%rax), %ymm4, %ymm5",
  "pclmulqdq $0x00, %xmm1, %xmm2", "pclmulqdq $0x11, 16(%rsp), %xmm3", "vpclmulqdq $0x01, %xmm1, %xmm2, %xmm3",
  "vpclmulqdq $0x10, (%rax), %ymm4, %ymm5", "vpclmulqdq $0x11, %zmm6, %zmm7, %zmm31",
  "kmovw %eax, %k0", "kmovw %eax, %k1", "kmovq %k2, %rax", "kmovb (%rsp), %k3",
  "kmovd %k4, 8(%rsp)", "kmovq %k5, %k6", "kmovb %k7, %ecx",
  -- data words: a label, a difference of labels, a literal
  ".short sym", "a:\nb:\n  .short b - a", ".short 7",
  ".long sym", "a:\nb:\n  .long b-a", ".long -1",
  ".quad sym", "a:\nb:\n  .quad b-a", ".quad 0xFFFFFFFFFFFFFFFF", ".quad sym+8",
  "movq $b-a, %rax",
  -- a jump table: clang -O2 output for a three-case switch
  jumpTable
]

/-- info: [] -/
#guard_msgs in
#eval corpus.filterM (fun s => (!·) <$> roundtrips s)

/-- One line per maskable mnemonic and operand form. -/
def maskable : List String := [
  "vpsllw $3, %xmm1, %xmm2", "vpslld $3, (%rsp), %ymm3", "vpsllq $3, %zmm4, %zmm5",
  "vpsllw %xmm1, %ymm2, %ymm3", "vpslld %xmm1, %zmm2, %zmm3", "vpsllq %xmm1, %xmm2, %xmm3",
  "vpsllw (%rax), %zmm4, %zmm5", "vpslld (%rax), %xmm4, %xmm5", "vpsllq (%rax), %ymm4, %ymm5",
  "vpsrlw $3, %xmm1, %xmm2", "vpsrld $3, (%rsp), %ymm3", "vpsrlq $3, %zmm4, %zmm5",
  "vpsrlw %xmm1, %ymm2, %ymm3", "vpsrld %xmm1, %zmm2, %zmm3", "vpsrlq %xmm1, %xmm2, %xmm3",
  "vpsrlw (%rax), %zmm4, %zmm5", "vpsrld (%rax), %xmm4, %xmm5", "vpsrlq (%rax), %ymm4, %ymm5",
  "vprord $7, %zmm7, %zmm8", "vprorq $63, (%rsp), %ymm9", "vprorq $1, %xmm1, %xmm2",
  "vpaddb %ymm1, %ymm2, %ymm3", "vpaddw (%rax), %zmm4, %zmm5", "vpaddd %zmm2, %zmm3, %zmm4",
  "vpaddq %xmm6, %xmm7, %xmm8",
  "vpermb %xmm1, %xmm2, %xmm3", "vpermw (%rsi), %ymm4, %ymm5", "vpermd %zmm1, %zmm2, %zmm3",
  "vpermq (%rsi), %ymm4, %ymm5",
  "vpermi2b (%rax), %ymm4, %ymm5", "vpermi2w %zmm1, %zmm2, %zmm3",
  "vpermi2d (%rsp), %zmm13, %zmm24", "vpermi2q %xmm10, %xmm11, %xmm12",
  "vpunpcklbw %xmm1, %xmm2, %xmm3", "vpunpcklwd (%rax), %ymm4, %ymm5",
  "vpunpckldq %zmm6, %zmm7, %zmm8", "vpunpcklqdq 32(%rsp), %ymm9, %ymm10",
  "vpunpckhbw %zmm1, %zmm2, %zmm3", "vpunpckhwd %ymm4, %ymm5, %ymm6",
  "vpunpckhdq (%rax), %xmm7, %xmm8", "vpunpckhqdq %ymm9, %ymm10, %ymm11",
  "vpternlogd $0xca, %zmm11, %zmm12, %zmm13", "vpternlogd $0x96, 64(%rsp), %ymm14, %ymm31",
  "vpternlogq $0xca, (%rsp){1to8}, %zmm11, %zmm12", "vpternlogd $0x96, 4(%rsp){1to8}, %ymm14, %ymm31",
  "vpandd (%rax){1to16}, %zmm1, %zmm2", "vpandq 8(%rax){1to8}, %zmm1, %zmm2",
  "vpandnd (%rax){1to8}, %ymm1, %ymm2", "vpandnq (%rax){1to4}, %ymm1, %ymm2",
  "vpord (%rax){1to4}, %xmm1, %xmm2", "vporq (%rax){1to2}, %xmm1, %xmm2",
  "vpxord (%rax){1to16}, %zmm1, %zmm2", "vpxorq (%rax){1to8}, %zmm1, %zmm2",
  "vpaddd (%rax){1to16}, %zmm1, %zmm2", "vpaddq (%rax){1to8}, %zmm1, %zmm2",
  "vprord $3, (%rax){1to16}, %zmm1", "vprorq $5, (%rax){1to4}, %ymm1",
  "vpslld $2, (%rax){1to16}, %zmm1", "vpsrlq $4, (%rax){1to2}, %xmm1",
  "vshufps $0x44, (%rax){1to16}, %zmm1, %zmm2",
  "vpunpckldq (%rax){1to8}, %ymm1, %ymm2", "vpunpckhqdq (%rax){1to8}, %zmm1, %zmm2",
  "vpermd (%rax){1to16}, %zmm1, %zmm2", "vpermq (%rax){1to4}, %ymm1, %ymm2",
  "vpermi2d (%rax){1to16}, %zmm1, %zmm2", "vpermi2q (%rax){1to8}, %zmm1, %zmm2",
  "vpshufb %zmm0, %zmm1, %zmm2", "vpshufb (%rax), %xmm3, %xmm4",
  "vshufps $0x44, %zmm5, %zmm6, %zmm7", "vshufps $0xdd, 64(%rsp), %xmm8, %xmm9",
  "vinserti64x4 $1, %ymm14, %zmm15, %zmm16", "vinserti64x4 $0, 32(%rsp), %zmm17, %zmm18",
  "vmovups (%rsp), %zmm0", "vmovups %ymm1, 32(%rsp)", "vmovups %xmm2, %xmm3",
  "vmovaps (%rsp), %zmm0", "vmovaps %ymm1, 32(%rsp)", "vmovaps %xmm2, %xmm3",
  "vmovdqu8 (%rsp), %zmm0", "vmovdqu16 %ymm1, 32(%rsp)", "vmovdqu32 %xmm2, %xmm3",
  "vmovdqu64 (%rsp), %zmm4", "vmovdqa32 (%rsp), %zmm0", "vmovdqa64 %ymm1, 32(%rsp)",
  "vmovdqa32 %xmm2, %xmm3"
]

/-- info: [] -/
#guard_msgs in
#eval (maskable.flatMap fun s => [s ++ "{%k1}", s ++ "{%k7}{z}"]).filterM (fun s => (!·) <$> roundtrips s)

-- Data words keep their symbolic value.
run_meta do
  let p ← Meta.parse ".LJT:\n  .long .Lcase0 - .LJT\n  .quad 5"
  assert! p == [.label ".LJT", .word 4 (.sub (.label ".Lcase0") (.label ".LJT")),
      .word 8 (.int64 5)]


-- The jump-table entries are label differences, kept symbolic, so a jump table round-trips
-- without fixing the layout.
run_meta do
  let p ← Meta.parse jumpTable
  let table := p.drop (p.length - 3)
  assert! table == [0, 1, 2].map (fun k => .word 4 (.sub (.label s!".Lcase{k}") (.label ".LJTI0_0"))) &&
    (table.map (Directive.fakeSize 0 ·)).sum == 12

-- Data words print with the directive of their size.
#guard toATT [.word 1 (.label "a"), .word 2 (.label "a"), .word 4 (.int64 3),
    .word 8 (.sub (.label "b") (.label "a"))] == ".byte a\n.short a\n.long 3\n.quad b-a"

-- Nested sums and differences keep parentheses (#291).
#guard ATT.const (.sub (.label "L") (.sub (.label "M") (.int64 4))) == "L-(M-4)"
#guard ATT.const (.sub (.label "L") (.add (.label "M") (.int64 4))) == "L-(M+4)"
#guard ATT.const (.add (.label "L") (.sub (.label "M") (.label "N"))) == "L+(M-N)"
#guard ATT.const (.sub (.sub (.label "L") (.label "M")) (.int64 4)) == "(L-M)-4"
#guard ATT.const (.sub (.label "L") (.add (.sub (.label "M") (.label "N")) (.int64 4))) == "L-((M-N)+4)"
#guard ATT.instr (.regular .W64 .W64
    (.add (.reg (.low .rax .W64)) (.imm (.sub (.label "L") (.sub (.label "M") (.int64 4)))))) ==
  "addq $L-(M-4), %rax"
#guard toATT [.word 8 (.sub (.label "L") (.add (.label "M") (.int64 4)))] == ".quad L-(M+4)"

run_meta do
  assert! ← ["cmove %ax, %bx", "cmovzl %eax, %ebx", "cmovnew %ax, %bx", "cmovnel %eax, %ebx", "cmovneq %rax, %rbx"].allM roundtrips
  assert! ← ["loopz foo", "loopnz foo", "loopq foo", "loopeq foo", "loopneq foo", "loopzl foo", "loopnzl foo",
    "loopzw foo", "loopnzw foo", "addr32 loop foo", "addr32 loope foo", "addr32 loopne foo"].allM roundtrips
  assert! ← ["cbtw", "cwtl", "cltq", "cwtd", "cltd", "cqto"].allM roundtrips

-- Printed form is canonical AT&T.
run_meta do
  let p ← Meta.parse "movq %rax, -16(%rbp,%rcx,8)\nfoo: imul $3, 8(%eax), %ebx\njne foo\ncall %rax\njmp 8(%rax)\njmp *sym\nnop"
  assert! toATT p == "movq %rax, -16(%rbp,%rcx,8)\nfoo:\nimull $3, 8(%eax), %ebx\njne foo\ncall *%rax\njmp *8(%rax)\njmp *sym\nnop"

-- Every program in the hardware test corpus round-trips.
run_meta do
  for f in ← System.FilePath.readDir "Kraken/X64/Test/asm" do
    if f.path.extension == some "S" then
      unless ← withCurrHeartbeats <| roundtrips (stripDirectives (← IO.FS.readFile f.path)) do
        throwError s!"{f.path} does not round-trip"
