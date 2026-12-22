# Test: cwd/cwtd, cdq/cltd, cqo/cqto sign-extension of RAX into RDX (flags preserved).
std

# End-to-end cqo + idivq (before flag-preserving checks below)
movq $-1000000007, %rax
movq $0xdeadbeef, %rdx
movq $10, %rcx
cqo
idivq %rcx
movq %rax, %rsi
movq %rdx, %rdi

# 64-bit negative (cqo / cqto) with definite flags set via addq
movabsq $0x8000000000000000, %rax
movabsq $0x123456789abcdef0, %rdx
addq $0, %rax                   # sets SF=1, ZF=0, PF=1, CF=0, OF=0, AF=0
cqo
movq %rdx, %r8

movq $-1, %rax
movq $42, %rdx
cqto
movq %rdx, %r9

# 64-bit non-negative (cqo / cqto)
movabsq $0x7fffffffffffffff, %rax
movq $-1, %rdx
cqo
movq %rdx, %r10

movq $0, %rax
movq $-1, %rdx
cqto
movq %rdx, %r11

# 32-bit cdq / cltd (zero-extends EDX into RDX, preserves flags)
movl $0x80000000, %eax
movabsq $0xfeedface00000000, %rdx
cdq
movq %rdx, %r12

movl $0x7fffffff, %eax
movabsq $0xfeedfacecafebeef, %rdx
cltd
movq %rdx, %r13

# 16-bit cwd / cwtd (preserves upper 48 bits of RDX and flags)
movw $0x8000, %ax
movabsq $0x1122334455660000, %rdx
cwd
movq %rdx, %r14

movw $0x7fff, %ax
movabsq $0x112233445566ffff, %rdx
cwtd
movq %rdx, %r15
