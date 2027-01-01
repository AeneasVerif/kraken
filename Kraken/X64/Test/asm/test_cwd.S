# Test: cwd/cdq/cqo (and AT&T aliases cwtd/cltd/cqto) sign-extend rax into rdx without affecting flags
std

# End-to-end cqo + idivq (before flag-preserving checks below)
movq $-1000000007, %rax
movq $0xdeadbeef, %rdx
movq $10, %rcx
cqo
idivq %rcx
movq %rax, %rsi
movq %rdx, %rdi

# cwd / cwtd: AX -> DX:AX, preserving RDX[63:16] and RAX
movabsq $0xdeadbeef12348000, %rax
movabsq $0xcafebabe11220000, %rdx
cwd
movq %rax, %r8
movq %rdx, %r9

movabsq $0xdeadbeefffff7fff, %rax
movabsq $0xcafebabe1122ffff, %rdx
cwtd
movq %rdx, %r10

# cdq / cltd: EAX -> EDX:EAX, zeroing RDX[63:32] while preserving RAX[63:32]
movabsq $0xdeadbeef80001234, %rax
movabsq $0xcafebabe00000000, %rdx
cdq
movq %rax, %r11
movq %rdx, %r12

movabsq $0xdeadbeef7fffffff, %rax
movabsq $0xcafebabeffffffff, %rdx
cltd
movq %rdx, %r13

# cqo / cqto: RAX -> RDX:RAX
movabsq $0x8000000000000000, %rax
movabsq $0x123456789abcdef0, %rdx
cqo
movq %rdx, %r14

movq $-1, %rax
movq $42, %rdx
cqto
movq %rdx, %r15

movq $0, %rax
movq $-1, %rdx
cqo
movq %rdx, %rbx

# Verify status and direction flags are preserved
movb $0x80, %cl
addb $0x80, %cl
movabsq $0x7fffffffffffffff, %rax
movq $-1, %rdx
cqto
