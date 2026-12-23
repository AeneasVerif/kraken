# Test: cwd/cdq/cqo (and AT&T aliases cwtd/cltd/cqto) sign-extend rax into rdx without affecting flags

# cwd: AX -> DX:AX, preserving RDX[63:16] and RAX
movq $0xdeadbeef12348000, %rax
movq $0xcafebabe11220000, %rdx
cwd
movq %rax, %r8
movq %rdx, %r9

movq $0xdeadbeefffff7fff, %rax
movq $0xcafebabe1122ffff, %rdx
cwtd
movq %rdx, %r10

# cdq: EAX -> EDX:EAX, zeroing RDX[63:32] while preserving RAX[63:32]
movq $0xdeadbeef80001234, %rax
movq $0xcafebabe00000000, %rdx
cdq
movq %rax, %r11
movq %rdx, %r12

movq $0xdeadbeef7fffffff, %rax
movq $0xcafebabeffffffff, %rdx
cltd
movq %rdx, %r13

# cqo: RAX -> RDX:RAX
movq $0x8000000000000000, %rax
movq $0, %rdx
cqo
movq %rdx, %r14

# Verify flags are preserved
movb $0x80, %cl
addb $0x80, %cl
movq $0x7fffffffffffffff, %rax
movq $0xffffffffffffffff, %rdx
cqto
