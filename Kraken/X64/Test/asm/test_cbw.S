# Test: cbw/cwde/cdqe (and AT&T aliases cbtw/cwtl/cltq) sign-extend within rax without affecting flags

# cbw: AL -> AX, preserving RAX[63:16]
movq $0xdeadbeef12345680, %rax
cbw
movq %rax, %r8

movq $0xdeadbeef1234ff7f, %rax
cbtw
movq %rax, %r9

# cwde: AX -> EAX, zeroing RAX[63:32]
movq $0xdeadbeef12348000, %rax
cwde
movq %rax, %r10

movq $0xdeadbeefffff7fff, %rax
cwtl
movq %rax, %r11

# cdqe: EAX -> RAX
movq $0x0000000080000001, %rax
cdqe
movq %rax, %r12

# Verify flags are preserved
movb $0x80, %cl
addb $0x80, %cl
movq $0xffffffff7fffffff, %rax
cltq
