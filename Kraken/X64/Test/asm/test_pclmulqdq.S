# Test: pclmulqdq multiplies, carry-less, the quadword of the destination that bit 0 of the immediate
# picks by the quadword of the source that bit 4 picks, leaving the bits above unchanged

# The stack should be dqword-aligned (so all m128 ops are OK)
subq $0x40, %rsp
movq $0xffffffffffffffff, %rax
movq %rax, 0(%rsp)
movq $0x8000000000000001, %rax
movq %rax, 8(%rsp)
movq $0x1111111111111111, %rax
movq %rax, 16(%rsp)
movq $0x2222222222222222, %rax
movq %rax, 24(%rsp)
movq $0x0123456789abcdef, %rax
movq %rax, 32(%rsp)
movq $0xfedcba9876543210, %rax
movq %rax, 40(%rsp)
movq $0x3333333333333333, %rax
movq %rax, 48(%rsp)
movq $0x4444444444444444, %rax
movq %rax, 56(%rsp)

vmovdqu 32(%rsp), %ymm0
vmovdqu 0(%rsp), %ymm1

vmovdqu %ymm0, %ymm2
pclmulqdq $0x00, %xmm1, %xmm2
vmovdqu %ymm0, %ymm3
pclmulqdq $0x01, %xmm1, %xmm3
vmovdqu %ymm0, %ymm4
pclmulqdq $0x10, %xmm1, %xmm4
vmovdqu %ymm0, %ymm5
pclmulqdq $0x11, 0(%rsp), %xmm5
# Only bits 0 and 4 of the immediate matter.
vmovdqu %ymm0, %ymm6
pclmulqdq $0xee, %xmm1, %xmm6
# The destination is also the source.
vmovdqu %ymm1, %ymm7
pclmulqdq $0x11, %xmm7, %xmm7

addq $0x40, %rsp
