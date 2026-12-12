# Test: legacy SSE moves into an xmm register keep bits 256 to 511 of the zmm register
# Requires: avx512f

# The stack is filled with 0xff, so these loads set every bit of zmm0 to zmm5.
subq $0x80, %rsp
vmovdqu32 64(%rsp), %zmm0
vmovdqu32 64(%rsp), %zmm1
vmovdqu32 64(%rsp), %zmm2
vmovdqu32 64(%rsp), %zmm3
vmovdqu32 64(%rsp), %zmm4
vmovdqu32 64(%rsp), %zmm5
movq $0x1122334455667788, %rax
movq %rax, 0(%rsp)
movq %rax, 8(%rsp)

movd %eax, %xmm0
movq %rax, %xmm1
movq %xmm0, %xmm2
movss (%rsp), %xmm3
movsd %xmm0, %xmm4
movapd (%rsp), %xmm5

addq $0x80, %rsp
