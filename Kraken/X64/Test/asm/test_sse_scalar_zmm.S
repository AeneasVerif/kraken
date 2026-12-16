# Test: legacy SSE scalar arithmetic and conversions on an xmm register keep bits 256 to 511 of
# the zmm register
# Requires: avx512f

# The stack is filled with 0xff, so these loads set every bit of zmm0 to zmm9.
subq $0x80, %rsp
vmovdqu32 64(%rsp), %zmm0
vmovdqu32 64(%rsp), %zmm1
vmovdqu32 64(%rsp), %zmm2
vmovdqu32 64(%rsp), %zmm3
vmovdqu32 64(%rsp), %zmm4
vmovdqu32 64(%rsp), %zmm5
vmovdqu32 64(%rsp), %zmm6
vmovdqu32 64(%rsp), %zmm7
vmovdqu32 64(%rsp), %zmm8
vmovdqu32 64(%rsp), %zmm9
movq $0x3ff8000000000000, %rax
movq %rax, 0(%rsp)
movq $0x40000000, %rax
movq %rax, 8(%rsp)
movl $7, %ebx

addsd (%rsp), %xmm0
subss 8(%rsp), %xmm1
mulsd (%rsp), %xmm2
divss 8(%rsp), %xmm3
sqrtsd (%rsp), %xmm4
maxss 8(%rsp), %xmm5
cvtss2sd 8(%rsp), %xmm6
cvtsd2ss (%rsp), %xmm7
cvtsi2sd %ebx, %xmm8
cvtsi2ssq (%rsp), %xmm9

addq $0x80, %rsp
