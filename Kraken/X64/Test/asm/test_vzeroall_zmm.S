# Test: vzeroall clears zmm0..15 and leaves zmm16..31 unchanged
# Requires: avx512f

subq $0x80, %rsp
movq $0x1122334455667788, %rax
movq %rax, 0(%rsp)
movq $0x99aabbccddeeff00, %rax
movq %rax, 56(%rsp)
movq $0x0123456789abcdef, %rax
movq %rax, 64(%rsp)
movq $0xfedcba9876543210, %rax
movq %rax, 120(%rsp)

vmovdqu32 0(%rsp), %zmm0
vmovdqu32 0(%rsp), %zmm1
vmovdqu32 0(%rsp), %zmm2
vmovdqu32 0(%rsp), %zmm3
vmovdqu32 0(%rsp), %zmm4
vmovdqu32 0(%rsp), %zmm5
vmovdqu32 0(%rsp), %zmm6
vmovdqu32 0(%rsp), %zmm7
vmovdqu32 0(%rsp), %zmm8
vmovdqu32 0(%rsp), %zmm9
vmovdqu32 0(%rsp), %zmm10
vmovdqu32 0(%rsp), %zmm11
vmovdqu32 0(%rsp), %zmm12
vmovdqu32 0(%rsp), %zmm13
vmovdqu32 0(%rsp), %zmm14
vmovdqu32 0(%rsp), %zmm15
vmovdqu32 64(%rsp), %zmm16
vmovdqu32 64(%rsp), %zmm23
vmovdqu32 64(%rsp), %zmm31
addq $0x80, %rsp

vzeroall
