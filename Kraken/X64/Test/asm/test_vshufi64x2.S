# Test: vshufi64x2 picks each 128-bit block of the result from the first source for the low half,
# and from the second for the high half, by fields of the immediate
# Requires: avx512f

subq $0x80, %rsp
movq $0x0001020304050607, %rax
movq %rax, 0(%rsp)
movq $0x08090a0b0c0d0e0f, %rax
movq %rax, 8(%rsp)
movq $0x1011121314151617, %rax
movq %rax, 16(%rsp)
movq $0x18191a1b1c1d1e1f, %rax
movq %rax, 24(%rsp)
movq $0x2021222324252627, %rax
movq %rax, 32(%rsp)
movq $0x28292a2b2c2d2e2f, %rax
movq %rax, 40(%rsp)
movq $0x3031323334353637, %rax
movq %rax, 48(%rsp)
movq $0x38393a3b3c3d3e3f, %rax
movq %rax, 56(%rsp)
movq $0x4041424344454647, %rax
movq %rax, 64(%rsp)
movq $0x48494a4b4c4d4e4f, %rax
movq %rax, 72(%rsp)
movq $0x5051525354555657, %rax
movq %rax, 80(%rsp)
movq $0x58595a5b5c5d5e5f, %rax
movq %rax, 88(%rsp)
movq $0x6061626364656667, %rax
movq %rax, 96(%rsp)
movq $0x68696a6b6c6d6e6f, %rax
movq %rax, 104(%rsp)
movq $0x7071727374757677, %rax
movq %rax, 112(%rsp)
movq $0x78797a7b7c7d7e7f, %rax
movq %rax, 120(%rsp)

vmovdqu32 0(%rsp), %zmm0
vmovdqu32 64(%rsp), %zmm1

vshufi64x2 $0x4e, %zmm1, %zmm0, %zmm2
vshufi64x2 $0x1b, 64(%rsp), %zmm0, %zmm3
# A register only EVEX can encode, and the first source is also the second.
vshufi64x2 $0xe4, %zmm0, %zmm0, %zmm31
vmovdqu32 %zmm1, %zmm20
vshufi64x2 $0x01, %ymm20, %ymm0, %ymm17
# The 256-bit form clears the destination above bit 255.
vmovdqu32 %zmm1, %zmm5
vshufi64x2 $0x01, %ymm1, %ymm0, %ymm5
vshufi64x2 $0x02, 32(%rsp), %ymm1, %ymm6

addq $0x80, %rsp
