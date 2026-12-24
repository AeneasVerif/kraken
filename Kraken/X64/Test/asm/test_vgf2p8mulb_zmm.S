# Test: vgf2p8mulb multiplies each byte of the first source by the same byte of the second in GF(2^8),
# on zmm registers
# Requires: avx512f, gfni

subq $0x80, %rsp
movq $0x80ff01005783c3d8, %rax
movq %rax, 0(%rsp)
movq $0x0123456789abcdef, %rax
movq %rax, 8(%rsp)
movq $0x8040201008040201, %rax
movq %rax, 16(%rsp)
movq $0xffffffffffffffff, %rax
movq %rax, 24(%rsp)
movq $0x00000000deadbeef, %rax
movq %rax, 32(%rsp)
movq $0xc3d8eef59982b4af, %rax
movq %rax, 40(%rsp)
movq $0x6c77415a362d1b00, %rax
movq %rax, 48(%rsp)
movq $0x7fffffffffffffff, %rax
movq %rax, 56(%rsp)
movq $0x02ff80ff8357021b, %rax
movq %rax, 64(%rsp)
movq $0xfedcba9876543210, %rax
movq %rax, 72(%rsp)
movq $0x1b1b1b1b1b1b1b1b, %rax
movq %rax, 80(%rsp)
movq $0x5555555555555555, %rax
movq %rax, 88(%rsp)
movq $0xaaaaaaaaaaaaaaaa, %rax
movq %rax, 96(%rsp)
movq $0x0000000100000001, %rax
movq %rax, 104(%rsp)
movq $0xf0f0f0f00f0f0f0f, %rax
movq %rax, 112(%rsp)
movq $0x8383838383838383, %rax
movq %rax, 120(%rsp)

vmovdqu32 0(%rsp), %zmm0
vmovdqu32 64(%rsp), %zmm1
vgf2p8mulb %zmm1, %zmm0, %zmm2
vgf2p8mulb 64(%rsp), %zmm0, %zmm3
# A register only EVEX can encode.
vgf2p8mulb %zmm1, %zmm0, %zmm31
vmovdqu32 %zmm1, %zmm20
vgf2p8mulb %ymm20, %ymm0, %ymm17
vgf2p8mulb %xmm1, %xmm20, %xmm18
# The 256-bit form clears the destination above bit 255.
vmovdqu32 %zmm1, %zmm4
vgf2p8mulb %ymm0, %ymm0, %ymm4

addq $0x80, %rsp
