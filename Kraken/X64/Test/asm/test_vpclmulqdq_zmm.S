# Test: vpclmulqdq multiplies, carry-less, one quadword of each source within each of the four 16-byte
# blocks of a zmm register
# Requires: avx512f, vpclmulqdq

subq $0x80, %rsp
movq $0xffffffffffffffff, %rax
movq %rax, 0(%rsp)
movq $0x8000000000000001, %rax
movq %rax, 8(%rsp)
movq $0x0123456789abcdef, %rax
movq %rax, 16(%rsp)
movq $0xfedcba9876543210, %rax
movq %rax, 24(%rsp)
movq $0x00000000deadbeef, %rax
movq %rax, 32(%rsp)
movq $0xc3d8eef59982b4af, %rax
movq %rax, 40(%rsp)
movq $0x6c77415a362d1b00, %rax
movq %rax, 48(%rsp)
movq $0x7fffffffffffffff, %rax
movq %rax, 56(%rsp)
movq $0x1b, %rax
movq %rax, 64(%rsp)
movq $0x8000000000000000, %rax
movq %rax, 72(%rsp)
movq $0x5555555555555555, %rax
movq %rax, 80(%rsp)
movq $0xaaaaaaaaaaaaaaaa, %rax
movq %rax, 88(%rsp)
movq $0x0000000100000001, %rax
movq %rax, 96(%rsp)
movq $0x1, %rax
movq %rax, 104(%rsp)
movq $0xf0f0f0f00f0f0f0f, %rax
movq %rax, 112(%rsp)
movq $0x3, %rax
movq %rax, 120(%rsp)

vmovdqu32 0(%rsp), %zmm0
vmovdqu32 64(%rsp), %zmm1
vpclmulqdq $0x00, %zmm1, %zmm0, %zmm2
vpclmulqdq $0x01, %zmm1, %zmm0, %zmm3
vpclmulqdq $0x10, %zmm1, %zmm0, %zmm4
vpclmulqdq $0x11, 64(%rsp), %zmm0, %zmm5
# A register only EVEX can encode.
vpclmulqdq $0x10, %zmm1, %zmm0, %zmm31
# The 256-bit form clears the destination above bit 255.
vmovdqu32 %zmm1, %zmm6
vpclmulqdq $0x01, %ymm0, %ymm0, %ymm6

addq $0x80, %rsp
