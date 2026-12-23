# Test: vpbroadcast{b,w,d,q} and vbroadcasti128 broadcast scalar and 128-bit integer chunks from
# XMM registers and memory into XMM and YMM destinations

subq $0x40, %rsp
movq $0x0706050403020100, %rax
movq %rax, 0(%rsp)
movq $0x0f0e0d0c0b0a0908, %rax
movq %rax, 8(%rsp)
movq $0x1716151413121110, %rax
movq %rax, 16(%rsp)
movq $0x1f1e1d1c1b1a1918, %rax
movq %rax, 24(%rsp)
movq $0x2726252423222120, %rax
movq %rax, 32(%rsp)
movq $0x2f2e2d2c2b2a2928, %rax
movq %rax, 40(%rsp)
movq $0x3736353433323130, %rax
movq %rax, 48(%rsp)
movq $0x3f3e3d3c3b3a3938, %rax
movq %rax, 56(%rsp)

vmovdqu 0(%rsp), %ymm0
# Pre-populate ymm1 to check that the 128-bit form clears bits 128..255.
vmovdqu 32(%rsp), %ymm1
vpbroadcastb %xmm0, %xmm1
vpbroadcastw %xmm0, %xmm2
vpbroadcastd %xmm0, %xmm3
vpbroadcastq %xmm0, %xmm4
vpbroadcastb %xmm0, %ymm5
vpbroadcastw %xmm0, %ymm6
vpbroadcastd %xmm0, %ymm7
vpbroadcastq %xmm0, %ymm8

# Unaligned memory sources for each scalar width.
vpbroadcastb 1(%rsp), %xmm9
vpbroadcastw 3(%rsp), %ymm10
vpbroadcastd 5(%rsp), %xmm11
vpbroadcastq 9(%rsp), %ymm12

# 128-bit chunk broadcasts (aligned, unaligned, and non-zero offset).
vbroadcasti128 0(%rsp), %ymm13
vbroadcasti128 1(%rsp), %ymm14
vbroadcasti128 16(%rsp), %ymm15

# Aliasing destination and source.
vpbroadcastw %xmm0, %ymm0

addq $0x40, %rsp
