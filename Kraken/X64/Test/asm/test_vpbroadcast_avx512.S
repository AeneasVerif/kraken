# Test: AVX-512 vpbroadcast{b,w,d,q} (including GPR sources and ZMM destinations) and
# vbroadcasti{32x4,64x2,32x8,64x4}
# Requires: avx512f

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

vmovdqu32 0(%rsp), %zmm0
movq $0x1122334455667788, %rax
movq $0xaabbccddeeff0011, %rdx
movq $0xfedcba9876543210, %r9

# GPR sources across xmm, ymm, and zmm destinations (including EVEX-only zmm16..31).
vpbroadcastb %eax, %xmm1
vpbroadcastw %edx, %ymm2
vpbroadcastd %r9d, %zmm3
vpbroadcastq %rax, %zmm4
vpbroadcastb %r9d, %zmm16
vpbroadcastw %eax, %zmm17
vpbroadcastd %edx, %xmm18
vpbroadcastq %r9, %ymm19

# XMM and unaligned memory sources into zmm destinations.
vpbroadcastb %xmm0, %zmm5
vpbroadcastw %xmm0, %zmm6
vpbroadcastd %xmm0, %zmm7
vpbroadcastq %xmm0, %zmm8
vpbroadcastb 1(%rsp), %zmm9
vpbroadcastw 3(%rsp), %zmm10
vpbroadcastd 5(%rsp), %zmm11
vpbroadcastq 9(%rsp), %zmm12

# 128-bit chunk broadcasts into ymm and zmm (verifying ymm clears bits 256..511).
vmovdqu32 %zmm0, %zmm13
vbroadcasti32x4 0(%rsp), %ymm13
vbroadcasti32x4 1(%rsp), %zmm14
vmovdqu32 %zmm0, %zmm15
vbroadcasti64x2 16(%rsp), %ymm15
vbroadcasti64x2 3(%rsp), %zmm20

# 256-bit chunk broadcasts into zmm (aligned, unaligned, and EVEX-only zmm31).
vbroadcasti32x8 0(%rsp), %zmm21
vbroadcasti32x8 5(%rsp), %zmm22
vbroadcasti64x4 0(%rsp), %zmm23
vbroadcasti64x4 7(%rsp), %zmm31

addq $0x40, %rsp
