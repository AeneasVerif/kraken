# Test: vextractf64x4 extracts the 256-bit half picked by bit 0 of the immediate
# Requires: avx512f

subq $0x100, %rsp
movq $0x0706050403020100, %rcx
movq %rcx, 0(%rsp)
movq $0x0f0e0d0c0b0a0908, %rcx
movq %rcx, 8(%rsp)
movq $0x1716151413121110, %rcx
movq %rcx, 16(%rsp)
movq $0x1f1e1d1c1b1a1918, %rcx
movq %rcx, 24(%rsp)
movq $0x2726252423222120, %rcx
movq %rcx, 32(%rsp)
movq $0x2f2e2d2c2b2a2928, %rcx
movq %rcx, 40(%rsp)
movq $0x3736353433323130, %rcx
movq %rcx, 48(%rsp)
movq $0x3f3e3d3c3b3a3938, %rcx
movq %rcx, 56(%rsp)

vmovdqu32 0(%rsp), %zmm0
vmovdqu32 0(%rsp), %zmm2
vmovdqu32 0(%rsp), %zmm3
vextractf64x4 $0, %zmm0, %ymm2
vextractf64x4 $1, %zmm0, %ymm3
vextractf64x4 $3, %zmm0, %ymm4
vextractf64x4 $1, %zmm0, 65(%rsp)
vmovdqu 65(%rsp), %ymm5

addq $0x100, %rsp
