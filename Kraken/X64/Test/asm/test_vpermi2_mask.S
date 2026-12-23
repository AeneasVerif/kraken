# Test: vpermi2w/vpermi2d/vpermi2q under a merging and a zeroing writemask (merging keeps the indices)
# Requires: avx512f, avx512bw

subq $0x100, %rsp
movq $0x706050403020100, %rcx
movq %rcx, 0(%rsp)
movq $0xf0e0d0c0b0a0908, %rcx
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
movq $0x5756555453525150, %rcx
movq %rcx, 64(%rsp)
movq $0x5f5e5d5c5b5a5958, %rcx
movq %rcx, 72(%rsp)
movq $0x6766656463626160, %rcx
movq %rcx, 80(%rsp)
movq $0x6f6e6d6c6b6a6968, %rcx
movq %rcx, 88(%rsp)
movq $0x7776757473727170, %rcx
movq %rcx, 96(%rsp)
movq $0x7f7e7d7c7b7a7978, %rcx
movq %rcx, 104(%rsp)
movq $0x8786858483828180, %rcx
movq %rcx, 112(%rsp)
movq $0x8f8e8d8c8b8a8988, %rcx
movq %rcx, 120(%rsp)
movq $0x1000000000, %rcx
movq %rcx, 128(%rsp)
movq $0x1100000001, %rcx
movq %rcx, 136(%rsp)
movq $0xff0000001f, %rcx
movq %rcx, 144(%rsp)
movq $0x800000017, %rcx
movq %rcx, 152(%rsp)
movq $0x300000013, %rcx
movq %rcx, 160(%rsp)
movq $0xffffffe50000000c, %rcx
movq %rcx, 168(%rsp)
movq $0x600000016, %rcx
movq %rcx, 176(%rsp)
movq $0x1e0000000f, %rcx
movq %rcx, 184(%rsp)

movq $0x9669a5c3, %rax
kmovd %eax, %k1

vmovdqu32 0(%rsp), %zmm0
vmovdqu32 64(%rsp), %zmm1
vmovdqu32 128(%rsp), %zmm3
vpermi2w %zmm1, %zmm0, %zmm3{%k1}
vmovdqu32 128(%rsp), %zmm4
vpermi2w 64(%rsp), %ymm0, %ymm4{%k1}{z}
vmovdqu32 128(%rsp), %zmm5
vpermi2w %xmm1, %xmm0, %xmm5{%k1}
vmovdqu32 128(%rsp), %zmm6
vpermi2d %zmm1, %zmm0, %zmm6{%k1}
vmovdqu32 128(%rsp), %zmm7
vpermi2d 64(%rsp), %ymm0, %ymm7{%k1}{z}
vmovdqu32 128(%rsp), %zmm8
vpermi2d %xmm1, %xmm0, %xmm8{%k1}
vmovdqu32 128(%rsp), %zmm9
vpermi2q %zmm1, %zmm0, %zmm9{%k1}
vmovdqu32 128(%rsp), %zmm10
vpermi2q 64(%rsp), %ymm0, %ymm10{%k1}{z}
vmovdqu32 128(%rsp), %zmm11
vpermi2q %xmm1, %xmm0, %xmm11{%k1}

addq $0x100, %rsp
