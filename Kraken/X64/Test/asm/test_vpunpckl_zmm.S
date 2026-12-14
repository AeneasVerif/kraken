# Test: vpunpcklbw/wd/dq/qdq interleave within each of the four 16-byte blocks of a zmm register
# Requires: avx512f

subq $0x80, %rsp
movq $0x1716151413121110, %rax
movq %rax, 0(%rsp)
movq $0x1f1e1d1c1b1a1918, %rax
movq %rax, 8(%rsp)
movq $0x2726252423222120, %rax
movq %rax, 16(%rsp)
movq $0x2f2e2d2c2b2a2928, %rax
movq %rax, 24(%rsp)
movq $0x3736353433323130, %rax
movq %rax, 32(%rsp)
movq $0x3f3e3d3c3b3a3938, %rax
movq %rax, 40(%rsp)
movq $0x4746454443424140, %rax
movq %rax, 48(%rsp)
movq $0x4f4e4d4c4b4a4948, %rax
movq %rax, 56(%rsp)
movq $0x8786858483828180, %rax
movq %rax, 64(%rsp)
movq $0x8f8e8d8c8b8a8988, %rax
movq %rax, 72(%rsp)
movq $0x9796959493929190, %rax
movq %rax, 80(%rsp)
movq $0x9f9e9d9c9b9a9998, %rax
movq %rax, 88(%rsp)
movq $0xa7a6a5a4a3a2a1a0, %rax
movq %rax, 96(%rsp)
movq $0xafaeadacabaaa9a8, %rax
movq %rax, 104(%rsp)
movq $0xb7b6b5b4b3b2b1b0, %rax
movq %rax, 112(%rsp)
movq $0xbfbebdbcbbbab9b8, %rax
movq %rax, 120(%rsp)

vmovdqu32 0(%rsp), %zmm0
vmovdqu32 64(%rsp), %zmm1
vpunpcklbw %zmm1, %zmm0, %zmm2
vpunpcklwd %zmm1, %zmm0, %zmm3
vpunpckldq %zmm1, %zmm0, %zmm4
vpunpcklqdq %zmm1, %zmm0, %zmm5
vpunpckldq 64(%rsp), %zmm0, %zmm6

addq $0x80, %rsp
