# Test: vpermb permutes 8-bit lanes across xmm, ymm, and zmm (index masked by lane count)
# Requires: avx512f, avx512vbmi

subq $0x90, %rsp
movq $0x8786858483828180, %rcx
movq %rcx, 3(%rsp)
movq $0x8f8e8d8c8b8a8988, %rcx
movq %rcx, 11(%rsp)
movq $0x9796959493929190, %rcx
movq %rcx, 19(%rsp)
movq $0x9f9e9d9c9b9a9998, %rcx
movq %rcx, 27(%rsp)
movq $0xa7a6a5a4a3a2a1a0, %rcx
movq %rcx, 35(%rsp)
movq $0xafaeadacabaaa9a8, %rcx
movq %rcx, 43(%rsp)
movq $0xb7b6b5b4b3b2b1b0, %rcx
movq %rcx, 51(%rsp)
movq $0xbfbebdbcbbbab9b8, %rcx
movq %rcx, 59(%rsp)

movq $0x403f212011100100, %rcx
movq %rcx, 68(%rsp)
movq $0xfff081807f33220f, %rcx
movq %rcx, 76(%rsp)
movq $0x1f1e1d1c1b1a1918, %rcx
movq %rcx, 84(%rsp)
movq $0x2726252423222120, %rcx
movq %rcx, 92(%rsp)
movq $0xc0bf908f605f4100, %rcx
movq %rcx, 100(%rsp)
movq $0x38393a3b3c3d3e3f, %rcx
movq %rcx, 108(%rsp)
movq $0x00ff7e8255aa1234, %rcx
movq %rcx, 116(%rsp)
movq $0xfe02030405060731, %rcx
movq %rcx, 124(%rsp)

vmovdqu32 3(%rsp), %zmm0
vmovdqu32 68(%rsp), %zmm1
vmovdqu32 3(%rsp), %zmm4
vmovdqu32 3(%rsp), %zmm5
vpermb %zmm0, %zmm1, %zmm2
vpermb 3(%rsp), %zmm1, %zmm3
vpermb %ymm0, %ymm1, %ymm4
vpermb %xmm0, %xmm1, %xmm5
vpermb %zmm0, %zmm1, %zmm31

addq $0x90, %rsp
