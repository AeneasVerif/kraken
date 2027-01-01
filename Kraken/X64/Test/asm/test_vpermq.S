# Test: vpermq permutes 64-bit lanes across ymm and zmm using a vector index (masked by lane count)
# Requires: avx512f

subq $0x90, %rsp
movq $0x1010101010101010, %rcx
movq %rcx, 3(%rsp)
movq $0x2121212121212121, %rcx
movq %rcx, 11(%rsp)
movq $0x3232323232323232, %rcx
movq %rcx, 19(%rsp)
movq $0x4343434343434343, %rcx
movq %rcx, 27(%rsp)
movq $0x5454545454545454, %rcx
movq %rcx, 35(%rsp)
movq $0x6565656565656565, %rcx
movq %rcx, 43(%rsp)
movq $0x7676767676767676, %rcx
movq %rcx, 51(%rsp)
movq $0x8787878787878787, %rcx
movq %rcx, 59(%rsp)

movq $7, 68(%rsp)
movq $0, 76(%rsp)
movq $10, 84(%rsp)
movq $5, 92(%rsp)
movq $255, 100(%rsp)
movq $3, 108(%rsp)
movq $1, 116(%rsp)
movq $4, 124(%rsp)

vmovdqu32 3(%rsp), %zmm0
vmovdqu32 68(%rsp), %zmm1
vmovdqu32 3(%rsp), %zmm4
vmovdqu32 3(%rsp), %zmm5
vpermq %zmm0, %zmm1, %zmm2
vpermq 3(%rsp), %zmm1, %zmm3
vpermq %ymm0, %ymm1, %ymm4
vpermq 3(%rsp), %ymm1, %ymm5

addq $0x90, %rsp
