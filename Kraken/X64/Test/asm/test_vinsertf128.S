# Test: vinsertf128 replaces the 128-bit half picked by bit 0 of the immediate

subq $0x100, %rsp
movq $0x0706050403020100, %rcx
movq %rcx, 0(%rsp)
movq $0x0f0e0d0c0b0a0908, %rcx
movq %rcx, 8(%rsp)
movq $0x1716151413121110, %rcx
movq %rcx, 16(%rsp)
movq $0x1f1e1d1c1b1a1918, %rcx
movq %rcx, 24(%rsp)
movq $0x5756555453525150, %rcx
movq %rcx, 32(%rsp)
movq $0x5f5e5d5c5b5a5958, %rcx
movq %rcx, 40(%rsp)
movq $0x6766656463626160, %rcx
movq %rcx, 48(%rsp)
movq $0x6f6e6d6c6b6a6968, %rcx
movq %rcx, 56(%rsp)

vmovdqu 0(%rsp), %ymm0
vmovdqu 32(%rsp), %ymm1
vinsertf128 $0, %xmm1, %ymm0, %ymm2
vinsertf128 $1, %xmm1, %ymm0, %ymm3
vinsertf128 $1, 47(%rsp), %ymm0, %ymm4
vinsertf128 $2, %xmm1, %ymm0, %ymm5
vinsertf128 $3, %xmm1, %ymm0, %ymm6

addq $0x100, %rsp
