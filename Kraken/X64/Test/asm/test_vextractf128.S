# Test: vextractf128 extracts the 128-bit half picked by bit 0, zeroing upper register bits or storing unaligned

subq $0x100, %rsp
movq $0x0706050403020100, %rcx
movq %rcx, 0(%rsp)
movq $0x0f0e0d0c0b0a0908, %rcx
movq %rcx, 8(%rsp)
movq $0x1716151413121110, %rcx
movq %rcx, 16(%rsp)
movq $0x1f1e1d1c1b1a1918, %rcx
movq %rcx, 24(%rsp)
movq $0xffffffffffffffff, %rcx
movq %rcx, 32(%rsp)
movq %rcx, 40(%rsp)
movq %rcx, 48(%rsp)
movq %rcx, 56(%rsp)

vmovdqu 0(%rsp), %ymm0
vmovdqu 32(%rsp), %ymm2
vmovdqu 32(%rsp), %ymm3
vmovdqu 32(%rsp), %ymm4
vextractf128 $0, %ymm0, %xmm2
vextractf128 $1, %ymm0, %xmm3
vextractf128 $3, %ymm0, %xmm4

# Unaligned memory store destination, read back into registers to compare
vextractf128 $0, %ymm0, 65(%rsp)
vextractf128 $1, %ymm0, 81(%rsp)
vmovdqu 65(%rsp), %ymm5

addq $0x100, %rsp
