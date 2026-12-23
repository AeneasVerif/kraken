# Test: vgf2p8mulb multiplies each byte of the first source by the same byte of the second in GF(2^8)
# Requires: gfni

subq $0x40, %rsp
movq $0x80ff01005783c3d8, %rax
movq %rax, 0(%rsp)
movq $0x0123456789abcdef, %rax
movq %rax, 8(%rsp)
movq $0x8040201008040201, %rax
movq %rax, 16(%rsp)
movq $0xffffffffffffffff, %rax
movq %rax, 24(%rsp)
movq $0x02ff80ff8357021b, %rax
movq %rax, 32(%rsp)
movq $0xfedcba9876543210, %rax
movq %rax, 40(%rsp)
movq $0x1b1b1b1b1b1b1b1b, %rax
movq %rax, 48(%rsp)
movq $0xc3d8eef59982b4af, %rax
movq %rax, 56(%rsp)

vmovdqu 0(%rsp), %ymm0
vmovdqu 32(%rsp), %ymm1
vgf2p8mulb %xmm1, %xmm0, %xmm2
vgf2p8mulb %ymm1, %ymm0, %ymm3
vgf2p8mulb 32(%rsp), %ymm0, %ymm4
# The 128-bit form clears the destination above bit 127.
vmovdqu %ymm1, %ymm5
vgf2p8mulb %xmm0, %xmm0, %xmm5

addq $0x40, %rsp
