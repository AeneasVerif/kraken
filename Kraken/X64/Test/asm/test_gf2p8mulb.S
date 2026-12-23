# Test: gf2p8mulb multiplies each byte of the destination by the same byte of the source in GF(2^8),
# leaving the bits above unchanged
# Requires: gfni

# The stack should be dqword-aligned (so all m128 ops are OK)
subq $0x40, %rsp
movq $0x80ff01005783c3d8, %rax
movq %rax, 0(%rsp)
movq $0x0123456789abcdef, %rax
movq %rax, 8(%rsp)
movq $0x1111111111111111, %rax
movq %rax, 16(%rsp)
movq $0x2222222222222222, %rax
movq %rax, 24(%rsp)
movq $0x02ff80ff8357021b, %rax
movq %rax, 32(%rsp)
movq $0xfedcba9876543210, %rax
movq %rax, 40(%rsp)
movq $0x3333333333333333, %rax
movq %rax, 48(%rsp)
movq $0x4444444444444444, %rax
movq %rax, 56(%rsp)

vmovdqu 32(%rsp), %ymm0
vmovdqu 0(%rsp), %ymm1

vmovdqu %ymm0, %ymm2
gf2p8mulb %xmm1, %xmm2
vmovdqu %ymm0, %ymm3
gf2p8mulb 0(%rsp), %xmm3
# The destination is also the source.
vmovdqu %ymm1, %ymm4
gf2p8mulb %xmm4, %xmm4

addq $0x40, %rsp
