# Test: punpckhdq interleaves the two high doublewords of its destination and source, leaving the bits above unchanged

# The stack should be dqword-aligned (so all m128 ops are OK)
subq $0x40, %rsp
movq $0x1716151413121110, %rax
movq %rax, 0(%rsp)
movq $0x1f1e1d1c1b1a1918, %rax
movq %rax, 8(%rsp)
movq $0x2726252423222120, %rax
movq %rax, 16(%rsp)
movq $0x2f2e2d2c2b2a2928, %rax
movq %rax, 24(%rsp)
movq $0x8786858483828180, %rax
movq %rax, 32(%rsp)
movq $0x8f8e8d8c8b8a8988, %rax
movq %rax, 40(%rsp)
movq $0x9796959493929190, %rax
movq %rax, 48(%rsp)
movq $0x9f9e9d9c9b9a9998, %rax
movq %rax, 56(%rsp)

vmovdqu 0(%rsp), %ymm0
vmovdqu 32(%rsp), %ymm1
punpckhdq %xmm1, %xmm0
vmovdqu 0(%rsp), %ymm2
punpckhdq 32(%rsp), %xmm2
vmovdqu 0(%rsp), %ymm3
punpckhdq %xmm3, %xmm3

addq $0x40, %rsp
