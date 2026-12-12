# Test: vpunpckhdq interleaves the two high doublewords of each 16-byte block of its sources, zeroing the bits above

subq $0x60, %rsp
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
movq $0xc7c6c5c4c3c2c1c0, %rax
movq %rax, 64(%rsp)
movq $0xcfcecdcccbcac9c8, %rax
movq %rax, 72(%rsp)
movq $0xd7d6d5d4d3d2d1d0, %rax
movq %rax, 80(%rsp)
movq $0xdfdedddcdbdad9d8, %rax
movq %rax, 88(%rsp)

vmovdqu 0(%rsp), %ymm0
vmovdqu 32(%rsp), %ymm1
vmovdqu 64(%rsp), %ymm15
vpunpckhdq %ymm1, %ymm0, %ymm2
vpunpckhdq 32(%rsp), %ymm0, %ymm3
vmovdqu %ymm15, %ymm4
vpunpckhdq %xmm1, %xmm0, %xmm4
vmovdqu %ymm15, %ymm5
vpunpckhdq 40(%rsp), %xmm0, %xmm5
vmovdqu %ymm0, %ymm6
vpunpckhdq %ymm6, %ymm6, %ymm6

addq $0x60, %rsp
