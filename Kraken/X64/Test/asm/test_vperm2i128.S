# Test: vperm2i128 picks each half of its result from the four halves of its sources, or zeroes it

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
vperm2i128 $0x20, %ymm1, %ymm0, %ymm2
vperm2i128 $0x31, %ymm1, %ymm0, %ymm3
vperm2i128 $0x13, %ymm1, %ymm0, %ymm4
vperm2i128 $0x02, %ymm1, %ymm0, %ymm5
vperm2i128 $0x38, %ymm1, %ymm0, %ymm6
vperm2i128 $0x81, %ymm1, %ymm0, %ymm7
vperm2i128 $0x64, %ymm1, %ymm0, %ymm8
vperm2i128 $0x12, 32(%rsp), %ymm0, %ymm9
vmovdqu %ymm0, %ymm10
vperm2i128 $0x01, %ymm10, %ymm10, %ymm10

addq $0x40, %rsp
