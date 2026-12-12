# Test: pandn computes (NOT dst) AND src on 128 bits, leaving the bits above unchanged

subq $0x40, %rsp
movq $0x0123456789abcdef, %rax
movq %rax, 0(%rsp)
movq $0xfedcba9876543210, %rax
movq %rax, 8(%rsp)
movq $0x00000001ffffffff, %rax
movq %rax, 16(%rsp)
movq $0x7fffffff80000000, %rax
movq %rax, 24(%rsp)
movq $0xf0f0f0f0f0f0f0f0, %rax
movq %rax, 32(%rsp)
movq $0x0000ffff0000ffff, %rax
movq %rax, 40(%rsp)
movq $0x5555555555555555, %rax
movq %rax, 48(%rsp)
movq $0xffffffff00000000, %rax
movq %rax, 56(%rsp)

vmovdqu 0(%rsp), %ymm0
vmovdqu 32(%rsp), %ymm1
pandn %xmm1, %xmm0
vmovdqu 0(%rsp), %ymm2
pandn 32(%rsp), %xmm2

addq $0x40, %rsp
