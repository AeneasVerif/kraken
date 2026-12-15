# Test: psrlw shifts each word right by an immediate, a count above 15 gives zero, and the bits above 128 are unchanged

subq $0x40, %rsp
movq $0x0123456789abcdef, %rax
movq %rax, 0(%rsp)
movq $0xfedcba9876543210, %rax
movq %rax, 8(%rsp)
movq $0x00000001ffffffff, %rax
movq %rax, 16(%rsp)
movq $0x7fffffff80000000, %rax
movq %rax, 24(%rsp)

vmovdqu 0(%rsp), %ymm0
psrlw $3, %xmm0
vmovdqu 0(%rsp), %ymm1
psrlw $15, %xmm1
vmovdqu 0(%rsp), %ymm2
psrlw $16, %xmm2
vmovdqu 0(%rsp), %ymm3
psrlw $200, %xmm3
vmovdqu 0(%rsp), %ymm4
psrlw $0, %xmm4

addq $0x40, %rsp
