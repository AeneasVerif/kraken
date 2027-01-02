# Test: vzeroall clears xmm0..15 and ymm0..15 while preserving flags

subq $0x40, %rsp
movq $0x1122334455667788, %rax
movq %rax, 0(%rsp)
vmovdqu 0(%rsp), %ymm0
vmovdqu 32(%rsp), %ymm1
vmovdqu 32(%rsp), %ymm2
vmovdqu 32(%rsp), %ymm3
vmovdqu 32(%rsp), %ymm4
vmovdqu 32(%rsp), %ymm5
vmovdqu 32(%rsp), %ymm6
vmovdqu 32(%rsp), %ymm7
vmovdqu 0(%rsp), %ymm8
vmovdqu 32(%rsp), %ymm9
vmovdqu 32(%rsp), %ymm10
vmovdqu 32(%rsp), %ymm11
vmovdqu 32(%rsp), %ymm12
vmovdqu 32(%rsp), %ymm13
vmovdqu 32(%rsp), %ymm14
vmovdqu 32(%rsp), %ymm15
addq $0x40, %rsp
movq $1, %rcx
subq $2, %rcx

vzeroall
