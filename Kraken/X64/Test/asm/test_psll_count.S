# Test: psllw/pslld/psllq take their count from the low 64 bits of an xmm register or of 128 bits of memory

subq $0x40, %rsp
movq $0x0123456789abcdef, %rax
movq %rax, 0(%rsp)
movq $0xfedcba9876543210, %rax
movq %rax, 8(%rsp)
movq $0x00000001ffffffff, %rax
movq %rax, 16(%rsp)
movq $0x7fffffff80000000, %rax
movq %rax, 24(%rsp)
movq $5, %rax
movq %rax, 32(%rsp)
movq $-1, %rax
movq %rax, 40(%rsp)
movq $0x100, %rax
movq %rax, 48(%rsp)
movq $0, %rax
movq %rax, 56(%rsp)

movdqa 32(%rsp), %xmm10
movdqa 48(%rsp), %xmm11
vmovdqu 0(%rsp), %ymm0
psllw %xmm10, %xmm0
vmovdqu 0(%rsp), %ymm1
pslld %xmm10, %xmm1
vmovdqu 0(%rsp), %ymm2
psllq %xmm10, %xmm2
vmovdqu 0(%rsp), %ymm3
pslld 32(%rsp), %xmm3
vmovdqu 0(%rsp), %ymm4
pslld %xmm11, %xmm4
vmovdqu 0(%rsp), %ymm5
psllq 48(%rsp), %xmm5

addq $0x40, %rsp
