# Test: movss between xmm registers replaces the low 32 bits; a load also clears bits 32 to 127; a
# store writes 32 bits. Bits from 128 up are kept, and a signaling NaN moves unchanged.

# The stack is filled with 0xff, so these loads set every bit of ymm0, ymm1 and ymm3.
subq $0x40, %rsp
vmovdqu (%rsp), %ymm0
vmovdqu (%rsp), %ymm1
vmovdqu (%rsp), %ymm3
movq $0x1122334455667788, %rax
movq %rax, 0(%rsp)
movq %rax, 8(%rsp)
movl $0x7f800001, 40(%rsp)
movdqu (%rsp), %xmm2

movss %xmm2, %xmm0
movss 4(%rsp), %xmm1
movss 40(%rsp), %xmm3
movss %xmm2, 32(%rsp)
movq 32(%rsp), %rbx

addq $0x40, %rsp
