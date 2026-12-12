# Test: movsd between xmm registers replaces the low 64 bits; a load also clears bits 64 to 127; a
# store writes 64 bits. Bits from 128 up are kept, and a signaling NaN moves unchanged.

# The stack is filled with 0xff, so these loads set every bit of ymm0, ymm1 and ymm3.
subq $0x40, %rsp
vmovdqu (%rsp), %ymm0
vmovdqu (%rsp), %ymm1
vmovdqu (%rsp), %ymm3
movq $0x1122334455667788, %rax
movq %rax, 0(%rsp)
movq $0x99aabbccddeeff00, %rax
movq %rax, 8(%rsp)
movq $0x7ff0000000000001, %rax
movq %rax, 40(%rsp)
movdqu (%rsp), %xmm2

movsd %xmm2, %xmm0
movsd 8(%rsp), %xmm1
movsd 40(%rsp), %xmm3
movsd %xmm2, 20(%rsp)
movq 20(%rsp), %rbx
movq 28(%rsp), %rcx

addq $0x40, %rsp
