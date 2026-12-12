# Test: movapd loads, stores and copies 16 aligned bytes, keeping bits 128 and up of an xmm
# destination

# The stack is filled with 0xff, so these loads set every bit of ymm1 and ymm2.
subq $0x40, %rsp
vmovdqu (%rsp), %ymm1
vmovdqu (%rsp), %ymm2
movq $0x1122334455667788, %rax
movq %rax, 0(%rsp)
movq $0x99aabbccddeeff00, %rax
movq %rax, 8(%rsp)

movapd (%rsp), %xmm1
movapd %xmm1, %xmm2
movapd %xmm1, 16(%rsp)
movq 16(%rsp), %rbx
movq 24(%rsp), %rcx

addq $0x40, %rsp
