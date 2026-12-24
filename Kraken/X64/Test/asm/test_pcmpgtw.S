# Test: legacy SSE pcmpgtw compares signed 16-bit lanes (reg and aligned m128) and preserves upper ymm bits

subq $0x40, %rsp
vmovdqu (%rsp), %ymm0
vmovdqu (%rsp), %ymm1
vmovdqu (%rsp), %ymm2

movq $0x7fff80000000ffff, %rax
movq $0x7fff8000fffe0001, %rbx
movq %rax, 0(%rsp)
movq %rbx, 8(%rsp)
movq $0x80007fffffff0000, %rcx
movq $0x7fff8000ffff0000, %rdx
movq %rcx, 16(%rsp)
movq %rdx, 24(%rsp)

movdqa 0(%rsp), %xmm0
movdqa 16(%rsp), %xmm1
movdqa %xmm0, %xmm2

pcmpgtw %xmm1, %xmm0
pcmpgtw 16(%rsp), %xmm2

addq $0x40, %rsp
