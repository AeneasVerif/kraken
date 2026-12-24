# Test: legacy SSE pcmpgtd compares signed 32-bit lanes (reg and aligned m128) and preserves upper ymm bits

subq $0x40, %rsp
vmovdqu (%rsp), %ymm0
vmovdqu (%rsp), %ymm1
vmovdqu (%rsp), %ymm2
vmovdqu (%rsp), %ymm3

movq $0x7fffffff80000000, %rax
movq $0x00000000ffffffff, %rbx
movq %rax, 0(%rsp)
movq %rbx, 8(%rsp)
movq $0x800000007fffffff, %rcx
movq $0xffffffffffffffff, %rdx
movq %rcx, 16(%rsp)
movq %rdx, 24(%rsp)

movdqa 0(%rsp), %xmm0
movdqa 16(%rsp), %xmm1
movdqa %xmm0, %xmm2
movdqa %xmm1, %xmm3

pcmpgtd %xmm1, %xmm0
pcmpgtd 16(%rsp), %xmm2
pcmpgtd 0(%rsp), %xmm3

addq $0x40, %rsp
