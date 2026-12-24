# Test: legacy SSE4.2 pcmpgtq compares signed 64-bit lanes (reg and aligned m128) and preserves upper ymm bits

subq $0x40, %rsp
vmovdqu (%rsp), %ymm0
vmovdqu (%rsp), %ymm1
vmovdqu (%rsp), %ymm2
vmovdqu (%rsp), %ymm3
vmovdqu (%rsp), %ymm4

movq $0x7fffffffffffffff, %rax
movq $0x8000000000000000, %rbx
movq $0x0000000000000000, %rcx
movq $0xffffffffffffffff, %rdx
movq %rax, 0(%rsp)
movq %rbx, 8(%rsp)
movq %rbx, 16(%rsp)
movq %rax, 24(%rsp)
movq %rcx, 32(%rsp)
movq %rdx, 40(%rsp)
movq %rdx, 48(%rsp)
movq %rdx, 56(%rsp)

movdqa 0(%rsp), %xmm0
movdqa 16(%rsp), %xmm1
movdqa %xmm0, %xmm2
movdqa 32(%rsp), %xmm3
movdqa 48(%rsp), %xmm4

pcmpgtq %xmm1, %xmm0
pcmpgtq 16(%rsp), %xmm2
pcmpgtq 48(%rsp), %xmm3
pcmpgtq 32(%rsp), %xmm4

addq $0x40, %rsp
