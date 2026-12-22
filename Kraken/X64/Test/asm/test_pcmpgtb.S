# Test: legacy SSE pcmpgtb compares signed 8-bit lanes (reg and aligned m128) and preserves upper ymm bits

subq $0x40, %rsp
vmovdqu (%rsp), %ymm0
vmovdqu (%rsp), %ymm1
vmovdqu (%rsp), %ymm2

movq $0x7f8000ff01fe7f80, %rax
movq $0x00ff0505817e42c0, %rbx
movq %rax, 0(%rsp)
movq %rbx, 8(%rsp)
movq $0x807fff0000ff7f80, %rcx
movq $0x00ff0406807f42bf, %rdx
movq %rcx, 16(%rsp)
movq %rdx, 24(%rsp)

movdqa 0(%rsp), %xmm0
movdqa 16(%rsp), %xmm1
movdqa %xmm0, %xmm2

pcmpgtb %xmm1, %xmm0
pcmpgtb 16(%rsp), %xmm2

addq $0x40, %rsp
