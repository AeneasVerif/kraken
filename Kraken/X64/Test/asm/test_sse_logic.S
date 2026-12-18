# Test: legacy SSE pxor, pand, pandn, por, pcmpeqd (reg and aligned m128) preserve upper ymm bits

subq $0x40, %rsp
vmovdqu (%rsp), %ymm0
vmovdqu (%rsp), %ymm1
vmovdqu (%rsp), %ymm2
vmovdqu (%rsp), %ymm3
vmovdqu (%rsp), %ymm4
vmovdqu (%rsp), %ymm5

movq $0x0123456789abcdef, %rax
movq $0x00ff00ff0f0f0f0f, %rbx
movq %rax, 0(%rsp)
movq %rbx, 8(%rsp)
movq $0x0123456700000000, %rcx
movq $0xff00ff000f0f0f0f, %rdx
movq %rcx, 16(%rsp)
movq %rdx, 24(%rsp)

movdqa 0(%rsp), %xmm0
movdqa 16(%rsp), %xmm1
movdqa %xmm0, %xmm2
movdqa %xmm0, %xmm3
movdqa %xmm0, %xmm4
movdqa %xmm0, %xmm5

pxor %xmm1, %xmm0
pand 16(%rsp), %xmm2
pandn %xmm1, %xmm3
por 16(%rsp), %xmm4
pcmpeqd %xmm1, %xmm5

addq $0x40, %rsp
