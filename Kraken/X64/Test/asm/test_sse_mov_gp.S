# Test: legacy SSE movd/movq zero-extend into xmm and preserve upper ymm bits

subq $0x40, %rsp
vmovdqu (%rsp), %ymm0
vmovdqu (%rsp), %ymm1
vmovdqu (%rsp), %ymm2
vmovdqu (%rsp), %ymm3
movq $0x1122334455667788, %rax
movq $0xdeadbeefcafebabe, %rbx
movl $0x0badf00d, 8(%rsp)
movq %rbx, 16(%rsp)

movd %eax, %xmm0
movd 8(%rsp), %xmm1
movq %rax, %xmm2
movq 16(%rsp), %xmm3
movd %xmm0, %r8d
movd %xmm1, 24(%rsp)
movq %xmm2, %r9
movq %xmm3, 32(%rsp)
movq 24(%rsp), %r10
movq 32(%rsp), %r11

addq $0x40, %rsp
