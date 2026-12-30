# Test: AVX/AVX2 vpcmpeqq compares 64-bit lanes at 128-bit and 256-bit widths (reg and unaligned mem)

subq $0x60, %rsp
movq $0x0123456789abcdef, %rax
movq $0x00ff00ff0f0f0f0f, %rbx
movq %rax, 0(%rsp)
movq %rbx, 8(%rsp)
movq %rbx, 16(%rsp)
movq %rax, 24(%rsp)
vmovdqu (%rsp), %ymm2
vmovdqu (%rsp), %ymm3
vmovdqu (%rsp), %ymm4
vmovdqu (%rsp), %ymm5

movq $0x0123456789abcdef, %rcx
movq $0x00ff00ff00000000, %rdx
movq %rcx, 35(%rsp)
movq %rdx, 43(%rsp)
movq %rdx, 51(%rsp)
movq %rcx, 59(%rsp)

vmovdqu 0(%rsp), %ymm0
vmovdqu 35(%rsp), %ymm1
vpcmpeqq %ymm1, %ymm0, %ymm2
vpcmpeqq 35(%rsp), %ymm0, %ymm3
vpcmpeqq %xmm1, %xmm0, %xmm4
vpcmpeqq 35(%rsp), %xmm0, %xmm5

addq $0x60, %rsp
