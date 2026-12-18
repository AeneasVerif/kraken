# Test: vpxor, vpand, vpcmpeqd at 128-bit and 256-bit widths (reg and unaligned mem)

subq $0x60, %rsp
movq $0x0123456789abcdef, %rax
movq $0x00ff00ff0f0f0f0f, %rbx
movq %rax, 0(%rsp)
movq %rbx, 8(%rsp)
movq %rbx, 16(%rsp)
movq %rax, 24(%rsp)
vmovdqu (%rsp), %ymm4
vmovdqu (%rsp), %ymm5
vmovdqu (%rsp), %ymm6
vmovdqu (%rsp), %ymm7
movq $0x0123456700000000, %rcx
movq $0xff00ff000f0f0f0f, %rdx
movq %rcx, 35(%rsp)
movq %rdx, 43(%rsp)
movq %rdx, 51(%rsp)
movq %rcx, 59(%rsp)

vmovdqu 0(%rsp), %ymm0
vmovdqu 35(%rsp), %ymm1
vpxor %ymm1, %ymm0, %ymm2
vpand 35(%rsp), %ymm0, %ymm3
vpcmpeqd %ymm1, %ymm0, %ymm4
vpxor %xmm1, %xmm0, %xmm5
vpand 35(%rsp), %xmm0, %xmm6
vpcmpeqd %xmm1, %xmm0, %xmm7

addq $0x60, %rsp
