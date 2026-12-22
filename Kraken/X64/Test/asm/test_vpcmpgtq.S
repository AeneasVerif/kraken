# Test: AVX/AVX2 vpcmpgtq compares signed 64-bit lanes at 128-bit and 256-bit widths (reg and unaligned mem)

subq $0x60, %rsp
movq $0x7fffffffffffffff, %rax
movq $0x8000000000000000, %rbx
movq $0x0000000000000000, %rcx
movq $0xffffffffffffffff, %rdx
movq %rax, 0(%rsp)
movq %rbx, 8(%rsp)
movq %rcx, 16(%rsp)
movq %rdx, 24(%rsp)
vmovdqu (%rsp), %ymm2
vmovdqu (%rsp), %ymm3
vmovdqu (%rsp), %ymm4
vmovdqu (%rsp), %ymm5
vmovdqu (%rsp), %ymm6

movq %rbx, 35(%rsp)
movq %rax, 43(%rsp)
movq %rdx, 51(%rsp)
movq %rdx, 59(%rsp)

vmovdqu 0(%rsp), %ymm0
vmovdqu 35(%rsp), %ymm1
vpcmpgtq %ymm1, %ymm0, %ymm2
vpcmpgtq 35(%rsp), %ymm0, %ymm3
vpcmpgtq %xmm1, %xmm0, %xmm4
vpcmpgtq 35(%rsp), %xmm0, %xmm5
vpcmpgtq %ymm0, %ymm1, %ymm6

addq $0x60, %rsp
