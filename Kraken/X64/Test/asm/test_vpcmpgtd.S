# Test: AVX/AVX2 vpcmpgtd compares signed 32-bit lanes at 128-bit and 256-bit widths (reg and unaligned mem)

subq $0x60, %rsp
movq $0x7fffffff80000000, %rax
movq $0x00000000ffffffff, %rbx
movq %rax, 0(%rsp)
movq %rbx, 8(%rsp)
movq %rbx, 16(%rsp)
movq %rax, 24(%rsp)
vmovdqu (%rsp), %ymm2
vmovdqu (%rsp), %ymm3
vmovdqu (%rsp), %ymm4
vmovdqu (%rsp), %ymm5
vmovdqu (%rsp), %ymm6

movq $0x800000007fffffff, %rcx
movq $0xffffffffffffffff, %rdx
movq %rcx, 35(%rsp)
movq %rdx, 43(%rsp)
movq %rdx, 51(%rsp)
movq %rcx, 59(%rsp)

vmovdqu 0(%rsp), %ymm0
vmovdqu 35(%rsp), %ymm1
vpcmpgtd %ymm1, %ymm0, %ymm2
vpcmpgtd 35(%rsp), %ymm0, %ymm3
vpcmpgtd %xmm1, %xmm0, %xmm4
vpcmpgtd 35(%rsp), %xmm0, %xmm5
vpcmpgtd %ymm0, %ymm1, %ymm6

addq $0x60, %rsp
