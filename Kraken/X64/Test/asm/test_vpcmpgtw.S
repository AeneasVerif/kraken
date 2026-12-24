# Test: AVX/AVX2 vpcmpgtw compares signed 16-bit lanes at 128-bit and 256-bit widths (reg and unaligned mem)

subq $0x60, %rsp
movq $0x7fff80000000ffff, %rax
movq $0x7fff8000fffe0001, %rbx
movq %rax, 0(%rsp)
movq %rbx, 8(%rsp)
movq %rbx, 16(%rsp)
movq %rax, 24(%rsp)
vmovdqu (%rsp), %ymm2
vmovdqu (%rsp), %ymm3
vmovdqu (%rsp), %ymm4
vmovdqu (%rsp), %ymm5

movq $0x80007fffffff0000, %rcx
movq $0x7fff8000ffff0000, %rdx
movq %rcx, 35(%rsp)
movq %rdx, 43(%rsp)
movq %rdx, 51(%rsp)
movq %rcx, 59(%rsp)

vmovdqu 0(%rsp), %ymm0
vmovdqu 35(%rsp), %ymm1
vpcmpgtw %ymm1, %ymm0, %ymm2
vpcmpgtw 35(%rsp), %ymm0, %ymm3
vpcmpgtw %xmm1, %xmm0, %xmm4
vpcmpgtw 35(%rsp), %xmm0, %xmm5

addq $0x60, %rsp
