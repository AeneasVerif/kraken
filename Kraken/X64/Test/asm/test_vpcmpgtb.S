# Test: AVX/AVX2 vpcmpgtb compares signed 8-bit lanes at 128-bit and 256-bit widths (reg and unaligned mem)

subq $0x60, %rsp
movq $0x7f8000ff01fe7f80, %rax
movq $0x00ff0505817e42c0, %rbx
movq %rax, 0(%rsp)
movq %rbx, 8(%rsp)
movq %rbx, 16(%rsp)
movq %rax, 24(%rsp)
vmovdqu (%rsp), %ymm2
vmovdqu (%rsp), %ymm3
vmovdqu (%rsp), %ymm4
vmovdqu (%rsp), %ymm5

movq $0x807fff0000ff7f80, %rcx
movq $0x00ff0406807f42bf, %rdx
movq %rcx, 35(%rsp)
movq %rdx, 43(%rsp)
movq %rdx, 51(%rsp)
movq %rcx, 59(%rsp)

vmovdqu 0(%rsp), %ymm0
vmovdqu 35(%rsp), %ymm1
vpcmpgtb %ymm1, %ymm0, %ymm2
vpcmpgtb 35(%rsp), %ymm0, %ymm3
vpcmpgtb %xmm1, %xmm0, %xmm4
vpcmpgtb 35(%rsp), %xmm0, %xmm5

addq $0x60, %rsp
