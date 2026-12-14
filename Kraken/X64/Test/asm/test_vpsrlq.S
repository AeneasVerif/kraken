# Test: vpsrlq shifts each qword right by an immediate, and a count above 63 gives zero

subq $0x100, %rsp
movq $0x0123456789abcdef, %rax
movq $0xfedcba9876543210, %rbx
movq %rax, 0(%rsp)
movq %rbx, 8(%rsp)
movq $0x00000001ffffffff, %rcx
movq %rcx, 16(%rsp)
movq $0x7fffffff80000000, %rcx
movq %rcx, 24(%rsp)
movq %rbx, 32(%rsp)
movq %rax, 40(%rsp)
movq $0x8000000080000000, %rcx
movq %rcx, 48(%rsp)
movq $0x0000000100000003, %rcx
movq %rcx, 56(%rsp)
movq $0xf0f0f0f0f0f0f0f0, %rcx
movq %rcx, 64(%rsp)
movq %rcx, 72(%rsp)
movq %rax, 80(%rsp)
movq %rbx, 88(%rsp)
movq $0x5555555555555555, %rcx
movq %rcx, 96(%rsp)
movq %rax, 104(%rsp)
movq %rbx, 112(%rsp)
movq $0xffffffff00000000, %rcx
movq %rcx, 120(%rsp)

vmovdqu 0(%rsp), %ymm0
vmovdqu 64(%rsp), %ymm15
vpsrlq $3, %ymm0, %ymm1
vpsrlq $63, %ymm0, %ymm2
vmovdqu %ymm15, %ymm3
vpsrlq $64, %ymm0, %ymm3
vmovdqu %ymm15, %ymm4
vpsrlq $200, %ymm0, %ymm4
vpsrlq $0, %ymm0, %ymm5
vmovdqu %ymm15, %ymm6
vpsrlq $7, %xmm0, %xmm6

addq $0x100, %rsp
