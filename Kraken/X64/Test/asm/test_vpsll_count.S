# Test: vpsllw/vpslld/vpsllq take their count from the low 64 bits of an xmm register or of 128 bits of memory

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
movq $5, %rcx
movq %rcx, 128(%rsp)
movq $-1, %rcx
movq %rcx, 136(%rsp)
movq $0x100, %rcx
movq %rcx, 144(%rsp)
movq $0, %rcx
movq %rcx, 152(%rsp)
movq $16, %rcx
movq %rcx, 160(%rsp)
movq $0, %rcx
movq %rcx, 168(%rsp)
movq $0x0000000100000003, %rcx
movq %rcx, 176(%rsp)
movq $0, %rcx
movq %rcx, 184(%rsp)

vmovdqu 0(%rsp), %ymm0
vmovdqu 64(%rsp), %ymm15
vmovdqu 128(%rsp), %xmm10
vmovdqu 144(%rsp), %xmm11
vmovdqu 160(%rsp), %xmm12
vpsllw %xmm10, %ymm0, %ymm1
vpslld %xmm10, %ymm0, %ymm2
vpsllq %xmm10, %ymm0, %ymm3
vpslld 128(%rsp), %ymm0, %ymm4
vmovdqu %ymm15, %ymm5
vpslld %xmm11, %ymm0, %ymm5
vmovdqu %ymm15, %ymm6
vpsllw %xmm12, %ymm0, %ymm6
vpslld %xmm12, %ymm0, %ymm7
vmovdqu %ymm15, %ymm8
vpsllq 176(%rsp), %ymm0, %ymm8
vmovdqu %ymm15, %ymm9
vpsllq %xmm12, %xmm0, %xmm9

addq $0x100, %rsp
