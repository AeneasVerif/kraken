# Test: vpsrlw/vpsrld/vpsrlq shift right under a merging and a zeroing writemask, for each count operand
# Requires: avx512f, avx512bw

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
movq $0, %rcx
movq %rcx, 136(%rsp)
movq $0x9669a5c3, %rax
kmovd %eax, %k1

vmovdqu32 0(%rsp), %zmm0
vmovdqu32 64(%rsp), %zmm15
vmovdqu 128(%rsp), %xmm14
vmovdqu32 %zmm15, %zmm1
vpsrlw $3, %zmm0, %zmm1{%k1}
vpsrlw $3, %ymm0, %ymm2{%k1}{z}
vmovdqu32 %zmm15, %zmm3
vpsrlw %xmm14, %ymm0, %ymm3{%k1}
vpsrlw %xmm14, %xmm0, %xmm4{%k1}{z}
vmovdqu32 %zmm15, %zmm5
vpsrlw 128(%rsp), %xmm0, %xmm5{%k1}
vpsrlw 128(%rsp), %zmm0, %zmm6{%k1}{z}
vpsrlw $3, 64(%rsp), %zmm7{%k1}{z}
vmovdqu32 %zmm15, %zmm8
vpsrld $3, %zmm0, %zmm8{%k1}
vpsrld $3, %ymm0, %ymm9{%k1}{z}
vmovdqu32 %zmm15, %zmm10
vpsrld %xmm14, %ymm0, %ymm10{%k1}
vpsrld %xmm14, %xmm0, %xmm11{%k1}{z}
vmovdqu32 %zmm15, %zmm12
vpsrld 128(%rsp), %xmm0, %xmm12{%k1}
vpsrld 128(%rsp), %zmm0, %zmm13{%k1}{z}
vpsrld $3, 64(%rsp), %zmm16{%k1}{z}
vmovdqu32 %zmm15, %zmm17
vpsrlq $3, %zmm0, %zmm17{%k1}
vpsrlq $3, %ymm0, %ymm18{%k1}{z}
vmovdqu32 %zmm15, %zmm19
vpsrlq %xmm14, %ymm0, %ymm19{%k1}
vpsrlq %xmm14, %xmm0, %xmm20{%k1}{z}
vmovdqu32 %zmm15, %zmm21
vpsrlq 128(%rsp), %xmm0, %xmm21{%k1}
vpsrlq 128(%rsp), %zmm0, %zmm22{%k1}{z}
vpsrlq $3, 64(%rsp), %zmm23{%k1}{z}

addq $0x100, %rsp
