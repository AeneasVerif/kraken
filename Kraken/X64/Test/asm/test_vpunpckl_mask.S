# Test: vpunpcklbw/wd/dq/qdq under merging and zeroing writemasks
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
movq $0x0ff0c33c9669a5c3, %rax
kmovq %rax, %k1
xorl %eax, %eax
kmovw %eax, %k2

vmovdqu32 0(%rsp), %zmm0
vmovdqu32 64(%rsp), %zmm14
vmovdqu32 32(%rsp), %zmm15
vmovdqu32 %zmm15, %zmm1
vpunpcklbw %zmm14, %zmm0, %zmm1{%k1}
vpunpcklbw 64(%rsp), %ymm0, %ymm2{%k1}{z}
vmovdqu32 %zmm15, %zmm3
vpunpcklbw %xmm14, %xmm0, %xmm3{%k1}
vmovdqu32 %zmm15, %zmm4
vpunpcklwd %zmm14, %zmm0, %zmm4{%k1}
vpunpcklwd 64(%rsp), %ymm0, %ymm5{%k1}{z}
vmovdqu32 %zmm15, %zmm6
vpunpcklwd %xmm14, %xmm0, %xmm6{%k1}
vmovdqu32 %zmm15, %zmm7
vpunpckldq %zmm14, %zmm0, %zmm7{%k1}
vpunpckldq 64(%rsp), %ymm0, %ymm8{%k1}{z}
vmovdqu32 %zmm15, %zmm9
vpunpckldq %xmm14, %xmm0, %xmm9{%k1}
vmovdqu32 %zmm15, %zmm10
vpunpcklqdq %zmm14, %zmm0, %zmm10{%k1}
vpunpcklqdq 64(%rsp), %ymm0, %ymm11{%k1}{z}
vmovdqu32 %zmm15, %zmm12
vpunpcklqdq %xmm14, %xmm0, %xmm12{%k2}

addq $0x100, %rsp
