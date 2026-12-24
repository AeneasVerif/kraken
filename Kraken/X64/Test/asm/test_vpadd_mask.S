# Test: vpaddb/vpaddw/vpaddd/vpaddq add under a merging and a zeroing writemask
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

vmovdqu32 0(%rsp), %zmm0
vmovdqu32 64(%rsp), %zmm14
vmovdqu32 32(%rsp), %zmm15
vmovdqu32 %zmm15, %zmm1
vpaddb %zmm14, %zmm0, %zmm1{%k1}
vpaddb 64(%rsp), %ymm0, %ymm2{%k1}{z}
vmovdqu32 %zmm15, %zmm3
vpaddb %xmm14, %xmm0, %xmm3{%k1}
vpaddb %zmm14, %zmm0, %zmm4{%k1}{z}
vmovdqu32 %zmm15, %zmm5
vpaddw %zmm14, %zmm0, %zmm5{%k1}
vpaddw 64(%rsp), %ymm0, %ymm6{%k1}{z}
vmovdqu32 %zmm15, %zmm7
vpaddw %xmm14, %xmm0, %xmm7{%k1}
vpaddw %zmm14, %zmm0, %zmm8{%k1}{z}
vmovdqu32 %zmm15, %zmm9
vpaddd %zmm14, %zmm0, %zmm9{%k1}
vpaddd 64(%rsp), %ymm0, %ymm10{%k1}{z}
vmovdqu32 %zmm15, %zmm11
vpaddd %xmm14, %xmm0, %xmm11{%k1}
vpaddd %zmm14, %zmm0, %zmm12{%k1}{z}
vmovdqu32 %zmm15, %zmm13
vpaddq %zmm14, %zmm0, %zmm13{%k1}
vpaddq 64(%rsp), %ymm0, %ymm16{%k1}{z}
vmovdqu32 %zmm15, %zmm17
vpaddq %xmm14, %xmm0, %xmm17{%k1}
vpaddq %zmm14, %zmm0, %zmm18{%k1}{z}

addq $0x100, %rsp
