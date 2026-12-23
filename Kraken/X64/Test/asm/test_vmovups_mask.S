# Test: vmovups loads, moves and stores under a merging and a zeroing writemask
# Requires: avx512f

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
movq $0xa5c3, %rax
kmovw %eax, %k1

vmovdqu32 0(%rsp), %zmm0
vmovdqu32 64(%rsp), %zmm25
vmovdqu32 %zmm25, %zmm1
vmovups 0(%rsp), %zmm1{%k1}
vmovups 0(%rsp), %ymm2{%k1}{z}
vmovdqu32 %zmm25, %zmm3
vmovups %xmm0, %xmm3{%k1}
vmovups %zmm0, %zmm4{%k1}{z}
vmovdqu32 %zmm25, 128(%rsp)
vmovups %zmm0, 128(%rsp){%k1}
vmovdqu32 128(%rsp), %zmm5

# All-zero writemask on xmm still zeroes bits 128..511; alternating 0b0101 mask for merge/zero
movl $0, %eax
kmovw %eax, %k2
vmovdqu32 %zmm25, %zmm6
vmovups %xmm0, %xmm6{%k2}
vmovdqu32 %zmm25, %zmm7
vmovups %xmm0, %xmm7{%k2}{z}
movl $0x5, %eax
kmovw %eax, %k3
vmovdqu32 %zmm25, %zmm8
vmovups %xmm0, %xmm8{%k3}
vmovdqu32 %zmm25, %zmm9
vmovups %xmm0, %xmm9{%k3}{z}

addq $0x100, %rsp
