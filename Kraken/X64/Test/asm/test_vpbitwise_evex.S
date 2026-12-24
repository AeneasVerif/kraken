# Test: EVEX vpandd/q, vpandnd/q, vpord/q, vpxord/q, and vpternlogq with masking and broadcast
# Requires: avx512f

subq $0x100, %rsp
movq $0x0123456789abcdef, %rax
movq $0xfedcba9876543210, %rbx
movq %rax, 0(%rsp)
movq %rbx, 8(%rsp)
movq $0x0f0f0f0ff0f0f0f0, %rcx
movq %rcx, 16(%rsp)
movq $0x5555aaaa3333cccc, %rcx
movq %rcx, 24(%rsp)
movq %rbx, 32(%rsp)
movq %rax, 40(%rsp)
movq $0xdeadbeefcafebabe, %rcx
movq %rcx, 48(%rsp)
movq $0x1122334455667788, %rcx
movq %rcx, 56(%rsp)
movq $0xa5a5a5a55a5a5a5a, %rcx
movq %rcx, 64(%rsp)
movq $0x00ff00ffff00ff00, %rcx
movq %rcx, 72(%rsp)
movq $0x123456789abcdef0, %rcx
movq %rcx, 80(%rsp)
movq $0x0fedcba987654321, %rcx
movq %rcx, 88(%rsp)
movq $0x800000017ffffffe, %rcx
movq %rcx, 96(%rsp)
movq $0x0000ffff0000ffff, %rcx
movq %rcx, 104(%rsp)
movq $0x13579bdf2468ace0, %rcx
movq %rcx, 112(%rsp)
movq $0xfdb97531eca86420, %rcx
movq %rcx, 120(%rsp)
movl $0x0000a55a, %eax
kmovw %eax, %k1
movl $0x00003c69, %eax
kmovw %eax, %k2

vmovdqu32 0(%rsp), %zmm0
vmovdqu32 64(%rsp), %zmm1
vmovdqu32 32(%rsp), %zmm15

# vpandd / vpandq (unmasked, merge, zero, broadcast)
vmovdqu32 %zmm15, %zmm2
vpandd %zmm1, %zmm0, %zmm2{%k1}
vpandd 64(%rsp){1to16}, %zmm0, %zmm3{%k2}{z}
vmovdqu32 %zmm15, %zmm4
vpandq %zmm1, %zmm0, %zmm4{%k1}
vpandq 72(%rsp){1to8}, %zmm0, %zmm5{%k2}{z}
vpandd 68(%rsp){1to8}, %ymm0, %ymm6
vpandq 64(%rsp){1to2}, %xmm0, %xmm7{%k1}

# vpandnd / vpandnq
vmovdqu32 %zmm15, %zmm8
vpandnd %zmm1, %zmm0, %zmm8{%k1}
vpandnd 64(%rsp){1to16}, %zmm0, %zmm9{%k2}{z}
vmovdqu32 %zmm15, %zmm10
vpandnq %zmm1, %zmm0, %zmm10{%k1}
vpandnq 72(%rsp){1to4}, %ymm0, %ymm11{%k2}{z}

# vpord / vporq
vmovdqu32 %zmm15, %zmm12
vpord %zmm1, %zmm0, %zmm12{%k1}
vpord 64(%rsp){1to4}, %xmm0, %xmm13{%k2}{z}
vmovdqu32 %zmm15, %zmm14
vporq %zmm1, %zmm0, %zmm14{%k1}
vporq 72(%rsp){1to8}, %zmm0, %zmm16{%k2}{z}

# vpxord / vpxorq
vmovdqu32 %zmm15, %zmm17
vpxord %zmm1, %zmm0, %zmm17{%k1}
vpxord 68(%rsp){1to16}, %zmm0, %zmm18{%k2}{z}
vmovdqu32 %zmm15, %zmm19
vpxorq %zmm1, %zmm0, %zmm19{%k1}
vpxorq 72(%rsp){1to8}, %zmm0, %zmm20{%k2}{z}

# vpternlogq (unmasked, merge, zero, broadcast)
vmovdqu32 %zmm15, %zmm21
vpternlogq $0xca, %zmm1, %zmm0, %zmm21
vmovdqu32 %zmm15, %zmm22
vpternlogq $0x96, 64(%rsp){1to8}, %zmm0, %zmm22{%k1}
vmovdqu32 %zmm15, %zmm23
vpternlogq $0xe8, 72(%rsp){1to4}, %ymm0, %ymm23{%k2}{z}
vmovdqu32 %zmm15, %zmm24
vpternlogq $0x5b, 80(%rsp){1to2}, %xmm0, %xmm24{%k1}

# Unaligned 32/64-bit broadcasts on xmm with merging/zeroing masks and upper-bit clearing
vmovdqu32 %zmm15, %zmm25
vpandd 65(%rsp){1to4}, %xmm0, %xmm25{%k1}
vmovdqu32 %zmm15, %zmm26
vpxorq 65(%rsp){1to2}, %xmm0, %xmm26{%k2}{z}

addq $0x100, %rsp
