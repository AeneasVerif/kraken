# Test: EVEX embedded broadcast ({1to2}, {1to4}, {1to8}, {1to16}) across load+op instructions
# Requires: avx512f

subq $0x100, %rsp
movq $0x0123456789abcdef, %rax
movq $0xfedcba9876543210, %rbx
movq %rax, 0(%rsp)
movq %rbx, 8(%rsp)
movq $0x0000000500000003, %rcx
movq %rcx, 16(%rsp)
movq $0x0000000f00000002, %rcx
movq %rcx, 24(%rsp)
movq $0x0000000100000007, %rcx
movq %rcx, 32(%rsp)
movq $0x0000000a00000004, %rcx
movq %rcx, 40(%rsp)
movq $0x000000060000000b, %rcx
movq %rcx, 48(%rsp)
movq $0x0000000c00000009, %rcx
movq %rcx, 56(%rsp)
movq $0x1122334455667788, %rcx
movq %rcx, 64(%rsp)
movq $0x99aabbccddeeff00, %rcx
movq %rcx, 72(%rsp)
movq $0xdeadbeefcafebabe, %rcx
movq %rcx, 80(%rsp)
movl $0x0000a55a, %eax
kmovw %eax, %k1
movl $0x00003c69, %eax
kmovw %eax, %k2

vmovdqu32 0(%rsp), %zmm0
vmovdqu32 16(%rsp), %zmm1
vmovdqu32 32(%rsp), %zmm15

# vpaddd / vpaddq with 32-bit and 64-bit broadcasts (including unaligned offset)
vpaddd 65(%rsp){1to16}, %zmm0, %zmm2
vmovdqu32 %zmm15, %zmm3
vpaddd 64(%rsp){1to8}, %ymm0, %ymm3{%k1}
vpaddd 68(%rsp){1to4}, %xmm0, %xmm4{%k2}{z}
vpaddq 65(%rsp){1to8}, %zmm0, %zmm5
vmovdqu32 %zmm15, %zmm6
vpaddq 72(%rsp){1to4}, %ymm0, %ymm6{%k1}
vpaddq 80(%rsp){1to2}, %xmm0, %xmm7{%k2}{z}

# vpternlogd with broadcast
vmovdqu32 %zmm15, %zmm8
vpternlogd $0xca, 64(%rsp){1to16}, %zmm0, %zmm8{%k1}
vpternlogd $0x96, 68(%rsp){1to8}, %ymm0, %ymm9{%k2}{z}

# vprord / vprorq with broadcast
vprord $5, 64(%rsp){1to16}, %zmm10
vmovdqu32 %zmm15, %zmm11
vprorq $13, 72(%rsp){1to8}, %zmm11{%k1}
vprord $7, 68(%rsp){1to4}, %xmm12{%k2}{z}

# vpslld / vpsllq / vpsrld / vpsrlq (immediate form) with broadcast
vpslld $3, 64(%rsp){1to16}, %zmm13
vmovdqu32 %zmm15, %zmm14
vpsllq $4, 72(%rsp){1to4}, %ymm14{%k1}
vpsrld $2, 68(%rsp){1to8}, %ymm16{%k2}{z}
vpsrlq $5, 80(%rsp){1to2}, %xmm17

# vshufps with broadcast
vmovdqu32 %zmm15, %zmm18
vshufps $0x4e, 64(%rsp){1to16}, %zmm0, %zmm18{%k1}
vshufps $0xb1, 68(%rsp){1to4}, %xmm0, %xmm19{%k2}{z}

# vpunpckldq / vpunpcklqdq / vpunpckhdq / vpunpckhqdq with broadcast
vpunpckldq 64(%rsp){1to16}, %zmm0, %zmm20
vmovdqu32 %zmm15, %zmm21
vpunpcklqdq 72(%rsp){1to8}, %zmm0, %zmm21{%k1}
vpunpckhdq 68(%rsp){1to8}, %ymm0, %ymm22{%k2}{z}
vpunpckhqdq 80(%rsp){1to2}, %xmm0, %xmm23

# vpermd / vpermq with broadcast
vpermd 64(%rsp){1to16}, %zmm1, %zmm24
vmovdqu32 %zmm15, %zmm25
vpermq 72(%rsp){1to8}, %zmm1, %zmm25{%k1}

# vpermi2d / vpermi2q with broadcast
vmovdqu32 %zmm1, %zmm26
vpermi2d 64(%rsp){1to16}, %zmm0, %zmm26{%k1}
vmovdqu32 %zmm1, %zmm27
vpermi2q 72(%rsp){1to8}, %zmm0, %zmm27{%k2}{z}

addq $0x100, %rsp
