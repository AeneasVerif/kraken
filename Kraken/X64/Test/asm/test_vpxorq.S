# Test: vpxorq XORs 512/256/128-bit operands (reg, unaligned mem, high regs, non-vacuous self-XOR, upper zeroing)
# Requires: avx512f

subq $0x100, %rsp
movq $0x0123456789abcdef, %rax
movq $0xfedcba9876543210, %rbx
movq %rax, 0(%rsp)
movq %rbx, 8(%rsp)
movq $0xf0f0f0f0f0f0f0f0, %rcx
movq %rcx, 16(%rsp)
movq $0x0f0f0f0f0f0f0f0f, %rcx
movq %rcx, 24(%rsp)
movq %rax, 32(%rsp)
movq %rbx, 40(%rsp)
movq $0x5555555555555555, %rcx
movq %rcx, 48(%rsp)
movq $0xaaaaaaaaaaaaaaaa, %rcx
movq %rcx, 56(%rsp)

movq $0x00ff00ff00ff00ff, %rcx
movq %rcx, 68(%rsp)
movq $0xff00ff00ff00ff00, %rcx
movq %rcx, 76(%rsp)
movq %rax, 84(%rsp)
movq %rbx, 92(%rsp)
movq $0xffffffff00000000, %rcx
movq %rcx, 100(%rsp)
movq $0x00000000ffffffff, %rcx
movq %rcx, 108(%rsp)
movq $0x123456789abcdef0, %rcx
movq %rcx, 116(%rsp)
movq $0x0fedcba987654321, %rcx
movq %rcx, 124(%rsp)

vmovdqu32 0(%rsp), %zmm0
vmovdqu32 68(%rsp), %zmm1
vpxorq %zmm1, %zmm0, %zmm2
vpxorq 68(%rsp), %zmm0, %zmm3      # genuinely unaligned 64-byte load (0x...144)
vmovdqu32 %zmm0, %zmm4
vpxorq %zmm4, %zmm4, %zmm4         # non-vacuous self-XOR clears pre-loaded zmm4
vpxorq %zmm1, %zmm0, %zmm16        # EVEX high register
vmovdqu32 %zmm0, %zmm5
vpxorq %ymm1, %ymm0, %ymm5         # 256-bit zeroes bits [511:256]
vmovdqu32 %zmm0, %zmm6
vpxorq %xmm1, %xmm0, %xmm6         # 128-bit zeroes bits [511:128]

addq $0x100, %rsp
