# Test: mulss and mulsd multiply the low 32 or 64 bits, keeping the destination's other bits

subq $0x40, %rsp
# 32(%rsp) to 63(%rsp) still hold 0xff, so these loads set every bit of ymm0 to ymm7.
vmovdqu 32(%rsp), %ymm0
vmovdqu 32(%rsp), %ymm1
vmovdqu 32(%rsp), %ymm2
vmovdqu 32(%rsp), %ymm3
vmovdqu 32(%rsp), %ymm4
vmovdqu 32(%rsp), %ymm5
vmovdqu 32(%rsp), %ymm6
vmovdqu 32(%rsp), %ymm7

# 1.5f * 2.25f = 3.375f
movq $0x55aa55aa3fc00000, %rax
movq %rax, 0(%rsp)
movq $0x0123456789abcdef, %rax
movq %rax, 8(%rsp)
movdqu 0(%rsp), %xmm0
movq $0x55aa55aa40100000, %rax
movq %rax, 0(%rsp)
movq $0xfedcba9876543210, %rax
movq %rax, 8(%rsp)
movdqu 0(%rsp), %xmm15
mulss %xmm15, %xmm0

# 2^127 * 2.0f overflows to +inf, from memory
movq $0x55aa55aa7f000000, %rax
movq %rax, 0(%rsp)
movq $0x0123456789abcdef, %rax
movq %rax, 8(%rsp)
movdqu 0(%rsp), %xmm1
movq $0x55aa55aa40000000, %rax
movq %rax, 16(%rsp)
mulss 16(%rsp), %xmm1

# 0 * inf is invalid: the default NaN
movq $0x55aa55aa00000000, %rax
movq %rax, 0(%rsp)
movq $0x0123456789abcdef, %rax
movq %rax, 8(%rsp)
movdqu 0(%rsp), %xmm2
movq $0x55aa55aa7f800000, %rax
movq %rax, 0(%rsp)
movq $0xfedcba9876543210, %rax
movq %rax, 8(%rsp)
movdqu 0(%rsp), %xmm15
mulss %xmm15, %xmm2

# 1.5 * 2.25 = 3.375
movq $0x3ff8000000000000, %rax
movq %rax, 0(%rsp)
movq $0x0123456789abcdef, %rax
movq %rax, 8(%rsp)
movdqu 0(%rsp), %xmm3
movq $0x4002000000000000, %rax
movq %rax, 0(%rsp)
movq $0xfedcba9876543210, %rax
movq %rax, 8(%rsp)
movdqu 0(%rsp), %xmm15
mulsd %xmm15, %xmm3

# (1 + 2^-52)^2 rounds to 1 + 2^-51, from memory
movq $0x3ff0000000000001, %rax
movq %rax, 0(%rsp)
movq $0x0123456789abcdef, %rax
movq %rax, 8(%rsp)
movdqu 0(%rsp), %xmm4
movq $0x3ff0000000000001, %rax
movq %rax, 16(%rsp)
mulsd 16(%rsp), %xmm4

# 2^1023 * -2.0 overflows to -inf
movq $0x7fe0000000000000, %rax
movq %rax, 0(%rsp)
movq $0x0123456789abcdef, %rax
movq %rax, 8(%rsp)
movdqu 0(%rsp), %xmm5
movq $0xc000000000000000, %rax
movq %rax, 0(%rsp)
movq $0xfedcba9876543210, %rax
movq %rax, 8(%rsp)
movdqu 0(%rsp), %xmm15
mulsd %xmm15, %xmm5

# -0 * inf is invalid: the default NaN, from memory
movq $0x8000000000000000, %rax
movq %rax, 0(%rsp)
movq $0x0123456789abcdef, %rax
movq %rax, 8(%rsp)
movdqu 0(%rsp), %xmm6
movq $0x7ff0000000000000, %rax
movq %rax, 16(%rsp)
mulsd 16(%rsp), %xmm6

# 2^-1022 * 0.5 = 2^-1023, subnormal
movq $0x0010000000000000, %rax
movq %rax, 0(%rsp)
movq $0x0123456789abcdef, %rax
movq %rax, 8(%rsp)
movdqu 0(%rsp), %xmm7
movq $0x3fe0000000000000, %rax
movq %rax, 0(%rsp)
movq $0xfedcba9876543210, %rax
movq %rax, 8(%rsp)
movdqu 0(%rsp), %xmm15
mulsd %xmm15, %xmm7

addq $0x40, %rsp
