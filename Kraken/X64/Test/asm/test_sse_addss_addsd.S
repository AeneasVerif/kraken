# Test: addss and addsd add the low 32 or 64 bits of a register or memory source to the destination,
# rounding to nearest even, and keep the destination's other bits

subq $0x40, %rsp
# 32(%rsp) to 63(%rsp) still hold 0xff, so these loads set every bit of ymm0 to ymm9.
vmovdqu 32(%rsp), %ymm0
vmovdqu 32(%rsp), %ymm1
vmovdqu 32(%rsp), %ymm2
vmovdqu 32(%rsp), %ymm3
vmovdqu 32(%rsp), %ymm4
vmovdqu 32(%rsp), %ymm5
vmovdqu 32(%rsp), %ymm6
vmovdqu 32(%rsp), %ymm7
vmovdqu 32(%rsp), %ymm8
vmovdqu 32(%rsp), %ymm9

# 1.5f + 2.25f = 3.75f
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
addss %xmm15, %xmm0

# the same from memory
movq $0x55aa55aa3fc00000, %rax
movq %rax, 0(%rsp)
movq $0x0123456789abcdef, %rax
movq %rax, 8(%rsp)
movdqu 0(%rsp), %xmm1
movq $0x55aa55aa40100000, %rax
movq %rax, 16(%rsp)
addss 16(%rsp), %xmm1

# 1.0f + 2^-24 is a tie, rounded to the even 1.0f
movq $0x55aa55aa3f800000, %rax
movq %rax, 0(%rsp)
movq $0x0123456789abcdef, %rax
movq %rax, 8(%rsp)
movdqu 0(%rsp), %xmm2
movq $0x55aa55aa33800000, %rax
movq %rax, 0(%rsp)
movq $0xfedcba9876543210, %rax
movq %rax, 8(%rsp)
movdqu 0(%rsp), %xmm15
addss %xmm15, %xmm2

# inf + -inf is invalid: the default NaN 0xffc00000
movq $0x55aa55aa7f800000, %rax
movq %rax, 0(%rsp)
movq $0x0123456789abcdef, %rax
movq %rax, 8(%rsp)
movdqu 0(%rsp), %xmm3
movq $0x55aa55aaff800000, %rax
movq %rax, 16(%rsp)
addss 16(%rsp), %xmm3

# 1.5 + 2.25 = 3.75
movq $0x3ff8000000000000, %rax
movq %rax, 0(%rsp)
movq $0x0123456789abcdef, %rax
movq %rax, 8(%rsp)
movdqu 0(%rsp), %xmm4
movq $0x4002000000000000, %rax
movq %rax, 0(%rsp)
movq $0xfedcba9876543210, %rax
movq %rax, 8(%rsp)
movdqu 0(%rsp), %xmm15
addsd %xmm15, %xmm4

# the same from memory
movq $0x3ff8000000000000, %rax
movq %rax, 0(%rsp)
movq $0x0123456789abcdef, %rax
movq %rax, 8(%rsp)
movdqu 0(%rsp), %xmm5
movq $0x4002000000000000, %rax
movq %rax, 16(%rsp)
addsd 16(%rsp), %xmm5

# 1.0 + 2^-53 is a tie, rounded to the even 1.0
movq $0x3ff0000000000000, %rax
movq %rax, 0(%rsp)
movq $0x0123456789abcdef, %rax
movq %rax, 8(%rsp)
movdqu 0(%rsp), %xmm6
movq $0x3ca0000000000000, %rax
movq %rax, 0(%rsp)
movq $0xfedcba9876543210, %rax
movq %rax, 8(%rsp)
movdqu 0(%rsp), %xmm15
addsd %xmm15, %xmm6

# (1.0 + 2^-52) + 2^-53 is a tie, rounded up to the even 1.0 + 2^-51
movq $0x3ff0000000000001, %rax
movq %rax, 0(%rsp)
movq $0x0123456789abcdef, %rax
movq %rax, 8(%rsp)
movdqu 0(%rsp), %xmm7
movq $0x3ca0000000000000, %rax
movq %rax, 16(%rsp)
addsd 16(%rsp), %xmm7

# inf + -inf is invalid: the default NaN 0xfff8000000000000
movq $0x7ff0000000000000, %rax
movq %rax, 0(%rsp)
movq $0x0123456789abcdef, %rax
movq %rax, 8(%rsp)
movdqu 0(%rsp), %xmm8
movq $0xfff0000000000000, %rax
movq %rax, 0(%rsp)
movq $0xfedcba9876543210, %rax
movq %rax, 8(%rsp)
movdqu 0(%rsp), %xmm15
addsd %xmm15, %xmm8

# subnormals: 2^-1074 + -3 * 2^-1074 = -2^-1073
movq $0x0000000000000001, %rax
movq %rax, 0(%rsp)
movq $0x0123456789abcdef, %rax
movq %rax, 8(%rsp)
movdqu 0(%rsp), %xmm9
movq $0x8000000000000003, %rax
movq %rax, 16(%rsp)
addsd 16(%rsp), %xmm9

addq $0x40, %rsp
