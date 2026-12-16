# Test: subss and subsd subtract the low 32 or 64 bits of the source from the destination, keeping its
# other bits

subq $0x40, %rsp
# 32(%rsp) to 63(%rsp) still hold 0xff, so these loads set every bit of ymm0 to ymm6.
vmovdqu 32(%rsp), %ymm0
vmovdqu 32(%rsp), %ymm1
vmovdqu 32(%rsp), %ymm2
vmovdqu 32(%rsp), %ymm3
vmovdqu 32(%rsp), %ymm4
vmovdqu 32(%rsp), %ymm5
vmovdqu 32(%rsp), %ymm6

# 1.5f - 2.25f = -0.75f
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
subss %xmm15, %xmm0

# 2.0f - 2.0f = +0.0f, from memory
movq $0x55aa55aa40000000, %rax
movq %rax, 0(%rsp)
movq $0x0123456789abcdef, %rax
movq %rax, 8(%rsp)
movdqu 0(%rsp), %xmm1
movq $0x55aa55aa40000000, %rax
movq %rax, 16(%rsp)
subss 16(%rsp), %xmm1

# inf - inf is invalid: the default NaN
movq $0x55aa55aa7f800000, %rax
movq %rax, 0(%rsp)
movq $0x0123456789abcdef, %rax
movq %rax, 8(%rsp)
movdqu 0(%rsp), %xmm2
movq $0x55aa55aa7f800000, %rax
movq %rax, 0(%rsp)
movq $0xfedcba9876543210, %rax
movq %rax, 8(%rsp)
movdqu 0(%rsp), %xmm15
subss %xmm15, %xmm2

# 1.5 - 2.25 = -0.75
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
subsd %xmm15, %xmm3

# 2.0 - 2.0 = +0.0, from memory
movq $0x4000000000000000, %rax
movq %rax, 0(%rsp)
movq $0x0123456789abcdef, %rax
movq %rax, 8(%rsp)
movdqu 0(%rsp), %xmm4
movq $0x4000000000000000, %rax
movq %rax, 16(%rsp)
subsd 16(%rsp), %xmm4

# -0.0 - +0.0 = -0.0
movq $0x8000000000000000, %rax
movq %rax, 0(%rsp)
movq $0x0123456789abcdef, %rax
movq %rax, 8(%rsp)
movdqu 0(%rsp), %xmm5
movq $0x0000000000000000, %rax
movq %rax, 0(%rsp)
movq $0xfedcba9876543210, %rax
movq %rax, 8(%rsp)
movdqu 0(%rsp), %xmm15
subsd %xmm15, %xmm5

# inf - inf is invalid: the default NaN
movq $0x7ff0000000000000, %rax
movq %rax, 0(%rsp)
movq $0x0123456789abcdef, %rax
movq %rax, 8(%rsp)
movdqu 0(%rsp), %xmm6
movq $0x7ff0000000000000, %rax
movq %rax, 16(%rsp)
subsd 16(%rsp), %xmm6

addq $0x40, %rsp
