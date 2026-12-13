# Test: minss and minsd keep the destination if it is less than the source, and otherwise take the
# source: for equal values (including +0 and -0) and whenever either is a NaN

subq $0x40, %rsp
# 32(%rsp) to 63(%rsp) still hold 0xff, so these loads set every bit of ymm0 to ymm8.
vmovdqu 32(%rsp), %ymm0
vmovdqu 32(%rsp), %ymm1
vmovdqu 32(%rsp), %ymm2
vmovdqu 32(%rsp), %ymm3
vmovdqu 32(%rsp), %ymm4
vmovdqu 32(%rsp), %ymm5
vmovdqu 32(%rsp), %ymm6
vmovdqu 32(%rsp), %ymm7
vmovdqu 32(%rsp), %ymm8

# min(1.0f, 2.0f) = 1.0f
movq $0x55aa55aa3f800000, %rax
movq %rax, 0(%rsp)
movq $0x0123456789abcdef, %rax
movq %rax, 8(%rsp)
movdqu 0(%rsp), %xmm0
movq $0x55aa55aa40000000, %rax
movq %rax, 0(%rsp)
movq $0xfedcba9876543210, %rax
movq %rax, 8(%rsp)
movdqu 0(%rsp), %xmm15
minss %xmm15, %xmm0

# min(2.0f, 1.0f) = 1.0f, from memory
movq $0x55aa55aa40000000, %rax
movq %rax, 0(%rsp)
movq $0x0123456789abcdef, %rax
movq %rax, 8(%rsp)
movdqu 0(%rsp), %xmm1
movq $0x55aa55aa3f800000, %rax
movq %rax, 16(%rsp)
minss 16(%rsp), %xmm1

# min(+0, -0) is the source, -0
movq $0x55aa55aa00000000, %rax
movq %rax, 0(%rsp)
movq $0x0123456789abcdef, %rax
movq %rax, 8(%rsp)
movdqu 0(%rsp), %xmm2
movq $0x55aa55aa80000000, %rax
movq %rax, 0(%rsp)
movq $0xfedcba9876543210, %rax
movq %rax, 8(%rsp)
movdqu 0(%rsp), %xmm15
minss %xmm15, %xmm2

# a NaN destination gives the source, 1.0f
movq $0x55aa55aa7fc12345, %rax
movq %rax, 0(%rsp)
movq $0x0123456789abcdef, %rax
movq %rax, 8(%rsp)
movdqu 0(%rsp), %xmm3
movq $0x55aa55aa3f800000, %rax
movq %rax, 0(%rsp)
movq $0xfedcba9876543210, %rax
movq %rax, 8(%rsp)
movdqu 0(%rsp), %xmm15
minss %xmm15, %xmm3

# a NaN source is returned unchanged, even a signaling one
movq $0x55aa55aa3f800000, %rax
movq %rax, 0(%rsp)
movq $0x0123456789abcdef, %rax
movq %rax, 8(%rsp)
movdqu 0(%rsp), %xmm4
movq $0x55aa55aa7f800001, %rax
movq %rax, 16(%rsp)
minss 16(%rsp), %xmm4

# min(1.0, 2.0) = 1.0
movq $0x3ff0000000000000, %rax
movq %rax, 0(%rsp)
movq $0x0123456789abcdef, %rax
movq %rax, 8(%rsp)
movdqu 0(%rsp), %xmm5
movq $0x4000000000000000, %rax
movq %rax, 0(%rsp)
movq $0xfedcba9876543210, %rax
movq %rax, 8(%rsp)
movdqu 0(%rsp), %xmm15
minsd %xmm15, %xmm5

# min(-0, +0) is the source, +0, from memory
movq $0x8000000000000000, %rax
movq %rax, 0(%rsp)
movq $0x0123456789abcdef, %rax
movq %rax, 8(%rsp)
movdqu 0(%rsp), %xmm6
movq $0x0000000000000000, %rax
movq %rax, 16(%rsp)
minsd 16(%rsp), %xmm6

# a NaN destination gives the source, 2.0
movq $0x7ff8000000012345, %rax
movq %rax, 0(%rsp)
movq $0x0123456789abcdef, %rax
movq %rax, 8(%rsp)
movdqu 0(%rsp), %xmm7
movq $0x4000000000000000, %rax
movq %rax, 0(%rsp)
movq $0xfedcba9876543210, %rax
movq %rax, 8(%rsp)
movdqu 0(%rsp), %xmm15
minsd %xmm15, %xmm7

# a signaling NaN source is returned unchanged, from memory
movq $0x3ff0000000000000, %rax
movq %rax, 0(%rsp)
movq $0x0123456789abcdef, %rax
movq %rax, 8(%rsp)
movdqu 0(%rsp), %xmm8
movq $0x7ff0000000000001, %rax
movq %rax, 16(%rsp)
minsd 16(%rsp), %xmm8

addq $0x40, %rsp
