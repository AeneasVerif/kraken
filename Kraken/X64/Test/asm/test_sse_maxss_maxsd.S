# Test: maxss and maxsd keep the destination if it is greater than the source, and otherwise take the
# source: for equal values (including +0 and -0) and whenever either is a NaN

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

# max(1.0f, 2.0f) = 2.0f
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
maxss %xmm15, %xmm0

# max(2.0f, 1.0f) = 2.0f, from memory
movq $0x55aa55aa40000000, %rax
movq %rax, 0(%rsp)
movq $0x0123456789abcdef, %rax
movq %rax, 8(%rsp)
movdqu 0(%rsp), %xmm1
movq $0x55aa55aa3f800000, %rax
movq %rax, 16(%rsp)
maxss 16(%rsp), %xmm1

# max(-0, +0) is the source, +0
movq $0x55aa55aa80000000, %rax
movq %rax, 0(%rsp)
movq $0x0123456789abcdef, %rax
movq %rax, 8(%rsp)
movdqu 0(%rsp), %xmm2
movq $0x55aa55aa00000000, %rax
movq %rax, 0(%rsp)
movq $0xfedcba9876543210, %rax
movq %rax, 8(%rsp)
movdqu 0(%rsp), %xmm15
maxss %xmm15, %xmm2

# a NaN destination gives the source, 1.0f, from memory
movq $0x55aa55aa7fc12345, %rax
movq %rax, 0(%rsp)
movq $0x0123456789abcdef, %rax
movq %rax, 8(%rsp)
movdqu 0(%rsp), %xmm3
movq $0x55aa55aa3f800000, %rax
movq %rax, 16(%rsp)
maxss 16(%rsp), %xmm3

# max(2.0, 1.0) = 2.0
movq $0x4000000000000000, %rax
movq %rax, 0(%rsp)
movq $0x0123456789abcdef, %rax
movq %rax, 8(%rsp)
movdqu 0(%rsp), %xmm4
movq $0x3ff0000000000000, %rax
movq %rax, 0(%rsp)
movq $0xfedcba9876543210, %rax
movq %rax, 8(%rsp)
movdqu 0(%rsp), %xmm15
maxsd %xmm15, %xmm4

# max(+0, -0) is the source, -0, from memory
movq $0x0000000000000000, %rax
movq %rax, 0(%rsp)
movq $0x0123456789abcdef, %rax
movq %rax, 8(%rsp)
movdqu 0(%rsp), %xmm5
movq $0x8000000000000000, %rax
movq %rax, 16(%rsp)
maxsd 16(%rsp), %xmm5

# a NaN source is returned unchanged
movq $0x3ff0000000000000, %rax
movq %rax, 0(%rsp)
movq $0x0123456789abcdef, %rax
movq %rax, 8(%rsp)
movdqu 0(%rsp), %xmm6
movq $0x7ff8000000012345, %rax
movq %rax, 0(%rsp)
movq $0xfedcba9876543210, %rax
movq %rax, 8(%rsp)
movdqu 0(%rsp), %xmm15
maxsd %xmm15, %xmm6

# a signaling NaN destination gives the source, from memory
movq $0x7ff0000000000001, %rax
movq %rax, 0(%rsp)
movq $0x0123456789abcdef, %rax
movq %rax, 8(%rsp)
movdqu 0(%rsp), %xmm7
movq $0x3ff0000000000000, %rax
movq %rax, 16(%rsp)
maxsd 16(%rsp), %xmm7

addq $0x40, %rsp
