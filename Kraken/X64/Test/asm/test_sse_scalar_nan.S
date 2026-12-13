# Test: NaN propagation in scalar SSE arithmetic: a NaN destination wins over a NaN source (quieted
# by setting the top fraction bit), a NaN source propagates quieted, and the payload is kept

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

# two quiet NaNs: the destination's
movq $0x55aa55aaffc0abcd, %rax
movq %rax, 0(%rsp)
movq $0x0123456789abcdef, %rax
movq %rax, 8(%rsp)
movdqu 0(%rsp), %xmm0
movq $0x55aa55aa7fc01234, %rax
movq %rax, 0(%rsp)
movq $0xfedcba9876543210, %rax
movq %rax, 8(%rsp)
movdqu 0(%rsp), %xmm15
addss %xmm15, %xmm0

# a signaling NaN source is quieted: 0x7fc0beef, from memory
movq $0x55aa55aa3f800000, %rax
movq %rax, 0(%rsp)
movq $0x0123456789abcdef, %rax
movq %rax, 8(%rsp)
movdqu 0(%rsp), %xmm1
movq $0x55aa55aa7f80beef, %rax
movq %rax, 16(%rsp)
subss 16(%rsp), %xmm1

# a signaling NaN destination with a quiet NaN source: 0x7fc0beef
movq $0x55aa55aa7f80beef, %rax
movq %rax, 0(%rsp)
movq $0x0123456789abcdef, %rax
movq %rax, 8(%rsp)
movdqu 0(%rsp), %xmm2
movq $0x55aa55aa7fc01234, %rax
movq %rax, 0(%rsp)
movq $0xfedcba9876543210, %rax
movq %rax, 8(%rsp)
movdqu 0(%rsp), %xmm15
mulss %xmm15, %xmm2

# a quiet NaN destination with a signaling NaN source: 0x7fc01234, from memory
movq $0x55aa55aa7fc01234, %rax
movq %rax, 0(%rsp)
movq $0x0123456789abcdef, %rax
movq %rax, 8(%rsp)
movdqu 0(%rsp), %xmm3
movq $0x55aa55aaff80beef, %rax
movq %rax, 16(%rsp)
divss 16(%rsp), %xmm3

# sqrt of a signaling NaN: 0xffc0beef
movq $0x55aa55aa3f800000, %rax
movq %rax, 0(%rsp)
movq $0x0123456789abcdef, %rax
movq %rax, 8(%rsp)
movdqu 0(%rsp), %xmm4
movq $0x55aa55aaff80beef, %rax
movq %rax, 0(%rsp)
movq $0xfedcba9876543210, %rax
movq %rax, 8(%rsp)
movdqu 0(%rsp), %xmm15
sqrtss %xmm15, %xmm4

# two quiet NaNs: the destination's
movq $0xfff800000000abcd, %rax
movq %rax, 0(%rsp)
movq $0x0123456789abcdef, %rax
movq %rax, 8(%rsp)
movdqu 0(%rsp), %xmm5
movq $0x7ff8000000001234, %rax
movq %rax, 0(%rsp)
movq $0xfedcba9876543210, %rax
movq %rax, 8(%rsp)
movdqu 0(%rsp), %xmm15
addsd %xmm15, %xmm5

# a signaling NaN source is quieted, from memory
movq $0x3ff0000000000000, %rax
movq %rax, 0(%rsp)
movq $0x0123456789abcdef, %rax
movq %rax, 8(%rsp)
movdqu 0(%rsp), %xmm6
movq $0x7ff000000000beef, %rax
movq %rax, 16(%rsp)
subsd 16(%rsp), %xmm6

# a signaling NaN destination with a quiet NaN source
movq $0x7ff000000000beef, %rax
movq %rax, 0(%rsp)
movq $0x0123456789abcdef, %rax
movq %rax, 8(%rsp)
movdqu 0(%rsp), %xmm7
movq $0x7ff8000000001234, %rax
movq %rax, 0(%rsp)
movq $0xfedcba9876543210, %rax
movq %rax, 8(%rsp)
movdqu 0(%rsp), %xmm15
mulsd %xmm15, %xmm7

# a quiet NaN destination with a signaling NaN source, from memory
movq $0x7ff8000000001234, %rax
movq %rax, 0(%rsp)
movq $0x0123456789abcdef, %rax
movq %rax, 8(%rsp)
movdqu 0(%rsp), %xmm8
movq $0xfff000000000beef, %rax
movq %rax, 16(%rsp)
divsd 16(%rsp), %xmm8

# sqrt of a signaling NaN, quieted
movq $0x3ff0000000000000, %rax
movq %rax, 0(%rsp)
movq $0x0123456789abcdef, %rax
movq %rax, 8(%rsp)
movdqu 0(%rsp), %xmm9
movq $0xfff000000000beef, %rax
movq %rax, 0(%rsp)
movq $0xfedcba9876543210, %rax
movq %rax, 8(%rsp)
movdqu 0(%rsp), %xmm15
sqrtsd %xmm15, %xmm9

addq $0x40, %rsp
