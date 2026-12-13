# Test: cvtsi2ss and cvtsi2sd convert a signed 32- or 64-bit integer from a register or memory to the
# low 32 or 64 bits of the destination, rounding to nearest even, and keep its other bits

subq $0x40, %rsp

# -3 (32 bits) to -3.0f
movq $0x55aa55aa3f800000, %rax
movq %rax, 0(%rsp)
movq $0x0123456789abcdef, %rax
movq %rax, 8(%rsp)
movdqu 0(%rsp), %xmm0
movq $0xfffffffffffffffd, %rbx
cvtsi2ss %ebx, %xmm0

# 2^24 + 1 is a tie, rounded to 2^24, from memory
movq $0x55aa55aa3f800000, %rax
movq %rax, 0(%rsp)
movq $0x0123456789abcdef, %rax
movq %rax, 8(%rsp)
movdqu 0(%rsp), %xmm1
movq $0x0000000001000001, %rbx
movq %rbx, 16(%rsp)
cvtsi2ssl 16(%rsp), %xmm1

# 2^63 - 1 (64 bits) rounds to 2^63
movq $0x55aa55aa3f800000, %rax
movq %rax, 0(%rsp)
movq $0x0123456789abcdef, %rax
movq %rax, 8(%rsp)
movdqu 0(%rsp), %xmm2
movq $0x7fffffffffffffff, %rcx
cvtsi2ss %rcx, %xmm2

# -2^63, from memory
movq $0x55aa55aa3f800000, %rax
movq %rax, 0(%rsp)
movq $0x0123456789abcdef, %rax
movq %rax, 8(%rsp)
movdqu 0(%rsp), %xmm3
movq $0x8000000000000000, %rcx
movq %rcx, 16(%rsp)
cvtsi2ssq 16(%rsp), %xmm3

# -1 (the low 32 bits of the register) to -1.0
movq $0x3ff0000000000000, %rax
movq %rax, 0(%rsp)
movq $0x0123456789abcdef, %rax
movq %rax, 8(%rsp)
movdqu 0(%rsp), %xmm4
movq $0x00000000ffffffff, %rbx
cvtsi2sd %ebx, %xmm4

# 2^31 - 1 is exact, from memory
movq $0x3ff0000000000000, %rax
movq %rax, 0(%rsp)
movq $0x0123456789abcdef, %rax
movq %rax, 8(%rsp)
movdqu 0(%rsp), %xmm5
movq $0x000000007fffffff, %rbx
movq %rbx, 16(%rsp)
cvtsi2sdl 16(%rsp), %xmm5

# 2^53 + 1 is a tie, rounded to 2^53
movq $0x3ff0000000000000, %rax
movq %rax, 0(%rsp)
movq $0x0123456789abcdef, %rax
movq %rax, 8(%rsp)
movdqu 0(%rsp), %xmm6
movq $0x0020000000000001, %rcx
cvtsi2sd %rcx, %xmm6

# 2^53 + 3 is a tie, rounded up to 2^53 + 4, from memory
movq $0x3ff0000000000000, %rax
movq %rax, 0(%rsp)
movq $0x0123456789abcdef, %rax
movq %rax, 8(%rsp)
movdqu 0(%rsp), %xmm7
movq $0x0020000000000003, %rcx
movq %rcx, 16(%rsp)
cvtsi2sdq 16(%rsp), %xmm7

# -5 (64 bits) to -5.0
movq $0x3ff0000000000000, %rax
movq %rax, 0(%rsp)
movq $0x0123456789abcdef, %rax
movq %rax, 8(%rsp)
movdqu 0(%rsp), %xmm8
movq $0xfffffffffffffffb, %rcx
cvtsi2sd %rcx, %xmm8

addq $0x40, %rsp
