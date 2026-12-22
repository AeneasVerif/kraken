# Test: vpclmulqdq multiplies, carry-less, the quadword of the first source that bit 0 of the immediate
# picks by the quadword of the second source that bit 4 picks, within each 16-byte block
# Requires: vpclmulqdq

subq $0x40, %rsp
movq $0xffffffffffffffff, %rax
movq %rax, 0(%rsp)
movq $0x8000000000000001, %rax
movq %rax, 8(%rsp)
movq $0x0123456789abcdef, %rax
movq %rax, 16(%rsp)
movq $0xfedcba9876543210, %rax
movq %rax, 24(%rsp)
movq $0x00000000deadbeef, %rax
movq %rax, 32(%rsp)
movq $0xc3d8eef59982b4af, %rax
movq %rax, 40(%rsp)
movq $0x6c77415a362d1b00, %rax
movq %rax, 48(%rsp)
movq $0x7fffffffffffffff, %rax
movq %rax, 56(%rsp)

vmovdqu 0(%rsp), %ymm0
vmovdqu 32(%rsp), %ymm1
vpclmulqdq $0x00, %xmm1, %xmm0, %xmm2
vpclmulqdq $0x01, %xmm1, %xmm0, %xmm3
vpclmulqdq $0x10, %ymm1, %ymm0, %ymm4
vpclmulqdq $0x11, %ymm1, %ymm0, %ymm5
vpclmulqdq $0x01, 32(%rsp), %ymm0, %ymm6
# Only bits 0 and 4 of the immediate matter.
vpclmulqdq $0xee, %ymm1, %ymm0, %ymm7
# The 128-bit form clears the destination above bit 127.
vmovdqu %ymm1, %ymm8
vpclmulqdq $0x11, %xmm0, %xmm0, %xmm8

addq $0x40, %rsp
