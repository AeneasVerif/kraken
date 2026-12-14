# Test: psrld shifts each dword right by an immediate, a count above 31 gives zero, and the bits above 128 are unchanged

subq $0x40, %rsp
movq $0x0123456789abcdef, %rax
movq %rax, 0(%rsp)
movq $0xfedcba9876543210, %rax
movq %rax, 8(%rsp)
movq $0x00000001ffffffff, %rax
movq %rax, 16(%rsp)
movq $0x7fffffff80000000, %rax
movq %rax, 24(%rsp)

vmovdqu 0(%rsp), %ymm0
psrld $3, %xmm0
vmovdqu 0(%rsp), %ymm1
psrld $31, %xmm1
vmovdqu 0(%rsp), %ymm2
psrld $32, %xmm2
vmovdqu 0(%rsp), %ymm3
psrld $200, %xmm3
vmovdqu 0(%rsp), %ymm4
psrld $0, %xmm4

addq $0x40, %rsp
