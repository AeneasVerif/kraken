# Test: movd moves 32 bits between an xmm register and a GPR or memory; an xmm destination has
# bits 32 to 127 cleared and keeps the bits above

# The stack is filled with 0xff, so these loads set every bit of ymm0 and ymm1.
subq $0x40, %rsp
vmovdqu (%rsp), %ymm0
vmovdqu (%rsp), %ymm1
movq $0x1122334455667788, %rax
movl $0x0badf00d, 8(%rsp)
movq $-1, %r9

movd %eax, %xmm0
movd 8(%rsp), %xmm1
movd %xmm0, %r9d
movd %xmm1, 16(%rsp)
movq 16(%rsp), %r10

addq $0x40, %rsp
