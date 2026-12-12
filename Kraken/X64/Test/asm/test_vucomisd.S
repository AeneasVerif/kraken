# Test: vucomisd sets ZF/PF/CF and clears OF/SF/AF for <, >, ==, +0/-0, and NaN (preserving DF)

subq $0x80, %rsp
movq $0x3ff0000000000000, %rax  # 1.0
movq %rax, 0(%rsp)
movq $0x4000000000000000, %rax  # 2.0
movq %rax, 8(%rsp)
movq $0x0000000000000000, %rax  # +0.0
movq %rax, 16(%rsp)
movq $0x8000000000000000, %rax  # -0.0
movq %rax, 24(%rsp)
movq $0x7ff8000000000001, %rax  # QNaN
movq %rax, 32(%rsp)
movq $0xfff0000000000000, %rax  # -inf
movq %rax, 40(%rsp)

vmovq 0(%rsp), %xmm0            # 1.0
vmovq 8(%rsp), %xmm1            # 2.0
vmovq 16(%rsp), %xmm2           # +0.0
vmovq 24(%rsp), %xmm3           # -0.0
vmovq 32(%rsp), %xmm4           # QNaN

# 1.0 < 2.0 -> CF=1, PF=0, ZF=0
vucomisd %xmm1, %xmm0
setb %r8b
sete %r9b
setp %r10b

# 2.0 > 1.0 (memory operand) -> CF=0, PF=0, ZF=0
vucomisd 0(%rsp), %xmm1
seta %r11b

# +0.0 == -0.0 -> CF=0, PF=0, ZF=1
vucomisd %xmm3, %xmm2
sete %r12b
setb %r13b

# 1.0 vs QNaN (memory operand) -> CF=1, PF=1, ZF=1
vucomisd 32(%rsp), %xmm0
setp %r14b
setb %r15b

# Leave final flags from -inf < 1.0 intact via leaq: pre-set OF/SF/AF = 1 (must be cleared)
# and DF = 1 via std (must be preserved at exit without a trailing cld)
movq $0x7fffffffffffffff, %rax
addq $1, %rax
std
vmovq 40(%rsp), %xmm5
vucomisd %xmm0, %xmm5

leaq 0x80(%rsp), %rsp
