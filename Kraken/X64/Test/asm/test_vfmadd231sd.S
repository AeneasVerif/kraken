# Test: vfmadd231sd single-rounding FMA, dst[127:64] preservation, [255:128] zeroing,
# memory operands, signed zeros, and Intel SDM §14.5.2 NaN precedence (src1 > src2 > dst).

subq $0x100, %rsp
# Exact FMA cancellation: (1 + 2^-52) * (1 - 2^-52) + (-1) = -2^-104 (unfused would yield 0)
movq $0x3ff0000000000001, %rax  # 1 + 2^-52
movq %rax, 0(%rsp)
movq $0x3feffffffffffffe, %rax  # 1 - 2^-52
movq %rax, 8(%rsp)
movq $0xbff0000000000000, %rax  # -1.0
movq %rax, 16(%rsp)
movq $0xfeedfacecafebeef, %rax  # dst upper [127:64] lane sentinel
movq %rax, 24(%rsp)
movq $0xffffffffffffffff, %rax  # dst upper [255:128] poison (must be zeroed by VEX)
movq %rax, 32(%rsp)
movq %rax, 40(%rsp)
movq $0x7ff8000000000001, %rax  # QNaN1 (dst)
movq %rax, 48(%rsp)
movq $0x7ff8000000000002, %rax  # QNaN2 (src1)
movq %rax, 56(%rsp)
movq $0x7ff8000000000003, %rax  # QNaN3 (src2)
movq %rax, 64(%rsp)
movq $0x7ff0000000000033, %rax  # SNaN3
movq %rax, 72(%rsp)
movq $0x0000000000000000, %rax  # +0.0
movq %rax, 80(%rsp)
movq $0x8000000000000000, %rax  # -0.0
movq %rax, 88(%rsp)
movq $0x7ff0000000000000, %rax  # +inf
movq %rax, 96(%rsp)
movq $0x3ff0000000000000, %rax  # 1.0
movq %rax, 104(%rsp)

# Single-rounding check + dst[127:64] kept + [255:128] genuinely poisoned then zeroed
vmovdqu 16(%rsp), %ymm0         # dst = [poison, poison, sentinel, -1.0]
vmovq 0(%rsp), %xmm1            # src1 = 1 + 2^-52
vmovq 8(%rsp), %xmm2            # src2 = 1 - 2^-52
vfmadd231sd %xmm2, %xmm1, %xmm0

# Memory operand form (also with poisoned [255:128])
vmovdqu 16(%rsp), %ymm3
vfmadd231sd 8(%rsp), %xmm1, %xmm3

# NaN precedence: src1 > src2 > dst
vmovq 48(%rsp), %xmm4           # dst = QNaN1
vmovq 56(%rsp), %xmm1           # src1 = QNaN2
vmovq 64(%rsp), %xmm2           # src2 = QNaN3
vfmadd231sd %xmm2, %xmm1, %xmm4 # -> QNaN2 (src1 wins)

vmovq 48(%rsp), %xmm5           # dst = QNaN1
vmovq 104(%rsp), %xmm1          # src1 = 1.0
vfmadd231sd 72(%rsp), %xmm1, %xmm5 # -> quiet(SNaN3) (src2 wins over dst)

# 0 * +inf + QNaN1 -> QNaN1; 0 * +inf + 1.0 -> QNaN indefinite
vmovq 48(%rsp), %xmm6           # dst = QNaN1
vmovq 80(%rsp), %xmm1           # +0.0
vfmadd231sd 96(%rsp), %xmm1, %xmm6 # -> QNaN1
vmovq 104(%rsp), %xmm7          # dst = 1.0
vfmadd231sd 96(%rsp), %xmm1, %xmm7 # -> 0xfff8000000000000

# Signed zeros: (-0.0 * +0.0) + (-0.0) = -0.0; (+0.0 * +0.0) + (-0.0) = +0.0
vmovq 88(%rsp), %xmm8           # -0.0
vmovq 88(%rsp), %xmm1           # -0.0
vfmadd231sd 80(%rsp), %xmm1, %xmm8 # -> -0.0
vmovq 88(%rsp), %xmm9           # -0.0
vmovq 80(%rsp), %xmm1           # +0.0
vfmadd231sd 80(%rsp), %xmm1, %xmm9 # -> +0.0

addq $0x100, %rsp
