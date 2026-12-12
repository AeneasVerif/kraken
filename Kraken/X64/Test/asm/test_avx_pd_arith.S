# Test: AVX/FMA3 packed binary64 arithmetic (vaddpd, vsubpd, vmulpd, vfmadd231pd)
# Covers 128-bit and 256-bit reg & unaligned memory operands, single-rounding FMA,
# NaN precedence (src1 > src2 > dst), 0 * inf + QNaN, 0 * inf + 1.0, invalid ops, and upper-lane zeroing.

subq $0x180, %rsp
# ymm0 (a / src1): [1.5, +inf, QNaN2, 1 + 2^-52]
movq $0x3ff8000000000000, %rax  # 1.5
movq %rax, 1(%rsp)
movq $0x7ff0000000000000, %rax  # +inf
movq %rax, 9(%rsp)
movq $0x7ff8000000000002, %rax  # QNaN2
movq %rax, 17(%rsp)
movq $0x3ff0000000000001, %rax  # 1 + 2^-52
movq %rax, 25(%rsp)

# ymm1 (b / src2): [2.25, +inf, SNaN3, 1 - 2^-52]
movq $0x4002000000000000, %rax  # 2.25
movq %rax, 33(%rsp)
movq $0x7ff0000000000000, %rax  # +inf
movq %rax, 41(%rsp)
movq $0x7ff0000000000033, %rax  # SNaN3
movq %rax, 49(%rsp)
movq $0x3feffffffffffffe, %rax  # 1 - 2^-52
movq %rax, 57(%rsp)

# ymm2 (c / dst): [-0.5, 0.0, QNaN1, -1.0]
movq $0xbfe0000000000000, %rax  # -0.5
movq %rax, 65(%rsp)
movq $0x0000000000000000, %rax  # +0.0
movq %rax, 73(%rsp)
movq $0x7ff8000000000001, %rax  # QNaN1
movq %rax, 81(%rsp)
movq $0xbff0000000000000, %rax  # -1.0
movq %rax, 89(%rsp)

# Special FMA NaN / 0*inf vectors:
# ymm12 (src1): [0.0, 0.0, 1.0, 1.0]
movq $0x0000000000000000, %rax  # +0.0
movq %rax, 97(%rsp)
movq %rax, 105(%rsp)
movq $0x3ff0000000000000, %rax  # 1.0
movq %rax, 113(%rsp)
movq %rax, 121(%rsp)

# ymm13 (src2): [+inf, +inf, SNaN3, 2.0]
movq $0x7ff0000000000000, %rax  # +inf
movq %rax, 129(%rsp)
movq %rax, 137(%rsp)
movq $0x7ff0000000000033, %rax  # SNaN3
movq %rax, 145(%rsp)
movq $0x4000000000000000, %rax  # 2.0
movq %rax, 153(%rsp)

# ymm14 (dst): [QNaN1, 1.0, QNaN1, QNaN1]
movq $0x7ff8000000000001, %rax  # QNaN1
movq %rax, 161(%rsp)
movq $0x3ff0000000000000, %rax  # 1.0
movq %rax, 169(%rsp)
movq $0x7ff8000000000001, %rax  # QNaN1
movq %rax, 177(%rsp)
movq %rax, 185(%rsp)

# Poison vector (disjoint from [161, 193))
movq $0xffffffffffffffff, %rax
movq %rax, 224(%rsp)
movq %rax, 232(%rsp)
movq %rax, 240(%rsp)
movq %rax, 248(%rsp)

vmovupd 1(%rsp), %ymm0
vmovupd 33(%rsp), %ymm1
vmovupd 65(%rsp), %ymm2

# 256-bit reg & unaligned memory forms
vaddpd %ymm1, %ymm0, %ymm3
vsubpd 33(%rsp), %ymm0, %ymm4   # lane 1: +inf - +inf -> 0xfff8...
vmulpd %ymm1, %ymm0, %ymm5
vmovupd %ymm2, %ymm6
vfmadd231pd %ymm1, %ymm0, %ymm6 # lane 2: QNaN2 (src1) wins; lane 3: exact -2^-104
vmovupd %ymm2, %ymm7
vfmadd231pd 33(%rsp), %ymm0, %ymm7

# Packed FMA NaN precedence: lane 0 = 0*inf+QNaN1 -> QNaN1; lane 1 = 0*inf+1.0 -> 0xfff8...;
# lane 2 = 1.0*SNaN3+QNaN1 -> quiet(SNaN3) (src2 > dst); lane 3 = 1.0*2.0+QNaN1 -> QNaN1
vmovupd 97(%rsp), %ymm12
vmovupd 129(%rsp), %ymm13
vmovupd 161(%rsp), %ymm14
vfmadd231pd %ymm13, %ymm12, %ymm14

# 128-bit forms clear non-zero bits [255:128]
vmovupd 224(%rsp), %ymm8
vaddpd %xmm1, %xmm0, %xmm8
vmovupd 224(%rsp), %ymm9
vsubpd 33(%rsp), %xmm0, %xmm9
vmovupd 224(%rsp), %ymm10
vmulpd %xmm1, %xmm0, %xmm10
vmovupd 65(%rsp), %ymm11        # [255:128] = [QNaN1, -1.0] (non-zero), zeroed by 128-bit FMA
vfmadd231pd %xmm1, %xmm0, %xmm11

addq $0x180, %rsp
