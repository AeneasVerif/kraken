# Test: AVX scalar binary64 arithmetic (vaddsd, vsubsd, vmulsd, vdivsd, vsqrtsd)
# Covers arithmetic, -0.0, NaN propagation/quieting, invalid ops, upper-lane [127:64] copy,
# [255:128] zeroing, and unaligned 64-bit memory operands.

subq $0x100, %rsp
# 1.5, 2.25, -0.0, -4.0, +inf, SNaN1, QNaN2, sentinel upper lane
movq $0x3ff8000000000000, %rax  # 1.5
movq %rax, 0(%rsp)
movq $0xdeadbeefcafebabe, %rax  # upper 64-bit lane sentinel
movq %rax, 8(%rsp)
movq $0x4002000000000000, %rax  # 2.25
movq %rax, 16(%rsp)
movq $0x1122334455667788, %rax
movq %rax, 24(%rsp)
movq $0x8000000000000000, %rax  # -0.0
movq %rax, 32(%rsp)
movq $0xc010000000000000, %rax  # -4.0
movq %rax, 40(%rsp)
movq $0x7ff0000000000000, %rax  # +inf
movq %rax, 48(%rsp)
movq $0x7ff0000000000011, %rax  # SNaN1
movq %rax, 56(%rsp)
movq $0x7ff8000000000022, %rax  # QNaN2
movq %rax, 64(%rsp)
movq $0x4022000000000000, %rax  # 9.0
movq %rax, 72(%rsp)
movq $0xffffffffffffffff, %rax
movq %rax, 96(%rsp)
movq %rax, 104(%rsp)
movq %rax, 112(%rsp)
movq %rax, 120(%rsp)

vmovdqu 0(%rsp), %xmm0          # [sentinel, 1.5]
vmovdqu 16(%rsp), %xmm1         # [0x1122.., 2.25]
vmovdqu 96(%rsp), %ymm2         # poison upper bits of ymm2..ymm14
vmovdqu 96(%rsp), %ymm3
vmovdqu 96(%rsp), %ymm4
vmovdqu 96(%rsp), %ymm5
vmovdqu 96(%rsp), %ymm6
vmovdqu 96(%rsp), %ymm7
vmovdqu 96(%rsp), %ymm8
vmovdqu 96(%rsp), %ymm9
vmovdqu 96(%rsp), %ymm10
vmovdqu 96(%rsp), %ymm11
vmovdqu 96(%rsp), %ymm12
vmovdqu 96(%rsp), %ymm13
vmovdqu 96(%rsp), %ymm14

vaddsd %xmm1, %xmm0, %xmm2      # 1.5 + 2.25 = 3.75, upper=sentinel, [255:128]=0
vsubsd 16(%rsp), %xmm0, %xmm3   # 1.5 - 2.25 = -0.75 (m64)
vmulsd %xmm1, %xmm0, %xmm4      # 1.5 * 2.25 = 3.375
vdivsd 16(%rsp), %xmm0, %xmm5   # 1.5 / 2.25
vsqrtsd 72(%rsp), %xmm0, %xmm6  # sqrt(9.0) = 3.0, upper=sentinel
vsqrtsd 32(%rsp), %xmm0, %xmm7  # sqrt(-0.0) = -0.0
vsqrtsd 40(%rsp), %xmm0, %xmm8  # sqrt(-4.0) = QNaN indefinite 0xfff8...
vsqrtsd 56(%rsp), %xmm0, %xmm9  # sqrt(SNaN1) = quiet(SNaN1)

# NaN propagation & invalid op (inf - inf)
vmovq 56(%rsp), %xmm15          # SNaN1
vaddsd 64(%rsp), %xmm15, %xmm10 # SNaN1 + QNaN2 -> quiet(SNaN1)
vaddsd 56(%rsp), %xmm0, %xmm11  # 1.5 + SNaN1 -> quiet(SNaN1)
vmovq 48(%rsp), %xmm15          # +inf
vsubsd 48(%rsp), %xmm15, %xmm12 # +inf - +inf -> 0xfff8...
vdivsd 32(%rsp), %xmm0, %xmm13  # 1.5 / -0.0 = -inf
# Unaligned m64 load (offset 1)
movq $0x4008000000000000, %rax  # 3.0
movq %rax, 81(%rsp)
vaddsd 81(%rsp), %xmm0, %xmm14  # 1.5 + 3.0 = 4.5

addq $0x100, %rsp
