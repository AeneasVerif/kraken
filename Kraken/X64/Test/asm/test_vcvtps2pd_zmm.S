# Test: 512-bit EVEX vcvtps2pd (zmm, ymm/m256), high regs, -SNaN, and [511:256]/[511:128] zeroing
# Requires: avx512f

subq $0x100, %rsp
# Unaligned 32-byte buffer at 5(%rsp)..36(%rsp): 8 distinct f32 lanes
movl $0x7f800001, 5(%rsp)       # +SNaN payload 1
movl $0xffc12345, 9(%rsp)       # -QNaN payload 0x012345
movl $0xff800001, 13(%rsp)      # -SNaN payload 1
movl $0x00000001, 17(%rsp)      # min positive subnormal
movl $0x3fc00000, 21(%rsp)      # 1.5f
movl $0xc0100000, 25(%rsp)      # -2.25f
movl $0x7f800000, 29(%rsp)      # +inf
movl $0xff800000, 33(%rsp)      # -inf

# Poison 64-byte buffer at 64(%rsp)..127(%rsp) for ZMM upper-lane zeroing tests
movq $0xffffffffffffffff, %rax
movq %rax, 64(%rsp)
movq %rax, 72(%rsp)
movq %rax, 80(%rsp)
movq %rax, 88(%rsp)
movq %rax, 96(%rsp)
movq %rax, 104(%rsp)
movq %rax, 112(%rsp)
movq %rax, 120(%rsp)

vmovdqu 5(%rsp), %ymm0
vmovdqu32 5(%rsp), %ymm16
vcvtps2pd %ymm0, %zmm1
vcvtps2pd 5(%rsp), %zmm2        # unaligned m256
vcvtps2pd %ymm16, %zmm17        # EVEX high source & dest registers
vcvtps2pd %ymm0, %zmm0          # self-aliasing (zmm0 <- ymm0)

# Narrower widths clear [511:256] and [511:128] of pre-poisoned ZMM registers
vmovdqu32 64(%rsp), %zmm3
vcvtps2pd %xmm16, %ymm3
vmovdqu32 64(%rsp), %zmm4
vcvtps2pd %xmm16, %xmm4

addq $0x100, %rsp
