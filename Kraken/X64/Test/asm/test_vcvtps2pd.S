# Test: vcvtps2pd widens 2×f32 -> 2×f64 (xmm, xmm/m64) and 4×f32 -> 4×f64 (ymm, xmm/m128)
# Covers normals, smallest subnormal, -0.0, +/-inf, +SNaN quieting, -QNaN payload,
# unaligned memory operands, self-aliasing, and upper-lane [255:128] zeroing.

subq $0x100, %rsp
# Unaligned buffer at 1(%rsp)..16(%rsp): [+SNaN(1), -QNaN(0x12345), -0.0f, min_subnormal]
movl $0x7f800001, 1(%rsp)       # +SNaN payload 1
movl $0xffc12345, 5(%rsp)       # -QNaN payload 0x012345
movl $0x80000000, 9(%rsp)       # -0.0f
movl $0x00000001, 13(%rsp)      # 2^-149 (smallest positive f32 subnormal)

# Unaligned buffer at 33(%rsp)..48(%rsp): [1.5f, -2.25f, +inf, -inf]
movl $0x3fc00000, 33(%rsp)      # 1.5f
movl $0xc0100000, 37(%rsp)      # -2.25f
movl $0x7f800000, 41(%rsp)      # +inf
movl $0xff800000, 45(%rsp)      # -inf

# Poison buffer at 64(%rsp)..95(%rsp)
movq $0xffffffffffffffff, %rax
movq %rax, 64(%rsp)
movq %rax, 72(%rsp)
movq %rax, 80(%rsp)
movq %rax, 88(%rsp)

vmovdqu 1(%rsp), %xmm0
vmovdqu 33(%rsp), %xmm1

# 256-bit register, unaligned m128, and self-aliasing (ymm0 <- xmm0)
vcvtps2pd %xmm0, %ymm2
vcvtps2pd 1(%rsp), %ymm3
vcvtps2pd %xmm1, %ymm4
vcvtps2pd 33(%rsp), %ymm5
vcvtps2pd %xmm0, %ymm0

# 128-bit register & unaligned m64 (clears bits [255:128] and ignores xmm1[127:64])
vmovupd 64(%rsp), %ymm6
vcvtps2pd %xmm1, %xmm6
vmovupd 64(%rsp), %ymm7
vcvtps2pd 1(%rsp), %xmm7

addq $0x100, %rsp
