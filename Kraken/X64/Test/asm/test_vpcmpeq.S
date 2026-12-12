# Test: vpcmpeq{b,w,d,q} compare packed integer lanes at 128 and 256 bits, zeroing upper bits

subq $0x100, %rsp
movq $0x0102030405060708, %rax
movq %rax, 0(%rsp)
movq $0x1112131415161718, %rax
movq %rax, 8(%rsp)
movq $0xaabbccddeeff0011, %rax
movq %rax, 16(%rsp)
movq $0x00000000ffffffff, %rax
movq %rax, 24(%rsp)

movq $0x01ff030405060708, %rax
movq %rax, 32(%rsp)
movq $0x1112ffff15161718, %rax
movq %rax, 40(%rsp)
movq $0xaabbccdd00000011, %rax
movq %rax, 48(%rsp)
movq $0x00000000ffffffff, %rax
movq %rax, 56(%rsp)

movq $0xffffffffffffffff, %rax
movq %rax, 64(%rsp)
movq %rax, 72(%rsp)
movq %rax, 80(%rsp)
movq %rax, 88(%rsp)

vmovdqu 0(%rsp), %ymm0
vmovdqu 32(%rsp), %ymm1
vmovdqu 64(%rsp), %ymm15

# 256-bit register and unaligned memory comparisons across all four lane widths
vpcmpeqb %ymm1, %ymm0, %ymm2
vpcmpeqw %ymm1, %ymm0, %ymm3
vpcmpeqd %ymm1, %ymm0, %ymm4
vpcmpeqq %ymm1, %ymm0, %ymm5
vpcmpeqd 33(%rsp), %ymm0, %ymm6
vpcmpeqq 32(%rsp), %ymm0, %ymm7

# 128-bit forms clear bits 128..255
vmovdqu %ymm15, %ymm8
vpcmpeqb %xmm1, %xmm0, %xmm8
vmovdqu %ymm15, %ymm9
vpcmpeqw %xmm1, %xmm0, %xmm9
vmovdqu %ymm15, %ymm10
vpcmpeqd 32(%rsp), %xmm0, %xmm10
vmovdqu %ymm15, %ymm11
vpcmpeqq %xmm1, %xmm0, %xmm11
vpcmpeqd %ymm12, %ymm12, %ymm12

addq $0x100, %rsp
