# Test: vunpcklpd and vunpckhpd interleave qwords per 128-bit lane (128/256-bit, reg/mem, upper zeroing)

subq $0x100, %rsp
movq $0x1111111111111111, %rax
movq %rax, 1(%rsp)
movq $0x2222222222222222, %rax
movq %rax, 9(%rsp)
movq $0x3333333333333333, %rax
movq %rax, 17(%rsp)
movq $0x4444444444444444, %rax
movq %rax, 25(%rsp)

movq $0xaaaaaaaaaaaaaaaa, %rax
movq %rax, 33(%rsp)
movq $0xbbbbbbbbbbbbbbbb, %rax
movq %rax, 41(%rsp)
movq $0xcccccccccccccccc, %rax
movq %rax, 49(%rsp)
movq $0xdddddddddddddddd, %rax
movq %rax, 57(%rsp)

movq $0xffffffffffffffff, %rax
movq %rax, 96(%rsp)
movq %rax, 104(%rsp)
movq %rax, 112(%rsp)
movq %rax, 120(%rsp)

vmovupd 1(%rsp), %ymm0
vmovupd 33(%rsp), %ymm1

# 256-bit (in-lane per 128-bit half: [a0, b0, a2, b2] and [a1, b1, a3, b3])
vunpcklpd %ymm1, %ymm0, %ymm2
vunpckhpd %ymm1, %ymm0, %ymm3
vunpcklpd 33(%rsp), %ymm0, %ymm4
vunpckhpd 33(%rsp), %ymm0, %ymm5

# 128-bit forms clear bits [255:128]
vmovupd 96(%rsp), %ymm6
vunpcklpd %xmm1, %xmm0, %xmm6
vmovupd 96(%rsp), %ymm7
vunpckhpd 33(%rsp), %xmm0, %xmm7

addq $0x100, %rsp
