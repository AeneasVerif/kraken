# Test: AVX-512 opmask-destination vpcmp{eq,lt,le,neq,nlt,nle,gt}{,u}{d,q} across xmm/ymm/zmm, writemasks, and broadcasts
# Requires: avx512f

subq $0x100, %rsp

# 64-byte source A at 0(%rsp) (16 dwords / 8 qwords with signed/unsigned boundary values)
movq $0x800000007fffffff, %rax
movq %rax, 0(%rsp)
movq $0x7fffffff80000000, %rax
movq %rax, 8(%rsp)
movq $0x00000000ffffffff, %rax
movq %rax, 16(%rsp)
movq $0x0000000500000000, %rax
movq %rax, 24(%rsp)
movq $0xfffffffe00000003, %rax
movq %rax, 32(%rsp)
movq $0x80000001ffffffff, %rax
movq %rax, 40(%rsp)
movq $0x1234567800000001, %rax
movq %rax, 48(%rsp)
movq $0x76543210deadbeef, %rax
movq %rax, 56(%rsp)

# 64-byte source B at 64(%rsp)
movq $0x7fffffff80000000, %rax
movq %rax, 64(%rsp)
movq $0x7fffffff80000000, %rax
movq %rax, 72(%rsp)
movq $0xffffffff00000000, %rax
movq %rax, 80(%rsp)
movq $0x0000000300000000, %rax
movq %rax, 88(%rsp)
movq $0xffffffff00000005, %rax
movq %rax, 96(%rsp)
movq $0x80000000fffffffe, %rax
movq %rax, 104(%rsp)
movq $0x1234567900000001, %rax
movq %rax, 112(%rsp)
movq $0xdeadbeef76543210, %rax
movq %rax, 120(%rsp)

# Source C / D for 64-bit signed/unsigned boundary lanes (zmm2 vs zmm3)
vmovdqu32 0(%rsp), %zmm0
vmovdqu32 64(%rsp), %zmm1
movq $0x7fffffffffffffff, %rax
movq %rax, 192(%rsp)
movq $0x8000000000000000, %rax
movq %rax, 200(%rsp)
movq $0x8000000000000000, %rax
movq %rax, 208(%rsp)
movq $0xffffffffffffffff, %rax
movq %rax, 216(%rsp)
movq $0x0000000000000000, %rax
movq %rax, 224(%rsp)
movq $0x0000000000000005, %rax
movq %rax, 232(%rsp)
movq $0xfffffffffffffffe, %rax
movq %rax, 240(%rsp)
movq $0x0000000000000001, %rax
movq %rax, 248(%rsp)
vmovdqu32 192(%rsp), %zmm2

movq $0x8000000000000000, %rax
movq %rax, 192(%rsp)
movq $0x7fffffffffffffff, %rax
movq %rax, 200(%rsp)
movq $0x8000000000000000, %rax
movq %rax, 208(%rsp)
movq $0x0000000000000000, %rax
movq %rax, 216(%rsp)
movq $0xffffffffffffffff, %rax
movq %rax, 224(%rsp)
movq $0x0000000000000005, %rax
movq %rax, 232(%rsp)
movq $0xffffffffffffffff, %rax
movq %rax, 240(%rsp)
movq $0x0000000000000000, %rax
movq %rax, 248(%rsp)
vmovdqu32 192(%rsp), %zmm3

movl $0x0000a55a, %eax
kmovw %eax, %k1
movl $0x00003c69, %eax
kmovw %eax, %k2
movl $0x0000ffff, %ebx

# All 6 signed 32-bit predicates (512-bit -> 16 mask bits)
vpcmpeqd %zmm1, %zmm0, %k3
kmovw %k3, 128(%rsp)
vpcmpltd %zmm1, %zmm0, %k3
kmovw %k3, 130(%rsp)
vpcmpled %zmm1, %zmm0, %k3
kmovw %k3, 132(%rsp)
vpcmpneqd %zmm1, %zmm0, %k3
kmovw %k3, 134(%rsp)
vpcmpnltd %zmm1, %zmm0, %k3
kmovw %k3, 136(%rsp)
vpcmpgtd %zmm1, %zmm0, %k3
kmovw %k3, 138(%rsp)
vpcmpgtd %zmm0, %zmm1, %k3
kmovw %k3, 140(%rsp)

# All 6 unsigned 32-bit predicates (512-bit -> 16 mask bits)
vpcmpequd %zmm1, %zmm0, %k3
kmovw %k3, 142(%rsp)
vpcmpltud %zmm1, %zmm0, %k3
kmovw %k3, 144(%rsp)
vpcmpleud %zmm1, %zmm0, %k3
kmovw %k3, 146(%rsp)
vpcmpnequd %zmm1, %zmm0, %k3
kmovw %k3, 148(%rsp)
vpcmpnltud %zmm1, %zmm0, %k3
kmovw %k3, 150(%rsp)
vpcmpnleud %zmm1, %zmm0, %k3
kmovw %k3, 152(%rsp)

# All 6 signed 64-bit predicates + gt alias (pre-filled with 0xffff to verify upper-bit zeroing)
kmovw %ebx, %k3
vpcmpeqq %zmm3, %zmm2, %k3
kmovw %k3, 154(%rsp)
kmovw %ebx, %k3
vpcmpltq %zmm3, %zmm2, %k3
kmovw %k3, 156(%rsp)
kmovw %ebx, %k3
vpcmpleq %zmm3, %zmm2, %k3
kmovw %k3, 158(%rsp)
kmovw %ebx, %k3
vpcmpneqq %zmm3, %zmm2, %k3
kmovw %k3, 160(%rsp)
kmovw %ebx, %k3
vpcmpnltq %zmm3, %zmm2, %k3
kmovw %k3, 162(%rsp)
kmovw %ebx, %k3
vpcmpgtq %zmm3, %zmm2, %k3
kmovw %k3, 164(%rsp)
kmovw %ebx, %k3
vpcmpgtq %zmm2, %zmm3, %k3
kmovw %k3, 166(%rsp)

# All 6 unsigned 64-bit predicates
kmovw %ebx, %k3
vpcmpequq %zmm3, %zmm2, %k3
kmovw %k3, 168(%rsp)
kmovw %ebx, %k3
vpcmpltuq %zmm3, %zmm2, %k3
kmovw %k3, 170(%rsp)
kmovw %ebx, %k3
vpcmpleuq %zmm3, %zmm2, %k3
kmovw %k3, 172(%rsp)
kmovw %ebx, %k3
vpcmpnequq %zmm3, %zmm2, %k3
kmovw %k3, 174(%rsp)
kmovw %ebx, %k3
vpcmpnltuq %zmm3, %zmm2, %k3
kmovw %k3, 176(%rsp)
kmovw %ebx, %k3
vpcmpnleuq %zmm3, %zmm2, %k3
kmovw %k3, 178(%rsp)

# Self-masked destination (kdst == mask) and ymm 64-bit broadcast
kmovw %k1, %k4
vpcmpgtd 64(%rsp){1to8}, %ymm0, %k4{%k4}
kmovw %k4, 180(%rsp)
kmovw %ebx, %k4
vpcmpltq 200(%rsp){1to4}, %ymm2, %k4{%k2}
kmovw %k4, 182(%rsp)
kmovw %ebx, %k4
vpcmpeqd 65(%rsp), %xmm0, %k4
kmovw %k4, 184(%rsp)
kmovw %ebx, %k4
vpcmpleuq 201(%rsp), %ymm2, %k4{%k1}
kmovw %k4, 186(%rsp)
movl $0, %eax
kmovw %eax, %k4
kmovw %k4, 188(%rsp)
kmovw %k4, 190(%rsp)

# Pack all 32 saved 16-bit mask results into zmm20
vmovdqu32 128(%rsp), %zmm20

# Live final results in k0 and k3..k7 (pre-filled with 0xffff to verify zeroing-masking & upper clearing)
kmovw %ebx, %k0
kmovw %ebx, %k3
kmovw %ebx, %k4
kmovw %ebx, %k5
kmovw %ebx, %k6
kmovw %ebx, %k7

vpcmpltd 65(%rsp){1to16}, %zmm0, %k0
vpcmpltud 64(%rsp){1to16}, %zmm0, %k3{%k1}
vpcmpleq 193(%rsp){1to8}, %zmm2, %k4{%k2}
vpcmpneqd 65(%rsp), %ymm0, %k5{%k1}
vpcmpnleud 64(%rsp){1to4}, %xmm0, %k6
vpcmpnltuq 200(%rsp){1to2}, %xmm2, %k7{%k2}

addq $0x100, %rsp
