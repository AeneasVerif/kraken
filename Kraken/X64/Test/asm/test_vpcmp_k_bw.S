# Test: AVX-512BW opmask-destination vpcmp{eq,lt,le,neq,nlt,nle,gt}{,u}{b,w} across xmm/ymm/zmm and writemasks
# Requires: avx512f, avx512bw

subq $0x180, %rsp

# 64-byte source A at 0(%rsp) (covers 8-bit 0x7f/0x80/0xff/0x00 and 16-bit 0x7fff/0x8000/0xffff/0x0000 boundaries)
movq $0x00ff80807f80807f, %rax
movq %rax, 0(%rsp)
movq $0x80007fff010200ff, %rax
movq %rax, 8(%rsp)
movq $0x0000ffff80008000, %rax
movq %rax, 16(%rsp)
movq $0x1234fffe7ffe8001, %rax
movq %rax, 24(%rsp)
movq $0xfedcba9876543210, %rax
movq %rax, 32(%rsp)
movq $0x0123456789abcdef, %rax
movq %rax, 40(%rsp)
movq $0x807f00ff01007fff, %rax
movq %rax, 48(%rsp)
movq $0x7fff8000ffff0000, %rax
movq %rax, 56(%rsp)

# 64-byte source B at 64(%rsp)
movq $0xff00807f807f7f80, %rax
movq %rax, 64(%rsp)
movq $0x7fff80000201ff00, %rax
movq %rax, 72(%rsp)
movq $0xffff000080008000, %rax
movq %rax, 80(%rsp)
movq $0x1234ffff7fff8000, %rax
movq %rax, 88(%rsp)
movq $0x0123456789abcdef, %rax
movq %rax, 96(%rsp)
movq $0xfedcba9876543210, %rax
movq %rax, 104(%rsp)
movq $0x7f80ff0001008000, %rax
movq %rax, 112(%rsp)
movq $0x80007fff0000ffff, %rax
movq %rax, 120(%rsp)

vmovdqu32 0(%rsp), %zmm0
vmovdqu32 64(%rsp), %zmm1

movq $0x0ff0c33c9669a5c3, %rax
kmovq %rax, %k1
movq $0xf00f3cc369965a3c, %rax
kmovq %rax, %k2
movq $0xffffffffffffffff, %r15

# All 6 signed 8-bit predicates (512-bit -> full 64 mask bits)
vpcmpeqb %zmm1, %zmm0, %k3
kmovq %k3, 128(%rsp)
vpcmpltb %zmm1, %zmm0, %k3
kmovq %k3, 136(%rsp)
vpcmpleb %zmm1, %zmm0, %k3
kmovq %k3, 144(%rsp)
vpcmpneqb %zmm1, %zmm0, %k3
kmovq %k3, 152(%rsp)
vpcmpnltb %zmm1, %zmm0, %k3
kmovq %k3, 160(%rsp)
vpcmpgtb %zmm1, %zmm0, %k3
kmovq %k3, 168(%rsp)
vpcmpgtb %zmm0, %zmm1, %k3
kmovq %k3, 176(%rsp)

# All 6 unsigned 8-bit predicates (512-bit -> full 64 mask bits)
vpcmpequb %zmm1, %zmm0, %k3
kmovq %k3, 184(%rsp)
vpcmpltub %zmm1, %zmm0, %k3
kmovq %k3, 192(%rsp)
vpcmpleub %zmm1, %zmm0, %k3
kmovq %k3, 200(%rsp)
vpcmpnequb %zmm1, %zmm0, %k3
kmovq %k3, 208(%rsp)
vpcmpnltub %zmm1, %zmm0, %k3
kmovq %k3, 216(%rsp)
vpcmpnleub %zmm1, %zmm0, %k3
kmovq %k3, 224(%rsp)

# Additional 8-bit masked / unaligned memory / self-masked checks (pre-filled with all ones)
kmovq %r15, %k3
vpcmpltb 65(%rsp), %zmm0, %k3{%k1}
kmovq %k3, 232(%rsp)
kmovq %k2, %k3
vpcmpequb %ymm1, %ymm0, %k3{%k3}
kmovq %k3, 240(%rsp)
kmovq %r15, %k3
vpcmpnltb %xmm1, %xmm0, %k3
kmovq %k3, 248(%rsp)

# All 6 signed 16-bit predicates + gt alias (512-bit -> 32 mask bits, upper 32 cleared)
kmovq %r15, %k3
vpcmpeqw %zmm1, %zmm0, %k3
kmovq %k3, 256(%rsp)
kmovq %r15, %k3
vpcmpltw %zmm1, %zmm0, %k3
kmovq %k3, 264(%rsp)
kmovq %r15, %k3
vpcmplew %zmm1, %zmm0, %k3
kmovq %k3, 272(%rsp)
kmovq %r15, %k3
vpcmpneqw %zmm1, %zmm0, %k3
kmovq %k3, 280(%rsp)
kmovq %r15, %k3
vpcmpnltw %zmm1, %zmm0, %k3
kmovq %k3, 288(%rsp)
kmovq %r15, %k3
vpcmpgtw %zmm1, %zmm0, %k3
kmovq %k3, 296(%rsp)
kmovq %r15, %k3
vpcmpgtw %zmm0, %zmm1, %k3
kmovq %k3, 304(%rsp)

# All 6 unsigned 16-bit predicates (512-bit -> 32 mask bits, upper 32 cleared)
kmovq %r15, %k3
vpcmpequw %zmm1, %zmm0, %k3
kmovq %k3, 312(%rsp)
kmovq %r15, %k3
vpcmpltuw %zmm1, %zmm0, %k3
kmovq %k3, 320(%rsp)
kmovq %r15, %k3
vpcmpleuw %zmm1, %zmm0, %k3
kmovq %k3, 328(%rsp)
kmovq %r15, %k3
vpcmpnequw %zmm1, %zmm0, %k3
kmovq %k3, 336(%rsp)
kmovq %r15, %k3
vpcmpnltuw %zmm1, %zmm0, %k3
kmovq %k3, 344(%rsp)
kmovq %r15, %k3
vpcmpnleuw %zmm1, %zmm0, %k3
kmovq %k3, 352(%rsp)

# Additional 16-bit masked / unaligned / ymm / xmm checks
kmovq %r15, %k3
vpcmplew 65(%rsp), %zmm0, %k3{%k2}
kmovq %k3, 360(%rsp)
kmovq %r15, %k3
vpcmpnleuw %ymm1, %ymm0, %k3{%k1}
kmovq %k3, 368(%rsp)
kmovq %r15, %k3
vpcmpltuw 65(%rsp), %xmm0, %k3
kmovq %k3, 376(%rsp)

# Pack all 32 saved 64-bit mask results into zmm20..zmm23
vmovdqu32 128(%rsp), %zmm20
vmovdqu32 192(%rsp), %zmm21
vmovdqu32 256(%rsp), %zmm22
vmovdqu32 320(%rsp), %zmm23

# Live final results in k0 and k3..k7 (all pre-filled with 0xffffffffffffffff)
kmovq %r15, %k0
kmovq %r15, %k3
kmovq %r15, %k4
kmovq %r15, %k5
kmovq %r15, %k6
kmovq %r15, %k7

vpcmpltub %zmm1, %zmm0, %k0
vpcmpleb 65(%rsp), %ymm0, %k3{%k1}
vpcmpnleub %xmm1, %xmm0, %k4{%k2}
vpcmpltw %zmm1, %zmm0, %k5{%k1}
vpcmpnequw 65(%rsp), %ymm0, %k6{%k2}
vpcmpnltuw %xmm1, %xmm0, %k7{%k1}

addq $0x180, %rsp
