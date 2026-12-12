# Test: vcvtsi2sd{l,q} and vcvttsd2si{l,q} (reg/mem, tie-to-even, truncation, boundaries, indefinite)

subq $0x100, %rsp
movl $-123456789, 0(%rsp)
movq $0x0020000000000001, %rax  # 2^53 + 1 (ties to even -> 2^53)
movq %rax, 8(%rsp)
movq $0x0020000000000003, %rax  # 2^53 + 3 (ties to even -> 2^53 + 4)
movq %rax, 16(%rsp)
movq $0x8000000000000000, %rax  # -2^63
movq %rax, 24(%rsp)
movq $0xdeadbeefcafebabe, %rax
movq %rax, 32(%rsp)
movq $0x123456789abcdef0, %rax
movq %rax, 40(%rsp)
# Doubles for vcvttsd2si
movq $0xc00e000000000000, %rax  # -3.75 -> -3
movq %rax, 48(%rsp)
movq $0x41dfffffffc00000, %rax  # 2^31 - 1 (exact i32 max)
movq %rax, 56(%rsp)
movq $0x41e0000000000000, %rax  # 2^31 (i32 overflow -> 0x80000000)
movq %rax, 64(%rsp)
movq $0xc3e0000000000000, %rax  # -2^63 (exact i64 min)
movq %rax, 72(%rsp)
movq $0x43dfffffffffffff, %rax  # 2^63 - 1024 (max representable < 2^63)
movq %rax, 80(%rsp)
movq $0x43e0000000000000, %rax  # 2^63 (i64 overflow -> intMin)
movq %rax, 88(%rsp)
movq $0x7ff8000000000001, %rax  # QNaN -> intMin
movq %rax, 96(%rsp)
movq $0x8000000000000000, %rax  # -0.0 -> 0
movq %rax, 104(%rsp)
movq $0xffffffffffffffff, %rax
movq %rax, 112(%rsp)
movq %rax, 120(%rsp)
movq %rax, 128(%rsp)
movq %rax, 136(%rsp)

vmovdqu 32(%rsp), %xmm0         # upper lane = 0x123456789abcdef0
vmovdqu 112(%rsp), %ymm1
vmovdqu 112(%rsp), %ymm2
vmovdqu 112(%rsp), %ymm3
vmovdqu 112(%rsp), %ymm4

# vcvtsi2sd (32-bit reg/mem, 64-bit reg/mem)
movl $42, %eax
vcvtsi2sd %eax, %xmm0, %xmm1
vcvtsi2sdl 0(%rsp), %xmm0, %xmm2
movq 8(%rsp), %rbx
vcvtsi2sd %rbx, %xmm0, %xmm3
vcvtsi2sdq 16(%rsp), %xmm0, %xmm4
vcvtsi2sdq 24(%rsp), %xmm0, %xmm5

# vcvttsd2si (32-bit zero-extends upper 32 bits of GPR!)
movq $0xffffffffffffffff, %r8
vmovq 48(%rsp), %xmm6           # -3.75
vcvttsd2si %xmm6, %r8d          # 0x00000000fffffffd
movq $0xffffffffffffffff, %r9
vcvttsd2sil 56(%rsp), %r9d      # 0x000000007fffffff
movq $0xffffffffffffffff, %r10
vcvttsd2sil 64(%rsp), %r10d     # 0x0000000080000000 (overflow indefinite)
vcvttsd2siq 72(%rsp), %r11      # 0x8000000000000000 (-2^63)
vcvttsd2siq 80(%rsp), %r12      # 0x7ffffffffffffc00
vcvttsd2siq 88(%rsp), %r13      # 0x8000000000000000 (overflow indefinite)
vcvttsd2siq 96(%rsp), %r14      # 0x8000000000000000 (NaN indefinite)
vmovq 104(%rsp), %xmm7          # -0.0
vcvttsd2si %xmm7, %r15          # 0

addq $0x100, %rsp
