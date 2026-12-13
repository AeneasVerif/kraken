# Test: cvttsd2si converts the low 64 bits of the source to a signed 32- or 64-bit integer, truncating;
# NaN, infinity and out-of-range values give the integer indefinite value 0x80...0; a 32-bit
# destination clears bits 32 to 63 of its register

subq $0x40, %rsp

# 2.875 truncates to 2
movq $0x4007000000000000, %rax
movq %rax, %xmm0
movq $-1, %rbx
cvttsd2si %xmm0, %ebx

# -2.875 truncates to -2, from memory
movq $0xc007000000000000, %rax
movq %rax, %xmm1
movq $-1, %rcx
movq %rax, 16(%rsp)
cvttsd2si 16(%rsp), %ecx

# the double below 2^31 truncates to 2^31 - 1
movq $0x41dfffffffffffff, %rax
movq %rax, %xmm2
movq $-1, %rdx
cvttsd2si %xmm2, %edx

# 2^31 is out of range: 0x80000000
movq $0x41e0000000000000, %rax
movq %rax, %xmm3
movq $-1, %rsi
cvttsd2si %xmm3, %esi

# -2^31 - 0.5 truncates to -2^31, from memory
movq $0xc1e0000000100000, %rax
movq %rax, %xmm4
movq $-1, %rdi
movq %rax, 16(%rsp)
cvttsd2si 16(%rsp), %edi

# -2^31 - 1 is out of range: 0x80000000
movq $0xc1e0000000200000, %rax
movq %rax, %xmm5
movq $-1, %r8
cvttsd2si %xmm5, %r8d

# a NaN: 0x80000000
movq $0x7ff8000000000000, %rax
movq %rax, %xmm6
movq $-1, %r9
cvttsd2si %xmm6, %r9d

# the double below 2^63, from memory
movq $0x43dfffffffffffff, %rax
movq %rax, %xmm7
movq $-1, %r10
movq %rax, 16(%rsp)
cvttsd2si 16(%rsp), %r10

# 2^63 is out of range: 0x8000000000000000
movq $0x43e0000000000000, %rax
movq %rax, %xmm8
movq $-1, %r11
cvttsd2si %xmm8, %r11

# -2^63 is in range: 0x8000000000000000
movq $0xc3e0000000000000, %rax
movq %rax, %xmm9
movq $-1, %r12
cvttsd2si %xmm9, %r12

# +inf: 0x8000000000000000, from memory
movq $0x7ff0000000000000, %rax
movq %rax, %xmm10
movq $-1, %r13
movq %rax, 16(%rsp)
cvttsd2si 16(%rsp), %r13

# -0.999... truncates to 0
movq $0xbfefffffffffffff, %rax
movq %rax, %xmm11
movq $-1, %r14
cvttsd2si %xmm11, %r14

addq $0x40, %rsp
