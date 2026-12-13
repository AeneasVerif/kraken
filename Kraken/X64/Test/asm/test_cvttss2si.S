# Test: cvttss2si converts the low 32 bits of the source to a signed 32- or 64-bit integer, truncating;
# NaN, infinity and out-of-range values give the integer indefinite value 0x80...0; a 32-bit
# destination clears bits 32 to 63 of its register

subq $0x40, %rsp

# 2.875f truncates to 2
movq $0x0000000040380000, %rax
movq %rax, %xmm0
movq $-1, %rbx
cvttss2si %xmm0, %ebx

# -2.875f truncates to -2, from memory
movq $0x00000000c0380000, %rax
movq %rax, %xmm1
movq $-1, %rcx
movq %rax, 16(%rsp)
cvttss2si 16(%rsp), %ecx

# 2^31 is out of range: 0x80000000
movq $0x000000004f000000, %rax
movq %rax, %xmm2
movq $-1, %rdx
cvttss2si %xmm2, %edx

# -2^31 is in range: 0x80000000
movq $0x00000000cf000000, %rax
movq %rax, %xmm3
movq $-1, %rsi
cvttss2si %xmm3, %esi

# a NaN: 0x80000000, from memory
movq $0x000000007fc00000, %rax
movq %rax, %xmm4
movq $-1, %rdi
movq %rax, 16(%rsp)
cvttss2si 16(%rsp), %edi

# the float below 2^31 is 2147483520
movq $0x000000004effffff, %rax
movq %rax, %xmm5
movq $-1, %r8
cvttss2si %xmm5, %r8

# 2^63 is out of range: 0x8000000000000000
movq $0x000000005f000000, %rax
movq %rax, %xmm6
movq $-1, %r9
cvttss2si %xmm6, %r9

# the float below 2^63, from memory
movq $0x000000005effffff, %rax
movq %rax, %xmm7
movq $-1, %r10
movq %rax, 16(%rsp)
cvttss2si 16(%rsp), %r10

# -inf: 0x8000000000000000
movq $0x00000000ff800000, %rax
movq %rax, %xmm8
movq $-1, %r11
cvttss2si %xmm8, %r11

addq $0x40, %rsp
