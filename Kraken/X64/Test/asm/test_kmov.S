# Test: kmovb/kmovw/kmovd/kmovq move between opmask registers, general-purpose registers and memory, zero-extending
# Requires: avx512f, avx512bw, avx512dq

subq $0x40, %rsp
movq $0x8877665544332211, %rax
movq %rax, 0(%rsp)
kmovq %rax, %k1
kmovq %k1, %rbx
kmovd %k1, %ecx
kmovw %k1, %edx
kmovb %k1, %esi
kmovw %eax, %k2
kmovq %k2, %rdi
kmovd (%rsp), %k3
kmovq %k3, %r8
kmovq %k1, %k4
kmovb %k4, %k5
kmovq %k5, %r9
movq $-1, %r10
movq %r10, 8(%rsp)
kmovw %k1, 8(%rsp)
movq 8(%rsp), %r10
kmovb 1(%rsp), %k6
kmovq %k6, %r11

# Verify narrow kmov clears upper bits of both opmask and 64-bit GP destinations
movq $-1, %r13
kmovq %r13, %k0
movq $0xdeadbeefcafebabe, %rax
kmovw %eax, %k0
movq $-1, %r12
kmovw %k0, %r12d
movq $-1, %r14
kmovb %k0, %r14d
movq $-1, %r15
kmovd %k1, %r15d

addq $0x40, %rsp
