# Undefined flags: cf, pf, af, zf, sf, of
std

movq $5, %rdx
movq $123, %rax
movabsq $0x1234567890, %rbx
divq %rbx
movq %rax, %r8
movq %rdx, %r9

movabsq $0xdeadbeef00000003, %rdx
movabsq $0xcafebabe12345678, %rax
movabsq $0x3333333300010000, %rcx
divl %ecx
movq %rax, %r10
movq %rdx, %r11

movabsq $0x1111111111110012, %rdx
movabsq $0x2222222222223456, %rax
movw $0x1234, %si
divw %si
movq %rax, %r12
movq %rdx, %r13

movabsq $0x33333333333303e8, %rax
movb $7, %bl
divb %bl
movq %rax, %r14

movq $-2, %rdx
movq $-1, %rax
movq $-1, %rcx
divq %rcx
vmovq %rax, %xmm0
vmovq %rdx, %xmm1

movq $3, %rdx
movq $5, %rax
divq %rax
movq %rax, %rdi
movq %rdx, %rsi

movq $1000003, -8(%rsp)
movq $0, %rdx
movabsq $0x123456789abcdef, %rax
divq -8(%rsp)
movq %rax, %r15
movq %rdx, %rbp

movabsq $0x8000000000000000, %rbx
movq %rbx, -24(%rsp)
leaq -24(%rsp), %rdx
movq $42, %rax
divq (%rdx)
movq %rax, %rbx
movq %rdx, %rcx

movb $200, -16(%rsp)
movw $50000, %ax
divb -16(%rsp)
