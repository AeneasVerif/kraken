# Undefined flags: cf, pf, af, zf, sf, of
std

movq $-1000000007, %rax
movq $-1, %rdx
movq $10, %rbx
idivq %rbx
movq %rax, %r8
movq %rdx, %r9

movq $1, %rdx
movq $-5, %rax
idivq %rax
movq %rax, %r10
movq %rdx, %r11

movabsq $0x12345678ffffffff, %rdx
movabsq $0x9abcdef000000000, %rax
movl $2, %ecx
idivl %ecx
movq %rax, %r12
movq %rdx, %r13

movabsq $0x111111111111ffff, %rdx
movabsq $0x2222222222228ad0, %rax
movw $-7, %si
idivw %si
movq %rax, %r14
movq %rdx, %r15

movw $-100, %ax
movb $7, %bl
idivb %bl
movq %rax, %rdi

movb $2, -8(%rsp)
movw $-256, %ax
idivb -8(%rsp)
movq %rax, %rbp

movq $-1, %rdx
movabsq $0x8000000000000000, %rax
movq $1, %rcx
idivq %rcx
vmovq %rax, %xmm0
vmovq %rdx, %xmm1

movl $0, %edx
movl $0x7fffffff, %eax
movl $1, %ecx
idivl %ecx
vmovq %rax, %xmm2
vmovq %rdx, %xmm3

movw $-257, %ax
movb $2, %cl
idivb %cl
vmovq %rax, %xmm4

movq $-1, %rdx
movq $-7, %rax
movq $2, %rcx
idivq %rcx
vmovq %rax, %xmm5
vmovq %rdx, %xmm6

movq $0, %rdx
movq $7, %rax
movq $-2, %rcx
idivq %rcx
vmovq %rax, %xmm7
vmovq %rdx, %xmm8

movl $2, -16(%rsp)
movl $-1, %edx
movl $-7, %eax
idivl -16(%rsp)
movq %rax, %rbx
movq %rdx, %rcx

movw $-100, %ax
idivb %ah
movq %rax, %rsi

movq $-1, %rdx
movq $-100, %rax
idivq %rdx
