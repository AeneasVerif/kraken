# Undefined flags: cf, of, sf, pf, af

movabsq $0x0010000000000080, %rax
movq $0xff, %r12
bsfq %rax, %rbx
setz %r12b

movabsq $0x8000000000000000, %rax
bsfq %rax, %rcx

movq $1, %rax
bsfq %rax, %rdx

movabsq $0xFFFFFFFF00000000, %rsi
movl $0x00080400, %eax
bsfl %eax, %esi

movabsq $0xAABBCCDDEEFF0000, %rdi
movw $0x0240, %ax
bsfw %ax, %di

movq $0, %rax
movabsq $0x1122334455667788, %r9
movabsq $0x99AABBCCDDEEFF11, %r10
movabsq $0x123456789ABCDEF0, %r11
bsfq %rax, %r9
setz %r13b
bsfl %eax, %r10d
bsfw %ax, %r11w

movabsq $0x8000000000001000, %rbp
bsfq %rbp, %rbp

movabsq $0x0000001000000000, %rax
pushq %rax
bsfq (%rsp), %r8
popq %rax

movq $0, %rax
pushq %rax
movabsq $0xCAFEBABE12345678, %r14
bsfl (%rsp), %r14d
setz %r15b
popq %rax

std
movq $0x20, %rax
bsfq %rax, %rax
