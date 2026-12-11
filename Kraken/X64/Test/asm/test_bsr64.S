# Undefined flags: cf, pf, af, sf, of

movq $0x0123456789abcdef, %rcx
movq $0, %rdx
bsrq %rdx, %rcx
setz %r8b

movq $1, %r9
bsrq %r9, %r10
setz %r11b

movq $0x8000000000000001, %rax
bsrq %rax, %rax
setz %r12b

movq $0x1010, %r13
bsrq %r13, %r14
setz %r15b

std
bsrq %rdx, %rdx
