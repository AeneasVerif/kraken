# Undefined flags: of, sf, af, pf

xorq %rax, %rax
movq $8, %rbx
btsq $3, %rbx
setc %r8b
movq $68, %rcx
bts %rcx, %rbx
setc %r9b

movabsq $0xFFFFFFFF00000001, %rdx
btsl $0, %edx
setc %r10b
movabsq $0xFFFFFFFF00000000, %rsi
btsl $33, %esi
setc %r11b

movabsq $0x1122334455660000, %rdi
btsw $31, %di
setc %r12b
setz %r13b

movq $2, %rbp
testq %rbp, %rbp
std
btsq %rbp, %rbp
