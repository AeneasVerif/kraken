# Undefined flags: of, sf, af, pf

xorq %rax, %rax
movq $8, %rbx
btrq $3, %rbx
setc %r8b
movq $0x18, %rax
movq $67, %rcx
btr %rcx, %rax
setc %r9b
btrq $3, %rax
setc %r10b

movabsq $0xFFFFFFFF00000000, %rdx
btrl $0, %edx
setc %r11b

movabsq $0x112233445566FFFF, %rdi
btrw $31, %di
setc %r12b
setz %r13b

movq $0x46, %rbp
testq %rbp, %rbp
btrq %rbp, %rbp
setc %r14b

movabsq $0xFFFFFFFF00000002, %rsi
std
btrl $33, %esi
