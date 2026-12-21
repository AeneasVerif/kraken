# Undefined flags: of, sf, af, pf

xorq %rax, %rax
movabsq $0x8000000000000008, %rbx
btq $3, %rbx
setc %r8b
btq $4, %rbx
setc %r9b
movq $67, %rcx
btq %rcx, %rbx
setc %r10b
movq $-1, %rcx
bt %rcx, %rbx
setc %r11b

movabsq $0xFFFFFFFF00000001, %rdx
btl $0, %edx
setc %r12b
movl $33, %ecx
btl %ecx, %edx
setc %r13b

movabsq $0x1122334455678000, %rsi
btw $31, %si
setc %r14b
setz %dil
movw $16, %cx
btw %cx, %si
setc %r15b
setz %al

movq $0x46, %rbp
testq %rbp, %rbp
std
btq %rbp, %rbp
setc %cl
btq $0, %rbp
