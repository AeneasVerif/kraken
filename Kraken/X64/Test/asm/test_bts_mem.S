# Undefined flags: of, sf, af, pf

pushq $0
pushq $0
xorq %rax, %rax
std

movl $37, %ecx
btsl %ecx, (%rsp)
setc %r8b
btsl $37, (%rsp)
setc %r9b

btsw $17, 1(%rsp)
setc %r10b
movw $-1, %cx
btsw %cx, 8(%rsp)
setc %r11b

btsq $63, (%rsp)
setc %r12b
movq $65, %rcx
btsq %rcx, (%rsp)

popq %rdi
popq %rsi
