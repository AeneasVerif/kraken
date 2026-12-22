# Undefined flags: of, sf, af, pf

pushq $-1
pushq $-1
movq $1, %rax
testq %rax, %rax

movl $37, %ecx
btrl %ecx, (%rsp)
setc %r8b
btrl $37, (%rsp)
setc %r9b

btrw $17, 1(%rsp)
setc %r10b
movw $-1, %cx
btrw %cx, 8(%rsp)
setc %r11b

btrq $63, (%rsp)
setc %r12b
movq $65, %rcx
btrq %rcx, (%rsp)

popq %rdi
popq %rsi
