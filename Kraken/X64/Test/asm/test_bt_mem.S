# Undefined flags: of, sf, af, pf

pushq $2
movabsq $0x8002802000000101, %rax
pushq %rax
movq $0, -8(%rsp)
xorq %rax, %rax
std

btl $37, (%rsp)
setc %r8b
movl $37, %ecx
btl %ecx, (%rsp)
setc %r9b
btl $232, (%rsp)
setc %r10b

btq $65, (%rsp)
setc %r11b
movq $65, %rcx
btq %rcx, (%rsp)
setc %r12b

movl $-1, %ecx
btl %ecx, 8(%rsp)
setc %r13b
movq $-64, %rcx
btq %rcx, 8(%rsp)
setc %r14b
movq $0xFFE5, %rcx
btw %cx, 8(%rsp)
setc %r15b
movw $-31, %cx
btw %cx, 8(%rsp)
setc %bl

btw $21, 4(%rsp)
setc %dl

movabsq $0xFFFFFFFF00000025, %rcx
btl %ecx, (%rsp)
setc %al
movabsq $0x12345678FFFF0025, %rcx
btw %cx, (%rsp)

popq %rdi
popq %rsi
