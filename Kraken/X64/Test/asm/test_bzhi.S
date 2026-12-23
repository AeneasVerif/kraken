# Undefined flags: af, pf
# Test: BMI2 bzhi zeroes high bits starting at idx[7:0] (64-bit, 32-bit, mem, saturation/CF)

subq $0x28, %rsp
movq $0, 16(%rsp)
movq $0, 24(%rsp)

movq $0xfedcba9876543210, %rax
movq $12, %rbx
bzhiq %rbx, %rax, %rcx

movb $0x80, %dl
addb $0x80, %dl
movq $0x100, %rbx
bzhiq %rbx, %rax, %rsi
setc 16(%rsp)
setz 17(%rsp)
sets 18(%rsp)
seto 19(%rsp)

movq $0xffffffff00000000, %rdi
movl $0x80000001, %eax
movl $31, %ebx
bzhil %ebx, %eax, %edi
setc 20(%rsp)
setz 21(%rsp)
sets 22(%rsp)
seto 23(%rsp)
movq 16(%rsp), %r8

movq $0xffffffff00000000, %r12
movl $32, %ebx
bzhil %ebx, %eax, %r12d
setc 24(%rsp)
setz 25(%rsp)
sets 26(%rsp)
seto 27(%rsp)
movq 24(%rsp), %r9

movq $0x8000000000000000, %rax
movq %rax, 3(%rsp)
movq $63, %rbx
bzhiq %rbx, 3(%rsp), %r13
movq $64, %rbx
bzhiq %rbx, 3(%rsp), %r14

movb $0x80, %dl
addb $0x80, %dl
movq $255, %rbx
bzhi %rbx, 3(%rsp), %r15
leaq 0x28(%rsp), %rsp
