# Undefined flags: af, pf
# Test: BMI1 blsi computes (-src) & src (64-bit, 32-bit zero-extending, memory, CF=(src!=0))

subq $0x20, %rsp
movq $0, 16(%rsp)

movb $0x80, %cl
addb $0x80, %cl
movq $0, %rax
blsiq %rax, %rdx
setc 16(%rsp)
setz 17(%rsp)
sets 18(%rsp)
seto 19(%rsp)

movq $0x1234000000000060, %rax
blsiq %rax, %rsi

movq $0xffffffff00000000, %rdi
movl $0x80000000, %eax
movb $0x80, %cl
addb $0x80, %cl
blsil %eax, %edi
setc 20(%rsp)
setz 21(%rsp)
sets 22(%rsp)
seto 23(%rsp)
movq 16(%rsp), %r8

movq $0x8000000000000000, %rax
movq %rax, 3(%rsp)
movb $0x80, %cl
addb $0x80, %cl
blsi 3(%rsp), %r12
leaq 0x20(%rsp), %rsp
