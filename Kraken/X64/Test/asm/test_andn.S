# Undefined flags: af, pf
# Test: BMI1 andn computes (~src1) & src2 (64-bit, 32-bit zero-extending, memory, flags)

subq $0x20, %rsp
movq $0, 16(%rsp)

movq $0xf0f0f0f000ff00ff, %rax
movq $0xff00ff000f0f0f0f, %rbx
movb $0x80, %cl
addb $0x80, %cl
andnq %rbx, %rax, %rdx
setc 16(%rsp)
setz 17(%rsp)
sets 18(%rsp)
seto 19(%rsp)

movq $0xffffffff00000000, %rsi
movl $0x00ff00ff, %eax
movl $0x8f0f0f0f, %ebx
andnl %ebx, %eax, %esi
setc 20(%rsp)
setz 21(%rsp)
sets 22(%rsp)
seto 23(%rsp)
movq 16(%rsp), %r8

movq $0x123456789abcdef0, %rax
movq %rax, 3(%rsp)
movq $0x0f0f0f0f0f0f0f0f, %rdi
andnq 3(%rsp), %rdi, %rdi

movb $0x80, %cl
addb $0x80, %cl
movq $0xffffffffffffffff, %rax
andn 3(%rsp), %rax, %r12
leaq 0x20(%rsp), %rsp
