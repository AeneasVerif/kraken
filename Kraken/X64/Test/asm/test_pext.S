# Test: BMI2 pext extracts bits of src at set positions of mask without affecting flags

subq $0x20, %rsp
movl $0x12345678, %eax
movl $0xff00fff0, %ebx
movq $0xffffffff00000000, %rcx
pextl %ebx, %eax, %ecx

movq $0xfedcba9876543210, %rax
movq $0, %rbx
pextq %rbx, %rax, %rdx
movq $0xffffffffffffffff, %rbx
pextq %rbx, %rax, %rsi

movq $0x5555555555555555, %rbx
movq %rbx, 3(%rsp)
movb $0x80, %r8b
addb $0x80, %r8b
pextq 3(%rsp), %rax, %rdi
movq $0x8000000000000001, %rbx
movq %rbx, 11(%rsp)
pext 11(%rsp), %rax, %r9
leaq 0x20(%rsp), %rsp
