# Undefined flags: sf, af, pf
# Test: BMI1 bextr extracts contiguous bits [start, start+len) (64-bit, 32-bit, mem, edge cases)

subq $0x20, %rsp
movq $0xfedcba9876543210, %rax
movq $0xdead0c08, %rbx
bextrq %rbx, %rax, %rcx

movq $0x00001038, %rbx
bextrq %rbx, %rax, %rdx
movq $0x0000ff00, %rbx
bextrq %rbx, %rax, %rsi
movq $0x00000840, %rbx
bextrq %rbx, %rax, %rdi

movq $0xffffffff00000000, %r8
movl $0x89abcdef, %eax
movl $0x00001004, %ebx
bextrl %ebx, %eax, %r8d

movq $0xffffffffffffffff, %r9
movl $0x00000820, %ebx
bextrl %ebx, %eax, %r9d

movq $0xffffffffffffffff, %r10
movq $0x00000004, %rbx
bextrq %rbx, %rsi, %r10

movq $0x0123456789abcdef, %rax
movq %rax, 3(%rsp)
movq $0x0000ffff, %rbx
movb $0x80, %r11b
addb $0x80, %r11b
bextrq %rbx, 3(%rsp), %r12
setc %r13b
setz %r14b
seto %r15b

movb $0x80, %r11b
addb $0x80, %r11b
movq $0x00000810, %rbx
bextr %rbx, 3(%rsp), %r11
leaq 0x20(%rsp), %rsp
