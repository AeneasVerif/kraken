# Undefined flags: af
# Test: .byte 0x3e (DS / branch-taken hint prefix) before jnz

movq $1, %rax
testq %rax, %rax
.byte 0x3e
jnz taken
movq $99, %rbx
taken:
movq $0, %rcx
testq %rcx, %rcx
.byte 0x3e
jnz not_taken
movq $42, %rdx
not_taken:
