# cmpxchg without lock: success and failure on memory, the register form,
# and the 32-bit form's write to eax.

# Success on memory: destination takes the source, rax keeps its value.
movq $5, %rax
movq $5, -8(%rsp)
movq $9, %rbx
cmpxchgq %rbx, -8(%rsp)     # mem = 9, rax = 5, ZF = 1
movq -8(%rsp), %rcx

# Failure on memory: rax takes the destination, memory is unchanged.
movq $6, %rax
movq $11, %rdx
cmpxchgq %rdx, -8(%rsp)     # mem = 9, rax = 9, ZF = 0
movq -8(%rsp), %rsi

# Register destination.
movq $9, %rax
movq $9, %rdi
movq $1, %r8
cmpxchgq %r8, %rdi          # rdi = 1

# 32-bit success: what happens to the upper half of rax.
movq $-1, %rax
movl $-1, -16(%rsp)
movl $3, %r9d
cmpxchgl %r9d, -16(%rsp)    # mem = 3; ZF = 1
movl -16(%rsp), %r10d

# 32-bit failure, register destination: eax takes the destination, which
# clears the upper half of rax; the destination is not written, so its
# upper half stays.
movq $-1, %r11
movq $-2, %rax
movl $7, %r12d
cmpxchgl %r12d, %r11d       # rax = 0xffffffff, r11 = -1, ZF = 0

# Failure on memory whose base is the accumulator: the old value is stored
# back to the address rax held before cmpxchg wrote rax. `cmp` then sets the
# flags, which depended on the address.
movq $42, -24(%rsp)
leaq -24(%rsp), %rax
movq $1, %rbx
cmpxchgq %rbx, (%rax)       # fails; rax = 42, mem = 42
movq -24(%rsp), %r13
cmpq %r13, %rax
