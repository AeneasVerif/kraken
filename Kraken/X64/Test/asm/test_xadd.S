# xadd without lock: memory and register destinations, and the aliased form
# `xadd %r, %r` which leaves the sum.

movq $5, %rax
movq $7, -8(%rsp)
xaddq %rax, -8(%rsp)        # rax = 7, mem = 12
movq -8(%rsp), %rbx

movl $3, %ecx
movl $4, %edx
xaddl %ecx, %edx            # ecx = 4, edx = 7

movq $10, %rsi
xaddq %rsi, %rsi            # rsi = 20; flags from 10 + 10

movl $0x0102, %eax
xaddb %ah, %al              # al = 3, ah = 2 (one register, two bytes)

# The memory operand's base is the source: the address is the one rdi held
# before xadd wrote it. No stack address is left in a register, and `cmp`
# then sets the flags, which depended on the address.
movq $7, -16(%rsp)
leaq -16(%rsp), %rdi
xaddq %rdi, (%rdi)          # rdi = 7, mem = 7 + address
movq -16(%rsp), %r8
leaq -16(%rsp), %r9
subq %r9, %r8               # r8 = 7
movq $0, -16(%rsp)
xorl %r9d, %r9d
cmpq %r8, %r8
