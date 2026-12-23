subq $0x30, %rsp
movq $0x0102030405060708, %rax
movq %rax, 3(%rsp)

# 8-byte unaligned
movbeq 3(%rsp), %rbx

# 4-byte unaligned zero-extend
movq $0xffffffff00000000, %rcx
movbel 3(%rsp), %ecx

# 2-byte unaligned non-extend
movq $0xdeadbeef12340000, %rdx
movbew 3(%rsp), %dx

# stores do not trample adjacent bytes
movq $0xaabbccddeeff0011, %rax
movq %rax, 16(%rsp)
movq %rax, 24(%rsp)
movq %rax, 32(%rsp)
movq $0x1122334455667788, %rsi
movbeq %rsi, 16(%rsp)
movbel %esi, 24(%rsp)
movbew %si, 32(%rsp)
movq 16(%rsp), %r8
movq 24(%rsp), %r9
movq 32(%rsp), %r10

# x = *x and vice versa
leaq 3(%rsp), %r11
movbe (%r11), %r11

# flags to registers
movb $0x80, %dil
addb $0x80, %dil
movbe %r11d, 35(%rsp)
movbe 35(%rsp), %r12d
leaq 0x30(%rsp), %rsp
