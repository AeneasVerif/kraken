# Test: comisd sets ZF, PF and CF from the comparison of the low 64 bits of two operands and clear OF, SF
# and AF (set beforehand); less sets CF, equal sets ZF, unordered sets ZF, PF and CF

subq $0x40, %rsp

# 1 < 2: CF
movq $0x3ff0000000000000, %rax
movq %rax, %xmm0
movq $0x4000000000000000, %rax
movq %rax, %xmm1
movb $0x7f, %al
addb $1, %al
comisd %xmm1, %xmm0
setc %bl
setz %bh
setp %cl
sets %ch
seto %dl

# 2 > 1: no flags, from memory
movq $0x4000000000000000, %rax
movq %rax, %xmm2
movq $0x3ff0000000000000, %rax
movq %rax, %xmm3
movq %rax, 16(%rsp)
movb $0x7f, %al
addb $1, %al
comisd 16(%rsp), %xmm2
setc %dh
setz %sil
setp %dil
sets %r8b
seto %r9b

# +0 = -0: ZF
movq $0x0000000000000000, %rax
movq %rax, %xmm4
movq $0x8000000000000000, %rax
movq %rax, %xmm5
movb $0x7f, %al
addb $1, %al
comisd %xmm5, %xmm4
setc %r10b
setz %r11b
setp %r12b
sets %r13b
seto %r14b

# 1 and a signaling NaN (invalid is masked) are unordered: ZF, PF and CF, from memory
movq $0x3ff0000000000000, %rax
movq %rax, %xmm6
movq $0x7ff0000000000001, %rax
movq %rax, %xmm7
movq %rax, 16(%rsp)
movb $0x7f, %al
addb $1, %al
comisd 16(%rsp), %xmm6

# lea keeps the flags of the last comparison.
leaq 0x40(%rsp), %rsp
