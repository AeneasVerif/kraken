# Test loop, loope, loopne, and 32-bit counter forms (forward labels only)

# loop taken: rcx = 2 -> 1, jumps to .L1
movq $2, %rcx
loop .L1
movq $1, %rax
.L1:

# loop not taken: rcx = 1 -> 0, falls through
loop .L2
movq $2, %rbx
.L2:

# loope taken: rcx = 2 -> 1 and zf = 1 -> jumps to .L3
movq $0, %rdx
cmpq $0, %rdx
movq $2, %rcx
loope .L3
movq $3, %rdx
.L3:

# loope not taken when rcx = 1 -> 0 even with zf = 1
loope .L4
movq $4, %rsi
.L4:

# loope not taken when zf = 0 (rcx still decrements 2 -> 1)
cmpq $1, %rdx
movq $2, %rcx
loope .L5
movq $5, %rdi
.L5:
movq %rcx, %r12

# loopne taken: rcx = 2 -> 1 and zf = 0 -> jumps to .L6
movq $2, %rcx
loopne .L6
movq $6, %r8
.L6:

# loopne not taken when rcx = 1 -> 0 even with zf = 0
loopne .L7
movq $7, %r9
.L7:

# loopne not taken when zf = 1 (rcx still decrements 2 -> 1)
cmpq $0, %rdx
movq $2, %rcx
loopne .L8
movq $8, %r10
.L8:
movq %rcx, %r13

# 32-bit address size (loopl): clears upper 32 bits of rcx
movabsq $0x1234567800000002, %rcx
loopl .L9
movq $9, %r11
.L9:
movq %rcx, %r14

movabsq $0x1234567800000001, %rcx
addr32 loop .L10
movq $10, %r15
.L10:
movq %rcx, %rbp

# loopel and loopnel
cmpq $0, %rdx
movabsq $0xABCDEF0100000003, %rcx
loopel .L11
movq $11, %r8
.L11:
cmpq $1, %rdx
loopnel .L12
movq $12, %r11
.L12:

# loop with rcx = 0: rcx wraps to 0xffffffffffffffff and the jump is taken
movq $0, %rcx
loop .L13
movq $13, %rax
.L13:
