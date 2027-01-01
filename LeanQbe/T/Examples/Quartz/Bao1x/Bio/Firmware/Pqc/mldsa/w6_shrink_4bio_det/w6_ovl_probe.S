    .text
    .option norvc
    .balign 4
    .globl _start
_start:
    lui     x12, 1
    addi    x12, x12, -264
    lw      x13, 0(x12)
    lw      x14, 260(x12)
    beq     x10, x11, .Lskip
    mv      x16, x10
    mv      x16, x13
    mv      x16, x14
    addi    x15, zero, 250
.Lwait_host:
    addi    x15, x15, -1
    bne     x15, zero, .Lwait_host
.Lskip:
    lui     x1, 1
    addi    x1, x1, -328
    jalr    zero, x1, 0
    .balign 16
