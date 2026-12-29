    .text
    .option norvc
    .balign 4
    .globl _start
_start:
    lui x11, 1
    addi x11, x11, -2048
    sw x10, 0(x11)
    .word 0
