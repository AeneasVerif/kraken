/* W6-S4 Unified 1-Bio / Batch-3 / Batch-4 Danger-Zone Evaluator — Core 0 (FIFO=x16, EV_EMPTY=0x01000000) */
    .text
    .option rvc
    .balign 4
    .globl _start
_start:
    .option push
    .option norvc
    lui     sp, 1
    addi    sp, sp, -2048
    addi    sp, sp, -1184
    .option pop
    .balign 4
.Lcmd_loop:
    .option push
    .option norvc
    mv      x9, x16
    .option pop
    andi    x8, x9, 0xff
    .option push
    .option norvc
    srli    x9, x9, 8
    .option pop
    addi    x14, zero, 255
    beq     x8, x14, .Lcmd_halt
    mv      x14, x31
    sw      x14, 0(sp)
    beqz    x8, .Lcmd_load_u
    addi    x8, x8, -1
    beqz    x8, .Lcmd_load_c
    j       .Lcmd_eval_dz
.Lcmd_halt:
    .balign 4
    .word   0x00000000
.Lcmd_load_u:
    .option push
    .option norvc
    slli    x9, x9, 9
    .option pop
    addi    x10, zero, 1024
    .option push
    .option norvc
    mv      x12, x10
    .option pop
    add     x12, x12, x9
    j       .Lfifo_load_loop
.Lcmd_load_c:
    andi    x8, x9, 0xff
    srli    x9, x9, 8
    sw      x8, 8(sp)
    sw      x9, 12(sp)
    addi    x10, sp, 40
    addi    x12, x10, 64
    .balign 4
.Lfifo_load_loop:
    .option push
    .option norvc
    mv      x8, x16
    .option pop
    sw      x8, 0(x10)
    addi    x10, x10, 4
    bne     x10, x12, .Lfifo_load_loop
.Lcmd_done:
    mv      x10, x31
    lw      x11, 0(sp)
    sub     x10, x10, x11
    mv      x16, x10
.Lwait_fifo_empty:
    lui     x14, 0x01000
    mv      x27, x14
    mv      x15, x30
    j       .Lcmd_loop
.Lcmd_eval_dz:
    mv      x8, x9
    srli    x8, x8, 19
    sw      x8, 16(sp)
    slli    x9, x9, 13
    srli    x9, x9, 13
    mv      x11, x9
    addi    x11, x11, -1
    add     x12, x9, x11
    sw      x11, 24(sp)
    sw      x12, 28(sp)
    li      x11, 1
    sw      x11, 4(sp)
    .balign 4
.Leval_batch_lp:
    .option push
    .option norvc
    addi    x10, sp, 104
    .option pop
    addi    x12, x10, 48
.Lpop_slots:
    .option push
    .option norvc
    mv      x8, x16
    .option pop
    sw      x8, 0(x10)
    addi    x10, x10, 4
    bne     x10, x12, .Lpop_slots
    .option push
    .option norvc
    addi    x15, sp, 104
    .option pop
    jal     ra, eval_batch_6
    lw      x8, 16(sp)
    addi    x8, x8, -1
    sw      x8, 16(sp)
    bnez    x8, .Leval_batch_lp
    lw      x8, 4(sp)
    mv      x16, x8
    j       .Lcmd_done
    .balign 4
eval_batch_6:
    lw      x3, 0(x15)
    lw      x4, 8(x15)
    lw      x5, 16(x15)
    lw      x6, 24(x15)
    lw      x7, 32(x15)
    .option push
    .option norvc
    sw      ra, 32(sp)
    .option pop
    lw      x8, 40(x15)
    lw      x9, 4(x15)
    lw      x10, 12(x15)
    lw      x11, 20(x15)
    lw      x12, 28(x15)
    lw      x13, 36(x15)
    lw      x14, 44(x15)
    addi    x15, sp, 40
    lw      x26, 8(sp)
    add     x26, x26, x15
    beq     x15, x26, .Leb6_neg_setup
    .balign 4
.Leb6_pos:
    lbu     x1, 0(x15)
    .option push
    .option norvc
    addi    x15, x15, 1
    .option pop
    sub     x27, x3, x1
    lb      x27, 0(x27)
    .option push
    .option norvc
    add     x9, x9, x27
    .option pop
    sub     x27, x4, x1
    lb      x27, 0(x27)
    .option push
    .option norvc
    add     x10, x10, x27
    .option pop
    sub     x27, x5, x1
    lb      x27, 0(x27)
    .option push
    .option norvc
    add     x11, x11, x27
    .option pop
    sub     x27, x6, x1
    lb      x27, 0(x27)
    .option push
    .option norvc
    add     x12, x12, x27
    .option pop
    sub     x27, x7, x1
    lb      x27, 0(x27)
    .option push
    .option norvc
    add     x13, x13, x27
    .option pop
    sub     x27, x8, x1
    lb      x27, 0(x27)
    .option push
    .option norvc
    add     x14, x14, x27
    .option pop
    bne     x15, x26, .Leb6_pos
.Leb6_neg_setup:
    lw      x26, 12(sp)
    add     x26, x26, x15
    beq     x15, x26, .Leb6_chk
    .balign 4
.Leb6_neg:
    lbu     x1, 0(x15)
    .option push
    .option norvc
    addi    x15, x15, 1
    .option pop
    sub     x27, x3, x1
    lb      x27, 0(x27)
    sub     x9, x9, x27
    sub     x27, x4, x1
    lb      x27, 0(x27)
    sub     x10, x10, x27
    sub     x27, x5, x1
    lb      x27, 0(x27)
    sub     x11, x11, x27
    sub     x27, x6, x1
    lb      x27, 0(x27)
    sub     x12, x12, x27
    sub     x27, x7, x1
    lb      x27, 0(x27)
    sub     x13, x13, x27
    sub     x27, x8, x1
    lb      x27, 0(x27)
    sub     x14, x14, x27
    bne     x15, x26, .Leb6_neg
    .balign 4
.Leb6_chk:
    lw      x1, 24(sp)
    lw      x26, 28(sp)
    lw      x15, 4(sp)
    add     x9, x9, x1
    add     x10, x10, x1
    add     x11, x11, x1
    add     x12, x12, x1
    add     x13, x13, x1
    add     x14, x14, x1
    lw      ra, 32(sp)
    sltu    x8, x9, x26
    sltu    x9, x10, x26
    sltu    x10, x11, x26
    sltu    x11, x12, x26
    sltu    x12, x13, x26
    sltu    x13, x14, x26
    and     x15, x15, x8
    and     x15, x15, x9
    and     x15, x15, x10
    and     x15, x15, x11
    and     x15, x15, x12
    and     x15, x15, x13
    sw      x15, 4(sp)
    ret
