/* W5-C w5_dz3_4487 3-Core Oblivious Danger-Zone Evaluator — Core 0 (Core 3 DISABLED!) */
    .text
    .option norvc
    .balign 4
    .globl _start
_start:
    lui     sp, 1
    addi    sp, sp, -2048
    addi    sp, sp, -288
.Lcmd_loop:
    .option rvc
    c.mv    x5, x16
    c.jal   barrier_3core
    .option norvc
    .option rvc
    c.mv    x17, x5
    c.nop
    .option norvc
    andi    x6, x5, 0xff
    srli    x5, x5, 8
    .option rvc
    c.swsp  x6, 0(sp)
    c.swsp  x5, 4(sp)
    .option norvc
    .option rvc
    c.jal   barrier_3core
    c.lwsp  x6, 0(sp)
    .option norvc
    beq     x6, zero, .Lcmd_load_u
    .option rvc
    c.li    x7, 1
    c.nop
    .option norvc
    beq     x6, x7, .Lcmd_load_c
    .option rvc
    c.li    x7, 2
    c.nop
    .option norvc
    beq     x6, x7, .Lcmd_load_slots
    .option rvc
    c.li    x7, 3
    c.nop
    .option norvc
    beq     x6, x7, .Lcmd_eval_dz
    .word   0x00000000
.Lcmd_load_u:
    .option rvc
    c.lwsp  x5, 4(sp)
    c.slli  x5, 9
    .option norvc
    lui     x10, 1
    addi    x10, x10, -2048
    .option rvc
    c.mv    x12, x10
    c.add   x12, x5
    c.j     .Lbcast_loop
    c.nop
    .option norvc
.Lcmd_load_c:
    lw      x5, 4(sp)
    andi    x6, x5, 0xff
    srli    x7, x5, 8
    .option rvc
    c.swsp  x6, 12(sp)
    c.swsp  x7, 16(sp)
    .option norvc
    addi    x10, sp, 40
    addi    x12, x10, 64
.Lbcast_loop:
    .option rvc
    c.mv    x8, x16
    c.mv    x17, x8
    c.sw    x8, 0(x10)
    c.addi  x10, 4
    .option norvc
    bne     x10, x12, .Lbcast_loop
    .option rvc
    c.jal   barrier_3core
    c.j     .Lcmd_loop
    .option norvc
.Lcmd_load_slots:
    .option rvc
    c.lwsp  x5, 4(sp)
    c.slli  x5, 3
    .option norvc
    addi    x10, sp, 104
    .option rvc
    c.mv    x12, x10
    c.add   x12, x5
    .option norvc
.Lslots_loop:
    .option rvc
    c.mv    x8, x16
    c.sw    x8, 0(x10)
    c.addi  x10, 4
    c.nop
    .option norvc
    bne     x10, x12, .Lslots_loop
    .option rvc
    c.jal   barrier_3core
    c.j     .Lcmd_loop
    .option norvc
.Lcmd_eval_dz:
    .option rvc
    c.mv    x7, x31
    c.swsp  x7, 8(sp)
    .option norvc
    lw      x5, 4(sp)
    srli    x6, x5, 16
    srli    x6, x6, 4
    slli    x5, x5, 12
    srli    x5, x5, 12
    .option rvc
    c.mv    x7, x5
    c.addi  x7, -1
    c.mv    x8, x5
    c.add   x8, x7
    c.swsp  x7, 24(sp)
    c.swsp  x8, 28(sp)
    c.li    x7, 1
    c.swsp  x7, 4(sp)
    c.swsp  x6, 0(sp)
    c.nop
    .option norvc
    .option rvc
    c.li    x7, 1
    c.nop
    .option norvc
    beq     x6, x7, .Lm_65
    .option rvc
    c.li    x7, 2
    c.nop
    .option norvc
    beq     x6, x7, .Lm_66
    addi    x15, sp, 104
    .option rvc
    c.jal   eval_batch_5
    c.nop
    .option norvc
    addi    x15, sp, 144
    .option rvc
    c.jal   eval_batch_4
    c.lwsp  x6, 0(sp)
    .option norvc
    beq     x6, zero, .Leval_reduce
    addi    x15, sp, 176
    .option rvc
    c.jal   eval_batch_4
    c.j     .Leval_reduce
    .option norvc
.Lm_65:
    addi    x15, sp, 104
    .option rvc
    c.jal   eval_batch_6
    c.nop
    .option norvc
    addi    x15, sp, 152
    .option rvc
    c.jal   eval_batch_5
    c.j     .Leval_reduce
    .option norvc
.Lm_66:
    addi    x15, sp, 104
    .option rvc
    c.jal   eval_batch_6
    c.nop
    .option norvc
    addi    x15, sp, 152
    .option rvc
    c.jal   eval_batch_6
    c.j     .Leval_reduce
    .option norvc
.Leval_reduce:
    .option rvc
    c.jal   barrier_3core
    c.lwsp  x8, 4(sp)
    .option norvc
    .option rvc
    c.mv    x9, x17
    c.and   x8, x9
    c.jal   barrier_3core
    c.mv    x5, x31
    c.lwsp  x6, 8(sp)
    c.nop
    .option norvc
    sub     x5, x5, x6
    .option rvc
    c.mv    x19, x8
    c.mv    x19, x5
    c.j     .Lcmd_loop
    c.nop
    .option norvc
    .balign 4
barrier_3core:
    .option rvc
    c.li    x14, 2
    c.mv    x27, x14
    c.mv    x14, x30
    c.nop
    .option norvc
    addi    x14, zero, 0x23
    .option rvc
    c.mv    x29, x14
    c.li    x14, 4
    c.mv    x28, x14
    c.li    x14, 16
    c.mv    x27, x14
    c.mv    x14, x30
    c.li    x14, 0x1c
    c.mv    x29, x14
    .option norvc
    addi    x14, zero, 32
    .option rvc
    c.mv    x28, x14
    c.jr    ra
    .option norvc
    .balign 4
eval_batch_6:
    .option rvc
    c.swsp  ra, 32(sp)
    c.nop
    .option norvc
    lw      x3, 0(x15)
    lw      x9, 4(x15)
    lw      x4, 8(x15)
    lw      x10, 12(x15)
    .option rvc
    c.addi  x15, 16
    c.nop
    .option norvc
    lw      x5, 0(x15)
    lw      x11, 4(x15)
    lw      x6, 8(x15)
    lw      x12, 12(x15)
    .option rvc
    c.addi  x15, 16
    c.nop
    .option norvc
    lw      x7, 0(x15)
    lw      x13, 4(x15)
    lw      x8, 8(x15)
    lw      x14, 12(x15)
    addi    x15, sp, 40
    .option rvc
    c.lwsp  x26, 12(sp)
    c.add   x26, x15
    .option norvc
    beq     x15, x26, .Leval_batch_6_neg_setup
.Leval_batch_6_pos:
    lbu     x1, 0(x15)
    addi    x15, x15, 1
    sub     x27, x3, x1
    lb      x27, 0(x27)
    add     x9, x9, x27
    sub     x27, x4, x1
    lb      x27, 0(x27)
    add     x10, x10, x27
    sub     x27, x5, x1
    lb      x27, 0(x27)
    add     x11, x11, x27
    sub     x27, x6, x1
    lb      x27, 0(x27)
    add     x12, x12, x27
    sub     x27, x7, x1
    lb      x27, 0(x27)
    add     x13, x13, x27
    sub     x27, x8, x1
    lb      x27, 0(x27)
    add     x14, x14, x27
    bne     x15, x26, .Leval_batch_6_pos
.Leval_batch_6_neg_setup:
    .option rvc
    c.lwsp  x26, 16(sp)
    c.add   x26, x15
    .option norvc
    beq     x15, x26, .Leval_batch_6_chk
.Leval_batch_6_neg:
    lbu     x1, 0(x15)
    addi    x15, x15, 1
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
    bne     x15, x26, .Leval_batch_6_neg
.Leval_batch_6_chk:
    .option rvc
    c.lwsp  x1, 24(sp)
    c.lwsp  x26, 28(sp)
    c.lwsp  x15, 4(sp)
    c.nop
    .option norvc
    add     x27, x9, x1
    sltu    x27, x27, x26
    and     x15, x15, x27
    add     x27, x10, x1
    sltu    x27, x27, x26
    and     x15, x15, x27
    add     x27, x11, x1
    sltu    x27, x27, x26
    and     x15, x15, x27
    add     x27, x12, x1
    sltu    x27, x27, x26
    and     x15, x15, x27
    add     x27, x13, x1
    sltu    x27, x27, x26
    and     x15, x15, x27
    add     x27, x14, x1
    sltu    x27, x27, x26
    and     x15, x15, x27
    .option rvc
    c.swsp  x15, 4(sp)
    c.lwsp  ra, 32(sp)
    c.jr    ra
    c.nop
    .option norvc
    .balign 4
eval_batch_5:
    .option rvc
    c.swsp  ra, 32(sp)
    c.nop
    .option norvc
    lw      x3, 0(x15)
    lw      x9, 4(x15)
    lw      x4, 8(x15)
    lw      x10, 12(x15)
    .option rvc
    c.addi  x15, 16
    c.nop
    .option norvc
    lw      x5, 0(x15)
    lw      x11, 4(x15)
    lw      x6, 8(x15)
    lw      x12, 12(x15)
    .option rvc
    c.addi  x15, 16
    c.nop
    .option norvc
    lw      x7, 0(x15)
    lw      x13, 4(x15)
    addi    x8, sp, 40
    .option rvc
    c.lwsp  x26, 12(sp)
    c.add   x26, x8
    .option norvc
    beq     x8, x26, .Leval_batch_5_neg_setup
.Leval_batch_5_pos:
    lbu     x1, 0(x8)
    sub     x14, x3, x1
    lb      x14, 0(x14)
    sub     x15, x4, x1
    lb      x15, 0(x15)
    .option rvc
    c.add   x9, x14
    c.add   x10, x15
    .option norvc
    sub     x14, x5, x1
    lb      x14, 0(x14)
    sub     x15, x6, x1
    lb      x15, 0(x15)
    .option rvc
    c.add   x11, x14
    c.add   x12, x15
    .option norvc
    sub     x14, x7, x1
    lb      x14, 0(x14)
    .option rvc
    c.add   x13, x14
    c.addi  x8, 1
    .option norvc
    bne     x8, x26, .Leval_batch_5_pos
.Leval_batch_5_neg_setup:
    .option rvc
    c.lwsp  x26, 16(sp)
    c.add   x26, x8
    .option norvc
    beq     x8, x26, .Leval_batch_5_chk
.Leval_batch_5_neg:
    lbu     x1, 0(x8)
    sub     x14, x3, x1
    lb      x14, 0(x14)
    sub     x15, x4, x1
    lb      x15, 0(x15)
    .option rvc
    c.sub   x9, x14
    c.sub   x10, x15
    .option norvc
    sub     x14, x5, x1
    lb      x14, 0(x14)
    sub     x15, x6, x1
    lb      x15, 0(x15)
    .option rvc
    c.sub   x11, x14
    c.sub   x12, x15
    .option norvc
    sub     x14, x7, x1
    lb      x14, 0(x14)
    .option rvc
    c.sub   x13, x14
    c.addi  x8, 1
    .option norvc
    bne     x8, x26, .Leval_batch_5_neg
.Leval_batch_5_chk:
    .option rvc
    c.li    x14, 0
    c.j     .Leval_batch_6_chk
    .option norvc
    .balign 4
eval_batch_4:
    .option rvc
    c.swsp  ra, 32(sp)
    c.nop
    .option norvc
    lw      x3, 0(x15)
    lw      x9, 4(x15)
    lw      x4, 8(x15)
    lw      x10, 12(x15)
    .option rvc
    c.addi  x15, 16
    c.nop
    .option norvc
    lw      x5, 0(x15)
    lw      x11, 4(x15)
    lw      x6, 8(x15)
    lw      x12, 12(x15)
    addi    x8, sp, 40
    .option rvc
    c.lwsp  x26, 12(sp)
    c.add   x26, x8
    .option norvc
    beq     x8, x26, .Leval_batch_4_neg_setup
.Leval_batch_4_pos:
    lbu     x1, 0(x8)
    addi    x8, x8, 1
    sub     x14, x3, x1
    lb      x14, 0(x14)
    sub     x15, x4, x1
    lb      x15, 0(x15)
    .option rvc
    c.add   x9, x14
    c.add   x10, x15
    .option norvc
    sub     x14, x5, x1
    lb      x14, 0(x14)
    sub     x15, x6, x1
    lb      x15, 0(x15)
    .option rvc
    c.add   x11, x14
    c.add   x12, x15
    .option norvc
    bne     x8, x26, .Leval_batch_4_pos
.Leval_batch_4_neg_setup:
    .option rvc
    c.lwsp  x26, 16(sp)
    c.add   x26, x8
    .option norvc
    beq     x8, x26, .Leval_batch_4_chk
.Leval_batch_4_neg:
    lbu     x1, 0(x8)
    addi    x8, x8, 1
    sub     x14, x3, x1
    lb      x14, 0(x14)
    sub     x15, x4, x1
    lb      x15, 0(x15)
    .option rvc
    c.sub   x9, x14
    c.sub   x10, x15
    .option norvc
    sub     x14, x5, x1
    lb      x14, 0(x14)
    sub     x15, x6, x1
    lb      x15, 0(x15)
    .option rvc
    c.sub   x11, x14
    c.sub   x12, x15
    .option norvc
    bne     x8, x26, .Leval_batch_4_neg
.Leval_batch_4_chk:
    .option rvc
    c.li    x13, 0
    c.li    x14, 0
    c.j     .Leval_batch_6_chk
    c.nop
    .option norvc
