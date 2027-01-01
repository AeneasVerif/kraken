/* Wave-5 (W5-D) w6_dz_4487 Oblivious Danger-Zone Evaluator — Core 0 */
    .text
    .option norvc
    .balign 4
    .globl _start
_start:
    lui     x2, 1
    addi    x2, x2, -2048
    addi    x2, x2, -320
.Lcmd_loop:
    addi    x5, x16, 0
    .option rvc
    c.jal   barrier_4core
    c.mv    x17, x5
    .option norvc
    andi    x6, x5, 255
    srli    x5, x5, 8
    sw      x6, 0(x2)
    .option rvc
    c.swsp  x5, 4(sp)
    c.jal   barrier_4core
    c.lwsp  x10, 0(sp)
    c.beqz  x10, .Lcmd_load_u
    .option norvc
    .option rvc
    c.addi  x10, -1
    c.beqz  x10, .Lcmd_load_c
    .option norvc
    .option rvc
    c.addi  x10, -1
    c.beqz  x10, .Lcmd_load_slots
    .option norvc
    .option rvc
    c.addi  x10, -1
    c.beqz  x10, .Lcmd_eval_dz
    .option norvc
    .option rvc
    c.addi  x10, -1
    c.beqz  x10, .Lcmd_overlay
    .option norvc
    .balign 4
    .word   0x00000000
.Lcmd_overlay:
    lui     x1, 1
    addi    x1, x1, -328
    jalr    x0, x1, 0
.Lcmd_load_u:
    lw      x5, 4(x2)
    .option rvc
    c.slli  x5, 9
    c.lui   x10, 1
    .option norvc
    addi    x10, x10, -2048
    addi    x12, x10, 0
    .option rvc
    c.add   x12, x5
    c.j     .Lfifo_load_loop
    .option norvc
.Lcmd_load_c:
    lw      x5, 4(x2)
    andi    x6, x5, 255
    srli    x7, x5, 8
    sw      x6, 12(x2)
    .option rvc
    c.swsp  x7, 16(sp)
    c.addi4spn x10, sp, 40
    .option norvc
    addi    x12, x10, 64
    j       .Lfifo_load_loop
.Lcmd_load_slots:
    lw      x5, 4(x2)
    .option rvc
    c.slli  x5, 3
    c.addi4spn x10, sp, 104
    c.mv    x12, x10
    c.add   x12, x5
    .option norvc
.Lfifo_load_loop:
    addi    x8, x16, 0
    .option rvc
    c.sw    x8, 0(x10)
    c.addi  x10, 4
    .option norvc
    bne     x10, x12, .Lfifo_load_loop
    .option rvc
    c.jal   barrier_4core
    c.j     .Lcmd_loop
    .option norvc
.Lcmd_eval_dz:
    addi    x7, x31, 0
    .option rvc
    c.swsp  x7, 8(sp)
    c.lwsp  x5, 4(sp)
    .option norvc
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
    c.li    x7, 3
    .option norvc
    beq     x6, x7, .Lm_665
    .option rvc
    c.addi4spn x15, sp, 104
    c.jal   eval_batch_5
    c.lwsp  x6, 0(sp)
    c.addi4spn x15, sp, 144
    .option norvc
    beq     x6, zero, .Lm_tail4
    jal     ra, eval_batch_5
    .option rvc
    c.lwsp  x6, 0(sp)
    c.li    x7, 1
    .option norvc
    beq     x6, x7, .Leval_reduce
    addi    x15, x2, 184
.Lm_tail4:
    .option rvc
    c.jal   eval_batch_4
    c.j     .Leval_reduce
    .option norvc
.Lm_665:
    addi    x15, x2, 104
    .option rvc
    c.jal   eval_batch_6
    c.addi4spn x15, sp, 152
    c.jal   eval_batch_6
    c.addi4spn x15, sp, 200
    c.jal   eval_batch_5
    c.j     .Leval_reduce
    .option norvc
.Leval_reduce:
    jal     ra, barrier_4core
    .option rvc
    c.lwsp  x8, 4(sp)
    c.mv    x9, x17
    c.and   x8, x9
    c.jal   barrier_4core
    c.mv    x5, x31
    c.lwsp  x6, 8(sp)
    .option norvc
    sub     x5, x5, x6
    addi    x19, x8, 0
    .option rvc
    c.mv    x19, x5
    c.j     .Lcmd_loop
    .option norvc
    .balign 4
barrier_4core:
    addi    x14, x0, 4
    .option rvc
    c.mv    x27, x14
    c.mv    x14, x30
    .option norvc
    addi    x14, x0, 135
    addi    x29, x14, 0
    .option rvc
    c.li    x14, 8
    c.mv    x28, x14
    .option norvc
    addi    x14, x0, 64
    .option rvc
    c.mv    x27, x14
    c.mv    x14, x30
    .option norvc
    addi    x14, x0, 120
    addi    x29, x14, 0
    addi    x14, x0, 128
    .option rvc
    c.mv    x28, x14
    c.jr    x1
    .option norvc
    .balign 4
eval_batch_6:
    sw      x1, 32(x2)
    lw      x3, 0(x15)
    lw      x9, 4(x15)
    lw      x4, 8(x15)
    .option rvc
    c.lw    x10, 12(x15)
    c.addi  x15, 16
    .option norvc
    lw      x5, 0(x15)
    lw      x11, 4(x15)
    lw      x6, 8(x15)
    .option rvc
    c.lw    x12, 12(x15)
    c.addi  x15, 16
    .option norvc
    lw      x7, 0(x15)
    .option rvc
    c.lw    x13, 4(x15)
    c.lw    x8, 8(x15)
    c.lw    x14, 12(x15)
    c.addi4spn x15, sp, 40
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
    lw      x1, 24(x2)
    .option rvc
    c.lwsp  x26, 28(sp)
    c.lwsp  x15, 4(sp)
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
    sw      x15, 4(x2)
    .option rvc
    c.lwsp  x1, 32(sp)
    c.jr    x1
    .option norvc
    .balign 4
eval_batch_5:
    sw      x1, 32(x2)
    lw      x3, 0(x15)
    lw      x9, 4(x15)
    lw      x4, 8(x15)
    .option rvc
    c.lw    x10, 12(x15)
    c.addi  x15, 16
    .option norvc
    lw      x5, 0(x15)
    lw      x11, 4(x15)
    lw      x6, 8(x15)
    .option rvc
    c.lw    x12, 12(x15)
    c.addi  x15, 16
    .option norvc
    lw      x7, 0(x15)
    .option rvc
    c.lw    x13, 4(x15)
    c.addi4spn x8, sp, 40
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
    sw      x1, 32(x2)
    lw      x3, 0(x15)
    lw      x9, 4(x15)
    lw      x4, 8(x15)
    .option rvc
    c.lw    x10, 12(x15)
    c.addi  x15, 16
    .option norvc
    lw      x5, 0(x15)
    lw      x11, 4(x15)
    lw      x6, 8(x15)
    .option rvc
    c.addi4spn x8, sp, 40
    c.lw    x12, 12(x15)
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
    addi    x13, x0, 0
    .option rvc
    c.li    x14, 0
    c.j     .Leval_batch_6_chk
    .option norvc
