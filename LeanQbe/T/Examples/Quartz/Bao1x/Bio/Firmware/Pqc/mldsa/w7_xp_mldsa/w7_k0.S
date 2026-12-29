/* W6-S3 Shrunk BIO-Only Keccak Engine K0 (Core 0, FIFO=x16) */
    .text
    .option norvc
    .globl _start
    .balign 4
_start:
    lui     x2, 1
    addi    x2, x2, -1232
    sw      x0, 28(x2)
    .balign 4
.Lcmd_loop:
    .option rvc
    c.mv    x10, x16
    c.li    x12, 7
    .option norvc
    andi    x11, x10, 7
    beq     a1, a2, .Lhalt
    slli    x12, x10, 15
    srli    x12, x12, 18
    slli    x13, x10, 1
    .option rvc
    c.li    x14, 5
    c.srli  x13, 18
    .option norvc
    beq     a1, a4, .Lop_get_cyc
    srli    x14, x10, 24
    andi    x14, x14, 128
    .option rvc
    c.or    x14, x11
    c.swsp  x14, 8(sp)
    c.mv    x9, x12
    c.swsp  x13, 16(sp)
    c.li    x14, 17
    c.li    x15, 3
    .option norvc
    bne     a1, a5, 1f
    addi    x14, x0, 21
1:
    sw      x14, 4(x2)
    .option rvc
    c.mv    x10, x31
    c.swsp  x10, 0(sp)
    c.addi4spn x10, sp, 32
    c.addi4spn x11, sp, 232
    c.jal   .Lzero_range
    c.li    x10, -1
    c.swsp  x10, 36(sp)
    c.swsp  x10, 136(sp)
    c.swsp  x10, 40(sp)
    c.swsp  x10, 140(sp)
    c.swsp  x10, 64(sp)
    c.swsp  x10, 164(sp)
    c.swsp  x10, 80(sp)
    c.swsp  x10, 180(sp)
    c.swsp  x10, 100(sp)
    c.swsp  x10, 200(sp)
    c.swsp  x10, 112(sp)
    c.swsp  x10, 212(sp)
    .option norvc
.Labs_blk_init:
    .option rvc
    c.jal   .Lload_bi_masks
    c.lwsp  x7, 4(sp)
    .option norvc
    addi    x4, x2, 32
    .option rvc
    c.slli  x7, 2
    c.add   x7, x4
    .option norvc
    .balign 4
.Labs_full:
    addi    x15, x0, 8
    blt     s1, a5, .Labs_tail
    addi    x9, x9, -8
    .option rvc
    c.mv    x10, x16
    c.mv    x11, x16
    c.jal   to_bi_xor_tp
    c.addi  x4, 4
    .option norvc
    bne     tp, t2, .Labs_full
    .option rvc
    c.jal   keccak_f1600
    c.j     .Labs_blk_init
    .option norvc
.Labs_tail:
    .option rvc
    c.li    x10, 0
    c.li    x11, 0
    .option norvc
    slli    x6, x9, 3
    addi    x15, x0, 31
    sll     t1, a5, t1
    addi    x15, x0, 4
    blt     s1, a5, .Labs_lt4
    addi    x10, x16, 0
    beq     s1, a5, 1f
    addi    x11, x16, 0
1:
    xor     x11, x11, x6
    j       .Labs_pad_xor
.Labs_lt4:
    beq     x9, x0, 1f
    addi    x10, x16, 0
1:
    xor     x10, x10, x6
.Labs_pad_xor:
    jal     ra, to_bi_xor_tp
    lw      x15, 96(x7)
    lui     x5, 0x80000
    xor     x15, x15, x5
    sw      x15, 96(x7)
    lw      x11, 8(x2)
    .option rvc
    c.andi  x11, 7
    c.li    x15, 3
    .option norvc
    beq     a1, a5, .Lexp_a_start
    addi    x15, x0, 4
    beq     a1, a5, .Lsib_start
    addi    x6, x2, 460
    addi    x15, x0, 2
    beq     a1, a5, 1f
    addi    x6, x0, 0
1:
    lw      x9, 16(x2)
.Lsqz_gen_blk:
    beq     x9, x0, .Lsqz_gen_done
    .option rvc
    c.swsp  x6, 12(sp)
    c.jal   .Lperm_init
    c.lwsp  x6, 12(sp)
    c.lwsp  x7, 4(sp)
    .option norvc
    addi    x15, x9, 1
    srli    x15, x15, 1
    blt     t2, a5, 1f
    addi    x7, x15, 0
1:
    beq     x6, x0, 2f
    slli    x15, x7, 1
    sub     x9, x9, x15
2:
    .option rvc
    c.slli  x7, 2
    c.add   x7, x4
    c.jal   .Lunpack_lanes
    c.j     .Lsqz_gen_blk
    .option norvc
.Lsqz_gen_done:
    beq     x6, x0, .Lfinish_no_flush
    j       .Lfinish_flush
.Lexp_a_start:
    .option rvc
    c.addi4spn x10, sp, 460
    c.swsp  x10, 12(sp)
    .option norvc
    addi    x9, x0, 256
    addi    x10, x0, 192
    sw      x10, 16(x2)
.Lexp_a_blk:
    jal     ra, .Lperm_init
.Lexp_a_3l:
    addi    x6, x2, 240
    addi    x7, x4, 12
    .option rvc
    c.jal   .Lunpack_lanes
    c.addi4spn x10, sp, 240
    c.addi4spn x11, sp, 264
    c.lwsp  x12, 12(sp)
    .option norvc
    lui     x14, 0x007FE
    addi    x14, x14, 1
.Lexp_a_scan:
    lbu     a3, 0(a0)
    lbu     s0, 1(a0)
    lbu     a5, 2(a0)
    andi    x15, x15, 127
    slli    x8, x8, 8
    .option rvc
    c.or    x13, x8
    c.slli  x15, 16
    c.or    x13, x15
    c.addi  x10, 3
    .option norvc
    bgeu    a3, a4, .Lexp_a_nxt
    sb      a3, 0(a2)
    srli    x8, x13, 8
    sb      s0, 1(a2)
    srli    x8, x13, 16
    sb      s0, 2(a2)
    .option rvc
    c.addi  x12, 3
    c.addi  x9, -1
    .option norvc
    beq     x9, x0, .Lfinish_flush
.Lexp_a_nxt:
    bne     a0, a1, .Lexp_a_scan
    sw      x12, 12(x2)
    .option rvc
    c.addi4spn x15, sp, 112
    c.addi  x15, 4
    .option norvc
    bne     tp, a5, .Lexp_a_3l
    j       .Lexp_a_blk
.Lsib_start:
    .option rvc
    c.lwsp  x12, 16(sp)
    c.addi4spn x10, sp, 460
    .option norvc
    addi    x13, x0, 256
    .option rvc
    c.addi4spn x11, sp, 716
    c.sub   x13, x12
    c.swsp  x13, 4(sp)
    c.jal   .Lzero_range
    c.jal   .Lsib_sqz_blk
    c.lwsp  x8, 240(sp)
    c.lwsp  x9, 244(sp)
    c.lwsp  x13, 4(sp)
    .option norvc
    addi    x5, x2, 248
.Lsib_reload_const:
    addi    x14, x0, 256
    addi    x4, x2, 460
.Lsib_j_loop:
    bne     t0, t1, 1f
    .option rvc
    c.swsp  x8, 12(sp)
    c.swsp  x13, 4(sp)
    c.jal   .Lsib_sqz_blk
    c.lwsp  x8, 12(sp)
    .option norvc
    addi    x5, x2, 240
    .option rvc
    c.lwsp  x13, 4(sp)
    c.j     .Lsib_reload_const
    .option norvc
1:
    lbu     a5, 0(t0)
    addi    x5, x5, 1
    bgtu    a5, a3, .Lsib_j_loop
    add     x10, x4, x15
    add     x11, x4, x13
    lb      a5, 0(a0)
    sb      a5, 0(a1)
    andi    x15, x8, 1
    slli    x15, x15, 1
    .option rvc
    c.li    x12, 1
    c.sub   x12, x15
    .option norvc
    sb      a2, 0(a0)
    slli    x15, x9, 31
    .option rvc
    c.srli  x8, 1
    c.or    x8, x15
    c.srli  x9, 1
    c.addi  x13, 1
    .option norvc
    bne     a3, a4, .Lsib_j_loop
    addi    x10, x0, 64
    .option rvc
    c.swsp  x10, 16(sp)
    c.j     .Lfinish_flush
    .option norvc
.Lsib_sqz_blk:
    .option rvc
    c.swsp  x1, 16(sp)
    c.jal   .Lperm_init
    .option norvc
    addi    x7, x2, 100
    addi    x6, x2, 240
    .option rvc
    c.lwsp  x1, 16(sp)
    c.j     .Lunpack_lanes
    .option norvc
    .balign 4
.Lzero_range:
    sw      x0, 0(x10)
    addi    x10, x10, 4
    bne     a0, a1, .Lzero_range
    jalr    x0, x1, 0
    .balign 4
.Lperm_init:
    .option rvc
    c.swsp  x1, 24(sp)
    c.jal   keccak_f1600
    .option norvc
    addi    x4, x2, 32
    lui     x3, 0x00121
    addi    x3, x3, 262
    .option rvc
    c.lwsp  x1, 24(sp)
    c.jr    x1
    .option norvc
    .balign 4
.Lunpack_lanes:
    sw      x1, 24(x2)
5:
    auipc   a5, %pcrel_hi(.Lbi_masks)
    addi    a5, a5, %pcrel_lo(5b)
    .option rvc
    c.lw    x12, 0(x15)
    c.lw    x13, 4(x15)
    c.lw    x14, 8(x15)
    c.lw    x8, 12(x15)
    .option norvc
1:
    lw      x10, 0(x4)
    lw      x11, 100(x4)
    andi    x15, x3, 1
    srli    x3, x3, 1
    sub     x15, x0, x15
    xor     x10, x10, x15
    .option rvc
    c.xor   x11, x15
    c.jal   from_bi_fast
    .option norvc
    beq     x6, x0, 2f
    sw      x10, 0(x6)
    sw      x11, 4(x6)
    .option rvc
    c.addi  x6, 8
    c.addi  x4, 4
    .option norvc
    bne     tp, t2, 1b
    .option rvc
    c.lwsp  x1, 24(sp)
    c.jr    x1
    .option norvc
2:
    addi    x16, x10, 0
    .option rvc
    c.addi  x9, -1
    c.beqz  x9, 4f
    .option norvc
    addi    x16, x11, 0
    .option rvc
    c.addi  x9, -1
    c.addi  x4, 4
    .option norvc
    bne     tp, t2, 1b
4:
    .option rvc
    c.lwsp  x1, 24(sp)
    c.jr    x1
    .option norvc
.Lfinish_flush:
    .option rvc
    c.li    x13, 1
    c.j     .Lrecord_cyc
    .option norvc
.Lfinish_no_flush:
    addi    x13, x0, 0
.Lrecord_cyc:
    .option rvc
    c.mv    x10, x31
    c.lwsp  x11, 0(sp)
    c.sub   x10, x11
    c.slli  x10, 2
    c.srli  x10, 2
    c.swsp  x10, 24(sp)
    c.lwsp  x11, 28(sp)
    c.add   x11, x10
    c.swsp  x11, 28(sp)
    c.beqz  x13, .Lwait_fifo_empty
    .option norvc
    lw      x11, 16(x2)
    beq     x11, x0, .Lcmd_loop
    .option rvc
    c.slli  x11, 2
    c.addi4spn x10, sp, 460
    .option norvc
    add     x12, x10, x11
    lw      x13, 8(x2)
    andi    x13, x13, 128
    beq     x13, x0, .Lflush_normal
    srli    x11, x11, 1
    add     x13, x10, x11
    addi    x14, x13, 0
    .option rvc
    c.jal   .Lflush_seg
    c.mv    x12, x13
    .option norvc
.Lflush_normal:
    addi    x14, x10, 0
    .option rvc
    c.jal   .Lflush_seg
    c.j     .Lwait_fifo_empty
    .option norvc
.Lflush_seg:
    lw      x15, 0(x14)
    .option rvc
    c.mv    x16, x15
    c.addi  x14, 4
    .option norvc
    bne     a4, a2, .Lflush_seg
    jalr    x0, x1, 0
.Lwait_fifo_empty:
    nop
    nop
    lui     x14, 0x01000
    addi    x27, x14, 0
    .option rvc
    c.mv    x14, x30
    c.j     .Lcmd_loop
    .option norvc
.Lop_get_cyc:
    lw      x10, 24(x2)
    .option rvc
    c.lwsp  x11, 28(sp)
    c.mv    x13, x31
    c.mv    x16, x10
    c.mv    x16, x11
    c.mv    x16, x13
    c.beqz  x12, .Lwait_fifo_empty
    .option norvc
    .option rvc
    c.swsp  x0, 28(sp)
    c.j     .Lwait_fifo_empty
    .option norvc
    .balign 4
.Lhalt:
    .word   0x00000000
    .balign 4
.Lbi_swap16:
    slli    x15, x10, 16
    .option rvc
    c.srli  x15, 16
    c.srli  x10, 16
    .option norvc
    slli    x5, x11, 16
    .option rvc
    c.add   x5, x15
    c.srli  x11, 16
    c.slli  x11, 16
    c.or    x11, x10
    c.mv    x10, x5
    c.jr    x26
    .option norvc
    .balign 4
.Lbi_shuf_a0:
    srli    x15, x10, 8
    xor     x15, x15, x10
    .option rvc
    c.and   x15, x8
    c.xor   x10, x15
    c.slli  x15, 8
    c.xor   x10, x15
    .option norvc
    srli    x15, x10, 4
    xor     x15, x15, x10
    .option rvc
    c.and   x15, x14
    c.xor   x10, x15
    c.slli  x15, 4
    c.xor   x10, x15
    .option norvc
    srli    x15, x10, 2
    xor     x15, x15, x10
    .option rvc
    c.and   x15, x13
    c.xor   x10, x15
    c.slli  x15, 2
    c.xor   x10, x15
    .option norvc
    srli    x15, x10, 1
    .option rvc
    c.xor   x15, x10
    c.and   x15, x12
    c.xor   x10, x15
    c.slli  x15, 1
    c.xor   x10, x15
    c.jr    x26
    .option norvc
    .balign 4
from_bi_fast:
    jal     x26, .Lbi_swap16
    jal     x26, .Lbi_shuf_a0
    .option rvc
    c.mv    x5, x10
    c.mv    x10, x11
    .option norvc
    jal     x26, .Lbi_shuf_a0
    addi    x11, x10, 0
    .option rvc
    c.mv    x10, x5
    c.jr    x1
    .option norvc
    .balign 4
.Lload_bi_masks:
1:
    auipc   a5, %pcrel_hi(.Lbi_masks)
    addi    a5, a5, %pcrel_lo(1b)
    lw      x12, 0(x15)
    .option rvc
    c.lw    x13, 4(x15)
    c.lw    x14, 8(x15)
    c.lw    x8, 12(x15)
    c.jr    x1
    .option norvc
    .balign 4
.Lbi_unshuf_a0:
    srli    x15, x10, 1
    xor     x15, x15, x10
    .option rvc
    c.and   x15, x12
    c.xor   x10, x15
    c.slli  x15, 1
    c.xor   x10, x15
    .option norvc
    srli    x15, x10, 2
    xor     x15, x15, x10
    .option rvc
    c.and   x15, x13
    c.xor   x10, x15
    c.slli  x15, 2
    c.xor   x10, x15
    .option norvc
    srli    x15, x10, 4
    xor     x15, x15, x10
    .option rvc
    c.and   x15, x14
    c.xor   x10, x15
    c.slli  x15, 4
    c.xor   x10, x15
    .option norvc
    srli    x15, x10, 8
    .option rvc
    c.xor   x15, x10
    c.and   x15, x8
    c.xor   x10, x15
    c.slli  x15, 8
    c.xor   x10, x15
    c.jr    x26
    .option norvc
    .balign 4
to_bi_xor_tp:
    jal     x26, .Lbi_unshuf_a0
    .option rvc
    c.mv    x5, x10
    c.mv    x10, x11
    .option norvc
    jal     x26, .Lbi_unshuf_a0
    .option rvc
    c.mv    x11, x10
    c.mv    x10, x5
    .option norvc
    jal     x26, .Lbi_swap16
    lw      x15, 0(x4)
    xor     x15, x15, x10
    sw      x15, 0(x4)
    lw      x15, 100(x4)
    xor     x15, x15, x11
    sw      x15, 100(x4)
    jalr    x0, x1, 0
    .balign 4
keccak_f1600:
    addi    x2, x2, 32
    sw      x1, 416(x2)
    sw      x8, 420(x2)
    sw      x9, 424(x2)
1:
    auipc   a4, %pcrel_hi(.Lrc_table)
    addi    a4, a4, %pcrel_lo(1b)
    .option rvc
    c.addi4spn x8, sp, 208
    c.swsp  x14, 204(sp)
    .option norvc
    .balign 4
.Lk_round:
    .option rvc
    c.lwsp  x10, 0(sp)
    c.lwsp  x15, 20(sp)
    c.xor   x10, x15
    c.lwsp  x15, 40(sp)
    c.xor   x10, x15
    c.lwsp  x15, 60(sp)
    c.xor   x10, x15
    c.lwsp  x15, 80(sp)
    c.xor   x10, x15
    c.lwsp  x11, 4(sp)
    c.lwsp  x15, 24(sp)
    c.xor   x11, x15
    c.lwsp  x15, 44(sp)
    c.xor   x11, x15
    c.lwsp  x15, 64(sp)
    c.xor   x11, x15
    c.lwsp  x15, 84(sp)
    c.xor   x11, x15
    c.lwsp  x12, 8(sp)
    c.lwsp  x15, 28(sp)
    c.xor   x12, x15
    c.lwsp  x15, 48(sp)
    c.xor   x12, x15
    c.lwsp  x15, 68(sp)
    c.xor   x12, x15
    c.lwsp  x15, 88(sp)
    c.xor   x12, x15
    c.lwsp  x13, 12(sp)
    c.lwsp  x15, 32(sp)
    c.xor   x13, x15
    c.lwsp  x15, 52(sp)
    c.xor   x13, x15
    c.lwsp  x15, 72(sp)
    c.xor   x13, x15
    c.lwsp  x15, 92(sp)
    c.xor   x13, x15
    c.lwsp  x14, 16(sp)
    c.lwsp  x15, 36(sp)
    c.xor   x14, x15
    c.lwsp  x15, 56(sp)
    c.xor   x14, x15
    c.lwsp  x15, 76(sp)
    c.xor   x14, x15
    c.lwsp  x15, 96(sp)
    c.xor   x14, x15
    c.lwsp  x9, 100(sp)
    c.lwsp  x15, 120(sp)
    c.xor   x9, x15
    c.lwsp  x15, 140(sp)
    c.xor   x9, x15
    c.lwsp  x15, 160(sp)
    c.xor   x9, x15
    c.lwsp  x15, 180(sp)
    c.xor   x9, x15
    c.lwsp  x5, 104(sp)
    c.lwsp  x15, 124(sp)
    .option norvc
    xor     x5, x5, x15
    .option rvc
    c.lwsp  x15, 144(sp)
    c.lwsp  x4, 164(sp)
    .option norvc
    xor     x5, x5, x15
    xor     x5, x5, x4
    .option rvc
    c.lwsp  x15, 184(sp)
    c.lwsp  x6, 108(sp)
    .option norvc
    xor     x5, x5, x15
    .option rvc
    c.lwsp  x15, 128(sp)
    c.lwsp  x4, 148(sp)
    .option norvc
    xor     x6, x6, x15
    xor     x6, x6, x4
    .option rvc
    c.lwsp  x15, 168(sp)
    c.lwsp  x4, 188(sp)
    .option norvc
    xor     x6, x6, x15
    xor     x6, x6, x4
    .option rvc
    c.lwsp  x7, 112(sp)
    c.lwsp  x15, 132(sp)
    .option norvc
    xor     x7, x7, x15
    .option rvc
    c.lwsp  x15, 152(sp)
    c.lwsp  x4, 172(sp)
    .option norvc
    xor     x7, x7, x15
    xor     x7, x7, x4
    .option rvc
    c.lwsp  x15, 192(sp)
    c.lwsp  x3, 116(sp)
    .option norvc
    xor     x7, x7, x15
    .option rvc
    c.lwsp  x15, 136(sp)
    c.lwsp  x4, 156(sp)
    .option norvc
    xor     x3, x3, x15
    xor     x3, x3, x4
    .option rvc
    c.lwsp  x15, 176(sp)
    c.lwsp  x4, 196(sp)
    .option norvc
    xor     x3, x3, x15
    xor     x3, x3, x4
    xor     x4, x3, x11
    xor     x1, x9, x12
    xor     x26, x5, x13
    xor     x27, x6, x14
    xor     x15, x7, x10
    sw      x15, 200(x2)
    srli    x15, x9, 31
    .option rvc
    c.slli  x9, 1
    c.add   x9, x15
    .option norvc
    srli    x15, x5, 31
    .option rvc
    c.slli  x5, 1
    c.add   x5, x15
    .option norvc
    srli    x15, x6, 31
    .option rvc
    c.slli  x6, 1
    c.add   x6, x15
    .option norvc
    srli    x15, x7, 31
    .option rvc
    c.slli  x7, 1
    c.add   x7, x15
    .option norvc
    srli    x15, x3, 31
    .option rvc
    c.slli  x3, 1
    c.add   x3, x15
    .option norvc
    xor     x5, x5, x14
    xor     x6, x6, x10
    xor     x7, x7, x11
    xor     x3, x3, x12
    .option rvc
    c.xor   x9, x13
    c.lwsp  x10, 0(sp)
    c.lwsp  x11, 24(sp)
    c.lwsp  x12, 148(sp)
    c.lwsp  x13, 172(sp)
    c.lwsp  x14, 96(sp)
    .option norvc
    xor     x10, x10, x5
    xor     x11, x11, x6
    srli    x15, x11, 10
    xor     x14, x14, x9
    .option rvc
    c.slli  x11, 22
    c.add   x11, x15
    .option norvc
    xor     x12, x12, x26
    srli    x15, x12, 10
    .option rvc
    c.slli  x12, 22
    c.add   x12, x15
    .option norvc
    xor     x13, x13, x27
    srli    x15, x13, 21
    .option rvc
    c.slli  x13, 11
    c.add   x13, x15
    .option norvc
    srli    x15, x14, 25
    .option rvc
    c.slli  x14, 7
    c.add   x14, x15
    .option norvc
    and     x15, x13, x14
    .option rvc
    c.xor   x15, x12
    c.sw    x15, 8(x8)
    .option norvc
    or      x15, x14, x10
    .option rvc
    c.xor   x15, x13
    c.sw    x15, 12(x8)
    .option norvc
    and     x15, x10, x11
    .option rvc
    c.xor   x15, x14
    c.sw    x15, 16(x8)
    .option norvc
    or      x15, x11, x12
    xor     x15, x15, x10
    .option rvc
    c.lwsp  x14, 204(sp)
    c.lw    x14, 0(x14)
    c.xor   x15, x14
    c.sw    x15, 0(x8)
    .option norvc
    xori    a2, a2, -1
    or      x15, x12, x13
    .option rvc
    c.xor   x15, x11
    c.sw    x15, 4(x8)
    c.lwsp  x10, 12(sp)
    c.lwsp  x11, 36(sp)
    c.lwsp  x12, 140(sp)
    c.lwsp  x13, 164(sp)
    c.lwsp  x14, 188(sp)
    c.xor   x11, x9
    .option norvc
    xor     x10, x10, x3
    srli    x15, x10, 18
    .option rvc
    c.slli  x10, 14
    c.add   x10, x15
    .option norvc
    srli    x15, x11, 22
    .option rvc
    c.slli  x11, 10
    c.add   x11, x15
    .option norvc
    xor     x12, x12, x4
    srli    x15, x12, 15
    srli    x15, x15, 15
    .option rvc
    c.slli  x12, 2
    c.add   x12, x15
    .option norvc
    xor     x13, x13, x1
    srli    x15, x13, 9
    .option rvc
    c.slli  x13, 23
    c.add   x13, x15
    .option norvc
    xor     x14, x14, x26
    srli    x15, x14, 1
    .option rvc
    c.slli  x14, 31
    c.add   x14, x15
    .option norvc
    or      x15, x11, x12
    .option rvc
    c.xor   x15, x10
    c.sw    x15, 20(x8)
    .option norvc
    and     x15, x12, x13
    .option rvc
    c.xor   x15, x11
    c.sw    x15, 24(x8)
    .option norvc
    or      x15, x14, x10
    .option rvc
    c.xor   x15, x13
    c.sw    x15, 32(x8)
    .option norvc
    and     x15, x10, x11
    .option rvc
    c.xor   x15, x14
    c.sw    x15, 36(x8)
    .option norvc
    xori    a4, a4, -1
    or      x15, x13, x14
    .option rvc
    c.xor   x15, x12
    c.sw    x15, 28(x8)
    c.lwsp  x10, 104(sp)
    c.lwsp  x11, 28(sp)
    c.lwsp  x12, 152(sp)
    c.lwsp  x13, 76(sp)
    c.lwsp  x14, 80(sp)
    c.xor   x13, x9
    .option norvc
    xor     x10, x10, x1
    srli    x15, x10, 31
    .option rvc
    c.slli  x10, 1
    c.add   x10, x15
    .option norvc
    xor     x11, x11, x7
    srli    x15, x11, 29
    .option rvc
    c.slli  x11, 3
    c.add   x11, x15
    .option norvc
    xor     x12, x12, x27
    srli    x15, x12, 19
    .option rvc
    c.slli  x12, 13
    c.add   x12, x15
    .option norvc
    srli    x15, x13, 28
    .option rvc
    c.slli  x13, 4
    c.add   x13, x15
    .option norvc
    xor     x14, x14, x5
    srli    x15, x14, 23
    .option rvc
    c.slli  x14, 9
    c.add   x14, x15
    .option norvc
    or      x15, x11, x12
    .option rvc
    c.xor   x15, x10
    c.sw    x15, 40(x8)
    .option norvc
    and     x15, x12, x13
    .option rvc
    c.xor   x15, x11
    c.sw    x15, 44(x8)
    .option norvc
    and     x15, x10, x11
    .option rvc
    c.xor   x15, x14
    c.sw    x15, 56(x8)
    .option norvc
    xori    a3, a3, -1
    and     x15, x13, x14
    .option rvc
    c.xor   x15, x12
    c.sw    x15, 48(x8)
    .option norvc
    or      x15, x14, x10
    xor     x15, x15, x13
    .option rvc
    c.sw    x15, 52(x8)
    c.lwsp  x10, 116(sp)
    c.lwsp  x11, 20(sp)
    c.lwsp  x12, 44(sp)
    c.lwsp  x13, 168(sp)
    c.lwsp  x14, 92(sp)
    c.lwsp  x15, 200(sp)
    c.xor   x10, x15
    .option norvc
    srli    x15, x10, 18
    .option rvc
    c.slli  x10, 14
    c.add   x10, x15
    .option norvc
    xor     x11, x11, x5
    srli    x15, x11, 14
    .option rvc
    c.slli  x11, 18
    c.add   x11, x15
    .option norvc
    xor     x12, x12, x6
    srli    x15, x12, 27
    .option rvc
    c.slli  x12, 5
    c.add   x12, x15
    .option norvc
    xor     x13, x13, x26
    srli    x15, x13, 24
    .option rvc
    c.slli  x13, 8
    c.add   x13, x15
    .option norvc
    xor     x14, x14, x3
    srli    x15, x14, 4
    .option rvc
    c.slli  x14, 28
    c.add   x14, x15
    .option norvc
    and     x15, x11, x12
    .option rvc
    c.xor   x15, x10
    c.sw    x15, 60(x8)
    .option norvc
    or      x15, x12, x13
    .option rvc
    c.xor   x15, x11
    c.sw    x15, 64(x8)
    .option norvc
    or      x15, x10, x11
    .option rvc
    c.xor   x15, x14
    c.sw    x15, 76(x8)
    .option norvc
    xori    a3, a3, -1
    or      x15, x13, x14
    .option rvc
    c.xor   x15, x12
    c.sw    x15, 68(x8)
    .option norvc
    and     x15, x14, x10
    xor     x15, x15, x13
    .option rvc
    c.sw    x15, 72(x8)
    c.lwsp  x10, 8(sp)
    c.lwsp  x11, 132(sp)
    c.lwsp  x12, 156(sp)
    c.lwsp  x13, 160(sp)
    c.lwsp  x14, 84(sp)
    c.lwsp  x15, 200(sp)
    c.xor   x12, x15
    .option norvc
    xor     x10, x10, x7
    srli    x15, x10, 1
    .option rvc
    c.slli  x10, 31
    c.add   x10, x15
    .option norvc
    xor     x11, x11, x27
    srli    x15, x11, 4
    .option rvc
    c.slli  x11, 28
    c.add   x11, x15
    .option norvc
    srli    x15, x12, 12
    slli    x12, x12, 16
    .option rvc
    c.slli  x12, 4
    c.add   x12, x15
    .option norvc
    xor     x13, x13, x4
    srli    x15, x13, 11
    .option rvc
    c.slli  x13, 21
    c.add   x13, x15
    .option norvc
    xor     x14, x14, x6
    srli    x15, x14, 31
    .option rvc
    c.slli  x14, 1
    c.add   x14, x15
    .option norvc
    and     x15, x13, x14
    .option rvc
    c.xor   x15, x12
    c.sw    x15, 88(x8)
    .option norvc
    or      x15, x14, x10
    .option rvc
    c.xor   x15, x13
    c.sw    x15, 92(x8)
    .option norvc
    and     x15, x10, x11
    .option rvc
    c.xor   x15, x14
    c.sw    x15, 96(x8)
    .option norvc
    xori    a1, a1, -1
    and     x15, x11, x12
    .option rvc
    c.xor   x15, x10
    c.sw    x15, 80(x8)
    .option norvc
    or      x15, x12, x13
    .option rvc
    c.xor   x15, x11
    c.sw    x15, 84(x8)
    .option norvc
    addi    x8, x8, 100
    lw      x10, 112(x2)
    .option rvc
    c.lwsp  x11, 136(sp)
    c.lwsp  x12, 40(sp)
    c.lwsp  x13, 64(sp)
    c.lwsp  x14, 88(sp)
    c.lwsp  x15, 200(sp)
    c.xor   x11, x15
    .option norvc
    xor     x10, x10, x27
    srli    x15, x10, 18
    .option rvc
    c.slli  x10, 14
    c.add   x10, x15
    .option norvc
    srli    x15, x11, 22
    .option rvc
    c.slli  x11, 10
    c.add   x11, x15
    .option norvc
    xor     x12, x12, x5
    srli    x15, x12, 31
    .option rvc
    c.slli  x12, 1
    c.add   x12, x15
    .option norvc
    xor     x13, x13, x6
    srli    x15, x13, 10
    .option rvc
    c.slli  x13, 22
    c.add   x13, x15
    .option norvc
    xor     x14, x14, x7
    srli    x15, x14, 2
    slli    x14, x14, 15
    .option rvc
    c.slli  x14, 15
    c.add   x14, x15
    .option norvc
    or      x15, x11, x12
    .option rvc
    c.xor   x15, x10
    c.sw    x15, 20(x8)
    .option norvc
    and     x15, x12, x13
    .option rvc
    c.xor   x15, x11
    c.sw    x15, 24(x8)
    .option norvc
    or      x15, x14, x10
    .option rvc
    c.xor   x15, x13
    c.sw    x15, 32(x8)
    .option norvc
    and     x15, x10, x11
    .option rvc
    c.xor   x15, x14
    c.sw    x15, 36(x8)
    .option norvc
    xori    a4, a4, -1
    or      x15, x13, x14
    xor     x15, x15, x12
    .option rvc
    c.sw    x15, 28(x8)
    c.lwsp  x10, 4(sp)
    c.lwsp  x11, 128(sp)
    c.lwsp  x12, 52(sp)
    c.lwsp  x13, 176(sp)
    c.lwsp  x14, 180(sp)
    c.lwsp  x15, 200(sp)
    c.xor   x13, x15
    .option norvc
    xor     x10, x10, x6
    xor     x11, x11, x26
    srli    x15, x11, 29
    .option rvc
    c.slli  x11, 3
    c.add   x11, x15
    .option norvc
    xor     x12, x12, x3
    slli    x15, x12, 12
    srli    x12, x12, 16
    .option rvc
    c.srli  x12, 4
    c.add   x12, x15
    .option norvc
    srli    x15, x13, 28
    .option rvc
    c.slli  x13, 4
    c.add   x13, x15
    .option norvc
    xor     x14, x14, x4
    srli    x15, x14, 23
    .option rvc
    c.slli  x14, 9
    c.add   x14, x15
    .option norvc
    or      x15, x11, x12
    .option rvc
    c.xor   x15, x10
    c.sw    x15, 40(x8)
    .option norvc
    and     x15, x12, x13
    .option rvc
    c.xor   x15, x11
    c.sw    x15, 44(x8)
    .option norvc
    and     x15, x10, x11
    .option rvc
    c.xor   x15, x14
    c.sw    x15, 56(x8)
    .option norvc
    xori    a3, a3, -1
    and     x15, x13, x14
    .option rvc
    c.xor   x15, x12
    c.sw    x15, 48(x8)
    .option norvc
    or      x15, x14, x10
    .option rvc
    c.xor   x15, x13
    c.sw    x15, 52(x8)
    c.lwsp  x10, 16(sp)
    c.lwsp  x11, 120(sp)
    c.lwsp  x12, 144(sp)
    c.lwsp  x13, 68(sp)
    c.lwsp  x14, 192(sp)
    c.xor   x10, x9
    .option norvc
    srli    x15, x10, 19
    .option rvc
    c.slli  x10, 13
    c.add   x10, x15
    .option norvc
    xor     x11, x11, x4
    srli    x15, x11, 14
    .option rvc
    c.slli  x11, 18
    c.add   x11, x15
    .option norvc
    xor     x12, x12, x1
    srli    x15, x12, 27
    .option rvc
    c.slli  x12, 5
    c.add   x12, x15
    .option norvc
    xor     x13, x13, x7
    srli    x15, x13, 25
    .option rvc
    c.slli  x13, 7
    c.add   x13, x15
    .option norvc
    xor     x14, x14, x27
    srli    x15, x14, 4
    .option rvc
    c.slli  x14, 28
    c.add   x14, x15
    .option norvc
    and     x15, x11, x12
    .option rvc
    c.xor   x15, x10
    c.sw    x15, 60(x8)
    .option norvc
    or      x15, x12, x13
    .option rvc
    c.xor   x15, x11
    c.sw    x15, 64(x8)
    .option norvc
    or      x15, x10, x11
    .option rvc
    c.xor   x15, x14
    c.sw    x15, 76(x8)
    .option norvc
    xori    a3, a3, -1
    or      x15, x13, x14
    .option rvc
    c.xor   x15, x12
    c.sw    x15, 68(x8)
    .option norvc
    and     x15, x14, x10
    .option rvc
    c.xor   x15, x13
    c.sw    x15, 72(x8)
    c.lwsp  x10, 108(sp)
    c.lwsp  x11, 32(sp)
    c.lwsp  x12, 56(sp)
    c.lwsp  x13, 60(sp)
    c.lwsp  x14, 184(sp)
    c.xor   x12, x9
    .option norvc
    xor     x10, x10, x26
    srli    x15, x10, 1
    .option rvc
    c.slli  x10, 31
    c.add   x10, x15
    .option norvc
    xor     x11, x11, x3
    srli    x15, x11, 5
    .option rvc
    c.slli  x11, 27
    c.add   x11, x15
    .option norvc
    srli    x15, x12, 13
    .option rvc
    c.slli  x12, 19
    c.add   x12, x15
    .option norvc
    xor     x13, x13, x5
    srli    x15, x13, 12
    slli    x13, x13, 16
    .option rvc
    c.slli  x13, 4
    c.add   x13, x15
    .option norvc
    xor     x14, x14, x1
    srli    x15, x14, 31
    .option rvc
    c.slli  x14, 1
    c.add   x14, x15
    .option norvc
    and     x15, x13, x14
    .option rvc
    c.xor   x15, x12
    c.sw    x15, 88(x8)
    .option norvc
    or      x15, x14, x10
    .option rvc
    c.xor   x15, x13
    c.sw    x15, 92(x8)
    .option norvc
    and     x15, x10, x11
    .option rvc
    c.xor   x15, x14
    c.sw    x15, 96(x8)
    .option norvc
    xori    a1, a1, -1
    and     x15, x11, x12
    .option rvc
    c.xor   x15, x10
    c.sw    x15, 80(x8)
    .option norvc
    or      x15, x12, x13
    xor     x15, x15, x11
    .option rvc
    c.sw    x15, 84(x8)
    c.lwsp  x10, 100(sp)
    c.lwsp  x11, 124(sp)
    c.lwsp  x12, 48(sp)
    c.lwsp  x13, 72(sp)
    c.lwsp  x14, 196(sp)
    c.lwsp  x15, 200(sp)
    c.xor   x14, x15
    .option norvc
    xor     x10, x10, x4
    xor     x11, x11, x1
    srli    x15, x11, 10
    .option rvc
    c.slli  x11, 22
    c.add   x11, x15
    .option norvc
    xor     x12, x12, x7
    srli    x15, x12, 11
    .option rvc
    c.slli  x12, 21
    c.add   x12, x15
    .option norvc
    xor     x13, x13, x3
    srli    x15, x13, 22
    .option rvc
    c.slli  x13, 10
    c.add   x13, x15
    .option norvc
    srli    x15, x14, 25
    .option rvc
    c.slli  x14, 7
    c.add   x14, x15
    .option norvc
    and     x15, x13, x14
    .option rvc
    c.xor   x15, x12
    c.sw    x15, 8(x8)
    .option norvc
    or      x15, x14, x10
    .option rvc
    c.xor   x15, x13
    c.sw    x15, 12(x8)
    .option norvc
    and     x15, x10, x11
    .option rvc
    c.xor   x15, x14
    c.sw    x15, 16(x8)
    .option norvc
    or      x15, x11, x12
    .option rvc
    c.xor   x15, x10
    c.lwsp  x14, 204(sp)
    c.lw    x10, 4(x14)
    c.xor   x15, x10
    c.sw    x15, 0(x8)
    c.addi  x14, 8
    c.sw    x14, 104(x8)
    c.lw    x10, 0(x14)
    .option norvc
    xori    a2, a2, -1
    or      x15, x12, x13
    .option rvc
    c.xor   x15, x11
    c.sw    x15, 4(x8)
    .option norvc
    addi    x15, x8, -100
    .option rvc
    c.mv    x8, x2
    c.mv    x2, x15
    .option norvc
    bgez    a0, .Lk_round
    lw      x1, 416(x2)
    lw      x8, 420(x2)
    lw      x9, 424(x2)
    .option rvc
    c.addi  x2, -32
    c.jr    x1
    .option norvc
    .section .rodata
    .balign 4
.Lrc_table:
    .word   0x00000001, 0x00000000   # round  0
    .word   0x00000000, 0x00000089   # round  1
    .word   0x00000000, 0x8000008b   # round  2
    .word   0x00000000, 0x80008080   # round  3
    .word   0x00000001, 0x0000008b   # round  4
    .word   0x00000001, 0x00008000   # round  5
    .word   0x00000001, 0x80008088   # round  6
    .word   0x00000001, 0x80000082   # round  7
    .word   0x00000000, 0x0000000b   # round  8
    .word   0x00000000, 0x0000000a   # round  9
    .word   0x00000001, 0x00008082   # round 10
    .word   0x00000000, 0x00008003   # round 11
    .word   0x00000001, 0x0000808b   # round 12
    .word   0x00000001, 0x8000000b   # round 13
    .word   0x00000001, 0x8000008a   # round 14
    .word   0x00000001, 0x80000081   # round 15
    .word   0x00000000, 0x80000081   # round 16
    .word   0x00000000, 0x80000008   # round 17
    .word   0x00000000, 0x00000083   # round 18
    .word   0x00000000, 0x80008003   # round 19
    .word   0x00000001, 0x80008088   # round 20
    .word   0x00000000, 0x80000088   # round 21
    .word   0x00000001, 0x00008000   # round 22
    .word   0x00000000, 0x80008082   # round 23
    .word   0xffffffff
.Lbi_masks:
    .word   0x22222222, 0x0C0C0C0C, 0x00F000F0, 0x0000FF00
    .text
