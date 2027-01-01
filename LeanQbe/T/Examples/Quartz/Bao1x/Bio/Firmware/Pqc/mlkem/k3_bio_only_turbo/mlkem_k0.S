/* K3-D Turbo BIO-Only ML-KEM Keccak Engine K0 (Core 0, FIFO=x16) */
    .text
    .option norvc
    .globl _start
    .balign 4
_start:
    lui     x2, 1
    addi    x2, x2, -976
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
    .option rvc
    c.srli  x12, 18
    c.li    x14, 5
    .option norvc
    srli    x13, x10, 17
    beq     a1, a4, .Lop_get_cyc
    sw      x11, 8(x2)
    .option rvc
    c.mv    x9, x12
    c.swsp  x13, 16(sp)
    c.li    x14, 17
    c.li    x15, 1
    .option norvc
    bne     a1, a5, 1f
    .option rvc
    c.li    x14, 9
    c.j     2f
    .option norvc
1:
    addi    x15, x0, 3
    bne     a1, a5, 2f
    addi    x14, x0, 21
2:
    .option rvc
    c.swsp  x14, 4(sp)
    c.mv    x10, x31
    c.swsp  x10, 0(sp)
    c.li    x15, 6
    .option norvc
    beq     a1, a5, .Lop_h_ek_stream
    addi    x15, x0, 4
    bne     a1, a5, .Lk_init_state
    addi    x11, x0, 32
    jal     ra, .Lread_outbuf
.Lk_init_state:
    jal     ra, .Lreset_state
    .option rvc
    c.lwsp  x11, 8(sp)
    c.li    x15, 2
    .option norvc
    bne     a1, a5, .Labs_blk_init
    srli    x15, x9, 13
    beq     x15, x0, .Labs_blk_init
    jal     ra, .Lload_bi_masks
    addi    x4, x2, 32
    addi    x6, x2, 940
    addi    x7, x2, 972
.Lprf_abs:
    lw      x10, 0(x6)
    lw      x11, 4(x6)
    jal     ra, to_bi_xor_tp
    .option rvc
    c.addi  x4, 4
    c.addi  x6, 8
    .option norvc
    bne     t1, t2, .Lprf_abs
    andi    x10, x9, 255
    lui     x15, 2
    addi    x15, x15, -256
    .option rvc
    c.li    x11, 0
    c.or    x10, x15
    c.jal   to_bi_xor_tp
    c.lwsp  x15, 196(sp)
    .option norvc
    lui     x5, 0x80000
    xor     x15, x15, x5
    .option rvc
    c.swsp  x15, 196(sp)
    c.j     .Lsqz_gen_start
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
    lw      x3, 8(x2)
    .option rvc
    c.li    x15, 6
    c.li    x27, 4
    .option norvc
    beq     gp, x27, 1f
    addi    x27, x0, 2
    blt     gp, x27, 1f
    addi    x15, x0, 31
1:
    sll     t1, a5, t1
    addi    x15, x0, 4
    blt     s1, a5, .Labs_lt4
    addi    x10, x16, 0
    beq     s1, a5, 2f
    addi    x11, x16, 0
2:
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
    .option rvc
    c.lwsp  x11, 8(sp)
    c.li    x15, 3
    .option norvc
    beq     a1, a5, .Lsamp_ntt_start
    addi    x15, x0, 4
    beq     a1, a5, .Lh_then_g_sqz
.Lsqz_gen_start:
    addi    x6, x2, 460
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
    slli    x15, x7, 1
    sub     x9, x9, x15
    .option rvc
    c.slli  x7, 2
    c.add   x7, x4
    c.jal   .Lunpack_lanes
    c.j     .Lsqz_gen_blk
    .option norvc
.Lsqz_gen_done:
    .option rvc
    c.lwsp  x11, 8(sp)
    c.li    x15, 1
    .option norvc
    bne     a1, a5, .Lfinish_flush
    .option rvc
    c.jal   .Lsave_seed_r
    c.j     .Lfinish_flush
    .option norvc
.Lh_then_g_sqz:
    jal     ra, .Lperm_init
    addi    x6, x2, 492
    addi    x7, x4, 16
    jal     ra, .Lunpack_lanes
    .option rvc
    c.jal   .Lreset_state
    c.jal   .Lload_bi_masks
    .option norvc
    addi    x4, x2, 32
    addi    x6, x2, 460
    addi    x7, x2, 524
.Lhg_abs:
    lw      x10, 0(x6)
    lw      x11, 4(x6)
    jal     ra, to_bi_xor_tp
    .option rvc
    c.addi  x4, 4
    c.addi  x6, 8
    .option norvc
    bne     t1, t2, .Lhg_abs
    addi    x10, x0, 6
    .option rvc
    c.li    x11, 0
    c.jal   to_bi_xor_tp
    .option norvc
    lw      x15, 100(x4)
    lui     x5, 0x80000
    xor     x15, x15, x5
    sw      x15, 100(x4)
    jal     ra, .Lperm_init
    addi    x6, x2, 460
    addi    x7, x4, 32
    jal     ra, .Lunpack_lanes
    nop
    .option rvc
    c.jal   .Lsave_seed_r
    c.li    x10, 16
    c.swsp  x10, 16(sp)
    c.j     .Lfinish_flush
    .option norvc
.Lop_h_ek_stream:
    jal     ra, .Lreset_state
    addi    x4, x2, 32
.Lhek_row:
    addi    x11, x0, 384
    jal     ra, .Lread_outbuf
    addi    x6, x2, 460
    addi    x7, x6, 384
    jal     ra, .Lhek_abs_buf
    .option rvc
    c.addi  x9, -1
    c.bnez  x9, .Lhek_row
    .option norvc
    addi    x11, x0, 32
    jal     ra, .Lread_outbuf
    nop
    addi    x6, x2, 460
    addi    x7, x6, 32
    .option rvc
    c.jal   .Lhek_abs_buf
    c.jal   .Lload_bi_masks
    c.li    x10, 6
    c.li    x11, 0
    c.jal   to_bi_xor_tp
    c.lwsp  x15, 196(sp)
    .option norvc
    lui     x5, 0x80000
    xor     x15, x15, x5
    .option rvc
    c.swsp  x15, 196(sp)
    c.jal   .Lperm_init
    .option norvc
    addi    x6, x2, 460
    addi    x7, x4, 16
    .option rvc
    c.jal   .Lunpack_lanes
    c.li    x10, 8
    c.swsp  x10, 16(sp)
    c.j     .Lfinish_flush
    .option norvc
    .balign 4
.Lread_outbuf:
    .option rvc
    c.addi4spn x10, sp, 460
    c.add   x11, x10
    .option norvc
1:
    addi    x15, x16, 0
    .option rvc
    c.sw    x15, 0(x10)
    c.addi  x10, 4
    .option norvc
    bne     a0, a1, 1b
    jalr    x0, x1, 0
    .balign 4
.Lhek_abs_buf:
    .option rvc
    c.swsp  x1, 24(sp)
    c.jal   .Lload_bi_masks
    .option norvc
    addi    x27, x2, 100
1:
    lw      x10, 0(x6)
    lw      x11, 4(x6)
    jal     ra, to_bi_xor_tp
    nop
    .option rvc
    c.addi  x6, 8
    c.addi  x4, 4
    .option norvc
    bne     tp, x27, 2f
    .option rvc
    c.swsp  x6, 12(sp)
    c.swsp  x7, 16(sp)
    c.jal   keccak_f1600
    c.jal   .Lload_bi_masks
    c.lwsp  x6, 12(sp)
    c.lwsp  x7, 16(sp)
    .option norvc
    addi    x4, x2, 32
    addi    x27, x2, 100
2:
    bne     t1, t2, 1b
    .option rvc
    c.lwsp  x1, 24(sp)
    c.jr    x1
    .option norvc
.Lsamp_ntt_start:
    .option rvc
    c.addi4spn x10, sp, 460
    c.swsp  x10, 12(sp)
    .option norvc
    addi    x9, x0, 256
    addi    x10, x0, 128
    sw      x10, 16(x2)
.Lsamp_ntt_blk:
    jal     ra, .Lperm_init
    nop
.Lsamp_ntt_3l:
    addi    x6, x2, 240
    addi    x7, x4, 12
    jal     ra, .Lunpack_lanes
    .option rvc
    c.addi4spn x10, sp, 240
    c.addi4spn x11, sp, 264
    c.lwsp  x12, 12(sp)
    c.lui   x14, 1
    .option norvc
    addi    x14, x14, -767
.Lsamp_ntt_scan:
    lbu     a3, 0(a0)
    lbu     s0, 1(a0)
    lbu     a5, 2(a0)
    andi    x5, x8, 15
    .option rvc
    c.addi  x10, 3
    c.slli  x5, 8
    .option norvc
    or      x13, x13, x5
    bgeu    a3, a4, .Lsamp_d2
    sh      a3, 0(a2)
    .option rvc
    c.addi  x12, 2
    c.addi  x9, -1
    .option norvc
    beq     x9, x0, .Lfinish_flush
.Lsamp_d2:
    .option rvc
    c.srli  x8, 4
    c.slli  x15, 4
    .option norvc
    or      x13, x8, x15
    bgeu    a3, a4, .Lsamp_nxt
    sh      a3, 0(a2)
    .option rvc
    c.addi  x12, 2
    c.addi  x9, -1
    .option norvc
    beq     x9, x0, .Lfinish_flush
.Lsamp_nxt:
    bne     a0, a1, .Lsamp_ntt_scan
    sw      x12, 12(x2)
    .option rvc
    c.addi4spn x15, sp, 112
    c.addi  x15, 4
    .option norvc
    bne     tp, a5, .Lsamp_ntt_3l
    j       .Lsamp_ntt_blk
    .balign 4
.Lreset_state:
    .option rvc
    c.addi4spn x10, sp, 32
    c.addi4spn x11, sp, 232
    .option norvc
1:
    sw      x0, 0(x10)
    addi    x10, x10, 4
    bne     a0, a1, 1b
    .option rvc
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
    c.jr    x1
    .option norvc
    .balign 4
.Lsave_seed_r:
    .option rvc
    c.addi4spn x10, sp, 492
    c.addi4spn x11, sp, 940
    .option norvc
    addi    x12, x11, 32
1:
    .option rvc
    c.lw    x15, 0(x10)
    c.sw    x15, 0(x11)
    c.addi  x10, 4
    c.addi  x11, 4
    .option norvc
    bne     a1, a2, 1b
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
    .option rvc
    c.swsp  x1, 24(sp)
    c.jal   .Lload_bi_masks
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
    sw      x10, 0(x6)
    sw      x11, 4(x6)
    .option rvc
    c.addi  x4, 4
    c.addi  x6, 8
    .option norvc
    bne     tp, t2, 1b
    .option rvc
    c.lwsp  x1, 24(sp)
    c.jr    x1
    .option norvc
.Lfinish_flush:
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
    c.lwsp  x11, 16(sp)
    .option norvc
    beq     x11, x0, .Lcmd_loop
    .option rvc
    c.slli  x11, 2
    c.addi4spn x14, sp, 460
    .option norvc
    add     x12, x14, x11
.Lflush_seg:
    lw      x15, 0(x14)
    .option rvc
    c.mv    x16, x15
    c.addi  x14, 4
    .option norvc
    bne     a4, a2, .Lflush_seg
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
    slli    x15, x12, 2
    srli    x12, x12, 16
    .option rvc
    c.srli  x12, 14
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
    slli    x14, x14, 16
    .option rvc
    c.slli  x14, 14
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
