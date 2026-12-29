/* K3-D Compact Turbo ML-KEM-512 Poly Engine P3 (Core 3, FIFO=x19) */
    .text
    .option norvc
    .globl _start
    .balign 4
_start:
    lui     x2, 1
    addi    x2, x2, -1568
    .option rvc
    c.lui   x3, 1
    c.swsp  x0, 8(sp)
    c.swsp  x0, 4(sp)
    c.swsp  x0, 12(sp)
    .option norvc
    addi    x3, x3, -767
1:
    auipc   a0, %pcrel_hi(.Lp_consts)
    addi    a0, a0, %pcrel_lo(1b)
    sw      x10, 16(x2)
    .balign 4
.Lcmd_loop:
    .option rvc
    c.mv    x10, x19
    c.li    x12, 15
    .option norvc
    andi    x11, x10, 15
    beq     a1, a2, .Lhalt
    srli    x12, x10, 4
    addi    x13, x0, 11
    beq     a1, a3, .Lcmd_get_cyc
    .option rvc
    c.swsp  x12, 28(sp)
    c.mv    x13, x31
    c.swsp  x13, 0(sp)
    c.slli  x11, 1
    .option norvc
2:
    auipc   a3, %pcrel_hi(.Lcmd_jtbl)
    addi    a3, a3, %pcrel_lo(2b)
    .option rvc
    c.add   x13, x11
    c.jr    x13
    .option norvc
    .balign 4
.Lcmd_jtbl:
    .option rvc
    c.j     .Lcmd_load
    c.j     .Lcmd_store
    c.j     .Lcmd_cbd
    c.j     .Lcmd_drain_raw
    c.j     .Lcmd_ntt
    c.j     .Lcmd_intt
    c.j     .Lcmd_bmac
    c.j     .Lcmd_enc_comp
    c.j     .Lcmd_dec_decomp
    c.j     .Lcmd_poly_op
    c.j     .Lcmd_cmov
    c.j     .Lcmd_done
    .option norvc
    .balign 4
.Lcmd_done_wait:
    .option rvc
    c.li    x12, 1
    c.j     .Lrec_cyc
    .option norvc
    .balign 4
.Lcmd_done:
    addi    x12, x0, 0
.Lrec_cyc:
    .option rvc
    c.mv    x10, x31
    c.lwsp  x11, 0(sp)
    c.sub   x10, x11
    c.slli  x10, 2
    c.srli  x10, 2
    c.swsp  x10, 4(sp)
    c.lwsp  x11, 8(sp)
    c.add   x11, x10
    c.swsp  x11, 8(sp)
    c.beqz  x12, .Lcmd_loop
    .option norvc
.Lwait_own_empty:
    nop
    nop
    lui     x14, 0x40000
    addi    x27, x14, 0
    .option rvc
    c.mv    x14, x30
    c.j     .Lcmd_loop
    .option norvc
    .balign 4
.Lcmd_get_cyc:
    lw      x10, 4(x2)
    .option rvc
    c.lwsp  x11, 8(sp)
    c.mv    x13, x31
    c.mv    x19, x10
    c.mv    x19, x11
    c.mv    x19, x13
    c.beqz  x12, .Lwait_own_empty
    .option norvc
    .option rvc
    c.swsp  x0, 8(sp)
    c.j     .Lwait_own_empty
    .option norvc
    .balign 4
.Lhalt:
    .word   0x00000000
    .balign 4
read_fifo_sel:
    addi    x15, x7, -3
    beq     x15, x0, 3f
    beq     x7, x0, 0f
    addi    x15, x7, -1
    beq     x15, x0, 1f
    .option rvc
    c.mv    x15, x18
    c.jr    x26
    .option norvc
0:
    .option rvc
    c.mv    x15, x16
    c.jr    x26
    .option norvc
1:
    .option rvc
    c.mv    x15, x17
    c.jr    x26
    .option norvc
3:
    .option rvc
    c.mv    x15, x19
    c.jr    x26
    .option norvc
    .balign 4
get_buf_ptr:
    beq     x10, x0, 1f
    .option rvc
    c.addi4spn x10, sp, 32
    c.jr    x26
    .option norvc
1:
    .option rvc
    c.addi4spn x10, sp, 544
    c.jr    x26
    .option norvc
    .balign 4
.Lget_ctbl:
    andi    x13, x12, 3
    .option rvc
    c.slli  x13, 4
    c.lwsp  x14, 16(sp)
    .option norvc
    addi    x14, x14, 48
    add     x14, x14, x13
    lw      x5, 0(x14)
    jalr    x0, x26, 0
    .balign 4
scale_poly:
    addi    x12, x10, 512
    .option rvc
    c.lui   x26, 16
    c.addi  x26, -1
    .option norvc
.Lsp_loop:
    lw      x13, 0(x10)
    srli    x14, x13, 16
    and     x15, x13, x26
    mul     a4, a4, a1
    mul     a5, a5, a1
    mulhu   a4, a4, gp
    mulhu   a5, a5, gp
    .option rvc
    c.slli  x14, 16
    c.or    x14, x15
    c.sw    x14, 0(x10)
    c.addi  x10, 4
    .option norvc
    bne     a0, a2, .Lsp_loop
    jalr    x0, x1, 0
    .balign 4
.Lcmd_load:
    andi    x10, x12, 1
    jal     x26, get_buf_ptr
    srli    x7, x12, 1
    andi    x7, x7, 3
    addi    x11, x10, 512
.Lfifo_to_ram:
    jal     x26, read_fifo_sel
    .option rvc
    c.sw    x15, 0(x10)
    c.addi  x10, 4
    .option norvc
    bne     a0, a1, .Lfifo_to_ram
    j       .Lcmd_done
    .balign 4
.Lcmd_drain_raw:
    andi    x7, x12, 3
    srli    x10, x12, 2
    .option rvc
    c.andi  x10, 3
    c.slli  x10, 8
    .option norvc
    addi    x10, x10, 544
    addi    x11, x0, 128
    andi    x13, x12, 16
    .option rvc
    c.add   x10, x2
    c.beqz  x13, 1f
    .option norvc
    addi    x11, x0, 192
1:
    .option rvc
    c.add   x11, x10
    c.j     .Lfifo_to_ram
    .option norvc
    .balign 4
.Lcmd_store:
    andi    x10, x12, 1
    jal     x26, get_buf_ptr
    addi    x11, x10, 512
1:
    lw      x15, 0(x10)
    .option rvc
    c.mv    x19, x15
    c.addi  x10, 4
    .option norvc
    bne     a0, a1, 1b
    j       .Lcmd_done_wait
    .balign 4
.Lcmd_ntt:
    andi    x10, x12, 1
    jal     x26, get_buf_ptr
    sw      x10, 24(x2)
    .option rvc
    c.jal   do_ntt
    c.lwsp  x12, 28(sp)
    .option norvc
    andi    x13, x12, 2
    j       .Lpost_canon_chk
    .balign 4
do_ntt:
    .option rvc
    c.swsp  x1, 4(sp)
    c.swsp  x10, 24(sp)
    c.lwsp  x11, 16(sp)
    c.lw    x12, 16(x11)
    .option norvc
    addi    x13, x10, 256
.Lntt_bias:
    .option rvc
    c.lw    x14, 0(x10)
    c.add   x14, x12
    c.sw    x14, 0(x10)
    c.addi  x10, 4
    .option norvc
    bne     a0, a3, .Lntt_bias
    addi    x4, x11, 124
    .option rvc
    c.addi  x4, 2
    c.lw    x9, 0(x11)
    .option norvc
    addi    x5, x0, 256
    .option rvc
    c.lui   x26, 16
    c.addi  x26, -1
    .option norvc
.Lntt_len:
    lw      x10, 24(x2)
    addi    x6, x10, 512
.Lntt_start:
    lhu     x27, 0(tp)
    addi    x4, x4, 2
    mul     x27, x27, s1
    add     x11, x10, x5
    addi    x7, x11, 0
.Lntt_j:
    .option rvc
    c.lw    x12, 0(x10)
    c.lw    x13, 0(x11)
    .option norvc
    srli    x14, x13, 16
    and     x15, x13, x26
    mul     a4, a4, x27
    mul     a5, a5, x27
    mulhu   a4, a4, gp
    mulhu   a5, a5, gp
    .option rvc
    c.slli  x14, 16
    c.or    x14, x15
    .option norvc
    sub     x13, x12, x14
    add     x12, x12, x14
    .option rvc
    c.sw    x12, 0(x10)
    c.sw    x13, 0(x11)
    c.addi  x10, 4
    c.addi  x11, 4
    .option norvc
    bne     a0, t2, .Lntt_j
    addi    x10, x11, 0
    bne     a0, t1, .Lntt_start
    srli    x5, x5, 1
    addi    x12, x0, 4
    bge     t0, a2, .Lntt_len
    .option rvc
    c.lwsp  x1, 4(sp)
    c.jr    x1
    .option norvc
    .balign 4
.Lcmd_intt:
    lw      x11, 16(x2)
    .option rvc
    c.lw    x9, 0(x11)
    c.li    x5, 4
    c.lui   x26, 16
    c.addi  x26, -1
    .option norvc
    addi    x4, x11, 378
    slli    x8, x3, 16
    or      x8, x8, x3
.Lintt_len:
    addi    x10, x2, 544
    addi    x6, x10, 512
.Lintt_start:
    lhu     x27, 0(tp)
    mul     x27, x27, s1
    add     x11, x10, x5
    .option rvc
    c.addi  tp, -2
    c.mv    t2, a1
    .option norvc
.Lintt_j:
    .option rvc
    c.lw    x12, 0(x10)
    c.lw    x13, 0(x11)
    .option norvc
    add     x14, x13, x8
    sub     x14, x14, x12
    .option rvc
    c.add   x12, x13
    c.sw    x12, 0(x10)
    .option norvc
    srli    x13, x14, 16
    and     x15, x14, x26
    mul     a3, a3, x27
    mul     a5, a5, x27
    mulhu   a3, a3, gp
    mulhu   a5, a5, gp
    slli    x13, x13, 16
    .option rvc
    c.or    x13, x15
    c.sw    x13, 0(x11)
    c.addi  x10, 4
    c.addi  x11, 4
    .option norvc
    bne     a0, t2, .Lintt_j
    addi    x10, x11, 0
    bne     a0, t1, .Lintt_start
    slli    x8, x8, 1
    addi    x12, x0, 32
    bne     t0, a2, .Lintt_nomid
    .option rvc
    c.swsp  x4, 24(sp)
    c.addi4spn x10, sp, 544
    c.lwsp  x11, 16(sp)
    c.lw    x11, 4(x11)
    c.jal   scale_poly
    c.lwsp  x4, 24(sp)
    .option norvc
    slli    x8, x3, 16
    or      x8, x8, x3
.Lintt_nomid:
    slli    x5, x5, 1
    addi    x12, x0, 128
    ble     t0, a2, .Lintt_len
    lw      x12, 16(x2)
    .option rvc
    c.lw    x8, 8(x12)
    c.lw    x9, 12(x12)
    .option norvc
    slli    x7, x3, 2
    addi    x5, x2, 544
    addi    x6, x5, 256
.Lintt_p3:
    lw      x10, 0(x5)
    lw      x11, 256(x5)
    and     x12, x10, x26
    and     x13, x11, x26
    jal     ra, .Lintt_l6_1
    nop
    .option rvc
    c.mv    x4, x12
    c.mv    x27, x13
    .option norvc
    srli    x12, x10, 16
    srli    x13, x11, 16
    .option rvc
    c.jal   .Lintt_l6_1
    c.slli  x12, 16
    .option norvc
    or      x12, x12, x4
    slli    x13, x13, 16
    or      x13, x13, x27
    sw      x12, 0(x5)
    sw      x13, 256(x5)
    addi    x5, x5, 4
    bne     t0, t1, .Lintt_p3
    j       .Lcmd_done
    .balign 4
.Lintt_l6_1:
    add     x14, x12, x13
    add     x15, x13, x7
    sub     x15, x15, x12
    mul     a4, a4, s0
    mul     a5, a5, s1
    mulhu   a2, a4, gp
    mulhu   a3, a5, gp
    jalr    x0, x1, 0
    .balign 4
.Lcmd_bmac:
    lw      x4, 16(x2)
    .option rvc
    c.addi4spn x10, sp, 32
    c.addi4spn x11, sp, 544
    .option norvc
    addi    x4, x4, 252
    srli    x7, x12, 2
    andi    x7, x7, 7
    andi    x13, x12, 3
    srli    x14, x13, 1
    .option rvc
    c.xor   x14, x13
    c.andi  x14, 1
    c.swsp  x14, 4(sp)
    c.li    x5, 0
    c.li    x6, 0
    c.lui   x12, 1
    .option norvc
    addi    x14, x10, 512
    .option rvc
    c.addi  x12, -1
    c.swsp  x14, 24(sp)
    .option norvc
.Lbmac_loop:
    lhu     x27, 0(tp)
    addi    x4, x4, 2
    .option rvc
    c.lwsp  x14, 16(sp)
    c.lw    x14, 0(x14)
    .option norvc
    mul     x27, x27, a4
    jal     ra, .Lbmac_1p
    sub     x27, x0, x27
    addi    x27, x27, 1
    .option rvc
    c.jal   .Lbmac_1p
    c.lwsp  x14, 24(sp)
    .option norvc
    bne     a0, a4, .Lbmac_loop
.Lbmac_after:
    .option rvc
    c.lwsp  x13, 28(sp)
    c.andi  x13, 2
    .option norvc
    beq     x13, x0, .Lcmd_done
    .option rvc
    c.addi4spn x10, sp, 544
    c.addi4spn x11, sp, 544
    .option norvc
    addi    x12, x11, 512
    .option rvc
    c.lwsp  x14, 16(sp)
    c.lw    x14, 0(x14)
    .option norvc
.Lbmac_red:
    .option rvc
    c.lw    x13, 0(x10)
    c.lw    x15, 4(x10)
    .option norvc
    mul     a3, a3, a4
    mul     a5, a5, a4
    mulhu   a3, a3, gp
    mulhu   a5, a5, gp
    slli    x15, x15, 16
    .option rvc
    c.or    x13, x15
    c.sw    x13, 0(x11)
    c.addi  x10, 8
    c.addi  x11, 4
    .option norvc
    bne     a1, a2, .Lbmac_red
    lw      x13, 28(x2)
    andi    x13, x13, 32
    beq     x13, x0, .Lcmd_done
    lw      x12, 16(x2)
    .option rvc
    c.addi4spn x10, sp, 544
    c.lw    x11, 24(x12)
    c.jal   scale_poly
    c.j     .Lcmd_done
    .option norvc
    .balign 4
.Lrd12_reg:
    addi    x15, x0, 12
    bge     t1, a5, 1f
    addi    x15, x19, 0
    sll     a4, a5, t1
    or      x14, x5, x14
    .option rvc
    c.and   x14, x12
    c.li    x5, 12
    .option norvc
    sub     x5, x5, x6
    srl     t0, a5, t0
    addi    x6, x6, 16
    .option rvc
    c.addi  x6, 4
    c.j     2f
    .option norvc
1:
    and     x14, x5, x12
    srli    x5, x5, 12
    .option rvc
    c.addi  x6, -8
    c.addi  x6, -4
    .option norvc
2:
    jalr    x0, x26, 0
    .balign 4
.Lbmac_1p:
    addi    x14, x0, 5
    beq     t2, a4, 1f
.Lb16_rd_mac:
    jal     x26, read_fifo_sel
    srli    x14, x15, 16
    slli    x15, x15, 16
    .option rvc
    c.srli  x15, 16
    c.j     .Lbmac_core
    .option norvc
1:
    jal     x26, .Lrd12_reg
    addi    x8, x14, 0
    jal     x26, .Lrd12_reg
    addi    x15, x8, 0
.Lbmac_core:
    lhu     s0, 0(a0)
    lhu     s1, 2(a0)
    addi    x10, x10, 4
    mul     x26, s1, x27
    mulhu   x26, x26, gp
    mul     x26, x26, a4
    mul     s1, a5, s1
    mul     a5, a5, s0
    mul     a4, a4, s0
    .option rvc
    c.add   x26, x15
    c.add   x9, x14
    c.lwsp  x14, 4(sp)
    c.beqz  x14, 3f
    .option norvc
    .option rvc
    c.lw    x15, 0(x11)
    c.lw    x14, 4(x11)
    c.add   x26, x15
    c.add   x9, x14
    .option norvc
3:
    sw      x26, 0(x11)
    sw      x9, 4(x11)
    .option rvc
    c.addi  x11, 8
    c.jr    x1
    .option norvc
    .balign 4
.Lcmd_cbd:
    andi    x10, x12, 1
    jal     x26, get_buf_ptr
    .option rvc
    c.swsp  x10, 24(sp)
    c.li    x13, 4
    .option norvc
    srli    x7, x12, 4
    andi    x7, x7, 7
    blt     t2, a3, 1f
    addi    x13, x7, -4
    slli    x13, x13, 8
    addi    x13, x13, 544
    .option rvc
    c.add   x13, x2
    c.swsp  x13, 4(sp)
    .option norvc
1:
    andi    x13, x12, 2
    .option rvc
    c.lwsp  x14, 16(sp)
    c.bnez  x13, .Lcbd3_run
    .option norvc
    andi    x27, x12, 128
    .option rvc
    c.lw    x8, 28(x14)
    c.lw    x9, 32(x14)
    .option norvc
    lw      x5, 36(x14)
    lw      x6, 40(x14)
    lw      x4, 44(x14)
    addi    x11, x10, 512
.Lcbd2_loop:
    jal     ra, .Lcbd_get_word
    xor     x12, x15, x5
    srli    x13, x12, 1
    .option rvc
    c.and   x13, x8
    c.sub   x12, x13
    .option norvc
    and     x13, x12, x9
    .option rvc
    c.srli  x12, 2
    c.and   x12, x9
    c.add   x12, x13
    c.li    x13, 4
    .option norvc
    li      a4, 0x00001001
.Lcbd2_p:
    andi    x15, x12, 255
    mul     a5, a5, a4
    and     x15, x15, x4
    beq     x27, x0, 1f
    lw      x26, 0(x10)
    .option rvc
    c.add   x15, x26
    c.j     2f
    .option norvc
1:
    add     x15, x15, x6
2:
    sw      x15, 0(x10)
    .option rvc
    c.srli  x12, 8
    c.addi  x10, 4
    c.addi  x13, -1
    c.bnez  x13, .Lcbd2_p
    .option norvc
    bne     a0, a1, .Lcbd2_loop
    j       .Lcbd_post_ntt
.Lcbd3_run:
    .option rvc
    c.lw    x8, 104(x14)
    c.lw    x9, 108(x14)
    .option norvc
    lw      x5, 112(x14)
    lw      x6, 120(x14)
    lw      x4, 44(x14)
    addi    x11, x10, 512
.Lcbd3_loop:
    .option rvc
    c.jal   .Lcbd_get_word
    c.mv    x12, x15
    .option norvc
    srli    x27, x15, 24
    .option rvc
    c.jal   .Lcbd3_24b
    c.jal   .Lcbd_get_word
    .option norvc
    slli    x12, x15, 8
    or      x12, x12, x27
    srli    x27, x15, 16
    .option rvc
    c.jal   .Lcbd3_24b
    c.jal   .Lcbd_get_word
    .option norvc
    slli    x12, x15, 16
    or      x12, x12, x27
    srli    x27, x15, 8
    jal     ra, .Lcbd3_24b
    .option rvc
    c.mv    x12, x27
    c.jal   .Lcbd3_24b
    .option norvc
    bne     a0, a1, .Lcbd3_loop
.Lcbd_post_ntt:
    lw      x12, 28(x2)
    andi    x13, x12, 4
    beq     x13, x0, 1f
    .option rvc
    c.lwsp  x10, 24(sp)
    c.jal   do_ntt
    .option norvc
1:
    lw      x12, 28(x2)
    andi    x13, x12, 8
.Lpost_canon_chk:
    beq     x13, x0, .Lcmd_done
    .option rvc
    c.lwsp  x10, 24(sp)
    c.lwsp  x11, 16(sp)
    c.lw    x11, 4(x11)
    c.jal   scale_poly
    .option norvc
    j       .Lcmd_done
    .balign 4
.Lcbd_get_word:
    addi    x14, x0, 4
    bge     t2, a4, 1f
    jal     x26, read_fifo_sel
    jalr    x0, x1, 0
1:
    lw      x14, 4(x2)
    .option rvc
    c.lw    x15, 0(x14)
    c.addi  x14, 4
    c.swsp  x14, 4(sp)
    c.jr    x1
    .option norvc
    .balign 4
.Lcbd3_24b:
    xor     x12, x12, x9
    srli    x13, x12, 1
    srli    x14, x12, 2
    and     x12, x12, x8
    .option rvc
    c.and   x13, x8
    c.and   x14, x8
    c.add   x12, x13
    c.add   x12, x14
    .option norvc
    srli    x13, x12, 3
    .option rvc
    c.li    x15, 2
    c.add   x12, x13
    .option norvc
    and     x12, x12, x5
    addi    x14, x0, 1025
1:
    andi    x13, x12, 511
    mul     a3, a3, a4
    and     x13, x13, x4
    .option rvc
    c.add   x13, x6
    c.sw    x13, 0(x10)
    c.srli  x12, 12
    c.addi  x10, 4
    c.addi  x15, -1
    c.bnez  x15, 1b
    .option norvc
    jalr    x0, x1, 0
    .balign 4
.Lcmd_enc_comp:
    andi    x13, x12, 16
    beq     x13, x0, 1f
    sw      x0, 12(x2)
1:
    srli    x10, x12, 2
    andi    x10, x10, 1
    jal     x26, get_buf_ptr
    jal     x26, .Lget_ctbl
    lw      x6, 4(x14)
    beq     x6, x0, 2f
    lw      x7, 8(x14)
    andi    x15, x12, 128
    beq     x15, x0, 2f
    lw      x7, 12(x14)
2:
    addi    x15, x0, 32
    sub     x4, x15, x5
    andi    x27, x12, 8
    srli    x26, x12, 5
    andi    x26, x26, 3
    addi    x11, x10, 512
    .option rvc
    c.li    x8, 0
    c.li    x9, 0
    .option norvc
.Lenc_loop:
    lhu     a3, 0(a0)
    addi    x10, x10, 2
    beq     x6, x0, .Lenc_pack
    mul     a3, a3, t1
    add     x13, x13, x7
    srl     a3, a3, tp
.Lenc_pack:
    sll     a4, a3, s1
    .option rvc
    c.or    x8, x14
    c.add   x9, x5
    .option norvc
    addi    x15, x0, 32
    blt     s1, a5, .Lenc_nxt
    beq     x27, x0, .Lenc_emit
    .option rvc
    c.mv    x14, x19
    c.xor   x14, x8
    c.lwsp  x15, 12(sp)
    c.or    x15, x14
    c.swsp  x15, 12(sp)
    c.j     .Lenc_sh
    .option norvc
.Lenc_emit:
    addi    x19, x8, 0
    beq     x26, x0, .Lenc_sh
    addi    x15, x0, 1
    bne     x26, a5, 1f
    .option rvc
    c.mv    x16, x8
    c.j     .Lenc_sh
    .option norvc
1:
    addi    x17, x8, 0
.Lenc_sh:
    addi    x9, x9, -32
    sub     x15, x5, x9
    srl     s0, a3, a5
.Lenc_nxt:
    bne     a0, a1, .Lenc_loop
    bne     x27, x0, .Lcmd_done
    j       .Lcmd_done_wait
    .balign 4
.Lcmd_dec_decomp:
    andi    x13, x12, 16
    beq     x13, x0, 1f
    sw      x0, 12(x2)
1:
    srli    x10, x12, 2
    andi    x10, x10, 1
    jal     x26, get_buf_ptr
    sw      x10, 24(x2)
    jal     x26, .Lget_ctbl
    addi    x15, x0, 1
    sll     t1, a5, t0
    addi    x6, x6, -1
    addi    x13, x5, -1
    sll     t2, a5, a3
    andi    x27, x12, 8
    .option rvc
    c.li    x15, 12
    c.lwsp  x4, 12(sp)
    c.li    x8, 0
    c.li    x9, 0
    .option norvc
    sub     x26, x5, x15
    addi    x11, x10, 512
.Ldec_loop:
    bge     s1, t0, .Ldec_have
    addi    x14, x19, 0
    sll     a5, a4, s1
    or      x13, x8, x15
    and     x13, x13, x6
    sub     x15, x5, x9
    srl     s0, a4, a5
    addi    x9, x9, 32
    sub     x9, x9, x5
    j       .Ldec_got
.Ldec_have:
    and     x13, x8, x6
    srl     s0, s0, t0
    sub     x9, x9, x5
.Ldec_got:
    bne     x26, x0, .Ldec_mul
    sltu    a4, a3, gp
    xori    a4, a4, 1
    or      x4, x4, x14
    j       .Ldec_st
.Ldec_mul:
    mul     a3, a3, gp
    add     x13, x13, x7
    srl     a3, a3, t0
.Ldec_st:
    beq     x27, x0, 3f
    lhu     a4, 0(a0)
    add     x13, x13, x14
3:
    sh      a3, 0(a0)
    addi    x10, x10, 2
    bne     a0, a1, .Ldec_loop
    .option rvc
    c.swsp  x4, 12(sp)
    c.lwsp  x12, 28(sp)
    .option norvc
    andi    x13, x12, 32
    beq     x13, x0, .Lcmd_done
    lw      x10, 24(x2)
    jal     ra, do_ntt
    j       .Lcmd_done
    .balign 4
.Lcmd_poly_op:
    addi    x13, x0, 2
    bge     a2, a3, .Lpop_flag
    .option rvc
    c.addi4spn x10, sp, 544
    c.addi4spn x11, sp, 32
    .option norvc
    addi    x15, x10, 512
    slli    x6, x3, 16
    or      x6, x6, x3
.Lpop_loop:
    lw      x13, 0(x10)
    .option rvc
    c.lw    x14, 0(x11)
    c.bnez  x12, 1f
    .option norvc
    .option rvc
    c.add   x13, x14
    c.j     2f
    .option norvc
1:
    add     x14, x14, x6
    sub     x13, x14, x13
2:
    sw      x13, 0(x10)
    .option rvc
    c.addi  x10, 4
    c.addi  x11, 4
    .option norvc
    bne     a0, a5, .Lpop_loop
    addi    x10, x2, 544
    .option rvc
    c.lwsp  x11, 16(sp)
    c.lw    x11, 4(x11)
    .option norvc
    jal     ra, scale_poly
    j       .Lcmd_done
.Lpop_flag:
    .option rvc
    c.lwsp  x10, 12(sp)
    c.mv    x19, x10
    .option norvc
    j       .Lcmd_done_wait
    .balign 4
.Lcmd_cmov:
    .option rvc
    c.andi  x12, 1
    c.bnez  x12, 3f
    .option norvc
    .option rvc
    c.mv    x10, x19
    c.j     4f
    .option norvc
3:
    addi    x10, x18, 0
4:
    .option rvc
    c.lwsp  x11, 12(sp)
    c.or    x10, x11
    .option norvc
    sub     x11, x0, x10
    .option rvc
    c.or    x10, x11
    c.addi4spn x12, sp, 544
    .option norvc
    srai    x8, x10, 31
    addi    x13, x12, 64
1:
    addi    x10, x19, 0
    .option rvc
    c.sw    x10, 0(x12)
    c.addi  x12, 4
    .option norvc
    bne     a2, a3, 1b
    addi    x12, x2, 544
    addi    x13, x12, 32
2:
    lw      x10, 0(x12)
    .option rvc
    c.lw    x11, 32(x12)
    c.xor   x11, x10
    c.and   x11, x8
    c.xor   x10, x11
    c.mv    x19, x10
    c.addi  x12, 4
    .option norvc
    bne     a2, a3, 2b
    j       .Lcmd_done_wait
    .section .rodata
    .balign 4
.Lp_consts:
    .word   0x6ba8f301
    .word   0x0013afb8
    .word   0x912fe8a0
    .word   0x94921c26
    .word   0x5b075b07
    .word   0x00000000
    .word   0x97f44fac
    .word   0x55555555
    .word   0x33333333
    .word   0xCCCCCCCC
    .word   0x0CFF0CFF
    .word   0x00070007
    .word   1, 0x0013afb3, 0x40001ca6, 0x3fd8bd40
    .word   4, 0x0013afb3, 0x0800394c, 0x07d8d9e6
    .word   10, 0x0013afb6, 0x00200924, 0xfff8a9b8
    .word   12, 0
    .word   0x00249249
    .word   0x00E38E38
    .word   0x001C71C7
    .word   0x00000000
    .word   0x0CFE0CFE
    .hword  1976, 950, 1381, 856, 720, 3163, 18, 1161
    .hword  1242, 213, 1862, 255, 2299, 145, 2471, 1252
    .hword  2321, 1564, 2638, 372, 64, 799, 1999, 769
    .hword  1442, 3126, 1867, 2242, 1388, 2972, 2365, 1073
    .hword  1805, 1572, 2958, 1038, 1682, 1961, 1873, 2629
    .hword  2735, 1635, 2149, 457, 1940, 1957, 1713, 2296
    .hword  1640, 2581, 41, 980, 1851, 1210, 1794, 2527
    .hword  613, 1255, 265, 2112, 1652, 26, 1040, 500
    .hword  302, 2834, 174, 1236, 2253, 507, 306, 3092
    .hword  1140, 292, 1693, 1006, 2464, 2465, 2059, 1310
    .hword  2838, 3285, 1569, 2995, 1088, 267, 693, 3086
    .hword  1211, 3207, 1778, 1495, 293, 589, 257, 1596
    .hword  724, 92, 351, 1001, 1962, 47, 1880, 1416
    .hword  3218, 1163, 3243, 1111, 3019, 3308, 2489, 2413
    .hword  1248, 600, 697, 15, 1506, 596, 537, 3011
    .hword  434, 1361, 1176, 2614, 1452, 442, 1035, 1842
    .text
