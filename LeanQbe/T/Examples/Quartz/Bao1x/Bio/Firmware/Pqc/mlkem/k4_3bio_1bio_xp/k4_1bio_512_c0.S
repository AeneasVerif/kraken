/* XP-2 K4-C Turbo ML-KEM-512 (k=2, eta1=3, du=10, dv=4) Core 0 (FIFO=x16, EV=0x01000000, 256B=1) */
    .text
    .option norvc
    .balign 4
    .globl _start
_start:
    lui     x2, 1
    addi    x2, x2, -1072
    lui     x3, 1
    addi    x3, x3, -767
    jal     ra, load_tw_base
    lw      x11, -24(x14)
    .option rvc
    c.swsp  x11, 32(sp)
    c.swsp  x0, 8(sp)
    .option norvc
    j       .Lcmd_loop
    .balign 4
load_tw_base:
    la      a4, .Ltw_table
    jalr    x0, x1, 0
    .balign 4
fn_swar_pl:
    srli    x8, x9, 16
    and     x9, x9, x11
    mul     s0, s0, x27
    mul     s1, s1, x27
    mulhu   s0, s0, gp
    mulhu   s1, s1, gp
    slli    x8, x8, 16
    .option rvc
    c.or    x8, x9
    c.jr    x1
    .option norvc
    .balign 4
mul_zu_qinv:
    lw      x8, 32(x2)
    mul     x27, x27, s0
    jalr    x0, x1, 0
    .balign 4
scale_poly0:
    sw      x1, 36(x2)
    .option rvc
    c.addi4spn x10, sp, 560
    c.lui   x13, 1
    c.lui   x11, 16
    c.addi  x11, -1
    .option norvc
.Lsp0_loop:
    .option rvc
    c.lw    x9, 0(x10)
    c.jal   fn_swar_pl
    c.sw    x8, 0(x10)
    c.addi  x10, 4
    .option norvc
    bne     a0, a3, .Lsp0_loop
    .option rvc
    c.lwsp  x1, 36(sp)
    c.jr    x1
    .option norvc
    .balign 4
read_words:
    addi    x12, x16, 0
    .option rvc
    c.sw    x12, 0(x10)
    c.addi  x10, 4
    .option norvc
    bne     a0, a1, read_words
    jalr    x0, x1, 0
    .balign 4
emit_poly0:
    .option rvc
    c.addi4spn x10, sp, 560
    c.lui   x11, 1
    .option norvc
.Lep0_loop:
    lw      x12, 0(x10)
    .option rvc
    c.mv    x16, x12
    c.addi  x10, 4
    .option norvc
    bne     a0, a1, .Lep0_loop
    jalr    x0, x1, 0
    .balign 4
init_bitunpack:
    addi    x10, x2, 560
    .option rvc
    c.lui   x11, 1
    c.li    x8, 0
    c.li    x9, 0
    c.jr    x1
    .option norvc
    .balign 4
bitunpack_read:
    bge     s1, a4, .Lbur_have
    addi    x12, x16, 0
    sll     t1, a2, s1
    or      x8, x8, x6
    addi    x6, x0, 32
    sub     x6, x6, x9
    srl     t2, a2, t1
    addi    x9, x9, 32
.Lbur_have:
    and     x13, x8, x15
    srl     s0, s0, a4
    sub     x9, x9, x14
    addi    x5, x0, 32
    sub     x5, x5, x14
    ble     s1, t0, .Lbur_ret
    sll     t1, t2, t0
    or      x8, x8, x6
    srl     t2, t2, a4
.Lbur_ret:
    jalr    x0, x1, 0
    .balign 4
fn_radix8_ct:
    .option rvc
    c.swsp  x1, 36(sp)
    c.lwsp  x4, 12(sp)
    .option norvc
    lhu     x27, 0(tp)
    jal     ra, mul_zu_qinv
    .option rvc
    c.mv    x9, x5
    c.jal   fn_swar_pl
    .option norvc
    sub     x5, x12, x8
    addi    x9, x6, 0
    .option rvc
    c.add   x12, x8
    c.jal   fn_swar_pl
    .option norvc
    sub     x6, x13, x8
    addi    x9, x7, 0
    .option rvc
    c.add   x13, x8
    c.jal   fn_swar_pl
    .option norvc
    sub     x7, x14, x8
    addi    x9, x26, 0
    .option rvc
    c.add   x14, x8
    c.jal   fn_swar_pl
    .option norvc
    sub     x26, x15, x8
    .option rvc
    c.lwsp  x4, 16(sp)
    c.add   x15, x8
    .option norvc
    lhu     x27, 0(tp)
    jal     ra, mul_zu_qinv
    .option rvc
    c.mv    x9, x14
    c.jal   fn_swar_pl
    .option norvc
    sub     x14, x12, x8
    addi    x9, x15, 0
    .option rvc
    c.add   x12, x8
    c.jal   fn_swar_pl
    .option norvc
    sub     x15, x13, x8
    add     x13, x13, x8
    lhu     x27, 2(tp)
    jal     ra, mul_zu_qinv
    .option rvc
    c.mv    x9, x7
    c.jal   fn_swar_pl
    .option norvc
    sub     x7, x5, x8
    addi    x9, x26, 0
    .option rvc
    c.add   x5, x8
    c.jal   fn_swar_pl
    .option norvc
    sub     x26, x6, x8
    .option rvc
    c.lwsp  x4, 24(sp)
    c.add   x6, x8
    .option norvc
    lhu     x27, 0(tp)
    jal     ra, mul_zu_qinv
    .option rvc
    c.mv    x9, x13
    c.jal   fn_swar_pl
    .option norvc
    sub     x13, x12, x8
    add     x12, x12, x8
    lhu     x27, 2(tp)
    jal     ra, mul_zu_qinv
    .option rvc
    c.mv    x9, x15
    c.jal   fn_swar_pl
    .option norvc
    sub     x15, x14, x8
    add     x14, x14, x8
    lhu     x27, 4(tp)
    jal     ra, mul_zu_qinv
    .option rvc
    c.mv    x9, x6
    c.jal   fn_swar_pl
    .option norvc
    sub     x6, x5, x8
    add     x5, x5, x8
    lhu     x27, 6(tp)
    jal     ra, mul_zu_qinv
    .option rvc
    c.mv    x9, x26
    c.jal   fn_swar_pl
    .option norvc
    sub     x26, x7, x8
    lw      x1, 36(x2)
    .option rvc
    c.add   x7, x8
    c.jr    x1
    .option norvc
    .balign 4
ntt_core:
    .option rvc
    c.swsp  x1, 40(sp)
    c.addi4spn x10, sp, 560
    .option norvc
    addi    x11, x10, 256
    lui     x27, 0x5b076
    addi    x27, x27, -1273
.Lntt_bias:
    .option rvc
    c.lw    x12, 0(x10)
    c.add   x12, x27
    c.sw    x12, 0(x10)
    c.addi  x10, 4
    .option norvc
    bne     a0, a1, .Lntt_bias
    lui     x11, 16
    .option rvc
    c.addi  x11, -1
    c.jal   load_tw_base
    .option norvc
    addi    x12, x14, 2
    .option rvc
    c.addi4spn x10, sp, 560
    c.swsp  x12, 12(sp)
    .option norvc
    addi    x12, x14, 4
    sw      x12, 16(x2)
    addi    x12, x14, 8
    sw      x12, 24(x2)
    addi    x12, x10, 64
    sw      x12, 28(x2)
.Lntt_p1:
    .option rvc
    c.lw    x12, 0(x10)
    c.lw    x13, 64(x10)
    .option norvc
    lw      x14, 128(x10)
    lw      x15, 192(x10)
    lw      x5, 256(x10)
    lw      x6, 320(x10)
    lw      x7, 384(x10)
    lw      x26, 448(x10)
    jal     ra, fn_radix8_ct
    .option rvc
    c.sw    x12, 0(x10)
    c.sw    x13, 64(x10)
    .option norvc
    sw      x14, 128(x10)
    sw      x15, 192(x10)
    sw      x5, 256(x10)
    sw      x6, 320(x10)
    sw      x7, 384(x10)
    sw      x26, 448(x10)
    .option rvc
    c.addi  x10, 4
    c.lwsp  x8, 28(sp)
    .option norvc
    bne     a0, s0, .Lntt_p1
    jal     ra, load_tw_base
    addi    x12, x14, 16
    .option rvc
    c.addi4spn x10, sp, 560
    c.swsp  x12, 12(sp)
    .option norvc
    addi    x12, x14, 32
    sw      x12, 16(x2)
    addi    x12, x14, 64
    sw      x12, 24(x2)
.Lntt_p2_blk:
    addi    x8, x10, 8
    sw      x8, 28(x2)
.Lntt_p2_j:
    .option rvc
    c.lw    x12, 0(x10)
    c.lw    x13, 8(x10)
    c.lw    x14, 16(x10)
    c.lw    x15, 24(x10)
    .option norvc
    lw      x5, 32(x10)
    lw      x6, 40(x10)
    lw      x7, 48(x10)
    lw      x26, 56(x10)
    jal     ra, fn_radix8_ct
    .option rvc
    c.sw    x12, 0(x10)
    c.sw    x13, 8(x10)
    c.sw    x14, 16(x10)
    c.sw    x15, 24(x10)
    .option norvc
    sw      x5, 32(x10)
    sw      x6, 40(x10)
    sw      x7, 48(x10)
    sw      x26, 56(x10)
    .option rvc
    c.addi  x10, 4
    c.lwsp  x8, 28(sp)
    .option norvc
    bne     a0, s0, .Lntt_p2_j
    addi    x10, x10, 56
    .option rvc
    c.lwsp  x8, 12(sp)
    c.addi  x8, 2
    c.swsp  x8, 12(sp)
    c.lwsp  x8, 16(sp)
    c.addi  x8, 4
    c.swsp  x8, 16(sp)
    c.lwsp  x8, 24(sp)
    c.addi  x8, 8
    c.swsp  x8, 24(sp)
    c.lui   x8, 1
    .option norvc
    bne     a0, s0, .Lntt_p2_blk
    jal     ra, load_tw_base
    .option rvc
    c.addi4spn x10, sp, 560
    c.lui   x5, 1
    .option norvc
    addi    x4, x14, 128
.Lntt_p3:
    .option rvc
    c.lw    x12, 0(x10)
    c.lw    x13, 4(x10)
    .option norvc
    lhu     x27, 0(tp)
    lw      x8, 32(x2)
    mul     x27, x27, s0
    srli    x8, x13, 16
    and     x9, x13, x11
    mul     s0, s0, x27
    mul     s1, s1, x27
    mulhu   s0, s0, gp
    mulhu   s1, s1, gp
    .option rvc
    c.slli  x8, 16
    c.or    x8, x9
    .option norvc
    sub     x13, x12, x8
    add     x12, x12, x8
    .option rvc
    c.sw    x12, 0(x10)
    c.sw    x13, 4(x10)
    c.addi  x10, 8
    c.addi  x4, 2
    .option norvc
    bne     a0, t0, .Lntt_p3
    .option rvc
    c.lwsp  x1, 40(sp)
    c.jr    x1
    .option norvc
    .balign 4
intt_core:
    .option rvc
    c.swsp  x1, 40(sp)
    c.swsp  x10, 12(sp)
    c.jal   load_tw_base
    c.lwsp  x9, 32(sp)
    .option norvc
    addi    x4, x14, 252
    .option rvc
    c.li    x5, 4
    c.addi  x4, 2
    .option norvc
    slli    x8, x3, 16
    or      x8, x8, x3
    .option rvc
    c.lui   x26, 16
    c.addi  x26, -1
    .option norvc
.Lintt_len:
    .option rvc
    c.addi4spn x10, sp, 560
    c.lui   x6, 1
    .option norvc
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
    c.addi4spn x10, sp, 560
    c.lui   x12, 1
    c.jal   load_tw_base
    c.li    x6, 0
    .option norvc
    lw      x11, -32(x14)
.Lintt_mid8:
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
    xori    t1, t1, 1
    bne     x6, x0, .Lintt_mid8
    addi    x10, x10, 56
    bne     a0, a2, .Lintt_mid8
    slli    x8, x3, 16
    or      x8, x8, x3
    slli    x8, x8, 2
.Lintt_nomid:
    slli    x5, x5, 1
    addi    x12, x0, 128
    ble     t0, a2, .Lintt_len
    jal     ra, load_tw_base
    .option rvc
    c.lwsp  x5, 12(sp)
    c.slli  x5, 3
    .option norvc
    sub     x14, x14, x5
    lw      x7, -8(x14)
    lw      x27, -20(x14)
    addi    x10, x2, 560
    addi    x5, x10, 256
    slli    x6, x3, 4
.Lintt_p2:
    lhu     a2, 0(a0)
    lhu     a3, 256(a0)
    add     x8, x12, x13
    add     x9, x13, x6
    sub     x9, x9, x12
    mul     s0, s0, t2
    mulhu   s0, s0, gp
    mul     s1, s1, x27
    mulhu   s1, s1, gp
    sh      s0, 0(a0)
    sh      s1, 256(a0)
    addi    x10, x10, 2
    bne     a0, t0, .Lintt_p2
    .option rvc
    c.lwsp  x1, 40(sp)
    c.jr    x1
    .option norvc
    .balign 4
cbd2_poly0:
    sw      x1, 40(x2)
    .option rvc
    c.mv    x4, x12
    c.jal   init_bitunpack
    .option norvc
    lui     x8, 0x55555
    addi    x8, x8, 1365
    lui     x9, 0x33333
    addi    x9, x9, 819
    lui     x7, 0xccccd
    addi    x7, x7, -820
.Lcbd2_loop:
    addi    x12, x16, 0
    xor     x12, x12, x7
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
    c.li    x5, 8
    .option norvc
    bne     x4, x0, .Lcbd2_nib_add
.Lcbd2_nib_st:
    andi    x14, x12, 15
    .option rvc
    c.addi  a4, -2
    c.srli  a2, 4
    .option norvc
    srai    x15, x14, 31
    and     x15, x15, x3
    add     x14, x14, x15
    sh      a4, 0(a0)
    .option rvc
    c.addi  a0, 2
    c.addi  t0, -1
    .option norvc
    bne     x5, x0, .Lcbd2_nib_st
    bne     a0, a1, .Lcbd2_loop
    .option rvc
    c.lwsp  x1, 40(sp)
    c.jr    x1
    .option norvc
.Lcbd2_nib_add:
    andi    x14, x12, 15
    .option rvc
    c.addi  a4, -2
    c.srli  a2, 4
    .option norvc
    lh      a5, 0(a0)
    add     x14, x14, x15
    sh      a4, 0(a0)
    .option rvc
    c.addi  a0, 2
    c.addi  t0, -1
    .option norvc
    bne     x5, x0, .Lcbd2_nib_add
    bne     a0, a1, .Lcbd2_loop
    .option rvc
    c.lwsp  x1, 40(sp)
    c.jr    x1
    .option norvc
    .balign 4
cbd3_to_poly0:
    .option rvc
    c.swsp  x1, 40(sp)
    c.jal   init_bitunpack
    .option norvc
    lui     x15, 0x1000
    .option rvc
    c.li    x14, 24
    c.addi  x15, -1
    .option norvc
    lui     x26, 0x249
    addi    x26, x26, 585
.Lcbd3_loop:
    jal     ra, bitunpack_read
    and     x5, x13, x26
    srli    x6, x13, 1
    and     x6, x6, x26
    add     x5, x5, x6
    srli    x6, x13, 2
    and     x6, x6, x26
    .option rvc
    c.li    x4, 4
    c.add   x5, x6
    .option norvc
.Lcbd3_e4_lp:
    andi    x12, x5, 7
    srli    x6, x5, 3
    andi    x6, x6, 7
    sub     x12, x12, x6
    srai    x6, x12, 31
    and     x6, x6, x3
    add     x12, x12, x6
    sh      a2, 0(a0)
    srli    x5, x5, 6
    .option rvc
    c.addi  x4, -1
    c.addi  x10, 2
    .option norvc
    bne     x4, x0, .Lcbd3_e4_lp
    bne     a0, a1, .Lcbd3_loop
    .option rvc
    c.lwsp  x1, 40(sp)
    c.jr    x1
    .option norvc
    .balign 4
enc12_poly0_canon:
    .option rvc
    c.addi4spn x10, sp, 560
    c.lui   x11, 1
    c.lui   x15, 1
    c.addi  x15, -1
    c.li    x8, 0
    c.li    x9, 0
    .option norvc
    addi    x14, x0, 32
.Lenc12_loop:
    lw      x12, 0(x10)
    and     x13, x12, x15
    srli    x12, x12, 16
    .option rvc
    c.slli  x12, 12
    c.or    x12, x13
    .option norvc
    sll     a3, a2, s1
    .option rvc
    c.or    x8, x13
    c.addi  x9, 24
    .option norvc
    blt     s1, a4, .Lenc12_nxt
    addi    x16, x8, 0
    .option rvc
    c.addi  x9, -32
    c.beqz  x9, .Lenc12_z
    .option norvc
    .option rvc
    c.li    x13, 24
    c.sub   x13, x9
    .option norvc
    srl     s0, a2, a3
    j       .Lenc12_nxt
.Lenc12_z:
    addi    x8, x0, 0
.Lenc12_nxt:
    addi    x10, x10, 4
    bne     a0, a1, .Lenc12_loop
    jalr    x0, x1, 0
    .balign 4
compress_poly0_d:
    .option rvc
    c.swsp  x1, 40(sp)
    c.jal   init_bitunpack
    .option norvc
    jal     ra, load_tw_base
    lw      x14, -32(x14)
    addi    x15, x0, 32
    .option rvc
    c.sub   x15, x13
    c.lwsp  x4, 44(sp)
    .option norvc
    addi    x26, x0, 32
.Lcompd_loop:
    lh      a2, 0(a0)
    mul     a2, a2, a4
    add     x12, x12, x7
    srl     a2, a2, a5
    sll     t0, a2, s1
    or      x8, x8, x5
    add     x9, x9, x13
    blt     s1, x26, .Lcompd_next
    bne     x4, x0, .Lcompd_fo
    .option rvc
    c.mv    x16, x8
    c.j     .Lcompd_sh
    .option norvc
.Lcompd_fo:
    .option rvc
    c.mv    x6, x16
    c.lwsp  x5, 8(sp)
    .option norvc
    xor     x6, x6, x8
    or      x5, x5, x6
    sw      x5, 8(x2)
.Lcompd_sh:
    .option rvc
    c.addi  x9, -32
    c.beqz  x9, .Lcompd_z
    .option norvc
    sub     x5, x13, x9
    srl     s0, a2, t0
    j       .Lcompd_next
.Lcompd_z:
    addi    x8, x0, 0
.Lcompd_next:
    addi    x10, x10, 2
    bne     a0, a1, .Lcompd_loop
    .option rvc
    c.lwsp  x1, 40(sp)
    c.jr    x1
    .option norvc
    .balign 4
process_cand_m12:
    lw      x5, 36(x2)
    and     x10, x26, x5
process_cand:
    blez    a3, .Lpc_ret
    bgeu    a0, gp, .Lpc_ret
    bltz    a4, .Lpc_save
    lhu     t2, 0(tp)
    mul     t2, t2, x27
    andi    x5, x13, 1
    beq     x5, x0, .Lpc_ev
    sub     x7, x0, x7
    .option rvc
    c.addi  x7, 1
    c.addi  x4, 2
    .option norvc
.Lpc_ev:
    lhu     t1, 2(a1)
    mul     t2, t1, t2
    mulhu   t2, t2, gp
    mul     t0, a0, t2
    mul     t1, a4, t1
    lhu     t2, 0(a1)
    mul     a5, a4, t2
    add     x5, x5, x15
    mul     a5, a0, t2
    add     x6, x6, x15
    mul     t0, t0, x27
    mulhu   t0, t0, gp
    mul     t1, t1, x27
    mulhu   t1, t1, gp
    slli    x6, x6, 16
    or      x5, x5, x6
    bne     x8, x0, .Lpc_first
    lw      x6, 0(x12)
    add     x5, x5, x6
.Lpc_first:
    sw      x5, 0(x12)
    addi    x14, x0, -1
    .option rvc
    c.addi  x11, 4
    c.addi  x12, 4
    c.addi  x13, -1
    c.jr    x1
    .option norvc
.Lpc_save:
    addi    x14, x10, 0
.Lpc_ret:
    jalr    x0, x1, 0
    .balign 4
.Lcmd_loop:
    .option rvc
    c.mv    x10, x16
    c.mv    x11, x31
    .option norvc
    andi    x12, x10, 255
    .option rvc
    c.swsp  x11, 0(sp)
    c.srli  x10, 8
    c.swsp  x10, 4(sp)
    c.beqz  x12, .Ldo_cbd_ntt
    .option norvc
    .option rvc
    c.addi  x12, -1
    c.beqz  x12, .Ldo_sample_mac
    .option norvc
    addi    x12, x12, -1
    beq     x12, x0, .Ldo_mac_intt
    addi    x12, x12, -1
    beq     x12, x0, .Ldo_decomp_ntt
    addi    x12, x12, -1
    beq     x12, x0, .Ldo_dec12_chk
    addi    x12, x12, -1
    beq     x12, x0, .Ldo_fo_ctrl
    addi    x12, x12, -1
    beq     x12, x0, .Ldo_ntt_intt_raw
    .hword  0x0000
    .balign 4
.Ldo_cbd_ntt:
    lw      x10, 4(x2)
    .option rvc
    c.andi  x10, 1
    c.bnez  x10, .Lcbd_is3
    .option norvc
    addi    x12, x0, 0
    .option rvc
    c.jal   cbd2_poly0
    c.j     .Lcbd_run_ntt
    .option norvc
.Lcbd_is3:
    jal     ra, cbd3_to_poly0
.Lcbd_run_ntt:
    .option rvc
    c.jal   ntt_core
    c.lwsp  x10, 4(sp)
    .option norvc
    andi    x11, x10, 2
    beq     x11, x0, .Lcbd_chk_raw
    jal     ra, load_tw_base
    lw      x27, -32(x14)
    jal     ra, scale_poly0
    jal     ra, enc12_poly0_canon
.Lcbd_chk_raw:
    lw      x10, 4(x2)
    andi    x11, x10, 4
    beq     x11, x0, .Lcmd_done
    jal     ra, emit_poly0
    j       .Lcmd_done
    .balign 4
.Ldo_sample_mac:
    lw      x10, 4(x2)
    srli    x11, x10, 1
    .option rvc
    c.andi  x11, 1
    c.swsp  x11, 44(sp)
    c.andi  x10, 1
    c.beqz  x10, .Lsm_j_init
    .option norvc
    jal     ra, cbd3_to_poly0
    jal     ra, ntt_core
    lw      x27, 32(x2)
    jal     ra, scale_poly0
.Lsm_j_init:
    .option rvc
    c.lui   x5, 1
    c.addi  x5, -1
    c.swsp  x5, 36(sp)
    c.swsp  x0, 12(sp)
    .option norvc
.Lsm_j_loop:
    .option rvc
    c.addi4spn x10, sp, 48
    c.addi4spn x11, sp, 560
    .option norvc
    jal     ra, read_words
    .option rvc
    c.lwsp  x10, 4(sp)
    c.andi  x10, 1
    c.lwsp  x11, 12(sp)
    c.or    x10, x11
    .option norvc
    seqz    s0, a0
    lw      x27, 32(x2)
    jal     ra, load_tw_base
    addi    x4, x14, 128
    .option rvc
    c.addi4spn x11, sp, 48
    c.addi4spn x12, sp, 560
    .option norvc
    addi    x13, x0, 128
    .option rvc
    c.li    x14, -1
    c.mv    x9, x16
    .option norvc
.Lsm_w_loop:
    .option rvc
    c.mv    x26, x16
    c.jal   process_cand_m12
    .option norvc
    srli    x26, x26, 12
    jal     ra, process_cand_m12
    srli    x6, x26, 12
    addi    x26, x16, 0
    andi    x10, x26, 15
    slli    x10, x10, 8
    or      x10, x10, x6
    jal     ra, process_cand
    srli    x26, x26, 4
    jal     ra, process_cand_m12
    srli    x26, x26, 12
    jal     ra, process_cand_m12
    srli    x6, x26, 12
    addi    x26, x16, 0
    andi    x10, x26, 255
    slli    x10, x10, 4
    or      x10, x10, x6
    jal     ra, process_cand
    srli    x26, x26, 8
    jal     ra, process_cand_m12
    srli    x10, x26, 12
    .option rvc
    c.jal   process_cand
    c.addi  x9, -3
    .option norvc
    blez    a3, .Lsm_drain
    bne     x9, x0, .Lsm_w_loop
.Lsm_drain:
    beq     x9, x0, .Lsm_j_next
    addi    x5, x16, 0
    .option rvc
    c.addi  x9, -1
    c.j     .Lsm_drain
    .option norvc
.Lsm_j_next:
    .option rvc
    c.lwsp  x5, 12(sp)
    c.addi  x5, 1
    c.swsp  x5, 12(sp)
    c.li    x6, 2
    .option norvc
    bne     t0, t1, .Lsm_j_loop
    lw      x10, 4(x2)
    .option rvc
    c.andi  x10, 1
    c.beqz  x10, .Lsm_epilog_u
    .option norvc
    jal     ra, load_tw_base
    lw      x27, -4(x14)
    jal     ra, scale_poly0
    .option rvc
    c.jal   enc12_poly0_canon
    c.j     .Lcmd_done
    .option norvc
.Lsm_epilog_u:
    jal     ra, load_tw_base
    lw      x27, -32(x14)
    jal     ra, scale_poly0
.Lepilog_u_intt:
    .option rvc
    c.li    x10, 0
    c.jal   intt_core
    c.li    x12, 1
    c.jal   cbd2_poly0
    .option norvc
    lui     x7, 0x200
    addi    x7, x7, -989
    addi    x13, x0, 10
    .option rvc
    c.jal   compress_poly0_d
    c.j     .Lcmd_done
    .option norvc
    .balign 4
.Ldo_mac_intt:
    lw      x10, 4(x2)
    srli    x11, x10, 2
    andi    x11, x11, 1
    .option rvc
    c.swsp  x11, 44(sp)
    c.addi4spn x10, sp, 560
    .option norvc
    jal     ra, load_tw_base
    lw      x5, -32(x14)
    sw      x5, 16(x2)
    addi    x11, x14, 128
    addi    x5, x11, 128
    .option rvc
    c.swsp  x5, 12(sp)
    c.lwsp  x8, 32(sp)
    c.lui   x26, 16
    c.addi  x26, -1
    .option norvc
.Lfg_pair2m:
    lhu     x27, 0(a1)
    mul     x27, x27, s0
    .option rvc
    c.jal   .Lfg_one_pair
    c.addi  x10, 4
    .option norvc
    sub     x27, x0, x27
    addi    x27, x27, 1
    .option rvc
    c.jal   .Lfg_one_pair
    c.addi  x10, 4
    c.addi  x11, 2
    c.lwsp  x5, 12(sp)
    .option norvc
    bne     a1, t0, .Lfg_pair2m
    lw      x10, 4(x2)
    .option rvc
    c.andi  x10, 3
    c.beqz  x10, .Lepilog_u_intt
    .option norvc
    addi    x10, x0, 0
    jal     ra, intt_core
    lw      x10, 4(x2)
    .option rvc
    c.andi  x10, 3
    c.li    x11, 2
    .option norvc
    beq     a0, a1, .Lepilog_dec
    jal     ra, init_bitunpack
    addi    x26, x0, 1665
.Ldd1_w:
    addi    x12, x16, 0
    addi    x5, x0, 32
.Ldd1_b:
    andi    x13, x12, 1
    mul     a3, a3, x26
    lhu     a4, 0(a0)
    .option rvc
    c.add   x14, x13
    c.srli  x12, 1
    .option norvc
    sh      a4, 0(a0)
    .option rvc
    c.addi  x5, -1
    c.addi  x10, 2
    .option norvc
    bne     x5, x0, .Ldd1_b
    bne     a0, a1, .Ldd1_w
    .option rvc
    c.li    x12, 1
    c.jal   cbd2_poly0
    .option norvc
    lui     x7, 0x8000
    addi    x13, x0, 4
    .option rvc
    c.jal   compress_poly0_d
    c.j     .Lcmd_done
    .option norvc
.Lepilog_dec:
    jal     ra, init_bitunpack
.Ldv4_w:
    .option rvc
    c.mv    x12, x16
    c.li    x5, 8
    .option norvc
.Ldv4_n:
    andi    x13, x12, 15
    mul     a3, a3, gp
    .option rvc
    c.addi  x13, 8
    c.srli  x13, 4
    .option norvc
    lhu     a4, 0(a0)
    sub     x13, x13, x14
    srai    x14, x13, 31
    and     x14, x14, x3
    .option rvc
    c.srli  x12, 4
    c.add   x13, x14
    .option norvc
    sh      a3, 0(a0)
    .option rvc
    c.addi  x5, -1
    c.addi  x10, 2
    .option norvc
    bne     x5, x0, .Ldv4_n
    bne     a0, a1, .Ldv4_w
    .option rvc
    c.swsp  x0, 44(sp)
    c.li    x13, 1
    .option norvc
    lui     x7, 0x40000
    .option rvc
    c.jal   compress_poly0_d
    c.j     .Lcmd_done
    .option norvc
.Lfg_one_pair:
    .option rvc
    c.li    x12, 0
    c.li    x13, 0
    c.li    x14, 0
    c.li    x7, 2
    .option norvc
.Lfg_j:
    addi    x5, x16, 0
    srli    x6, x5, 16
    and     x5, x5, x26
    addi    x15, x16, 0
    srli    x9, x15, 16
    and     x15, x15, x26
    mul     tp, t0, a5
    add     x12, x12, x4
    mul     tp, t1, a5
    .option rvc
    c.addi  x7, -1
    c.add   x14, x4
    .option norvc
    mul     tp, t1, s1
    add     x13, x13, x4
    mul     tp, t0, s1
    add     x14, x14, x4
    bne     x7, x0, .Lfg_j
    mul     a2, a2, s0
    mulhu   a2, a2, gp
    mul     a3, a3, s0
    mulhu   a3, a3, gp
    mul     a3, a3, x27
    mulhu   a3, a3, gp
    .option rvc
    c.lwsp  x5, 16(sp)
    c.add   x12, x13
    .option norvc
    mul     a2, a2, t0
    mulhu   a2, a2, gp
    mul     a4, a4, s0
    mulhu   a4, a4, gp
    .option rvc
    c.slli  x14, 16
    c.or    x12, x14
    c.sw    x12, 0(x10)
    c.jr    x1
    .option norvc
    .balign 4
.Ldo_decomp_ntt:
    jal     ra, init_bitunpack
    addi    x14, x0, 10
    addi    x15, x0, 1023
.Ldu_loop:
    jal     ra, bitunpack_read
    mul     a3, a3, gp
    addi    x13, x13, 512
    srli    x13, x13, 10
    sh      a3, 0(a0)
    addi    x10, x10, 2
    bne     a0, a1, .Ldu_loop
    jal     ra, ntt_core
    j       .Lraw_out
    .balign 4
.Ldo_dec12_chk:
    j       .Ldo_dec12_go
.Ld12_e2:
    and     x13, x12, x15
    .option rvc
    c.srli  x12, 12
    c.and   x12, x15
    .option norvc
    sub     x5, x13, x3
    and     x26, x26, x5
    sub     x5, x12, x3
    and     x26, x26, x5
    slli    x12, x12, 16
    .option rvc
    c.or    x13, x12
    c.sw    x13, 0(x10)
    c.addi  x10, 4
    c.jr    x1
    .option norvc
.Ldo_dec12_go:
    lui     x15, 1
    .option rvc
    c.addi  x15, -1
    c.li    x26, -1
    c.addi4spn x10, sp, 560
    c.lui   x11, 1
    .option norvc
.Ld12_loop:
    addi    x8, x16, 0
    .option rvc
    c.mv    x12, x8
    c.jal   .Ld12_e2
    .option norvc
    srli    x12, x8, 24
    addi    x8, x16, 0
    slli    x5, x8, 8
    or      x12, x12, x5
    jal     ra, .Ld12_e2
    srli    x12, x8, 16
    addi    x8, x16, 0
    slli    x5, x8, 16
    or      x12, x12, x5
    jal     ra, .Ld12_e2
    srli    x12, x8, 8
    jal     ra, .Ld12_e2
    bne     a0, a1, .Ld12_loop
    srli    x26, x26, 31
    xori    x26, x26, 1
    .option rvc
    c.mv    x16, x26
    c.j     .Lraw_out
    .option norvc
    .balign 4
.Ldo_fo_ctrl:
    .option rvc
    c.lwsp  x10, 4(sp)
    c.bnez  x10, .Lfo_cmov
    .option norvc
    sw      x0, 8(x2)
    addi    x16, x0, 0
    j       .Lcmd_done
.Lfo_cmov:
    lw      x5, 8(x2)
    snez    t0, t0
    sub     x8, x0, x5
    addi    x10, x2, 560
    addi    x11, x10, 64
    jal     ra, read_words
    .option rvc
    c.mv    x16, x5
    c.addi4spn x11, sp, 560
    .option norvc
    addi    x12, x11, 32
.Lfo_wr_ss:
    lw      x13, 0(x11)
    .option rvc
    c.lw    x14, 32(x11)
    c.xor   x13, x14
    c.and   x13, x8
    c.xor   x13, x14
    c.mv    x16, x13
    c.addi  x11, 4
    .option norvc
    bne     a1, a2, .Lfo_wr_ss
    j       .Lcmd_done
    .balign 4
.Ldo_ntt_intt_raw:
    jal     ra, init_bitunpack
    jal     ra, read_words
    .option rvc
    c.lwsp  x10, 4(sp)
    c.bnez  x10, .Lraw_intt
    .option norvc
    jal     ra, ntt_core
    j       .Lraw_out
.Lraw_intt:
    jal     ra, intt_core
.Lraw_out:
    jal     ra, emit_poly0
    .balign 4
.Lcmd_done:
    .option rvc
    c.mv    x10, x31
    c.lwsp  x11, 0(sp)
    c.sub   x10, x11
    c.mv    x16, x10
    .option norvc
    lui     x12, 0x01000
    addi    x27, x12, 0
    .option rvc
    c.mv    x13, x30
    c.j     .Lcmd_loop
    .option norvc
    .section .rodata
    .balign 4
    .word   0x0013afb8
    .word   0x7f09eb8c
    .word   0x6ba8f301
    .word   0x94921c26
    .word   0xfe002760
    .word   0
    .word   0x912fe8a0
    .word   0x97f44fac
.Ltw_table:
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
