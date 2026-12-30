/* W5-C Converged & Shrunk Zero-Reload 3-Lane ML-DSA-44/65/87 Engine — Core 0 (FIFO=x16) */
    .text
    .option norvc
    .balign 4
    .globl _start
_start:
    lui     x2, 1
    addi    x2, x2, -1080
    lui     x26, 0x7fe
    addi    x26, x26, 1
    lui     x27, 0x3802
    .option rvc
    c.addi  x27, 1
    c.j     .Lcmd_loop
    .option norvc
.Lstore_p24_red:
    .option rvc
    c.addi4spn x8, sp, 56
    c.lui   x9, 1
    .option norvc
.Lst_red_loop:
    lw      x10, 0(x8)
    srai    x11, x10, 23
    mul     a1, a1, x26
    sub     x10, x10, x11
    srai    x11, x10, 31
    and     x11, x11, x26
    add     x10, x10, x11
    .option rvc
    c.sw    x10, 0(x8)
    c.addi  x8, 4
    .option norvc
    bne     s0, s1, .Lst_red_loop
.Lstore_p24_clean:
    .option rvc
    c.addi4spn x8, sp, 56
    c.lui   x9, 1
    .option norvc
.Lst_p24_loop:
    .option rvc
    c.lw    x10, 0(x8)
    c.lw    x11, 4(x8)
    c.lw    x12, 8(x8)
    c.lw    x13, 12(x8)
    .option norvc
    slli    x14, x11, 24
    .option rvc
    c.or    x14, x10
    c.mv    x16, x14
    .option norvc
    slli    x15, x12, 16
    .option rvc
    c.srli  x11, 8
    c.or    x11, x15
    c.mv    x16, x11
    c.srli  x12, 16
    c.slli  x13, 8
    c.or    x12, x13
    c.mv    x16, x12
    c.addi  x8, 16
    .option norvc
    bne     s0, s1, .Lst_p24_loop
    .option rvc
    c.j     .Lcmd_done
    c.nop
    .option norvc
.Lcmd_ntt:
    lw      x10, 4(x2)
    .option rvc
    c.andi  x10, 7
    c.beqz  x10, .Lntt_start
    .option norvc
    andi    x11, x10, 4
    bne     x11, x0, .Lntt_pre_p24
    sltiu   a3, a0, 2
    .option rvc
    c.jal   init_yz_bitbuf
    c.nop
    .option norvc
.Lntt_em_lp:
    .option rvc
    c.jal   bitbuf_get
    c.nop
    .option norvc
    sub     x10, x7, x10
    .option rvc
    c.sw    x10, 0(x8)
    c.addi  x8, 4
    .option norvc
    bne     s0, s1, .Lntt_em_lp
    .option rvc
    c.j     .Lntt_start
    c.nop
    .option norvc
.Lntt_pre_p24:
    .option rvc
    c.jal   load_p24_poly0
    c.nop
    .option norvc
.Lntt_start:
    .option rvc
    c.jal   load_tw_base
    c.nop
    .option norvc
    lw      x5, 4(x14)
    lw      x6, 8(x14)
    lw      x7, 12(x14)
    .option rvc
    c.jal   mul_tw3_qinv
    c.addi4spn x8, sp, 56
    .option norvc
    addi    x15, x8, 256
.Lntt_p0:
    lw      x11, 256(x8)
    lw      x12, 512(x8)
    lw      x13, 768(x8)
    lw      x10, 0(x8)
    .option rvc
    c.jal   r4_ct3_core
    c.sw    x10, 0(x8)
    .option norvc
    sw      x11, 256(x8)
    sw      x12, 512(x8)
    sw      x13, 768(x8)
    addi    x8, x8, 4
    bne     s0, a5, .Lntt_p0
    .option rvc
    c.li    x10, 16
    c.jal   init_r4_pass
    .option norvc
.Lntt_p1_blk:
    .option rvc
    c.li    x14, 4
    c.jal   load_r4_tw_step
    .option norvc
    addi    x15, x8, 64
.Lntt_p1_in:
    .option rvc
    c.lw    x10, 0(x8)
    c.lw    x11, 64(x8)
    .option norvc
    lw      x12, 128(x8)
    lw      x13, 192(x8)
    .option rvc
    c.jal   r4_ct3_core
    c.sw    x10, 0(x8)
    c.sw    x11, 64(x8)
    c.addi  x8, 4
    .option norvc
    sw      x12, 124(x8)
    sw      x13, 188(x8)
    bne     s0, a5, .Lntt_p1_in
    addi    x8, x8, 192
    lui     x14, 1
    bne     s0, a4, .Lntt_p1_blk
    addi    x10, x0, 64
    .option rvc
    c.jal   init_r4_pass
    c.nop
    .option norvc
.Lntt_p2_blk:
    .option rvc
    c.li    x14, 4
    c.jal   load_r4_tw_step
    .option norvc
    addi    x15, x8, 16
.Lntt_p2_in:
    .option rvc
    c.lw    x10, 0(x8)
    c.lw    x11, 16(x8)
    c.lw    x12, 32(x8)
    c.lw    x13, 48(x8)
    c.jal   r4_ct3_core
    c.sw    x10, 0(x8)
    c.sw    x11, 16(x8)
    c.sw    x12, 32(x8)
    c.sw    x13, 48(x8)
    c.addi  x8, 4
    .option norvc
    bne     s0, a5, .Lntt_p2_in
    addi    x8, x8, 48
    lui     x14, 1
    bne     s0, a4, .Lntt_p2_blk
    .option rvc
    c.jal   init_l7_regs
    c.mv    x3, x15
    .option norvc
    addi    x4, x15, 256
    lui     x15, 1
.Lntt_p3:
    .option rvc
    c.lw    x10, 0(x14)
    c.lw    x11, 4(x14)
    c.lw    x12, 8(x14)
    c.lw    x13, 12(x14)
    .option norvc
    lw      x5, 0(x4)
    mul     t1, t0, x27
    mulh    t2, a2, t0
    mul     a2, a2, t1
    mulh    a2, a2, x26
    sub     x7, x7, x12
    sub     x12, x10, x7
    add     x10, x10, x7
    mulh    t2, a3, t0
    mul     a3, a3, t1
    mulh    a3, a3, x26
    sub     x7, x7, x13
    sub     x13, x11, x7
    add     x11, x11, x7
    lw      x6, 0(x3)
    .option rvc
    c.mv    x7, x11
    c.jal   derive_l7_mont4
    .option norvc
    lw      x6, 4(x3)
    sub     x11, x10, x7
    .option rvc
    c.add   x10, x7
    c.mv    x7, x13
    c.jal   derive_l7_mont4
    c.sw    x10, 0(x14)
    .option norvc
    sub     x13, x12, x7
    sw      x11, 4(x14)
    .option rvc
    c.add   x12, x7
    c.sw    x12, 8(x14)
    c.sw    x13, 12(x14)
    c.addi  x14, 16
    c.addi  x3, 8
    c.addi  x4, 4
    .option norvc
    bne     a4, a5, .Lntt_p3
    .option rvc
    c.lwsp  x10, 4(sp)
    c.andi  x10, 8
    .option norvc
    bne     x10, x0, .Lstore_p24_red
    .option rvc
    c.j     .Lcmd_done
    c.nop
    .option norvc
    .balign 4
.Lcmd_loop:
    addi    x14, x0, 64
    addi    x27, x14, 0
    .option rvc
    c.mv    x15, x30
    c.mv    x29, x14
    c.jal   barrier_3core
    c.mv    x10, x16
    .option norvc
    andi    x11, x10, 255
    sw      x11, 8(x2)
    .option rvc
    c.srli  x10, 8
    c.swsp  x10, 4(sp)
    c.jal   barrier_3core
    c.lwsp  x11, 8(sp)
    .option norvc
    addi    x12, x0, 255
    beq     a1, a2, .Lcmd_halt
    addi    x12, x31, 0
    .option rvc
    c.swsp  x12, 0(sp)
    c.beqz  x11, .Lcmd_load
    .option norvc
    .option rvc
    c.addi  x11, -1
    c.addi  x11, -1
    .option norvc
    beq     x11, x0, .Lcmd_ntt
    addi    x11, x11, -1
    beq     x11, x0, .Lcmd_intt
    addi    x11, x11, -1
    beq     x11, x0, .Lcmd_mac_multi
    .option rvc
    c.addi  x11, -1
    c.beqz  x11, .Lcmd_add_chk_packz
    .option norvc
    .option rvc
    c.addi  x11, -1
    c.beqz  x11, .Lcmd_sub_r0_chk
    .option norvc
    .option rvc
    c.addi  x11, -1
    c.beqz  x11, .Lcmd_chk3_makehint
    .option norvc
.Lcmd_done:
    .option rvc
    c.jal   barrier_3core
    c.mv    x10, x31
    c.lwsp  x11, 0(sp)
    c.sub   x10, x11
    c.mv    x19, x10
    c.j     .Lcmd_loop
    .option norvc
.Lcmd_load:
    .option rvc
    c.jal   load_p24_poly0
    c.j     .Lcmd_done
    .option norvc
.Lcmd_halt:
    .balign 4
    .hword  0x0000
    .hword  0x0001
.Lcmd_add_chk_packz:
    lw      x12, 4(x2)
    srli    x13, x12, 16
    andi    x12, x12, 255
    .option rvc
    c.jal   init_yz_bitbuf
    c.nop
    .option norvc
    sub     x13, x7, x12
    .option rvc
    c.slli  x13, 1
    c.addi  x13, -1
    c.addi  x12, 1
    c.li    x7, 1
    .option norvc
.Lacp_loop:
    .option rvc
    c.jal   bitbuf_get
    c.lw    x11, 0(x8)
    c.sub   x10, x11
    c.sw    x10, 0(x8)
    c.sub   x10, x12
    c.addi  x8, 4
    .option norvc
    sltu    a0, a0, a3
    and     x7, x7, x10
    bne     s0, s1, .Lacp_loop
    xori    t2, t2, 1
    addi    x16, x7, 0
    .option rvc
    c.mv    x3, x5
    c.li    x4, 0
    c.li    x6, 0
    c.addi4spn x8, sp, 56
    .option norvc
.Lacp_pack:
    lw      x10, 0(x8)
    .option rvc
    c.jal   bitpack_emit
    c.addi  x8, 4
    .option norvc
    bne     s0, s1, .Lacp_pack
    .option rvc
    c.j     .Lcmd_done
    c.nop
    .option norvc
.Lcmd_sub_r0_chk:
    .option rvc
    c.jal   load_g2_b
    c.mv    x7, x12
    c.li    x3, 1
    c.lui   x9, 1
    .option norvc
.Lsubr0_loop:
    .option rvc
    c.addi4spn x14, sp, 24
    c.jal   p24_pop4_dst
    .option norvc
.Lsubr0_4:
    lw      x10, 0(x14)
    .option rvc
    c.lw    x11, 0(x8)
    c.sub   x10, x11
    c.addi  x8, 4
    c.addi  x14, 4
    .option norvc
    sub     x10, x10, x7
    sltu    a0, a0, t0
    and     x3, x3, x10
    andi    x15, x14, 15
    bne     x15, x0, .Lsubr0_4
    bne     s0, s1, .Lsubr0_loop
    xori    gp, gp, 1
    .option rvc
    c.mv    x16, x3
    c.j     .Lcmd_done
    .option norvc
.Lcmd_chk3_makehint:
    .option rvc
    c.jal   load_g2_b
    c.mv    x14, x7
    c.mv    x13, x5
    c.mv    x7, x15
    c.andi  x11, 4
    c.bnez  x11, .Lmh_bset
    .option norvc
    lui     x14, 0x100
    addi    x13, x0, -1
.Lmh_bset:
    .option rvc
    c.swsp  x14, 8(sp)
    c.swsp  x13, 12(sp)
    c.mv    x5, x8
    c.li    x3, 1
    .option norvc
.Lmh_wloop:
    .option rvc
    c.mv    x9, x16
    c.li    x6, 0
    .option norvc
.Lmh_g4:
    .option rvc
    c.addi4spn x14, sp, 24
    c.jal   p24_pop4_dst
    .option norvc
.Lmh_c:
    .option rvc
    c.lw    x10, 0(x14)
    c.lw    x11, 0(x8)
    c.lwsp  x12, 8(sp)
    c.lwsp  x15, 12(sp)
    c.add   x12, x11
    c.add   x10, x11
    .option norvc
    sltu    a2, a2, a5
    and     x3, x3, x12
    slt     a2, t2, a0
    andi    x15, x9, 1
    .option rvc
    c.srli  x9, 1
    c.sub   x10, x15
    c.srli  x10, 31
    c.or    x10, x12
    c.add   x4, x10
    c.slli  x10, 31
    c.addi  x8, 4
    c.addi  x14, 4
    .option norvc
    srli    x6, x6, 1
    or      x6, x6, x10
    andi    x15, x14, 15
    bne     x15, x0, .Lmh_c
    andi    x15, x8, 127
    bne     x15, x0, .Lmh_g4
    sw      x6, 0(x5)
    .option rvc
    c.addi  x5, 4
    c.lui   x14, 1
    .option norvc
    bne     s0, a4, .Lmh_wloop
    xori    gp, gp, 1
    slli    x3, x3, 16
    or      x3, x3, x4
    .option rvc
    c.mv    x16, x3
    c.addi4spn x8, sp, 56
    .option norvc
.Lmh_emit:
    lw      x10, 0(x8)
    .option rvc
    c.mv    x16, x10
    c.addi  x8, 4
    .option norvc
    bne     s0, t0, .Lmh_emit
    .option rvc
    c.j     .Lcmd_done
    c.nop
    .option norvc
    .balign 4
r4_ct3_core:
    mulh    a4, a2, t0
    mul     a2, a2, gp
    mulh    a2, a2, x26
    sub     x14, x14, x12
    sub     x12, x10, x14
    add     x10, x10, x14
    mulh    a4, a3, t0
    mul     a3, a3, gp
    mulh    a3, a3, x26
    sub     x14, x14, x13
    sub     x13, x11, x14
    add     x11, x11, x14
    mulh    a4, a1, t1
    mul     a1, a1, tp
    mulh    a1, a1, x26
    sub     x14, x14, x11
    sub     x11, x10, x14
    add     x10, x10, x14
    mulh    a4, a3, t2
    mul     a3, a3, s1
    mulh    a3, a3, x26
    sub     x14, x14, x13
    sub     x13, x12, x14
    .option rvc
    c.add   x12, x14
    c.jr    x1
    .option norvc
    .balign 4
derive_l7_mont4:
    mulh    t0, t1, s0
    mul     t1, t1, s1
    mul     t0, t0, x26
    sub     x5, x6, x5
mont4_entry:
    mul     t1, t2, t0
    mulh    t2, t2, t0
    mul     t1, t1, x27
    mulh    t1, t1, x26
    sub     x7, x7, x6
    jalr    x0, x1, 0
    .balign 4
r4_gs3_core:
    sub     x14, x11, x10
    add     x10, x10, x11
    mulh    a1, a4, t2
    mul     a4, a4, s1
    mulh    a4, a4, x26
    sub     x11, x11, x14
    sub     x14, x13, x12
    add     x12, x12, x13
    mulh    a3, a4, t1
    mul     a4, a4, tp
    mulh    a4, a4, x26
    sub     x13, x13, x14
    sub     x14, x12, x10
    add     x10, x10, x12
    mulh    a2, a4, t0
    mul     a4, a4, gp
    mulh    a4, a4, x26
    sub     x12, x12, x14
    sub     x14, x13, x11
    add     x11, x11, x13
    mulh    a3, a4, t0
    mul     a4, a4, gp
    mulh    a4, a4, x26
    .option rvc
    c.sub   x13, x14
    c.jr    x1
    .option norvc
    .balign 4
load_tw_base:
.Ltw_base_ref:
    auipc   a4, %pcrel_hi(.Ltw_flat)
    addi    a4, a4, %pcrel_lo(.Ltw_base_ref)
    .option rvc
    c.swsp  x14, 16(sp)
    c.jr    x1
    .option norvc
    .balign 4
init_l7_regs:
    .option rvc
    c.lwsp  x15, 16(sp)
    c.addi4spn x14, sp, 56
    .option norvc
    lui     x8, 0xdb
    addi    x8, x8, 1388
    addi    x9, x0, 1753
    jalr    x0, x1, 0
    .balign 4
init_r4_pass:
    slli    x11, x10, 1
    lw      x14, 16(x2)
    .option rvc
    c.add   x10, x14
    c.add   x11, x14
    c.swsp  x10, 8(sp)
    c.swsp  x11, 12(sp)
    c.addi4spn x8, sp, 56
    c.jr    x1
    .option norvc
    .balign 4
load_r4_tw_step:
    lw      x3, 8(x2)
    lw      x5, 0(x3)
    add     x3, x3, x14
    .option rvc
    c.swsp  x3, 8(sp)
    c.lwsp  x4, 12(sp)
    .option norvc
    lw      x6, 0(x4)
    lw      x7, 4(x4)
    add     x4, x4, x14
    .option rvc
    c.add   x4, x14
    c.swsp  x4, 12(sp)
    .option norvc
mul_tw3_qinv:
    mul     gp, t0, x27
    mul     tp, t1, x27
    mul     s1, t2, x27
    jalr    x0, x1, 0
    .balign 4
p24_pop4_dst:
    addi    x12, x16, 0
    .option rvc
    c.mv    x13, x16
    c.mv    x11, x16
    .option norvc
    srli    x10, x12, 24
    .option rvc
    c.slli  x12, 8
    c.srli  x12, 8
    .option norvc
    slli    x15, x13, 16
    .option rvc
    c.sw    x12, 0(x14)
    c.srli  x15, 8
    c.or    x10, x15
    c.sw    x10, 4(x14)
    .option norvc
    andi    x15, x11, 255
    srli    x13, x13, 16
    .option rvc
    c.slli  x15, 16
    c.or    x13, x15
    c.sw    x13, 8(x14)
    c.srli  x11, 8
    c.sw    x11, 12(x14)
    c.jr    x1
    .option norvc
    .balign 4
load_p24_poly0:
    sw      x1, 12(x2)
    .option rvc
    c.addi4spn x14, sp, 56
    c.lui   x9, 1
    .option norvc
.Llp24_p:
    .option rvc
    c.jal   p24_pop4_dst
    c.addi  x14, 16
    .option norvc
    bne     a4, s1, .Llp24_p
    .option rvc
    c.lwsp  x1, 12(sp)
    c.jr    x1
    .option norvc
    .balign 4
init_yz_bitbuf:
    lui     x7, 0x20
    .option rvc
    c.li    x5, 18
    c.beqz  x13, .Iyz_go
    .option norvc
    .option rvc
    c.addi  x5, 2
    c.slli  x7, 2
    .option norvc
.Iyz_go:
    slli    x6, x7, 1
    .option rvc
    c.addi  x6, -1
    c.li    x3, 0
    c.li    x4, 0
    c.addi4spn x8, sp, 56
    c.lui   x9, 1
    c.jr    x1
    .option norvc
    .balign 4
bitbuf_get:
    bge     gp, t0, .Lbb_have
    addi    x14, x16, 0
    sll     a5, a4, gp
    or      x10, x4, x15
    and     x10, x10, x6
    sub     x15, x5, x3
    srl     tp, a4, a5
    addi    x14, x0, 32
    sub     x3, x14, x15
    jalr    x0, x1, 0
.Lbb_have:
    and     x10, x4, x6
    srl     tp, tp, t0
    sub     x3, x3, x5
    jalr    x0, x1, 0
    .balign 4
bitpack_emit:
    sll     a2, a0, t1
    or      x4, x4, x12
    add     x6, x6, x3
    addi    x12, x0, 32
    blt     t1, a2, .Lbpe_ret
    addi    x16, x4, 0
    .option rvc
    c.addi  x6, -32
    c.li    x4, 0
    .option norvc
    beq     x6, x0, .Lbpe_ret
    sub     x7, x3, x6
    srl     tp, a0, t2
.Lbpe_ret:
    jalr    x0, x1, 0
    .balign 4
load_g2_b:
    lw      x10, 4(x2)
    srli    x12, x10, 16
    andi    x10, x10, 255
load_dc_consts:
.Ldc_tbl_ref:
    auipc   a4, %pcrel_hi(.Ldc_tbl)
    addi    a4, a4, %pcrel_lo(.Ldc_tbl_ref)
    .option rvc
    c.li    x3, 6
    c.li    x5, 14
    .option norvc
    addi    x11, x0, 44
    beq     x12, x0, .Lldc_done
    .option rvc
    c.addi  x14, 8
    c.li    x3, 4
    c.li    x5, 15
    c.li    x11, 16
    .option norvc
.Lldc_done:
    .option rvc
    c.lw    x13, 0(x14)
    c.lw    x14, 4(x14)
    .option norvc
    addi    x12, x13, 1
    slli    x15, x12, 1
    .option rvc
    c.swsp  x5, 12(sp)
    c.swsp  x11, 16(sp)
    .option norvc
    sub     x5, x12, x10
    addi    x7, x5, -1
    .option rvc
    c.slli  x5, 1
    c.addi  x5, -1
    .option norvc
    addi    x12, x10, 1
    .option rvc
    c.li    x4, 0
    c.li    x6, 0
    c.addi4spn x8, sp, 56
    c.jr    x1
    .option norvc
    .balign 4
barrier_3core:
    addi    x14, x0, 2
    .option rvc
    c.mv    x27, x14
    c.mv    x14, x30
    .option norvc
    addi    x14, x0, 35
    .option rvc
    c.mv    x29, x14
    c.li    x14, 4
    c.mv    x28, x14
    c.li    x14, 16
    c.mv    x27, x14
    c.mv    x14, x30
    c.li    x14, 28
    c.mv    x29, x14
    .option norvc
    addi    x14, x0, 32
    addi    x28, x14, 0
    lui     x27, 0x3802
    .option rvc
    c.addi  x27, 1
    c.jr    x1
    .option norvc
.Lcmd_intt:
    lw      x10, 4(x2)
    .option rvc
    c.andi  x10, 4
    c.beqz  x10, .Lintt_p0_prep
    .option norvc
    addi    x8, x2, 24
    addi    x9, x8, 32
.Liuh_rdh:
    addi    x10, x16, 0
    .option rvc
    c.sw    x10, 0(x8)
    c.addi  x8, 4
    .option norvc
    bne     s0, s1, .Liuh_rdh
.Lintt_p0_prep:
    .option rvc
    c.jal   load_tw_base
    c.jal   init_l7_regs
    .option norvc
    addi    x4, x15, 508
    addi    x3, x15, 504
    lui     x15, 1
.Lintt_p0:
    .option rvc
    c.lw    x10, 0(x14)
    c.lw    x11, 4(x14)
    c.lw    x12, 8(x14)
    c.lw    x13, 12(x14)
    .option norvc
    lw      x6, 4(x3)
    sub     x7, x11, x10
    .option rvc
    c.add   x10, x11
    c.jal   derive_l7_mont4
    .option norvc
    lw      x6, 0(x3)
    addi    x11, x7, 0
    sub     x7, x13, x12
    .option rvc
    c.add   x12, x13
    c.jal   derive_l7_mont4
    .option norvc
    lw      x5, 0(x4)
    addi    x13, x7, 0
    mul     t1, t0, x27
    sub     x7, x12, x10
    add     x10, x10, x12
    mulh    a2, t2, t0
    mul     t2, t2, t1
    mulh    t2, t2, x26
    sub     x12, x12, x7
    sub     x7, x13, x11
    add     x11, x11, x13
    mulh    a3, t2, t0
    mul     t2, t2, t1
    mulh    t2, t2, x26
    sub     x13, x13, x7
    srai    x7, x10, 23
    mul     t2, t2, x26
    sub     x10, x10, x7
    sw      x10, 0(x14)
    .option rvc
    c.sw    x11, 4(x14)
    c.sw    x12, 8(x14)
    c.sw    x13, 12(x14)
    c.addi  x14, 16
    c.addi  x3, -8
    c.addi  x4, -4
    .option norvc
    bne     a4, a5, .Lintt_p0
    addi    x10, x0, 124
    .option rvc
    c.jal   init_r4_pass
    c.nop
    .option norvc
.Lintt_p1_blk:
    .option rvc
    c.li    x14, -4
    c.jal   load_r4_tw_step
    .option norvc
    addi    x15, x8, 16
.Lintt_p1_in:
    .option rvc
    c.lw    x10, 0(x8)
    c.lw    x11, 16(x8)
    c.lw    x12, 32(x8)
    c.lw    x13, 48(x8)
    c.jal   r4_gs3_core
    c.sw    x10, 0(x8)
    c.sw    x11, 16(x8)
    c.sw    x12, 32(x8)
    c.sw    x13, 48(x8)
    c.addi  x8, 4
    .option norvc
    bne     s0, a5, .Lintt_p1_in
    addi    x8, x8, 48
    lui     x14, 1
    bne     s0, a4, .Lintt_p1_blk
    .option rvc
    c.li    x10, 28
    c.jal   init_r4_pass
    .option norvc
.Lintt_p2_blk:
    .option rvc
    c.li    x14, -4
    c.jal   load_r4_tw_step
    .option norvc
    addi    x15, x8, 64
.Lintt_p2_in:
    .option rvc
    c.lw    x10, 0(x8)
    c.lw    x11, 64(x8)
    .option norvc
    lw      x12, 128(x8)
    lw      x13, 192(x8)
    .option rvc
    c.jal   r4_gs3_core
    c.sw    x10, 0(x8)
    c.sw    x11, 64(x8)
    c.addi  x8, 4
    .option norvc
    sw      x12, 124(x8)
    sw      x13, 188(x8)
    bne     s0, a5, .Lintt_p2_in
    addi    x8, x8, 192
    lui     x14, 1
    bne     s0, a4, .Lintt_p2_blk
    lw      x14, 16(x2)
    lw      x15, 512(x14)
    sw      x15, 8(x2)
    lw      x5, 4(x14)
    addi    x7, x15, 0
    .option rvc
    c.jal   mont4_entry
    c.mv    x5, x7
    .option norvc
    lw      x6, 8(x14)
    lw      x7, 12(x14)
    .option rvc
    c.jal   mul_tw3_qinv
    c.addi4spn x8, sp, 56
    .option norvc
    mul     a5, a5, x27
.Lintt_p3:
    lw      x11, 256(x8)
    lw      x12, 512(x8)
    lw      x13, 768(x8)
    lw      x10, 0(x8)
    .option rvc
    c.jal   r4_gs3_core
    c.lwsp  x14, 8(sp)
    .option norvc
    mulh    ra, a0, a4
    mul     a0, a0, a5
    mulh    a0, a0, x26
    sub     x10, x1, x10
    mulh    ra, a1, a4
    mul     a1, a1, a5
    mulh    a1, a1, x26
    sub     x11, x1, x11
    lw      x14, 4(x2)
    .option rvc
    c.addi  x14, -1
    c.beqz  x14, .Lintt_p3_st
    .option norvc
    srai    x1, x10, 31
    srai    x14, x11, 31
    and     x1, x1, x26
    and     x14, x14, x26
    .option rvc
    c.add   x10, x1
    c.add   x11, x14
    .option norvc
    srai    x1, x12, 31
    srai    x14, x13, 31
    and     x1, x1, x26
    and     x14, x14, x26
    .option rvc
    c.add   x12, x1
    c.add   x13, x14
    .option norvc
.Lintt_p3_st:
    sw      x11, 256(x8)
    sw      x12, 512(x8)
    sw      x13, 768(x8)
    sw      x10, 0(x8)
    .option rvc
    c.addi  x8, 4
    c.addi4spn x14, sp, 312
    .option norvc
    bne     s0, a4, .Lintt_p3
    lw      x10, 4(x2)
    andi    x11, x10, 6
    beq     x11, x0, .Lcmd_done
    andi    x12, x10, 1
    .option rvc
    c.jal   load_dc_consts
    c.lwsp  x11, 4(sp)
    c.andi  x11, 4
    c.bnez  x11, .Lfused_sparse_uh
    .option norvc
    .option rvc
    c.lui   x9, 1
    c.lwsp  x5, 12(sp)
    .option norvc
.Ldc_c:
    lw      x10, 0(x8)
    add     x11, x10, x13
    mulh    a1, a1, a4
    srl     a1, a1, t0
    mul     a2, a1, a5
    .option rvc
    c.sub   x10, x12
    c.lwsp  x12, 16(sp)
    .option norvc
    sltu    a2, a1, a2
    xori    t2, a2, 1
    sub     x10, x10, x7
    addi    x7, x13, 1
    .option rvc
    c.add   x10, x7
    c.sw    x10, 0(x8)
    .option norvc
    sub     x12, x0, x12
    and     x10, x11, x12
    .option rvc
    c.jal   bitpack_emit
    c.addi  x8, 4
    .option norvc
    bne     s0, s1, .Ldc_c
    .option rvc
    c.lwsp  x10, 4(sp)
    c.andi  x10, 8
    .option norvc
    bne     x10, x0, .Lstore_p24_clean
    .option rvc
    c.j     .Lcmd_done
    c.nop
    .option norvc
.Lfused_sparse_uh:
    addi    x9, x2, 24
.Lsuh_hw:
    lw      x5, 0(x9)
    .option rvc
    c.addi  x9, 4
    c.swsp  x9, 8(sp)
    .option norvc
    addi    x9, x8, 128
.Lsuh_c:
    lw      x11, 0(x8)
    .option rvc
    c.lwsp  x7, 12(sp)
    c.lwsp  x12, 16(sp)
    .option norvc
    add     x10, x11, x13
    mulh    a0, a0, a4
    srl     a0, a0, t2
    bne     a0, a2, .Lsuh_h
    addi    x10, x0, 0
.Lsuh_h:
    andi    x12, x5, 1
    srli    x5, x5, 1
    beq     x12, x0, .Lsuh_pk
    mul     t2, a0, a5
    sub     x11, x11, x7
    addi    x11, x11, -1
    addi    x7, x13, 1
    sltu    a2, a1, t2
    .option rvc
    c.lwsp  x7, 16(sp)
    c.beqz  x12, .Lsuh_dec
    .option norvc
    addi    x10, x10, 1
    bne     a0, t2, .Lsuh_pk
    .option rvc
    c.li    x10, 0
    c.j     .Lsuh_pk
    .option norvc
.Lsuh_dec:
    addi    x10, x10, -1
    bge     a0, zero, .Lsuh_pk
    addi    x10, x7, -1
.Lsuh_pk:
    .option rvc
    c.jal   bitpack_emit
    c.addi  x8, 4
    .option norvc
    bne     s0, s1, .Lsuh_c
    .option rvc
    c.lwsp  x9, 8(sp)
    c.addi4spn x12, sp, 56
    .option norvc
    bne     s1, a2, .Lsuh_hw
    .option rvc
    c.j     .Lcmd_done
    c.nop
    .option norvc
.Lcmd_mac_multi:
    .option rvc
    c.lwsp  x10, 4(sp)
    c.swsp  x10, 16(sp)
    c.addi4spn x10, sp, 56
    c.swsp  x10, 12(sp)
    .option norvc
.Lmacm_grp:
    .option rvc
    c.li    x10, 0
    c.li    x11, 0
    c.li    x12, 0
    c.li    x13, 0
    c.li    x5, 0
    c.li    x6, 0
    c.li    x7, 0
    c.li    x3, 0
    c.lwsp  x14, 16(sp)
    c.swsp  x14, 8(sp)
    .option norvc
.Lmacm_j:
    addi    x14, x16, 0
    .option rvc
    c.mv    x15, x16
    c.mv    x19, x15
    .option norvc
    srli    x1, x14, 24
    srli    x4, x15, 24
    .option rvc
    c.slli  x14, 8
    c.slli  x15, 8
    c.srli  x14, 8
    c.srli  x15, 8
    .option norvc
    mul     s0, a4, a5
    mulh    s1, a4, a5
    .option rvc
    c.add   x10, x8
    c.add   x5, x9
    .option norvc
    sltu    s0, a0, s0
    .option rvc
    c.add   x5, x8
    c.mv    x14, x16
    c.mv    x15, x16
    c.mv    x19, x15
    .option norvc
    slli    x8, x14, 16
    slli    x9, x15, 16
    .option rvc
    c.srli  x8, 8
    c.srli  x9, 8
    .option norvc
    or      x8, x8, x1
    or      x9, x9, x4
    srli    x1, x14, 16
    srli    x4, x15, 16
    mul     a4, s0, s1
    mulh    a5, s0, s1
    .option rvc
    c.add   x11, x14
    c.add   x6, x15
    .option norvc
    sltu    a4, a1, a4
    .option rvc
    c.add   x6, x14
    c.mv    x14, x16
    c.mv    x15, x16
    c.mv    x19, x15
    .option norvc
    andi    x8, x14, 255
    andi    x9, x15, 255
    .option rvc
    c.slli  x8, 16
    c.slli  x9, 16
    .option norvc
    or      x8, x8, x1
    or      x9, x9, x4
    srli    x1, x14, 8
    srli    x4, x15, 8
    mul     a4, s0, s1
    mulh    a5, s0, s1
    .option rvc
    c.add   x12, x14
    c.add   x7, x15
    .option norvc
    sltu    a4, a2, a4
    add     x7, x7, x14
    mul     a4, ra, tp
    mulh    a5, ra, tp
    .option rvc
    c.add   x13, x14
    c.add   x3, x15
    .option norvc
    sltu    a4, a3, a4
    .option rvc
    c.add   x3, x14
    c.lwsp  x14, 8(sp)
    c.addi  x14, -1
    c.swsp  x14, 8(sp)
    .option norvc
    bne     x14, x0, .Lmacm_j
    .option rvc
    c.lwsp  x8, 12(sp)
    c.mv    x14, x10
    c.mv    x15, x5
    c.jal   mont_red_one
    c.sw    x15, 0(x8)
    c.mv    x14, x11
    c.mv    x15, x6
    c.jal   mont_red_one
    c.sw    x15, 4(x8)
    c.mv    x14, x12
    c.mv    x15, x7
    c.jal   mont_red_one
    c.sw    x15, 8(x8)
    c.mv    x14, x13
    c.mv    x15, x3
    c.jal   mont_red_one
    c.sw    x15, 12(x8)
    c.addi  x8, 16
    c.swsp  x8, 12(sp)
    c.lui   x14, 1
    .option norvc
    bne     s0, a4, .Lmacm_grp
    .option rvc
    c.j     .Lcmd_done
    c.nop
    .option norvc
    .balign 4
mont_red_one:
    mul     a4, a4, x27
    mulh    a4, a4, x26
    .option rvc
    c.sub   x15, x14
    c.jr    x1
    .option norvc
    .section .rodata
    .balign 4
.Ltw_flat:
    .word   0xffc01dff, 0x000064f7, 0xffd83102, 0xfff81503
    .word   0x00039e44, 0xfff42118, 0xfff2a128, 0x00071e24
    .word   0x001bde2b, 0x0023e92b, 0xfffa84ad, 0xffe0147f
    .word   0x002f9a75, 0xffd3fb09, 0x002f7a49, 0x0028e527
    .word   0x00299658, 0x000fa070, 0xffef85a4, 0x0036b788
    .word   0xfff79d90, 0xffeeeaa0, 0x0027f968, 0xffdfd37b
    .word   0xffdfadd6, 0xffc51ae7, 0xffeaa4f7, 0xffcdfc98
    .word   0x001ad035, 0xffffb422, 0x003d3201, 0x000445c5
    .word   0x00294a67, 0x00017620, 0x002ef4cd, 0x0035dec5
    .word   0xffe6a503, 0xffc9302c, 0xffd947d4, 0x003bbeaf
    .word   0xffc51585, 0xffd18e7c, 0x00368a96, 0xffd43e41
    .word   0x00360400, 0xfffb6a4d, 0x0023d69c, 0xfff7c55d
    .word   0xffe6123d, 0xffe6ead6, 0x00357e1e, 0xffc5af59
    .word   0x0035843f, 0xffdf5617, 0xffe7945c, 0x0038738c
    .word   0x000c63a8, 0x00081b9a, 0x000e8f76, 0x003b3853
    .word   0x003b8534, 0xffd8fc30, 0x001f9d54, 0xffd54f2d
    .word   0xffc406e5, 0xffe8ac81, 0xffc7e1cf, 0xffd19819
    .word   0xffe9d65d, 0x003509ee, 0x002135c7, 0xffe7cfbb
    .word   0xffeccf75, 0x001d9772, 0xffc1b072, 0xfff0bcf6
    .word   0xffcf5280, 0xffcfd2ae, 0xffc890e0, 0x0001efca
    .word   0x003410f2, 0xfff0fe85, 0x0020c638, 0x00296e9f
    .word   0xffd2b7a3, 0xffc7a44b, 0xfff9ba6d, 0xffda3409
    .word   0xfff5c282, 0xffed4113, 0xffffa63b, 0xffec09f7
    .word   0xfffa2bdd, 0x001495d4, 0x001c4563, 0xffea2c62
    .word   0xffccfbe9, 0x00040af0, 0x0007c417, 0x002f4588
    .word   0x0000ad00, 0xffef36be, 0x000dcd44, 0x003c675a
    .word   0xffc72bca, 0xffffde7e, 0x00193948, 0xffce69c0
    .word   0x0024756c, 0xfffcc7df, 0x000b98a1, 0xffebe808
    .word   0x0002e46c, 0xffc9c808, 0x003036c2, 0xffe3bff6
    .word   0xffdb3c93, 0xfffd4ae0, 0x00141305, 0x00147792
    .word   0x00139e25, 0xffe7d0e0, 0xfff39944, 0xffea0802
    .word   0xffd1eea2, 0xffc4c79c, 0xffc8a057, 0x003a97d9
    .word   0x0000a3fa
.Ldc_tbl:
    .word   0x000173ff, 0x16058161, 0x0003feff, 0x10040101
