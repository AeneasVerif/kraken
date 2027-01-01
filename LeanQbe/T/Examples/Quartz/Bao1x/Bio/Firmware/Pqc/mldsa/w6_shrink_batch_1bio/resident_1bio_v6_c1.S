/* W6-S4 Zero-Reload 1-Bio / Batch-3 / Batch-4 ML-DSA Engine — Core 1 (FIFO=x17, EV_EMPTY=0x04000000) */
    .text
    .option rvc
    .balign 4
    .globl _start
_start:
    .option push
    .option norvc
    lui     sp, 1
    addi    sp, sp, -1080
    lui     x26, 0x7fe
    addi    x26, x26, 1
    .option pop
    .option push
    .option norvc
    j       .Lcmd_loop
    .option pop
    .balign 4
.Lstore_p24_red:
    .option push
    .option norvc
    addi    s0, sp, 56
    .option pop
    lui     s1, 1
.Lst_red_loop:
    lw      a0, 0(s0)
    srai    a1, a0, 23
    mul     a1, a1, x26
    .option push
    .option norvc
    sub     a0, a0, a1
    .option pop
    srai    a1, a0, 31
    and     a1, a1, x26
    .option push
    .option norvc
    add     a0, a0, a1
    .option pop
    sw      a0, 0(s0)
    addi    s0, s0, 4
    bne     s0, s1, .Lst_red_loop
.Lstore_p24_clean:
    addi    s0, sp, 56
    lui     s1, 1
.Lst_p24_loop:
    lw      a0, 0(s0)
    lw      a1, 4(s0)
    lw      a2, 8(s0)
    lw      a3, 12(s0)
    slli    a4, a1, 24
    .option push
    .option norvc
    or      a4, a4, a0
    .option pop
    mv      x17, a4
    srli    a1, a1, 8
    slli    a5, a2, 16
    .option push
    .option norvc
    or      a1, a1, a5
    .option pop
    mv      x17, a1
    srli    a2, a2, 16
    slli    a3, a3, 8
    or      a2, a2, a3
    mv      x17, a2
    addi    s0, s0, 16
    bne     s0, s1, .Lst_p24_loop
    .option push
    .option norvc
    j       .Lcmd_done
    .option pop
    .balign 4
.Lcmd_ntt:
    .option push
    .option norvc
    lw      a0, 4(sp)
    .option pop
    andi    a0, a0, 7
    beqz    a0, .Lntt_start
    andi    a1, a0, 4
    .option push
    .option norvc
    bnez    a1, .Lntt_pre_p24
    .option pop
    sltiu   a3, a0, 2
    jal     ra, init_yz_bitbuf
.Lntt_em_lp:
    jal     ra, bitbuf_get
    sub     a0, t2, a0
    sw      a0, 0(s0)
    addi    s0, s0, 4
    bne     s0, s1, .Lntt_em_lp
    .option push
    .option norvc
    j       .Lntt_start
    .option pop
.Lntt_pre_p24:
    jal     ra, load_p24_poly0
.Lntt_start:
    jal     ra, load_tw_base
    lw      t0, 4(a4)
    lw      t1, 8(a4)
    lw      t2, 12(a4)
    jal     ra, mul_tw3_qinv
    addi    s0, sp, 56
    addi    a5, s0, 256
.Lntt_p0:
    .option push
    .option norvc
    lw      a0, 0(s0)
    .option pop
    lw      a1, 256(s0)
    lw      a2, 512(s0)
    lw      a3, 768(s0)
    jal     ra, r4_ct3_core
    sw      a0, 0(s0)
    sw      a1, 256(s0)
    sw      a2, 512(s0)
    sw      a3, 768(s0)
    .option push
    .option norvc
    addi    s0, s0, 4
    .option pop
    bne     s0, a5, .Lntt_p0
    li      a0, 16
    jal     ra, init_r4_pass
.Lntt_p1_blk:
    li      a4, 4
    jal     ra, load_r4_tw_step
    addi    a5, s0, 64
.Lntt_p1_in:
    lw      a0, 0(s0)
    lw      a1, 64(s0)
    lw      a2, 128(s0)
    lw      a3, 192(s0)
    jal     ra, r4_ct3_core
    sw      a0, 0(s0)
    .option push
    .option norvc
    sw      a1, 64(s0)
    .option pop
    addi    s0, s0, 4
    sw      a2, 124(s0)
    sw      a3, 188(s0)
    bne     s0, a5, .Lntt_p1_in
    addi    s0, s0, 192
    .option push
    .option norvc
    lui     a4, 1
    .option pop
    bne     s0, a4, .Lntt_p1_blk
    addi    a0, zero, 64
    .option push
    .option norvc
    jal     ra, init_r4_pass
    .option pop
.Lntt_p2_blk:
    li      a4, 4
    jal     ra, load_r4_tw_step
    addi    a5, s0, 16
.Lntt_p2_in:
    lw      a0, 0(s0)
    lw      a1, 16(s0)
    lw      a2, 32(s0)
    lw      a3, 48(s0)
    jal     ra, r4_ct3_core
    sw      a0, 0(s0)
    sw      a1, 16(s0)
    sw      a2, 32(s0)
    sw      a3, 48(s0)
    addi    s0, s0, 4
    bne     s0, a5, .Lntt_p2_in
    addi    s0, s0, 48
    .option push
    .option norvc
    lui     a4, 1
    .option pop
    bne     s0, a4, .Lntt_p2_blk
    jal     ra, init_l7_regs
    mv      gp, a5
    addi    tp, a5, 256
    .option push
    .option norvc
    lui     a5, 1
    .option pop
.Lntt_p3:
    lw      a0, 0(a4)
    lw      a1, 4(a4)
    lw      a2, 8(a4)
    lw      a3, 12(a4)
    lw      t0, 0(tp)
    mul     t1, t0, x27
    mulh    t2, a2, t0
    mul     a2, a2, t1
    mulh    a2, a2, x26
    sub     t2, t2, a2
    sub     a2, a0, t2
    .option push
    .option norvc
    add     a0, a0, t2
    .option pop
    mulh    t2, a3, t0
    mul     a3, a3, t1
    mulh    a3, a3, x26
    sub     t2, t2, a3
    sub     a3, a1, t2
    .option push
    .option norvc
    add     a1, a1, t2
    .option pop
    lw      t1, 0(gp)
    mv      t2, a1
    jal     ra, derive_l7_mont4
    lw      t1, 4(gp)
    sub     a1, a0, t2
    .option push
    .option norvc
    add     a0, a0, t2
    .option pop
    mv      t2, a3
    jal     ra, derive_l7_mont4
    sub     a3, a2, t2
    add     a2, a2, t2
    sw      a0, 0(a4)
    sw      a1, 4(a4)
    sw      a2, 8(a4)
    sw      a3, 12(a4)
    addi    a4, a4, 16
    addi    gp, gp, 8
    addi    tp, tp, 4
    bne     a4, a5, .Lntt_p3
    lw      a0, 4(sp)
    andi    a0, a0, 8
    bnez    a0, .Lstore_p24_red
    .option push
    .option norvc
    j       .Lcmd_done
    .option pop
    .balign 4
.Lcmd_loop:
    .option push
    .option norvc
    lui     x27, 0x3802
    addi    x27, x27, 1
    .option pop
    .option push
    .option norvc
    mv      a0, x17
    .option pop
    andi    a1, a0, 0xff
    srli    a0, a0, 8
    sw      a0, 4(sp)
    addi    a2, zero, 255
    beq     a1, a2, .Lcmd_halt
    mv      a2, x31
    sw      a2, 0(sp)
    beqz    a1, .Lcmd_load
    addi    a1, a1, -2
    beqz    a1, .Lcmd_ntt
    .option push
    .option norvc
    addi    a1, a1, -1
    .option pop
    beqz    a1, .Lcmd_intt
    .option push
    .option norvc
    addi    a1, a1, -1
    .option pop
    beqz    a1, .Lcmd_mac_multi
    addi    a1, a1, -1
    beqz    a1, .Lcmd_add_chk_packz
    addi    a1, a1, -1
    beqz    a1, .Lcmd_sub_r0_chk
    addi    a1, a1, -1
    beqz    a1, .Lcmd_chk3_makehint
.Lcmd_done:
    mv      a0, x31
    lw      a1, 0(sp)
    sub     a0, a0, a1
    mv      x17, a0
.Lwait_fifo_empty:
    lui     a4, 0x04000
    .option push
    .option norvc
    mv      x27, a4
    .option pop
    mv      a5, x30
    j       .Lcmd_loop
.Lcmd_load:
    jal     ra, load_p24_poly0
    j       .Lcmd_done
.Lcmd_halt:
    .balign 4
    .word   0x00000000
.Lcmd_add_chk_packz:
    .option push
    .option norvc
    lw      a2, 4(sp)
    .option pop
    srli    a3, a2, 16
    andi    a2, a2, 0xff
    .option push
    .option norvc
    jal     ra, init_yz_bitbuf
    .option pop
    sub     a3, t2, a2
    .option push
    .option norvc
    slli    a3, a3, 1
    .option pop
    addi    a3, a3, -1
    addi    a2, a2, 1
    li      t2, 1
.Lacp_loop:
    jal     ra, bitbuf_get
    lw      a1, 0(s0)
    sub     a0, a0, a1
    sw      a0, 0(s0)
    sub     a0, a0, a2
    sltu    a0, a0, a3
    and     t2, t2, a0
    .option push
    .option norvc
    addi    s0, s0, 4
    .option pop
    bne     s0, s1, .Lacp_loop
    xori    t2, t2, 1
    mv      x17, t2
    mv      gp, t0
    li      tp, 0
    li      t1, 0
    addi    s0, sp, 56
.Lacp_pack:
    lw      a0, 0(s0)
    jal     ra, bitpack_emit
    addi    s0, s0, 4
    bne     s0, s1, .Lacp_pack
    j       .Lcmd_done
.Lcmd_sub_r0_chk:
    jal     ra, load_g2_b
    mv      t2, a2
    li      gp, 1
    lui     s1, 1
.Lsubr0_loop:
    addi    a4, sp, 24
    jal     ra, p24_pop4_dst
.Lsubr0_4:
    lw      a0, 0(a4)
    lw      a1, 0(s0)
    sub     a0, a0, a1
    sub     a0, a0, t2
    sltu    a0, a0, t0
    and     gp, gp, a0
    addi    s0, s0, 4
    addi    a4, a4, 4
    andi    a5, a4, 15
    .option push
    .option norvc
    bnez    a5, .Lsubr0_4
    .option pop
    bne     s0, s1, .Lsubr0_loop
    xori    gp, gp, 1
    mv      x17, gp
    j       .Lcmd_done
.Lcmd_chk3_makehint:
    jal     ra, load_g2_b
    mv      a4, t2
    mv      a3, t0
    mv      t2, a5
    andi    a1, a1, 4
    bnez    a1, .Lmh_bset
    lui     a4, 0x100
    li      a3, -1
.Lmh_bset:
    sw      a4, 8(sp)
    sw      a3, 12(sp)
    mv      t0, s0
    li      gp, 1
.Lmh_wloop:
    mv      s1, x17
    li      t1, 0
.Lmh_g4:
    addi    a4, sp, 24
    jal     ra, p24_pop4_dst
.Lmh_c:
    lw      a0, 0(a4)
    lw      a1, 0(s0)
    lw      a2, 8(sp)
    lw      a5, 12(sp)
    add     a2, a2, a1
    sltu    a2, a2, a5
    and     gp, gp, a2
    .option push
    .option norvc
    add     a0, a0, a1
    .option pop
    slt     a2, t2, a0
    andi    a5, s1, 1
    .option push
    .option norvc
    srli    s1, s1, 1
    .option pop
    sub     a0, a0, a5
    srli    a0, a0, 31
    or      a0, a0, a2
    add     tp, tp, a0
    srli    t1, t1, 1
    .option push
    .option norvc
    slli    a0, a0, 31
    .option pop
    or      t1, t1, a0
    addi    s0, s0, 4
    addi    a4, a4, 4
    andi    a5, a4, 15
    .option push
    .option norvc
    bnez    a5, .Lmh_c
    .option pop
    andi    a5, s0, 127
    .option push
    .option norvc
    bnez    a5, .Lmh_g4
    .option pop
    sw      t1, 0(t0)
    addi    t0, t0, 4
    lui     a4, 1
    bne     s0, a4, .Lmh_wloop
    xori    gp, gp, 1
    .option push
    .option norvc
    slli    gp, gp, 16
    .option pop
    or      gp, gp, tp
    .option push
    .option norvc
    mv      x17, gp
    .option pop
    addi    s0, sp, 56
.Lmh_emit:
    lw      a0, 0(s0)
    mv      x17, a0
    addi    s0, s0, 4
    bne     s0, t0, .Lmh_emit
    .option push
    .option norvc
    j       .Lcmd_done
    .option pop
    .balign 4
r4_ct3_core:
    mulh    a4, a2, t0
    mul     a2, a2, gp
    mulh    a2, a2, x26
    .option push
    .option norvc
    sub     a4, a4, a2
    .option pop
    sub     a2, a0, a4
    .option push
    .option norvc
    add     a0, a0, a4
    .option pop
    mulh    a4, a3, t0
    mul     a3, a3, gp
    mulh    a3, a3, x26
    .option push
    .option norvc
    sub     a4, a4, a3
    .option pop
    sub     a3, a1, a4
    .option push
    .option norvc
    add     a1, a1, a4
    .option pop
    mulh    a4, a1, t1
    mul     a1, a1, tp
    mulh    a1, a1, x26
    .option push
    .option norvc
    sub     a4, a4, a1
    .option pop
    sub     a1, a0, a4
    .option push
    .option norvc
    add     a0, a0, a4
    .option pop
    mulh    a4, a3, t2
    mul     a3, a3, s1
    mulh    a3, a3, x26
    .option push
    .option norvc
    sub     a4, a4, a3
    .option pop
    sub     a3, a2, a4
    add     a2, a2, a4
    ret
    .balign 4
derive_l7_mont4:
    mulh    t0, t1, s0
    mul     t1, t1, s1
    mul     t0, t0, x26
    sub     t0, t1, t0
mont4_entry:
    mul     t1, t2, t0
    mulh    t2, t2, t0
    mul     t1, t1, x27
    mulh    t1, t1, x26
    sub     t2, t2, t1
    .option push
    .option norvc
    ret
    .option pop
    .balign 4
r4_gs3_core:
    sub     a4, a1, a0
    .option push
    .option norvc
    add     a0, a0, a1
    .option pop
    mulh    a1, a4, t2
    mul     a4, a4, s1
    mulh    a4, a4, x26
    .option push
    .option norvc
    sub     a1, a1, a4
    .option pop
    sub     a4, a3, a2
    .option push
    .option norvc
    add     a2, a2, a3
    .option pop
    mulh    a3, a4, t1
    mul     a4, a4, tp
    mulh    a4, a4, x26
    .option push
    .option norvc
    sub     a3, a3, a4
    .option pop
    sub     a4, a2, a0
    .option push
    .option norvc
    add     a0, a0, a2
    .option pop
    mulh    a2, a4, t0
    mul     a4, a4, gp
    mulh    a4, a4, x26
    .option push
    .option norvc
    sub     a2, a2, a4
    .option pop
    sub     a4, a3, a1
    .option push
    .option norvc
    add     a1, a1, a3
    .option pop
    mulh    a3, a4, t0
    mul     a4, a4, gp
    mulh    a4, a4, x26
    sub     a3, a3, a4
    ret
    .balign 4
load_tw_base:
.Ltw_base_ref:
    auipc   a4, %pcrel_hi(.Ltw_flat)
    addi    a4, a4, %pcrel_lo(.Ltw_base_ref)
    sw      a4, 16(sp)
    ret
    .balign 4
init_l7_regs:
    lw      a5, 16(sp)
    addi    a4, sp, 56
    lui     s0, 0xdb
    addi    s0, s0, 0x56c
    addi    s1, zero, 1753
    .option push
    .option norvc
    ret
    .option pop
    .balign 4
init_r4_pass:
    .option push
    .option norvc
    lw      a4, 16(sp)
    .option pop
    slli    a1, a0, 1
    add     a0, a0, a4
    add     a1, a1, a4
    sw      a0, 8(sp)
    sw      a1, 12(sp)
    addi    s0, sp, 56
    ret
    .balign 4
load_r4_tw_step:
    .option push
    .option norvc
    lw      gp, 8(sp)
    .option pop
    lw      t0, 0(gp)
    .option push
    .option norvc
    add     gp, gp, a4
    .option pop
    sw      gp, 8(sp)
    lw      tp, 12(sp)
    lw      t1, 0(tp)
    lw      t2, 4(tp)
    .option push
    .option norvc
    add     tp, tp, a4
    .option pop
    add     tp, tp, a4
    sw      tp, 12(sp)
mul_tw3_qinv:
    mul     gp, t0, x27
    mul     tp, t1, x27
    mul     s1, t2, x27
    .option push
    .option norvc
    ret
    .option pop
    .balign 4
p24_pop4_dst:
    .option push
    .option norvc
    mv      a2, x17
    .option pop
    mv      a3, x17
    mv      a1, x17
    srli    a0, a2, 24
    .option push
    .option norvc
    slli    a2, a2, 8
    .option pop
    srli    a2, a2, 8
    sw      a2, 0(a4)
    slli    a5, a3, 16
    srli    a5, a5, 8
    or      a0, a0, a5
    sw      a0, 4(a4)
    srli    a3, a3, 16
    andi    a5, a1, 0xff
    slli    a5, a5, 16
    or      a3, a3, a5
    sw      a3, 8(a4)
    srli    a1, a1, 8
    sw      a1, 12(a4)
    ret
    .balign 4
load_p24_poly0:
    .option push
    .option norvc
    sw      ra, 12(sp)
    .option pop
    addi    a4, sp, 56
    lui     s1, 1
.Llp24_p:
    jal     ra, p24_pop4_dst
    addi    a4, a4, 16
    bne     a4, s1, .Llp24_p
    lw      ra, 12(sp)
    ret
    .balign 4
init_yz_bitbuf:
    .option push
    .option norvc
    li      t0, 18
    .option pop
    lui     t2, 0x20
    beqz    a3, .Iyz_go
    addi    t0, t0, 2
    .option push
    .option norvc
    slli    t2, t2, 2
    .option pop
.Iyz_go:
    slli    t1, t2, 1
    addi    t1, t1, -1
    li      gp, 0
    li      tp, 0
    addi    s0, sp, 56
    lui     s1, 1
    ret
    .balign 4
bitbuf_get:
    bge     gp, t0, .Lbb_have
    .option push
    .option norvc
    mv      a4, x17
    .option pop
    sll     a5, a4, gp
    or      a0, tp, a5
    and     a0, a0, t1
    sub     a5, t0, gp
    srl     tp, a4, a5
    addi    a4, zero, 32
    sub     gp, a4, a5
    .option push
    .option norvc
    ret
    .option pop
.Lbb_have:
    and     a0, tp, t1
    srl     tp, tp, t0
    sub     gp, gp, t0
    .option push
    .option norvc
    ret
    .option pop
    .balign 4
bitpack_emit:
    sll     a2, a0, t1
    or      tp, tp, a2
    .option push
    .option norvc
    add     t1, t1, gp
    .option pop
    addi    a2, zero, 32
    blt     t1, a2, .Lbpe_ret
    .option push
    .option norvc
    mv      x17, tp
    .option pop
    addi    t1, t1, -32
    li      tp, 0
    beqz    t1, .Lbpe_ret
    sub     t2, gp, t1
    srl     tp, a0, t2
.Lbpe_ret:
    .option push
    .option norvc
    ret
    .option pop
    .balign 4
load_g2_b:
    .option push
    .option norvc
    lw      a0, 4(sp)
    .option pop
    srli    a2, a0, 16
    andi    a0, a0, 0xff
load_dc_consts:
.Ldc_tbl_ref:
    auipc   a4, %pcrel_hi(.Ldc_tbl)
    addi    a4, a4, %pcrel_lo(.Ldc_tbl_ref)
    li      gp, 6
    li      t0, 14
    addi    a1, zero, 44
    beqz    a2, .Lldc_done
    addi    a4, a4, 8
    .option push
    .option norvc
    li      gp, 4
    .option pop
    li      t0, 15
    li      a1, 16
.Lldc_done:
    lw      a3, 0(a4)
    lw      a4, 4(a4)
    addi    a2, a3, 1
    slli    a5, a2, 1
    sw      t0, 12(sp)
    sw      a1, 16(sp)
    sub     t0, a2, a0
    addi    t2, t0, -1
    slli    t0, t0, 1
    addi    t0, t0, -1
    addi    a2, a0, 1
    li      tp, 0
    li      t1, 0
    addi    s0, sp, 56
    ret
    .balign 4
.Lcmd_intt:
    lw      a0, 4(sp)
    andi    a0, a0, 4
    beqz    a0, .Lintt_p0_prep
    addi    s0, sp, 24
    addi    s1, s0, 32
.Liuh_rdh:
    .option push
    .option norvc
    mv      a0, x17
    .option pop
    sw      a0, 0(s0)
    addi    s0, s0, 4
    bne     s0, s1, .Liuh_rdh
.Lintt_p0_prep:
    jal     ra, load_tw_base
    jal     ra, init_l7_regs
    addi    tp, a5, 508
    addi    gp, a5, 504
    .option push
    .option norvc
    lui     a5, 1
    .option pop
.Lintt_p0:
    lw      a0, 0(a4)
    lw      a1, 4(a4)
    lw      a2, 8(a4)
    lw      a3, 12(a4)
    lw      t1, 4(gp)
    sub     t2, a1, a0
    add     a0, a0, a1
    jal     ra, derive_l7_mont4
    lw      t1, 0(gp)
    .option push
    .option norvc
    mv      a1, t2
    .option pop
    sub     t2, a3, a2
    add     a2, a2, a3
    jal     ra, derive_l7_mont4
    lw      t0, 0(tp)
    .option push
    .option norvc
    mv      a3, t2
    .option pop
    mul     t1, t0, x27
    sub     t2, a2, a0
    .option push
    .option norvc
    add     a0, a0, a2
    .option pop
    mulh    a2, t2, t0
    mul     t2, t2, t1
    mulh    t2, t2, x26
    sub     a2, a2, t2
    sub     t2, a3, a1
    .option push
    .option norvc
    add     a1, a1, a3
    .option pop
    mulh    a3, t2, t0
    mul     t2, t2, t1
    mulh    t2, t2, x26
    sub     a3, a3, t2
    srai    t2, a0, 23
    mul     t2, t2, x26
    sub     a0, a0, t2
    .option push
    .option norvc
    sw      a0, 0(a4)
    .option pop
    sw      a1, 4(a4)
    sw      a2, 8(a4)
    sw      a3, 12(a4)
    addi    a4, a4, 16
    addi    gp, gp, -8
    addi    tp, tp, -4
    bne     a4, a5, .Lintt_p0
    addi    a0, zero, 124
    .option push
    .option norvc
    jal     ra, init_r4_pass
    .option pop
.Lintt_p1_blk:
    li      a4, -4
    jal     ra, load_r4_tw_step
    addi    a5, s0, 16
.Lintt_p1_in:
    lw      a0, 0(s0)
    lw      a1, 16(s0)
    lw      a2, 32(s0)
    lw      a3, 48(s0)
    jal     ra, r4_gs3_core
    sw      a0, 0(s0)
    sw      a1, 16(s0)
    sw      a2, 32(s0)
    sw      a3, 48(s0)
    addi    s0, s0, 4
    bne     s0, a5, .Lintt_p1_in
    addi    s0, s0, 48
    .option push
    .option norvc
    lui     a4, 1
    .option pop
    bne     s0, a4, .Lintt_p1_blk
    li      a0, 28
    jal     ra, init_r4_pass
.Lintt_p2_blk:
    li      a4, -4
    jal     ra, load_r4_tw_step
    addi    a5, s0, 64
.Lintt_p2_in:
    lw      a0, 0(s0)
    lw      a1, 64(s0)
    lw      a2, 128(s0)
    lw      a3, 192(s0)
    jal     ra, r4_gs3_core
    sw      a0, 0(s0)
    .option push
    .option norvc
    sw      a1, 64(s0)
    .option pop
    addi    s0, s0, 4
    sw      a2, 124(s0)
    sw      a3, 188(s0)
    bne     s0, a5, .Lintt_p2_in
    addi    s0, s0, 192
    .option push
    .option norvc
    lui     a4, 1
    .option pop
    bne     s0, a4, .Lintt_p2_blk
    .option push
    .option norvc
    lw      a4, 16(sp)
    .option pop
    lw      a5, 512(a4)
    .option push
    .option norvc
    sw      a5, 8(sp)
    .option pop
    lw      t0, 4(a4)
    .option push
    .option norvc
    mv      t2, a5
    .option pop
    jal     ra, mont4_entry
    mv      t0, t2
    lw      t1, 8(a4)
    lw      t2, 12(a4)
    .option push
    .option norvc
    jal     ra, mul_tw3_qinv
    .option pop
    mul     a5, a5, x27
    addi    s0, sp, 56
.Lintt_p3:
    lw      a0, 0(s0)
    lw      a1, 256(s0)
    lw      a2, 512(s0)
    lw      a3, 768(s0)
    jal     ra, r4_gs3_core
    lw      a4, 8(sp)
    mulh    ra, a0, a4
    mul     a0, a0, a5
    mulh    a0, a0, x26
    sub     a0, ra, a0
    mulh    ra, a1, a4
    mul     a1, a1, a5
    mulh    a1, a1, x26
    sub     a1, ra, a1
    .option push
    .option norvc
    lw      a4, 4(sp)
    .option pop
    addi    a4, a4, -1
    beqz    a4, .Lintt_p3_st
    srai    ra, a0, 31
    srai    a4, a1, 31
    and     ra, ra, x26
    and     a4, a4, x26
    add     a0, a0, ra
    add     a1, a1, a4
    srai    ra, a2, 31
    srai    a4, a3, 31
    and     ra, ra, x26
    and     a4, a4, x26
    add     a2, a2, ra
    add     a3, a3, a4
.Lintt_p3_st:
    sw      a1, 256(s0)
    sw      a2, 512(s0)
    sw      a3, 768(s0)
    .option push
    .option norvc
    sw      a0, 0(s0)
    .option pop
    addi    s0, s0, 4
    addi    a4, sp, 312
    bne     s0, a4, .Lintt_p3
    .option push
    .option norvc
    lw      a0, 4(sp)
    .option pop
    andi    a1, a0, 6
    beqz    a1, .Lcmd_done
    andi    a2, a0, 1
    jal     ra, load_dc_consts
    lw      a1, 4(sp)
    .option push
    .option norvc
    andi    a1, a1, 4
    .option pop
    bnez    a1, .Lfused_sparse_uh
    lui     s1, 1
    lw      t0, 12(sp)
.Ldc_c:
    lw      a0, 0(s0)
    add     a1, a0, a3
    mulh    a1, a1, a4
    srl     a1, a1, t0
    mul     a2, a1, a5
    sub     a0, a0, a2
    lw      a2, 16(sp)
    sltu    a2, a1, a2
    xori    t2, a2, 1
    sub     a0, a0, t2
    addi    t2, a3, 1
    add     a0, a0, t2
    sw      a0, 0(s0)
    sub     a2, zero, a2
    and     a0, a1, a2
    jal     ra, bitpack_emit
    addi    s0, s0, 4
    bne     s0, s1, .Ldc_c
    lw      a0, 4(sp)
    andi    a0, a0, 8
    bnez    a0, .Lstore_p24_clean
    j       .Lcmd_done
.Lfused_sparse_uh:
    addi    s1, sp, 24
.Lsuh_hw:
    lw      t0, 0(s1)
    addi    s1, s1, 4
    sw      s1, 8(sp)
    addi    s1, s0, 128
.Lsuh_c:
    .option push
    .option norvc
    lw      a1, 0(s0)
    .option pop
    add     a0, a1, a3
    mulh    a0, a0, a4
    .option push
    .option norvc
    lw      t2, 12(sp)
    .option pop
    srl     a0, a0, t2
    .option push
    .option norvc
    lw      a2, 16(sp)
    .option pop
    bne     a0, a2, .Lsuh_h
    .option push
    .option norvc
    li      a0, 0
    .option pop
.Lsuh_h:
    andi    a2, t0, 1
    srli    t0, t0, 1
    .option push
    .option norvc
    beqz    a2, .Lsuh_pk
    .option pop
    mul     t2, a0, a5
    sub     a1, a1, t2
    .option push
    .option norvc
    addi    a1, a1, -1
    .option pop
    addi    t2, a3, 1
    sltu    a2, a1, t2
    .option push
    .option norvc
    lw      t2, 16(sp)
    .option pop
    beqz    a2, .Lsuh_dec
    addi    a0, a0, 1
    bne     a0, t2, .Lsuh_pk
    .option push
    .option norvc
    li      a0, 0
    .option pop
    j       .Lsuh_pk
.Lsuh_dec:
    addi    a0, a0, -1
    bge     a0, zero, .Lsuh_pk
    addi    a0, t2, -1
.Lsuh_pk:
    jal     ra, bitpack_emit
    addi    s0, s0, 4
    bne     s0, s1, .Lsuh_c
    lw      s1, 8(sp)
    addi    a2, sp, 56
    bne     s1, a2, .Lsuh_hw
    .option push
    .option norvc
    j       .Lcmd_done
    .option pop
    .balign 4
.Lcmd_mac_multi:
    lw      a0, 4(sp)
    sw      a0, 16(sp)
    addi    a0, sp, 56
    sw      a0, 12(sp)
.Lmacm_grp:
    li      a0, 0
    li      a1, 0
    li      a2, 0
    li      a3, 0
    li      t0, 0
    li      t1, 0
    li      t2, 0
    li      gp, 0
    lw      a4, 16(sp)
    sw      a4, 8(sp)
.Lmacm_j:
    mv      a4, x17
    mv      a5, x17
    srli    ra, a4, 24
    srli    tp, a5, 24
    slli    a4, a4, 8
    slli    a5, a5, 8
    srli    a4, a4, 8
    srli    a5, a5, 8
    mul     s0, a4, a5
    mulh    s1, a4, a5
    add     a0, a0, s0
    add     t0, t0, s1
    sltu    s0, a0, s0
    .option push
    .option norvc
    add     t0, t0, s0
    .option pop
    mv      a4, x17
    mv      a5, x17
    slli    s0, a4, 16
    slli    s1, a5, 16
    srli    s0, s0, 8
    srli    s1, s1, 8
    or      s0, s0, ra
    or      s1, s1, tp
    srli    ra, a4, 16
    srli    tp, a5, 16
    mul     a4, s0, s1
    mulh    a5, s0, s1
    add     a1, a1, a4
    add     t1, t1, a5
    sltu    a4, a1, a4
    .option push
    .option norvc
    add     t1, t1, a4
    .option pop
    mv      a4, x17
    mv      a5, x17
    andi    s0, a4, 0xff
    andi    s1, a5, 0xff
    slli    s0, s0, 16
    slli    s1, s1, 16
    or      s0, s0, ra
    or      s1, s1, tp
    srli    ra, a4, 8
    srli    tp, a5, 8
    mul     a4, s0, s1
    mulh    a5, s0, s1
    add     a2, a2, a4
    add     t2, t2, a5
    sltu    a4, a2, a4
    .option push
    .option norvc
    add     t2, t2, a4
    .option pop
    mul     a4, ra, tp
    mulh    a5, ra, tp
    add     a3, a3, a4
    add     gp, gp, a5
    sltu    a4, a3, a4
    .option push
    .option norvc
    add     gp, gp, a4
    .option pop
    lw      a4, 8(sp)
    addi    a4, a4, -1
    sw      a4, 8(sp)
    bnez    a4, .Lmacm_j
    lw      s0, 12(sp)
    mv      a4, a0
    mv      a5, t0
    jal     ra, mont_red_one
    sw      a5, 0(s0)
    mv      a4, a1
    mv      a5, t1
    jal     ra, mont_red_one
    sw      a5, 4(s0)
    mv      a4, a2
    mv      a5, t2
    jal     ra, mont_red_one
    sw      a5, 8(s0)
    mv      a4, a3
    mv      a5, gp
    jal     ra, mont_red_one
    sw      a5, 12(s0)
    addi    s0, s0, 16
    sw      s0, 12(sp)
    lui     a4, 1
    bne     s0, a4, .Lmacm_grp
    .option push
    .option norvc
    j       .Lcmd_done
    .option pop
    .balign 4
mont_red_one:
    mul     a4, a4, x27
    mulh    a4, a4, x26
    sub     a5, a5, a4
    ret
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
