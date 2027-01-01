/* XP-1 Family B: Quarter-Striped Split-4 Zero-Reload 4-Bio ML-KEM-512 — Core 2 (FIFO x18) */
.section .text
    .option norvc
.globl _start

_start:
    lui     x2, 1
    addi    x2, x2, -688
    .option rvc
    c.swsp  x0, 0(sp)
    c.swsp  x0, 8(sp)
    .option norvc
    la      t0, ro_consts
    sw      x5, 44(x2)
    lw      x6, 0(x5)
    .option rvc
    c.lui   x3, 1
    c.swsp  x6, 12(sp)
    .option norvc
    addi    x3, x3, -767
cmd_loop:
    addi    x5, x18, 0
    andi    x6, x5, 255
    srli    x14, x5, 8
    andi    x14, x14, 255
    slli    x6, x6, 1
    la      t2, ro_jt
    add     x7, x7, x6
    lhu     t2, 0(t2)
    la      t0, do_halt
    .option rvc
    c.add   x7, x5
    c.jr    x7
    .option norvc
cmd_loop_tx:
    lui     x5, 0x10000
    addi    x27, x5, 0
    .option rvc
    c.mv    x5, x30
    c.j     cmd_loop
    .option norvc
do_halt:
    .hword  0x0000
    .balign 4
fn_swar_gs_sp:
    .option rvc
    c.sub   x8, x9
    c.lwsp  x9, 24(sp)
    c.add   x8, x9
    c.j     fn_swar_pl
    .option norvc
fn_swar_pl:
    and     x9, x8, x11
    srli    x8, x8, 16
    mul     s1, s1, x27
    mul     s0, s0, x27
    mulhu   s1, s1, gp
    mulhu   s0, s0, gp
    slli    x8, x8, 16
    .option rvc
    c.or    x8, x9
    c.jr    x1
    .option norvc
fn_ring_a2a:
    .option rvc
    c.mv    x5, x10
    c.mv    x6, x11
    .option norvc
    addi    x10, x5, 32
    addi    x11, x6, 96
    addi    x4, x10, 32
.Lring_d3:
    lw      x12, 0(x10)
    .option rvc
    c.lw    x13, 4(x10)
    c.lw    x14, 8(x10)
    c.lw    x15, 12(x10)
    c.li    x7, 3
    .option norvc
.Lring_h3:
    addi    x18, x12, 0
    .option rvc
    c.mv    x18, x13
    c.mv    x18, x14
    c.mv    x18, x15
    c.mv    x12, x17
    c.mv    x13, x17
    c.mv    x14, x17
    c.mv    x15, x17
    c.addi  x7, -1
    .option norvc
    bne     x7, x0, .Lring_h3
    .option rvc
    c.sw    x12, 0(x11)
    c.sw    x13, 4(x11)
    c.sw    x14, 8(x11)
    c.sw    x15, 12(x11)
    c.addi  x10, 16
    c.addi  x11, 16
    .option norvc
    bne     a0, tp, .Lring_d3
    .option rvc
    c.mv    x10, x5
    c.mv    x11, x6
    .option norvc
    addi    x4, x10, 32
.Lring_d2:
    lw      x12, 0(x10)
    .option rvc
    c.lw    x13, 4(x10)
    c.lw    x14, 8(x10)
    c.lw    x15, 12(x10)
    c.li    x7, 2
    .option norvc
.Lring_h2:
    addi    x18, x12, 0
    .option rvc
    c.mv    x18, x13
    c.mv    x18, x14
    c.mv    x18, x15
    c.mv    x12, x17
    c.mv    x13, x17
    c.mv    x14, x17
    c.mv    x15, x17
    c.addi  x7, -1
    .option norvc
    bne     x7, x0, .Lring_h2
    .option rvc
    c.sw    x12, 0(x11)
    c.sw    x13, 4(x11)
    c.sw    x14, 8(x11)
    c.sw    x15, 12(x11)
    c.addi  x10, 16
    c.addi  x11, 16
    .option norvc
    bne     a0, tp, .Lring_d2
    addi    x10, x5, 96
    addi    x11, x6, 32
    addi    x4, x10, 32
.Lring_d1:
    lw      x12, 0(x10)
    .option rvc
    c.lw    x13, 4(x10)
    c.lw    x14, 8(x10)
    c.lw    x15, 12(x10)
    c.li    x7, 1
    .option norvc
.Lring_h1:
    addi    x18, x12, 0
    .option rvc
    c.mv    x18, x13
    c.mv    x18, x14
    c.mv    x18, x15
    c.mv    x12, x17
    c.mv    x13, x17
    c.mv    x14, x17
    c.mv    x15, x17
    c.addi  x7, -1
    .option norvc
    bne     x7, x0, .Lring_h1
    .option rvc
    c.sw    x12, 0(x11)
    c.sw    x13, 4(x11)
    c.sw    x14, 8(x11)
    c.sw    x15, 12(x11)
    c.addi  x10, 16
    c.addi  x11, 16
    .option norvc
    bne     a0, tp, .Lring_d1
    jalr    x0, x1, 0
fn_copy_a_to_braw:
    addi    x5, x14, -1
    .option rvc
    c.slli  x5, 7
    c.addi4spn x11, sp, 48
    c.add   x11, x5
    c.addi4spn x10, sp, 560
    .option norvc
    addi    x12, x10, 128
.Lcp_lp:
    lw      x5, 0(x10)
    sw      x5, 0(x11)
    .option rvc
    c.addi  x10, 4
    c.addi  x11, 4
    .option norvc
    bne     a0, a2, .Lcp_lp
    jalr    x0, x1, 0
fn_store_mode:
    beq     x26, x0, .Lfsm_st
    lhu     s1, 0(a0)
    addi    x6, x0, 1
    beq     x26, t1, .Lfsm_add
    sub     x5, x5, x9
    srai    x6, x5, 31
    and     x6, x6, x3
    add     x5, x5, x6
    sh      t0, 0(a0)
    jalr    x0, x1, 0
.Lfsm_add:
    add     x5, x5, x9
    sub     x6, x5, x3
    srai    x9, x6, 31
    and     x9, x9, x3
    add     x5, x6, x9
.Lfsm_st:
    sh      t0, 0(a0)
    jalr    x0, x1, 0
do_timer_start:
    addi    x5, x31, 0
    .option rvc
    c.swsp  x5, 4(sp)
    c.j     cmd_loop
    .option norvc
do_timer_stop:
    .option rvc
    c.mv    x5, x31
    c.lwsp  x6, 4(sp)
    .option norvc
    sub     x5, x5, x6
    .option rvc
    c.mv    x18, x5
    c.j     cmd_loop_tx
    .option norvc
do_load_a:
    beq     x14, x0, .Lld_fifo
    .option rvc
    c.jal   fn_copy_a_to_braw
    c.j     cmd_loop
    .option norvc
.Lld_fifo:
    addi    x10, x2, 560
    addi    x11, x10, 128
.Lld_lp:
    addi    x5, x18, 0
    sw      x5, 0(x10)
    addi    x10, x10, 4
    bne     a0, a1, .Lld_lp
    j       cmd_loop
do_store_a:
    addi    x10, x2, 560
    addi    x11, x10, 128
.Lsta_lp:
    lw      x5, 0(x10)
    .option rvc
    c.mv    x18, x5
    c.addi  x10, 4
    .option norvc
    bne     a0, a1, .Lsta_lp
    j       cmd_loop_tx
do_cbd:
    andi    x5, x14, 1
    bne     x5, x0, do_cbd3
    addi    x10, x2, 560
    addi    x11, x10, 128
    srli    x26, x14, 1
    andi    x26, x26, 1
    .option rvc
    c.mv    t2, gp
    c.addi  t2, -2                /* Q - 2 (BLEP-001 safe: 16-bit c.addi) */
    .option norvc
    lui     x8, 0x55555
    addi    x8, x8, 1365
    lui     x15, 0xccccd
    addi    x15, x15, -820
    lui     x4, 0x33333
    addi    x4, x4, 819
.Lcbd2_lp:
    .option rvc
    c.mv    x12, x18
    c.xor   x12, x15
    .option norvc
    srli    x13, x12, 1
    .option rvc
    c.and   x13, x8
    c.sub   x12, x13
    .option norvc
    and     x13, x12, x4
    srli    x12, x12, 2
    and     x12, x12, x4
    .option rvc
    c.li    x14, 8
    c.add   x12, x13
    .option norvc
.Lcbd2_c:
    andi    x5, x12, 15
    add     x5, x5, x7
    beq     x26, x0, .Lcbd2_fst
    sub     x6, x5, x3
    srai    x9, x6, 31
    and     x9, x9, x3
    add     x5, x6, x9
    .option rvc
    c.jal   fn_store_mode
    c.j     .Lcbd2_nx
    .option norvc
.Lcbd2_fst:
    sh      t0, 0(a0)
.Lcbd2_nx:
    .option rvc
    c.srli  x12, 4
    c.addi  x10, 2
    c.addi  x14, -1
    c.bnez  x14, .Lcbd2_c
    .option norvc
    bne     a0, a1, .Lcbd2_lp
    j       cmd_loop
do_cbd3:
    addi    x10, x2, 560
    addi    x11, x10, 128
    lui     x26, 0x249
    addi    x26, x26, 585
    lui     x27, 0xe39
    addi    x27, x27, -456
    j       .Lcbd3_go
.Lcbd3_4c:
    xor     x12, x12, x27
    and     x5, x12, x26
    srli    x6, x12, 1
    and     x6, x6, x26
    add     x5, x5, x6
    srli    x6, x12, 2
    and     x6, x6, x26
    .option rvc
    c.li    x14, 4
    c.add   x5, x6
    .option norvc
.Lcbd3_2w:
    andi    x6, x5, 7
    srli    x7, x5, 3
    andi    x7, x7, 7
    add     x6, x6, x7
    .option rvc
    c.add   x6, x3
    c.addi  x6, -3
    .option norvc
    sh      t1, 0(a0)
    srli    x5, x5, 6
    addi    x14, x14, -1
    .option rvc
    c.addi  x10, 2
    c.bnez  x14, .Lcbd3_2w
    .option norvc
    jalr    x0, x1, 0
.Lcbd3_go:
    addi    x8, x18, 0
    .option rvc
    c.mv    x12, x8
    c.jal   .Lcbd3_4c
    .option norvc
    srli    x12, x8, 24
    addi    x8, x18, 0
    slli    x5, x8, 8
    or      x12, x12, x5
    jal     ra, .Lcbd3_4c
    srli    x12, x8, 16
    addi    x8, x18, 0
    slli    x5, x8, 16
    or      x12, x12, x5
    jal     ra, .Lcbd3_4c
    srli    x12, x8, 8
    jal     ra, .Lcbd3_4c
    bne     a0, a1, .Lcbd3_go
    j       cmd_loop
do_split_ntt:
    sw      x14, 36(x2)
    jal     ra, fn_barrier
    .option rvc
    c.addi4spn x10, sp, 560
    c.addi4spn x11, sp, 432
    c.jal   fn_ring_a2a
    c.lui   x11, 16
    c.addi  x11, -1
    c.addi4spn x10, sp, 432
    .option norvc
    addi    x8, x10, 32
    sw      x8, 16(x2)
    lui     x5, 0x5b076
    addi    x5, x5, -1273
    la      tp, ro_ntt_twid
    lw      x6, 0(x4)
    lw      x7, 4(x4)
    lw      x26, 8(x4)
.Lsn_l01:
    .option rvc
    c.lw    x12, 0(x10)
    c.lw    x13, 32(x10)
    .option norvc
    lw      x14, 192(x10)
    .option rvc
    c.lw    x15, 96(x10)
    c.add   x12, x5
    c.add   x13, x5
    c.mv    x27, x6
    c.mv    x8, x14
    c.jal   fn_swar_pl
    .option norvc
    sub     x14, x12, x8
    .option rvc
    c.add   x12, x8
    c.mv    x27, x6
    c.mv    x8, x15
    c.jal   fn_swar_pl
    .option norvc
    sub     x15, x13, x8
    .option rvc
    c.add   x13, x8
    c.mv    x27, x7
    c.mv    x8, x13
    c.jal   fn_swar_pl
    .option norvc
    sub     x13, x12, x8
    .option rvc
    c.add   x12, x8
    c.mv    x27, x26
    c.mv    x8, x15
    c.jal   fn_swar_pl
    .option norvc
    sub     x15, x14, x8
    add     x14, x14, x8
    .option rvc
    c.sw    x12, 0(x10)
    c.sw    x13, 32(x10)
    .option norvc
    sw      x14, 192(x10)
    sw      x15, 96(x10)
    .option rvc
    c.addi  x10, 4
    c.lwsp  x8, 16(sp)
    .option norvc
    bne     a0, s0, .Lsn_l01
    .option rvc
    c.addi4spn x10, sp, 432
    c.addi4spn x11, sp, 560
    c.jal   fn_ring_a2a
    c.lui   x11, 16
    c.addi  x11, -1
    c.addi4spn x10, sp, 560
    .option norvc
    addi    x8, x10, 16
    sw      x8, 16(x2)
    la      tp, ro_ntt_twid + 20
.Lsn_r8:
    .option rvc
    c.lw    x12, 0(x10)
    c.lw    x13, 16(x10)
    c.lw    x14, 32(x10)
    c.lw    x15, 48(x10)
    .option norvc
    lw      x5, 64(x10)
    lw      x6, 80(x10)
    lw      x7, 96(x10)
    lw      x26, 112(x10)
    lw      x27, -8(x4)
    .option rvc
    c.mv    x8, x5
    c.jal   fn_swar_pl
    .option norvc
    sub     x5, x12, x8
    add     x12, x12, x8
    .option rvc
    c.mv    x8, x6
    c.jal   fn_swar_pl
    .option norvc
    sub     x6, x13, x8
    add     x13, x13, x8
    .option rvc
    c.mv    x8, x7
    c.jal   fn_swar_pl
    .option norvc
    sub     x7, x14, x8
    add     x14, x14, x8
    .option rvc
    c.mv    x8, x26
    c.jal   fn_swar_pl
    .option norvc
    sub     x26, x15, x8
    add     x15, x15, x8
    lw      x27, -4(x4)
    .option rvc
    c.mv    x8, x14
    c.jal   fn_swar_pl
    .option norvc
    sub     x14, x12, x8
    add     x12, x12, x8
    .option rvc
    c.mv    x8, x15
    c.jal   fn_swar_pl
    .option norvc
    sub     x15, x13, x8
    add     x13, x13, x8
    lw      x27, 0(x4)
    .option rvc
    c.mv    x8, x7
    c.jal   fn_swar_pl
    .option norvc
    sub     x7, x5, x8
    add     x5, x5, x8
    .option rvc
    c.mv    x8, x26
    c.jal   fn_swar_pl
    .option norvc
    sub     x26, x6, x8
    add     x6, x6, x8
    lw      x27, 4(x4)
    .option rvc
    c.mv    x8, x13
    c.jal   fn_swar_pl
    .option norvc
    sub     x13, x12, x8
    add     x12, x12, x8
    lw      x27, 8(x4)
    .option rvc
    c.mv    x8, x15
    c.jal   fn_swar_pl
    .option norvc
    sub     x15, x14, x8
    add     x14, x14, x8
    lw      x27, 12(x4)
    .option rvc
    c.mv    x8, x6
    c.jal   fn_swar_pl
    .option norvc
    sub     x6, x5, x8
    add     x5, x5, x8
    lw      x27, 16(x4)
    .option rvc
    c.mv    x8, x26
    c.jal   fn_swar_pl
    .option norvc
    sub     x26, x7, x8
    add     x7, x7, x8
    .option rvc
    c.sw    x12, 0(x10)
    c.sw    x13, 16(x10)
    c.sw    x14, 32(x10)
    c.sw    x15, 48(x10)
    .option norvc
    sw      x5, 64(x10)
    sw      x6, 80(x10)
    sw      x7, 96(x10)
    sw      x26, 112(x10)
    .option rvc
    c.addi  x10, 4
    c.lwsp  x8, 16(sp)
    .option norvc
    bne     a0, s0, .Lsn_r8
    addi    x10, x2, 560
    addi    x8, x10, 128
    sw      x8, 16(x2)
    la      tp, ro_ntt_twid + 40
.Lsn_r4:
    .option rvc
    c.lw    x12, 0(x10)
    c.lw    x13, 4(x10)
    c.lw    x14, 8(x10)
    c.lw    x15, 12(x10)
    .option norvc
    lw      x27, 0(x4)
    .option rvc
    c.mv    x8, x14
    c.jal   fn_swar_pl
    .option norvc
    sub     x14, x12, x8
    add     x12, x12, x8
    .option rvc
    c.mv    x8, x15
    c.jal   fn_swar_pl
    .option norvc
    sub     x15, x13, x8
    add     x13, x13, x8
    lw      x27, 4(x4)
    .option rvc
    c.mv    x8, x13
    c.jal   fn_swar_pl
    .option norvc
    sub     x13, x12, x8
    add     x12, x12, x8
    lw      x27, 8(x4)
    .option rvc
    c.mv    x8, x15
    c.jal   fn_swar_pl
    .option norvc
    sub     x15, x14, x8
    .option rvc
    c.add   x14, x8
    c.sw    x12, 0(x10)
    c.sw    x13, 4(x10)
    c.sw    x14, 8(x10)
    c.sw    x15, 12(x10)
    c.addi  x10, 16
    c.addi  x4, 12
    c.lwsp  x8, 16(sp)
    .option norvc
    bne     a0, s0, .Lsn_r4
    lw      x14, 36(x2)
    beq     x14, x0, cmd_loop
    jal     ra, fn_copy_a_to_braw
    j       cmd_loop
do_split_intt:
    jal     ra, fn_barrier
    lui     x11, 0x10
    .option rvc
    c.addi  x11, -1
    c.addi4spn x10, sp, 560
    .option norvc
    addi    x8, x10, 128
    .option rvc
    c.swsp  x8, 16(sp)
    c.lwsp  x5, 44(sp)
    .option norvc
    lw      x7, 8(x5)
    slli    x5, x3, 16
    or      x5, x5, x3
    slli    x6, x5, 1
    la      tp, ro_intt_twid + 48
.Lsi_r4:
    .option rvc
    c.lw    x12, 0(x10)
    c.lw    x13, 4(x10)
    c.lw    x14, 8(x10)
    c.lw    x15, 12(x10)
    .option norvc
    lw      x27, 0(x4)
    add     x8, x13, x5
    .option rvc
    c.sub   x8, x12
    c.add   x12, x13
    .option norvc
    jal     ra, fn_swar_pl
    addi    x13, x8, 0
    lw      x27, 4(x4)
    add     x8, x15, x5
    .option rvc
    c.sub   x8, x14
    c.add   x14, x15
    .option norvc
    jal     ra, fn_swar_pl
    addi    x15, x8, 0
    lw      x27, 8(x4)
    add     x8, x14, x6
    .option rvc
    c.sub   x8, x12
    c.add   x12, x14
    .option norvc
    jal     ra, fn_swar_pl
    addi    x14, x8, 0
    add     x8, x15, x6
    .option rvc
    c.sub   x8, x13
    c.add   x13, x15
    .option norvc
    jal     ra, fn_swar_pl
    addi    x15, x8, 0
    .option rvc
    c.mv    x27, x7
    c.mv    x8, x12
    .option norvc
    jal     ra, fn_swar_pl
    .option rvc
    c.mv    x12, x8
    c.sw    x12, 0(x10)
    c.sw    x13, 4(x10)
    c.sw    x14, 8(x10)
    c.sw    x15, 12(x10)
    c.addi  x10, 16
    c.addi  x4, 12
    c.lwsp  x8, 16(sp)
    .option norvc
    bne     a0, s0, .Lsi_r4
    addi    x10, x2, 560
    addi    x8, x10, 16
    sw      x8, 16(x2)
    la      tp, ro_intt_twid + 28
.Lsi_r8:
    .option rvc
    c.lw    x12, 0(x10)
    c.lw    x13, 16(x10)
    c.lw    x14, 32(x10)
    c.lw    x15, 48(x10)
    .option norvc
    lw      x5, 64(x10)
    lw      x6, 80(x10)
    lw      x7, 96(x10)
    lw      x26, 112(x10)
    slli    x8, x3, 16
    or      x8, x8, x3
    .option rvc
    c.slli  x8, 1
    c.swsp  x8, 24(sp)
    .option norvc
    lw      x27, -8(x4)
    addi    x8, x13, 0
    .option rvc
    c.mv    x9, x12
    c.add   x12, x13
    .option norvc
    jal     ra, fn_swar_gs_sp
    addi    x13, x8, 0
    lw      x27, -4(x4)
    addi    x8, x15, 0
    .option rvc
    c.mv    x9, x14
    c.add   x14, x15
    .option norvc
    jal     ra, fn_swar_gs_sp
    addi    x15, x8, 0
    lw      x27, 0(x4)
    addi    x8, x6, 0
    .option rvc
    c.mv    x9, x5
    c.add   x5, x6
    .option norvc
    jal     ra, fn_swar_gs_sp
    addi    x6, x8, 0
    lw      x27, 4(x4)
    addi    x8, x26, 0
    .option rvc
    c.mv    x9, x7
    c.add   x7, x26
    .option norvc
    jal     ra, fn_swar_gs_sp
    .option rvc
    c.mv    x26, x8
    c.lwsp  x8, 24(sp)
    c.slli  x8, 1
    c.swsp  x8, 24(sp)
    .option norvc
    lw      x27, 8(x4)
    addi    x8, x14, 0
    .option rvc
    c.mv    x9, x12
    c.add   x12, x14
    .option norvc
    jal     ra, fn_swar_gs_sp
    addi    x14, x8, 0
    lw      x27, 8(x4)
    addi    x8, x15, 0
    .option rvc
    c.mv    x9, x13
    c.add   x13, x15
    .option norvc
    jal     ra, fn_swar_gs_sp
    addi    x15, x8, 0
    lw      x27, 12(x4)
    addi    x8, x7, 0
    .option rvc
    c.mv    x9, x5
    c.add   x5, x7
    .option norvc
    jal     ra, fn_swar_gs_sp
    addi    x7, x8, 0
    lw      x27, 12(x4)
    addi    x8, x26, 0
    .option rvc
    c.mv    x9, x6
    c.add   x6, x26
    .option norvc
    jal     ra, fn_swar_gs_sp
    .option rvc
    c.mv    x26, x8
    c.lwsp  x8, 24(sp)
    c.slli  x8, 1
    c.swsp  x8, 24(sp)
    .option norvc
    lw      x27, 16(x4)
    addi    x8, x5, 0
    .option rvc
    c.mv    x9, x12
    c.add   x12, x5
    .option norvc
    jal     ra, fn_swar_gs_sp
    .option rvc
    c.mv    x5, x8
    c.mv    x8, x6
    c.mv    x9, x13
    c.add   x13, x6
    .option norvc
    jal     ra, fn_swar_gs_sp
    .option rvc
    c.mv    x6, x8
    c.mv    x8, x7
    c.mv    x9, x14
    c.add   x14, x7
    .option norvc
    jal     ra, fn_swar_gs_sp
    .option rvc
    c.mv    x7, x8
    c.mv    x8, x26
    c.mv    x9, x15
    c.add   x15, x26
    .option norvc
    jal     ra, fn_swar_gs_sp
    .option rvc
    c.mv    x26, x8
    c.lwsp  x8, 44(sp)
    .option norvc
    lw      x27, 8(x8)
    addi    x8, x12, 0
    jal     ra, fn_swar_pl
    addi    x12, x8, 0
    .option rvc
    c.sw    x12, 0(x10)
    c.sw    x13, 16(x10)
    c.sw    x14, 32(x10)
    c.sw    x15, 48(x10)
    .option norvc
    sw      x5, 64(x10)
    sw      x6, 80(x10)
    sw      x7, 96(x10)
    sw      x26, 112(x10)
    .option rvc
    c.addi  x10, 4
    c.lwsp  x8, 16(sp)
    .option norvc
    bne     a0, s0, .Lsi_r8
    .option rvc
    c.addi4spn x10, sp, 560
    c.addi4spn x11, sp, 432
    .option norvc
    jal     ra, fn_ring_a2a
    lui     x11, 0x10
    .option rvc
    c.addi  x11, -1
    c.addi4spn x10, sp, 432
    .option norvc
    addi    x8, x10, 32
    sw      x8, 16(x2)
    la      tp, ro_intt_twid
    lw      x5, 8(x4)
    lw      x6, 12(x4)
    slli    x7, x3, 4
    slli    x26, x3, 16
    or      x26, x26, x3
    slli    x26, x26, 3
.Lsi_l56:
    .option rvc
    c.lw    x12, 0(x10)
    c.lw    x13, 32(x10)
    .option norvc
    lw      x14, 192(x10)
    lw      x15, 96(x10)
    lw      x27, 0(x4)
    add     x8, x13, x26
    .option rvc
    c.sub   x8, x12
    c.add   x12, x13
    .option norvc
    jal     ra, fn_swar_pl
    addi    x13, x8, 0
    lw      x27, 4(x4)
    add     x8, x15, x26
    .option rvc
    c.sub   x8, x14
    c.add   x14, x15
    .option norvc
    jal     ra, fn_swar_pl
    addi    x15, x8, 0
    .option rvc
    c.swsp  x26, 24(sp)
    c.mv    x8, x12
    c.mv    x9, x14
    c.jal   .Lsi_l6p
    c.mv    x12, x8
    c.mv    x14, x9
    c.mv    x8, x13
    c.mv    x9, x15
    c.jal   .Lsi_l6p
    c.mv    x13, x8
    c.mv    x15, x9
    c.lwsp  x26, 24(sp)
    c.sw    x12, 0(x10)
    c.sw    x13, 32(x10)
    .option norvc
    sw      x14, 192(x10)
    sw      x15, 96(x10)
    .option rvc
    c.addi  x10, 4
    c.lwsp  x8, 16(sp)
    .option norvc
    bne     a0, s0, .Lsi_l56
    .option rvc
    c.addi4spn x10, sp, 432
    c.addi4spn x11, sp, 560
    .option norvc
    jal     ra, fn_ring_a2a
    j       cmd_loop
.Lsi_l6p:
    sw      x1, 40(x2)
    and     x26, x8, x11
    and     x27, x9, x11
    add     x1, x26, x27
    add     x27, x27, x7
    sub     x27, x27, x26
    mul     ra, ra, t0
    mul     x27, x27, t1
    mulhu   x26, ra, gp
    mulhu   ra, x27, gp
    .option rvc
    c.srli  x8, 16
    c.srli  x9, 16
    .option norvc
    add     x27, x9, x7
    sub     x27, x27, x8
    add     x8, x8, x9
    mul     s0, s0, t0
    mul     x27, x27, t1
    mulhu   s0, s0, gp
    mulhu   s1, x27, gp
    .option rvc
    c.slli  x8, 16
    c.slli  x9, 16
    .option norvc
    or      x8, x8, x26
    or      x9, x9, x1
    .option rvc
    c.lwsp  x1, 40(sp)
    c.jr    x1
    .option norvc
do_precomp_b:
    la      a5, ro_ntt_twid + 40
    addi    x7, x2, 48
    .option rvc
    c.addi4spn x11, sp, 304
    c.mv    x10, x14
    .option norvc
.Lpre_j:
    addi    x12, x15, 0
    addi    x13, x15, 96
.Lpre_b:
    lw      x6, 4(x12)
    jal     ra, .Lpre_2
    lw      x6, 8(x12)
    .option rvc
    c.jal   .Lpre_2
    c.addi  x12, 12
    .option norvc
    bne     a2, a3, .Lpre_b
    .option rvc
    c.addi  x10, -1
    c.bnez  x10, .Lpre_j
    .option norvc
    j       cmd_loop
.Lpre_2:
    lhu     t0, 2(t2)
    mul     t0, t0, t1
    mulhu   t0, t0, gp
    sh      t0, 0(a1)
    sub     x6, x0, x6
    addi    x6, x6, 1
    lhu     t0, 6(t2)
    mul     t0, t0, t1
    mulhu   t0, t0, gp
    sh      t0, 2(a1)
    addi    x7, x7, 8
    .option rvc
    c.addi  x11, 4
    c.jr    x1
    .option norvc
do_basemul_b1g:
    .option rvc
    c.mv    x27, x14
    c.lwsp  x8, 12(sp)
    c.addi4spn x10, sp, 48
    c.addi4spn x11, sp, 304
    .option norvc
    addi    x7, x2, 560
    addi    x4, x2, 176
    .option rvc
    c.lui   x9, 16
    c.addi  x9, -1
    .option norvc
.Lbm_m:
    addi    x12, x0, 0
    .option rvc
    c.li    x13, 0
    c.mv    x14, x10
    c.mv    x15, x11
    c.mv    x26, x27
    .option norvc
.Lbm_j:
    addi    x5, x18, 0
    srli    x6, x5, 16
    and     x5, x5, x9
    lhu     ra, 0(a5)
    mul     ra, t1, ra
    add     x12, x12, x1
    lhu     ra, 0(a4)
    mul     t1, t1, ra
    mul     ra, t0, ra
    .option rvc
    c.add   x13, x6
    c.add   x12, x1
    .option norvc
    lhu     t1, 2(a4)
    mul     ra, t0, t1
    .option rvc
    c.add   x13, x1
    c.addi  x26, -1
    .option norvc
    addi    x14, x14, 128
    addi    x15, x15, 64
    bne     x26, x0, .Lbm_j
    mul     a2, a2, s0
    mulhu   a2, a2, gp
    mul     a3, a3, s0
    mulhu   a3, a3, gp
    .option rvc
    c.slli  x13, 16
    c.or    x12, x13
    .option norvc
    sw      x12, 0(x7)
    addi    x10, x10, 4
    .option rvc
    c.addi  x11, 2
    c.addi  x7, 4
    .option norvc
    bne     a0, tp, .Lbm_m
    j       cmd_loop
do_reduce_a:
    lw      x5, 44(x2)
    lw      x27, 8(x5)
    beq     x14, x0, .Lred_go
    lw      x27, 16(x5)
.Lred_go:
    addi    x10, x2, 560
    .option rvc
    c.lui   x11, 16
    c.addi  x11, -1
    .option norvc
    addi    x12, x10, 128
.Lred_lp:
    lw      x8, 0(x10)
    jal     ra, fn_swar_pl
    .option rvc
    c.sw    x8, 0(x10)
    c.addi  x10, 4
    .option norvc
    bne     a0, a2, .Lred_lp
    j       cmd_loop
do_poly_addsub:
    addi    x10, x2, 560
    .option rvc
    c.lui   x13, 16
    c.addi  x13, -1
    .option norvc
    addi    x11, x10, 128
    addi    x26, x14, 1
.Lpas_lp:
    addi    x12, x18, 0
    and     x5, x12, x13
    jal     ra, fn_store_mode
    addi    x10, x10, 2
    srli    x5, x12, 16
    jal     ra, fn_store_mode
    addi    x10, x10, 2
    bne     a0, a1, .Lpas_lp
    j       cmd_loop
do_comp_out:
    andi    x5, x14, 3
    .option rvc
    c.addi4spn x10, sp, 560
    c.li    x6, 3
    .option norvc
    addi    x11, x10, 128
    beq     t0, t1, .Lenc12_fast
    srli    x26, x14, 2
    andi    x26, x26, 1
    .option rvc
    c.lwsp  x27, 8(sp)
    c.lwsp  x6, 44(sp)
    c.addi  x6, 16
    c.add   x6, x5
    .option norvc
    lbu     a2, 4(t1)
    addi    x13, x0, 1
    sll     a3, a3, a2
    .option rvc
    c.lwsp  x6, 44(sp)
    c.addi  x13, -1
    .option norvc
    lw      x4, 4(x6)
.Lcg_init:
    .option rvc
    c.li    x8, 0
    c.li    x15, 0
    .option norvc
.Lcg_lp:
    lhu     t0, 0(a0)
    sll     t0, t0, a2
    addi    x5, x5, 1664
    mulhu   t0, t0, tp
.Lcg_pk:
    and     x5, x5, x13
    sll     t1, t0, a5
    or      x8, x8, x6
    add     x15, x15, x12
    addi    x7, x0, 32
    blt     a5, t2, .Lcg_nx
    bne     x26, x0, .Lcg_cmp
    .option rvc
    c.mv    x18, x8
    c.j     .Lcg_em
    .option norvc
.Lcg_cmp:
    .option rvc
    c.mv    x9, x18
    c.xor   x9, x8
    .option norvc
    or      x27, x27, x9
.Lcg_em:
    addi    x15, x15, -32
    sub     x6, x12, x15
    srl     s0, t0, t1
    bne     x15, x0, .Lcg_nx
    addi    x8, x0, 0
.Lcg_nx:
    addi    x10, x10, 2
    bne     a0, a1, .Lcg_lp
    sw      x27, 8(x2)
    bne     x26, x0, cmd_loop
    j       cmd_loop_tx
.Lenc12_fast:
    .option rvc
    c.lui   x15, 1
    c.addi  x15, -1
    c.li    x8, 0
    c.li    x9, 0
    .option norvc
    addi    x14, x0, 32
.Le12_lp:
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
    blt     s1, a4, .Le12_nx
    addi    x18, x8, 0
    .option rvc
    c.addi  x9, -32
    c.beqz  x9, .Le12_z
    .option norvc
    .option rvc
    c.li    x13, 24
    c.sub   x13, x9
    .option norvc
    srl     s0, a2, a3
    j       .Le12_nx
.Le12_z:
    addi    x8, x0, 0
.Le12_nx:
    addi    x10, x10, 4
    bne     a0, a1, .Le12_lp
    j       cmd_loop_tx
do_decomp_in:
    andi    x5, x14, 3
    srli    x26, x14, 2
    andi    x26, x26, 3
    .option rvc
    c.addi4spn x10, sp, 560
    c.li    x6, 3
    .option norvc
    addi    x11, x10, 128
    beq     t0, t1, .Ldec12_fast
    .option rvc
    c.li    x4, 0
    c.lwsp  x6, 44(sp)
    c.addi  x6, 16
    c.add   x6, x5
    .option norvc
    lbu     a2, 4(t1)
    addi    x13, x0, 1
    sll     a3, a3, a2
    addi    x13, x13, -1
    srli    x27, x13, 1
    addi    x27, x27, 1
.Ldg_init:
    .option rvc
    c.li    x8, 0
    c.li    x15, 0
    .option norvc
.Ldg_lp:
    bge     a5, a2, .Ldg_have
    addi    x6, x18, 0
    sll     t2, t1, a5
    or      x8, x8, x7
    and     x5, x8, x13
    sub     x7, x12, x15
    srl     s0, t1, t2
    addi    x6, x0, 32
    sub     x15, x6, x7
    j       .Ldg_app
.Ldg_have:
    and     x5, x8, x13
    srl     s0, s0, a2
    sub     x15, x15, x12
.Ldg_app:
.Ldg_dec:
    mul     t0, t0, gp
    add     x5, x5, x27
    srl     t0, t0, a2
.Ldg_st:
    beq     x26, x0, .Ldg_fst
    jal     ra, fn_store_mode
    j       .Ldg_nx
.Ldg_fst:
    sh      t0, 0(a0)
.Ldg_nx:
    addi    x10, x10, 2
    bne     a0, a1, .Ldg_lp
    andi    x5, x14, 16
    beq     x5, x0, cmd_loop
    addi    x18, x4, 0
    j       cmd_loop_tx
.Ldec12_fast:
    j       .Ld12_go
.Ld12_e2:
    and     x13, x12, x15
    .option rvc
    c.srli  x12, 12
    c.and   x12, x15
    .option norvc
    sub     x5, x13, x3
    and     x4, x4, x5
    sub     x5, x12, x3
    and     x4, x4, x5
    slli    x12, x12, 16
    .option rvc
    c.or    x13, x12
    c.sw    x13, 0(x10)
    c.addi  x10, 4
    c.jr    x1
    .option norvc
.Ld12_go:
    lui     x15, 1
    .option rvc
    c.addi  x15, -1
    c.li    x4, -1
    .option norvc
.Ld12_lp:
    addi    x8, x18, 0
    .option rvc
    c.mv    x12, x8
    c.jal   .Ld12_e2
    .option norvc
    srli    x12, x8, 24
    addi    x8, x18, 0
    slli    x5, x8, 8
    or      x12, x12, x5
    jal     ra, .Ld12_e2
    srli    x12, x8, 16
    addi    x8, x18, 0
    slli    x5, x8, 16
    or      x12, x12, x5
    jal     ra, .Ld12_e2
    srli    x12, x8, 8
    jal     ra, .Ld12_e2
    bne     a0, a1, .Ld12_lp
    andi    x5, x14, 16
    beq     x5, x0, cmd_loop
    srli    x4, x4, 31
    xori    tp, tp, 1
    addi    x18, x4, 0
    j       cmd_loop_tx
do_report_diff:
    lw      x5, 8(x2)
    .option rvc
    c.mv    x18, x5
    c.swsp  x0, 8(sp)
    .option norvc
    j       cmd_loop_tx
do_barrier:
    jal     ra, fn_barrier
    j       cmd_loop
fn_barrier:
    .option rvc
    c.lwsp  x5, 0(sp)
    c.li    x6, 1
    .option norvc
    sll     t1, t1, t0
    addi    x27, x6, 0
    .option rvc
    c.mv    x7, x30
    c.li    x6, 2
    .option norvc
    sll     t1, t1, t0
    .option rvc
    c.mv    x28, x6
    c.li    x6, 8
    .option norvc
    sll     t1, t1, t0
    .option rvc
    c.mv    x27, x6
    c.mv    x7, x30
    .option norvc
    xori    t0, t0, 4
    .option rvc
    c.swsp  x5, 0(sp)
    c.jr    x1
    .option norvc

    .balign 4
    .section .rodata
    .balign 4
ro_consts:
    .word   0x6ba8f301       /* 0 */
    .word   0x0013afb8       /* 4 */
    .word   0x0013afb8       /* 8 */
    .word   0x00000000       /* 12 */
    .word   0x97f44fac       /* 16 */
ro_dtbl:
    .byte   1, 10, 4, 12     /* 20 */
ro_jt:
    .half   (do_halt - do_halt)
    .half   (do_barrier - do_halt)
    .half   (do_timer_start - do_halt)
    .half   (do_timer_stop - do_halt)
    .half   (do_load_a - do_halt)
    .half   (do_store_a - do_halt)
    .half   (do_cbd - do_halt)
    .half   (do_split_ntt - do_halt)
    .half   (do_split_intt - do_halt)
    .half   (do_precomp_b - do_halt)
    .half   (do_basemul_b1g - do_halt)
    .half   (do_reduce_a - do_halt)
    .half   (do_poly_addsub - do_halt)
    .half   (do_comp_out - do_halt)
    .half   (do_decomp_in - do_halt)
    .half   (do_report_diff - do_halt)
    .balign 4
ro_ntt_twid:
    .word   0x84f5c5b6, 0xc666e465, 0xfcec8b58, 0x91e11612
    .word   0xd63e49fb, 0xfab1a391, 0x6da8cba2, 0xa1074e36
    .word   0x2924384b, 0xdda02ec2, 0xb254be68, 0x79cf3ed4
    .word   0xb0b7545c, 0x6e59f915, 0x9ca52e5f, 0xf79e2ee9
    .word   0x3e0eeb29, 0x1cd665aa, 0xc4049d2f, 0x22c23fd4
    .word   0xa0b88f58, 0x7e801d88, 0x6e95083b, 0x51bea292
    .word   0x1887f58b, 0xdc8c92ba, 0xd53e5dab, 0x3a369957
    .word   0x75f6ed02, 0xa169bccb, 0x2b2410ec, 0xb8b6b6df
    .word   0xbda2a4b9, 0xc77a806d
ro_intt_twid:
    .word   0xfcec8b58, 0xc666e465, 0x912fe8a0, 0x94921c26
    .word   0x00000000, 0x6681f601, 0xac4184cf, 0x044e701f
    .word   0xea3cc040, 0x3d4a0dff, 0x0ed77946, 0x30726d5b
    .word   0x314afa3c, 0x149bf401, 0x934370f8, 0xb3b7194d
    .word   0x385e2025, 0x658209b1, 0xb7a31ad7, 0xbb67bcf2
    .word   0x0289a6a5, 0xb17c3187, 0x483585bb, 0xdc518394
    .word   0xcea1560e, 0x7059d1b5, 0x3099ccc9, 0x4935720b
    .word   0x8e08c440, 0xc13fe765, 0x8992f4b3, 0xd6795921
    .word   0x9807ff63, 0x7ef63bd5, 0x82f5ed16, 0x31fc27af
