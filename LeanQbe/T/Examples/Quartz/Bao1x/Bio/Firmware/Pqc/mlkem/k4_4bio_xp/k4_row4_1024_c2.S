/* XP-1 Family A: Upgraded Row-Parallel Zero-Reload 4-Bio ML-KEM-1024 — Core 2 (FIFO x18) */
.section .text
    .option norvc
.globl _start

_start:
    lui     x2, 1
    addi    x2, x2, -1072
    .option rvc
    c.swsp  x0, 0(sp)
    c.swsp  x0, 8(sp)
    .option norvc
    la      t0, ro_consts
    lw      x6, 0(x5)
    sw      x6, 12(x2)
    la      t0, ro_bt
    .option rvc
    c.swsp  x5, 44(sp)
    c.lui   x3, 1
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
fn_basemul_core:
    lhu     t0, 2(a1)
    mul     t2, t0, t2
    mulhu   t2, t2, gp
    mul     t1, a4, t0
    mul     t0, a0, t2
    lhu     t2, 0(a1)
    mul     a5, a4, t2
    add     x5, x5, x15
    mul     a5, a0, t2
    add     x6, x6, x15
    mul     t0, t0, s1
    mulhu   t0, t0, gp
    mul     t1, t1, s1
    mulhu   t1, t1, gp
    slli    x6, x6, 16
    or      x5, x5, x6
    beq     x8, x0, .Lbmp_ovw
    lw      x6, 0(x12)
    add     x5, x5, x6
.Lbmp_ovw:
    sw      x5, 0(x12)
    addi    x11, x11, 4
    .option rvc
    c.addi  x12, 4
    c.jr    x1
    .option norvc
fn_basemul_pair:
    andi    x5, x13, 1
    bne     x5, x0, .Lbmp_odd
    lhu     t2, 0(tp)
    mul     t2, t2, s1
    addi    x4, x4, 2
    .option rvc
    c.swsp  x7, 24(sp)
    c.j     .Lbmp_do
    .option norvc
.Lbmp_odd:
    lw      x7, 24(x2)
    sub     x7, x0, x7
    addi    x7, x7, 1
.Lbmp_do:
    .option rvc
    c.addi  x13, -1
    c.swsp  x1, 40(sp)
    c.jal   fn_basemul_core
    c.li    x14, -1
    c.lwsp  x1, 40(sp)
    c.jr    x1
    .option norvc
fn_fifo_to_mem:
    addi    x11, x10, 512
.Lftm_lp:
    addi    x5, x18, 0
    sw      x5, 0(x10)
    addi    x10, x10, 4
    bne     a0, a1, .Lftm_lp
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
do_load:
    .option rvc
    c.addi4spn x10, sp, 48
    c.beqz  x14, .Lld_go
    .option norvc
    addi    x10, x2, 560
.Lld_go:
    .option rvc
    c.jal   fn_fifo_to_mem
    c.j     cmd_loop
    .option norvc
do_store_a:
    addi    x10, x2, 48
    addi    x11, x10, 512
.Lsta_lp:
    lw      x5, 0(x10)
    .option rvc
    c.mv    x18, x5
    c.addi  x10, 4
    .option norvc
    bne     a0, a1, .Lsta_lp
    j       cmd_loop_tx
do_cbd:
    addi    x10, x2, 48
    addi    x11, x10, 512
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
    add     x12, x12, x13
    bne     x26, x0, .Lcbd2_add_lp
    addi    x14, x0, 4
.Lcbd2_st4:
    andi    x5, x12, 15
    srli    x12, x12, 4
    andi    x6, x12, 15
    .option rvc
    c.slli  x6, 16
    c.srli  x12, 4
    .option norvc
    or      x5, x5, x6
    sw      x5, 0(x10)
    addi    x14, x14, -1
    .option rvc
    c.addi  x10, 4
    c.bnez  x14, .Lcbd2_st4
    .option norvc
    bne     a0, a1, .Lcbd2_lp
    j       cmd_loop
.Lcbd2_add_lp:
    addi    x14, x0, 8
.Lcbd2_c:
    andi    x5, x12, 15
    add     x5, x5, x7
    sub     x6, x5, x3
    srai    x9, x6, 31
    and     x9, x9, x3
    add     x5, x6, x9
    jal     ra, fn_store_mode
    .option rvc
    c.srli  x12, 4
    c.addi  x10, 2
    c.addi  x14, -1
    c.bnez  x14, .Lcbd2_c
    .option norvc
    bne     a0, a1, .Lcbd2_lp
    j       cmd_loop
do_ntt:
    lw      x4, 44(x2)
    .option rvc
    c.lwsp  x9, 12(sp)
    c.lui   x26, 16
    c.addi  x26, -1
    c.bnez  x14, .Lntt_l0_cbd
    .option norvc
    addi    x10, x2, 48
    addi    x6, x10, 256
    lhu     x27, 2(tp)
    mul     x27, x27, s1
    lui     x8, 0x5b076
    addi    x8, x8, -1273
.Lntt_l0_gen:
    .option rvc
    c.lw    x12, 0(x10)
    c.add   x12, x8
    .option norvc
    lw      x13, 256(x10)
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
    .option rvc
    c.add   x12, x14
    c.sw    x12, 0(x10)
    .option norvc
    sw      x13, 256(x10)
    addi    x10, x10, 4
    bne     a0, t1, .Lntt_l0_gen
    j       .Lntt_r4_init
.Lntt_l0_cbd:
    addi    x10, x2, 48
    addi    x6, x10, 256
    la      a1, ro_consts
    .option rvc
    c.lw    x14, 28(x11)
    c.lw    x15, 32(x11)
    .option norvc
    addi    x8, x0, 1600
.Lntt_l0_lp:
    lw      x12, 0(x10)
    lw      x13, 256(x10)
    mul     t0, a3, s0
    sub     x7, x14, x5
    add     x5, x15, x5
    add     x13, x12, x5
    .option rvc
    c.add   x12, x7
    c.sw    x12, 0(x10)
    .option norvc
    sw      x13, 256(x10)
    addi    x10, x10, 4
    bne     a0, t1, .Lntt_l0_lp
.Lntt_r4_init:
    addi    x5, x0, 64
    sw      x5, 16(x2)
    .option rvc
    c.li    x5, 4
    c.swsp  x5, 36(sp)
    .option norvc
    addi    x5, x2, 560
    sw      x5, 32(x2)
.Lntt_r4_pass:
    .option rvc
    c.lwsp  x6, 44(sp)
    c.lwsp  x5, 36(sp)
    .option norvc
    add     x7, x6, x5
    .option rvc
    c.swsp  x7, 24(sp)
    c.slli  x5, 1
    .option norvc
    add     x7, x6, x5
    .option rvc
    c.swsp  x7, 28(sp)
    c.addi4spn x10, sp, 48
    .option norvc
.Lntt_r4_blk:
    .option rvc
    c.lwsp  x6, 12(sp)
    c.lwsp  x5, 24(sp)
    .option norvc
    lhu     s0, 0(t0)
    .option rvc
    c.addi  x5, 2
    c.swsp  x5, 24(sp)
    .option norvc
    mul     s0, s0, t1
    lw      x5, 28(x2)
    lhu     s1, 0(t0)
    lhu     x27, 2(t0)
    .option rvc
    c.addi  x5, 4
    c.swsp  x5, 28(sp)
    .option norvc
    mul     s1, s1, t1
    mul     x27, x27, t1
    lw      x5, 16(x2)
    add     x11, x10, x5
    add     x12, x11, x5
    add     x13, x12, x5
    addi    x4, x11, 0
.Lntt_r4_j:
    lw      x5, 0(x10)
    lw      x6, 0(x11)
    lw      x7, 0(x12)
    lw      x1, 0(x13)
    srli    x14, x7, 16
    and     x15, x7, x26
    mul     a4, a4, s0
    mul     a5, a5, s0
    mulhu   a4, a4, gp
    mulhu   a5, a5, gp
    .option rvc
    c.slli  x14, 16
    c.or    x14, x15
    .option norvc
    sub     x7, x5, x14
    add     x5, x5, x14
    srli    x14, x1, 16
    and     x15, x1, x26
    mul     a4, a4, s0
    mul     a5, a5, s0
    mulhu   a4, a4, gp
    mulhu   a5, a5, gp
    .option rvc
    c.slli  x14, 16
    c.or    x14, x15
    .option norvc
    sub     x1, x6, x14
    add     x6, x6, x14
    srli    x14, x6, 16
    and     x15, x6, x26
    mul     a4, a4, s1
    mul     a5, a5, s1
    mulhu   a4, a4, gp
    mulhu   a5, a5, gp
    .option rvc
    c.slli  x14, 16
    c.or    x14, x15
    .option norvc
    sub     x6, x5, x14
    add     x5, x5, x14
    srli    x14, x1, 16
    and     x15, x1, x26
    mul     a4, a4, x27
    mul     a5, a5, x27
    mulhu   a4, a4, gp
    mulhu   a5, a5, gp
    .option rvc
    c.slli  x14, 16
    c.or    x14, x15
    .option norvc
    sub     x1, x7, x14
    add     x7, x7, x14
    sw      x5, 0(x10)
    sw      x6, 0(x11)
    sw      x7, 0(x12)
    sw      x1, 0(x13)
    .option rvc
    c.addi  x10, 4
    c.addi  x11, 4
    c.addi  x12, 4
    c.addi  x13, 4
    .option norvc
    bne     a0, tp, .Lntt_r4_j
    .option rvc
    c.mv    x10, x13
    c.lwsp  x5, 32(sp)
    .option norvc
    bne     a0, t0, .Lntt_r4_blk
    .option rvc
    c.lwsp  x5, 36(sp)
    c.slli  x5, 2
    c.swsp  x5, 36(sp)
    c.lwsp  x5, 16(sp)
    .option norvc
    srli    x5, x5, 2
    .option rvc
    c.swsp  x5, 16(sp)
    c.li    x12, 4
    .option norvc
    bge     t0, a2, .Lntt_r4_pass
    j       cmd_loop
do_intt:
    .option rvc
    c.lui   x26, 16
    c.addi  x26, -1
    c.li    x5, 4
    c.swsp  x5, 16(sp)
    .option norvc
    addi    x5, x0, 64
    sw      x5, 36(x2)
    slli    x27, x3, 16
    or      x27, x27, x3
.Lintt_r4_pass:
    .option rvc
    c.lwsp  x6, 44(sp)
    c.lwsp  x5, 36(sp)
    .option norvc
    slli    x7, x5, 1
    add     x7, x6, x7
    .option rvc
    c.addi  x7, -2
    c.swsp  x7, 24(sp)
    .option norvc
    slli    x7, x5, 2
    .option rvc
    c.add   x7, x6
    c.addi  x7, -4
    c.swsp  x7, 28(sp)
    c.addi4spn x10, sp, 48
    .option norvc
.Lintt_r4_blk:
    .option rvc
    c.lwsp  x6, 12(sp)
    c.lwsp  x5, 24(sp)
    .option norvc
    lhu     s0, 0(t0)
    .option rvc
    c.addi  x5, -2
    c.swsp  x5, 24(sp)
    .option norvc
    mul     s0, s0, t1
    .option rvc
    c.swsp  x8, 40(sp)
    c.lwsp  x5, 28(sp)
    .option norvc
    lhu     s0, 2(t0)
    lhu     s1, 0(t0)
    .option rvc
    c.addi  x5, -4
    c.swsp  x5, 28(sp)
    .option norvc
    mul     s0, s0, t1
    mul     s1, s1, t1
    .option rvc
    c.swsp  x8, 32(sp)
    c.lwsp  x5, 16(sp)
    .option norvc
    add     x11, x10, x5
    add     x12, x11, x5
    add     x13, x12, x5
    addi    x4, x11, 0
.Lintt_r4_j:
    lw      x5, 0(x10)
    lw      x6, 0(x11)
    lw      x7, 0(x12)
    lw      x1, 0(x13)
    lw      x8, 32(x2)
    add     x14, x6, x27
    sub     x14, x14, x5
    add     x5, x5, x6
    srli    x15, x14, 16
    and     x14, x14, x26
    mul     a5, a5, s0
    mul     a4, a4, s0
    mulhu   a5, a5, gp
    mulhu   a4, a4, gp
    slli    x15, x15, 16
    or      x6, x15, x14
    add     x14, x1, x27
    sub     x14, x14, x7
    add     x7, x7, x1
    srli    x15, x14, 16
    and     x14, x14, x26
    mul     a5, a5, s1
    mul     a4, a4, s1
    mulhu   a5, a5, gp
    mulhu   a4, a4, gp
    slli    x15, x15, 16
    or      x1, x15, x14
    .option rvc
    c.slli  x27, 1
    c.lwsp  x8, 40(sp)
    .option norvc
    add     x14, x7, x27
    sub     x14, x14, x5
    add     x5, x5, x7
    srli    x15, x14, 16
    and     x14, x14, x26
    mul     a5, a5, s0
    mul     a4, a4, s0
    mulhu   a5, a5, gp
    mulhu   a4, a4, gp
    slli    x15, x15, 16
    or      x7, x15, x14
    add     x14, x1, x27
    sub     x14, x14, x6
    add     x6, x6, x1
    srli    x15, x14, 16
    and     x14, x14, x26
    mul     a5, a5, s0
    mul     a4, a4, s0
    mulhu   a5, a5, gp
    mulhu   a4, a4, gp
    slli    x15, x15, 16
    or      x1, x15, x14
    srli    x27, x27, 1
    sw      x5, 0(x10)
    sw      x6, 0(x11)
    sw      x7, 0(x12)
    sw      x1, 0(x13)
    .option rvc
    c.addi  x10, 4
    c.addi  x11, 4
    c.addi  x12, 4
    c.addi  x13, 4
    .option norvc
    bne     a0, tp, .Lintt_r4_j
    addi    x10, x13, 0
    addi    x5, x2, 560
    bne     a0, t0, .Lintt_r4_blk
    slli    x27, x27, 2
    .option rvc
    c.lwsp  x5, 16(sp)
    c.li    x12, 16
    .option norvc
    bne     t0, a2, .Lintt_nomid
    addi    x10, x2, 48
    addi    x12, x10, 512
    la      a1, ro_consts
    .option rvc
    c.lw    x11, 8(x11)
    c.li    x6, 0
    .option norvc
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
    slli    x27, x3, 16
    or      x27, x27, x3
    slli    x27, x27, 2
.Lintt_nomid:
    lw      x5, 36(x2)
    srli    x5, x5, 2
    .option rvc
    c.swsp  x5, 36(sp)
    c.lwsp  x5, 16(sp)
    c.slli  x5, 2
    c.swsp  x5, 16(sp)
    .option norvc
    addi    x12, x0, 64
    ble     t0, a2, .Lintt_r4_pass
    addi    x5, x2, 48
    addi    x6, x5, 256
    la      a2, ro_consts
    .option rvc
    c.lw    x8, 12(x12)
    c.lw    x9, 24(x12)
    .option norvc
    slli    x7, x3, 4
.Lintt_p2:
    lw      x10, 0(x5)
    lw      x11, 256(x5)
    and     x12, x10, x26
    and     x13, x11, x26
    jal     ra, .Lintt_l6_1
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
    bne     t0, t1, .Lintt_p2
    j       cmd_loop
    nop
.Lintt_l6_1:
    add     x14, x12, x13
    add     x15, x13, x7
    sub     x15, x15, x12
    mul     a4, a4, s0
    mul     a5, a5, s1
    mulhu   a2, a4, gp
    mulhu   a3, a5, gp
    jalr    x0, x1, 0
fn_proc_cand:
    beq     x13, x0, .Lpc_ret
    and     x10, x10, x27
    bgeu    a0, gp, .Lpc_ret
    bltz    a4, .Lpc_save
    j       fn_basemul_pair
.Lpc_save:
    addi    x14, x10, 0
.Lpc_ret:
    jalr    x0, x1, 0
do_samplentt_mac:
    andi    x8, x14, 1
    andi    x5, x14, 2
    beq     x5, x0, .Lsm_go
    addi    x10, x2, 560
    jal     ra, fn_fifo_to_mem
.Lsm_go:
    .option rvc
    c.mv    x5, x18
    c.swsp  x5, 16(sp)
    c.lui   x27, 1
    c.addi  x27, -1
    c.addi4spn x11, sp, 560
    c.lwsp  x4, 44(sp)
    .option norvc
    addi    x4, x4, 128
    addi    x12, x2, 48
    .option rvc
    c.li    x14, -1
    c.lwsp  x9, 12(sp)
    .option norvc
    addi    x13, x0, 128
.Lsm_lp:
    lw      x5, 16(x2)
    beq     x5, x0, cmd_loop
    addi    x5, x5, -3
    .option rvc
    c.swsp  x5, 16(sp)
    c.mv    x26, x18
    c.mv    x10, x26
    c.jal   fn_proc_cand
    .option norvc
    srli    x10, x26, 12
    jal     ra, fn_proc_cand
    srli    x10, x26, 24
    addi    x26, x18, 0
    slli    x5, x26, 8
    or      x10, x10, x5
    jal     ra, fn_proc_cand
    srli    x10, x26, 4
    jal     ra, fn_proc_cand
    srli    x10, x26, 16
    jal     ra, fn_proc_cand
    srli    x10, x26, 28
    addi    x26, x18, 0
    slli    x5, x26, 4
    or      x10, x10, x5
    jal     ra, fn_proc_cand
    srli    x26, x26, 8
    .option rvc
    c.mv    x10, x26
    c.jal   fn_proc_cand
    .option norvc
    srli    x10, x26, 12
    .option rvc
    c.jal   fn_proc_cand
    c.j     .Lsm_lp
    .option norvc
do_basemul_mac:
    andi    x8, x14, 1
    andi    x5, x14, 2
    beq     x5, x0, .Lbm_go
    addi    x10, x2, 560
    jal     ra, fn_fifo_to_mem
.Lbm_go:
    .option rvc
    c.addi4spn x11, sp, 560
    c.lwsp  x4, 44(sp)
    .option norvc
    addi    x4, x4, 128
    .option rvc
    c.addi4spn x12, sp, 48
    c.lwsp  x9, 12(sp)
    c.lui   x26, 16
    c.addi  x26, -1
    .option norvc
    addi    x13, x0, 64
.Lbm_lp:
    lhu     x27, 0(tp)
    addi    x4, x4, 2
    mul     x27, x27, s1
    addi    x10, x18, 0
    and     x14, x10, x26
    .option rvc
    c.srli  x10, 16
    c.mv    x7, x27
    .option norvc
    jal     ra, fn_basemul_core
    sub     x7, x0, x27
    .option rvc
    c.addi  x7, 1
    c.mv    x10, x18
    .option norvc
    and     x14, x10, x26
    srli    x10, x10, 16
    jal     ra, fn_basemul_core
    .option rvc
    c.addi  x13, -1
    c.bnez  x13, .Lbm_lp
    .option norvc
    j       cmd_loop
do_reduce_a:
    la      t0, ro_consts
    lw      x27, 8(x5)
    beq     x14, x0, .Lred_go
    lw      x27, 16(x5)
.Lred_go:
    addi    x10, x2, 48
    .option rvc
    c.lui   x11, 16
    c.addi  x11, -1
    .option norvc
    addi    x12, x10, 512
.Lred_lp:
    lw      x8, 0(x10)
    and     x9, x8, x11
    srli    x8, x8, 16
    mul     s1, s1, x27
    mul     s0, s0, x27
    mulhu   s1, s1, gp
    mulhu   s0, s0, gp
    .option rvc
    c.slli  x8, 16
    c.or    x8, x9
    c.sw    x8, 0(x10)
    c.addi  x10, 4
    .option norvc
    bne     a0, a2, .Lred_lp
    j       cmd_loop
do_poly_addsub:
    .option rvc
    c.addi4spn x10, sp, 48
    c.li    x7, 2
    .option norvc
    addi    x11, x10, 512
    beq     a4, t2, .Lpas_raw
    addi    x26, x14, 1
    .option rvc
    c.lui   x13, 16
    c.addi  x13, -1
    .option norvc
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
.Lpas_raw:
    addi    x5, x18, 0
    lw      x6, 0(x10)
    add     x6, x6, x5
    sw      x6, 0(x10)
    addi    x10, x10, 4
    bne     a0, a1, .Lpas_raw
    j       cmd_loop
    nop
    nop
do_comp_out:
    andi    x5, x14, 3
    .option rvc
    c.addi4spn x10, sp, 48
    c.li    x6, 3
    .option norvc
    addi    x11, x10, 512
    beq     t0, t1, .Lenc12_fast
    srli    x26, x14, 2
    andi    x26, x26, 1
    lw      x27, 8(x2)
    la      t1, ro_dtbl
    .option rvc
    c.add   x6, x5
    c.li    x13, 1
    .option norvc
    lbu     a2, 0(t1)
    sll     a3, a3, a2
    addi    x13, x13, -1
    la      t1, ro_consts
    lw      x4, 4(x6)
    .option rvc
    c.li    x8, 0
    c.li    x15, 0
    .option norvc
.Lcg_lp:
    lhu     t0, 0(a0)
    sll     t0, t0, a2
    addi    x5, x5, 1664
    mulhu   t0, t0, tp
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
    c.addi4spn x10, sp, 48
    c.li    x6, 3
    .option norvc
    bne     x26, t1, .Ldi_dst
    .option rvc
    c.addi4spn x10, sp, 560
    c.li    x26, 0
    .option norvc
.Ldi_dst:
    addi    x11, x10, 512
    addi    x6, x0, 3
    beq     t0, t1, .Ldec12_fast
    la      t1, ro_dtbl
    .option rvc
    c.add   x6, x5
    c.li    x13, 1
    .option norvc
    lbu     a2, 0(t1)
    sll     a3, a3, a2
    addi    x13, x13, -1
    srli    x27, x13, 1
    addi    x27, x27, 1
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
    j       .Ldg_dec
.Ldg_have:
    and     x5, x8, x13
    srl     s0, s0, a2
    sub     x15, x15, x12
.Ldg_dec:
    mul     t0, t0, gp
    add     x5, x5, x27
    srl     t0, t0, a2
    beq     x26, x0, .Ldg_fst
    jal     ra, fn_store_mode
    j       .Ldg_nx
.Ldg_fst:
    sh      t0, 0(a0)
.Ldg_nx:
    addi    x10, x10, 2
    bne     a0, a1, .Ldg_lp
    j       cmd_loop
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
    sw      x5, 0(x2)
    j       cmd_loop

    .balign 4
    .section .rodata
    .balign 4
ro_consts:
    .word   0x6ba8f301       /* 0 */
    .word   0x0013afb8       /* 4 */
    .word   0x0013afb8       /* 8 */
    .word   0x912fe8a0       /* 12 */
    .word   0x97f44fac       /* 16 */
ro_dtbl:
    .byte   1, 11, 5, 12     /* 20: accessed via la ro_dtbl, 0 BUG2! */
    .word   0x94921c26       /* 24 */
    .word   0x67856785       /* 28: L0 c_a */
    .word   0x4e854e85       /* 32: L0 c_b */
ro_jt:
    .half   (do_halt - do_halt)
    .half   (do_barrier - do_halt)
    .half   (do_timer_start - do_halt)
    .half   (do_timer_stop - do_halt)
    .half   (do_load - do_halt)
    .half   (do_store_a - do_halt)
    .half   (do_cbd - do_halt)
    .half   (do_ntt - do_halt)
    .half   (do_intt - do_halt)
    .half   (do_samplentt_mac - do_halt)
    .half   (do_basemul_mac - do_halt)
    .half   (do_reduce_a - do_halt)
    .half   (do_poly_addsub - do_halt)
    .half   (do_comp_out - do_halt)
    .half   (do_decomp_in - do_halt)
    .half   (do_report_diff - do_halt)
    .balign 4
ro_bt:
    .half   1976, 950, 1381, 856, 720, 3163, 18, 1161
    .half   1242, 213, 1862, 255, 2299, 145, 2471, 1252
    .half   2321, 1564, 2638, 372, 64, 799, 1999, 769
    .half   1442, 3126, 1867, 2242, 1388, 2972, 2365, 1073
    .half   1805, 1572, 2958, 1038, 1682, 1961, 1873, 2629
    .half   2735, 1635, 2149, 457, 1940, 1957, 1713, 2296
    .half   1640, 2581, 41, 980, 1851, 1210, 1794, 2527
    .half   613, 1255, 265, 2112, 1652, 26, 1040, 500
    .half   302, 2834, 174, 1236, 2253, 507, 306, 3092
    .half   1140, 292, 1693, 1006, 2464, 2465, 2059, 1310
    .half   2838, 3285, 1569, 2995, 1088, 267, 693, 3086
    .half   1211, 3207, 1778, 1495, 293, 589, 257, 1596
    .half   724, 92, 351, 1001, 1962, 47, 1880, 1416
    .half   3218, 1163, 3243, 1111, 3019, 3308, 2489, 2413
    .half   1248, 600, 697, 15, 1506, 596, 537, 3011
    .half   434, 1361, 1176, 2614, 1452, 442, 1035, 1842
