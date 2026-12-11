#include <verilated.h>
#include "Vtt_um_sigelink_2x2_canary.h"
#include <cstdio>
#include <cstdint>
#include <cmath>

int main(int argc, char** argv) {
    Verilated::commandArgs(argc, argv);
    auto* dut = new Vtt_um_sigelink_2x2_canary;

    uint8_t ui_v = 0x02;
    auto step = [&](bool ref_t = false, int vco_edges = 0) {
        dut->clk = 0; if (ref_t) dut->ref_clk = 0; dut->eval();
        for (int i = 0; i < vco_edges; i++) {
            dut->vco_div_clk = 1; dut->eval();
            dut->vco_div_clk = 0; dut->eval();
        }
        dut->clk = 1; if (ref_t) dut->ref_clk = 1; dut->eval();
    };
    auto spi = [&](bool wr, uint8_t addr, uint16_t wdata, int extra_clks = 0, bool do_step = true) -> uint16_t {
        uint32_t fr = ((wr?1u:0u)<<23) | ((addr&0x7Fu)<<16) | wdata;
        uint16_t rd = 0;
        ui_v &= ~0x02; dut->ui_in = ui_v; dut->eval();
        for (int b = 23; b >= 0; b--) {
            ui_v = (ui_v & ~0x05) | (((fr>>b)&1)<<2);
            dut->ui_in = ui_v; dut->eval();
            ui_v |= 0x01; dut->ui_in = ui_v; dut->eval();
            if (b < 16) rd = (rd<<1) | (dut->uo_out & 1);
            ui_v &= ~0x01; dut->ui_in = ui_v; dut->eval();
        }
        for (int e = 0; e < extra_clks; e++) {
            ui_v |= 0x05; dut->ui_in = ui_v; dut->eval();
            ui_v &= ~0x01; dut->ui_in = ui_v; dut->eval();
        }
        ui_v |= 0x02; dut->ui_in = ui_v; dut->eval();
        if (do_step) for (int i = 0; i < 6; i++) step(true, 0);
        return rd;
    };

    dut->ena = 1; dut->rst_n = 0; dut->ui_in = ui_v; dut->uio_in = 0;
    dut->clk = 0; dut->ref_clk = 0; dut->vco_div_clk = 0;
    dut->rx_des_data = 0; dut->rx_mon_data = 0; dut->rx_los_in = 0;
    for (int i = 0; i < 6; i++) step(true, 2);
    dut->rst_n = 1;
    for (int i = 0; i < 6; i++) step(true, 2);

    // [T1] SPI ID, CSR Readback + Overshift Guard
    uint16_t id = spi(false, 0x0F, 0);
    spi(true, 0x01, 0x3A68);
    spi(false, 0x01, 0xFFFF, 16);
    uint16_t rb = spi(false, 0x01, 0);
    bool t1 = (id == 0x22C4 && rb == 0x3A68);
    printf("[T1] Canary SPI ID + Overshift Guard: id=0x%04X rb=0x%04X -> %s\n", id, rb, t1?"PASS":"FAIL");

    // [T2] Mode 3 Lone-1 Auto-Align Across ALL 16/16 Arbitrary Bit-Phase Offsets (P1-3 Proof!)
    spi(true, 0x04, 0x0001);
    spi(true, 0x05, 0x0000);
    int m3_shifts_ok = 0;
    for (int sh = 0; sh < 16; sh++) {
        // Reset mode briefly to clear prbs_lock
        spi(true, 0x00, (0u<<13) | (5u<<10));
        for (int k = 0; k < 4; k++) step();
        spi(true, 0x00, (0u<<13) | (3u<<10) | (1u<<8)); // external RX, pat_mode=3
        uint16_t prev_tx = 0;
        for (int i = 0; i < 160; i++) {
            uint16_t cur_tx = dut->tx_ser_word;
            uint16_t shifted = (sh == 0) ? cur_tx : (uint16_t)((cur_tx << sh) | (prev_tx >> (16 - sh)));
            dut->rx_des_data = shifted;
            prev_tx = cur_tx;
            step();
        }
        if ((dut->uo_out >> 4) & 1) m3_shifts_ok++;
    }
    bool t2 = (m3_shifts_ok == 16);
    printf("[T2] Mode 3 Lone-1 Auto-Align ALL 16/16 Bit-Phase Shifts (0..15): %d/16 PASS -> %s\n",
           m3_shifts_ok, t2?"PASS":"FAIL");

    // [T3] 72-Bit CID + Exact Gray PAM-4 Ramp (16'b00_01_10_11_11_10_01_00 = 0x1BE4)
    spi(true, 0x00, (1u<<13) | (4u<<10) | (2u<<8));
    int max_ones = 0, cur_ones = 0, max_zeros = 0, cur_zeros = 0;
    for (int i = 0; i < 40; i++) {
        step();
        uint16_t w = dut->tx_ser_word;
        for (int b = 0; b < 16; b++) {
            if ((w>>b)&1) { cur_ones++; cur_zeros = 0; if (cur_ones > max_ones) max_ones = cur_ones; }
            else          { cur_zeros++; cur_ones = 0; if (cur_zeros > max_zeros) max_zeros = cur_zeros; }
        }
    }
    spi(true, 0x00, (1u<<15) | (1u<<13) | (5u<<10)); // PAM-4 ramp
    for (int i = 0; i < 4; i++) step();
    uint16_t p4_w = dut->tx_ser_word;
    bool t3 = (max_ones >= 72 && max_zeros >= 72 && p4_w == 0x1BE4);
    printf("[T3] 72-CID + Exact Gray PAM-4 Ramp: 1s=%d 0s=%d pam4=0x%04X (exp 0x1BE4) -> %s\n",
           max_ones, max_zeros, p4_w, t3?"PASS":"FAIL");

    // [T4] PRBS-31 + 1/(1+D) + Atomic ber_latch + Error-Triggered Snapshot + 16-cyc Stretcher (P1-2 & P1-4!)
    spi(true, 0x00, (1u<<14) | (1u<<13) | (2u<<10) | (3u<<8));
    for (int i = 0; i < 40; i++) step();
    spi(true, 0x02, 0x4701); spi(true, 0x02, 0x4700);
    // Arm error-triggered snapshot (csr9[5]=err_trig_snap=1, csr6[6]=snap_arm=1)!
    spi(true, 0x09, (1u<<5));
    spi(true, 0x06, 0x0040);
    for (int i = 0; i < 10; i++) step();
    bool not_premature = !((spi(false, 0x08, 0) >> 10) & 1); // snap_done must stay 0 until error arrives!
    spi(true, 0x00, (1u<<14) | (1u<<13) | (2u<<10) | (3u<<8) | 1u); // inject 1-bit error!
    int err_trigs = 0;
    for (int i = 0; i < 25; i++) { step(); if ((dut->uo_out>>1)&1) err_trigs++; }
    bool snap_caught_err = (spi(false, 0x08, 0) >> 10) & 1;
    // Atomic BER latch strobe (csr9[4]=1)
    spi(true, 0x09, (1u<<5) | (1u<<4));
    uint16_t ber = spi(false, 0x0A, 0);
    spi(true, 0x09, 0x0000);
    spi(true, 0x06, 0x0000);
    bool locked_ok = (dut->uo_out>>4)&1;
    // Dead all-zeros unlock check
    spi(true, 0x00, (0u<<13) | (2u<<10) | (3u<<8));
    dut->rx_des_data = 0;
    for (int i = 0; i < 8; i++) step();
    bool zero_drop = !((dut->uo_out>>4)&1);
    bool t4 = locked_ok && (ber >= 3) && (err_trigs >= 16) && not_premature && snap_caught_err && zero_drop;
    printf("[T4] PRBS-31 + Atomic BER + Err-Trig Snap + 16-cyc Stretch: ber=%u str=%d trig_snap=%d/%d zdrop=%d -> %s\n",
           ber, err_trigs, not_premature, snap_caught_err, zero_drop, t4?"PASS":"FAIL");

    // [T5] Full 16-Bit Even+Odd Auto-Offset SAR UNDER prec_en=1 & lb_dig=1
    spi(true, 0x00, (1u<<14) | (1u<<13) | (2u<<10));
    spi(true, 0x06, 0x8000);
    for (int i = 0; i < 130; i++) {
        double vres = 47.0 - ((double)dut->rx_os_dac_cfg - 32.0) * 3.92;
        dut->rx_des_data = (vres > 0.0) ? 0xFFFF : 0x0000;
        step();
    }
    double res_mv = 47.0 - ((double)dut->rx_os_dac_cfg - 32.0) * 3.92;
    bool t5 = (((dut->uo_out>>5)&1) && std::fabs(res_mv) < 4.0);
    printf("[T5] 16b Full-Word SAR w/ prec_en+lb_dig: Vos=+47mV -> dac=%u (res=%+.2fmV) -> %s\n",
           dut->rx_os_dac_cfg, res_mv, t5?"PASS":"FAIL");
    spi(true, 0x06, 0x0000);

    // [T6] 19-Bit Raw-1s EOM (CH0 Noise CDF w/o XOR!) + Bit/Word-Gated Lone-1 EOM (P0-2 Proof!)
    // Part A: Raw 1s-count mode (csr9[15]=1) on noisy random rx_des_data (0x5555/0xAAAA) while rx_mon_data=0xFFFF!
    // Dwell=3 (16384 words * 16 bits = 262,144 ones! Proves 19-bit counter NEVER saturates at 65,535!)
    spi(true, 0x00, (0u<<13) | (0u<<8)); // CH0 external RX
    spi(true, 0x09, (1u<<15)); // eom_raw_ones=1, eom_gate_en=0
    spi(true, 0x03, (0u<<15));
    spi(true, 0x03, (1u<<15) | (3u<<13) | (32u<<6) | 32u); // dwell=3 -> 16384 words = 262,144 bits!
    for (int i = 0; i < 16420; i++) {
        dut->rx_des_data = (i & 1) ? 0x5555 : 0xAAAA; // 50% random noise on main slicer!
        dut->rx_mon_data = 0xFFFF;                    // 100% ones on monitor slicer!
        step();
    }
    uint32_t raw_lo = spi(false, 0x0C, 0);
    uint32_t raw_hi = spi(false, 0x09, 0) & 0x7u;
    uint32_t raw_tot = (raw_hi << 16) | raw_lo;
    // Part B: Word+Bit-Gated EOM (csr9[15]=1, csr9[14]=1, word=0, bit=0 -> isolates ONLY bit 0 of word 0 in 72-CID!)
    spi(true, 0x00, (0u<<13) | (4u<<10));
    spi(true, 0x09, (1u<<15) | (1u<<14) | (0u<<10) | (0u<<6)); // raw_ones=1, gate_en=1, word=0, bit=0
    spi(true, 0x03, (0u<<15));
    spi(true, 0x03, (1u<<15) | (0u<<13) | (32u<<6) | 32u); // dwell=0 -> 16 gated samples!
    for (int i = 0; i < 400; i++) {
        dut->rx_mon_data = 0x0001; // ONLY bit 0 is '1' (bits 15:1 are '0')!
        step();
    }
    uint16_t gated_bit0 = spi(false, 0x0C, 0);
    // Now gate bit 1 (must read 0 out of 16!)
    spi(true, 0x09, (1u<<15) | (1u<<14) | (0u<<10) | (1u<<6)); // bit=1
    spi(true, 0x03, (0u<<15));
    spi(true, 0x03, (1u<<15) | (0u<<13) | (32u<<6) | 32u);
    for (int i = 0; i < 400; i++) { dut->rx_mon_data = 0x0001; step(); }
    uint16_t gated_bit1 = spi(false, 0x0C, 0);
    bool t6 = (raw_tot == 262144u) && (gated_bit0 == 16) && (gated_bit1 == 0);
    printf("[T6] 19-Bit Raw-1s & Bit/Word-Gated EOM: raw_262k=%u (exp 262144) bit0=%u (exp 16) bit1=%u (exp 0) -> %s\n",
           raw_tot, gated_bit0, gated_bit1, t6?"PASS":"FAIL");
    spi(true, 0x09, 0x0000);

    // [T7] 2-Phase Freeze-Read VCO Freq Cnt + PDN Aggressor
    spi(true, 0x02, 0x479E);
    spi(true, 0x06, 0x4000);
    int agg_hi = 0;
    for (int i = 0; i < 560; i++) { step(true, 2); if (dut->pdn_agg_drv == 15) agg_hi++; }
    uint16_t fcnt = spi(false, 0x0D, 0);
    bool t7 = (fcnt >= 1018 && fcnt <= 1030 && agg_hi > 200);
    printf("[T7] 2-Phase Freeze-Read VCO Freq Cnt & Aggressor: fcnt=%u (exp 1024) agg=%d -> %s\n",
           fcnt, agg_hi, t7?"PASS":"FAIL");

    // [T8] TT ena==0 + Clockless Kill + Manual 32b Snapshot
    bool boot_safe = (dut->blk_en_mask == 0);
    uint16_t alive = spi(false, 0x7F, 0);
    spi(true, 0x07, 0x007F);
    bool en_ok = (dut->blk_en_mask == 0x7F) && (dut->uio_oe == 0xFF);
    ui_v |= 0x80; dut->ui_in = ui_v; dut->eval();
    bool clockless_kill = (dut->blk_en_mask == 0);
    ui_v &= ~0x80; dut->ui_in = ui_v; dut->eval();
    dut->ena = 0; dut->eval();
    bool ena0_safe = (dut->blk_en_mask == 0) && (dut->uio_oe == 0);
    spi(true, 0x01, 0xDEAD, 0, false);
    dut->ena = 1; dut->eval();
    bool ena0_spi_blocked = (spi(false, 0x01, 0) == 0x3A68);
    spi(true, 0x00, 0x0000);
    dut->rx_des_data = 0xCAFE; dut->rx_mon_data = 0xBEEF;
    spi(true, 0x06, 0x0040);
    for (int i = 0; i < 6; i++) step();
    uint16_t sm0 = spi(false, 0x10, 0), sn0 = spi(false, 0x14, 0);
    bool t8 = boot_safe && (alive == 0xA55A) && en_ok && clockless_kill && ena0_safe && ena0_spi_blocked && (sm0 == 0xCAFE) && (sn0 == 0xBEEF);
    printf("[T8] TT ena==0 + Clockless Kill + 32b Snapshot: safe=%d alive=0x%04X ckill=%d ena0=%d/%d snap=0x%04X/0x%04X -> %s\n",
           boot_safe, alive, clockless_kill, ena0_safe, ena0_spi_blocked, sm0, sn0, t8?"PASS":"FAIL");

    bool all_ok = t1 && t2 && t3 && t4 && t5 && t6 && t7 && t8;
    printf("\n=== CANARY REV 3 (REVIEWER-4 HARDENED) VERIFICATION: %s (8/8 SUITES) ===\n", all_ok?"ALL PASS":"FAIL");
    delete dut;
    return all_ok ? 0 : 1;
}
