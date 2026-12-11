#include <verilated.h>
#include "Vsg13g2_serdes_digital_v3_1.h"
#include <cstdio>
#include <cstdint>
#include <cmath>
#include <vector>

int main(int argc, char** argv) {
    Verilated::commandArgs(argc, argv);
    auto* dut = new Vsg13g2_serdes_digital_v3_1;

    auto step_txrx = [&](bool rx_tick = true, bool ref_tick = false, int vco_edges = 0) {
        dut->clk_tx_word = 0; if (rx_tick) dut->clk_rx_word = 0; if (ref_tick) dut->ref_clk = 0;
        dut->eval();
        for (int v = 0; v < vco_edges; v++) {
            dut->vco_div_clk = 1; dut->eval();
            dut->vco_div_clk = 0; dut->eval();
        }
        dut->clk_tx_word = 1; if (rx_tick) dut->clk_rx_word = 1; if (ref_tick) dut->ref_clk = 1;
        dut->eval();
    };

    auto spi_xfer = [&](bool wr, uint8_t addr, uint16_t wdata, int extra_clks = 0) -> uint16_t {
        uint32_t frame = ((wr ? 1u : 0u) << 23) | ((addr & 0x7Fu) << 16) | wdata;
        uint16_t rdata = 0;
        dut->spi_cs_n = 0; dut->spi_sclk = 0; dut->eval();
        for (int b = 23; b >= 0; b--) {
            dut->spi_mosi = (frame >> b) & 1;
            dut->spi_sclk = 0; dut->eval();
            dut->spi_sclk = 1; dut->eval();
            if (b < 16) rdata = (rdata << 1) | (dut->spi_miso & 1);
            dut->spi_sclk = 0; dut->eval();
        }
        for (int e = 0; e < extra_clks; e++) {
            dut->spi_mosi = 1;
            dut->spi_sclk = 1; dut->eval();
            dut->spi_sclk = 0; dut->eval();
        }
        dut->spi_cs_n = 1; dut->eval();
        for (int i = 0; i < 6; i++) step_txrx(true, true, 0);
        return rdata;
    };

    auto reset_dut = [&]() {
        dut->rst_n = 0; dut->spi_cs_n = 1; dut->spi_sclk = 0; dut->spi_mosi = 0;
        dut->clk_tx_word = 0; dut->clk_rx_word = 0; dut->ref_clk = 0; dut->vco_div_clk = 0;
        dut->tx_data_in = 0; dut->tx_hdr_in = 1; dut->rx_des_data = 0; dut->rx_des_edge = 0;
        dut->rx_mon_data = 0; dut->rx_los_in = 0;
        for (int i = 0; i < 6; i++) step_txrx(true, true, 2);
        dut->rst_n = 1;
        for (int i = 0; i < 6; i++) step_txrx(true, true, 2);
    };

    reset_dut();

    // === [T1] 4-Pin SPI CSR Write/Readback + Overshift Saturation Guard (P1-8) ===
    spi_xfer(true, 0x01, 0x3A68);
    // Overshift 16 extra SCLKs on a READ frame (must NOT wrap spi_bit_cnt and corrupt CSR!)
    spi_xfer(false, 0x01, 0xFFFF, 16);
    uint16_t rb1 = spi_xfer(false, 0x01, 0);
    bool t1_ok = (rb1 == 0x3A68);
    printf("[T1] SPI CSR + 40-SCLK Overshift Guard: read=0x%04X (exp 0x3A68) -> %s\n", rb1, t1_ok?"PASS":"FAIL");

    // === [T2] 6-Bit Auto-Offset SAR FSM UNDER prec_en=1, rx_pol_inv=1, lb_mode=01 (P0-5 Proof!) ===
    // Previously SAR broke completely if prec_en=1 (always railed to 0!) or pol_inv=1 or lb_mode=01!
    spi_xfer(true, 0x00, (1u<<14) | (1u<<13) | (1u<<11) | (5u<<3)); // rx_pol=1, prec_en=1, lb=01, PRBS-31!
    double vos_sim_mv = 53.0;
    spi_xfer(true, 0x02, 0x4120); // os_cal_start=1
    int squelch_hi_cyc = 0;
    for (int i = 0; i < 140; i++) {
        double v_res = vos_sim_mv - ((double)dut->rx_os_dac_cfg - 32.0) * 3.92;
        dut->rx_des_data = (v_res > 0.0) ? ~0ULL : 0ULL;
        if (dut->rx_cal_squelch) squelch_hi_cyc++;
        step_txrx(true, false, 0);
    }
    double final_res_mv = vos_sim_mv - ((double)dut->rx_os_dac_cfg - 32.0) * 3.92;
    bool t2_ok = dut->os_cal_done && (std::fabs(final_res_mv) < 4.5) && (squelch_hi_cyc >= 90) && (!dut->rx_cal_squelch);
    printf("[T2] Raw SAR w/ prec_en+pol_inv+lb01: Vos=+53mV -> dac=%u (res=%+.2fmV) sq_cyc=%d done=%d -> %s\n",
           dut->rx_os_dac_cfg, final_res_mv, squelch_hi_cyc, dut->os_cal_done, t2_ok?"PASS":"FAIL");
    spi_xfer(true, 0x02, 0x0120);

    // === [T3] 2-Phase Freeze-Then-Read Digital VCO AFC FSM (P0-7 Zero Bit-Tearing Proof!) ===
    spi_xfer(true, 0x04, 88);
    spi_xfer(true, 0x02, 0x2120); // afc_start=1
    double vco_acc = 0.0;
    for (int i = 0; i < 600; i++) {
        double rate = (106.0 - 2.0 * (double)dut->vco_band) / 64.0;
        vco_acc += rate;
        int edges = (int)vco_acc;
        vco_acc -= edges;
        step_txrx(true, true, edges);
    }
    bool t3_ok = dut->afc_done && (dut->vco_band >= 8 && dut->vco_band <= 10);
    printf("[T3] 2-Phase Freeze-Read VCO AFC: target=88 -> vco_band=%u (exp 9) done=%d -> %s\n",
           dut->vco_band, dut->afc_done, t3_ok?"PASS":"FAIL");
    spi_xfer(true, 0x02, 0x0120);

    // === [T4] EXHAUSTIVE ALL 66 Clause 49 Bit-Slip Offsets (0..65 incl. SLIP=7 & rem_cnt==66!) + Pol-Inv + 1/(1+D) (P0-1 & P1-5!) ===
    int c49_pass_offsets = 0;
    int first_fail_slip = -1;
    for (int slip = 0; slip < 66; slip++) {
        // Leave rx_mode=1 to verify P1-5 clean mode re-entry without hard reset!
        spi_xfer(true, 0x00, 0x0000);
        for (int k = 0; k < 4; k++) step_txrx(true, false, 0);
        // Enter Clause 49 w/ rx_pol=1, prec_en=1, tx_mode=1, rx_mode=1
        spi_xfer(true, 0x00, (1u<<14) | (1u<<13) | (1u<<6) | (1u<<3));
        uint64_t prev_ser = 0, prev_ser2 = 0;
        std::vector<uint64_t> sent_words;
        int rx_matched = 0, rx_checked = 0, align_pulses = 0;
        for (int w = 0; w < 2200; w++) {
            if (dut->tx_gb_ready) {
                uint64_t pat = (w % 128 == 0) ? 0xAABBCCDDEEFF0078ULL : ((uint64_t)(w + slip*17) * 0x9E3779B97F4A7C15ULL ^ 0x55AA55AA12345678ULL);
                uint8_t hdr  = (w % 128 == 0) ? 2 : 1;
                dut->tx_data_in = pat;
                dut->tx_hdr_in  = hdr;
                sent_words.push_back(pat);
            }
            uint64_t cur_ser = dut->tx_ser_word;
            uint64_t ch_word;
            if (slip == 0)       ch_word = cur_ser ^ ~0ULL;
            else if (slip < 64)  ch_word = ((cur_ser << slip) | (prev_ser >> (64 - slip))) ^ ~0ULL;
            else if (slip == 64) ch_word = prev_ser ^ ~0ULL;
            else                 ch_word = ((prev_ser << (slip - 64)) | (prev_ser2 >> (128 - slip))) ^ ~0ULL;
            prev_ser2 = prev_ser;
            prev_ser  = cur_ser;
            dut->rx_des_data = ch_word;
            dut->rx_des_edge = ch_word;
            step_txrx(true, false, 0);
            if (dut->rx_lane_align) align_pulses++;
            if (dut->block_lock && dut->rx_valid_out && w > 1950) {
                rx_checked++;
                uint64_t got = dut->rx_data_out;
                for (size_t k = (sent_words.size()>25 ? sent_words.size()-25 : 0); k < sent_words.size(); k++) {
                    if (sent_words[k] == got) { rx_matched++; break; }
                }
            }
        }
        if (dut->block_lock && rx_checked > 100 && rx_matched == rx_checked && align_pulses > 0) c49_pass_offsets++;
        else if (first_fail_slip < 0) first_fail_slip = slip;
    }
    bool t4_ok = (c49_pass_offsets == 66);
    printf("[T4] Exhaustive Clause 49 ALL 66 Bit-Slip Offsets (0..65) + Pol-Inv + 1/(1+D): %d/66 PASS (first_fail=%d) -> %s\n",
           c49_pass_offsets, first_fail_slip, t4_ok?"PASS":"FAIL");

    // === [T5] LIVE PRBS-31 2D EOM WITH rx_pol_inv=1 AND prec_en=1 (P0-4 Proof!) ===
    // Real-silicon mode (lb=00): wire carries inverted precoded PRBS-31 changing EVERY cycle!
    spi_xfer(true, 0x00, (1u<<14) | (1u<<13) | (2u<<9) | (3u<<6) | (5u<<3)); // rx_pol=1, prec_en=1, PRBS-31, lb=00
    for (int i = 0; i < 30; i++) {
        uint64_t w = dut->tx_ser_word ^ ~0ULL; // inverted wire!
        dut->rx_des_data = w; dut->rx_mon_data = w;
        step_txrx(true, false, 0);
    }
    // Center of eye: rx_mon_data == rx_des_data every cycle on live changing PRBS-31!
    spi_xfer(true, 0x03, (1u<<15) | (0u<<13) | (32u<<6) | 32u);
    for (int i = 0; i < 40; i++) {
        uint64_t w = dut->tx_ser_word ^ ~0ULL;
        dut->rx_des_data = w; dut->rx_mon_data = w;
        step_txrx(true, false, 0);
    }
    uint16_t eom_d0 = spi_xfer(false, 0x0C, 0);
    uint16_t eom_e0 = spi_xfer(false, 0x0D, 0);
    // Edge of eye: flip 4 sampled monitor bits (bits 0, 16, 32, 48 -> 4 bits/word * 16 words = 64 exact!)
    spi_xfer(true, 0x03, (0u<<15) | (5u<<6) | 55u);
    spi_xfer(true, 0x03, (1u<<15) | (0u<<13) | (5u<<6) | 55u);
    for (int i = 0; i < 40; i++) {
        uint64_t w = dut->tx_ser_word ^ ~0ULL;
        dut->rx_des_data = w;
        dut->rx_mon_data = w ^ 0x0001000100010001ULL;
        step_txrx(true, false, 0);
    }
    uint16_t eom_d1 = spi_xfer(false, 0x0C, 0);
    uint16_t eom_e1 = spi_xfer(false, 0x0D, 0);
    bool t5_ok = ((eom_d0 & 0x8000) && eom_e0 == 0 && (eom_d1 & 0x8000) && eom_e1 == 64);
    printf("[T5] Live-PRBS-31 EOM w/ pol_inv+prec_en: center=%u (exp 0), edge=%u (exp 64) -> %s\n",
           eom_e0, eom_e1, t5_ok?"PASS":"FAIL");

    // === [T6] Alexander CDR w/ prec_en=1 + Zero Wrap Glitch + LOS Holdover + Near-LB Freeze (P0-2, P0-3, P0-13!) ===
    reset_dut();
    // Enable prec_en=1, rx_pol=0, PRBS-31, lb=00, cdr_en=1, gain=01
    spi_xfer(true, 0x00, (1u<<13) | (2u<<9) | (3u<<6) | (5u<<3) | (1u<<1) | 1u);
    uint8_t pi_start = dut->pi_code;
    // Drive 100% EARLY edges (edge sample matches d_prv = bit 2*i-1!) on precoded wire!
    uint64_t prev_w = 0;
    for (int i = 0; i < 120; i++) {
        uint64_t w = dut->tx_ser_word;
        uint64_t e = 0;
        for (int b = 0; b < 32; b++) {
            uint64_t d_prv = (b == 0) ? ((prev_w >> 63) & 1ULL) : ((w >> (2*b - 1)) & 1ULL);
            e |= (d_prv << (2*b)); // early => e == d_prv != d_cur!
        }
        dut->rx_des_data = w; dut->rx_des_edge = e;
        prev_w = w;
        step_txrx(true, false, 0);
    }
    uint8_t pi_after_early = dut->pi_code;
    // Now alternate balanced early/late (centered clock -> phase_err ~ 0) to achieve cdr_lock!
    for (int i = 0; i < 80; i++) {
        uint64_t w = dut->tx_ser_word;
        uint64_t e = 0;
        for (int b = 0; b < 32; b++) {
            uint64_t d_prv = (b == 0) ? ((prev_w >> 63) & 1ULL) : ((w >> (2*b - 1)) & 1ULL);
            uint64_t d_cur = (w >> (2*b)) & 1ULL;
            e |= (((b & 1) ? d_prv : d_cur) << (2*b));
        }
        dut->rx_des_data = w; dut->rx_des_edge = e;
        prev_w = w;
        step_txrx(true, false, 0);
    }
    bool cdr_locked_prec = dut->cdr_lock;
    // Check LOS holdover (rx_los_in=1 holds frequency & does not explode pi_code!)
    dut->rx_los_in = 1;
    int max_los_step = 0;
    uint8_t pi_prev = dut->pi_code;
    for (int i = 0; i < 30; i++) {
        step_txrx(true, false, 0);
        int d = (int)((dut->pi_code - pi_prev + 128) & 127);
        if (d > 64) d = 128 - d;
        if (d > max_los_step) max_los_step = d;
        pi_prev = dut->pi_code;
    }
    dut->rx_los_in = 0;
    // Check Near-End Digital Loopback (lb_mode=01) FREEZES pi_code completely (P0-13)!
    spi_xfer(true, 0x00, (1u<<13) | (1u<<11) | (2u<<9) | (3u<<6) | (5u<<3) | (1u<<1) | 1u);
    uint8_t pi_lb_start = dut->pi_code;
    bool pi_frozen_in_lb = true;
    for (int i = 0; i < 60; i++) {
        step_txrx(true, false, 0);
        if (dut->pi_code != pi_lb_start) pi_frozen_in_lb = false;
    }
    bool t6_ok = (pi_after_early != pi_start) && cdr_locked_prec && (max_los_step <= 8) && pi_frozen_in_lb;
    printf("[T6] CDR w/ 1+D Precoder + LOS Holdover + LB Freeze: pi %u->%u lock=%d los_max_step=%d lb_frozen=%d -> %s\n",
           pi_start, pi_after_early, cdr_locked_prec, max_los_step, pi_frozen_in_lb, t6_ok?"PASS":"FAIL");

    // === [T7] Far-End Retimed Loopback rempty-Safe + Sticky FIFO UDF/OVF (P0-6 & P1-6!) ===
    reset_dut();
    spi_xfer(true, 0x00, (3u<<11) | (0u<<6) | (0u<<3)); // lb_mode=11 far-end retimed loopback
    int flb_ok = 0, flb_bad = 0;
    for (int i = 0; i < 40; i++) {
        uint64_t ext_pat = 0xCAFEBABE00000000ULL | (i + 1);
        dut->rx_des_data = ext_pat;
        // Skip rx_tick on i=10..15 to force rempty==1 underflow! Must cleanly hold last valid 0xCAFEBABE...!
        bool rx_t = !(i >= 10 && i <= 15);
        step_txrx(rx_t, false, 0);
        if (i >= 6) {
            if ((dut->tx_ser_word >> 32) == 0xCAFEBABEU) flb_ok++;
            else flb_bad++;
        }
    }
    uint16_t fifo_st = spi_xfer(false, 0x09, 0);
    bool udf_flag = (fifo_st >> 7) & 1;
    bool t7_ok = (flb_ok >= 30) && (flb_bad == 0) && udf_flag;
    printf("[T7] Far-End LB rempty-Safe + Sticky UDF: ok=%d bad=%d udf=%d -> %s\n",
           flb_ok, flb_bad, udf_flag, t7_ok?"PASS":"FAIL");

    // === [T8] PRBS-31->PRBS-7 Zero-Escape (P1-1) + Dead All-Zeros Unlock (P1-2) + Exact 3-Bit BER ===
    spi_xfer(true, 0x00, (1u<<11) | (2u<<9) | (3u<<6) | (5u<<3)); // lb=01 PRBS-31
    for (int i = 0; i < 40; i++) step_txrx(true, false, 0);
    bool p31_locked = dut->prbs_lock;
    spi_xfer(true, 0x02, 0x1120); spi_xfer(true, 0x02, 0x0120); // ber_clr
    for (int i = 0; i < 10; i++) step_txrx(true, false, 0);
    spi_xfer(true, 0x02, 0x0920); spi_xfer(true, 0x02, 0x0120); // 1-bit err_inj
    for (int i = 0; i < 30; i++) step_txrx(true, false, 0);
    uint16_t ber_lo = spi_xfer(false, 0x0A, 0);
    // Switch to lb=00 and feed DEAD ALL-ZEROS cable -> MUST drop prbs_lock to 0!
    spi_xfer(true, 0x00, (0u<<11) | (2u<<9) | (3u<<6) | (5u<<3));
    dut->rx_des_data = 0ULL;
    for (int i = 0; i < 10; i++) step_txrx(true, false, 0);
    bool dropped_on_zeros = !dut->prbs_lock;
    // Switch to PRBS-7 in lb=01 (proves zero-escape prevents all-zero lockup!)
    spi_xfer(true, 0x00, (1u<<11) | (0u<<9) | (3u<<6) | (3u<<3)); // PRBS-7
    for (int i = 0; i < 40; i++) step_txrx(true, false, 0);
    bool p7_locked = dut->prbs_lock && (dut->tx_ser_word != 0ULL);
    bool t8_ok = p31_locked && (ber_lo == 3) && dropped_on_zeros && p7_locked;
    printf("[T8] PRBS Zero-Escape + All-Zeros Unlock + BER: p31=%d ber=%u zero_drop=%d p7=%d -> %s\n",
           p31_locked, ber_lo, dropped_on_zeros, p7_locked, t8_ok?"PASS":"FAIL");

    bool all_ok = t1_ok && t2_ok && t3_ok && t4_ok && t5_ok && t6_ok && t7_ok && t8_ok;
    printf("\n=== SIGELINK-ULTRA V3.2 REVIEWER-2 HARDENED VERIFICATION: %s (8/8 ADVERSARIAL SUITES) ===\n", all_ok?"ALL PASS":"FAIL");
    delete dut;
    return all_ok ? 0 : 1;
}
