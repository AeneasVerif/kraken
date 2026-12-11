#include <verilated.h>
#include "Vsg13g2_fracn_mash_pll.h"
#include <cstdio>
#include <cstdint>
#include <cmath>
#include <vector>

struct StdSpec {
    const char* name;
    double rate_gbps;
    bool pam4;
    double f_half_ghz;
    int out_div;
    int out_div_code; // 0=/1, 1=/2, 2=/4, 3=/8, 4=/16
    int tank;
};

int main(int argc, char** argv) {
    Verilated::commandArgs(argc, argv);
    auto* dut = new Vsg13g2_fracn_mash_pll;
    uint8_t tog = 0;

    auto tick = [&](int n = 1) {
        for (int i = 0; i < n; i++) {
            dut->f_fb_clk = 0; dut->eval();
            dut->f_fb_clk = 1; dut->eval();
        }
    };
    auto commit = [&]() {
        tog ^= 1;
        dut->cfg_wr_tog = tog;
        tick(5);
    };

    std::vector<StdSpec> stds = {
        {"1000BASE-X (1.25G)",   1.25,     false, 0.625,    16, 4, 0}, // VCO=10.00 GHz /16 (out_div_code=4!)
        {"XAUI (3.125G)",        3.125,    false, 1.5625,    8, 3, 0}, // VCO=12.50 GHz /8
        {"DP HBR3 (8.10G)",      8.10,     false, 4.05,      4, 2, 0}, // VCO=16.20 GHz /4
        {"10GbE SFP+ (10.3125G)",10.3125,  false, 5.15625,   2, 1, 0}, // VCO=10.3125 GHz /2
        {"HDMI 2.1b (12.0G)",    12.0,     false, 6.00,      2, 1, 0}, // VCO=12.00 GHz /2
        {"PCIe Gen4 (16.0G)",    16.0,     false, 8.00,      2, 1, 0}, // VCO=16.00 GHz /2
        {"DP UHBR20 (20.0G)",    20.0,     false, 10.00,     1, 0, 0}, // VCO=10.00 GHz /1
        {"HDMI 2.2 (24.0G)",     24.0,     false, 12.00,     1, 0, 0}, // VCO=12.00 GHz /1
        {"25GbE (25.78125G)",    25.78125, false, 12.890625, 1, 0, 0}, // VCO=12.89 GHz /1
        {"32GFC (28.05G)",       28.05,    false, 14.025,    1, 0, 0}, // VCO=14.025 GHz /1
        {"PCIe5/JESD (32.0G)",   32.0,     false, 16.00,     1, 0, 0}, // VCO=16.00 GHz /1
        {"50GbE PAM-4 (53.125G)",53.125,   true,  13.28125,  1, 0, 0}, // VCO=13.28125 GHz /1
    };

    const int N_CYC = 65536;
    int pass_cnt = 0;
    printf("=== HARDENED PIPELINED 24-BIT MASH 1-1-1 FRAC-N PLL VERIFICATION (REV 2) ===\n");
    for (double fref_mhz : {100.0, 156.25}) {
        printf("\n--- Single Crystal Reference: f_ref = %.2f MHz ---\n", fref_mhz);
        for (const auto& s : stds) {
            double fvco_req = s.f_half_ghz * s.out_div;
            double ratio = (fvco_req * 1000.0) / fref_mhz;
            uint32_t n_int = (uint32_t)std::floor(ratio);
            double frac = ratio - (double)n_int;
            uint32_t k_frac = (uint32_t)std::llround(frac * (double)(1ULL << 24));
            if (k_frac >= (1u << 24)) { n_int++; k_frac = 0; }

            dut->rst_n = 0; dut->cfg_wr_tog = tog;
            dut->frac_en = (k_frac != 0);
            dut->n_int = n_int; dut->k_frac = k_frac;
            dut->vco_tank_sel = s.tank; dut->out_div_sel = s.out_div_code;
            dut->ext_clk_sel = 0;
            tick(4);
            dut->rst_n = 1;
            tick(4);
            commit();
            tick(64); // Warm up pipeline
            int64_t acc = 0;
            int min_n = 999, max_n = 0;
            for (int i = 0; i < N_CYC; i++) {
                tick(1);
                int nv = (int)dut->n_mod_out;
                acc += nv;
                if (nv < min_n) min_n = nv;
                if (nv > max_n) max_n = nv;
            }
            double avg_n = (double)acc / (double)N_CYC;
            double fvco_meas = avg_n * fref_mhz / 1000.0;
            double err_ppm = std::fabs(fvco_meas - fvco_req) / fvco_req * 1e6;
            bool div_ok = (dut->out_div_cfg == s.out_div_code);
            bool ok = (err_ppm < 0.25) && div_ok;
            if (ok) pass_cnt++;
            printf("  %-22s | f_VCO=%7.4fG (/%2d, c=%d) | N=%3u + %8u/2^24 | err=%.4f ppm | mod=[%d..%d] -> %s\n",
                   s.name, fvco_req, s.out_div, dut->out_div_cfg, n_int, k_frac, err_ppm, min_n, max_n, ok?"PASS":"FAIL");
        }
    }

    // === ADVERSARIAL CHECKS (P0-14 & P1-10 Proofs!) ===
    // 1. Zero-mean HP dither check: frac_en=1, k_frac=0, n_int=100 -> exact 0.000 ppm DC bias!
    dut->frac_en = 1; dut->n_int = 100; dut->k_frac = 0; commit(); tick(64);
    int64_t acc_zm = 0;
    for (int i = 0; i < 65536; i++) { tick(1); acc_zm += dut->n_mod_out; }
    double zm_err_ppm = std::fabs((double)acc_zm / 65536.0 - 100.0) / 100.0 * 1e6;
    bool adv_zm = (zm_err_ppm < 0.25);

    // 2. Atomic shadow commit check: change inputs WITHOUT toggling cfg_wr_tog -> n_mod_out MUST stay on 100!
    dut->frac_en = 0; dut->n_int = 100; dut->k_frac = 0; commit(); tick(10);
    dut->n_int = 200; tick(10); // NO commit()!
    bool adv_atomic_hold = (dut->n_mod_out == 100);
    commit(); tick(10);
    bool adv_atomic_swap = (dut->n_mod_out == 200);

    // 3. Underflow clamp check: n_int=2, frac_en=1, k_frac=0 -> MUST clamp >= 16 (never wrap to 511!)
    dut->frac_en = 1; dut->n_int = 2; dut->k_frac = 0; commit(); tick(16);
    int min_clamped = 999;
    for (int i = 0; i < 1000; i++) { tick(1); if ((int)dut->n_mod_out < min_clamped) min_clamped = dut->n_mod_out; }
    bool adv_clamp = (min_clamped >= 16);

    bool adv_ok = adv_zm && adv_atomic_hold && adv_atomic_swap && adv_clamp;
    printf("\n[ADV] Zero-mean HP dither (k=0): err=%.4f ppm (%s) | Atomic CDC hold/swap=%d/%d | Underflow clamp min=%d (>=16) -> %s\n",
           zm_err_ppm, adv_zm?"PASS":"FAIL", adv_atomic_hold, adv_atomic_swap, min_clamped, adv_ok?"PASS":"FAIL");
    printf("=> MASH 1-1-1 Frac-N PLL Rev 2 Score: %d / 24 + Adversarial %s!\n", pass_cnt, adv_ok?"PASS":"FAIL");
    delete dut;
    return (pass_cnt == 24 && adv_ok) ? 0 : 1;
}
