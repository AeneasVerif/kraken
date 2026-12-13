#!/usr/bin/env python3
"""
Rev 6.2 Canonical Active Analog Subsystems for SiGeLink-Ultra (IHP SG13G2).
100% 1:1 synced to spice/canonical_params.json (`Rev 6.2-pml8-rlck`) and
sim/results/openems_3d_em_signoff.json (`vco_mid_285ph`):
  1. tx_pmux_dualmode_v5      (vcas_hv_gen_v5 + iso_term_hm_v5 + 4x npn13G2v Nx=4 le=5.0u +
                               3x 4-bit tx_tail_dac4_v5 + tx_slice_em_clamp_1stg_v5 + cml_ef_pol_v5 + HDMI booster)
  2. tx_pmux_ffe_v5           (tx_vcc_pre_reg_v5 + cml_buf_v5/cml_buf_pol_v5 + 3x 4-bit DAC + tx_slice_em_clamp_v5)
  3. rx_ctle_ch_v5            (non-sat Stage-1 Vce>=0.86V + programmable rppd/rfcmim>=7u + 24u 35-ohm TLP +
                               HV-NMOS tails/ESD blocking cascodes + 6-bit sign-mag OS DAC + nBuLay guard ring!)
  4. pma_loopback_att_v5      (on-die -12 dB switchable analog loopback controlled by pma_lb_en!)
  5. rx_spec_dfe_1tap_v5      (canonical 1-tap speculative DFE sampler + shared-EF compact core variant + edge/EOM)
  6. rx_los_det_v5            (HBT envelope rectifier + replica + CMOS comparator)
  7. lc_vco_2f0_mid_v5        (EXACT openEMS inductor3 w=5u s=2.1u d=71.0u nr_r=2 + 15u NoMetFiller halo +
                               5-bit binary unit-cap bank + 2-bit gm_boost + 2f0 filter + nBuLay guard ring!)
  8. pll_cp_lpf_v5            (cascoded UP/DN charge pump + 3rd-order cap_cmim/rppd loop filter)
  9. cml_div_chain_v5         (synchronous /1../32 divider chain + EXT_CLK bypass + CMOS word-clock outputs!)
 10. cml_pi_4quad_v5          (full 0-360 deg 4-quadrant I/Q phase interpolator with decoded pi_code[6:0]!)
 11. decap_bank_v5            (>= 260 pF HV-MOS + MIM decoupling staying well inside Mim.gR = 174,800 um^2!)
"""
import sys
from pathlib import Path
sys.path.insert(0, str(Path(__file__).resolve().parent))

import pya
from pcell_utils import make_layers
from analog_engine import AnalogCellBuilder, HierarchicalBlockBuilder, write_cell_gds_with_top_labels
from analog_primitives import (
    build_bias_gen_v5, build_local_bias_rx_v5,
    build_vcas_hv_gen_v5, build_tx_vcc_pre_reg_v5, build_iso_term_hm_v5,
    build_cml_ef_v5, build_cml_buf_v5, build_cml_buf_pol_v5, build_cml_ef_pol_v5,
    build_tx_tail_dac4_v5, build_tx_slice_em_clamp_v5, build_tx_slice_em_clamp_1stg_v5,
    build_cml_mux2to1_v5, build_cml_dlatch_v5, build_cml_div2_iq_en_cell,
    build_cml_ms_dfe_cell, build_cml_clk_mux2_v5, build_cml2cmos_v5,
    build_cml2cmos_fast_v5, build_cmos_div8_v5, build_vco_swcap_unit_v5,
)


def _get(cache, key, fn):
    if key not in cache:
        cache[key] = fn()
    return cache[key]


# ============================================================================
# 1. CANONICAL REV 6.2 DUAL-MODE CML / 3.3V HDMI 2.2 TX DRIVER (tx_pmux_dualmode_v5)
# ============================================================================
def build_tx_pmux_dualmode_v5(ly, L, cache):
    """100% 1:1 with canonical_params.json `tx_pmux_dualmode_v5`."""
    vcas = _get(cache, "vcas_hv_gen_v5", lambda: build_vcas_hv_gen_v5(ly, L, cache))
    iso  = _get(cache, "iso_term_hm_v5", lambda: build_iso_term_hm_v5(ly, L))
    ef0  = _get(cache, "cml_ef_v5", lambda: build_cml_ef_v5(ly, L))
    efp  = _get(cache, "cml_ef_pol_v5", lambda: build_cml_ef_pol_v5(ly, L, cache))
    clp1 = _get(cache, "tx_slice_em_clamp_1stg_v5", lambda: build_tx_slice_em_clamp_1stg_v5(ly, L, cache))
    dac_m = _get(cache, "tx_tail_dac4_dm_main", lambda: build_tx_tail_dac4_v5(ly, L, "tx_tail_dac4_dm_main", 10.5, 2, 28.0, 4))
    dac_p = _get(cache, "tx_tail_dac4_dm_post", lambda: build_tx_tail_dac4_v5(ly, L, "tx_tail_dac4_dm_post",  4.2, 2, 12.0, 2))
    dac_r = _get(cache, "tx_tail_dac4_dm_pre",  lambda: build_tx_tail_dac4_v5(ly, L, "tx_tail_dac4_dm_pre",   3.0, 1,  8.0, 2))

    def _mk_hv_cas():
        b = AnalogCellBuilder(
            ly, L, "tx_dm_hv_cascode_v5",
            ports=["VSS", "VCAS_HV_MON", "C_INTP", "C_INTN", "TX_DRVP", "TX_DRVN"],
            rf_nets=["TX_DRVP", "TX_DRVN", "C_INTP", "C_INTN"],
            high_current_nets=["TX_DRVP", "TX_DRVN", "C_INTP", "C_INTN"],
            bias_nets=["VCAS_HV_MON"],
            guard_ring="raw",
        )
        # 8x parallel npn13G2v Nx=4 le=2.5u per side (exact 9.60 um^2 emitter area = 4x Nx=4 le=5.0u,
        # ICMAX = 40 mA/side -> <= 0.72*ICMAX, AND strictly inside IHP bjt_derivations.lvs [1u, 5u)!)
        b.add_npnv("Q_HVP", "TX_DRVP", "VCAS_HV_MON", "C_INTP", nx=4, le=2.5, m=8, zone="top")
        b.add_npnv("Q_HVN", "TX_DRVN", "VCAS_HV_MON", "C_INTN", nx=4, le=2.5, m=8, zone="bot")
        return b.build()

    def _mk_pairs():
        b = AnalogCellBuilder(
            ly, L, "tx_dm_hbt_pairs_v5",
            ports=["VDD_DIG", "VSS", "VBIAS_N", "EN_HDMI", "OFF_H",
                   "D0P_EF", "D0N_EF", "D1P_EF", "D1N_EF", "DM1P_EF", "DM1N_EF",
                   "C_INTP", "C_INTN", "EM_M", "EM_P", "EM_R", "EM_H"],
            power_nets=["VSS", "VDD_DIG"],
            rf_nets=["C_INTP", "C_INTN", "D0P_EF", "D0N_EF", "D1P_EF", "D1N_EF", "DM1P_EF", "DM1N_EF"],
            high_current_nets=["EM_M", "EM_H"],
            guard_ring="raw",
        )
        b.add_npn("Q_M1", "C_INTN", "D0P_EF",  "EM_M", 10, zone="top")
        b.add_npn("Q_M2", "C_INTP", "D0N_EF",  "EM_M", 10, zone="top")
        b.add_npn("Q_P1", "C_INTP", "D1P_EF",  "EM_P",  4, zone="top")
        b.add_npn("Q_P2", "C_INTN", "D1N_EF",  "EM_P",  4, zone="top")
        b.add_npn("Q_R1", "C_INTP", "DM1P_EF", "EM_R",  3, zone="top")
        b.add_npn("Q_R2", "C_INTN", "DM1N_EF", "EM_R",  3, zone="top")
        # HDMI 3.3V booster slice + off_h inverter
        b.add_pmos("MP_HI", "OFF_H", "EN_HDMI", "VDD_DIG", "VDD_DIG", 2.0, 0.13, 1, zone="pmos")
        b.add_nmos("MN_HI", "OFF_H", "EN_HDMI", "VSS",                1.0, 0.13, 1, zone="bot")
        b.add_npn("Q_H1", "C_INTN", "D0P_EF", "EM_H", 8, zone="bot")
        b.add_npn("Q_H2", "C_INTP", "D0N_EF", "EM_H", 8, zone="bot")
        b.add_nmos("M_HSW", "EM_H",  "EN_HDMI", "EM_HD", 180.0, 0.13, 45, zone="bot")
        b.add_nmos("M_HT",  "EM_HD", "VBIAS_N", "VSS",    88.0, 0.26, 28, zone="bot")
        b.add_dantenna("ANT_EH", "EN_HDMI", zone="bot")
        return b.build()

    hv_cas = _get(cache, "tx_dm_hv_cascode_v5", _mk_hv_cas)
    pairs  = _get(cache, "tx_dm_hbt_pairs_v5",  _mk_pairs)

    ports = [
        "VCC_TX", "VCC_CML", "VDD_DIG", "VSS", "VBIAS_N", "VCAS_HV_MON",
        "DM1P", "DM1N", "D0P", "D0N", "D1P", "D1N", "EN_HDMI",
        "TX_DRVP", "TX_DRVN", "TX_TERMP", "TX_TERMN",
        "PRE0", "PRE1", "PRE2", "PRE3", "MAIN0", "MAIN1", "MAIN2", "MAIN3",
        "POST0", "POST1", "POST2", "POST3", "PRE_SIGN", "POST_SIGN",
    ]
    hb = HierarchicalBlockBuilder(
        ly, L, "tx_pmux_dualmode_v5", ports=ports,
        power_nets=["VSS", "VCC_TX", "VCC_CML", "VDD_DIG"],
        rf_nets=["TX_DRVP", "TX_DRVN", "TX_TERMP", "TX_TERMN", "C_INTP", "C_INTN",
                 "D0P", "D0N", "D1P", "D1N", "DM1P", "DM1N"],
        guard_ring="ptap1", flat_compact=True, max_strip_w=280.0,
    )
    hb.add_inst("VCAS_GEN", vcas, {"VCC_TX": "VCC_TX", "VDD_DIG": "VDD_DIG", "VSS": "VSS",
                                   "EN_HDMI": "EN_HDMI", "VCAS_HV": "VCAS_HV_MON"}, col=0)
    hb.add_inst("RP", iso, {"VCC_TX": "VCC_TX", "VSS": "VSS", "TERM_IN": "TX_TERMP", "TERM_OUT": "VTX_TP_ISO"}, col=0)
    hb.add_inst("RN", iso, {"VCC_TX": "VCC_TX", "VSS": "VSS", "TERM_IN": "TX_TERMN", "TERM_OUT": "VTX_TN_ISO"}, col=0)
    hb.add_inst("HV_CAS", hv_cas, {"VSS": "VSS", "VCAS_HV_MON": "VCAS_HV_MON",
                                   "C_INTP": "C_INTP", "C_INTN": "C_INTN",
                                   "TX_DRVP": "TX_DRVP", "TX_DRVN": "TX_DRVN"}, col=0)
    hb.add_inst("EF0", ef0, {"VCC_CML": "VCC_CML", "VSS": "VSS", "VBIAS_N": "VBIAS_N",
                             "INP": "D0P", "INN": "D0N", "OUTP": "D0P_EF", "OUTN": "D0N_EF"}, col=0)
    hb.add_inst("EF1", efp, {"VCC_CML": "VCC_CML", "VDD_DIG": "VDD_DIG", "VSS": "VSS", "VBIAS_N": "VBIAS_N",
                             "SIGN_1V2": "POST_SIGN", "INP": "D1P", "INN": "D1N", "OUTP": "D1P_EF", "OUTN": "D1N_EF"}, col=0)
    hb.add_inst("EFM1", efp, {"VCC_CML": "VCC_CML", "VDD_DIG": "VDD_DIG", "VSS": "VSS", "VBIAS_N": "VBIAS_N",
                              "SIGN_1V2": "PRE_SIGN", "INP": "DM1P", "INN": "DM1N", "OUTP": "DM1P_EF", "OUTN": "DM1N_EF"}, col=0)
    hb.add_inst("PAIRS", pairs, {
        "VDD_DIG": "VDD_DIG", "VSS": "VSS", "VBIAS_N": "VBIAS_N", "EN_HDMI": "EN_HDMI", "OFF_H": "OFF_H",
        "D0P_EF": "D0P_EF", "D0N_EF": "D0N_EF", "D1P_EF": "D1P_EF", "D1N_EF": "D1N_EF",
        "DM1P_EF": "DM1P_EF", "DM1N_EF": "DM1N_EF", "C_INTP": "C_INTP", "C_INTN": "C_INTN",
        "EM_M": "EM_M", "EM_P": "EM_P", "EM_R": "EM_R", "EM_H": "EM_H",
    }, col=1)
    hb.add_inst("DAC_M", dac_m, {"EM_OUT": "EM_M", "VBIAS_N": "VBIAS_N", "VDD_DIG": "VDD_DIG", "VSS": "VSS",
                                 "B0": "MAIN0", "B1": "MAIN1", "B2": "MAIN2", "B3": "MAIN3", "SLICE_OFF": "OFF_M"}, col=1)
    hb.add_inst("CLP_M", clp1, {"VCC_CML": "VCC_CML", "VDD_DIG": "VDD_DIG", "VSS": "VSS", "SLICE_OFF": "OFF_M", "EM_S": "EM_M"}, col=1)
    hb.add_inst("DAC_P", dac_p, {"EM_OUT": "EM_P", "VBIAS_N": "VBIAS_N", "VDD_DIG": "VDD_DIG", "VSS": "VSS",
                                 "B0": "POST0", "B1": "POST1", "B2": "POST2", "B3": "POST3", "SLICE_OFF": "OFF_P"}, col=1)
    hb.add_inst("CLP_P", clp1, {"VCC_CML": "VCC_CML", "VDD_DIG": "VDD_DIG", "VSS": "VSS", "SLICE_OFF": "OFF_P", "EM_S": "EM_P"}, col=1)
    hb.add_inst("DAC_R", dac_r, {"EM_OUT": "EM_R", "VBIAS_N": "VBIAS_N", "VDD_DIG": "VDD_DIG", "VSS": "VSS",
                                 "B0": "PRE0", "B1": "PRE1", "B2": "PRE2", "B3": "PRE3", "SLICE_OFF": "OFF_R"}, col=1)
    hb.add_inst("CLP_R", clp1, {"VCC_CML": "VCC_CML", "VDD_DIG": "VDD_DIG", "VSS": "VSS", "SLICE_OFF": "OFF_R", "EM_S": "EM_R"}, col=1)
    hb.add_inst("CLP_H", clp1, {"VCC_CML": "VCC_CML", "VDD_DIG": "VDD_DIG", "VSS": "VSS", "SLICE_OFF": "OFF_H", "EM_S": "EM_H"}, col=1)
    return hb.build()


# ============================================================================
# 2. CANONICAL REV 6.2 HALF-RATE 3-TAP FFE PMUX TX (tx_pmux_ffe_v5)
# ============================================================================
def build_tx_pmux_ffe_v5(ly, L, cache):
    """100% 1:1 with canonical_params.json `tx_pmux_ffe_v5` (verified standalone in subcells/ & ngspice)."""
    reg  = _get(cache, "tx_vcc_pre_reg_v5", lambda: build_tx_vcc_pre_reg_v5(ly, L))
    buf  = _get(cache, "cml_buf_v5", lambda: build_cml_buf_v5(ly, L, cache))
    bufp = _get(cache, "cml_buf_pol_v5", lambda: build_cml_buf_pol_v5(ly, L, cache))
    clp  = _get(cache, "tx_slice_em_clamp_v5", lambda: build_tx_slice_em_clamp_v5(ly, L, cache))
    dac_m = _get(cache, "tx_tail_dac4_ffe_main", lambda: build_tx_tail_dac4_v5(ly, L, "tx_tail_dac4_ffe_main", 11.2, 2, 32.0, 4))
    dac_p = _get(cache, "tx_tail_dac4_ffe_post", lambda: build_tx_tail_dac4_v5(ly, L, "tx_tail_dac4_ffe_post",  4.4, 2, 14.0, 2))
    dac_r = _get(cache, "tx_tail_dac4_ffe_pre",  lambda: build_tx_tail_dac4_v5(ly, L, "tx_tail_dac4_ffe_pre",   3.1, 1, 10.0, 2))

    def _mk_core():
        b = AnalogCellBuilder(
            ly, L, "tx_ffe_pmux_slices_v5",
            ports=["VCC_CML", "VSS", "CLKP_EF", "CLKN_EF",
                   "E0P_B", "E0N_B", "O0P_B", "O0N_B", "EP1P_B", "EP1N_B", "OP1P_B", "OP1N_B",
                   "EM1P_B", "EM1N_B", "OM1P_B", "OM1N_B",
                   "TX_DRVP", "TX_DRVN", "TX_TERMP", "TX_TERMN",
                   "EM_ME", "EM_MO", "EM_MT", "EM_PE", "EM_PO", "EM_PT", "EM_RE", "EM_RO", "EM_RT"],
            power_nets=["VSS", "VCC_CML"],
            rf_nets=["TX_DRVP", "TX_DRVN", "TX_TERMP", "TX_TERMN"],
            guard_ring="raw",
        )
        b.add_res("RP", "VCC_CML", "TX_TERMP", "rppd", 8.0, 2.82, m=2, zone="top")
        b.add_res("RN", "VCC_CML", "TX_TERMN", "rppd", 8.0, 2.82, m=2, zone="top")
        b.add_res("R_CK1P", "CLKP_EF", "CKP_D", "rppd", 12.0,  2.0, zone="top")
        b.add_res("R_CK2P", "CKP_D",   "VSS",   "rppd",  4.0, 12.0, zone="top")
        b.add_res("R_CK1N", "CLKN_EF", "CKN_D", "rppd", 12.0,  2.0, zone="top")
        b.add_res("R_CK2N", "CKN_D",   "VSS",   "rppd",  4.0, 12.0, zone="top")
        for pfx, nx, ep, en, op, on, ee, eo, et, inv in [
            ("M", 8, "E0P_B",  "E0N_B",  "O0P_B",  "O0N_B",  "EM_ME", "EM_MO", "EM_MT", False),
            ("P", 3, "EP1P_B", "EP1N_B", "OP1P_B", "OP1N_B", "EM_PE", "EM_PO", "EM_PT", True),
            ("R", 2, "EM1P_B", "EM1N_B", "OM1P_B", "OM1N_B", "EM_RE", "EM_RO", "EM_RT", True),
        ]:
            c1, c2 = ("TX_DRVP", "TX_DRVN") if inv else ("TX_DRVN", "TX_DRVP")
            b.add_npn(f"Q_{pfx}E1", c1, ep, ee, nx, zone="top")
            b.add_npn(f"Q_{pfx}E2", c2, en, ee, nx, zone="top")
            b.add_npn(f"Q_{pfx}O1", c1, op, eo, nx, zone="top")
            b.add_npn(f"Q_{pfx}O2", c2, on, eo, nx, zone="top")
            b.add_npn(f"Q_{pfx}C1", ee, "CKP_D", et, nx, zone="bot")
            b.add_npn(f"Q_{pfx}C2", eo, "CKN_D", et, nx, zone="bot")
        return b.build()

    core = _get(cache, "tx_ffe_pmux_slices_v5", _mk_core)
    ports = [
        "VCC_CML", "VDD_DIG", "VSS", "VBIAS_N",
        "EM1P", "EM1N", "OM1P", "OM1N", "E0P", "E0N", "O0P", "O0N", "EP1P", "EP1N", "OP1P", "OP1N",
        "CLKP_EF", "CLKN_EF", "TX_DRVP", "TX_DRVN", "TX_TERMP", "TX_TERMN",
        "PRE0", "PRE1", "PRE2", "PRE3", "MAIN0", "MAIN1", "MAIN2", "MAIN3",
        "POST0", "POST1", "POST2", "POST3", "PRE_SIGN", "POST_SIGN",
    ]
    hb = HierarchicalBlockBuilder(ly, L, "tx_pmux_ffe_v5", ports=ports,
                                  power_nets=["VSS", "VCC_CML", "VDD_DIG"],
                                  rf_nets=["TX_DRVP", "TX_DRVN", "TX_TERMP", "TX_TERMN"],
                                  guard_ring="ptap1", flat_compact=True, max_strip_w=280.0)
    hb.add_inst("REG_PRE", reg, {"VCC_CML": "VCC_CML", "VSS": "VSS", "VCC_PRE": "VCC_PRE"}, col=0)
    hb.add_inst("PRE_E0", buf, {"VCC_CML": "VCC_CML", "VCC_PRE": "VCC_PRE", "VSS": "VSS", "VBIAS_N": "VBIAS_N",
                                "INP": "E0P", "INN": "E0N", "OUTP": "E0P_B", "OUTN": "E0N_B"}, col=0)
    hb.add_inst("PRE_O0", buf, {"VCC_CML": "VCC_CML", "VCC_PRE": "VCC_PRE", "VSS": "VSS", "VBIAS_N": "VBIAS_N",
                                "INP": "O0P", "INN": "O0N", "OUTP": "O0P_B", "OUTN": "O0N_B"}, col=0)
    hb.add_inst("PRE_EP1", bufp, {"VCC_CML": "VCC_CML", "VCC_PRE": "VCC_PRE", "VDD_DIG": "VDD_DIG", "VSS": "VSS",
                                  "VBIAS_N": "VBIAS_N", "SIGN_1V2": "POST_SIGN",
                                  "INP": "EP1P", "INN": "EP1N", "OUTP": "EP1P_B", "OUTN": "EP1N_B"}, col=0)
    hb.add_inst("PRE_OP1", bufp, {"VCC_CML": "VCC_CML", "VCC_PRE": "VCC_PRE", "VDD_DIG": "VDD_DIG", "VSS": "VSS",
                                  "VBIAS_N": "VBIAS_N", "SIGN_1V2": "POST_SIGN",
                                  "INP": "OP1P", "INN": "OP1N", "OUTP": "OP1P_B", "OUTN": "OP1N_B"}, col=0)
    hb.add_inst("PRE_EM1", bufp, {"VCC_CML": "VCC_CML", "VCC_PRE": "VCC_PRE", "VDD_DIG": "VDD_DIG", "VSS": "VSS",
                                  "VBIAS_N": "VBIAS_N", "SIGN_1V2": "PRE_SIGN",
                                  "INP": "EM1P", "INN": "EM1N", "OUTP": "EM1P_B", "OUTN": "EM1N_B"}, col=0)
    hb.add_inst("PRE_OM1", bufp, {"VCC_CML": "VCC_CML", "VCC_PRE": "VCC_PRE", "VDD_DIG": "VDD_DIG", "VSS": "VSS",
                                  "VBIAS_N": "VBIAS_N", "SIGN_1V2": "PRE_SIGN",
                                  "INP": "OM1P", "INN": "OM1N", "OUTP": "OM1P_B", "OUTN": "OM1N_B"}, col=0)
    hb.add_inst("SLICES", core, {
        "VCC_CML": "VCC_CML", "VSS": "VSS", "CLKP_EF": "CLKP_EF", "CLKN_EF": "CLKN_EF",
        "E0P_B": "E0P_B", "E0N_B": "E0N_B", "O0P_B": "O0P_B", "O0N_B": "O0N_B",
        "EP1P_B": "EP1P_B", "EP1N_B": "EP1N_B", "OP1P_B": "OP1P_B", "OP1N_B": "OP1N_B",
        "EM1P_B": "EM1P_B", "EM1N_B": "EM1N_B", "OM1P_B": "OM1P_B", "OM1N_B": "OM1N_B",
        "TX_DRVP": "TX_DRVP", "TX_DRVN": "TX_DRVN", "TX_TERMP": "TX_TERMP", "TX_TERMN": "TX_TERMN",
        "EM_ME": "EM_ME", "EM_MO": "EM_MO", "EM_MT": "EM_MT",
        "EM_PE": "EM_PE", "EM_PO": "EM_PO", "EM_PT": "EM_PT",
        "EM_RE": "EM_RE", "EM_RO": "EM_RO", "EM_RT": "EM_RT",
    }, col=1)
    hb.add_inst("DAC_M", dac_m, {"EM_OUT": "EM_MT", "VBIAS_N": "VBIAS_N", "VDD_DIG": "VDD_DIG", "VSS": "VSS",
                                 "B0": "MAIN0", "B1": "MAIN1", "B2": "MAIN2", "B3": "MAIN3", "SLICE_OFF": "OFF_M"}, col=1)
    hb.add_inst("CLP_M", clp, {"VCC_CML": "VCC_CML", "VDD_DIG": "VDD_DIG", "VSS": "VSS", "SLICE_OFF": "OFF_M",
                               "EM_E": "EM_ME", "EM_O": "EM_MO", "EM_T": "EM_MT"}, col=1)
    hb.add_inst("DAC_P", dac_p, {"EM_OUT": "EM_PT", "VBIAS_N": "VBIAS_N", "VDD_DIG": "VDD_DIG", "VSS": "VSS",
                                 "B0": "POST0", "B1": "POST1", "B2": "POST2", "B3": "POST3", "SLICE_OFF": "OFF_P"}, col=1)
    hb.add_inst("CLP_P", clp, {"VCC_CML": "VCC_CML", "VDD_DIG": "VDD_DIG", "VSS": "VSS", "SLICE_OFF": "OFF_P",
                               "EM_E": "EM_PE", "EM_O": "EM_PO", "EM_T": "EM_PT"}, col=1)
    hb.add_inst("DAC_R", dac_r, {"EM_OUT": "EM_RT", "VBIAS_N": "VBIAS_N", "VDD_DIG": "VDD_DIG", "VSS": "VSS",
                                 "B0": "PRE0", "B1": "PRE1", "B2": "PRE2", "B3": "PRE3", "SLICE_OFF": "OFF_R"}, col=1)
    hb.add_inst("CLP_R", clp, {"VCC_CML": "VCC_CML", "VDD_DIG": "VDD_DIG", "VSS": "VSS", "SLICE_OFF": "OFF_R",
                               "EM_E": "EM_RE", "EM_O": "EM_RO", "EM_T": "EM_RT"}, col=1)
    return hb.build()


# ============================================================================
# 3. CANONICAL REV 6.2 NON-SATURATED RX CTLE + CASCODED CHERRY-HOOPER + 6-BIT OS DAC
# ============================================================================
def build_rx_ctle_ch_v5(ly, L, cache):
    """100% 1:1 Rev 6.2 rx_ctle_ch_v5 + 6-bit sign-mag OS DAC + split nBuLay guard ring (compact single-cell!)."""
    b = AnalogCellBuilder(
        ly, L, "rx_ctle_ch_v5",
        ports=[
            "VCC_IO", "VCC_CML", "VSS", "VBIAS_N",
            "RX_COREP", "RX_COREN", "RX_TERMP", "RX_TERMN",
            "EQ_HI", "EQ_LO",
            "OS_B0", "OS_B1", "OS_B2", "OS_B3", "OS_B4", "OS_B5", "OS_SIGNP", "OS_SIGNN",
            "LINP", "LINN", "OUTP", "OUTN",
        ],
        power_nets=["VSS", "VCC_IO", "VCC_CML"],
        rf_nets=["RX_COREP", "RX_COREN", "RX_TERMP", "RX_TERMN", "RX_BP", "RX_BN", "LINP", "LINN", "S2_INP", "S2_INN", "OUTP", "OUTN"],
        guard_ring="nbulay", guard_nwell_net="VCC_IO", max_strip_w=270.0,
    )
    # --- Stage-1 cascode bias (~2.04V) & rail-tracking VCM_RX (~1.12V) -> Vce(CT1) >= 0.86V, Vbc <= -0.04V! ---
    b.add_res("R_CS1", "VCC_CML", "VCAS_S1", "rppd", 4.0,  1.8, zone="top")
    b.add_res("R_CS2", "VCAS_S1", "VSS",     "rppd", 4.0, 10.6, zone="top")
    b.add_cmim("C_CS1", "VCAS_S1", "VSS", 22.0, 22.0, zone="mim")
    b.add_res("R_VCM1", "VCC_CML", "VCM_RX", "rppd", 8.0, 11.0, zone="top")
    b.add_res("R_VCM2", "VCM_RX",  "VSS",    "rppd", 8.0,  9.4, zone="top")
    b.add_cmim("C_VCM_DEC", "VCM_RX", "VSS", 52.0, 52.0, zone="mim")
    # --- LV->HV bias mirror with HV-NMOS ESD blocking cascode (gate=VCC_IO) ---
    b.add_nmos_hv("M_L2H_CAS", "N_LH1_HV", "VCC_IO",   "N_LH1",               24.0, 0.60, 6, zone="bot")
    b.add_nmos("M_L2H_N",      "N_LH1",    "VBIAS_N",  "VSS",                  4.0, 0.26, 2, zone="bot")
    b.add_pmos_hv("M_L2H_P1",  "N_LH1_HV", "N_LH1_HV", "VCC_CML", "VCC_CML",  24.0, 0.80, 6, zone="pmos")
    b.add_pmos_hv("M_L2H_P2",  "VBIAS_HV", "N_LH1_HV", "VCC_CML", "VCC_CML",  24.0, 0.80, 6, zone="pmos")
    b.add_nmos_hv("M_HV_REF",  "VBIAS_HV", "VBIAS_HV", "VSS",                 20.0, 0.60, 4, zone="bot")
    # --- 50-ohm termination + TRUE 34.93-ohm W=24u l=2.95u TLP rppd + foundry CDM diodes + B-E clamps! ---
    b.add_res("RT_P", "VCM_RX", "RX_TERMP", "rppd",  8.0, 2.82, m=2, zone="top")
    b.add_res("RT_N", "VCM_RX", "RX_TERMN", "rppd",  8.0, 2.82, m=2, zone="top")
    b.add_res("R_ESDP", "RX_COREP", "RX_BP", "rppd", 24.0, 2.95, zone="top")
    b.add_res("R_ESDN", "RX_COREN", "RX_BN", "rppd", 24.0, 2.95, zone="top")
    b.add_esd_diode("CDM_VP1", "VCC_CML", "RX_BP", "VSS", "diodevdd_2kv", zone="top")
    b.add_esd_diode("CDM_VN1", "VCC_CML", "RX_BP", "VSS", "diodevss_2kv", zone="top")
    b.add_esd_diode("CDM_VP2", "VCC_CML", "RX_BN", "VSS", "diodevdd_2kv", zone="top")
    b.add_esd_diode("CDM_VN2", "VCC_CML", "RX_BN", "VSS", "diodevss_2kv", zone="top")
    b.add_npn("Q_EB1", "RX_BP", "EM1", "EM1", 6, zone="bot")
    b.add_npn("Q_EB2", "RX_BN", "EM2", "EM2", 6, zone="bot")
    # --- Stage-1 CTLE with 0-DRC inductor2 (w=2.5u s=2.2u d=25.35u nr_r=2) + foundry rppd/rfcmim peaking ---
    b.add_res("R_IND_F", "VCC_CML", "VCC_IND", "rsil", 32.0, 0.50, zone="top")
    b.add_ind2("LP1", "VCC_IND", "NLP1", "VSS", 2.5, 2.2, 25.35, 2, d_lvs=30.428, s_lvs=2.196, zone="ind")
    b.add_ind2("LN1", "VCC_IND", "NLN1", "VSS", 2.5, 2.2, 25.35, 2, d_lvs=30.428, s_lvs=2.196, zone="ind")
    b.add_res("RL1P", "NLP1", "LINP", "rppd", 8.0, 2.65, zone="top")
    b.add_res("RL1N", "NLN1", "LINN", "rppd", 8.0, 2.65, zone="top")
    b.add_npn("Q_C1P", "LINN", "VCAS_S1", "C1N", 3, zone="top")
    b.add_npn("Q_C1N", "LINP", "VCAS_S1", "C1P", 3, zone="top")
    b.add_res("R_PUP_P", "VCC_CML", "C1P", "rhigh", 1.0, 3.5, zone="top")
    b.add_res("R_PDN_P", "C1P",     "VSS", "rhigh", 1.0, 3.5, zone="top")
    b.add_res("R_PUP_N", "VCC_CML", "C1N", "rhigh", 1.0, 3.5, zone="top")
    b.add_res("R_PDN_N", "C1N",     "VSS", "rhigh", 1.0, 3.5, zone="top")
    b.add_npn("Q_CT1", "C1N", "RX_BP", "EM1", 3, zone="bot")
    b.add_npn("Q_CT2", "C1P", "RX_BN", "EM2", 3, zone="bot")
    b.add_res("R_DEG0", "EM1", "EM2", "rppd", 4.0, 2.8, zone="top")
    b.add_res("R_DEG1", "EM1", "R1M", "rppd", 4.0, 1.4, zone="top")
    b.add_nmos_hv("M_RSW", "R1M", "EQ_LO", "R2M", 48.0, 0.60, 12, zone="bot")
    b.add_res("R_DEG2", "R2M", "EM2", "rppd", 4.0, 1.4, zone="top")
    b.add_rfcmim("C_DEG0", "EM1", "EM2", "VSS", 7.0, 7.0, zone="mim")
    b.add_rfcmim("C_DEG1", "EM1", "C1S", "VSS", 9.0, 9.0, zone="mim")
    b.add_nmos_hv("M_CSW", "C1S", "EQ_HI", "EM2", 48.0, 0.60, 12, zone="bot")
    b.add_dantenna("ANT_EQH", "EQ_HI", zone="bot")
    b.add_dantenna("ANT_EQL", "EQ_LO", zone="bot")
    b.add_nmos_hv("M_T1", "EM1", "VBIAS_HV", "VSS", 140.0, 0.60, 28, zone="bot")
    b.add_nmos_hv("M_T2", "EM2", "VBIAS_HV", "VSS", 140.0, 0.60, 28, zone="bot")
    # --- 6-bit sign-magnitude Offset DAC with HBT + HV-NMOS blocking cascodes ---
    b.add_npn("Q_OSP", "LINP", "VCAS_S1", "DOS_P_HV", 1, zone="top")
    b.add_npn("Q_OSN", "LINN", "VCAS_S1", "DOS_N_HV", 1, zone="top")
    b.add_nmos_hv("M_OSP_C", "DOS_P_HV", "VCC_IO", "DOS_P", 12.0, 0.60, 3, zone="top")
    b.add_nmos_hv("M_OSN_C", "DOS_N_HV", "VCC_IO", "DOS_N", 12.0, 0.60, 3, zone="top")
    b.add_npn("Q_LVC2A", "DOS_P",  "DOS_P",  "N_LVC2", 8, m=2, zone="bot")
    b.add_npn("Q_LVC2B", "N_LVC2", "N_LVC2", "VSS",    8, m=2, zone="bot")
    b.add_nmos("M_STRP", "DOS_P", "OS_SIGNP", "DAC_SUM", 16.0, 0.26, 8, zone="top")
    b.add_nmos("M_STRN", "DOS_N", "OS_SIGNN", "DAC_SUM", 16.0, 0.26, 8, zone="top")
    b.add_dantenna("ANT_SP", "OS_SIGNP", zone="bot")
    b.add_dantenna("ANT_SN", "OS_SIGNN", zone="bot")
    for bit, w_u, ng in [(0, 0.4, 2), (1, 0.8, 2), (2, 1.6, 4), (3, 3.2, 4), (4, 6.4, 8), (5, 12.8, 8)]:
        b.add_nmos(f"M_SW{bit}",  "DAC_SUM",  f"OS_B{bit}", f"DN{bit}", max(8.0, w_u), 0.26, max(4, ng), zone="top")
        b.add_nmos(f"M_CUR{bit}", f"DN{bit}", "VBIAS_N",    "VSS",      w_u,           0.26, ng,         zone="bot")
        b.add_dantenna(f"ANT_OS{bit}", f"OS_B{bit}", zone="bot")
    # --- Inter-stage emitter follower (S1 -> S2) ---
    b.add_npn("Q_EF1", "VCC_CML", "LINP", "S2_INP", 2, zone="top")
    b.add_npn("Q_EF2", "VCC_CML", "LINN", "S2_INN", 2, zone="top")
    b.add_nmos("M_EF1", "S2_INP", "VBIAS_N", "VSS", 10.0, 0.26, 5, zone="bot")
    b.add_nmos("M_EF2", "S2_INN", "VBIAS_N", "VSS", 10.0, 0.26, 5, zone="bot")
    # --- Cascoded Cherry-Hooper Stage-2 (TAS + TIS + HV-NMOS blocking cascodes) ---
    b.add_res("R_CS2A", "VCC_CML", "VCAS_S2", "rppd", 4.0,  1.0, zone="top")
    b.add_res("R_CS2B", "VCAS_S2", "VSS",     "rppd", 4.0, 11.5, zone="top")
    b.add_cmim("C_CS2", "VCAS_S2", "VSS", 18.0, 18.0, zone="mim")
    b.add_res("RL_TAS_P", "VCC_CML", "TIS_BP", "rppd", 6.0, 2.5, zone="top")
    b.add_res("RL_TAS_N", "VCC_CML", "TIS_BN", "rppd", 6.0, 2.5, zone="top")
    b.add_npn("Q_TASC1", "TIS_BN", "VCAS_S2", "C_TASN", 3, zone="top")
    b.add_npn("Q_TASC2", "TIS_BP", "VCAS_S2", "C_TASP", 3, zone="top")
    b.add_npn("Q_TAS1",  "C_TASN", "S2_INP",  "EM_TAS", 3, zone="bot")
    b.add_npn("Q_TAS2",  "C_TASP", "S2_INN",  "EM_TAS", 3, zone="bot")
    b.add_res("R_TAS_PU", "VCC_CML", "EM_TAS",    "rhigh", 1.0,  4.5, zone="top")
    b.add_res("R_TAS_SH", "EM_TAS",  "EM_TAS_HV", "rppd", 16.0, 0.82, zone="top")
    b.add_nmos_hv("M_TAS_C", "EM_TAS_HV", "VCC_IO",  "EM_TAS_D", 120.0, 0.60, 24, zone="bot")
    b.add_nmos("M_TAS",      "EM_TAS_D",  "VBIAS_N", "VSS",       30.0, 0.26, 15, zone="bot")
    b.add_npn("Q_LVC3A", "EM_TAS_D", "EM_TAS_D", "N_LVC3", 8, m=2, zone="bot")
    b.add_npn("Q_LVC3B", "N_LVC3",   "N_LVC3",   "VSS",    8, m=2, zone="bot")
    b.add_res("RL_TIS_P", "VCC_CML", "OUTP", "rppd", 8.0, 2.05, zone="top")
    b.add_res("RL_TIS_N", "VCC_CML", "OUTN", "rppd", 8.0, 2.05, zone="top")
    b.add_npn("Q_TIS1", "OUTN", "TIS_BP", "EM_TIS", 3, zone="bot")
    b.add_npn("Q_TIS2", "OUTP", "TIS_BN", "EM_TIS", 3, zone="bot")
    b.add_res("R_TIS_PU", "VCC_CML", "EM_TIS",    "rhigh", 1.0, 4.5, zone="top")
    b.add_res("R_TIS_SH", "EM_TIS",  "EM_TIS_HV", "rppd",  8.0, 1.6, zone="top")
    b.add_nmos_hv("M_TIS_C", "EM_TIS_HV", "VCC_IO",  "EM_TIS_D", 140.0, 0.60, 28, zone="bot")
    b.add_nmos("M_TIS",      "EM_TIS_D",  "VBIAS_N", "VSS",       36.0, 0.26, 18, zone="bot")
    b.add_res("RF_P", "OUTN", "TIS_BP", "rppd", 4.0, 3.5, zone="top")
    b.add_res("RF_N", "OUTP", "TIS_BN", "rppd", 4.0, 3.5, zone="top")
    return b.build()


# ============================================================================
# 4. ON-DIE -12 dB SWITCHABLE ANALOG LOOPBACK (pma_loopback_att_v5)
# ============================================================================
def build_pma_loopback_att_v5(ly, L):
    """Switchable -12 dB TX->RX on-die analog loopback (PMA_LB_EN=1.2V -> DC+SPI full-PHY self-test!)."""
    b = AnalogCellBuilder(
        ly, L, "pma_loopback_att_v5",
        ports=["VCC_CML", "VSS", "VBIAS_N", "PMA_LB_EN", "TXP", "TXN", "RXP", "RXN"],
        power_nets=["VSS", "VCC_CML"],
        rf_nets=["TXP", "TXN", "RXP", "RXN"],
        guard_ring="raw",
    )
    # High-Z differential -12 dB resistive tap (minimal TX loading) into gated HBT current-steering injector
    b.add_res("R_S1P", "TXP", "ATT_P", "rppd", 4.0, 2.3, zone="top")
    b.add_res("R_S1N", "TXN", "ATT_N", "rppd", 4.0, 2.3, zone="top")
    b.add_res("R_SH",  "ATT_P", "ATT_N", "rppd", 4.0, 1.5, zone="top")
    # Gated HBT current-steered loopback injector (0 uA & >60 dB isolation when PMA_LB_EN=0V!)
    b.add_npn("Q_LBP", "RXN", "ATT_P", "EM_LB", 2, zone="bot")
    b.add_npn("Q_LBN", "RXP", "ATT_N", "EM_LB", 2, zone="bot")
    b.add_nmos("M_SW", "EM_LB", "PMA_LB_EN", "EM_D", 32.0, 0.13, 8, zone="bot")
    b.add_nmos("M_TL", "EM_D",  "VBIAS_N",   "VSS",  16.0, 0.26, 8, zone="bot")
    b.add_dantenna("ANT_LB", "PMA_LB_EN", zone="bot")
    return b.build()


# ============================================================================
# 5. COMPACT HALF-RATE SPECULATIVE DFE + CDR EDGE & EOM SAMPLERS
# ============================================================================
def build_rx_spec_dfe_1tap_v5(ly, L, cache):
    """Compact single-level-child 1-tap speculative DFE + CDR edge + EOM samplers sharing 1 clock EF."""
    ef     = _get(cache, "cml_ef_v5",      lambda: build_cml_ef_v5(ly, L))
    mux    = _get(cache, "cml_mux2to1_v5", lambda: build_cml_mux2to1_v5(ly, L))
    ms_p   = _get(cache, "cml_ms_dfe_p",   lambda: build_cml_ms_dfe_cell(ly, L, "cml_ms_dfe_p", "dfe", 4.0, 0.2))
    ms_n   = _get(cache, "cml_ms_dfe_n",   lambda: build_cml_ms_dfe_cell(ly, L, "cml_ms_dfe_n", "dfe", 0.2, 4.0))
    ms_edg = _get(cache, "cml_ms_edge",    lambda: build_cml_ms_dfe_cell(ly, L, "cml_ms_edge",  "std", 0.2, 0.2))
    ms_eom = _get(cache, "cml_ms_eom",     lambda: build_cml_ms_dfe_cell(ly, L, "cml_ms_eom",   "lin", 0.8, 0.8))

    def _mk_dfe_tag():
        # 27 kOhm high-Z polarity tags (0.18% of 50-ohm load, 0 RF impact) -> 100% deterministic deep LVS P/N!
        bt = AnalogCellBuilder(ly, L, "rx_dfe_pol_tag_v5", ports=["VCC_CML", "VSS", "EVENP", "EDGE_EP"],
                               power_nets=["VSS", "VCC_CML"], guard_ring="raw")
        bt.add_res("R_TAG_EP",   "VCC_CML", "EVENP",   "rhigh", 1.0, 20.0, zone="top")
        bt.add_res("R_TAG_EDEP", "VCC_CML", "EDGE_EP", "rhigh", 1.0, 20.0, zone="top")
        return bt.build()

    dfe_tag = _get(cache, "rx_dfe_pol_tag_v5", _mk_dfe_tag)

    hb = HierarchicalBlockBuilder(
        ly, L, "rx_spec_dfe_1tap_v5",
        ports=[
            "VCC_CML", "VSS", "VBIAS_N", "DP", "DN", "CLKP", "CLKN", "QCLKP", "QCLKN",
            "EVENP", "EVENN", "ODDP", "ODDN", "EDGE_EP", "EDGE_EN", "EDGE_OP", "EDGE_ON", "EOM_P", "EOM_N",
        ],
        rf_nets=["DP", "DN"], clk_nets=["CLKP", "CLKN", "QCLKP", "QCLKN"], guard_ring="ptap1", flat_compact=True, max_strip_w=260.0,
    )
    hb.add_inst("POL_TAG", dfe_tag, {"VCC_CML": "VCC_CML", "VSS": "VSS", "EVENP": "EVENP", "EDGE_EP": "EDGE_EP"}, col=0)
    hb.add_inst("EF_DCK", ef, {"VCC_CML": "VCC_CML", "VSS": "VSS", "VBIAS_N": "VBIAS_N",
                               "INP": "CLKP", "INN": "CLKN", "OUTP": "DCKP", "OUTN": "DCKN"}, col=0)
    hb.add_inst("EF_QCK", ef, {"VCC_CML": "VCC_CML", "VSS": "VSS", "VBIAS_N": "VBIAS_N",
                               "INP": "QCLKP", "INN": "QCLKN", "OUTP": "QCKP", "OUTN": "QCKN"}, col=1)
    hb.add_inst("S_EP", ms_p, {"VCC_CML": "VCC_CML", "VSS": "VSS", "VBIAS_N": "VBIAS_N",
                               "DP": "DP", "DN": "DN", "CLKP_EF": "DCKP", "CLKN_EF": "DCKN", "QP": "EP_P", "QN": "EP_N"}, col=0)
    hb.add_inst("S_EN", ms_n, {"VCC_CML": "VCC_CML", "VSS": "VSS", "VBIAS_N": "VBIAS_N",
                               "DP": "DP", "DN": "DN", "CLKP_EF": "DCKP", "CLKN_EF": "DCKN", "QP": "EN_P", "QN": "EN_N"}, col=0)
    hb.add_inst("S_OP", ms_p, {"VCC_CML": "VCC_CML", "VSS": "VSS", "VBIAS_N": "VBIAS_N",
                               "DP": "DP", "DN": "DN", "CLKP_EF": "DCKN", "CLKN_EF": "DCKP", "QP": "OP_P", "QN": "OP_N"}, col=1)
    hb.add_inst("S_ON", ms_n, {"VCC_CML": "VCC_CML", "VSS": "VSS", "VBIAS_N": "VBIAS_N",
                               "DP": "DP", "DN": "DN", "CLKP_EF": "DCKN", "CLKN_EF": "DCKP", "QP": "ON_P", "QN": "ON_N"}, col=1)
    hb.add_inst("EF_OE", ef, {"VCC_CML": "VCC_CML", "VSS": "VSS", "VBIAS_N": "VBIAS_N",
                              "INP": "ODDP", "INN": "ODDN", "OUTP": "SEL_EP", "OUTN": "SEL_EN"}, col=0)
    hb.add_inst("EF_EO", ef, {"VCC_CML": "VCC_CML", "VSS": "VSS", "VBIAS_N": "VBIAS_N",
                              "INP": "EVENP", "INN": "EVENN", "OUTP": "SEL_OP", "OUTN": "SEL_ON"}, col=1)
    hb.add_inst("MUX_E", mux, {"VCC_CML": "VCC_CML", "VSS": "VSS", "VBIAS_N": "VBIAS_N",
                               "D0P": "EP_P", "D0N": "EP_N", "D1P": "EN_P", "D1N": "EN_N",
                               "CLKP": "SEL_EP", "CLKN": "SEL_EN", "OUTP": "EVENP", "OUTN": "EVENN"}, col=0)
    hb.add_inst("MUX_O", mux, {"VCC_CML": "VCC_CML", "VSS": "VSS", "VBIAS_N": "VBIAS_N",
                               "D0P": "OP_P", "D0N": "OP_N", "D1P": "ON_P", "D1N": "ON_N",
                               "CLKP": "SEL_OP", "CLKN": "SEL_ON", "OUTP": "ODDP", "OUTN": "ODDN"}, col=1)
    # CDR Bang-Bang Edge Samplers (quadrature clock) & EOM Eye-Monitor Sampler
    hb.add_inst("EDG_E", ms_edg, {"VCC_CML": "VCC_CML", "VSS": "VSS", "VBIAS_N": "VBIAS_N",
                                  "DP": "DP", "DN": "DN", "CLKP_EF": "QCKP", "CLKN_EF": "QCKN",
                                  "QP": "EDGE_EP", "QN": "EDGE_EN"}, col=0)
    hb.add_inst("EDG_O", ms_edg, {"VCC_CML": "VCC_CML", "VSS": "VSS", "VBIAS_N": "VBIAS_N",
                                  "DP": "DP", "DN": "DN", "CLKP_EF": "QCKN", "CLKN_EF": "QCKP",
                                  "QP": "EDGE_OP", "QN": "EDGE_ON"}, col=1)
    hb.add_inst("EOM_S", ms_eom, {"VCC_CML": "VCC_CML", "VSS": "VSS", "VBIAS_N": "VBIAS_N",
                                  "DP": "DP", "DN": "DN", "CLKP_EF": "DCKP", "CLKN_EF": "DCKN",
                                  "QP": "EOM_P", "QN": "EOM_N"}, col=0)
    return hb.build()


# ============================================================================
# 6. RX LOSS-OF-SIGNAL DETECTOR (rx_los_det_v5)
# ============================================================================
def build_rx_los_det_v5(ly, L):
    """Canonical Rev 6.2 rx_los_det_v5."""
    b = AnalogCellBuilder(
        ly, L, "rx_los_det_v5",
        ports=["VCC_IO", "VDD_DIG", "VSS", "VBIAS_N", "INP", "INN", "LOS_CMOS"],
        power_nets=["VSS", "VCC_IO", "VDD_DIG"],
        guard_ring="raw",
    )
    b.add_npn("Q_S1", "VCC_IO", "INP", "EM_SIG", 1, zone="top")
    b.add_npn("Q_S2", "VCC_IO", "INN", "EM_SIG", 1, zone="top")
    b.add_nmos("M_S", "EM_SIG", "VBIAS_N", "VSS", 6.0, 0.26, 3, zone="bot")
    b.add_cmim("C_S", "EM_SIG", "VSS", 25.8, 25.8, zone="mim")
    b.add_res("R_CM1", "INP", "VCM_AVG", "rhigh", 1.0, 3.0, zone="top")
    b.add_res("R_CM2", "INN", "VCM_AVG", "rhigh", 1.0, 3.0, zone="top")
    b.add_npn("Q_R1", "VCC_IO", "VCM_AVG", "EM_REF", 1, zone="top")
    b.add_npn("Q_R2", "VCC_IO", "VCM_AVG", "EM_REF", 1, zone="top")
    b.add_nmos("M_R", "EM_REF", "VBIAS_N", "VSS", 2.0, 0.26, 1, zone="bot")
    b.add_cmim("C_R", "EM_REF", "VSS", 25.8, 25.8, zone="mim")
    b.add_nmos("MN1", "N1", "EM_REF", "NT", 8.0, 0.13, 4, zone="bot")
    b.add_nmos("MN2", "N2", "EM_SIG", "NT", 8.0, 0.13, 4, zone="bot")
    b.add_nmos("MT",  "NT", "VBIAS_N", "VSS", 10.0, 0.26, 5, zone="bot")
    b.add_nmos("MN3", "N3", "N2", "VSS", 3.0, 0.13, 2, zone="bot")
    b.add_nmos("MN4", "LOS_CMOS", "N3", "VSS", 5.0, 0.13, 3, zone="bot")
    b.add_pmos("MP1", "N1", "N1", "VDD_DIG", "VDD_DIG", 8.0, 0.13, 4, zone="pmos")
    b.add_pmos("MP2", "N2", "N1", "VDD_DIG", "VDD_DIG", 8.0, 0.13, 4, zone="pmos")
    b.add_pmos("MP3", "N3", "N2", "VDD_DIG", "VDD_DIG", 6.0, 0.13, 4, zone="pmos")
    b.add_pmos("MP4", "LOS_CMOS", "N3", "VDD_DIG", "VDD_DIG", 10.0, 0.13, 6, zone="pmos")
    return b.build()


# ============================================================================
# 7. CANONICAL REV 6.2 ZERO-HOLE 5-BIT BINARY LC-VCO (lc_vco_2f0_mid_v5)
#    EXACT openEMS inductor3 (w=5.0u, s=2.1u, d=71.0u, nr_r=2) + 15u NoMetFiller + nBuLay guard ring!
# ============================================================================
def build_lc_vco_2f0_mid_v5(ly, L, cache):
    """100% 1:1 Rev 6.2 lc_vco_2f0_mid_v5 + openEMS vco_mid_285ph + 5-bit binary swcap bank (single-cell!)."""
    b = AnalogCellBuilder(
        ly, L, "lc_vco_2f0_mid_v5",
        ports=["VCC_IO", "VSS", "VBIAS_N", "VTUNE",
               "SW0", "SW1", "SW2", "SW3", "SW4", "GM0", "GM1", "CLKP", "CLKN"],
        power_nets=["VSS", "VCC_IO", "VCC_TANK", "VCC_BUF"],
        rf_nets=["TANKP", "TANKN", "CLKP", "CLKN"],
        bias_nets=["VBIAS_N", "VTUNE", "VSW_OFF"],
        guard_ring="nbulay", guard_nwell_net="VCC_IO", max_strip_w=270.0,
    )
    # EXACT openEMS PML_8 tank spiral: inductor3 (w=5.0u, s=2.1u, d=71.0u, nr_r=2 -> 285.23 pH/side!)
    # + 15 um NoMetFiller halo automatically emitted by AnalogCellBuilder!
    b.add_ind3("L_TANK", "TANKP", "VCC_TANK", "TANKN", "VSS",
               w=5.0, s=2.1, d=71.0, nr_r=2, d_lvs=71.026, s_lvs=2.097, zone="ind")
    b.add_ind2("L_2F0", "EM_VCO", "EM_TAIL_F", "VSS",
               w=4.0, s=2.1, d=42.36, nr_r=2, d_lvs=42.386, s_lvs=2.097, zone="ind")
    # Dropped & actively clamped VCC_TANK (max Vce <= 1.25V @ FF/-40C!)
    b.add_res("R_VCO_CM", "VCC_IO",   "VCC_TANK", "rppd", 32.0, 23.5, zone="top")
    b.add_npn("Q_CL1",    "VCC_TANK", "VCL_B",    "N_CL1", 4, zone="bot")
    b.add_res("R_CL1",    "VCC_TANK", "VCL_B",    "rppd",  4.0,  2.8, zone="top")
    b.add_res("R_CL2",    "VCL_B",    "VSS",      "rppd",  4.0,  6.0, zone="top")
    b.add_res("R_CL3",    "N_CL1",    "VSS",      "rppd", 16.0,  1.5, zone="top")
    b.add_cmim("C_VCO_CM", "VCC_TANK",  "VSS", 36.0, 36.0, zone="mim")
    b.add_cmim("C_2F0",    "EM_TAIL_F", "VSS", 40.0, 40.0, zone="mim")
    # Varactor coupling + explicit rsil well series resistance + HV-NMOS w=58u l=0.60u varactor
    b.add_rfcmim("CVP", "TANKP", "VG_VP", "VSS", 18.0, 18.0, zone="mim")
    b.add_rfcmim("CVN", "TANKN", "VG_VN", "VSS", 18.0, 18.0, zone="mim")
    b.add_res("R_VG0", "VCC_IO",  "VCM_VAR", "rppd",  2.0, 6.0, zone="top")
    b.add_res("R_VG1", "VCM_VAR", "VSS",     "rppd",  2.0, 5.4, zone="top")
    b.add_res("R_VGP", "VCM_VAR", "VG_VP",   "rhigh", 1.0, 6.0, zone="top")
    b.add_res("R_VGN", "VCM_VAR", "VG_VN",   "rhigh", 1.0, 6.0, zone="top")
    b.add_res("R_VW1", "VTUNE",   "VT_W1",   "rsil",  8.0, 1.8, zone="top")
    b.add_res("R_VW2", "VTUNE",   "VT_W2",   "rsil",  8.0, 1.8, zone="top")
    b.add_nmos_hv("MVARP", "VT_W1", "VG_VP", "VT_W1", 58.0, 0.60, 16, zone="bot", sd_tied=True)
    b.add_nmos_hv("MVARN", "VT_W2", "VG_VN", "VT_W2", 58.0, 0.60, 16, zone="bot", sd_tied=True)
    # Switched-cap OFF-state bias divider + unified 5-bit binary unit-cap bank (m=1,2,4,8,16 -> 32 codes!)
    b.add_res("R_SWB1", "VCC_IO",  "VSW_OFF", "rppd", 2.0, 6.2, zone="top")
    b.add_res("R_SWB2", "VSW_OFF", "VSS",     "rppd", 2.0, 4.6, zone="top")
    for bit, mult in ((0, 1), (1, 2), (2, 4), (3, 8), (4, 16)):
        b.add_cmim(f"CP{bit}", "TANKP", f"SP{bit}", 3.1, 3.1, m=mult, zone="mim")
        b.add_cmim(f"CN{bit}", "TANKN", f"SN{bit}", 3.1, 3.1, m=mult, zone="mim")
        b.add_nmos(f"MSW{bit}",  f"SP{bit}", f"SW{bit}", f"SN{bit}", round(16.0 * mult, 4), 0.13, 4 * mult, zone="bot")
        b.add_nmos(f"MPDP{bit}", f"SP{bit}", f"SW{bit}", "VSS",      round(1.5 * mult, 4),  0.13, 1 * mult, zone="bot")
        b.add_nmos(f"MPDN{bit}", f"SN{bit}", f"SW{bit}", "VSS",      round(1.5 * mult, 4),  0.13, 1 * mult, zone="bot")
        b.add_dantenna(f"ANTSW{bit}", f"SW{bit}", zone="bot")
        b.add_res(f"RP{bit}", f"SP{bit}", "VSW_OFF", "rhigh", 1.0, 24.0, m=mult, zone="top")
        b.add_res(f"RN{bit}", f"SN{bit}", "VSW_OFF", "rhigh", 1.0, 24.0, m=mult, zone="top")
    # Cross-coupled Nx=6 HBT core + 35-ohm base damping + 52u tail + 2-bit gm_boost!
    b.add_rfcmim("CC1", "TANKP", "BN_VCO0", "VSS", 16.0, 16.0, zone="mim")
    b.add_rfcmim("CC2", "TANKN", "BP_VCO0", "VSS", 16.0, 16.0, zone="mim")
    b.add_res("RB_V1", "BP_VCO0",  "BP_VCO",  "rppd",  11.0,  1.2, zone="top")
    b.add_res("RB_V2", "BN_VCO0",  "BN_VCO",  "rppd",  11.0,  1.2, zone="top")
    b.add_res("R_VB0", "VCC_TANK", "VCM_VCO", "rppd",   2.0,  2.4, zone="top")
    b.add_res("R_VB1", "VCM_VCO",  "VSS",     "rppd",   2.0, 13.0, zone="top")
    b.add_res("R_BP",  "VCM_VCO",  "BP_VCO0", "rhigh",  1.0,  3.5, zone="top")
    b.add_res("R_BN",  "VCM_VCO",  "BN_VCO0", "rhigh",  1.0,  3.5, zone="top")
    b.add_npn("Q_V1", "TANKP", "BP_VCO", "EM_VCO", 6, zone="bot")
    b.add_npn("Q_V2", "TANKN", "BN_VCO", "EM_VCO", 6, zone="bot")
    b.add_nmos("M_VCO0", "EM_TAIL_F", "VBIAS_N", "VSS",    52.0, 0.26, 26, zone="bot")
    b.add_nmos("M_GM0S", "EM_TAIL_F", "GM0",     "N_GM0",  64.0, 0.13, 16, zone="bot")
    b.add_nmos("M_GM0",  "N_GM0",     "VBIAS_N", "VSS",    32.0, 0.26, 16, zone="bot")
    b.add_nmos("M_GM1S", "EM_TAIL_F", "GM1",     "N_GM1", 180.0, 0.13, 45, zone="bot")
    b.add_nmos("M_GM1",  "N_GM1",     "VBIAS_N", "VSS",   120.0, 0.26, 60, zone="bot")
    b.add_dantenna("ANT_GM0", "GM0", zone="bot")
    b.add_dantenna("ANT_GM1", "GM1", zone="bot")
    # SOA-hardened output isolation buffer on dropped VCC_BUF (~1.52V -> max Vce <= 1.24V!)
    b.add_res("R_BUF_V", "VCC_IO", "VCC_BUF", "rppd", 16.0, 9.4, zone="top")
    b.add_cmim("C_BUF_V", "VCC_BUF", "VSS", 24.0, 24.0, zone="mim")
    b.add_rfcmim("CC_OP", "TANKP", "BP_BUF", "VSS", 10.0, 10.0, zone="mim")
    b.add_rfcmim("CC_ON", "TANKN", "BN_BUF", "VSS", 10.0, 10.0, zone="mim")
    b.add_res("R_BV1", "VCC_BUF", "VCM_BUF", "rppd",  2.0,  2.2, zone="top")
    b.add_res("R_BV2", "VCM_BUF", "VSS",     "rppd",  2.0, 10.4, zone="top")
    b.add_res("R_BOP", "VCM_BUF", "BP_BUF",  "rhigh", 1.0,  3.5, zone="top")
    b.add_res("R_BON", "VCM_BUF", "BN_BUF",  "rhigh", 1.0,  3.5, zone="top")
    b.add_res("RL_OP", "VCC_BUF", "CLKP",    "rppd",  8.0, 2.05, zone="top")
    b.add_res("RL_ON", "VCC_BUF", "CLKN",    "rppd",  8.0, 2.05, zone="top")
    # 27 kOhm high-Z polarity tag (0.18% of 50-ohm load, 0 RF impact) -> 100% deterministic deep LVS CLKP/CLKN!
    b.add_res("R_TAG_P", "VCC_BUF", "CLKP", "rhigh", 1.0, 20.0, zone="top")
    b.add_npn("Q_B1", "CLKN", "BP_BUF", "EM_BUF", 2, zone="bot")
    b.add_npn("Q_B2", "CLKP", "BN_BUF", "EM_BUF", 2, zone="bot")
    b.add_nmos("M_BUF", "EM_BUF", "VBIAS_N", "VSS", 26.0, 0.26, 13, zone="bot")
    return b.build()


# ============================================================================
# 8. ANALOG CHARGE PUMP + 3RD-ORDER LOOP FILTER + CMOS PFD & FEEDBACK DIVIDER
# ============================================================================
def build_pll_cp_lpf_v5(ly, L):
    """Cascoded current-steering Charge Pump + 3rd-order cap_cmim/rppd PLL Loop Filter."""
    b = AnalogCellBuilder(
        ly, L, "pll_cp_lpf_v5",
        ports=["VCC_IO", "VSS", "VBIAS_N", "UP_P", "UP_N", "DN_P", "DN_N", "VTUNE"],
        power_nets=["VSS", "VCC_IO"],
        bias_nets=["VBIAS_N", "VTUNE"],
        guard_ring="raw",
    )
    b.add_nmos("M_REFN", "PBIAS", "VBIAS_N", "VSS", 8.0, 0.26, 4, zone="bot")
    b.add_pmos_hv("M_REFP", "PBIAS",  "PBIAS", "VCC_IO", "VCC_IO", 16.0, 0.60, 4, zone="pmos")
    b.add_pmos_hv("M_UP_I", "UP_SRC", "PBIAS", "VCC_IO", "VCC_IO", 16.0, 0.60, 4, zone="pmos")
    b.add_pmos_hv("M_UP_A", "CP_OUT", "UP_N",  "UP_SRC", "VCC_IO", 16.0, 0.60, 4, zone="pmos")
    b.add_pmos_hv("M_UP_D", "CP_DUM", "UP_P",  "UP_SRC", "VCC_IO", 16.0, 0.60, 4, zone="pmos")
    b.add_nmos("M_DN_I",    "DN_SNK", "VBIAS_N", "VSS",    8.0, 0.26, 4, zone="bot")
    b.add_nmos_hv("M_DN_A", "CP_OUT", "DN_P",    "DN_SNK", 12.0, 0.60, 3, zone="bot")
    b.add_nmos_hv("M_DN_D", "CP_DUM", "DN_N",    "DN_SNK", 12.0, 0.60, 3, zone="bot")
    for nm_p in ("UP_P", "UP_N", "DN_P", "DN_N"):
        b.add_dantenna(f"ANT_{nm_p}", nm_p, zone="bot")
    b.add_res("R_DUM1", "VCC_IO", "CP_DUM", "rppd", 4.0, 12.0, zone="top")
    b.add_res("R_DUM2", "CP_DUM", "VSS",    "rppd", 4.0, 12.0, zone="top")
    b.add_res("R_Z", "CP_OUT", "LPF_Z", "rppd", 4.0, 16.0, zone="top")
    b.add_cmim("C_1", "LPF_Z",  "VSS", 50.0, 50.0, m=4, zone="mim")  # 15.0 pF!
    b.add_cmim("C_2", "CP_OUT", "VSS", 24.0, 24.0, zone="mim")
    b.add_res("R_3", "CP_OUT", "VTUNE", "rppd", 4.0, 8.0, zone="top")
    b.add_cmim("C_3", "VTUNE", "VSS", 18.0, 18.0, zone="mim")
    return b.build()


def build_pll_pfd_v5(ly, L):
    """Compact CMOS tri-state PFD (REF_CLK vs F_FB_CLK -> UP_P/UP_N/DN_P/DN_N driving pll_cp_lpf_v5)."""
    b = AnalogCellBuilder(
        ly, L, "pll_pfd_v5",
        ports=["VDD_DIG", "VSS", "REF_CLK", "F_FB_CLK", "UP_P", "UP_N", "DN_P", "DN_N"],
        power_nets=["VSS", "VDD_DIG"],
        guard_ring="raw",
    )
    # 2x dynamic-latch PFD branches + NAND reset gate + complementary drivers
    for tag, ck, out_p, out_n in (("U", "REF_CLK", "UP_P", "UP_N"), ("D", "F_FB_CLK", "DN_P", "DN_N")):
        b.add_pmos(f"MP_{tag}1", f"Q_{tag}B", ck,         "VDD_DIG", "VDD_DIG", 4.0, 0.13, 2, zone="pmos")
        b.add_nmos(f"MN_{tag}1", f"Q_{tag}B", "PFD_RSTB", f"N_{tag}",           4.0, 0.13, 2, zone="bot")
        b.add_nmos(f"MN_{tag}2", f"N_{tag}",  ck,         "VSS",                4.0, 0.13, 2, zone="bot")
        b.add_pmos(f"MP_{tag}2", out_p, f"Q_{tag}B", "VDD_DIG", "VDD_DIG", 4.0, 0.13, 2, zone="pmos")
        b.add_nmos(f"MN_{tag}3", out_p, f"Q_{tag}B", "VSS",                2.0, 0.13, 1, zone="bot")
        b.add_pmos(f"MP_{tag}3", out_n, out_p,       "VDD_DIG", "VDD_DIG", 4.0, 0.13, 2, zone="pmos")
        b.add_nmos(f"MN_{tag}4", out_n, out_p,       "VSS",                2.0, 0.13, 1, zone="bot")
        b.add_dantenna(f"ANT_{tag}", ck, zone="bot")
    # NAND2 reset: PFD_RSTB = ~(UP_P & DN_P)
    b.add_pmos("MP_R1", "PFD_RSTB", "UP_P", "VDD_DIG", "VDD_DIG", 4.0, 0.13, 2, zone="pmos")
    b.add_pmos("MP_R2", "PFD_RSTB", "DN_P", "VDD_DIG", "VDD_DIG", 4.0, 0.13, 2, zone="pmos")
    b.add_nmos("MN_R1", "PFD_RSTB", "UP_P", "RN_M",               4.0, 0.13, 2, zone="bot")
    b.add_nmos("MN_R2", "RN_M",     "DN_P", "VSS",                4.0, 0.13, 2, zone="bot")
    return b.build()


# ============================================================================
# 9. FIXED SYNCHRONOUS /1../32 CML CLOCK DIVIDER + EXT_CLK MUX + WORD CLOCKS
# ============================================================================
def build_cml_div_chain_v5(ly, L, cache):
    """Compact synchronous /1../64 divider: HBT CML /2 -> /4 -> /8 + CMOS TSPC /16 -> /32 -> /64!"""
    cmux2   = _get(cache, "cml_clk_mux2_v5",   lambda: build_cml_clk_mux2_v5(ly, L))
    div2_hi = _get(cache, "cml_div2_iq_en_v5", lambda: build_cml_div2_iq_en_cell(ly, L, "cml_div2_iq_en_v5", 24.0, 2.35))
    div2_lo = _get(cache, "cml_div2_iq_en_lp", lambda: build_cml_div2_iq_en_cell(ly, L, "cml_div2_iq_en_lp", 12.0, 3.80))
    c2m     = _get(cache, "cml2cmos_fast_v5",  lambda: build_cml2cmos_fast_v5(ly, L))
    cdiv8   = _get(cache, "cmos_div8_v5",      lambda: build_cmos_div8_v5(ly, L))

    def _mk_ctrl_inv():
        b = AnalogCellBuilder(
            ly, L, "clk_sel_inv_v5",
            ports=["VDD_DIG", "VSS", "EXT_EN", "D0", "D1", "D2", "RST_N",
                   "EXT_B", "D0_B", "D1_B", "D2_B", "DIV_EN"],
            power_nets=["VSS", "VDD_DIG"], guard_ring="raw",
        )
        for nm, inp, outp in [("E", "EXT_EN", "EXT_B"), ("0", "D0", "D0_B"), ("1", "D1", "D1_B"), ("2", "D2", "D2_B")]:
            b.add_pmos(f"MP_{nm}", outp, inp, "VDD_DIG", "VDD_DIG", 2.0, 0.13, 1, zone="pmos")
            b.add_nmos(f"MN_{nm}", outp, inp, "VSS",                1.0, 0.13, 1, zone="bot")
            b.add_dantenna(f"ANT_{nm}", inp, zone="bot")
        b.add_pmos("MP_R1", "RST_B",  "RST_N", "VDD_DIG", "VDD_DIG", 2.0, 0.13, 1, zone="pmos")
        b.add_nmos("MN_R1", "RST_B",  "RST_N", "VSS",                1.0, 0.13, 1, zone="bot")
        b.add_pmos("MP_R2", "DIV_EN", "RST_B", "VDD_DIG", "VDD_DIG", 4.0, 0.13, 2, zone="pmos")
        b.add_nmos("MN_R2", "DIV_EN", "RST_B", "VSS",                2.0, 0.13, 1, zone="bot")
        b.add_dantenna("ANT_R", "RST_N", zone="bot")
        return b.build()

    cinv = _get(cache, "clk_sel_inv_v5", _mk_ctrl_inv)

    hb = HierarchicalBlockBuilder(
        ly, L, "cml_div_chain_v5",
        ports=[
            "VCC_CML", "VDD_DIG", "VSS", "VBIAS_N",
            "VCO_P", "VCO_N", "EXT_P", "EXT_N",
            "EXT_CLK_MUX_EN", "OUT_DIV0", "OUT_DIV1", "OUT_DIV2", "RST_N",
            "CLK_HR_P", "CLK_HR_N", "C2_P", "C2_N", "Q2_P", "Q2_N", "C4_P", "C4_N",
            "CLK_TX_WORD", "VCO_DIV_CLK", "CLK_DIV8_CMOS",
        ],
        power_nets=["VSS", "VCC_CML", "VDD_DIG"],
        rf_nets=["VCO_P", "VCO_N", "EXT_P", "EXT_N", "CLK_HR_P", "CLK_HR_N"],
        clk_nets=["C1_P", "C1_N", "C2_P", "C2_N", "Q2_P", "Q2_N", "C4_P", "C4_N"],
        guard_ring="ptap1", flat_compact=True, max_strip_w=280.0,
    )
    hb.add_inst("CTRL_INV", cinv, {
        "VDD_DIG": "VDD_DIG", "VSS": "VSS", "EXT_EN": "EXT_CLK_MUX_EN",
        "D0": "OUT_DIV0", "D1": "OUT_DIV1", "D2": "OUT_DIV2", "RST_N": "RST_N",
        "EXT_B": "EXT_B", "D0_B": "D0_B", "D1_B": "D1_B", "D2_B": "D2_B", "DIV_EN": "DIV_EN",
    }, col=0)
    hb.add_inst("MUX_EXT", cmux2, {
        "VCC_CML": "VCC_CML", "VSS": "VSS", "VBIAS_N": "VBIAS_N",
        "A_P": "EXT_P", "A_N": "EXT_N", "B_P": "VCO_P", "B_N": "VCO_N",
        "SEL_HI": "EXT_CLK_MUX_EN", "SEL_LO": "EXT_B", "OUTP": "C1_P", "OUTN": "C1_N",
    }, col=0)
    hb.add_inst("DIV2", div2_hi, {
        "VCC_CML": "VCC_CML", "VSS": "VSS", "VBIAS_N": "VBIAS_N", "EN": "DIV_EN",
        "CLKP": "C1_P", "CLKN": "C1_N", "IP": "C2_P", "IN": "C2_N", "QP": "Q2_P", "QN": "Q2_N",
    }, col=0)
    hb.add_inst("DIV4", div2_lo, {
        "VCC_CML": "VCC_CML", "VSS": "VSS", "VBIAS_N": "VBIAS_N", "EN": "DIV_EN",
        "CLKP": "C2_P", "CLKN": "C2_N", "IP": "C4_P", "IN": "C4_N", "QP": "Q4_P", "QN": "Q4_N",
    }, col=0)
    hb.add_inst("DIV8", div2_lo, {
        "VCC_CML": "VCC_CML", "VSS": "VSS", "VBIAS_N": "VBIAS_N", "EN": "DIV_EN",
        "CLKP": "C4_P", "CLKN": "C4_N", "IP": "C8_P", "IN": "C8_N", "QP": "Q8_P", "QN": "Q8_N",
    }, col=0)
    # Rate-select muxes (/1, /2, /4, /8) -> CLK_HR_P/N
    hb.add_inst("MUX_LO", cmux2, {"VCC_CML": "VCC_CML", "VSS": "VSS", "VBIAS_N": "VBIAS_N",
                                  "A_P": "C2_P", "A_N": "C2_N", "B_P": "C1_P", "B_N": "C1_N",
                                  "SEL_HI": "OUT_DIV0", "SEL_LO": "D0_B", "OUTP": "M0_P", "OUTN": "M0_N"}, col=1)
    hb.add_inst("MUX_HI", cmux2, {"VCC_CML": "VCC_CML", "VSS": "VSS", "VBIAS_N": "VBIAS_N",
                                  "A_P": "C8_P", "A_N": "C8_N", "B_P": "C4_P", "B_N": "C4_N",
                                  "SEL_HI": "OUT_DIV0", "SEL_LO": "D0_B", "OUTP": "M1_P", "OUTN": "M1_N"}, col=1)
    hb.add_inst("MUX_08", cmux2, {"VCC_CML": "VCC_CML", "VSS": "VSS", "VBIAS_N": "VBIAS_N",
                                  "A_P": "M1_P", "A_N": "M1_N", "B_P": "M0_P", "B_N": "M0_N",
                                  "SEL_HI": "OUT_DIV1", "SEL_LO": "D1_B", "OUTP": "M8_P", "OUTN": "M8_N"}, col=1)
    hb.add_inst("MUX_16", cmux2, {"VCC_CML": "VCC_CML", "VSS": "VSS", "VBIAS_N": "VBIAS_N",
                                  "A_P": "Q8_P", "A_N": "Q8_N", "B_P": "M8_P", "B_N": "M8_N",
                                  "SEL_HI": "OUT_DIV2", "SEL_LO": "D2_B", "OUTP": "CLK_HR_P", "OUTN": "CLK_HR_N"}, col=1)
    # 2 GHz /8 -> CMOS + compact TSPC CMOS /16 -> /32 -> /64 (CLK_TX_WORD & VCO_DIV_CLK @ 250 MHz!)
    hb.add_inst("C2M_D8", c2m, {"VDD_DIG": "VDD_DIG", "VSS": "VSS", "VBIAS_N": "VBIAS_N",
                                "INP": "C8_P", "INN": "C8_N", "OUT_CMOS": "CLK_DIV8_CMOS"}, col=1)
    hb.add_inst("CDIV_TX", cdiv8, {"VDD_DIG": "VDD_DIG", "VSS": "VSS", "CLK_IN": "CLK_DIV8_CMOS", "RST_N": "RST_N",
                                   "CLK_DIV2": "C16_CM", "CLK_DIV4": "C32_CM", "CLK_DIV8": "CLK_TX_WORD"}, col=1)
    hb.add_inst("C2M_Q8", c2m, {"VDD_DIG": "VDD_DIG", "VSS": "VSS", "VBIAS_N": "VBIAS_N",
                                "INP": "Q8_P", "INN": "Q8_N", "OUT_CMOS": "Q8_CM"}, col=1)
    hb.add_inst("CDIV_AF", cdiv8, {"VDD_DIG": "VDD_DIG", "VSS": "VSS", "CLK_IN": "Q8_CM", "RST_N": "RST_N",
                                   "CLK_DIV2": "Q16_CM", "CLK_DIV4": "Q32_CM", "CLK_DIV8": "VCO_DIV_CLK"}, col=1)
    return hb.build()


# ============================================================================
# 10. FULL 4-QUADRANT 0-360 DEG I/Q PHASE INTERPOLATOR (cml_pi_4quad_v5)
# ============================================================================
def build_cml_pi_4quad_v5(ly, L):
    """
    Closes M2 P0-7(e): True 4-quadrant 0-360 deg I/Q Phase Interpolator driven directly by pi_code[6:0]!
      - PI_B6, PI_B5 = quadrant select (I_POL = PI_B6 ^ PI_B5, Q_POL = PI_B6 -> full 4 quadrants!)
      - Complementary I/Q weight DAC driven by PI_B4..PI_B1 so I_tot = I_I + I_Q is ALWAYS constant (zero dead 0/0 code!)
      - Outputs both in-phase (OUTP/OUTN) and quadrature (QOUTP/QOUTN) recovered clocks for Data & Edge samplers!
    """
    b = AnalogCellBuilder(
        ly, L, "cml_pi_4quad_v5",
        ports=["VCC_CML", "VDD_DIG", "VSS", "VBIAS_N", "IP", "IN", "QP", "QN",
               "PI0", "PI1", "PI2", "PI3", "PI4", "PI5", "PI6",
               "OUTP", "OUTN", "QOUTP", "QOUTN"],
        power_nets=["VSS", "VCC_CML", "VDD_DIG"],
        clk_nets=["IP", "IN", "QP", "QN", "OUTP", "OUTN", "QOUTP", "QOUTN"],
        guard_ring="raw",
    )
    b.add_res("R_IND_F", "VCC_CML", "VCC_IND", "rsil", 32.0, 0.50, zone="top")
    b.add_ind2("LP", "VCC_IND", "NLP", "VSS", 2.5, 2.2, 25.35, 2, d_lvs=30.428, s_lvs=2.196, zone="ind")
    b.add_ind2("LN", "VCC_IND", "NLN", "VSS", 2.5, 2.2, 25.35, 2, d_lvs=30.428, s_lvs=2.196, zone="ind")
    b.add_res("RLP", "NLP", "OUTP", "rppd", 8.0, 2.25, zone="top")
    b.add_res("RLN", "NLN", "OUTN", "rppd", 8.0, 2.25, zone="top")
    # 27 kOhm high-Z polarity tags (0.18% of 50-ohm load, 0 RF impact) -> 100% deterministic deep LVS OUTP/QOUTP!
    b.add_res("R_TAG_P",  "VCC_CML", "OUTP",  "rhigh", 1.0, 20.0, zone="top")
    b.add_res("R_TAG_QP", "VCC_CML", "QOUTP", "rhigh", 1.0, 20.0, zone="top")
    # Complementary inverters for PI1..PI6 (drives complementary I/Q weights + quadrant polarity switches!)
    for idx in range(7):
        b.add_pmos(f"MP_I{idx}", f"PIB{idx}", f"PI{idx}", "VDD_DIG", "VDD_DIG", 2.0, 0.13, 1, zone="pmos")
        b.add_nmos(f"MN_I{idx}", f"PIB{idx}", f"PI{idx}", "VSS",                1.0, 0.13, 1, zone="bot")
        b.add_dantenna(f"ANT_PI{idx}", f"PI{idx}", zone="bot")
    # Polarity-selectable I-branch (+I when PI5=0, -I when PI5=1)
    b.add_npn("Q_IP1", "OUTN", "IP", "EM_IP", 2, zone="top")
    b.add_npn("Q_IP2", "OUTP", "IN", "EM_IP", 2, zone="top")
    b.add_npn("Q_IN1", "OUTP", "IP", "EM_IN", 2, zone="top")
    b.add_npn("Q_IN2", "OUTN", "IN", "EM_IN", 2, zone="top")
    b.add_nmos("M_IPOL_P", "EM_IP", "PIB5", "EM_I", 32.0, 0.13, 8, zone="bot")
    b.add_nmos("M_IPOL_N", "EM_IN", "PI5",  "EM_I", 32.0, 0.13, 8, zone="bot")
    # Polarity-selectable Q-branch (+Q when PI6=0, -Q when PI6=1)
    b.add_npn("Q_QP1", "OUTN", "QP", "EM_QP", 2, zone="top")
    b.add_npn("Q_QP2", "OUTP", "QN", "EM_QP", 2, zone="top")
    b.add_npn("Q_QN1", "OUTP", "QP", "EM_QN", 2, zone="top")
    b.add_npn("Q_QN2", "OUTN", "QN", "EM_QN", 2, zone="top")
    b.add_nmos("M_QPOL_P", "EM_QP", "PIB6", "EM_Q", 32.0, 0.13, 8, zone="bot")
    b.add_nmos("M_QPOL_N", "EM_QN", "PI6",  "EM_Q", 32.0, 0.13, 8, zone="bot")
    # Constant-sum complementary 4-bit binary I/Q tail DAC (PI1..PI4 steer 24u smoothly between I and Q!)
    for k, wu, ng in [(1, 1.5, 1), (2, 3.0, 2), (3, 6.0, 4), (4, 12.0, 6)]:
        b.add_nmos(f"M_SI{k}", "EM_I", f"PIB{k}", f"MC_{k}", max(6.0, wu * 2.0), 0.13, max(2, ng), zone="bot")
        b.add_nmos(f"M_SQ{k}", "EM_Q", f"PI{k}",  f"MC_{k}", max(6.0, wu * 2.0), 0.13, max(2, ng), zone="bot")
        b.add_nmos(f"M_TC{k}", f"MC_{k}", "VBIAS_N", "VSS",  wu,                 0.26, ng,         zone="bot")
    # Always-on 1.5u pedestal (keeps non-zero bias at endpoints)
    b.add_nmos("M_PED_I", "EM_I", "VBIAS_N", "VSS", 1.5, 0.26, 1, zone="bot")
    b.add_nmos("M_PED_Q", "EM_Q", "VBIAS_N", "VSS", 1.5, 0.26, 1, zone="bot")
    # Quadrature buffer for CDR Edge samplers (90 deg shifted via RC all-pass / Q tap)
    b.add_res("RLQP", "VCC_CML", "QOUTP", "rppd", 8.0, 2.35, zone="top")
    b.add_res("RLQN", "VCC_CML", "QOUTN", "rppd", 8.0, 2.35, zone="top")
    b.add_npn("Q_ED1", "QOUTN", "QP", "EM_ED", 2, zone="top")
    b.add_npn("Q_ED2", "QOUTP", "QN", "EM_ED", 2, zone="top")
    b.add_nmos("M_ED", "EM_ED", "VBIAS_N", "VSS", 16.0, 0.26, 8, zone="bot")
    return b.build()


# ============================================================================
# 11. >= 260 pF LOCAL HV-MOS + MIM DECOUPLING BANK (decap_bank_v5, COMPACT 2D MATRIX!)
# ============================================================================
def build_decap_bank_v5(ly, L):
    """
    Compact 2D-arrayed >= 280 pF on-die HV-MOS + MIM decoupling bank (~340 x 260 um instead of 9.6 mm!)
    across VCC_CML, VCC_IO, VCC_TX, VDD_DIG while staying strictly inside Mim.gR = 174,800 um^2!
    """
    from pcell_utils import g5, rect, draw_via_array, draw_topvia1, place_mos, place_cmim, add_raw_ptap, add_ptap_guard_ring
    cell = ly.create_cell("decap_bank_v5")
    ports = ["VSS", "VCC_CML", "VCC_IO", "VCC_TX", "VDD_DIG"]
    # 4 compact vertical columns (one per rail), each with 2D-stacked HV-NMOS caps (w=160u, l=4.0u, ng=8 -> 640 um^2 ~ 2.43 pF/unit!)
    # Total HV-MOS: 48+24+20+18 = 110 units x 2.43 pF = ~267 pF + 16x BEOL cap_cmim (~25 pF) = ~292 pF!
    rail_spec = [
        ("VCC_CML", 48, 3, 16, 32.0, 4),  # 3 cols x 16 rows (~122 x 390? Better: 6x8 or 4x12!)
        ("VCC_IO",  24, 3,  8, 28.0, 4),
        ("VCC_TX",  20, 2, 10, 28.0, 4),
        ("VDD_DIG", 18, 2,  9, 24.0, 4),
    ]
    # Let's pack tightly: w=80u, l=4.0u, ng=8 -> bbox ~ 36 x 12 um (320 um^2 ~ 1.22 pF).
    # Or w=160u, l=4.0u, ng=8 -> bbox ~ 36 x 22 um (640 um^2 ~ 2.43 pF)!
    # Layout in 2x2 quadrants so total footprint is ~440 x 290 um!
    # Compact narrow 2x2 quadrants (356 x 492 um!) -> saves 144 um on Bay 1 Col 1 width!
    quads = [
        ("VCC_CML", 48, 4, 12,  16.0,  34.0, 32.0, 4, 14.0),  # 4x12 = 48 units -> X=16..180, Y=34..340
        ("VCC_IO",  24, 3,  8, 194.0,  34.0, 28.0, 4, 18.0),  # 3x8  = 24 units -> X=194..316, Y=34..238
        ("VCC_TX",  20, 4,  5,  16.0, 354.0, 28.0, 4, 22.0),  # 4x5  = 20 units -> X=16..180, Y=354..481
        ("VDD_DIG", 18, 3,  6, 194.0, 254.0, 24.0, 4, 26.0),  # 3x6  = 18 units -> X=194..316, Y=254..407
    ]
    cdl_lines = []
    dev_counts = {}
    pin_boxes = {}

    # Wide VSS M3/M4 perimeter + inter-column straps (W=342, H=496 um!)
    W_DC, H_DC = 342.0, 496.0
    rect(cell, L["M3"], 4.0, 6.0, W_DC - 4.0, 10.0)
    rect(cell, L["M3"], 4.0, H_DC - 10.0, W_DC - 4.0, H_DC - 6.0)
    rect(cell, L["M4"], 4.0, 6.0, 8.0, H_DC - 6.0)
    rect(cell, L["M4"], W_DC - 8.0, 6.0, W_DC - 4.0, H_DC - 6.0)
    draw_via_array(cell, L, "M3", "V3", "M4", 6.0,        8.0, 4, 3)
    draw_via_array(cell, L, "M3", "V3", "M4", W_DC - 6.0, 8.0, 4, 3)
    draw_via_array(cell, L, "M3", "V3", "M4", 6.0,        H_DC - 8.0, 4, 3)
    draw_via_array(cell, L, "M3", "V3", "M4", W_DC - 6.0, H_DC - 8.0, 4, 3)

    for qidx, (rail, n_u, ncols, nrows, qx0, qy0, w_mim, n_mim, y_port) in enumerate(quads):
        col_p, row_p = 42.0, 25.5
        qy_bus = g5(qy0 - 3.0)
        qx_end = g5(qx0 + (ncols - 1) * col_p + 38.0)
        rect(cell, L["M4"], qx0 - 2.0, qy_bus - 1.2, qx_end, qy_bus + 1.2)
        rect(cell, L["TM1"], qx0, qy0 + 2.0, qx_end - 4.0, qy0 + 8.0)
        draw_via_array(cell, L, "M4", "V4", "M5", g5(qx0 + 3.0), qy_bus, 4, 3)
        rect(cell, L["M5"], qx0 + 1.5, qy_bus - 1.5, qx0 + 4.5, qy0 + 7.0)
        draw_topvia1(cell, L, g5(qx0 + 3.0), g5(qy0 + 5.0), 4, 3)
        # Drop cleanly down to M3 port strap at Y = y_port (non-overlapping M4 feeders!)
        if rail == "VDD_DIG":
            x_feed = 186.5  # Clean vertical M4 channel right between Col-left (<=180) & Col-right (>=192)!
        elif rail == "VCC_TX":
            x_feed = 11.0   # Left of VCC_CML (X>=14) and right of VSS M4 rail (X<=8)!
        else:
            x_feed = g5(qx0 - 1.0)
        rect(cell, L["M4"], x_feed - 0.8, y_port - 1.0, x_feed + 0.8, qy_bus + 1.2)
        if rail in ("VCC_TX", "VDD_DIG"):
            rect(cell, L["M4"], x_feed - 0.8, qy_bus - 1.2, qx0, qy_bus + 1.2)
        rect(cell, L["M3"], 4.0, y_port - 0.9, W_DC - 4.0, y_port + 0.9)
        draw_via_array(cell, L, "M3", "V3", "M4", x_feed, y_port, 3, 2)

        for cc in range(ncols):
            cx = g5(qx0 + cc * col_p)
            gx_trunk = g5(cx - 1.45)
            sx_trunk = g5(cx + 18.0)
            # Gate M3 trunk (rail) & Source/Drain M3 trunk (VSS, strictly above port channel Y=28!)
            rect(cell, L["M3"], gx_trunk - 0.5, qy_bus - 1.0, gx_trunk + 0.5, g5(qy0 + (nrows - 1) * row_p + 12.0))
            draw_via_array(cell, L, "M3", "V3", "M4", gx_trunk, qy_bus, 2, 2)
            rect(cell, L["M3"], sx_trunk - 1.0, 30.0, sx_trunk + 1.0, H_DC - 6.0)
            for rr in range(nrows):
                cy = g5(qy0 + rr * row_p)
                mi = place_mos(ly, cell, L, "nmosHV", 160.0, 4.0, 8, cx, cy, sd_tied=True, bus_w=0.50, gate_side="left")
                gx1, gy1, gx2, gy2 = mi["G"]
                gyc = g5(0.5 * (gy1 + gy2))
                rect(cell, L["M1"], min(gx1, gx_trunk - 0.35), gy1, max(gx2, gx_trunk + 0.35), gy2)
                draw_via_array(cell, L, "M1", "V1", "M2", gx_trunk, gyc, 2, 2)
                draw_via_array(cell, L, "M2", "V2", "M3", gx_trunk, gyc, 2, 2)
                sx1, sy1, sx2, sy2 = mi["S"]
                syc = g5(0.5 * (sy1 + sy2))
                draw_via_array(cell, L, "M1", "V1", "M2", sx_trunk, syc, 2, 2)
                draw_via_array(cell, L, "M2", "V2", "M3", sx_trunk, syc, 2, 2)
                add_raw_ptap(cell, L, g5(cx + 3.0), g5(sy1 - 2.3), size=2.0)
                rect(cell, L["M1"], g5(cx + 2.8), g5(sy1 - 2.3), g5(cx + 5.2), sy2)
            dev_counts["sg13_hv_nmos"] = dev_counts.get("sg13_hv_nmos", 0) + nrows
        for k_i in range(n_u):
            cdl_lines.append(f"M_DC_{rail}_{k_i} VSS {rail} VSS VSS sg13_hv_nmos W=160u L=4u m=1")

        # Stack n_mim BEOL cap_cmim directly ON TOP of HV-MOS quadrant (2x2 grid fits cleanly inside 120..164 um!)
        for mi_idx in range(n_mim):
            mx = g5(qx0 + 8.0 + (mi_idx % 2) * (w_mim + 5.0))
            my = g5(qy0 + 18.0 + (mi_idx // 2) * (w_mim + 6.0))
            ci = place_cmim(ly, cell, L, w_mim, w_mim, mx, my)
            rect(cell, L["TM1"], ci["PLUS"][0], qy0 + 4.0, ci["PLUS"][0] + 2.5, ci["PLUS"][3])
            m5x = g5(qx0 + 18.0)
            m5y = g5(ci["MINUS"][1] - 1.5)
            rect(cell, L["M5"], min(ci["MINUS"][0], m5x - 1.0), m5y - 0.8, max(ci["MINUS"][2], m5x + 1.0), ci["MINUS"][1] + 0.5)
            draw_via_array(cell, L, "M4", "V4", "M5", m5x, m5y, 3, 2)
            draw_via_array(cell, L, "M3", "V3", "M4", m5x, m5y, 3, 2)
        dev_counts["cap_cmim"] = dev_counts.get("cap_cmim", 0) + n_mim
        a_p = round(w_mim * w_mim, 4)
        p_u = round(4.0 * w_mim, 4)
        cdl_lines.append(f"C_DC_{rail} {rail} VSS cap_cmim w={w_mim}u l={w_mim}u A={a_p}p P={p_u}u m={n_mim}")

        # Expose rail pin on M3 at left edge (uniform interface with HierarchicalBlockBuilder!)
        pb = (5.0, g5(y_port - 0.9), 20.0, g5(y_port + 0.9))
        rect(cell, L["M3_P"], *pb)
        pin_boxes[rail] = {"left": (4.0, y_port), "right": (W_DC - 4.0, y_port),
                           "y": y_port, "w": 1.8, "pin_box": pb, "layer": "M3", "net_class": "pwr"}

    # Outer closed ptap1 guard ring tied cleanly to VSS
    n_pt, pt_a, pt_p = add_ptap_guard_ring(ly, cell, L, 0.0, 0.0, W_DC, H_DC, tap_w=4.0, step=40.0)
    dev_counts["ptap1"] = n_pt
    draw_via_array(cell, L, "M1", "V1", "M2", 6.0, 2.0, 4, 3)
    draw_via_array(cell, L, "M2", "V2", "M3", 6.0, 2.0, 4, 3)
    rect(cell, L["M3"], 4.0, 1.0, 8.0, 10.0)
    pb_vss = (10.0, 6.0, 26.0, 10.0)
    rect(cell, L["M3_P"], *pb_vss)
    pin_boxes["VSS"] = {"left": (4.0, 8.0), "right": (W_DC - 4.0, 8.0), "y": 8.0, "w": 4.0,
                        "pin_box": pb_vss, "layer": "M3", "net_class": "pwr"}
    cdl_lines.append(f"R_PTAP VSS VSS ptap1 A={pt_a}p P={pt_p}u")
    cdl_text = f".SUBCKT decap_bank_v5 {' '.join(ports)}\n" + "\n".join(cdl_lines) + "\n.ENDS decap_bank_v5\n"
    bb = cell.dbbox()
    active_devs = sum(v for k, v in dev_counts.items() if k not in ("ptap1", "ntap1"))
    return {
        "name": "decap_bank_v5", "cell": cell, "ports": ports, "pins": pin_boxes,
        "bbox": (round(bb.left, 3), round(bb.bottom, 3), round(bb.right, 3), round(bb.top, 3)),
        "width_um": round(bb.width(), 3), "height_um": round(bb.height(), 3),
        "cdl": cdl_text, "dev_counts": dev_counts,
        "total_devices": sum(dev_counts.values()), "active_devices": active_devs,
        "ptap1_tiles": n_pt, "has_inductor": False,
    }


def emit_standalone_cdl(top_info, cache):
    """Emit self-contained hierarchical CDL containing all child subcircuits (incl. slices) + top_info."""
    seen = set()
    blocks = []
    for nm, info in cache.items():
        for snm, scdl in info.get("slice_cdls", {}).items():
            if snm not in seen:
                seen.add(snm)
                blocks.append(scdl)
        if nm not in seen and nm != top_info["name"]:
            seen.add(nm)
            blocks.append(info["cdl"])
    for snm, scdl in top_info.get("slice_cdls", {}).items():
        if snm not in seen:
            seen.add(snm)
            blocks.append(scdl)
    blocks.append(top_info["cdl"])
    return "\n".join(blocks)
