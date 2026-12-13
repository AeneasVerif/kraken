#!/usr/bin/env python3
"""
Rev 6.2 Canonical SG13G2 BiCMOS Analog Primitive Subcells for SiGeLink-Ultra.
100% transistor-exact 1:1 sync to spice/canonical_params.json (`Rev 6.2-pml8-rlck`),
flattened to single-level compact AnalogCellBuilder primitives (no redundant nested spines!)
so sg13g2_serdes_analog_core achieves ~1.2 x 1.7 mm (~2.0 mm^2) with 0 DRC/Ant & Strict LVS!
"""
import sys
from pathlib import Path
sys.path.insert(0, str(Path(__file__).resolve().parent))

from analog_engine import AnalogCellBuilder


def build_bias_gen_v5(ly, L):
    """Canonical Rev 6.2 Widlar PTAT Delta-Vbe bias_gen_v5 (2.6%/V) + current-mode IBIAS_P output."""
    b = AnalogCellBuilder(
        ly, L, "bias_gen_v5",
        ports=["VCC_IO", "VSS", "VBIAS_N", "VCAS_IO", "IBIAS_P"],
        power_nets=["VSS", "VCC_IO"], bias_nets=["VBIAS_N", "VCAS_IO", "IBIAS_P"],
        guard_ring="ptap1",
    )
    b.add_pmos_hv("MP1", "N_C1",    "IBIAS_P", "VCC_IO", "VCC_IO", 120.0, 1.0, 24, zone="pmos")
    b.add_pmos_hv("MP2", "IBIAS_P", "IBIAS_P", "VCC_IO", "VCC_IO", 120.0, 1.0, 24, zone="pmos")
    b.add_pmos_hv("MP3", "VBIAS_N", "IBIAS_P", "VCC_IO", "VCC_IO", 720.0, 1.0, 96, zone="pmos")
    b.add_npn("Q1", "N_C1",    "N_C1", "VSS", 1, zone="bot")
    b.add_npn("Q2", "IBIAS_P", "N_C1", "E2",  8, zone="bot")
    b.add_res("R_PTAT", "E2",     "VSS",     "rppd",  4.0,  3.0, zone="top")
    b.add_res("R_SU",   "VCC_IO", "N_ST",    "rhigh", 1.0, 60.0, zone="top")
    b.add_nmos("MS_OFF",    "N_ST",    "VBIAS_N", "VSS",  8.0, 0.26, 4, zone="bot")
    b.add_nmos_hv("MS_INJ", "IBIAS_P", "N_ST",    "VSS",  4.0, 0.60, 2, zone="bot")
    b.add_nmos("MREF",      "VBIAS_N", "VBIAS_N", "VSS", 16.0, 0.26, 8, zone="bot")
    b.add_cmim("C_BN", "VBIAS_N", "VSS", 16.0, 16.0, zone="mim")
    b.add_res("RC1", "VCC_IO",  "VCAS_IO", "rppd", 4.0,  2.1, zone="top")
    b.add_res("RC2", "VCAS_IO", "VSS",     "rppd", 4.0, 10.3, zone="top")
    b.add_cmim("C_CAS", "VCAS_IO", "VSS", 18.2, 18.2, zone="mim")
    return b.build()


def build_local_bias_rx_v5(ly, L):
    """Current-mode bias receiver: PMOS mirror from IBIAS_P into local diode NMOS sharing block VSS."""
    b = AnalogCellBuilder(
        ly, L, "local_bias_rx_v5",
        ports=["VCC_IO", "VSS", "IBIAS_P", "VBIAS_N"],
        power_nets=["VSS", "VCC_IO"], bias_nets=["IBIAS_P", "VBIAS_N"], guard_ring="raw",
    )
    b.add_pmos_hv("MP_RX", "VBIAS_N", "IBIAS_P", "VCC_IO", "VCC_IO", 180.0, 1.0, 24, zone="pmos")
    b.add_nmos("MN_REF",   "VBIAS_N", "VBIAS_N", "VSS",                4.0, 0.26, 2, zone="bot")
    b.add_cmim("C_LOC",    "VBIAS_N", "VSS", 8.0, 8.0, zone="mim")
    b.add_dantenna("ANT_IB", "IBIAS_P", zone="bot")
    return b.build()


def _add_lvl_shifter(b, pfx, vcc, vdd, inp, out_hi, out_b):
    b.add_pmos(f"{pfx}_MPIV", f"{pfx}_IB", inp,   vdd, vdd,  4.0, 0.13, 2, zone="pmos")
    b.add_nmos(f"{pfx}_MNIV", f"{pfx}_IB", inp,   "VSS",     2.0, 0.13, 1, zone="bot")
    b.add_nmos_hv(f"{pfx}_MNA", out_b,  inp,        "VSS",  36.0, 0.60, 6, zone="bot")
    b.add_nmos_hv(f"{pfx}_MNB", out_hi, f"{pfx}_IB","VSS",  36.0, 0.60, 6, zone="bot")
    b.add_pmos_hv(f"{pfx}_MPA", out_b,  out_hi, vcc, vcc,    2.0, 1.80, 1, zone="pmos")
    b.add_pmos_hv(f"{pfx}_MPB", out_hi, out_b,  vcc, vcc,    2.0, 1.80, 1, zone="pmos")
    b.add_dantenna(f"{pfx}_ANT", inp, zone="bot")


def _add_ef_devices(b, pfx, vcc, vbias, inp, inn, outp, outn, en=None):
    b.add_res(f"{pfx}_RD",   vcc,          f"{pfx}_VC",  "rppd", 16.0, 0.90, zone="top")
    b.add_res(f"{pfx}_RBP",  inp,          f"{pfx}_BP",  "rppd",  8.0, 1.20, zone="top")
    b.add_res(f"{pfx}_RBN",  inn,          f"{pfx}_BN",  "rppd",  8.0, 1.20, zone="top")
    b.add_res(f"{pfx}_REP",  f"{pfx}_EP0", outp,         "rppd", 16.0, 0.82, zone="top")
    b.add_res(f"{pfx}_REN",  f"{pfx}_EN0", outn,         "rppd", 16.0, 0.82, zone="top")
    b.add_res(f"{pfx}_RCP",  f"{pfx}_EP0", f"{pfx}_NPD", "rppd",  8.0, 2.40, zone="top")
    b.add_res(f"{pfx}_RCN",  f"{pfx}_EN0", f"{pfx}_NND", "rppd",  8.0, 2.40, zone="top")
    b.add_npn(f"{pfx}_QP",   f"{pfx}_VC",  f"{pfx}_BP",  f"{pfx}_EP0", 2, zone="bot")
    b.add_npn(f"{pfx}_QN",   f"{pfx}_VC",  f"{pfx}_BN",  f"{pfx}_EN0", 2, zone="bot")
    if en is None:
        b.add_nmos(f"{pfx}_MP", f"{pfx}_NPD", vbias, "VSS", 20.0, 0.26, 10, zone="bot")
        b.add_nmos(f"{pfx}_MN", f"{pfx}_NND", vbias, "VSS", 20.0, 0.26, 10, zone="bot")
    else:
        b.add_nmos(f"{pfx}_SP", f"{pfx}_NPD", en,    f"{pfx}_NPS", 40.0, 0.13, 10, zone="bot")
        b.add_nmos(f"{pfx}_SN", f"{pfx}_NND", en,    f"{pfx}_NNS", 40.0, 0.13, 10, zone="bot")
        b.add_nmos(f"{pfx}_MP", f"{pfx}_NPS", vbias, "VSS",        20.0, 0.26, 10, zone="bot")
        b.add_nmos(f"{pfx}_MN", f"{pfx}_NNS", vbias, "VSS",        20.0, 0.26, 10, zone="bot")


def _add_dlatch_devices(b, pfx, vcc, vbias, dp, dn, ckp, ckn, qp, qn, w_tail=28.0, l_load=2.35, en=None):
    b.add_res(f"{pfx}_RLP", vcc, qp, "rppd", 8.0, l_load, zone="top")
    b.add_res(f"{pfx}_RLN", vcc, qn, "rppd", 8.0, l_load, zone="top")
    b.add_npn(f"{pfx}_QT1", qn, dp, f"{pfx}_ET", 2, zone="top")
    b.add_npn(f"{pfx}_QT2", qp, dn, f"{pfx}_ET", 2, zone="top")
    b.add_npn(f"{pfx}_QH1", qn, qp, f"{pfx}_EH", 2, zone="top")
    b.add_npn(f"{pfx}_QH2", qp, qn, f"{pfx}_EH", 2, zone="top")
    b.add_npn(f"{pfx}_QCP", f"{pfx}_ET", ckp, f"{pfx}_EM", 2, zone="bot")
    b.add_npn(f"{pfx}_QCN", f"{pfx}_EH", ckn, f"{pfx}_EM", 2, zone="bot")
    ng_t = max(4, int(w_tail / 2))
    if en is None:
        b.add_nmos(f"{pfx}_MT", f"{pfx}_EM", vbias, "VSS", w_tail, 0.26, ng_t, zone="bot")
    else:
        b.add_nmos(f"{pfx}_SW", f"{pfx}_EM", en,    f"{pfx}_ED", round(2.0 * w_tail, 4), 0.13, max(8, ng_t), zone="bot")
        b.add_nmos(f"{pfx}_MT", f"{pfx}_ED", vbias, "VSS",       w_tail,                 0.26, ng_t,         zone="bot")


def build_vcas_hv_gen_v5(ly, L, cache=None):
    """Single-level compact Rev 6.2 VCC_TX-tracking Vbe-compensated HDMI cascode bias + 2.9pF cmim."""
    b = AnalogCellBuilder(
        ly, L, "vcas_hv_gen_v5",
        ports=["VCC_TX", "VDD_DIG", "VSS", "EN_HDMI", "VCAS_HV"],
        power_nets=["VSS", "VCC_TX", "VDD_DIG"], bias_nets=["VCAS_HV"], guard_ring="raw",
    )
    _add_lvl_shifter(b, "LS", "VCC_TX", "VDD_DIG", "EN_HDMI", "EN_HM_HI", "EN_HM_B")
    b.add_res("R1", "VCC_TX",  "VCAS_HV", "rppd", 8.0,  6.8, zone="top")
    b.add_res("R2", "VCAS_HV", "N_Q",     "rppd", 8.0, 10.0, zone="top")
    b.add_npnv("Q_T", "N_Q", "N_Q", "VSS", nx=2, le=2.5, zone="bot")
    b.add_pmos_hv("MP_CM", "VCC_TX", "EN_HM_HI", "N_CM", "VCC_TX", 160.0, 0.60, 32, zone="pmos")
    b.add_res("R_CM", "N_CM", "VCAS_HV", "rppd", 16.0, 0.8, zone="top")
    b.add_cmim("C_DEC", "VCAS_HV", "VSS", 44.0, 44.0, zone="mim")
    return b.build()


def build_tx_vcc_pre_reg_v5(ly, L):
    """Canonical Rev 6.2 CTAT Vbe-compensated 2:1 HV-MOS OTA TX pre-driver regulator."""
    b = AnalogCellBuilder(
        ly, L, "tx_vcc_pre_reg_v5",
        ports=["VCC_CML", "VSS", "VCC_PRE"],
        power_nets=["VSS", "VCC_CML", "VCC_PRE"], guard_ring="raw",
    )
    b.add_res("R_CB", "VCC_CML", "V_BE",   "rppd", 2.0, 24.0, zone="top")
    b.add_npn("Q_CTAT", "V_BE", "V_BE", "VSS", 1, zone="bot")
    b.add_res("R_D1", "VCC_CML", "VREF_H", "rppd", 2.0, 17.5, zone="top")
    b.add_res("R_D2", "V_BE",    "VREF_H", "rppd", 2.0,  9.0, zone="top")
    b.add_res("R_D3", "VREF_H",  "VSS",    "rppd", 2.0, 18.0, zone="top")
    b.add_res("R_F1", "VCC_PRE", "VFB_H",  "rppd", 2.0,  8.0, zone="top")
    b.add_res("R_F2", "VFB_H",   "VSS",    "rppd", 2.0,  8.0, zone="top")
    b.add_pmos_hv("MP_M1",   "N1",      "N1",     "VCC_CML", "VCC_CML",   16.0, 0.60,   4, zone="pmos")
    b.add_pmos_hv("MP_M2",   "VG_P",    "N1",     "VCC_CML", "VCC_CML",   16.0, 0.60,   4, zone="pmos")
    b.add_nmos_hv("MN_1",    "N1",      "VFB_H",  "NT",                   24.0, 0.60,   4, zone="bot")
    b.add_nmos_hv("MN_2",    "VG_P",    "VREF_H", "NT",                   24.0, 0.60,   4, zone="bot")
    b.add_res("R_NT", "NT", "VSS", "rhigh", 1.0, 4.0, zone="top")
    b.add_pmos_hv("MP_PASS", "VCC_PRE", "VG_P",   "VCC_CML", "VCC_CML", 1600.0, 0.50, 160, zone="pmos")
    b.add_res("R_ZC", "VG_P", "NZ_C", "rppd", 2.0, 10.0, zone="top")
    b.add_cmim("C_ZC",  "NZ_C",    "VCC_PRE", 14.0, 14.0, zone="mim")
    b.add_cmim("C_OUT", "VCC_PRE", "VSS",     40.0, 40.0, zone="mim")
    return b.build()


def build_iso_term_hm_v5(ly, L):
    """Canonical Rev 6.2 dynamic floating-well HV-PMOS HDMI isolation + 3x 8u/4.34u rppd."""
    b = AnalogCellBuilder(
        ly, L, "iso_term_hm_v5",
        ports=["VCC_TX", "VSS", "TERM_IN", "TERM_OUT"],
        power_nets=["VSS", "VCC_TX"], high_current_nets=["VCC_TX", "TERM_IN", "TERM_OUT"], guard_ring="raw",
    )
    b.add_pmos_hv("MP_NW1", "V_NW",     "TERM_IN", "VCC_TX",  "V_NW",   24.0, 0.60,  4, zone="pmos")
    b.add_pmos_hv("MP_NW2", "V_NW",     "VCC_TX",  "TERM_IN", "V_NW",   24.0, 0.60,  4, zone="pmos")
    b.add_pmos_hv("MP_G",   "VG_ISO",   "VCC_TX",  "TERM_IN", "V_NW",   24.0, 0.60,  4, zone="pmos")
    b.add_nmos_hv("MN_G",   "VG_ISO",   "VCC_TX",  "VSS",               24.0, 0.60,  4, zone="bot")
    b.add_pmos_hv("MP_ISO", "TERM_OUT", "VG_ISO",  "VCC_TX",  "V_NW", 1200.0, 0.50, 60, zone="pmos")
    b.add_res("RT", "TERM_OUT", "TERM_IN", "rppd", 8.0, 4.34, m=3, zone="top")
    return b.build()


def build_cml_ef_v5(ly, L):
    """Canonical Rev 6.2 audited 48.0-ohm base + 17.8-ohm emitter rppd damped HBT EF."""
    b = AnalogCellBuilder(
        ly, L, "cml_ef_v5",
        ports=["VCC_CML", "VSS", "VBIAS_N", "INP", "INN", "OUTP", "OUTN"],
        rf_nets=["INP", "INN", "OUTP", "OUTN"], guard_ring="raw",
    )
    _add_ef_devices(b, "EF", "VCC_CML", "VBIAS_N", "INP", "INN", "OUTP", "OUTN")
    return b.build()


def build_cml_buf_v5(ly, L, cache=None):
    """Single-level compact Rev 6.2 non-saturated TX data buffer on vcc_pre."""
    b = AnalogCellBuilder(
        ly, L, "cml_buf_v5",
        ports=["VCC_CML", "VCC_PRE", "VSS", "VBIAS_N", "INP", "INN", "OUTP", "OUTN"],
        power_nets=["VSS", "VCC_CML", "VCC_PRE"], rf_nets=["INP", "INN", "OUTP", "OUTN"], guard_ring="raw",
    )
    _add_ef_devices(b, "EF", "VCC_CML", "VBIAS_N", "INP", "INN", "INP_EF", "INN_EF")
    b.add_res("RLP", "VCC_PRE", "OUTP", "rppd", 8.0, 1.30, zone="top")
    b.add_res("RLN", "VCC_PRE", "OUTN", "rppd", 8.0, 1.30, zone="top")
    b.add_npn("Q1", "OUTN", "INP_EF", "EM", 2, zone="bot")
    b.add_npn("Q2", "OUTP", "INN_EF", "EM", 2, zone="bot")
    b.add_nmos("MT", "EM", "VBIAS_N", "VSS", 26.0, 0.26, 13, zone="bot")
    return b.build()


def build_cml_buf_pol_v5(ly, L, cache=None):
    """Single-level compact Rev 6.2 polarity-selectable 50-ohm stiff CML pre-driver."""
    b = AnalogCellBuilder(
        ly, L, "cml_buf_pol_v5",
        ports=["VCC_CML", "VCC_PRE", "VDD_DIG", "VSS", "VBIAS_N", "SIGN_1V2", "INP", "INN", "OUTP", "OUTN"],
        power_nets=["VSS", "VCC_CML", "VCC_PRE", "VDD_DIG"], rf_nets=["INP", "INN", "OUTP", "OUTN"], guard_ring="raw",
    )
    _add_ef_devices(b, "EF", "VCC_CML", "VBIAS_N", "INP", "INN", "INP_EF", "INN_EF")
    b.add_res("RLP", "VCC_PRE", "OUTP", "rppd", 8.0, 1.30, zone="top")
    b.add_res("RLN", "VCC_PRE", "OUTN", "rppd", 8.0, 1.30, zone="top")
    b.add_pmos("MP_I", "SIGN_B", "SIGN_1V2", "VDD_DIG", "VDD_DIG", 2.0, 0.13, 1, zone="pmos")
    b.add_nmos("MN_I", "SIGN_B", "SIGN_1V2", "VSS",                1.0, 0.13, 1, zone="bot")
    b.add_npn("Q1A", "OUTN", "INP_EF", "EM_A", 2, zone="top")
    b.add_npn("Q2A", "OUTP", "INN_EF", "EM_A", 2, zone="top")
    b.add_nmos("M_SA", "EM_A", "SIGN_B",  "D_A", 64.0, 0.13, 16, zone="bot")
    b.add_nmos("M_TA", "D_A",  "VBIAS_N", "VSS", 26.0, 0.26, 13, zone="bot")
    b.add_res("R_PA", "VDD_DIG", "EM_A", "rhigh", 1.0, 22.0, zone="top")
    b.add_npn("Q1B", "OUTP", "INP_EF", "EM_B", 2, zone="top")
    b.add_npn("Q2B", "OUTN", "INN_EF", "EM_B", 2, zone="top")
    b.add_nmos("M_SB", "EM_B", "SIGN_1V2", "D_B", 64.0, 0.13, 16, zone="bot")
    b.add_nmos("M_TB", "D_B",  "VBIAS_N",  "VSS", 26.0, 0.26, 13, zone="bot")
    b.add_res("R_PB", "VDD_DIG", "EM_B", "rhigh", 1.0, 22.0, zone="top")
    b.add_dantenna("ANT_SG", "SIGN_1V2", zone="bot")
    return b.build()


def build_cml_ef_pol_v5(ly, L, cache=None):
    """Single-level compact Rev 6.2 polarity-selectable CML->EF level shifter."""
    b = AnalogCellBuilder(
        ly, L, "cml_ef_pol_v5",
        ports=["VCC_CML", "VDD_DIG", "VSS", "VBIAS_N", "SIGN_1V2", "INP", "INN", "OUTP", "OUTN"],
        power_nets=["VSS", "VCC_CML", "VDD_DIG"], rf_nets=["INP", "INN", "OUTP", "OUTN"], guard_ring="raw",
    )
    _add_ef_devices(b, "EFI", "VCC_CML", "VBIAS_N", "INP", "INN", "INP_EF", "INN_EF")
    b.add_res("RLP", "VCC_CML", "MIDP", "rppd", 8.0, 2.35, zone="top")
    b.add_res("RLN", "VCC_CML", "MIDN", "rppd", 8.0, 2.35, zone="top")
    b.add_pmos("MP_I", "SIGN_B", "SIGN_1V2", "VDD_DIG", "VDD_DIG", 2.0, 0.13, 1, zone="pmos")
    b.add_nmos("MN_I", "SIGN_B", "SIGN_1V2", "VSS",                1.0, 0.13, 1, zone="bot")
    b.add_npn("Q1A", "MIDN", "INP_EF", "EM_A", 2, zone="top")
    b.add_npn("Q2A", "MIDP", "INN_EF", "EM_A", 2, zone="top")
    b.add_nmos("M_SA", "EM_A", "SIGN_B",  "D_A", 64.0, 0.13, 16, zone="bot")
    b.add_nmos("M_TA", "D_A",  "VBIAS_N", "VSS", 28.0, 0.26, 14, zone="bot")
    b.add_res("R_PA", "VDD_DIG", "EM_A", "rhigh", 1.0, 22.0, zone="top")
    b.add_npn("Q1B", "MIDP", "INP_EF", "EM_B", 2, zone="top")
    b.add_npn("Q2B", "MIDN", "INN_EF", "EM_B", 2, zone="top")
    b.add_nmos("M_SB", "EM_B", "SIGN_1V2", "D_B", 64.0, 0.13, 16, zone="bot")
    b.add_nmos("M_TB", "D_B",  "VBIAS_N",  "VSS", 28.0, 0.26, 14, zone="bot")
    b.add_res("R_PB", "VDD_DIG", "EM_B", "rhigh", 1.0, 22.0, zone="top")
    b.add_dantenna("ANT_SG", "SIGN_1V2", zone="bot")
    _add_ef_devices(b, "EFO", "VCC_CML", "VBIAS_N", "MIDP", "MIDN", "OUTP", "OUTN")
    return b.build()


def build_tx_tail_dac4_v5(ly, L, name, w_lsb=10.5, ng_lsb=2, w_sw_lsb=28.0, ng_sw_lsb=4):
    """Canonical Rev 6.2 4-bit binary tail-current DAC + built-in zero-floating-node NOR4 slice_off."""
    b = AnalogCellBuilder(
        ly, L, name,
        ports=["EM_OUT", "VBIAS_N", "VDD_DIG", "VSS", "B0", "B1", "B2", "B3", "SLICE_OFF"],
        power_nets=["VSS", "VDD_DIG"], high_current_nets=["EM_OUT"], guard_ring="raw",
    )
    for bit, mult in ((0, 1), (1, 2), (2, 4), (3, 8)):
        b.add_nmos(f"M_SW{bit}", "EM_OUT", f"B{bit}", f"D{bit}",
                   round(w_sw_lsb * mult, 4), 0.13, ng_sw_lsb * mult, zone="top")
        b.add_nmos(f"M_M{bit}",  f"D{bit}", "VBIAS_N", "VSS",
                   round(w_lsb * mult, 4),    0.26, ng_lsb * mult,    zone="bot")
        b.add_nmos(f"MN_N{bit}", "SLICE_OFF", f"B{bit}", "VSS", 4.0, 0.13, 1, zone="bot")
        b.add_dantenna(f"ANT_B{bit}", f"B{bit}", zone="bot")
    # Tie MP_PU gate to VSS via tiny 130-ohm rppd -> breaks TM1/TM2 VSS antenna path permanently (0 Ant.e)!
    b.add_res("R_PU_G", "MP_PU_G", "VSS", "rppd", 2.0, 1.0, zone="top")
    b.add_pmos("MP_PU", "SLICE_OFF", "MP_PU_G", "VDD_DIG", "VDD_DIG", 0.50, 4.0, 1, zone="pmos")
    return b.build()


def build_tx_slice_em_clamp_v5(ly, L, cache=None):
    """Single-level compact Rev 6.2 off-slice emitter-park clamp for stacked PMUX slices."""
    b = AnalogCellBuilder(
        ly, L, "tx_slice_em_clamp_v5",
        ports=["VCC_CML", "VDD_DIG", "VSS", "SLICE_OFF", "EM_E", "EM_O", "EM_T"],
        power_nets=["VSS", "VCC_CML", "VDD_DIG"], guard_ring="raw",
    )
    _add_lvl_shifter(b, "LS", "VCC_CML", "VDD_DIG", "SLICE_OFF", "OFF_HI", "OFF_HI_B")
    b.add_pmos_hv("MP_EN", "VREF_TOP", "OFF_HI_B", "VCC_CML", "VCC_CML", 12.0, 0.60, 2, zone="pmos")
    b.add_res("R1", "VREF_TOP", "VPK_HI", "rhigh", 1.0, 7.0, zone="top")
    b.add_res("R2", "VPK_HI",   "VPK_LO", "rhigh", 1.0, 7.2, zone="top")
    b.add_res("R3", "VPK_LO",   "VSS",    "rhigh", 1.0, 7.0, zone="top")
    b.add_pmos_hv("MP_CE", "EM_E", "OFF_HI_B", "VPK_HI", "VCC_CML", 6.0, 0.60, 1, zone="pmos")
    b.add_pmos_hv("MP_CO", "EM_O", "OFF_HI_B", "VPK_HI", "VCC_CML", 6.0, 0.60, 1, zone="pmos")
    b.add_nmos_hv("MN_CT", "EM_T", "OFF_HI",   "VPK_LO",            6.0, 0.60, 1, zone="bot")
    return b.build()


def build_tx_slice_em_clamp_1stg_v5(ly, L, cache=None):
    """Single-level compact Rev 6.2 off-slice emitter-park clamp for single-stage dual-mode slices."""
    b = AnalogCellBuilder(
        ly, L, "tx_slice_em_clamp_1stg_v5",
        ports=["VCC_CML", "VDD_DIG", "VSS", "SLICE_OFF", "EM_S"],
        power_nets=["VSS", "VCC_CML", "VDD_DIG"], guard_ring="raw",
    )
    _add_lvl_shifter(b, "LS", "VCC_CML", "VDD_DIG", "SLICE_OFF", "OFF_HI", "OFF_HI_B")
    b.add_pmos_hv("MP_EN", "VREF_TOP", "OFF_HI_B", "VCC_CML", "VCC_CML", 12.0, 0.60, 2, zone="pmos")
    b.add_res("R1", "VREF_TOP", "VPK_EM", "rhigh", 1.0, 10.4, zone="top")
    b.add_res("R2", "VPK_EM",   "VSS",    "rhigh", 1.0,  9.4, zone="top")
    b.add_nmos_hv("MN_CS", "EM_S", "OFF_HI", "VPK_EM", 8.0, 0.60, 2, zone="bot")
    return b.build()


def build_cml_mux2to1_v5(ly, L, name="cml_mux2to1_v5", w_tail=28.0, l_load=2.35):
    b = AnalogCellBuilder(
        ly, L, name,
        ports=["VCC_CML", "VSS", "VBIAS_N", "D0P", "D0N", "D1P", "D1N", "CLKP", "CLKN", "OUTP", "OUTN"],
        rf_nets=["OUTP", "OUTN"], clk_nets=["CLKP", "CLKN"], guard_ring="raw",
    )
    b.add_res("RLP", "VCC_CML", "OUTP", "rppd", 8.0, l_load, zone="top")
    b.add_res("RLN", "VCC_CML", "OUTN", "rppd", 8.0, l_load, zone="top")
    b.add_npn("QD0P", "OUTN", "D0P", "EM0", 2, zone="top")
    b.add_npn("QD0N", "OUTP", "D0N", "EM0", 2, zone="top")
    b.add_npn("QD1P", "OUTN", "D1P", "EM1", 2, zone="top")
    b.add_npn("QD1N", "OUTP", "D1N", "EM1", 2, zone="top")
    b.add_npn("QCP",  "EM0",  "CLKP", "EM_TAIL", 2, zone="bot")
    b.add_npn("QCN",  "EM1",  "CLKN", "EM_TAIL", 2, zone="bot")
    b.add_nmos("MTAIL", "EM_TAIL", "VBIAS_N", "VSS", w_tail, 0.26, max(4, int(w_tail / 2)), zone="bot")
    return b.build()


def build_cml_dlatch_v5(ly, L, name="cml_dlatch_v5", w_tail=28.0, l_load=2.35):
    b = AnalogCellBuilder(
        ly, L, name,
        ports=["VCC_CML", "VSS", "VBIAS_N", "DP", "DN", "CLKP", "CLKN", "QP", "QN"],
        clk_nets=["CLKP", "CLKN"], guard_ring="raw",
    )
    _add_dlatch_devices(b, "DL", "VCC_CML", "VBIAS_N", "DP", "DN", "CLKP", "CLKN", "QP", "QN", w_tail, l_load)
    return b.build()


def build_cml_div2_iq_en_cell(ly, L, name="cml_div2_iq_en_v5", w_tail=24.0, l_load=2.35):
    """Single-level compact power-gated HBT CML /2 I/Q divider (6.5x smaller than nested HB!)."""
    b = AnalogCellBuilder(
        ly, L, name,
        ports=["VCC_CML", "VSS", "VBIAS_N", "EN", "CLKP", "CLKN", "IP", "IN", "QP", "QN"],
        clk_nets=["CLKP", "CLKN", "IP", "IN", "QP", "QN"], guard_ring="raw",
    )
    _add_ef_devices(b, "EF", "VCC_CML", "VBIAS_N", "CLKP", "CLKN", "CKP_EF", "CKN_EF", en="EN")
    _add_dlatch_devices(b, "M", "VCC_CML", "VBIAS_N", "QN", "QP", "CKP_EF", "CKN_EF", "IP", "IN", w_tail, l_load, en="EN")
    _add_dlatch_devices(b, "S", "VCC_CML", "VBIAS_N", "IP", "IN", "CKN_EF", "CKP_EF", "QP", "QN", w_tail, l_load, en="EN")
    b.add_dantenna("ANT_EN", "EN", zone="bot")
    return b.build()


def build_cml_ms_dfe_cell(ly, L, name, mode="dfe", w_p=4.0, w_n=0.2):
    """Single-level compact Master-Slave CML DFF (DFE / Edge / EOM — 5.5x smaller than nested HB!)."""
    b = AnalogCellBuilder(
        ly, L, name,
        ports=["VCC_CML", "VSS", "VBIAS_N", "DP", "DN", "CLKP_EF", "CLKN_EF", "QP", "QN"],
        rf_nets=["DP", "DN"], clk_nets=["CLKP_EF", "CLKN_EF"], guard_ring="raw",
    )
    if mode == "dfe":
        _add_dlatch_devices(b, "M", "VCC_CML", "VBIAS_N", "DP", "DN", "CLKN_EF", "CLKP_EF", "MP", "MN", 28.0, 2.35)
        b.add_res("R_HC1", "VCC_CML", "VH_CAS", "rppd", 2.0, 2.0, zone="top")
        b.add_res("R_HC2", "VH_CAS",  "VSS",    "rppd", 2.0, 8.5, zone="top")
        b.add_npn("Q_HP",  "MP", "VH_CAS", "DHP", 1, zone="top")
        b.add_npn("Q_HN",  "MN", "VH_CAS", "DHN", 1, zone="top")
        b.add_nmos("M_HP", "DHP", "VBIAS_N", "VSS", w_p, 0.26, 2, zone="bot")
        b.add_nmos("M_HN", "DHN", "VBIAS_N", "VSS", w_n, 0.26, 2, zone="bot")
    elif mode == "lin":
        b.add_res("M_RLP", "VCC_CML", "MP", "rppd", 8.0, 2.35, zone="top")
        b.add_res("M_RLN", "VCC_CML", "MN", "rppd", 8.0, 2.35, zone="top")
        b.add_res("R_D1", "EM_T1", "EM_TRK", "rppd", 6.0, 1.8, zone="top")
        b.add_res("R_D2", "EM_T2", "EM_TRK", "rppd", 6.0, 1.8, zone="top")
        b.add_res("R_C1", "VCC_CML", "VCAS", "rppd", 2.0, 2.0, zone="top")
        b.add_res("R_C2", "VCAS",    "VSS",  "rppd", 2.0, 8.5, zone="top")
        b.add_npn("M_QT1", "MN", "DP", "EM_T1", 2, zone="top")
        b.add_npn("M_QT2", "MP", "DN", "EM_T2", 2, zone="top")
        b.add_npn("M_QH1", "MN", "MP", "EM_HLD", 2, zone="top")
        b.add_npn("M_QH2", "MP", "MN", "EM_HLD", 2, zone="top")
        b.add_npn("Q_TP", "MP", "VCAS", "DTP", 1, zone="top")
        b.add_npn("Q_TN", "MN", "VCAS", "DTN", 1, zone="top")
        b.add_npn("M_QCP", "EM_TRK", "CLKN_EF", "EM_TAIL", 2, zone="bot")
        b.add_npn("M_QCN", "EM_HLD", "CLKP_EF", "EM_TAIL", 2, zone="bot")
        b.add_nmos("M_MT", "EM_TAIL", "VBIAS_N", "VSS", 30.0, 0.26, 15, zone="bot")
        b.add_nmos("M_TP", "DTP",     "VBIAS_N", "VSS", w_p,  0.26,  2, zone="bot")
        b.add_nmos("M_TN", "DTN",     "VBIAS_N", "VSS", w_n,  0.26,  2, zone="bot")
    else:
        _add_dlatch_devices(b, "M", "VCC_CML", "VBIAS_N", "DP", "DN", "CLKN_EF", "CLKP_EF", "MP", "MN", 20.0, 2.80)
    _add_dlatch_devices(b, "S", "VCC_CML", "VBIAS_N", "MP", "MN", "CLKP_EF", "CLKN_EF", "QP", "QN", 20.0, 2.80)
    return b.build()


def build_cml_demux1to2_cell(ly, L, name="cml_demux1to2_lp_v5", w_tail=10.0, l_load=4.40):
    """Single-level compact 1:2 CML demux cell (5.8x smaller than nested HB!)."""
    b = AnalogCellBuilder(
        ly, L, name,
        ports=["VCC_CML", "VSS", "VBIAS_N", "DP", "DN", "CLKP", "CLKN", "QEP", "QEN", "QOP", "QON"],
        clk_nets=["CLKP", "CLKN"], guard_ring="raw",
    )
    _add_dlatch_devices(b, "E", "VCC_CML", "VBIAS_N", "DP", "DN", "CLKP", "CLKN", "QEP", "QEN", w_tail, l_load)
    _add_dlatch_devices(b, "O", "VCC_CML", "VBIAS_N", "DP", "DN", "CLKN", "CLKP", "QOP", "QON", w_tail, l_load)
    return b.build()


def build_cml_clk_mux2_v5(ly, L):
    b = AnalogCellBuilder(
        ly, L, "cml_clk_mux2_v5",
        ports=["VCC_CML", "VSS", "VBIAS_N", "A_P", "A_N", "B_P", "B_N", "SEL_HI", "SEL_LO", "OUTP", "OUTN"],
        clk_nets=["A_P", "A_N", "B_P", "B_N", "OUTP", "OUTN"], guard_ring="raw",
    )
    b.add_res("RLP", "VCC_CML", "OUTP", "rppd", 8.0, 2.35, zone="top")
    b.add_res("RLN", "VCC_CML", "OUTN", "rppd", 8.0, 2.35, zone="top")
    b.add_res("R_SA1", "VCC_CML", "SA_B", "rhigh", 1.0, 6.0, zone="top")
    b.add_res("R_SA2", "SA_B",  "SEL_HI", "rhigh", 1.0, 8.0, zone="top")
    b.add_res("R_SB1", "VCC_CML", "SB_B", "rhigh", 1.0, 6.0, zone="top")
    b.add_res("R_SB2", "SB_B",  "SEL_LO", "rhigh", 1.0, 8.0, zone="top")
    b.add_npn("QA1",  "OUTN", "A_P",  "EMA",  2, zone="top")
    b.add_npn("QA2",  "OUTP", "A_N",  "EMA",  2, zone="top")
    b.add_npn("QB1",  "OUTN", "B_P",  "EMB",  2, zone="top")
    b.add_npn("QB2",  "OUTP", "B_N",  "EMB",  2, zone="top")
    b.add_npn("Q_SA", "EMA",  "SA_B", "EM_T", 2, zone="bot")
    b.add_npn("Q_SB", "EMB",  "SB_B", "EM_T", 2, zone="bot")
    b.add_nmos("MT", "EM_T", "VBIAS_N", "VSS", 28.0, 0.26, 14, zone="bot")
    return b.build()


def build_cmos2cml_v5(ly, L, name="cmos2cml_v5", w_tail=30.0, l_load=2.05, incl_inv=False):
    ports = ["VCC_CML", "VDD_DIG", "VSS", "VBIAS_N", "DIN", "OUTP", "OUTN"] if incl_inv else \
            ["VCC_CML", "VSS", "VBIAS_N", "DIN_P", "DIN_N", "OUTP", "OUTN"]
    b = AnalogCellBuilder(
        ly, L, name, ports=ports,
        power_nets=["VSS", "VCC_CML", "VDD_DIG"] if incl_inv else ["VSS", "VCC_CML"], guard_ring="raw",
    )
    if incl_inv:
        b.add_pmos("MP1", "DIN_N", "DIN",   "VDD_DIG", "VDD_DIG", 4.0, 0.13, 2, zone="pmos")
        b.add_nmos("MN1", "DIN_N", "DIN",   "VSS",                2.0, 0.13, 1, zone="bot")
        b.add_pmos("MP2", "DIN_P", "DIN_N", "VDD_DIG", "VDD_DIG", 4.0, 0.13, 2, zone="pmos")
        b.add_nmos("MN2", "DIN_P", "DIN_N", "VSS",                2.0, 0.13, 1, zone="bot")
        b.add_dantenna("ANT_D", "DIN", zone="bot")
    else:
        b.add_dantenna("ANT_P", "DIN_P", zone="bot")
        b.add_dantenna("ANT_N", "DIN_N", zone="bot")
    b.add_res("RLP",   "VCC_CML", "OUTP", "rppd", 8.0, l_load, zone="top")
    b.add_res("RLN",   "VCC_CML", "OUTN", "rppd", 8.0, l_load, zone="top")
    b.add_res("RDIV1", "VCC_CML", "VCAS", "rppd", 2.0, 2.0, zone="top")
    b.add_res("RDIV2", "VCAS",    "VSS",  "rppd", 2.0, 8.5, zone="top")
    b.add_npn("QC1", "OUTN", "VCAS", "DN1", 2, zone="top")
    b.add_npn("QC2", "OUTP", "VCAS", "DN2", 2, zone="top")
    b.add_nmos("M1", "DN1", "DIN_P", "EM", 16.0, 0.13, 8, zone="bot")
    b.add_nmos("M2", "DN2", "DIN_N", "EM", 16.0, 0.13, 8, zone="bot")
    b.add_nmos("MTAIL", "EM", "VBIAS_N", "VSS", w_tail, 0.26, max(4, int(w_tail / 2)), zone="bot")
    return b.build()


def build_cml2cmos_v5(ly, L, name="cml2cmos_v5", w_ef=20.0, w_cmp=16.0):
    b = AnalogCellBuilder(
        ly, L, name,
        ports=["VCC_CML", "VDD_DIG", "VSS", "VBIAS_N", "INP", "INN", "OUT_CMOS"],
        power_nets=["VSS", "VCC_CML", "VDD_DIG"], guard_ring="raw",
    )
    b.add_res("RDROP", "VCC_CML", "VC_EF", "rppd", 16.0, 0.90, zone="top")
    b.add_res("RB_P",  "INP",     "BP_D",  "rppd",  8.0, 1.20, zone="top")
    b.add_res("RB_N",  "INN",     "BN_D",  "rppd",  8.0, 1.20, zone="top")
    b.add_res("RE_P",  "EFP0",    "EFP",   "rppd", 16.0, 0.82, zone="top")
    b.add_res("RE_N",  "EFN0",    "EFN",   "rppd", 16.0, 0.82, zone="top")
    b.add_res("RCASP", "EFP0",    "NP_D",  "rppd",  8.0, 2.40, zone="top")
    b.add_res("RCASN", "EFN0",    "NN_D",  "rppd",  8.0, 2.40, zone="top")
    b.add_res("R1P",   "EFP",     "GP",    "rppd", 16.0, 17.60, zone="top")
    b.add_res("R2P",   "GP",      "VSS",   "rppd",  2.0,  4.20, zone="top")
    b.add_res("R1N",   "EFN",     "GN",    "rppd", 16.0, 17.60, zone="top")
    b.add_res("R2N",   "GN",      "VSS",   "rppd",  2.0,  4.20, zone="top")
    b.add_npn("QEFP", "VC_EF", "BP_D", "EFP0", 2, zone="bot")
    b.add_npn("QEFN", "VC_EF", "BN_D", "EFN0", 2, zone="bot")
    b.add_nmos("MEFP", "NP_D", "VBIAS_N", "VSS", w_ef,  0.26, max(4, int(w_ef / 2)),  zone="bot")
    b.add_nmos("MEFN", "NN_D", "VBIAS_N", "VSS", w_ef,  0.26, max(4, int(w_ef / 2)),  zone="bot")
    b.add_nmos("MN1",  "N1",   "GP",      "NT",  8.0,   0.13, 4, zone="bot")
    b.add_nmos("MN2",  "N2",   "GN",      "NT",  8.0,   0.13, 4, zone="bot")
    b.add_nmos("MT",   "NT",   "VBIAS_N", "VSS", w_cmp, 0.26, max(4, int(w_cmp / 2)), zone="bot")
    b.add_nmos("MN3",  "N3",   "N2",      "VSS", 3.0,   0.13, 2, zone="bot")
    b.add_nmos("MN4",  "OUT_CMOS", "N3",  "VSS", 6.0,   0.13, 4, zone="bot")
    b.add_pmos("MP1",  "N1",   "N1", "VDD_DIG", "VDD_DIG",  8.0, 0.13, 4, zone="pmos")
    b.add_pmos("MP2",  "N2",   "N1", "VDD_DIG", "VDD_DIG",  8.0, 0.13, 4, zone="pmos")
    b.add_pmos("MP3",  "N3",   "N2", "VDD_DIG", "VDD_DIG",  6.0, 0.13, 4, zone="pmos")
    b.add_pmos("MP4",  "OUT_CMOS", "N3", "VDD_DIG", "VDD_DIG", 12.0, 0.13, 8, zone="pmos")
    return b.build()


def build_cml2cmos_fast_v5(ly, L):
    """Compact low-power <=4 Gb/s 2.4V CML -> 1.2V CMOS receiver (V_GD <= 0.78V, 6x smaller than EF version!)."""
    b = AnalogCellBuilder(
        ly, L, "cml2cmos_fast_v5",
        ports=["VDD_DIG", "VSS", "VBIAS_N", "INP", "INN", "OUT_CMOS"],
        power_nets=["VSS", "VDD_DIG"], guard_ring="raw",
    )
    # 3:1 rppd resistive level shift: 2.20V CML -> 0.73V CM (strictly < 1.2V LV gate-oxide limit!)
    b.add_res("R1P", "INP", "GP",  "rppd", 2.0, 8.0, zone="top")
    b.add_res("R2P", "GP",  "VSS", "rppd", 2.0, 4.0, zone="top")
    b.add_res("R1N", "INN", "GN",  "rppd", 2.0, 8.0, zone="top")
    b.add_res("R2N", "GN",  "VSS", "rppd", 2.0, 4.0, zone="top")
    b.add_nmos("MN1", "N1", "GP", "NT", 6.0, 0.13, 3, zone="bot")
    b.add_nmos("MN2", "N2", "GN", "NT", 6.0, 0.13, 3, zone="bot")
    b.add_nmos("MT",  "NT", "VBIAS_N", "VSS", 8.0, 0.26, 4, zone="bot")
    b.add_nmos("MN3", "N3", "N2", "VSS", 2.0, 0.13, 1, zone="bot")
    b.add_nmos("MN4", "OUT_CMOS", "N3", "VSS", 4.0, 0.13, 2, zone="bot")
    b.add_pmos("MP1", "N1", "N1", "VDD_DIG", "VDD_DIG", 6.0, 0.13, 3, zone="pmos")
    b.add_pmos("MP2", "N2", "N1", "VDD_DIG", "VDD_DIG", 6.0, 0.13, 3, zone="pmos")
    b.add_pmos("MP3", "N3", "N2", "VDD_DIG", "VDD_DIG", 4.0, 0.13, 2, zone="pmos")
    b.add_pmos("MP4", "OUT_CMOS", "N3", "VDD_DIG", "VDD_DIG", 8.0, 0.13, 4, zone="pmos")
    return b.build()


def build_cmos_div8_v5(ly, L):
    """Ultra-compact 3-stage TSPC LV-CMOS /2 -> /4 -> /8 divider (<= 2.5 GHz -> 250 MHz word clock, <0.5 mA!)."""
    b = AnalogCellBuilder(
        ly, L, "cmos_div8_v5",
        ports=["VDD_DIG", "VSS", "CLK_IN", "RST_N", "CLK_DIV2", "CLK_DIV4", "CLK_DIV8"],
        power_nets=["VSS", "VDD_DIG"], guard_ring="raw",
    )
    # 3 cascaded TSPC /2 stages (9 tiny LV FETs per /2 stage -> >3.5 GHz @ TT, >2.4 GHz @ SS!)
    for st, cki, qout in [(0, "CLK_IN", "CLK_DIV2"), (1, "CLK_DIV2", "CLK_DIV4"), (2, "CLK_DIV4", "CLK_DIV8")]:
        p = f"S{st}"
        # Stage 1: precharge / evaluate
        b.add_pmos(f"{p}_P1", f"{p}_A", qout, "VDD_DIG", "VDD_DIG", 2.0, 0.13, 1, zone="pmos")
        b.add_nmos(f"{p}_N1", f"{p}_A", cki,  f"{p}_A1",            2.0, 0.13, 1, zone="bot")
        b.add_nmos(f"{p}_N2", f"{p}_A1", qout, "VSS",               2.0, 0.13, 1, zone="bot")
        # Stage 2
        b.add_pmos(f"{p}_P2", f"{p}_B", cki,      "VDD_DIG", "VDD_DIG", 2.0, 0.13, 1, zone="pmos")
        b.add_nmos(f"{p}_N3", f"{p}_B", f"{p}_A", f"{p}_B1",            2.0, 0.13, 1, zone="bot")
        b.add_nmos(f"{p}_N4", f"{p}_B1", cki,     "VSS",                2.0, 0.13, 1, zone="bot")
        # Stage 3 + async reset pull-down
        b.add_pmos(f"{p}_P3", f"{p}_QB", f"{p}_B", "VDD_DIG", "VDD_DIG", 2.0, 0.13, 1, zone="pmos")
        b.add_nmos(f"{p}_N5", f"{p}_QB", cki,      f"{p}_C1",            2.0, 0.13, 1, zone="bot")
        b.add_nmos(f"{p}_N6", f"{p}_C1", f"{p}_B", "VSS",                2.0, 0.13, 1, zone="bot")
        b.add_pmos(f"{p}_PR", f"{p}_QB", "RST_N",  "VDD_DIG", "VDD_DIG", 2.0, 0.13, 1, zone="pmos")
        # Output inverter (generates qout = ~QB)
        b.add_pmos(f"{p}_PI", qout, f"{p}_QB", "VDD_DIG", "VDD_DIG", 4.0, 0.13, 2, zone="pmos")
        b.add_nmos(f"{p}_NI", qout, f"{p}_QB", "VSS",                2.0, 0.13, 1, zone="bot")
    b.add_dantenna("ANT_CK", "CLK_IN", zone="bot")
    b.add_dantenna("ANT_RS", "RST_N",  zone="bot")
    return b.build()


def build_vco_swcap_unit_v5(ly, L, name="vco_swcap_unit_v5", w_u=3.1, w_sw_u=16.0, m_u=1):
    """Canonical Rev 6.2 binary unit-cap VCO switched-cap bank cell (m_u = 1, 2, 4, 8, 16!)."""
    b = AnalogCellBuilder(
        ly, L, name,
        ports=["TANKP", "TANKN", "SW_EN", "VSW_OFF", "VSS"],
        rf_nets=["TANKP", "TANKN"], guard_ring="raw",
    )
    b.add_cmim("CP", "TANKP", "SP", w_u, w_u, m=m_u, zone="mim")
    b.add_cmim("CN", "TANKN", "SN", w_u, w_u, m=m_u, zone="mim")
    b.add_nmos("MSW",   "SP", "SW_EN", "SN",  round(w_sw_u * m_u, 4), 0.13, 4 * m_u, zone="bot")
    b.add_nmos("MPD_P", "SP", "SW_EN", "VSS", round(1.5 * m_u, 4),    0.13, 1 * m_u, zone="bot")
    b.add_nmos("MPD_N", "SN", "SW_EN", "VSS", round(1.5 * m_u, 4),    0.13, 1 * m_u, zone="bot")
    b.add_dantenna("ANT_SW", "SW_EN", zone="bot")
    b.add_res("R_P", "SP", "VSW_OFF", "rhigh", 1.0, 24.0, m=m_u, zone="top")
    b.add_res("R_N", "SN", "VSW_OFF", "rhigh", 1.0, 24.0, m=m_u, zone="top")
    return b.build()
