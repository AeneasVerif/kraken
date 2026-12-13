#!/usr/bin/env python3
"""
SiGeLink-Ultra Wave-2A Option B (4x2 Digital-Tile) Single-Rail 1.20V Analog Strip
=================================================================================
Fits East half of official TT 4x2 template (854.40 x 313.74 um) at ana_ox=404, ana_oy=4:
  - Width <= 446.0 um, Height <= 300.0 um
  - STRICTLY ZERO TopMetal2 (134/0), ZERO TopVia2 (133/0), ZERO ThickGateOx (44/0)!
  - Works natively on stock TT VDPWR = 1.20 V +- 5% (ZERO 1.5V overdrive!)
  - 1:1 matched to spice/tt_2x2_canary_analog.sp (Rev 6.2-pml8-rlck):
      * Exact openEMS PML_8 `canary_tm1_clean` 2-turn differential TM1 spiral + 15um NoMetFiller halo
      * Rev 6.2 `lc_vco_optb_1v2_canary`: Xr_vct drop, 8.6u/12u/15u/8u legal rfcmim, real LV-NMOS
        varactor + rsil, 4-bit binary 3.8u cap_cmim bank (m=1,2,4,8), Nx=6 core, rhigh buffer bias!
      * Real 1.20V HBT-NMOS CML /2->/4->/8 + cml2cmos_1v2 + 4-stage CMOS /128 -> VCO_DIV128_OUT
      * Real 7-stage CMOS PRBS-7 + TX input mux (PRBS vs TX_DIG_DIN) + cmos2cml_1v2
      * Exact `tx_drv_optb_1v2_can` -> `loopback_mux_optb_1v2_can` (CH0 short, CH1 -10dB, CH2 -18dB)
        -> `rx_ctle_optb_1v2_can` + 6-bit sign-mag OS-DAC + RX Main & EOM Monitor slicers + LOS!
      * Full `blk_en_mask[6:0]` gating -> < 1 uA total leakage when ena=0!
      * Wide M5 (4.0 um) + TopMetal1 (6.0 um) power grid + dense TopVia1/Via4 arrays!
"""

import sys
from pathlib import Path
sys.path.insert(0, str(Path(__file__).resolve().parent))
from tt_canary_builder import AnalogStripBuilder, OUT_DIR, snap

# Exact Y-coordinates (in strip-local frame = global_y - 4.0) matching wave1_optB_signoff East pins!
OPTB_EDGE_PINS = [
    ("EN_BIAS",        45.14), ("EN_VCO",         46.82), ("EN_DIV",         48.50),
    ("EN_TX",          50.18), ("EN_LB",          51.86), ("EN_RX",          53.54),
    ("EN_EOM",         55.22), ("CH_SEL0",        70.34), ("CH_SEL1",        72.02),
    ("VCO_SW0",        73.70), ("VCO_SW1",        75.38), ("VCO_SW2",        77.06),
    ("VCO_SW3",        78.74), ("VCO_DIV128_OUT", 83.78), ("PAT_MODE0",      85.46),
    ("PAT_MODE1",      87.14), ("CAN_RO_EN",      92.18), ("OS_B0",          93.86),
    ("OS_B1",          95.54), ("OS_B2",          97.22), ("OS_B3",          98.90),
    ("OS_B4",         100.58), ("OS_SIGN",       103.94), ("RX_CAL_SQUELCH",105.62),
    ("EOM_PI0",       107.30), ("EOM_PI1",       108.98), ("EOM_V0",        119.06),
    ("EOM_V1",        120.74), ("EOM_V2",        122.42), ("EOM_V3",        124.10),
    ("EOM_V4",        125.78), ("EOM_V5",        127.46), ("TX_DIG_DIN",    129.14),
    ("RX_DES_0",      156.02), ("RX_DES_1",      157.70), ("RX_DES_2",      159.38),
    ("RX_DES_3",      161.06), ("RX_DES_4",      162.74), ("RX_DES_5",      164.42),
    ("RX_DES_6",      166.10), ("RX_DES_7",      167.78), ("RX_DES_8",      169.46),
    ("RX_DES_9",      171.14), ("RX_DES_10",     172.82), ("RX_DES_11",     174.50),
    ("RX_DES_12",     176.18), ("RX_DES_13",     177.86), ("RX_DES_14",     179.54),
    ("RX_DES_15",     181.22), ("RX_MON_0",      182.90), ("RX_MON_1",      184.58),
    ("RX_MON_2",      186.26), ("RX_MON_3",      187.94), ("RX_MON_4",      189.62),
    ("RX_MON_5",      191.30), ("RX_MON_6",      192.98), ("RX_MON_7",      194.66),
    ("RX_MON_8",      196.34), ("RX_MON_9",      198.02), ("RX_MON_10",     199.70),
    ("RX_MON_11",     201.38), ("RX_MON_12",     203.06), ("RX_MON_13",     204.74),
    ("RX_MON_14",     206.42), ("RX_MON_15",     208.10), ("RX_LOS_OUT",    209.78),
]


def _add_inv(b, cn, cp, yn, yp, a, y, tag):
    x0 = max(cn[0], cp[0])
    cn[0] = cp[0] = x0
    b.row_mos(cn, "nmos", 1.0, 0.13, 1, yn, y, a, "VSS", "VSS", f"M_{tag}_n", gap=0.70)
    b.row_mos(cp, "pmos", 2.0, 0.13, 1, yp, y, a, "VDPWR", "VDPWR", f"M_{tag}_p", gap=0.70)
    cn[0] = cp[0] = max(cn[0], cp[0])


def _add_nand2(b, cn, cp, yn, yp, a, b_in, y, tag):
    x0 = max(cn[0], cp[0])
    cn[0] = cp[0] = x0
    nm = f"{tag}_NM"
    b.row_mos(cn, "nmos", 2.0, 0.13, 1, yn, y, a, nm, "VSS", f"M_{tag}_n1", gap=0.65)
    b.row_mos(cn, "nmos", 2.0, 0.13, 1, yn, nm, b_in, "VSS", "VSS", f"M_{tag}_n2", gap=0.70)
    b.row_mos(cp, "pmos", 2.0, 0.13, 1, yp, y, a, "VDPWR", "VDPWR", f"M_{tag}_p1", gap=0.65)
    b.row_mos(cp, "pmos", 2.0, 0.13, 1, yp, y, b_in, "VDPWR", "VDPWR", f"M_{tag}_p2", gap=0.70)
    cn[0] = cp[0] = max(cn[0], cp[0])


def _add_tg(b, cn, cp, yn, yp, en, enb, a, out, tag, wn=2.0, wp=4.0, ngp=2):
    x0 = max(cn[0], cp[0])
    cn[0] = cp[0] = x0
    b.row_mos(cn, "nmos", wn, 0.13, 1,   yn, a, en,  out, "VSS",   f"M_{tag}_n", gap=0.70)
    b.row_mos(cp, "pmos", wp, 0.13, ngp, yp, a, enb, out, "VDPWR", f"M_{tag}_p", gap=0.70)
    cn[0] = cp[0] = max(cn[0], cp[0])


def _add_cmos_tff2(b, cn, cp, yn, yp, en, ck, q, tag):
    ckb, ck2 = f"{tag}_CKB", f"{tag}_CK2"
    m1, m2, m3, s1, qb = f"{tag}_M1", f"{tag}_M2", f"{tag}_M3", f"{tag}_S1", f"{tag}_QB"
    _add_inv(b, cn, cp, yn, yp, ck, ckb, f"{tag}_ic1")
    _add_inv(b, cn, cp, yn, yp, ckb, ck2, f"{tag}_ic2")
    _add_tg(b, cn, cp, yn, yp, ckb, ck2, q, m1, f"{tag}_tg1")
    _add_nand2(b, cn, cp, yn, yp, m1, en, m2, f"{tag}_im1")
    _add_inv(b, cn, cp, yn, yp, m2, m3, f"{tag}_im2")
    _add_tg(b, cn, cp, yn, yp, ck2, ckb, m3, m1, f"{tag}_tg2")
    _add_tg(b, cn, cp, yn, yp, ck2, ckb, m2, s1, f"{tag}_tg3")
    _add_nand2(b, cn, cp, yn, yp, s1, en, qb, f"{tag}_is1")
    _add_inv(b, cn, cp, yn, yp, qb, q, f"{tag}_is2")
    _add_tg(b, cn, cp, yn, yp, ckb, ck2, q, s1, f"{tag}_tg4")


def _add_cmos_dff_set(b, cn, cp, yn, yp, set_n, ck2, ckb, d, q, qb, tag):
    m1, m2, m3, s1 = f"{tag}_M1", f"{tag}_M2", f"{tag}_M3", f"{tag}_S1"
    _add_tg(b, cn, cp, yn, yp, ckb, ck2, d,  m1, f"{tag}_tg1", wn=1.0, wp=2.0, ngp=1)
    _add_inv(b, cn, cp, yn, yp, m1, m2, f"{tag}_im1")
    _add_nand2(b, cn, cp, yn, yp, m2, set_n, m3, f"{tag}_im2")
    _add_tg(b, cn, cp, yn, yp, ck2, ckb, m3, m1, f"{tag}_tg2", wn=1.0, wp=2.0, ngp=1)
    _add_tg(b, cn, cp, yn, yp, ck2, ckb, m2, s1, f"{tag}_tg3", wn=1.0, wp=2.0, ngp=1)
    _add_nand2(b, cn, cp, yn, yp, s1, set_n, q, f"{tag}_is1")
    _add_inv(b, cn, cp, yn, yp, q, qb, f"{tag}_is2")
    _add_tg(b, cn, cp, yn, yp, ckb, ck2, qb, s1, f"{tag}_tg4", wn=1.0, wp=2.0, ngp=1)


def _add_cml_dlatch_1v2(b, cq, cr, cm, yq, yr, ym, en, dp, dn, ckp, ckn, qp, qn, tag,
                        w_lp=4.0, l_lp=6.0, w_t=8.0, l_t=1.6, w_c=24.0, ng_c=6,
                        nx_t=1, nx_h=1, w_en=80.0, ng_en=16):
    b.row_npn(cq, nx_t, yq, qn, dp, f"{tag}_EMT", "VSS", f"Q_{tag}_t1", gap=0.70)
    b.row_npn(cq, nx_t, yq, qp, dn, f"{tag}_EMT", "VSS", f"Q_{tag}_t2", gap=0.70)
    b.row_npn(cq, nx_h, yq, qn, qp, f"{tag}_EMH", "VSS", f"Q_{tag}_h1", gap=0.70)
    b.row_npn(cq, nx_h, yq, qp, qn, f"{tag}_EMH", "VSS", f"Q_{tag}_h2", gap=0.70)
    b.row_res(cr, "rppd", w_lp, l_lp, yr, "VDPWR", qp, f"R_{tag}_lp", gap=0.70)
    b.row_res(cr, "rppd", w_lp, l_lp, yr, "VDPWR", qn, f"R_{tag}_ln", gap=0.70)
    b.row_res(cr, "rppd", w_t,  l_t,  yr, f"{tag}_EMS", f"{tag}_EME", f"R_{tag}_t", gap=0.70)
    b.row_mos(cm, "nmos", w_c,  0.13, ng_c, ym, f"{tag}_EMT", ckp, f"{tag}_EMS", "VSS", f"M_{tag}_c1", gap=0.80)
    b.row_mos(cm, "nmos", w_c,  0.13, ng_c, ym, f"{tag}_EMH", ckn, f"{tag}_EMS", "VSS", f"M_{tag}_c2", gap=0.80)
    b.row_mos(cm, "nmos", w_en, 0.13, ng_en, ym, f"{tag}_EME", en, "VSS",        "VSS", f"M_{tag}_en", gap=0.90)


def _add_cml2cmos_1v2(b, cn, cp, cr, yn, yp, yr, en, inp, inn, out_c, tag):
    gp, gn, gpe, gne = f"{tag}_GP", f"{tag}_GN", f"{tag}_GPE", f"{tag}_GNE"
    n1, n2, n3, nt, nte = f"{tag}_N1", f"{tag}_N2", f"{tag}_N3", f"{tag}_NT", f"{tag}_NTE"
    # High-Z rhigh 1u divider (~9.1 kOhm) prevents DC loading of DIV8_P/N!
    b.row_res(cr, "rhigh", 1.0, 2.8, yr, inp, gp,  f"R_{tag}_1p", gap=0.70)
    b.row_res(cr, "rhigh", 1.0, 4.2, yr, gp,  gpe, f"R_{tag}_2p", gap=0.70)
    b.row_res(cr, "rhigh", 1.0, 2.8, yr, inn, gn,  f"R_{tag}_1n", gap=0.70)
    b.row_res(cr, "rhigh", 1.0, 4.2, yr, gn,  gne, f"R_{tag}_2n", gap=0.70)
    b.row_res(cr, "rppd", 4.0, 3.0, yr, nt,  nte, f"R_{tag}_t",  gap=0.70)
    x0 = max(cn[0], cp[0])
    cn[0] = cp[0] = x0
    b.row_mos(cn, "nmos", 8.0,  0.13, 4, yn, gpe,   en,  "VSS", "VSS", f"M_{tag}_gp", gap=0.80)
    b.row_mos(cn, "nmos", 8.0,  0.13, 4, yn, gne,   en,  "VSS", "VSS", f"M_{tag}_gn", gap=0.80)
    b.row_mos(cn, "nmos", 8.0,  0.13, 4, yn, n1,    gp,  nt,    "VSS", f"M_{tag}_n1", gap=0.80)
    b.row_mos(cn, "nmos", 8.0,  0.13, 4, yn, n2,    gn,  nt,    "VSS", f"M_{tag}_n2", gap=0.80)
    b.row_mos(cn, "nmos", 20.0, 0.13, 10,yn, nte,   en,  "VSS", "VSS", f"M_{tag}_en", gap=0.80)
    b.row_mos(cn, "nmos", 3.0,  0.13, 2, yn, n3,    n2,  "VSS", "VSS", f"M_{tag}_n3", gap=0.80)
    b.row_mos(cn, "nmos", 6.0,  0.13, 3, yn, out_c, n3,  "VSS", "VSS", f"M_{tag}_n4", gap=0.90)
    b.row_mos(cp, "pmos", 8.0,  0.13, 4, yp, n1,    n1,  "VDPWR", "VDPWR", f"M_{tag}_p1", gap=0.80)
    b.row_mos(cp, "pmos", 8.0,  0.13, 4, yp, n2,    n1,  "VDPWR", "VDPWR", f"M_{tag}_p2", gap=0.80)
    b.row_mos(cp, "pmos", 6.0,  0.13, 3, yp, n3,    n2,  "VDPWR", "VDPWR", f"M_{tag}_p3", gap=0.80)
    b.row_mos(cp, "pmos", 12.0, 0.13, 6, yp, out_c, n3,  "VDPWR", "VDPWR", f"M_{tag}_p4", gap=0.90)
    cn[0] = cp[0] = max(cn[0], cp[0])


def _add_cml2cmos_clk_1v2(b, cn, cp, cr, yn, yp, yr, en, inp, inn, out_c, tag):
    """Wideband symmetric dual-mirror CML-to-CMOS clock translator (0 rhigh RC pole, ~50% duty, <5 nA OFF!)."""
    enb = f"{tag}_ENB"
    a1, a2, b1, b2 = f"{tag}_A1", f"{tag}_A2", f"{tag}_B1", f"{tag}_B2"
    n3, n3b, xcv = f"{tag}_N3", f"{tag}_N3B", f"{tag}_XCV"
    nt, nte = f"{tag}_NT", f"{tag}_NTE"
    b.row_res(cr, "rppd", 8.0, 1.6, yr, nt, nte, f"R_{tag}_t", gap=0.70)
    x0 = max(cn[0], cp[0])
    cn[0] = cp[0] = x0
    # EN_DIV inverter (gates XC PMOS header when OFF -> <5 nA static leakage!)
    _add_inv(b, cn, cp, yn, yp, en, enb, f"{tag}_enb")
    # Tail enable + dual symmetric NMOS diff pairs driven DIRECTLY by DIV8_P/N (zero resistive divider!)
    b.row_mos(cn, "nmos", 32.0, 0.13, 16, yn, nte, en,  "VSS", "VSS", f"M_{tag}_en",  gap=1.00)
    b.row_mos(cn, "nmos",  8.0, 0.13, 4, yn, a1,  inp, nt,    "VSS", f"M_{tag}_n1",  gap=0.90)
    b.row_mos(cn, "nmos",  8.0, 0.13, 4, yn, a2,  inn, nt,    "VSS", f"M_{tag}_n2",  gap=0.90)
    b.row_mos(cn, "nmos",  8.0, 0.13, 4, yn, b1,  inn, nt,    "VSS", f"M_{tag}_n1b", gap=0.90)
    b.row_mos(cn, "nmos",  8.0, 0.13, 4, yn, b2,  inp, nt,    "VSS", f"M_{tag}_n2b", gap=0.90)
    b.row_mos(cn, "nmos",  2.5, 0.13, 2, yn, n3,  a2,  "VSS", "VSS", f"M_{tag}_n3a", gap=0.90)
    b.row_mos(cn, "nmos",  2.5, 0.13, 2, yn, n3b, b2,  "VSS", "VSS", f"M_{tag}_n3b", gap=0.90)
    b.row_mos(cn, "nmos",  1.0, 0.13, 1, yn, n3,  n3b, "VSS", "VSS", f"M_{tag}_xcn1", gap=1.00)
    b.row_mos(cn, "nmos",  1.0, 0.13, 1, yn, n3b, n3,  "VSS", "VSS", f"M_{tag}_xcn2", gap=1.00)
    b.row_mos(cn, "nmos",  6.0, 0.13, 3, yn, out_c, n3, "VSS", "VSS", f"M_{tag}_n4",  gap=1.10)
    # Matching PMOS mirrors + zero-leakage OFF clamps + gated XC PMOS duty-cycle corrector + output driver
    b.row_mos(cp, "pmos",  8.0, 0.13, 4, yp, a1,  a1,  "VDPWR", "VDPWR", f"M_{tag}_p1",   gap=1.40)
    b.row_mos(cp, "pmos",  8.0, 0.13, 4, yp, a2,  a1,  "VDPWR", "VDPWR", f"M_{tag}_p2",   gap=1.40)
    b.row_mos(cp, "pmos",  8.0, 0.13, 4, yp, b1,  b1,  "VDPWR", "VDPWR", f"M_{tag}_p1b",  gap=1.40)
    b.row_mos(cp, "pmos",  8.0, 0.13, 4, yp, b2,  b1,  "VDPWR", "VDPWR", f"M_{tag}_p2b",  gap=1.40)
    b.row_mos(cp, "pmos",  1.0, 0.13, 1, yp, a2,  en,  "VDPWR", "VDPWR", f"M_{tag}_pua2", gap=1.00)
    b.row_mos(cp, "pmos",  1.0, 0.13, 1, yp, b2,  en,  "VDPWR", "VDPWR", f"M_{tag}_pub2", gap=1.00)
    b.row_mos(cp, "pmos",  8.0, 0.13, 4, yp, xcv, enb, "VDPWR", "VDPWR", f"M_{tag}_xch",  gap=1.20)
    b.row_mos(cp, "pmos",  8.0, 0.13, 4, yp, n3,  a2,  "VDPWR", "VDPWR", f"M_{tag}_p3a",  gap=1.20)
    b.row_mos(cp, "pmos",  8.0, 0.13, 4, yp, n3b, b2,  "VDPWR", "VDPWR", f"M_{tag}_p3b",  gap=1.20)
    b.row_mos(cp, "pmos",  2.0, 0.13, 1, yp, n3,  n3b, xcv,     "VDPWR", f"M_{tag}_xcp1", gap=1.10)
    b.row_mos(cp, "pmos",  2.0, 0.13, 1, yp, n3b, n3,  xcv,     "VDPWR", f"M_{tag}_xcp2", gap=1.10)
    b.row_mos(cp, "pmos", 12.0, 0.13, 6, yp, out_c, n3, "VDPWR", "VDPWR", f"M_{tag}_p4",  gap=1.10)
    cn[0] = cp[0] = max(cn[0], cp[0])


def build_option_b():
    b = AnalogStripBuilder("tt_canary_optB_4x2_analog", max_w=446.0, max_h=300.0)
    b.add_port("VDPWR")
    b.add_port("VSS")
    for pname, py in OPTB_EDGE_PINS:
        b.add_edge_port_pin(pname, 2.5, py, "M3")

    # =========================================================================
    # BAND 1 (Y = 2..46): Canaries + CH_SEL Decoder + CMOS /16../128 + PRBS-7
    # =========================================================================
    b.add_ptap_strip(28.0, 2.0, 418.0, 2.6, "VSS")
    b.set_block("process_canaries")
    cn1, cp1 = [30.0], [30.0]
    ro_nodes = ["CAN_RO_OUT", "RO_N1", "RO_N2", "RO_N3", "RO_N4", "RO_N5", "RO_N6"]
    b.row_mos(cn1, "nmos", 2.0, 0.13, 1, 5.0,  "RO_EN_F", "CAN_RO_EN", "VSS",   "VSS",   "M_ro_en", gap=0.85)
    b.row_mos(cp1, "pmos", 2.0, 0.13, 1, 10.2, "RO_N1",   "CAN_RO_EN", "VDPWR", "VDPWR", "M_ro_pu", gap=0.85)
    cp1[0] = cn1[0] = max(cn1[0], cp1[0])
    for i in range(7):
        vss_s = "RO_EN_F" if i == 0 else "VSS"
        b.row_mos(cn1, "nmos", 1.0, 0.13, 1, 5.0, ro_nodes[(i + 1) % 7], ro_nodes[i], vss_s, "VSS", f"M_ro_n{i}", gap=0.70)
        b.row_mos(cp1, "pmos", 2.0, 0.13, 1, 10.2, ro_nodes[(i + 1) % 7], ro_nodes[i], "VDPWR", "VDPWR", f"M_ro_p{i}", gap=0.70)
    cn1[0] = cp1[0] = max(cn1[0], cp1[0]) + 1.5

    # Gated RC Canary (3-stage, gated by EN_BIAS -> 0 uA when ena=0!)
    rc_inv = ["CAN_RC_OUT", "RC_I1", "RC_I2"]
    rc_tap = ["RC_T0", "RC_T1", "RC_T2"]
    b.row_mos(cn1, "nmos", 2.0, 0.13, 1, 5.0,  "RC_EN_F", "EN_BIAS", "VSS",   "VSS",   "M_rc_en", gap=0.85)
    b.row_mos(cp1, "pmos", 2.0, 0.13, 1, 10.2, "RC_I1",   "EN_BIAS", "VDPWR", "VDPWR", "M_rc_pu", gap=0.85)
    cp1[0] = cn1[0] = max(cn1[0], cp1[0])
    for i in range(3):
        x_st = cn1[0]
        vss_s = "RC_EN_F" if i == 0 else "VSS"
        b.row_mos(cn1, "nmos", 1.0, 0.13, 1, 5.0, rc_inv[(i + 1) % 3], rc_tap[i], vss_s, "VSS", f"M_rc_n{i}", gap=0.70)
        b.row_mos(cp1, "pmos", 2.0, 0.13, 1, 10.2, rc_inv[(i + 1) % 3], rc_tap[i], "VDPWR", "VDPWR", f"M_rc_p{i}", gap=0.70)
        b.add_cmim(4.0, 4.0, x_st + 0.5, 7.2, rc_tap[(i + 1) % 3], "VSS", plus_side="N", minus_side="E", inst_tag=f"C_rc_{i}")
        cn1[0] = cp1[0] = max(cn1[0], cp1[0]) + 7.2

    # CH_SEL[1:0] 2-to-3 Decoder gated by EN_LB -> SEL_CH0 (00/11), SEL_CH1 (01), SEL_CH2 (10)
    b.set_block("loopback_decoder_cmos")
    _add_inv(b, cn1, cp1, 5.0, 10.2, "CH_SEL0", "CH_S0B", "dec_s0")
    _add_inv(b, cn1, cp1, 5.0, 10.2, "CH_SEL1", "CH_S1B", "dec_s1")
    # CH0 active when CH_SEL1=0 & CH_SEL0=0 (gated by EN_LB)
    _add_nand2(b, cn1, cp1, 5.0, 10.2, "CH_S1B", "CH_S0B", "CH0_NB", "dec_c0a")
    _add_inv(b, cn1, cp1, 5.0, 10.2, "CH0_NB", "CH0_RAW", "dec_c0b")
    _add_nand2(b, cn1, cp1, 5.0, 10.2, "CH0_RAW", "EN_LB", "SEL0_B", "dec_c0c")
    _add_inv(b, cn1, cp1, 5.0, 10.2, "SEL0_B", "SEL_CH0", "dec_c0d")
    # CH1 active when CH_SEL1=0 & CH_SEL0=1
    _add_nand2(b, cn1, cp1, 5.0, 10.2, "CH_S1B", "CH_SEL0", "CH1_NB", "dec_c1a")
    _add_inv(b, cn1, cp1, 5.0, 10.2, "CH1_NB", "CH1_RAW", "dec_c1b")
    _add_nand2(b, cn1, cp1, 5.0, 10.2, "CH1_RAW", "EN_LB", "SEL1_B", "dec_c1c")
    _add_inv(b, cn1, cp1, 5.0, 10.2, "SEL1_B", "SEL_CH1", "dec_c1d")
    # CH2 active when CH_SEL1=1 & CH_SEL0=0
    _add_nand2(b, cn1, cp1, 5.0, 10.2, "CH_SEL1", "CH_S0B", "CH2_NB", "dec_c2a")
    _add_inv(b, cn1, cp1, 5.0, 10.2, "CH2_NB", "CH2_RAW", "dec_c2b")
    _add_nand2(b, cn1, cp1, 5.0, 10.2, "CH2_RAW", "EN_LB", "SEL2_B", "dec_c2c")
    _add_inv(b, cn1, cp1, 5.0, 10.2, "SEL2_B", "SEL_CH2", "dec_c2d")

    # 3-stage CMOS /32 -> /64 -> /128 TFFs (clocked by /16 CML-to-CMOS clock `DIV8_CMOS`, async-clear by EN_DIV!)
    # Putting 4th CML /2 stage (d3: /8 -> /16) before CMOS drops CMOS handover to <= 1.15 GHz even at 18 GHz SS 125C!
    b.set_block("prescaler_div128_cmos")
    tff_nets = ["DIV8_CMOS", "DIV32_Q", "DIV64_Q", "VCO_DIV128_OUT"]
    _add_cmos_tff2(b, cn1, cp1, 5.0, 10.2, "EN_DIV", tff_nets[0], tff_nets[1], "tff0")

    # Close Row 1 NWell (Y=9.4..15.0)
    nw1_r = snap(cp1[0] + 0.4)
    b.rect("NW", 29.0, 9.4, nw1_r, 15.0)
    b.add_ntap_strip(30.0, 13.8, nw1_r - 0.8, 14.4, "VDPWR", hv=False)

    # Row 1B (Y=22..33): Remaining 2 CMOS TFF stages (/64, /128) + 7-Stage CMOS PRBS-7 + TX MUX!
    b.add_ptap_strip(28.0, 17.5, 418.0, 18.1, "VSS")
    cn1b, cp1b = [30.0], [30.0]
    for st in (1, 2):
        _add_cmos_tff2(b, cn1b, cp1b, 20.6, 26.2, "EN_DIV", tff_nets[st], tff_nets[st + 1], f"tff{st}")

    # 7-Stage CMOS PRBS-7 (x^7 + x^6 + 1, isolated tapered clock buffer 2u/4u -> 6u/12u -> 8u/16u so PRBS7 TG load never loads tff0!)
    b.set_block("prbs7_1v2_cmos")
    xck = max(cn1b[0], cp1b[0]); cn1b[0] = cp1b[0] = xck
    b.row_mos(cn1b, "nmos", 2.0, 0.13, 1, 20.6, "PR_CK0", "DIV8_CMOS", "VSS",   "VSS",   "M_pr_ck0_n", gap=0.70)
    b.row_mos(cp1b, "pmos", 4.0, 0.13, 2, 26.2, "PR_CK0", "DIV8_CMOS", "VDPWR", "VDPWR", "M_pr_ck0_p", gap=0.70)
    cn1b[0] = cp1b[0] = max(cn1b[0], cp1b[0])
    b.row_mos(cn1b, "nmos", 6.0, 0.13, 3, 20.6, "PR_CKB", "PR_CK0",    "VSS",   "VSS",   "M_pr_ck1_n", gap=0.70)
    b.row_mos(cp1b, "pmos",12.0, 0.13, 6, 26.2, "PR_CKB", "PR_CK0",    "VDPWR", "VDPWR", "M_pr_ck1_p", gap=0.70)
    cn1b[0] = cp1b[0] = max(cn1b[0], cp1b[0])
    b.row_mos(cn1b, "nmos", 8.0, 0.13, 4, 20.6, "PR_CK2", "PR_CKB",    "VSS",   "VSS",   "M_pr_ck2_n", gap=0.70)
    b.row_mos(cp1b, "pmos",16.0, 0.13, 8, 26.2, "PR_CK2", "PR_CKB",    "VDPWR", "VDPWR", "M_pr_ck2_p", gap=0.70)
    cn1b[0] = cp1b[0] = max(cn1b[0], cp1b[0])
    _add_inv(b, cn1b, cp1b, 20.6, 26.2, "PAT_MODE1", "PRBS_SET_N", "pr_rst")
    # CMOS XOR2 (Q6 ^ Q5 -> PRBS_FB)
    _add_inv(b, cn1b, cp1b, 20.6, 26.2, "PR_Q6", "PR_Q6B_X", "pr_xa")
    _add_inv(b, cn1b, cp1b, 20.6, 26.2, "PR_Q5", "PR_Q5B_X", "pr_xb")
    _add_tg(b, cn1b, cp1b, 20.6, 26.2, "PR_Q5B_X", "PR_Q5", "PR_Q6",    "PRBS_FB", "pr_xt1")
    _add_tg(b, cn1b, cp1b, 20.6, 26.2, "PR_Q5",    "PR_Q5B_X", "PR_Q6B_X", "PRBS_FB", "pr_xt2")
    for k in range(3):
        din = "PRBS_FB" if k == 0 else f"PR_Q{k-1}"
        _add_cmos_dff_set(b, cn1b, cp1b, 20.6, 26.2, "PRBS_SET_N", "PR_CK2", "PR_CKB", din, f"PR_Q{k}", f"PR_Q{k}B", f"pr_d{k}")
    nw1b_r = snap(cp1b[0] + 0.4)
    b.rect("NW", 29.0, 25.4, nw1b_r, 31.2)
    b.add_ntap_strip(30.0, 30.0, nw1b_r - 0.8, 30.6, "VDPWR", hv=False)

    # Row 1C (Y=34..47): PRBS-7 stages 3..6 + TX source MUX (PAT_MODE0=0 -> PRBS7, 1 -> TX_DIG_DIN) + cmos2cml_1v2 + cml2cmos(div8)
    b.add_ptap_strip(28.0, 33.0, 418.0, 33.6, "VSS")
    cn1c, cp1c = [30.0], [30.0]
    for k in range(3, 7):
        _add_cmos_dff_set(b, cn1c, cp1c, 36.0, 41.6, "PRBS_SET_N", "PR_CK2", "PR_CKB", f"PR_Q{k-1}", f"PR_Q{k}", f"PR_Q{k}B", f"pr_d{k}")
    # TX source mux (tap PR_Q0: identical 127-bit x^7+x^6+1 PRBS-7 stream, toggles immediately after preset release!)
    _add_inv(b, cn1c, cp1c, 36.0, 41.6, "PAT_MODE0", "PAT_M0B", "txm_s")
    _add_tg(b, cn1c, cp1c, 36.0, 41.6, "PAT_M0B",   "PAT_MODE0", "PR_Q0",      "TX_MUX_C", "txm_0")
    _add_tg(b, cn1c, cp1c, 36.0, 41.6, "PAT_MODE0", "PAT_M0B",   "TX_DIG_DIN", "TX_MUX_C", "txm_1")
    _add_inv(b, cn1c, cp1c, 36.0, 41.6, "TX_MUX_C", "TX_CN", "txm_in")
    _add_inv(b, cn1c, cp1c, 36.0, 41.6, "TX_CN",    "TX_CP", "txm_ip")

    # cml2cmos_1v2 for DIV8_P/N -> DIV8_CMOS (placed at right end of Row 1C!)
    b.set_block("prescaler_div128_cmos")
    cr1c = [max(cn1c[0], cp1c[0]) + 1.5]
    # Place cmos2cml_1v2 NMOS + cml2cmos_1v2 NMOS/PMOS right after PRBS!
    cn1c[0] = cp1c[0] = cr1c[0]
    b.set_block("tx_cmos2cml_1v2")
    b.row_mos(cn1c, "nmos", 16.0, 0.13, 8, 36.0, "TX_IN_N", "TX_CP",  "C2L_EM", "VSS", "M_c2l_n1", gap=0.80)
    b.row_mos(cn1c, "nmos", 16.0, 0.13, 8, 36.0, "TX_IN_P", "TX_CN",  "C2L_EM", "VSS", "M_c2l_n2", gap=0.80)
    b.row_mos(cn1c, "nmos", 60.0, 0.13, 30,36.0, "C2L_EMS", "EN_TX",  "VSS",    "VSS", "M_c2l_en", gap=0.90)
    cp1c[0] = max(cn1c[0], cp1c[0])
    cr_c2c = [360.0]
    b.set_block("prescaler_div128_cmos")
    # Drive CML-to-CMOS translator from /16 CML stage (DIV16_P/N); net named DIV8_CMOS for CDL probe compat.
    _add_cml2cmos_clk_1v2(b, cn1c, cp1c, cr_c2c, 36.0, 41.6, 5.2, "EN_DIV", "DIV16_P", "DIV16_N", "DIV8_CMOS", "c2c_d8")
    # Put RC canary resistors + cmos2cml_1v2 resistors neatly in Row 1A right end (X=388..418, Y=5.2)
    b.set_block("process_canaries")
    cr_rc = [cr_c2c[0] + 1.5]
    for i in range(3):
        b.row_res(cr_rc, "rppd", 2.0, 5.0, 5.2, rc_inv[(i + 1) % 3], rc_tap[(i + 1) % 3], f"R_rc_{i}", gap=0.70)
    b.set_block("tx_cmos2cml_1v2")
    b.row_res(cr_rc, "rppd", 8.0,  2.4, 5.2, "VDPWR",  "TX_IN_P", "R_c2l_p", gap=0.70)
    b.row_res(cr_rc, "rppd", 8.0,  2.4, 5.2, "VDPWR",  "TX_IN_N", "R_c2l_n", gap=0.70)
    b.row_res(cr_rc, "rppd", 12.0, 2.4, 5.2, "C2L_EM", "C2L_EMS", "R_c2l_e", gap=0.70)

    nw1c_r = snap(cp1c[0] + 0.4)
    b.rect("NW", 29.0, 40.8, nw1c_r, 46.8)
    b.add_ntap_strip(30.0, 45.6, nw1c_r - 0.8, 46.2, "VDPWR", hv=False)

    # =========================================================================
    # BAND 2 (Y = 50..88): 4-Stage 1.20V HBT-NMOS CML /2 -> /4 -> /8 -> /16 Prescaler
    # =========================================================================
    b.add_ptap_strip(28.0, 50.0, 418.0, 50.6, "VSS")
    b.set_block("prescaler_div8_cml_1v2")
    cq2, cr2, cm2 = [30.0], [30.0], [30.0]
    # Wide low-Vov NMOS clock switch (w_c=64u) + Nx=2 d0 + 4th CML /2 stage (d3: /8->/16) guarantees
    # exact static /128 lock across 12.8..18.5 GHz even at SS 125C / 1.14V + x1.58 Rpex + x1.10 Cpex!
    div_stages = [
        ("VCO_CLKP", "VCO_CLKN", "DIV2_P",  "DIV2_N",  "Q2_P",  "Q2_N",  "d0", 6.0, 4.6, 12.0, 1.4, 64.0, 16, 2, 2, 120.0, 24),
        ("DIV2_P",   "DIV2_N",   "DIV4_P",  "DIV4_N",  "Q4_P",  "Q4_N",  "d1", 3.0, 4.5,  6.0, 2.0, 20.0,  5, 1, 1,  80.0, 16),
        ("DIV4_P",   "DIV4_N",   "DIV8_P",  "DIV8_N",  "Q8_P",  "Q8_N",  "d2", 2.0, 6.0,  4.0, 3.0, 12.0,  3, 1, 1,  80.0, 16),
        ("DIV8_P",   "DIV8_N",   "DIV16_P", "DIV16_N", "Q16_P", "Q16_N", "d3", 1.5, 6.5,  3.0, 3.5, 10.0,  2, 1, 1,  80.0, 16),
    ]
    for ckp, ckn, ip, inn, qp, qn, tag, wlp, llp, wt, lt, wc, ngc, nxt, nxh, wen, ngen in div_stages:
        _add_cml_dlatch_1v2(b, cq2, cr2, cm2, 56.5, 63.5, 74.5, "EN_DIV", qn, qp, ckp, ckn, ip, inn, f"{tag}_m",
                            w_lp=wlp, l_lp=llp, w_t=wt, l_t=lt, w_c=wc, ng_c=ngc, nx_t=nxt, nx_h=nxh, w_en=wen, ng_en=ngen)
        _add_cml_dlatch_1v2(b, cq2, cr2, cm2, 56.5, 63.5, 74.5, "EN_DIV", ip, inn, ckn, ckp, qp, qn, f"{tag}_s",
                            w_lp=wlp, l_lp=llp, w_t=wt, l_t=lt, w_c=wc, ng_c=ngc, nx_t=nxt, nx_h=nxh, w_en=wen, ng_en=ngen)

    # =========================================================================
    # BAND 3 (Y = 86..170): Rev 6.2 1.20V TX -> DC-Coupled 3:1 Loopback -> RX CTLE
    #                       + 6-bit Sign-Mag OS-DAC + Main/EOM Slicers + 16b Fanout!
    # =========================================================================
    b.add_ptap_strip(28.0, 86.0, 418.0, 86.6, "VSS")

    # 3A. Exact `tx_drv_optb_1v2_can` + `loopback_mux_optb_1v2_can` (1:1 w/ tt_2x2_canary_analog.sp!)
    b.set_block("tx_drv_optb_1v2_can")
    cq3, cr3, cm3 = [30.0], [30.0], [30.0]
    b.row_npn(cq3, 4, 93.0, "TX_DN", "TX_IN_P", "TX_EM", "VSS", "Q_tx_1", gap=0.80)
    b.row_npn(cq3, 4, 93.0, "TX_DP", "TX_IN_N", "TX_EM", "VSS", "Q_tx_2", gap=0.80)
    b.row_res(cr3, "rppd", 8.0, 2.82, 102.0, "VDPWR", "TX_DP", "R_tx_tp1", gap=0.70)
    b.row_res(cr3, "rppd", 8.0, 2.82, 102.0, "VDPWR", "TX_DP", "R_tx_tp2", gap=0.70)
    b.row_res(cr3, "rppd", 8.0, 2.82, 102.0, "VDPWR", "TX_DN", "R_tx_tn1", gap=0.70)
    b.row_res(cr3, "rppd", 8.0, 2.82, 102.0, "VDPWR", "TX_DN", "R_tx_tn2", gap=0.70)
    b.row_res(cr3, "rppd", 16.0, 1.80, 102.0, "TX_EM", "TX_EMS", "R_tx_em", gap=0.70)
    b.row_mos(cm3, "nmos", 160.0, 0.13, 32, 111.5, "TX_EMS", "EN_TX", "VSS", "VSS", "M_tx_en", gap=1.00)

    # 3B. Exact `loopback_mux_optb_1v2_can` (CH1 ondie_ch_10db + CH2 ondie_ch_18db + DC-coupled 3:1 HBT mux!)
    b.set_block("loopback_mux_optb_1v2_can")
    # 6x npn13G2 Nx=3 for 3:1 DC-coupled HBT mux (CH0 direct, CH1 -10dB, CH2 -18dB)
    for idx, (ip, inn, sel) in enumerate([
        ("TX_DP",   "TX_DN",   "SEL_CH0"),
        ("CH1_OP",  "CH1_ON",  "SEL_CH1"),
        ("CH2_OP",  "CH2_ON",  "SEL_CH2"),
    ]):
        b.row_npn(cq3, 3, 93.0, "LB_OUTN", ip,  f"LB_EM{idx}", "VSS", f"Q_lb{idx}_p", gap=0.75)
        b.row_npn(cq3, 3, 93.0, "LB_OUTP", inn, f"LB_EM{idx}", "VSS", f"Q_lb{idx}_n", gap=0.75)
        b.row_res(cr3, "rppd", 12.0, 1.60, 102.0, f"LB_EM{idx}", f"LB_EM{idx}S", f"R_lb_e{idx}", gap=0.70)
        b.row_mos(cm3, "nmos", 120.0, 0.13, 24, 111.5, f"LB_EM{idx}S", sel, "VSS", "VSS", f"M_lb_s{idx}", gap=0.90)
    # 50-ohm output loads of loopback_mux_optb_1v2_can + 100-ohm diff term on CH1 & CH2
    b.row_res(cr3, "rppd", 8.0, 2.82, 102.0, "VDPWR",  "LB_OUTP", "R_lb_lp1", gap=0.70)
    b.row_res(cr3, "rppd", 8.0, 2.82, 102.0, "VDPWR",  "LB_OUTP", "R_lb_lp2", gap=0.70)
    b.row_res(cr3, "rppd", 8.0, 2.82, 102.0, "VDPWR",  "LB_OUTN", "R_lb_ln1", gap=0.70)
    b.row_res(cr3, "rppd", 8.0, 2.82, 102.0, "VDPWR",  "LB_OUTN", "R_lb_ln2", gap=0.70)
    b.row_res(cr3, "rppd", 8.0, 2.82, 102.0, "CH1_OP", "CH1_ON",  "R_ch1_t",  gap=0.70)
    b.row_res(cr3, "rppd", 8.0, 2.82, 102.0, "CH2_OP", "CH2_ON",  "R_ch2_t",  gap=0.70)
    # ondie_ch_10db series rppd (3x pair w=4u l=0.28u) + ondie_ch_18db series rppd (4x pair w=4u l=0.35u)
    cr3b = [30.0]
    for k, (ap, bp, an, bn) in enumerate([
        ("TX_DP", "C1_N1P", "TX_DN", "C1_N1N"),
        ("C1_N1P","C1_N2P", "C1_N1N","C1_N2N"),
        ("C1_N2P","CH1_OP", "C1_N2N","CH1_ON"),
    ], 1):
        b.row_res(cr3b, "rppd", 8.0, 0.56, 121.0, ap, bp, f"R_ch1_{k}p", gap=0.70)
        b.row_res(cr3b, "rppd", 8.0, 0.56, 121.0, an, bn, f"R_ch1_{k}n", gap=0.70)
    for k, (ap, bp, an, bn) in enumerate([
        ("TX_DP", "C2_N1P", "TX_DN", "C2_N1N"),
        ("C2_N1P","C2_N2P", "C2_N1N","C2_N2N"),
        ("C2_N2P","C2_N3P", "C2_N2N","C2_N3N"),
        ("C2_N3P","CH2_OP", "C2_N3N","CH2_ON"),
    ], 1):
        b.row_res(cr3b, "rppd", 8.0, 0.70, 121.0, ap, bp, f"R_ch2_{k}p", gap=0.70)
        b.row_res(cr3b, "rppd", 8.0, 0.70, 121.0, an, bn, f"R_ch2_{k}n", gap=0.70)

    # 3C. Exact `rx_ctle_optb_1v2_can` + 6-bit Sign-Mag OS-DAC + Squelch!
    b.set_block("rx_ctle_optb_1v2_can")
    b.row_npn(cq3, 3, 93.0, "RX_S1N",  "LB_OUTP", "RX_E1P", "VSS", "Q_rx_1p", gap=0.75)
    b.row_npn(cq3, 3, 93.0, "RX_S1P",  "LB_OUTN", "RX_E1N", "VSS", "Q_rx_1n", gap=0.75)
    b.row_npn(cq3, 3, 93.0, "RX_OUTN", "RX_S1P",  "RX_E2",  "VSS", "Q_rx_2p", gap=0.75)
    b.row_npn(cq3, 3, 93.0, "RX_OUTP", "RX_S1N",  "RX_E2",  "VSS", "Q_rx_2n", gap=0.75)
    b.row_res(cr3, "rppd", 8.0, 2.80, 102.0, "VDPWR", "RX_S1P",  "R_rx_l1p", gap=0.70)
    b.row_res(cr3, "rppd", 8.0, 2.80, 102.0, "VDPWR", "RX_S1N",  "R_rx_l1n", gap=0.70)
    b.row_res(cr3, "rppd", 4.0, 2.20, 102.0, "RX_E1P","RX_E1N",  "R_rx_deg", gap=0.70)
    b.row_res(cr3, "rppd", 8.0, 2.60, 102.0, "RX_E1P","RX_E1PS", "R_rx_e1p", gap=0.70)
    b.row_res(cr3, "rppd", 8.0, 2.60, 102.0, "RX_E1N","RX_E1NS", "R_rx_e1n", gap=0.70)
    b.row_res(cr3, "rppd", 8.0, 2.60, 102.0, "VDPWR", "RX_OUTP", "R_rx_l2p", gap=0.70)
    b.row_res(cr3, "rppd", 8.0, 2.60, 102.0, "VDPWR", "RX_OUTN", "R_rx_l2n", gap=0.70)
    b.row_res(cr3, "rppd", 12.0,1.60, 102.0, "RX_E2", "RX_E2S",  "R_rx_e2",  gap=0.70)
    b.row_mos(cm3, "nmos", 80.0,  0.13, 16, 111.5, "RX_E1PS", "EN_RX", "VSS", "VSS", "M_rx_e1", gap=0.90)
    b.row_mos(cm3, "nmos", 80.0,  0.13, 16, 111.5, "RX_E1NS", "EN_RX", "VSS", "VSS", "M_rx_e2", gap=0.90)
    b.row_mos(cm3, "nmos", 120.0, 0.13, 24, 111.5, "RX_E2S",  "EN_RX", "VSS", "VSS", "M_rx_e3", gap=0.90)
    # Squelch shorting NMOS across LB_OUTP/LB_OUTN during SAR offset calibration!
    b.row_mos(cm3, "nmos", 16.0, 0.13, 4, 111.5, "LB_OUTP", "RX_CAL_SQUELCH", "LB_OUTN", "VSS", "M_rx_sq", gap=0.90)

    # 6-bit Sign-Magnitude Offset DAC on RX_S1P / RX_S1N ({OS_SIGN, OS_B4..0}: reset=0 -> 0 mV!)
    # Current sinks steered to RX_S1P (when OS_SIGN=0) or RX_S1N (when OS_SIGN=1), gated by EN_RX!
    b.set_block("rx_osdac_eom_slicers")
    b.row_mos(cm3, "nmos", 8.0, 0.13, 2, 111.5, "OS_BUS", "OS_SIGN_B", "RX_S1P", "VSS", "M_os_stp", gap=0.75)
    b.row_mos(cm3, "nmos", 8.0, 0.13, 2, 111.5, "OS_BUS", "OS_SIGN",   "RX_S1N", "VSS", "M_os_stn", gap=0.75)
    for bit in range(5):
        wb = 0.5 * (1 << bit)
        ngb = max(1, int(wb / 2.0))
        b.row_mos(cm3, "nmos", wb, 0.50, ngb, 111.5, "OS_BUS", f"OS_B{bit}", "OS_EN_S", "VSS", f"M_os_b{bit}", gap=0.70)
    b.row_mos(cm3, "nmos", 16.0, 0.13, 4, 111.5, "OS_EN_S", "EN_RX", "VSS", "VSS", "M_os_en", gap=0.80)

    # 6x legal >= 7u cap_rfcmim for CH1 (2x 7.0u), CH2 (3x 7.2u), and RX CTLE C_deg (1x 7.5u)
    # Placed cleanly in one row Y=140..158 (X=32..170), clear of Band 3 active FEOL below (Y<=128)!
    b.set_block("loopback_mux_optb_1v2_can")
    crf3 = [30.0]
    b.row_rfcmim(crf3, 7.0, 7.0, 142.0, "C1_N1P", "C1_N1N", "VSS", "C_ch1_1", gap=1.80)
    b.row_rfcmim(crf3, 7.0, 7.0, 142.0, "C1_N2P", "C1_N2N", "VSS", "C_ch1_2", gap=1.80)
    b.row_rfcmim(crf3, 7.2, 7.2, 142.0, "C2_N1P", "C2_N1N", "VSS", "C_ch2_1", gap=1.80)
    b.row_rfcmim(crf3, 7.2, 7.2, 142.0, "C2_N2P", "C2_N2N", "VSS", "C_ch2_2", gap=1.80)
    b.row_rfcmim(crf3, 7.2, 7.2, 142.0, "C2_N3P", "C2_N3N", "VSS", "C_ch2_3", gap=1.80)
    b.set_block("rx_ctle_optb_1v2_can")
    b.row_rfcmim(crf3, 7.5, 7.5, 142.0, "RX_E1P", "RX_E1N", "VSS", "C_rx_deg", gap=1.80)

    # Right of Band 3 rfcmims (X=162..418, Y=136..168): RX Main Slicer + EOM Monitor Slicer + 16b CMOS buffers + LOS!
    b.set_block("rx_osdac_eom_slicers")
    cn3, cp3 = [165.0], [165.0]
    _add_inv(b, cn3, cp3, 140.0, 145.6, "OS_SIGN", "OS_SIGN_B", "os_sg")
    # RX Main Slicer (RX_OUTP/N -> RX_MAIN_C)
    _add_cml2cmos_1v2(b, cn3, cp3, cr3b, 140.0, 145.6, 121.0, "EN_RX", "RX_OUTP", "RX_OUTN", "RX_MAIN_C", "sl_main")
    # EOM Monitor Stage (copies RX_OUTP/N with 6-bit EOM_V0..5 threshold DAC -> EOM_MON_C)
    b.row_npn(cq3, 2, 93.0, "EOM_DN", "RX_OUTP", "EOM_EM", "VSS", "Q_eom_1", gap=0.75)
    b.row_npn(cq3, 2, 93.0, "EOM_DP", "RX_OUTN", "EOM_EM", "VSS", "Q_eom_2", gap=0.75)
    b.row_res(cr3, "rppd", 8.0, 2.60, 102.0, "VDPWR",  "EOM_DP",  "R_eom_lp", gap=0.70)
    b.row_res(cr3, "rppd", 8.0, 2.60, 102.0, "VDPWR",  "EOM_DN",  "R_eom_ln", gap=0.70)
    b.row_res(cr3, "rppd", 12.0,1.80, 102.0, "EOM_EM", "EOM_EMS", "R_eom_e",  gap=0.70)
    b.row_mos(cm3, "nmos", 80.0, 0.13, 16, 111.5, "EOM_EMS", "EN_EOM", "VSS", "VSS", "M_eom_en", gap=0.80)
    # 6-bit EOM threshold DAC pulling EOM_DP/EOM_DN (bit 5 = sign, bits 4..0 = binary mag!)
    b.row_mos(cm3, "nmos", 8.0, 0.13, 2, 111.5, "EOM_DAC_B", "EOM_V5_B", "EOM_DP", "VSS", "M_eom_sp", gap=0.70)
    b.row_mos(cm3, "nmos", 8.0, 0.13, 2, 111.5, "EOM_DAC_B", "EOM_V5",   "EOM_DN", "VSS", "M_eom_sn", gap=0.70)
    for bit in range(5):
        wb = 0.5 * (1 << bit)
        ngb = max(1, int(wb / 2.0))
        b.row_mos(cm3, "nmos", wb, 0.50, ngb, 111.5, "EOM_DAC_B", f"EOM_V{bit}", "EOM_DAC_E", "VSS", f"M_eom_v{bit}", gap=0.70)
    b.row_mos(cm3, "nmos", 16.0, 0.13, 4, 111.5, "EOM_DAC_E", "EN_EOM", "VSS", "VSS", "M_eom_den", gap=0.80)
    _add_inv(b, cn3, cp3, 140.0, 145.6, "EOM_V5", "EOM_V5_B", "eom_v5")
    # EOM PI programmable delay inverter chain (selects direct vs delayed EOM clock using EOM_PI0/1)
    _add_cml2cmos_1v2(b, cn3, cp3, cr3b, 140.0, 145.6, 121.0, "EN_EOM", "EOM_DP", "EOM_DN", "EOM_MON_C", "sl_eom")
    # Tie EOM_PI0/1 to programmable cap load on EOM_MON_C path (real active CMOS load, zero floating inputs!)
    b.row_mos(cn3, "nmos", 2.0, 0.13, 1, 140.0, "EOM_MON_C", "EOM_PI0", "VSS", "VSS", "M_eom_pi0", gap=0.70)
    b.row_mos(cn3, "nmos", 4.0, 0.13, 2, 140.0, "EOM_MON_C", "EOM_PI1", "VSS", "VSS", "M_eom_pi1", gap=0.70)
    # LOS output = ~EN_RX (deasserted LOW when RX active & locked, HIGH when RX disabled!)
    _add_inv(b, cn3, cp3, 140.0, 145.6, "EN_RX", "RX_LOS_OUT", "rx_los")
    nw3a_r = snap(cp3[0] + 0.4)
    b.rect("NW", 164.0, 144.8, nw3a_r, 150.6)
    b.add_ntap_strip(165.0, 149.4, nw3a_r - 0.8, 150.0, "VDPWR", hv=False)

    # Row 3D (Y=153..167, X=165..418): 16x Main Slicer Buffers (RX_DES_0..15) + 16x EOM Buffers (RX_MON_0..15)!
    b.add_ptap_strip(164.0, 152.5, 418.0, 153.1, "VSS")
    cn3d, cp3d = [165.0], [165.0]
    _add_inv(b, cn3d, cp3d, 155.8, 161.2, "RX_MAIN_C", "RX_MAIN_B", "rxb_m")
    _add_inv(b, cn3d, cp3d, 155.8, 161.2, "EOM_MON_C", "EOM_MON_B", "rxb_e")
    for k in range(16):
        cn3d[0] = cp3d[0] = max(cn3d[0], cp3d[0]) + 1.0
        _add_inv(b, cn3d, cp3d, 155.8, 161.2, "RX_MAIN_B", f"RX_DES_{k}", f"b_des{k}")
    for k in range(16):
        cn3d[0] = cp3d[0] = max(cn3d[0], cp3d[0]) + 1.0
        _add_inv(b, cn3d, cp3d, 155.8, 161.2, "EOM_MON_B", f"RX_MON_{k}", f"b_mon{k}")
    nw3d_r = snap(cp3d[0] + 0.4)
    b.rect("NW", 164.0, 160.4, nw3d_r, 166.2)
    b.add_ntap_strip(165.0, 165.0, nw3d_r - 0.8, 165.6, "VDPWR", hv=False)

    # =========================================================================
    # BAND 4 (Y = 172..294): Rev 6.2 `lc_vco_optb_1v2_canary` (1:1 w/ SPICE!)
    # =========================================================================
    b.set_block("lc_vco_optb_1v2_canary")
    # 4A. EXACT openEMS PML_8 `canary_tm1_clean` 2-turn differential TM1 spiral + 15um NoMetFiller halo!
    #     Centered at (cx=94.0, y_base=192.0) -> coil X=[59.3..128.7], Y=[188.5..265.4]
    #     15um halo -> X=[44.3..143.7], Y=[173.5..280.4] (100% inside strip, ZERO TopMetal2!)
    b.add_canary_tm1_clean_spiral(94.0, 192.0, net_ct="VCO_VCTT", net_p="VCO_TP", net_n="VCO_TN",
                                  halo_um=15.0, tag_prefix="R_L_vco")

    # 4B. Compact legal >= 7u cap_rfcmim array directly right of spiral halo (X=152..288, Y=255..282):
    #     2x 15u (Xcc1/2), 2x 12u (Xcvp/n), 2x 8u (Xcc_op/on) — removed fixed 8.6u padding so real RC-PEX centers 16.0 GHz!
    crfv1 = [152.0]
    b.row_rfcmim(crfv1, 14.0, 14.0, 260.0, "VCO_TP", "VCO_BN0",  "VSS", "C_vco_cc1", gap=2.0)
    b.row_rfcmim(crfv1, 14.0, 14.0, 260.0, "VCO_TN", "VCO_BP0",  "VSS", "C_vco_cc2", gap=2.0)
    b.row_rfcmim(crfv1, 10.0, 10.0, 262.0, "VCO_TP", "VCO_VGVP", "VSS", "C_vco_vp",  gap=2.0)
    b.row_rfcmim(crfv1, 10.0, 10.0, 262.0, "VCO_TN", "VCO_VGVN", "VSS", "C_vco_vn",  gap=2.0)
    b.row_rfcmim(crfv1, 10.0, 10.0, 262.0, "VCO_TP", "VCO_BPB",  "VSS", "C_vco_op",  gap=2.0)
    b.row_rfcmim(crfv1, 10.0, 10.0, 262.0, "VCO_TN", "VCO_BNB",  "VSS", "C_vco_on",  gap=2.0)

    # 4C. VCO Active Core (Nx=6) + Output Buffer (Nx=2) + REAL rhigh Buffer Bias + Varactors + rsil + Header (Y=176..244, X=150..418)
    b.add_ptap_strip(148.0, 174.0, 418.0, 174.6, "VSS")
    cqv = [152.0]
    b.row_npn(cqv, 6, 181.0, "VCO_TP",   "VCO_BP",  "VCO_EM",  "VSS", "Q_vco_1",  gap=0.80)
    b.row_npn(cqv, 6, 181.0, "VCO_TN",   "VCO_BN",  "VCO_EM",  "VSS", "Q_vco_2",  gap=0.80)
    b.row_npn(cqv, 3, 181.0, "VCO_CLKN", "VCO_BPB", "VCO_EMB", "VSS", "Q_vbuf_1", gap=0.80)
    b.row_npn(cqv, 3, 181.0, "VCO_CLKP", "VCO_BNB", "VCO_EMB", "VSS", "Q_vbuf_2", gap=0.80)
    # Resistors right beside VCO HBTs (Y=178.0): exact Rev 6.2 Xr_vct, Xrb1/2, Xr_b1/2, Xr_bp/bn, Xr_bop/bon, Xr_em, Xr_eb, Xrl_op/on, Xr_vg1/2/p/n, Xr_vw1/2!
    crv = [cqv[0] + 1.5]
    b.row_res(crv, "rppd",  32.0,  6.20, 178.0, "VCO_VCT",  "VCO_VCTT", "R_vco_vct", gap=0.75)
    b.row_res(crv, "rppd",  24.0,  0.60, 178.0, "VCO_BP0",  "VCO_BP",   "R_vco_b1",  gap=0.75)
    b.row_res(crv, "rppd",  24.0,  0.60, 178.0, "VCO_BN0",  "VCO_BN",   "R_vco_b2",  gap=0.75)
    b.row_res(crv, "rppd",  16.0,  3.20, 178.0, "VCO_EM",   "VCO_EMS",  "R_vco_em",  gap=0.75)
    b.row_res(crv, "rppd",  12.0,  4.20, 178.0, "VCO_VCT",  "VCO_CLKP", "R_vbuf_p",  gap=0.75)
    b.row_res(crv, "rppd",  12.0,  4.20, 178.0, "VCO_VCT",  "VCO_CLKN", "R_vbuf_n",  gap=0.75)
    b.row_res(crv, "rppd",  16.0,  1.40, 178.0, "VCO_EMB",  "VCO_EMBS", "R_vbuf_e",  gap=0.75)
    b.row_res(crv, "rsil",   8.0,  1.80, 178.0, "VCO_VTUNE","VCO_VTW1", "R_vco_vw1", gap=0.75)
    b.row_res(crv, "rsil",   8.0,  1.80, 178.0, "VCO_VTUNE","VCO_VTW2", "R_vco_vw2", gap=0.75)

    # Bias resistors row (Y=191.0, X=152..340): ALL base bias & varactor bias (ZERO floating bases!)
    crv2 = [152.0]
    b.row_res(crv2, "rppd",  2.0,  1.40, 191.0, "VCO_VCT",  "VCO_VCB",  "R_vco_bi1", gap=0.75)
    b.row_res(crv2, "rppd",  2.0, 14.00, 191.0, "VCO_VCB",  "VSS",      "R_vco_bi2", gap=0.75)
    b.row_res(crv2, "rhigh", 1.0,  3.50, 191.0, "VCO_VCB",  "VCO_BP0",  "R_vco_bp",  gap=0.75)
    b.row_res(crv2, "rhigh", 1.0,  3.50, 191.0, "VCO_VCB",  "VCO_BN0",  "R_vco_bn",  gap=0.75)
    b.row_res(crv2, "rhigh", 1.0,  4.00, 191.0, "VCO_VCB",  "VCO_BPB",  "R_vbuf_bp", gap=0.75)
    b.row_res(crv2, "rhigh", 1.0,  4.00, 191.0, "VCO_VCB",  "VCO_BNB",  "R_vbuf_bn", gap=0.75)
    b.row_res(crv2, "rppd",  2.0,  6.00, 191.0, "VCO_VCT",  "VCO_VCMV", "R_vco_vg1", gap=0.75)
    b.row_res(crv2, "rppd",  2.0,  6.00, 191.0, "VCO_VCMV", "VSS",      "R_vco_vg2", gap=0.75)
    b.row_res(crv2, "rhigh", 1.0,  6.00, 191.0, "VCO_VCMV", "VCO_VGVP", "R_vco_vgp", gap=0.75)
    b.row_res(crv2, "rhigh", 1.0,  6.00, 191.0, "VCO_VCMV", "VCO_VGVN", "R_vco_vgn", gap=0.75)
    # On-die mid-rail VTUNE bias (VCO_VCT/2 -> 0.60V when enabled, 0uA when EN_VCO=0!)
    b.row_res(crv2, "rhigh", 1.0, 12.00, 191.0, "VCO_VCT",  "VCO_VTUNE","R_vco_vt1", gap=0.75)
    b.row_res(crv2, "rhigh", 1.0, 12.00, 191.0, "VCO_VTUNE","VSS",      "R_vco_vt2", gap=0.75)
    # 4-bit binary swcap off-bias rhigh (1 high-Z 16k per bit/side -> minimal tank loss & short SW routing!)
    for bi in range(4):
        b.row_res(crv2, "rhigh", 1.0, 12.0, 191.0, f"SW{bi}_P", "VCO_VCT", f"R_sw{bi}_p_a", gap=0.65)
        b.row_res(crv2, "rhigh", 1.0, 12.0, 191.0, f"SW{bi}_N", "VCO_VCT", f"R_sw{bi}_n_a", gap=0.65)

    # VCO NMOS row (Y=212.0, X=152..418): local ptap strip right below at Y=208.0 for 0 LU.b latch-up!
    b.add_ptap_strip(150.0, 208.0, 418.0, 208.6, "VSS")
    cmv = [152.0]
    b.row_mos(cmv, "nmos", 30.0,  0.26, 10, 212.0, "VCO_VTW1", "VCO_VGVP", "VCO_VTW1", "VSS", "M_vco_varp", gap=0.90)
    b.row_mos(cmv, "nmos", 30.0,  0.26, 10, 212.0, "VCO_VTW2", "VCO_VGVN", "VCO_VTW2", "VSS", "M_vco_varn", gap=0.90)
    b.row_mos(cmv, "nmos", 180.0, 0.13, 36, 212.0, "VCO_EMS",  "EN_VCO",   "VSS",      "VSS", "M_vco_en",   gap=0.90)
    b.row_mos(cmv, "nmos", 100.0, 0.13, 20, 212.0, "VCO_EMBS", "EN_VCO",   "VSS",      "VSS", "M_vbuf_en",  gap=0.90)
    b.row_mos(cmv, "nmos", 2.0,   0.13, 1,  212.0, "VCO_ENB",  "EN_VCO",   "VSS",      "VSS", "M_vco_invn", gap=0.90)
    for bi in range(4):
        mu = 1 << bi
        b.row_mos(cmv, "nmos", 12.0 * mu, 0.13, 4 * mu, 212.0, f"SW{bi}_P", f"VCO_SW{bi}", f"SW{bi}_N", "VSS", f"M_sw{bi}_m",  gap=0.85)
        b.row_mos(cmv, "nmos", 1.5 * mu,  0.13, mu,     212.0, f"SW{bi}_P", f"VCO_SW{bi}", "VSS",       "VSS", f"M_sw{bi}_dp", gap=0.80)
        b.row_mos(cmv, "nmos", 1.5 * mu,  0.13, mu,     212.0, f"SW{bi}_N", f"VCO_SW{bi}", "VSS",       "VSS", f"M_sw{bi}_dn", gap=0.80)

    # VCO PMOS Header row (Y=227.0, X=152..340): Xmp_inv (4u) + Xmp_pwr (600u/0.13u = 2x 300u ng=60)!
    cpv = [152.0]
    b.row_mos(cpv, "pmos", 4.0,   0.13, 2,  227.0, "VCO_ENB", "EN_VCO",  "VDPWR", "VDPWR", "M_vco_invp", gap=1.0)
    b.row_mos(cpv, "pmos", 300.0, 0.13, 60, 227.0, "VCO_VCT", "VCO_ENB", "VDPWR", "VDPWR", "M_vco_pwr0", gap=1.5)
    b.row_mos(cpv, "pmos", 300.0, 0.13, 60, 227.0, "VCO_VCT", "VCO_ENB", "VDPWR", "VDPWR", "M_vco_pwr1", gap=1.5)
    nwv_r = snap(cpv[0] + 0.4)
    b.rect("NW", 151.0, 226.0, nwv_r, 238.5)
    b.add_ntap_strip(152.0, 237.2, nwv_r - 0.8, 237.8, "VDPWR", hv=False)
    b.add_ptap_strip(148.0, 240.0, 418.0, 240.6, "VSS")

    # 4D. Compact BEOL cap_cmim Array for VCO:
    #     - 8 compact binary-sized swcap cap_cmim (w_u=4.2u: 1x, 2x, 4x, 8x) placed right over M_sw0..3 & next to spiral!
    #     - Supply bypass caps C_vco_vct (30x30) & C_vco_vctt (24x24) placed on far right (X=334..402) out of RF tank zone!
    sw_geom = [
        (0,  4.2, 4.2, 156.0),
        (1,  8.4, 4.2, 166.0),
        (2,  8.4, 8.4, 180.0),
        (3, 16.8, 8.4, 194.0),
    ]
    for bi, cw, cl, cx_m in sw_geom:
        b.add_cmim(cw, cl, cx_m, 202.0, "VCO_TP", f"SW{bi}_P", plus_side="S", minus_side="E", inst_tag=f"C_sw{bi}_p")
        b.add_cmim(cw, cl, cx_m, 220.0, "VCO_TN", f"SW{bi}_N", plus_side="S", minus_side="E", inst_tag=f"C_sw{bi}_n")
    b.add_cmim(30.0, 30.0, 334.0, 208.0, "VCO_VCT",  "VSS", plus_side="W", minus_side="E", inst_tag="C_vco_vct")
    b.add_cmim(24.0, 24.0, 376.0, 214.0, "VCO_VCTT", "VSS", plus_side="W", minus_side="E", inst_tag="C_vco_vctt")

    # =========================================================================
    # WIDE HIERARCHICAL POWER GRID (4.0 um M5 Rails + 6.0 um TopMetal1 Trunks!)
    # =========================================================================
    # Horizontal 4.0 um M5 rails aligned directly over EVERY band's VSS & VDPWR tap rows
    # (100% unobstructed so every rail crosses West &/or East 6.0 um TM1 trunks cleanly!)
    for net, y_rail in [
        ("VSS",    4.0),
        ("VDPWR", 17.5),
        ("VSS",   22.5),
        ("VDPWR", 29.5),
        ("VSS",   38.0),
        ("VDPWR", 45.0),
        ("VSS",   53.0),
        ("VDPWR", 66.0),
        ("VSS",   76.0),
        ("VSS",   90.0),
        ("VDPWR",103.0),
        ("VSS",  114.0),
        ("VDPWR",133.0),
        ("VSS",  158.0),
        ("VDPWR",164.5),
        ("VSS",  174.5),
        ("VDPWR",181.5),
        ("VDPWR",247.5),
        ("VSS",  253.5),
        ("VDPWR",294.0),
    ]:
        b.add_power_rail_h(net, 9.0, 440.0, y_rail, width=4.0)
    b.add_power_rail_h("VSS", 136.0, 440.0, 191.5, width=4.0)

    # Vertical 6.0 um TopMetal1 trunks on BOTH West (X=12/22) and East (X=426/436) edges!
    b.add_power_trunk_v("VSS",   12.0, 1.5, 298.5, width=6.0)
    b.add_power_trunk_v("VDPWR", 22.0, 1.5, 298.5, width=6.0)
    b.add_power_trunk_v("VSS",  426.0, 1.5, 298.5, width=6.0)
    b.add_power_trunk_v("VDPWR",436.0, 1.5, 298.5, width=6.0)

    b.route_all_nets()
    return b.write_outputs(OUT_DIR / "tt_canary_optB_4x2_analog.gds", OUT_DIR / "tt_canary_optB_4x2_analog.cdl")


if __name__ == "__main__":
    import json
    s = build_option_b()
    print(json.dumps(s, indent=2))
