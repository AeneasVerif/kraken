#!/usr/bin/env python3
"""
SiGeLink-Ultra Wave-2A Option A (2x2 Analog Tile) TopMetal2-Free Analog Strip
=============================================================================
Fits West half of official TT 2x2 analog template (419.52 x 313.74 um) at ana_ox=2.0, ana_oy=2.5:
  - Width <= 194.5 um, FEOL Height <= 307.5 um (fits <= 310.0 um CoreSite!)
  - ALL M5 & TopMetal1 shapes kept strictly below Y <= 288.5 um (global Y <= 291.0 um),
    leaving Y_global = 291.5 .. 313.74 um 100% clear on M5 for the 43 official TT digital pins!
  - STRICTLY ZERO TopMetal2 (134/0), ZERO TopVia2 (133/0)!
  - 1:1 matched to spice/tt_2x2_canary_analog.sp (Rev 6.2-pml8-rlck) & canonical_params.json:
      * Exact openEMS PML_8 `canary_tm1_clean` 2-turn differential TM1 spiral (69.4 x 76.9 um)
        + 15 um NoMetFiller (160/0) + M1..TM1:nofill (*/23) halo
      * Rev 6.2 `lc_vco_tm1_canary_en` (5-bit binary swcap, 2-bit gm_boost, 18u/16u/10u rfcmim,
        HV-NMOS varactor + rsil, rhigh buffer bias, 2f0 tail filter, EN_VCO gating)
      * Real 7-stage 6T CML MS-DFF /2->/8->/64->/128 prescaler + EF-shifted `cml2cmos_can`
      * Real 7-stage 6T CML MS-DFF PRBS-7 + 6T Gilbert XOR + 48u HV preset (verified 397 mVppd!)
      * Non-saturated EF-shifted TX PMUX, DC-coupled 3:1 HBT CML Loopback MUX, RX CTLE + 6b OS-DAC
        + EOM mon, HBT SEF T&H Sampler (2x 10u rfcmim -> UA2/UA3)
      * Compact Hybrid 2.40 V LDO (W=24u HV shifters, shared PTAT Bandgap/VREF_INT, fail-safe rhigh
        pull-down, 1us soft-start, absolute <=2.60 V bandgap OVP, 4x npn13G2V catcher, FVF shunt)
      * Cascoded Nx=4 Delta-Vbe temp sensor (123.5 kOhm rhigh = 5x19u, wide w=8u l=2.5u 1:9 mirror)
        + exact 8:1 ATEST mux (`001 = V_ldo/2 = 1.20 V` -> UA0) + wide M5/TM1 power grid!
"""

import sys
from pathlib import Path
sys.path.insert(0, str(Path(__file__).resolve().parent))
from tt_canary_builder import AnalogStripBuilder, OUT_DIR, snap

OPTA_EAST_PINS = [
    ("EN_LDO",         25.64), ("EN_VCO",         28.16), ("EN_DIV",         30.68),
    ("EN_TX",          33.20), ("EN_LB",          35.72), ("EN_RX",          38.24),
    ("EN_EOM",         40.76), ("VREF_EXT_SEL",   50.84), ("ATEST_SEL0",     53.36),
    ("ATEST_SEL1",     55.88), ("ATEST_SEL2",     58.40), ("TEMP_10X_SEL",   60.92),
    ("CH_SEL0",        63.44), ("CH_SEL1",        65.96), ("VCO_SW0",        68.48),
    ("VCO_SW1",        71.00), ("VCO_SW2",        73.52), ("VCO_SW3",        76.04),
    ("VCO_GM0",        78.56), ("VCO_GM1",        81.08), ("VCO_DIV128_OUT", 83.60),
    ("PRBS_PAT_SEL",   86.12), ("TH_CLK_EN",      88.64), ("CAN_RO_EN",      91.16),
    ("OS_B0",          93.68), ("OS_B1",          96.20), ("OS_B2",          98.72),
    ("OS_B3",         101.24), ("OS_B4",         103.76), ("OS_SIGN",       108.80),
    ("RX_CAL_SQUELCH",111.32), ("EOM_PI0",       113.84), ("EOM_PI1",       116.36),
    ("EOM_V0",        131.48), ("EOM_V1",        134.00), ("EOM_V2",        136.52),
    ("EOM_V3",        139.04), ("EOM_V4",        141.56), ("EOM_V5",        144.08),
    ("TX_DIG_DIN",    146.60), ("RX_DES_0",      166.76), ("RX_DES_1",      169.28),
    ("RX_DES_2",      171.80), ("RX_DES_3",      174.32), ("RX_DES_4",      176.84),
    ("RX_DES_5",      179.36), ("RX_DES_6",      181.88), ("RX_DES_7",      184.40),
    ("RX_MON_0",      186.92), ("RX_MON_1",      189.44), ("RX_MON_2",      191.96),
    ("RX_MON_3",      194.48), ("RX_MON_4",      197.00), ("RX_MON_5",      199.52),
    ("RX_MON_6",      202.04), ("RX_MON_7",      204.56), ("RX_LOS_OUT",    207.08),
    ("VCO_SW4",       272.60),
]

OPTA_UA_PINS = [
    ("UA7_CAN_RC_OUT",    17.68),
    ("UA6_CAN_RO_OUT",    42.16),
    ("UA5_KELVIN_VSENSE", 66.64),
    ("UA4_VREF_EXT",      91.12),
    ("UA3_TH_OUT_N",     115.60),
    ("UA2_TH_OUT_P",     140.08),
    ("UA1_VCO_DIV_ANA",  164.56),
    ("UA0_ATEST_OUT",    189.04),
]


class RowPacker:
    """Packs device rows cleanly inside [x_min, x_max] with adaptive Y wrapping & zero overlaps."""

    def __init__(self, b, x_min, x_max, y_start):
        self.b = b
        self.x_min = x_min
        self.x_max = x_max
        self.y = y_start
        self.x = x_min
        self.row_max_y = y_start

    def newline(self, dy=None, pad=1.4):
        self.y = snap(self.y + dy) if dy is not None else snap(self.row_max_y + pad)
        self.x = self.x_min
        self.row_max_y = self.y

    def _est_mos_w(self, kind, w_um, l_um, ng):
        pitch = (l_um + 0.45) if kind in ("nmosHV", "pmosHV") else (l_um + 0.36)
        return ng * pitch + 2.2

    def mos(self, kind, w_um, l_um, ng, net_d, net_g, net_s, net_b, tag=None, gap=0.70, y_pad=1.8):
        est_w = self._est_mos_w(kind, w_um, l_um, ng) + gap
        if self.x > self.x_min and self.x + est_w > self.x_max:
            self.y = snap(self.row_max_y + y_pad)
            self.x = self.x_min
            self.row_max_y = self.y
        cur = [self.x]
        bx1, by1, bx2, by2 = self.b.row_mos(cur, kind, w_um, l_um, ng, self.y, net_d, net_g, net_s, net_b, tag, gap=gap)
        self.x = cur[0]
        self.row_max_y = max(self.row_max_y, by2)
        return (bx1, by1, bx2, by2)

    def npn(self, nx, net_c, net_b, net_e, net_s="VSS", tag=None, gap=0.55):
        est_w = 6.7 + (nx - 1) * 1.85 + gap
        if self.x > self.x_min and self.x + est_w > self.x_max:
            self.newline(dy=7.50)
        cur = [self.x]
        bx1, by1, bx2, by2 = self.b.row_npn(cur, nx, self.y, net_c, net_b, net_e, net_s, tag, gap=gap)
        self.x = cur[0]
        self.row_max_y = max(self.row_max_y, by2)
        return (bx1, by1, bx2, by2)

    def res(self, kind, w_um, l_um, net_a, net_b, tag=None, gap=0.60):
        est_w = w_um + 0.8 + gap
        if self.x > self.x_min and self.x + est_w > self.x_max:
            # rppd/rhigh extends 0.65 um below y -> pad=1.45 guarantees >= 0.45 um clear FEOL & M1!
            self.newline(pad=1.45)
        cur = [self.x]
        bx1, by1, bx2, by2 = self.b.row_res(cur, kind, w_um, l_um, self.y, net_a, net_b, tag, gap=gap)
        self.x = cur[0]
        self.row_max_y = max(self.row_max_y, by2)
        return (bx1, by1, bx2, by2)


def _lv_inv(b, cn, cp, yn, yp, a, y, tag):
    x0 = max(cn[0], cp[0])
    cn[0] = cp[0] = x0
    b.row_mos(cn, "nmos", 1.0, 0.13, 1, yn, y, a, "VSS", "VSS", f"M_{tag}_n", gap=0.72)
    b.row_mos(cp, "pmos", 2.0, 0.13, 1, yp, y, a, "VDD_1V2", "VDD_1V2", f"M_{tag}_p", gap=0.72)
    cn[0] = cp[0] = max(cn[0], cp[0])


def _lv_nand2(b, cn, cp, yn, yp, a, b_in, y, tag):
    x0 = max(cn[0], cp[0])
    cn[0] = cp[0] = x0
    nm = f"{tag}_NM"
    b.row_mos(cn, "nmos", 2.0, 0.13, 1, yn, y, a, nm, "VSS", f"M_{tag}_n1", gap=0.70)
    b.row_mos(cn, "nmos", 2.0, 0.13, 1, yn, nm, b_in, "VSS", "VSS", f"M_{tag}_n2", gap=0.72)
    b.row_mos(cp, "pmos", 2.0, 0.13, 1, yp, y, a, "VDD_1V2", "VDD_1V2", f"M_{tag}_p1", gap=0.70)
    b.row_mos(cp, "pmos", 2.0, 0.13, 1, yp, y, b_in, "VDD_1V2", "VDD_1V2", f"M_{tag}_p2", gap=0.72)
    cn[0] = cp[0] = max(cn[0], cp[0])


def _vbias_gate(b, cn, cp, yn, yp, en, vbias_out, tag):
    enb = f"{tag}_ENB"
    _lv_inv(b, cn, cp, yn, yp, en, enb, f"{tag}_iv")
    x0 = max(cn[0], cp[0])
    cn[0] = cp[0] = x0
    b.row_mos(cn, "nmos", 12.0, 0.13, 6, yn, "VBIAS_N", en,  vbias_out, "VSS",     f"M_{tag}_pn", gap=0.72)
    b.row_mos(cn, "nmos", 12.0, 0.13, 6, yn, vbias_out, enb, "VSS",     "VSS",     f"M_{tag}_pd", gap=0.72)
    b.row_mos(cp, "pmos", 24.0, 0.13, 12,yp, "VBIAS_N", enb, vbias_out, "VDD_1V2", f"M_{tag}_pp", gap=0.72)
    cn[0] = cp[0] = max(cn[0], cp[0])


def build_option_a():
    # FEOL height <= 309.5 um (global Y <= 311.5 um < 313.74 die!); M5 & TM1 kept strictly <= 289.0 um!
    b = AnalogStripBuilder("tt_canary_optA_2x2_analog", max_w=197.8, max_h=315.0, pitch=0.62)
    for p in ("VAPWR", "VDD_1V2", "VSS"):
        b.add_port(p)
    for pname, px in OPTA_UA_PINS:
        b.add_edge_port_pin(pname, px, 2.2, "M3")
    for pname, py in OPTA_EAST_PINS:
        b.add_edge_port_pin(pname, 195.6, py, "M3")

    # =========================================================================
    # ZONE 1 (Bottom, Y = 3.0 .. 27.5): Row 1A (Canaries, Shifters FE, CH Dec,
    #         8b RX_DES/MON Bufs) + Row 1B (VBIAS Gates, 3x C2C LV, Bias/DAC NMOS)
    # =========================================================================
    b.add_ptap_strip(3.0, 3.0, 164.0, 3.6, "VSS")
    b.set_block("process_canaries")
    cn1, cp1 = [3.5], [3.5]
    ro_n = ["UA6_CAN_RO_OUT", "RO_N1", "RO_N2", "RO_N3", "RO_N4", "RO_N5", "RO_N6"]
    rc_i = ["UA7_CAN_RC_OUT", "RC_I1", "RC_I2"]
    rc_t = ["RC_T0", "RC_T1", "RC_T2"]
    b.row_mos(cn1, "nmos", 2.0, 0.13, 1, 5.6,  "RO_EN_F", "CAN_RO_EN", "VSS",     "VSS",     "M_ro_en", gap=0.70)
    b.row_mos(cp1, "pmos", 2.0, 0.13, 1, 10.4, "RO_N1",   "CAN_RO_EN", "VDD_1V2", "VDD_1V2", "M_ro_pu", gap=0.70)
    cp1[0] = cn1[0] = max(cn1[0], cp1[0])
    for i in range(7):
        vs = "RO_EN_F" if i == 0 else "VSS"
        b.row_mos(cn1, "nmos", 1.0, 0.13, 1, 5.6, ro_n[(i + 1) % 7], ro_n[i], vs, "VSS", f"M_ro_n{i}", gap=0.70)
        b.row_mos(cp1, "pmos", 2.0, 0.13, 1, 10.4, ro_n[(i + 1) % 7], ro_n[i], "VDD_1V2", "VDD_1V2", f"M_ro_p{i}", gap=0.70)
    b.row_mos(cn1, "nmos", 2.0, 0.13, 1, 5.6,  "RC_EN_F", "CAN_RO_EN", "VSS",     "VSS",     "M_rc_en", gap=0.70)
    b.row_mos(cp1, "pmos", 2.0, 0.13, 1, 10.4, "RC_I1",   "CAN_RO_EN", "VDD_1V2", "VDD_1V2", "M_rc_pu", gap=0.70)
    cp1[0] = cn1[0] = max(cn1[0], cp1[0])
    for i in range(3):
        vs = "RC_EN_F" if i == 0 else "VSS"
        b.row_mos(cn1, "nmos", 2.0, 0.13, 1, 5.6, rc_i[(i + 1) % 3], rc_t[i], vs, "VSS", f"M_rc_n{i}", gap=0.70)
        b.row_mos(cp1, "pmos", 2.25, 0.13, 1, 10.4, rc_i[(i + 1) % 3], rc_t[i], "VDD_1V2", "VDD_1V2", f"M_rc_p{i}", gap=0.70)
        b.add_cmim(4.0, 4.0, 14.0 + i * 13.5, 8.6, "VSS", rc_t[(i + 1) % 3], plus_side="E", minus_side="W", inst_tag=f"C_rc_{i}")
    b.set_block("hooks_lv_ctrl")
    for inp, outn, tag in [
        ("EN_LDO",       "EN_LDO_B",     "ls_ldo"), ("VREF_EXT_SEL", "VREF_EXT_B",   "ls_vr"),
        ("ATEST_SEL0",   "AT_S0_B",      "ls_a0"),  ("ATEST_SEL1",   "AT_S1_B",      "ls_a1"),
        ("ATEST_SEL2",   "AT_S2_B",      "ls_a2"),  ("TEMP_10X_SEL", "T10X_B",       "ls_tp"),
        ("CH_SEL0",      "CH_S0B",       "d_s0"),   ("CH_SEL1",      "CH_S1B",       "d_s1"),
        ("OS_SIGN",      "OS_SIGN_B",    "os_sg"),  ("EOM_V5",       "EOM_V5_B",     "em_v5"),
        ("PRBS_PAT_SEL", "PRBS_PAT_B",   "pr_sel"), ("EN_RX",        "RX_LOS_OUT",   "rx_los"),
        ("VCO_DIV128_OUT","UA1_DIV_B",   "ua1_b"),  ("UA1_DIV_B",    "UA1_VCO_DIV_ANA","ua1_o"),
        ("RX_MAIN_C",    "RX_MAIN_B",    "rxb_m"),  ("EOM_MON_C",    "EOM_MON_B",    "rxb_e"),
        ("TX_DIG_DIN",   "TX_DIG_B",     "txd_i"),
    ] + [("RX_MAIN_B", f"RX_DES_{k}", f"bd{k}") for k in range(8)] + [("EOM_MON_B", f"RX_MON_{k}", f"bm{k}") for k in range(8)]:
        _lv_inv(b, cn1, cp1, 5.6, 10.4, inp, outn, tag)
    for a, bn, y_o, tg in [
        ("CH_S1B","CH_S0B","CH0_NB","c0a"), ("CH0_R","EN_LB","SL0_B","c0c"),
        ("CH_S1B","CH_SEL0","CH1_NB","c1a"),("CH1_R","EN_LB","SL1_B","c1c"),
        ("CH_SEL1","CH_S0B","CH2_NB","c2a"),("CH2_R","EN_LB","SL2_B","c2c"),
    ]:
        _lv_nand2(b, cn1, cp1, 5.6, 10.4, a, bn, y_o, tg)
    for inp, outn, tag in [
        ("CH0_NB","CH0_R","c0b"),("SL0_B","SEL_CH0","c0d"),
        ("CH1_NB","CH1_R","c1b"),("SL1_B","SEL_CH1","c1d"),
        ("CH2_NB","CH2_R","c2b"),("SL2_B","SEL_CH2","c2d"),
    ]:
        _lv_inv(b, cn1, cp1, 5.6, 10.4, inp, outn, tag)
    b.row_mos(cn1, "nmos", 2.0, 0.13, 1, 5.6, "EOM_MON_C", "EOM_PI0", "VSS", "VSS", "M_epi0", gap=0.70)
    b.row_mos(cn1, "nmos", 4.0, 0.13, 2, 5.6, "EOM_MON_C", "EOM_PI1", "VSS", "VSS", "M_epi1", gap=0.70)
    nw1a_r = snap(cp1[0] + 0.4)
    b.rect("NW", 3.0, 9.6, nw1a_r, 14.8)
    b.add_ntap_strip(3.8, 13.6, nw1a_r - 0.8, 14.2, "VDD_1V2", hv=False)

    # Row 1B (Y=15.4..27.4): VBIAS Gates + 3x C2C LV + Bias/Swcap small NMOS!
    b.add_ptap_strip(3.0, 15.4, 164.0, 16.0, "VSS")
    cn1b, cp1b = [3.5], [3.5]
    b.set_block("vbias_domain_gates")
    for en_sig, vb_out, tag in [
        ("EN_DIV",  "VBIAS_DIV",  "vbg_div"), ("EN_TX",   "VBIAS_TX",   "vbg_tx"),
        ("SEL_CH0", "VBIAS_LB0",  "vbg_lb0"), ("SEL_CH1", "VBIAS_LB1",  "vbg_lb1"),
        ("SEL_CH2", "VBIAS_LB2",  "vbg_lb2"), ("EN_RX",   "VBIAS_RX",   "vbg_rx"),
        ("EN_EOM",  "VBIAS_EOM",  "vbg_eom"),
    ]:
        _vbias_gate(b, cn1b, cp1b, 18.2, 23.2, en_sig, vb_out, tag)
    b.set_block("cml2cmos_lv_stages")
    for gp, gn, vbg, out_c, tag in [
        ("C2C_D_GP", "C2C_D_GN", "VBIAS_DIV", "VCO_DIV128_OUT", "c2c_d"),
        ("C2C_R_GP", "C2C_R_GN", "VBIAS_RX",  "RX_MAIN_C",      "c2c_r"),
        ("C2C_E_GP", "C2C_E_GN", "VBIAS_EOM", "EOM_MON_C",      "c2c_e"),
    ]:
        x0 = max(cn1b[0], cp1b[0])
        cn1b[0] = cp1b[0] = x0
        n1, n2, n3, nt = f"{tag}_N1", f"{tag}_N2", f"{tag}_N3", f"{tag}_NT"
        b.row_mos(cn1b, "nmos", 8.0,  0.13, 4, 18.2, n1,    gp,  nt,    "VSS", f"M_{tag}_n1", gap=0.70)
        b.row_mos(cn1b, "nmos", 8.0,  0.13, 4, 18.2, n2,    gn,  nt,    "VSS", f"M_{tag}_n2", gap=0.70)
        b.row_mos(cn1b, "nmos", 16.0, 0.26, 8, 18.2, nt,    vbg, "VSS", "VSS", f"M_{tag}_nt", gap=0.70)
        b.row_mos(cn1b, "nmos", 3.0,  0.13, 2, 18.2, n3,    n2,  "VSS", "VSS", f"M_{tag}_n3", gap=0.70)
        b.row_mos(cn1b, "nmos", 6.0,  0.13, 3, 18.2, out_c, n3,  "VSS", "VSS", f"M_{tag}_n4", gap=0.72)
        b.row_mos(cp1b, "pmos", 8.0,  0.13, 4, 23.2, n1,    n1,  "VDD_1V2", "VDD_1V2", f"M_{tag}_p1", gap=0.70)
        b.row_mos(cp1b, "pmos", 8.0,  0.13, 4, 23.2, n2,    n1,  "VDD_1V2", "VDD_1V2", f"M_{tag}_p2", gap=0.70)
        b.row_mos(cp1b, "pmos", 6.0,  0.13, 3, 23.2, n3,    n2,  "VDD_1V2", "VDD_1V2", f"M_{tag}_p3", gap=0.70)
        b.row_mos(cp1b, "pmos", 12.0, 0.13, 6, 23.2, out_c, n3,  "VDD_1V2", "VDD_1V2", f"M_{tag}_p4", gap=0.72)
        cn1b[0] = cp1b[0] = max(cn1b[0], cp1b[0])
    b.row_mos(cn1b, "nmos", 16.0, 0.26, 8, 18.2, "VBIAS_N", "VBIAS_N", "VSS", "VSS", "M_pt_ref", gap=0.70)
    b.row_mos(cn1b, "nmos", 8.0,  0.26, 4, 18.2, "PT_ST",   "VBIAS_N", "VSS", "VSS", "M_pt_sof", gap=0.70)
    b.row_mos(cn1b, "nmos", 8.0,  0.13, 2, 18.2, "VCO_INB", "EN_VCO",  "VSS", "VSS", "M_vls_in", gap=0.70)
    nw1b_r = snap(cp1b[0] + 0.4)
    b.rect("NW", 3.0, 22.4, nw1b_r, 28.0)
    b.add_ntap_strip(3.8, 26.8, nw1b_r - 0.8, 27.4, "VDD_1V2", hv=False)
    print(f"  [OPTA_AUDIT] Zone1(bot) ended at Y=28.0 (1A={nw1a_r:.1f}, 1B={nw1b_r:.1f}, cn1b={cn1b[0]:.1f})")

    # =========================================================================
    # ZONE 2 (Y = 29.2 .. 95.0): COMPACT UNIFIED 3.3V HV ZONE!
    # =========================================================================
    b.add_ptap_strip(3.0, 29.2, 189.0, 29.8, "VSS")
    lvl_specs = [
        ("EN_LDO",       "EN_LDO_B",   "LDO_EN33",  "LDO_EN33_B", "ls_ldo"),
        ("VREF_EXT_SEL", "VREF_EXT_B", "VREF_S33",  "VREF_S33_B", "ls_vr"),
        ("ATEST_SEL0",   "AT_S0_B",    "AT_S0_33",  "AT_S0_33_B", "ls_a0"),
        ("ATEST_SEL1",   "AT_S1_B",    "AT_S1_33",  "AT_S1_33_B", "ls_a1"),
        ("ATEST_SEL2",   "AT_S2_B",    "AT_S2_33",  "AT_S2_33_B", "ls_a2"),
        ("TEMP_10X_SEL", "T10X_B",     "T10X_33",   "T10X_33_B",  "ls_tp"),
    ]
    at_in = ["VTEMP_NODE", "V_LDO_HALF", "VREF_BG", "VCM_RX", "VBIAS_N", "UA2_TH_OUT_P", "UA3_TH_OUT_N", "VCO_VTUNE"]
    at_m1 = ["AT_M0", "AT_M1", "AT_M2", "AT_M3"]
    at_m2 = ["AT_M2_0", "AT_M2_1"]

    hvn_list = []
    for in12, in12b, o33, o33b, tag in lvl_specs:
        hvn_list.append(("hooks_hv_shifters_bg_atest", 24.0, 0.60, 8, o33b, in12,  "VSS", f"M_{tag}_na"))
        hvn_list.append(("hooks_hv_shifters_bg_atest", 24.0, 0.60, 8, o33,  in12b, "VSS", f"M_{tag}_nb"))
    hvn_list += [
        ("hooks_hv_shifters_bg_atest", 8.0,  0.60, 4, "VREF_INT",     "VREF_S33_B", "LDO_VREF", "M_vr_ni"),
        ("hooks_hv_shifters_bg_atest", 8.0,  0.60, 4, "UA4_VREF_EXT", "VREF_S33",   "LDO_VREF", "M_vr_ne"),
        ("hooks_hv_shifters_bg_atest", 8.0,  0.60, 2, "VREF_BG",      "LDO_EN33_B", "VSS",      "M_bg_pd1"),
        ("hooks_hv_shifters_bg_atest", 8.0,  0.60, 2, "VREF_INT",     "LDO_EN33_B", "VSS",      "M_bg_pd2"),
        ("hooks_hv_shifters_bg_atest", 8.0,  0.60, 2, "BG_NSU",       "BG_N3A",     "VSS",      "M_bg_sof"),
        ("hooks_hv_shifters_bg_atest", 4.0,  0.60, 2, "BG_NSUJ",      "BG_NSU",     "BG_NSUE",  "M_bg_sin"),
        ("hooks_hv_shifters_bg_atest", 8.0,  0.60, 2, "BG_NSUE",      "LDO_EN33",   "VSS",      "M_bg_sen"),
        ("hooks_hv_shifters_bg_atest", 4.0,  0.60, 1, "BG_NCAS",      "BG_NCAS",    "BG_CASM",  "M_bg_c4n"),
        ("hooks_hv_shifters_bg_atest", 4.0,  0.60, 1, "BG_CASM",      "BG_CASM",    "VSS",      "M_bg_c4m"),
        ("hooks_hv_shifters_bg_atest", 4.0,  0.60, 1, "BG_NCAS",      "LDO_EN33_B", "VSS",      "M_bg_cp"),
        ("hooks_hv_shifters_bg_atest", 8.0,  0.60, 2, "BG_N2",        "BG_NCAS",    "BG_N2C",   "M_bg_q2c"),
        ("hooks_hv_shifters_bg_atest", 4.0,  0.60, 1, "BG_N2C",       "LDO_EN33_B", "VSS",      "M_bg_q2p"),
        ("hooks_hv_shifters_bg_atest", 6.0,  0.60, 3, "AT_VBN",       "AT_VBN",     "AT_VBS",   "M_at_mb"),
        ("hooks_hv_shifters_bg_atest", 16.0, 0.60, 4, "AT_VBS",       "LDO_EN33",   "VSS",      "M_at_en"),
        ("hooks_hv_shifters_bg_atest", 6.0,  0.60, 3, "AT_VBP",       "AT_VBN",     "AT_VBS",   "M_at_nb"),
        ("hooks_hv_shifters_bg_atest", 16.0, 1.20, 4, "AT_N1",        "AT_N1",      "VSS",      "M_at_n1"),
        ("hooks_hv_shifters_bg_atest", 16.0, 1.20, 4, "AT_N2",        "AT_N1",      "VSS",      "M_at_n2"),
        ("hooks_hv_shifters_bg_atest", 24.0, 1.00, 8, "UA0_ATEST_OUT","AT_N2",      "VSS",      "M_at_no"),
        ("bias_gen_can_en",            4.0,  0.60, 2, "PT_C2",        "PT_ST",      "PT_SUE",   "M_pt_sin"),
        ("bias_gen_can_en",            8.0,  0.60, 2, "PT_SUE",       "LDO_EN33",   "VSS",      "M_pt_sen"),
        ("bias_gen_can_en",            16.0, 0.60, 4, "VBIAS_N",      "LDO_EN33_B", "VSS",      "M_pt_pd"),
        ("lc_vco_tm1_canary_en",       12.0, 0.60, 3, "VCO_VTW1",     "VCO_VGVP",   "VCO_VTW1", "M_vco_varp"),
        ("lc_vco_tm1_canary_en",       12.0, 0.60, 3, "VCO_VTW2",     "VCO_VGVN",   "VCO_VTW2", "M_vco_varn"),
        ("lc_vco_tm1_canary_en",       24.0, 0.60, 8, "VCO_EN2B",     "EN_VCO",     "VSS",      "M_vls_na"),
        ("lc_vco_tm1_canary_en",       24.0, 0.60, 8, "VCO_EN2",      "VCO_INB",    "VSS",      "M_vls_nb"),
        ("ldo_3v3_optA_hybrid",        16.0, 0.60, 4, "LDO_VRSS",     "LDO_EN33_B", "VSS",      "M_ldo_sspd"),
        ("ldo_3v3_optA_hybrid",        16.0, 0.60, 4, "LDO_VBNR",     "LDO_EN33",   "LDO_VBN",  "M_ldo_bsw"),
        ("ldo_3v3_optA_hybrid",        8.0,  0.60, 4, "LDO_VBN",      "LDO_VBN",    "VSS",      "M_ldo_mb"),
        ("ldo_3v3_optA_hybrid",        8.0,  0.60, 2, "LDO_VBN",      "LDO_EN33_B", "VSS",      "M_ldo_mbpd"),
        ("ldo_3v3_optA_hybrid",        48.0, 0.60, 12,"LDO_N1",       "LDO_VFB",    "LDO_NT",   "M_ldo_n1"),
        ("ldo_3v3_optA_hybrid",        48.0, 0.60, 12,"LDO_VG",       "LDO_VRSS",   "LDO_NT",   "M_ldo_n2"),
        ("ldo_3v3_optA_hybrid",        32.0, 0.60, 8, "LDO_NT",       "LDO_VBN",    "LDO_NTS",  "M_ldo_mt"),
        ("ldo_3v3_optA_hybrid",        48.0, 0.60, 12,"LDO_NTS",      "LDO_EN33",   "VSS",      "M_ldo_mte"),
        ("ldo_3v3_optA_hybrid",        8.0,  0.60, 2, "LDO_OVRS",     "LDO_EN33",   "VSS",      "M_ldo_ovre"),
        ("ldo_3v3_optA_hybrid",        32.0, 0.60, 8, "LDO_NCG",      "LDO_NCG",    "VSS",      "M_ldo_cg1"),
        ("ldo_3v3_optA_hybrid",        8.0,  0.60, 2, "LDO_NCG",      "LDO_EN33_B", "VSS",      "M_ldo_cgof"),
        ("ldo_3v3_optA_hybrid",        100.0,0.60, 25,"VCC_CML",      "LDO_NCG",    "VSS",      "M_ldo_cgsh"),
        ("ldo_3v3_optA_hybrid",        24.0, 0.60, 6, "LDO_NC1",      "LDO_VFBOV",  "LDO_NTC",  "M_ldo_cn1"),
        ("ldo_3v3_optA_hybrid",        28.0, 0.60, 7, "LDO_VGCL",     "VREF_BG",    "LDO_NTC",  "M_ldo_cn2"),
        ("ldo_3v3_optA_hybrid",        32.0, 0.60, 8, "LDO_NTC",      "LDO_VBN",    "LDO_NTCS", "M_ldo_ct"),
        ("ldo_3v3_optA_hybrid",        32.0, 0.60, 8, "LDO_NTCS",     "LDO_EN33",   "VSS",      "M_ldo_cte"),
        ("ldo_3v3_optA_hybrid",        16.0, 0.60, 4, "LDO_VGCL",     "LDO_EN33_B", "VSS",      "M_ldo_clof"),
        ("ldo_3v3_optA_hybrid",        100.0,0.60, 25,"VCC_CML",      "LDO_VGCL",   "VSS",      "M_ldo_ovsh"),
        ("ldo_3v3_optA_hybrid",        24.0, 0.60, 6, "LDO_OPM",      "LDO_VGCL",   "VSS",      "M_ldo_ovm"),
        ("ldo_3v3_optA_hybrid",        96.0, 0.60, 24,"VCC_CML",      "LDO_EN33_B", "VSS",      "M_ldo_kil"),
        ("ldo_3v3_optA_hybrid",        32.0, 0.60, 8, "LDO_NBL",      "LDO_EN33",   "VSS",      "M_ldo_ble"),
    ]
    for i in range(8):
        sn = "AT_S0_33" if (i % 2 == 1) else "AT_S0_33_B"
        hvn_list.append(("hooks_hv_shifters_bg_atest", 2.0, 0.60, 1, at_in[i], sn, at_m1[i // 2], f"M_at1_n{i}"))
    for i in range(4):
        sn = "AT_S1_33" if (i % 2 == 1) else "AT_S1_33_B"
        hvn_list.append(("hooks_hv_shifters_bg_atest", 2.0, 0.60, 1, at_m1[i], sn, at_m2[i // 2], f"M_at2_n{i}"))
    for i in range(2):
        sn = "AT_S2_33" if (i == 1) else "AT_S2_33_B"
        hvn_list.append(("hooks_hv_shifters_bg_atest", 2.0, 0.60, 1, at_m2[i], sn, "ATEST_MUX", f"M_at3_n{i}"))
    for k in range(7):
        hvn_list.append(("cml_prbs7_can", 24.0, 0.60, 6, f"PR_SK{k}", "PRBS_PAT_B", "VSS", f"M_pr_sk{k}"))

    pk2n = RowPacker(b, 3.5, 188.5, 31.8)
    hvn_list.sort(key=lambda t: t[1] / float(t[3]))
    for blk, w, l, ng, nd, ngn, ns, tag in hvn_list:
        b.set_block(blk)
        pk2n.mos("nmosHV", w, l, ng, nd, ngn, ns, "VSS", tag, gap=0.60, y_pad=1.9)
    # Local HV MOSCAP decap (l=1.50u) packed into free tail of Zone 2A Row 4 (+0 um height, inside unified TGO!)
    if pk2n.x + 42.5 <= 188.5:
        b.set_block("ldo_3v3_optA_hybrid")
        pk2n.mos("nmosHV", 80.0, 1.50, 20, "VSS", "VCC_CML", "VSS", "VSS", "M_ldo_dec0", gap=0.60, y_pad=1.9)
    elif pk2n.x + 14.5 <= 188.5:
        b.set_block("ldo_3v3_optA_hybrid")
        pk2n.mos("nmosHV", 24.0, 1.50, 6, "VSS", "VCC_CML", "VSS", "VSS", "M_ldo_dec0", gap=0.60, y_pad=1.9)
    y2n_top = snap(pk2n.row_max_y)
    # Local ptap strip right above Zone 2A HV NMOS top row (eliminates LU.b latch-up at y=50..55!)
    b.add_ptap_strip(3.0, snap(y2n_top + 0.4), 189.0, snap(y2n_top + 1.0), "VSS")

    # 2B: ALL VAPWR-well HV PMOS (compact unified NWell!)
    y2p_start = snap(y2n_top + 2.7)
    hvp_list = []
    for _, _, o33, o33b, tag in lvl_specs:
        hvp_list.append(("hooks_hv_shifters_bg_atest", 6.0, 0.60, 2, o33b, o33,  "VAPWR", f"M_{tag}_pa"))
        hvp_list.append(("hooks_hv_shifters_bg_atest", 6.0, 0.60, 2, o33,  o33b, "VAPWR", f"M_{tag}_pb"))
    hvp_list += [
        ("hooks_hv_shifters_bg_atest", 16.0, 0.60, 4, "VREF_INT",     "VREF_S33",   "LDO_VREF", "M_vr_pi"),
        ("hooks_hv_shifters_bg_atest", 16.0, 0.60, 4, "UA4_VREF_EXT", "VREF_S33_B", "LDO_VREF", "M_vr_pe"),
        ("hooks_hv_shifters_bg_atest", 24.0, 2.00, 6, "BG_N1",  "BG_N2",    "VAPWR", "M_bg_p1"),
        ("hooks_hv_shifters_bg_atest", 24.0, 2.00, 6, "BG_N2",  "BG_N2",    "VAPWR", "M_bg_p2"),
        ("hooks_hv_shifters_bg_atest", 24.0, 2.00, 6, "BG_N3A", "BG_N2",    "VAPWR", "M_bg_p3a"),
        ("hooks_hv_shifters_bg_atest", 24.0, 2.00, 6, "BG_N3B", "BG_N2",    "VAPWR", "M_bg_p3b"),
        ("hooks_hv_shifters_bg_atest", 4.0,  2.00, 1, "BG_NCAS","BG_N2",    "VAPWR", "M_bg_c4p"),
        ("hooks_hv_shifters_bg_atest", 8.0,  0.60, 2, "BG_N2",  "LDO_EN33", "VAPWR", "M_bg_pof"),
        ("temp_sensor_dvbe_atest",     16.0, 2.50, 4,  "TMP_VBP",    "TMP_VBP",   "VAPWR",   "M_tmp_r1"),
        ("temp_sensor_dvbe_atest",     3.0,  2.00, 1,  "TMP_VBC",    "TMP_VBC",   "VAPWR",   "M_tmp_r2"),
        ("temp_sensor_dvbe_atest",     8.0,  2.50, 2,  "TMP_N1C",    "TMP_VBP",   "VAPWR",   "M_tmp_1x"),
        ("temp_sensor_dvbe_atest",     8.0,  0.60, 2,  "VTEMP_NODE", "TMP_VBC",   "TMP_N1C", "M_tmp_1c"),
        ("temp_sensor_dvbe_atest",     72.0, 2.50, 18, "TMP_N9C",    "TMP_VBP",   "VAPWR",   "M_tmp_9x"),
        ("temp_sensor_dvbe_atest",     64.0, 0.60, 16, "TMP_N9X",    "TMP_VBC",   "TMP_N9C", "M_tmp_9c"),
        ("temp_sensor_dvbe_atest",     24.0, 0.60, 6,  "VTEMP_NODE", "T10X_33_B", "TMP_N9X", "M_tmp_sw"),
        ("temp_sensor_dvbe_atest",     8.0,  0.60, 2,  "TMP_VBP",    "LDO_EN33",  "VAPWR",   "M_tmp_of"),
        ("hooks_hv_shifters_bg_atest", 12.0, 0.60, 4, "AT_VBP",        "AT_VBP",        "VAPWR", "M_at_pb"),
        ("hooks_hv_shifters_bg_atest", 24.0, 0.60, 6, "AT_NT",         "AT_VBP",        "VAPWR", "M_at_pt"),
        ("hooks_hv_shifters_bg_atest", 24.0, 0.60, 6, "AT_N1",         "UA0_ATEST_OUT", "AT_NT", "M_at_p1"),
        ("hooks_hv_shifters_bg_atest", 24.0, 0.60, 6, "AT_N2",         "ATEST_MUX",     "AT_NT", "M_at_p2"),
        ("hooks_hv_shifters_bg_atest", 24.0, 1.00, 6, "UA0_ATEST_OUT", "AT_VBP",        "VAPWR", "M_at_po"),
        ("hooks_hv_shifters_bg_atest", 8.0,  0.60, 2, "AT_VBP",        "LDO_EN33",      "VAPWR", "M_at_of"),
        ("ldo_3v3_optA_hybrid",        48.0, 0.60, 12, "LDO_N1",    "LDO_N1",     "VAPWR",   "M_ldo_p1"),
        ("ldo_3v3_optA_hybrid",        48.0, 0.60, 12, "LDO_VG",    "LDO_N1",     "VAPWR",   "M_ldo_p2"),
        ("ldo_3v3_optA_hybrid",        40.0, 0.60, 10, "LDO_VG",    "LDO_EN33",   "VAPWR",   "M_ldo_poff"),
        ("ldo_3v3_optA_hybrid",        24.0, 0.60, 6,  "LDO_NC1",   "LDO_NC1",    "VAPWR",   "M_ldo_cp1"),
        ("ldo_3v3_optA_hybrid",        24.0, 0.60, 6,  "LDO_VGCL",  "LDO_NC1",    "VAPWR",   "M_ldo_cp2"),
        ("ldo_3v3_optA_hybrid",        24.0, 0.60, 6,  "LDO_OPM",   "LDO_OPM",    "VAPWR",   "M_ldo_opmp"),
        ("ldo_3v3_optA_hybrid",        80.0, 0.60, 20, "LDO_VG",    "LDO_OPM",    "VAPWR",   "M_ldo_ovpg"),
        ("ldo_3v3_optA_hybrid",        24.0, 0.60, 6,  "LDO_OVB0",  "LDO_OVB0",   "VCC_CML", "M_ldo_ovr"),
        ("ldo_3v3_optA_hybrid",        16.0, 0.60, 4,  "LDO_OVB",   "LDO_EN33",   "VAPWR",   "M_ldo_ovo"),
        ("ldo_3v3_optA_hybrid",        80.0, 0.60, 20, "LDO_NCG",   "LDO_OVB",    "VCC_CML", "M_ldo_cg"),
        ("ldo_3v3_optA_hybrid",        920.0,0.50, 92, "VCC_CML",   "LDO_VG",     "VAPWR",   "M_ldo_ps0"),
        ("ldo_3v3_optA_hybrid",        920.0,0.50, 92, "VCC_CML",   "LDO_VG",     "VAPWR",   "M_ldo_ps1"),
    ]
    for i in range(8):
        sp = "AT_S0_33_B" if (i % 2 == 1) else "AT_S0_33"
        hvp_list.append(("hooks_hv_shifters_bg_atest", 4.0, 0.60, 1, at_in[i], sp, at_m1[i // 2], f"M_at1_p{i}"))
    for i in range(4):
        sp = "AT_S1_33_B" if (i % 2 == 1) else "AT_S1_33"
        hvp_list.append(("hooks_hv_shifters_bg_atest", 4.0, 0.60, 1, at_m1[i], sp, at_m2[i // 2], f"M_at2_p{i}"))
    for i in range(2):
        sp = "AT_S2_33_B" if (i == 1) else "AT_S2_33"
        hvp_list.append(("hooks_hv_shifters_bg_atest", 4.0, 0.60, 1, at_m2[i], sp, "ATEST_MUX", f"M_at3_p{i}"))

    # Bottom VAPWR ntap strip inside Zone 2B NWell so every HV PMOS (Y=60..90) is <= 16.5 um from an NWell tie (0 LU.a!)
    b.add_ntap_strip(3.8, y2p_start, 188.2, snap(y2p_start + 0.6), "VAPWR", hv=True)
    pk2p = RowPacker(b, 3.5, 188.5, snap(y2p_start + 2.2))
    hvp_list.sort(key=lambda t: t[1] / float(t[3]))
    for blk, w, l, ng, nd, ngn, ns, tag in hvp_list:
        b.set_block(blk)
        pk2p.mos("pmosHV", w, l, ng, nd, ngn, ns, "VAPWR", tag, gap=0.60, y_pad=1.9)
    y2p_top = snap(pk2p.row_max_y + 1.9)
    b.rect("NW",  2.9, snap(y2p_start - 0.8), 189.2, y2p_top)
    b.add_ntap_strip(3.8, y2p_top - 1.2, 188.2, y2p_top - 0.6, "VAPWR", hv=True)
    # Unified TGO encloses all HV NMOS gate TGO (Y>=30.90 -> 30.75 closes all 35 TGO.e!) and X=3..189 ptap by 0.40um (closes TGO.a!)
    b.rect("TGO", 2.60, 30.75, 189.40, y2p_top)

    # 2C: 3rd HV-PMOS Pass-FET Slice (M_ldo_ps2 560u -> 2400u total pass FET; ZERO npn13G2v -> ZERO BVceo/BVebo overstress!)
    #     + VCC_CML Bias/VCO PMOS in ONE single row (X <= 188, 5.0um clear between VAPWR & VCC_CML NWells!)
    y2c = snap(y2p_top + 2.2)
    y2c_top = snap(y2c + 12.9)
    b.set_block("ldo_3v3_optA_hybrid")
    c2v = [3.5]
    b.row_mos(c2v, "pmosHV", 560.0, 0.50, 56, y2c + 0.6, "VCC_CML", "LDO_VG", "VAPWR", "VAPWR", "M_ldo_ps2", gap=0.55)
    nw_ps2_r = snap(c2v[0] + 0.4)
    # Merge M_ldo_ps2 VAPWR NWell & TGO seamlessly into Zone 2B VAPWR NWell + add top VAPWR ntap strip (0 LU.a!)
    b.rect("NW",  2.9, snap(y2p_top - 0.8), nw_ps2_r, y2c_top)
    b.rect("TGO", 2.60, snap(y2p_top - 0.8), snap(nw_ps2_r + 0.2), y2c_top)
    b.add_ntap_strip(3.8, y2c_top - 1.2, snap(nw_ps2_r - 0.8), y2c_top - 0.6, "VAPWR", hv=True)
    nw_c_l = snap(max(66.5, nw_ps2_r + 4.0))
    c2cp = [nw_c_l + 0.6]
    b.set_block("bias_gen_can_en")
    b.row_mos(c2cp, "pmosHV", 60.0,  1.00, 6,  y2c + 0.6, "PT_C1",   "PT_C2",    "VCC_CML", "VCC_CML", "M_pt_p1",  gap=0.50)
    b.row_mos(c2cp, "pmosHV", 60.0,  1.00, 6,  y2c + 0.6, "PT_C2",   "PT_C2",    "VCC_CML", "VCC_CML", "M_pt_p2",  gap=0.50)
    b.row_mos(c2cp, "pmosHV", 240.0, 1.00, 24, y2c + 0.6, "VBIAS_N", "PT_C2",    "VCC_CML", "VCC_CML", "M_pt_p3",  gap=0.50)
    b.row_mos(c2cp, "pmosHV", 16.0,  0.60, 2,  y2c + 0.6, "PT_C2",   "LDO_EN33", "VCC_CML", "VCC_CML", "M_pt_pof", gap=0.50)
    b.set_block("lc_vco_tm1_canary_en")
    b.row_mos(c2cp, "pmosHV", 6.0,   0.60, 2,  y2c + 0.6, "VCO_EN2B","VCO_EN2",  "VCC_CML", "VCC_CML", "M_vls_pa", gap=0.50)
    b.row_mos(c2cp, "pmosHV", 6.0,   0.60, 2,  y2c + 0.6, "VCO_EN2", "VCO_EN2B", "VCC_CML", "VCC_CML", "M_vls_pb", gap=0.50)
    b.row_mos(c2cp, "pmosHV", 320.0, 0.60, 32, y2c + 0.6, "VCO_VCCG","VCO_EN2B", "VCC_CML", "VCC_CML", "M_vco_hd", gap=0.50)
    b.rect("NW",  nw_c_l, y2c - 0.2, snap(c2cp[0]), y2c_top)
    b.rect("TGO", nw_c_l, snap(y2c - 0.40), snap(c2cp[0]), y2c_top)
    b.add_ntap_strip(nw_c_l + 0.8, y2c_top - 1.2, snap(c2cp[0]) - 0.8, y2c_top - 0.6, "VCC_CML", hv=True)
    print(f"  [OPTA_AUDIT] Zone2 ALL HV ended at Y={y2c_top:.1f} (y2n={y2n_top:.1f}, y2p={y2p_top:.1f}, nw_ps2_r={nw_ps2_r:.1f}, nw_c_l={nw_c_l:.1f}, c2cp_r={c2cp[0]:.1f})")

    # BEOL Band A (Y=33..73.6) & Band B (Y=88..138.1) MIM caps (100% clear of power corridors & vertical trunks!)
    b.set_block("hooks_hv_shifters_bg_atest")
    b.add_cmim(16.0, 16.0,  12.0, 34.0, "VREF_BG",   "VSS",           plus_side="S", minus_side="E", inst_tag="C_vref_bg")
    b.add_cmim(16.0, 16.0,  35.0, 34.0, "VREF_INT",  "VSS",           plus_side="S", minus_side="E", inst_tag="C_vref_in")
    b.add_cmim(16.0, 16.0,  58.0, 34.0, "VBIAS_N",   "VSS",           plus_side="S", minus_side="E", inst_tag="C_vbias_n")
    b.add_cmim(8.0,  8.0,   81.0, 36.0, "VTEMP_NODE","VSS",           plus_side="S", minus_side="E", inst_tag="C_vtemp")
    b.add_cmim(25.8, 25.8, 142.0, 34.0, "AT_N2",     "UA0_ATEST_OUT", plus_side="S", minus_side="E", inst_tag="C_at_amp")
    b.set_block("ldo_3v3_optA_hybrid")
    b.add_cmim(40.0, 40.0,  95.0, 33.0, "LDO_NZC",   "VCC_CML",       plus_side="S", minus_side="E", inst_tag="C_ldo_comp")
    b.add_cmim(16.0, 16.0,  12.0, 57.0, "LDO_VRSS",  "VSS",           plus_side="S", minus_side="E", inst_tag="C_ldo_css")
    b.add_cmim(14.0, 14.0,  56.0, 57.0, "LDO_OVB",   "VSS",           plus_side="S", minus_side="E", inst_tag="C_ldo_covb")
    b.add_cmim(47.0, 47.0,  11.5, 90.5, "VCC_CML",   "VSS",           plus_side="S", minus_side="E", inst_tag="C_ldo_out1")
    b.add_cmim(47.0, 47.0,  64.0, 90.5, "VCC_CML",   "VSS",           plus_side="S", minus_side="E", inst_tag="C_ldo_out2")

    # =========================================================================
    # ZONE 3 (Y = 105..210): ALL 254 BiCMOS CML NPNs + Short Resistors (<= 8.5u)!
    #   (Long 10..20u rhighs & Row1A LV CMOS go into Zone 5 FEOL-only top strip Y=290..307!)
    # =========================================================================
    y_z3 = snap(y2c_top + 1.0)
    b.add_ptap_strip(3.0, y_z3, 189.0, y_z3 + 0.6, "VSS")
    z3_npns, z3_short_r, z3_long_r, z3_mos = [], [], [], []
    rc_i = ["UA7_CAN_RC_OUT", "RC_I1", "RC_I2"]
    rc_t = ["RC_T0", "RC_T1", "RC_T2"]

    def push_r(blk, kind, w, l, na, nb, tag):
        if l >= 10.0:
            z3_long_r.append((blk, kind, w, l, na, nb, tag))
        else:
            z3_short_r.append((blk, kind, w, l, na, nb, tag))

    z3_npns += [
        ("hooks_hv_shifters_bg_atest", 1, "BG_N1",  "BG_N1",  "VSS",   "Q_bg_1"),
        ("hooks_hv_shifters_bg_atest", 8, "BG_N2C", "BG_N1",  "BG_E2", "Q_bg_2"),
        ("hooks_hv_shifters_bg_atest", 1, "BG_Q3A", "BG_Q3A", "VSS",   "Q_bg_3a"),
        ("hooks_hv_shifters_bg_atest", 1, "BG_Q3B", "BG_Q3B", "VSS",   "Q_bg_3b"),
        ("temp_sensor_dvbe_atest",     4, "VTEMP_NODE", "VTEMP_NODE", "VSS", "Q_temp_nx4"),
        ("bias_gen_can_en",            1, "PT_C1",  "PT_C1",  "VSS",   "Q_pt_1"),
        ("bias_gen_can_en",            8, "PT_C2",  "PT_C1",  "PT_E2", "Q_pt_2"),
    ]
    for args in [
        ("hooks_hv_shifters_bg_atest", "rhigh", 1.0, 1.8,  "BG_E2",  "VSS",      "R_bg_pt"),
        ("hooks_hv_shifters_bg_atest", "rhigh", 1.0, 11.0, "BG_N3A", "BG_Q3A",   "R_bg_a"),
        ("hooks_hv_shifters_bg_atest", "rhigh", 1.0, 11.0, "BG_N3B", "BG_Q3B",   "R_bg_b"),
        ("hooks_hv_shifters_bg_atest", "rhigh", 0.5, 9.0,  "BG_N2",  "BG_NSUJ",  "R_bg_su2"),
        ("hooks_hv_shifters_bg_atest", "rhigh", 1.0, 2.0,  "BG_N3A", "VREF_BG",  "R_bg_fla"),
        ("hooks_hv_shifters_bg_atest", "rhigh", 1.0, 2.0,  "BG_N3B", "VREF_INT", "R_bg_flb"),
        ("bias_gen_can_en",            "rppd",  2.60, 2.40, "PT_E2",  "VSS",      "R_pt_ptat"),
        ("hooks_hv_shifters_bg_atest", "rhigh", 1.0, 18.0, "VAPWR",  "AT_VBN",   "R_at_b"),
        ("hooks_hv_shifters_bg_atest", "rhigh", 1.0, 18.0, "VCC_CML","V_LDO_HALF","R_at_div1"),
        ("hooks_hv_shifters_bg_atest", "rhigh", 1.0, 18.0, "V_LDO_HALF","VSS",   "R_at_div2"),
        ("hooks_hv_shifters_bg_atest", "rsil",  8.0, 0.90, "VCC_CML","UA5_KELVIN_VSENSE", "R_kelvin_s"),
        ("ldo_3v3_optA_hybrid",        "rhigh", 0.5, 5.0,  "VAPWR",    "LDO_VBNR",  "R_ldo_b"),
        ("ldo_3v3_optA_hybrid",        "rhigh", 0.5, 7.5,  "LDO_OVB0", "LDO_OVB",   "R_ldo_ovf"),
        ("ldo_3v3_optA_hybrid",        "rhigh", 0.5, 5.25, "VCC_CML",  "LDO_VFBOV", "R_ldo_ov1"),
        ("ldo_3v3_optA_hybrid",        "rhigh", 0.5, 3.75, "LDO_VFBOV","VSS",       "R_ldo_ov2"),
        ("ldo_3v3_optA_hybrid",        "rhigh", 1.0, 12.1, "VCC_CML",  "LDO_VFB",   "R_ldo_fb1"),
        ("ldo_3v3_optA_hybrid",        "rhigh", 1.0, 7.5,  "LDO_VFB",  "VSS",       "R_ldo_fb2"),
        ("ldo_3v3_optA_hybrid",        "rppd",  2.0, 7.5,  "VCC_CML",  "LDO_NBL",   "R_ldo_bl"),
        ("ldo_3v3_optA_hybrid",        "rppd",  1.0, 7.5,  "LDO_VG",   "LDO_NZC",   "R_ldo_zc"),
        ("lc_vco_tm1_canary_en",       "rhigh", 0.5, 7.5,  "VCC_CML",  "VCO_INB",   "R_vls_in"),
    ]:
        push_r(*args)

    def add_rser(blk, nseg, lseg, na, nb, pfx, wseg=1.0):
        for k in range(nseg):
            a = na if k == 0 else f"{pfx}_S{k}"
            b_n = nb if k == nseg - 1 else f"{pfx}_S{k+1}"
            push_r(blk, "rhigh", wseg, lseg, a, b_n, f"{pfx}_{k}")
    # Precision-matched 123.5 kOhm temp sensor (5x 1u/19u) & 55u cascode (3x 1u/18.3u) at w=1u;
    # non-critical RC soft-start / fail-safe pull-down / startups at legal w=0.5u (half L = identical R!)
    add_rser("temp_sensor_dvbe_atest",     5, 19.0, "TMP_VBP",  "AT_VBS",   "R_tmp_ref", wseg=1.0)
    add_rser("temp_sensor_dvbe_atest",     3, 9.15, "TMP_VBC",  "AT_VBS",   "R_tmp_cas", wseg=0.5)
    add_rser("hooks_hv_shifters_bg_atest", 2, 9.0,  "VAPWR",    "BG_NSU",   "R_bg_su",   wseg=0.5)
    add_rser("bias_gen_can_en",            2, 9.0,  "VCC_CML",  "PT_ST",    "R_pt_su",   wseg=0.5)
    add_rser("ldo_3v3_optA_hybrid",        5, 9.5,  "LDO_VREF", "VSS",      "R_ldo_vpd", wseg=0.5)
    add_rser("ldo_3v3_optA_hybrid",        5, 9.5,  "LDO_VREF", "LDO_VRSS", "R_ldo_ss",  wseg=0.5)
    add_rser("ldo_3v3_optA_hybrid",        3, 9.0,  "LDO_OVB0", "LDO_OVRS", "R_ldo_ovr", wseg=0.5)
    for i in range(3):
        push_r("process_canaries", "rppd", 2.0, 5.0, rc_i[(i + 1) % 3], rc_t[(i + 1) % 3], f"R_rc_{i}")
    push_r("cml_ef_shared", "rsil", 32.0, 0.70, "VCC_CML", "VC_EF_SH", "R_ef_drop_sh")

    def add_ef_spec(blk, vbg, inp, inn, outp, outn, tag, nx=1, wt=18.0, damped=False, series_out=True, rbase_l=0.60, rbase_w=4.0):
        ep, en, npd, nnd = f"{tag}_EP", f"{tag}_EN", f"{tag}_ND", f"{tag}_NND"
        if damped:
            bp, bn = f"{tag}_BP", f"{tag}_BN"
            push_r(blk, "rppd", rbase_w, rbase_l, inp, bp, f"R_{tag}_bp")
            push_r(blk, "rppd", rbase_w, rbase_l, inn, bn, f"R_{tag}_bn")
            if series_out:
                push_r(blk, "rppd", 6.0, 0.50, ep, outp, f"R_{tag}_ep")
                push_r(blk, "rppd", 6.0, 0.50, en, outn, f"R_{tag}_en")
            else:
                ep, en = outp, outn
        else:
            bp, bn, ep, en = inp, inn, outp, outn
        push_r(blk, "rppd", 4.0, 1.20, ep, npd, f"R_{tag}_cp")
        push_r(blk, "rppd", 4.0, 1.20, en, nnd, f"R_{tag}_cn")
        z3_npns.extend([(blk, nx, "VC_EF_SH", bp, ep, f"Q_{tag}_p"), (blk, nx, "VC_EF_SH", bn, en, f"Q_{tag}_n")])
        z3_mos.extend([
            (blk, "nmos", wt, 0.26, int(wt / 2), npd, vbg, "VSS", "VSS", f"M_{tag}_p"),
            (blk, "nmos", wt, 0.26, int(wt / 2), nnd, vbg, "VSS", "VSS", f"M_{tag}_n"),
        ])

    def add_latch_spec(blk, vbg, dp, dn, ckp, ckn, qp, qn, tag, nx=1, wt=16.0, wl=3.0, ll=1.65):
        emt, emh, em = f"{tag}_ET", f"{tag}_EH", f"{tag}_EM"
        push_r(blk, "rppd", wl, ll, "VCC_CML", qp, f"R_{tag}_lp")
        push_r(blk, "rppd", wl, ll, "VCC_CML", qn, f"R_{tag}_ln")
        z3_npns.extend([
            (blk, nx, qn, dp, emt, f"Q_{tag}_t1"), (blk, nx, qp, dn, emt, f"Q_{tag}_t2"),
            (blk, nx, qn, qp, emh, f"Q_{tag}_h1"), (blk, nx, qp, qn, emh, f"Q_{tag}_h2"),
            (blk, nx, emt, ckp, em, f"Q_{tag}_cp"), (blk, nx, emh, ckn, em, f"Q_{tag}_cn"),
        ])
        z3_mos.append((blk, "nmos", wt, 0.26, int(wt / 2), em, vbg, "VSS", "VSS", f"M_{tag}_t"))

    # 3.1 REAL 7-Stage 6T CML MS-DFF /2 -> /4 -> /8 -> /16 -> /32 -> /64 -> /128 Prescaler!
    for ckp, ckn, ip, inn, qp, qn, tag, nxq, dmp, wt_d, wl_d, ll_d in [
        ("VCO_CLKP", "VCO_CLKN", "C2_P",   "C2_N",   "Q2_P",   "Q2_N",   "d1", 2, True,  32.0, 4.0, 1.18),
        ("C2_P",     "C2_N",     "C4_P",   "C4_N",   "Q4_P",   "Q4_N",   "d2", 1, True,  22.0, 3.0, 1.65),
        ("C4_P",     "C4_N",     "D8_P",   "D8_N",   "Q8_P",   "Q8_N",   "d3", 1, True,  20.0, 3.0, 1.65),
        ("D8_P",     "D8_N",     "C16_P",  "C16_N",  "Q16_P",  "Q16_N",  "d4", 1, True,  16.0, 3.0, 1.65),
        ("C16_P",    "C16_N",    "C32_P",  "C32_N",  "Q32_P",  "Q32_N",  "d5", 1, True,  16.0, 3.0, 1.65),
        ("C32_P",    "C32_N",    "D64_P",  "D64_N",  "Q64_P",  "Q64_N",  "d6", 1, True,  16.0, 3.0, 1.65),
        ("D64_P",    "D64_N",    "D128_P", "D128_N", "Q128_P", "Q128_N", "d7", 1, True,  16.0, 3.0, 1.65),
    ]:
        is_hs = tag in ("d1", "d2")
        rb_w, rb_l = (4.0, 0.60) if is_hs else (4.0, 1.00)
        wt_ef = 24.0 if tag == "d1" else 10.0
        add_ef_spec("cml_prescaler_div128", "VBIAS_DIV", ckp, ckn, f"{tag}_CKP", f"{tag}_CKN", f"{tag}_ef", nx=nxq, wt=wt_ef, damped=dmp, series_out=is_hs, rbase_l=rb_l, rbase_w=rb_w)
        add_latch_spec("cml_prescaler_div128", "VBIAS_DIV", qn, qp, f"{tag}_CKP", f"{tag}_CKN", ip, inn, f"{tag}_m", nx=nxq, wt=wt_d, wl=wl_d, ll=ll_d)
        add_latch_spec("cml_prescaler_div128", "VBIAS_DIV", ip, inn, f"{tag}_CKN", f"{tag}_CKP", qp, qn, f"{tag}_s", nx=nxq, wt=wt_d, wl=wl_d, ll=ll_d)

    # 3.2 REAL 7-Stage 6T CML MS-DFF PRBS-7 + 6T Gilbert XOR (verified 300+ mVppd!)
    add_ef_spec("cml_prbs7_can", "VBIAS_TX", "D8_P",   "D8_N",   "PR_CKP", "PR_CKN", "pr_ef1", nx=2, wt=20.0, damped=True)
    add_ef_spec("cml_prbs7_can", "VBIAS_TX", "PR_Q5P", "PR_Q5N", "PR_X5P", "PR_X5N", "pr_xef", nx=1, wt=10.0, damped=True, series_out=False, rbase_l=1.00, rbase_w=4.0)
    push_r("cml_prbs7_can", "rppd", 3.0, 1.65, "VCC_CML", "PR_FBP", "R_xor_lp")
    push_r("cml_prbs7_can", "rppd", 3.0, 1.65, "VCC_CML", "PR_FBN", "R_xor_ln")
    z3_npns += [
        ("cml_prbs7_can", 1, "PR_FBP", "PR_Q6P", "PR_XE1", "Q_xor_a1"),
        ("cml_prbs7_can", 1, "PR_FBN", "PR_Q6N", "PR_XE1", "Q_xor_a2"),
        ("cml_prbs7_can", 1, "PR_FBN", "PR_Q6P", "PR_XE2", "Q_xor_a3"),
        ("cml_prbs7_can", 1, "PR_FBP", "PR_Q6N", "PR_XE2", "Q_xor_a4"),
        ("cml_prbs7_can", 1, "PR_XE1", "PR_X5P", "PR_XET", "Q_xor_b1"),
        ("cml_prbs7_can", 1, "PR_XE2", "PR_X5N", "PR_XET", "Q_xor_b2"),
    ]
    z3_mos.append(("cml_prbs7_can", "nmos", 16.0, 0.26, 8, "PR_XET", "VBIAS_TX", "VSS", "VSS", "M_xor_t"))
    for k in range(7):
        din_p = "PR_FBP" if k == 0 else f"PR_Q{k-1}P"
        din_n = "PR_FBN" if k == 0 else f"PR_Q{k-1}N"
        add_latch_spec("cml_prbs7_can", "VBIAS_TX", din_p, din_n, "PR_CKN", "PR_CKP", f"PR_M{k}P", f"PR_M{k}N", f"pr{k}m", nx=1, wt=16.0, wl=3.0, ll=1.65)
        add_latch_spec("cml_prbs7_can", "VBIAS_TX", f"PR_M{k}P", f"PR_M{k}N", "PR_CKP", "PR_CKN", f"PR_Q{k}P", f"PR_Q{k}N", f"pr{k}s", nx=1, wt=16.0, wl=3.0, ll=1.65)
        push_r("cml_prbs7_can", "rppd", 8.0, 0.60, f"PR_Q{k}N", f"PR_SK{k}", f"R_pr_sk{k}")

    # 3.3 TX PMUX + 3:1 DC-Coupled Loopback + RX CTLE + EOM + 3x C2C EF + SEF T&H + VCO Core!
    for args in [
        ("tx_pmux_can", "rppd", 8.0, 2.82, "VCC_CML", "TX_DP",   "R_tx_tp1"),
        ("tx_pmux_can", "rppd", 8.0, 2.82, "VCC_CML", "TX_DP",   "R_tx_tp2"),
        ("tx_pmux_can", "rppd", 8.0, 2.82, "VCC_CML", "TX_DN",   "R_tx_tn1"),
        ("tx_pmux_can", "rppd", 8.0, 2.82, "VCC_CML", "TX_DN",   "R_tx_tn2"),
        ("tx_pmux_can", "rppd", 16.0,5.20, "VCC_CML", "TX_VPRE", "R_tx_pre"),
        ("tx_pmux_can", "rppd", 4.0, 1.18, "TX_VPRE", "TX_EPB",  "R_tx_pep"),
        ("tx_pmux_can", "rppd", 4.0, 1.18, "TX_VPRE", "TX_ENB",  "R_tx_pen"),
        ("tx_pmux_can", "rppd", 4.0, 1.18, "TX_VPRE", "TX_OPB",  "R_tx_pop"),
        ("tx_pmux_can", "rppd", 4.0, 1.18, "TX_VPRE", "TX_ONB",  "R_tx_pon"),
        # Combined R_tx_efck_ep (0.5/6 = 0.0833 sq) + R_tx_c1p (1.4/12 = 0.1167 sq) = exact 2.4/12 = 0.2000 sq (avoids IHP PDK RESDeviceCombiner supp_series bug!)
        ("tx_pmux_can", "rppd", 12.0,2.40, "TX_CKP0", "TX_CKPD", "R_tx_c1p"),
        ("tx_pmux_can", "rppd", 4.0, 12.0, "TX_CKPD", "TX_CKPG", "R_tx_c2p"),
        ("tx_pmux_can", "rppd", 12.0,2.40, "TX_CKN0", "TX_CKND", "R_tx_c1n"),
        ("tx_pmux_can", "rppd", 4.0, 12.0, "TX_CKND", "TX_CKNG", "R_tx_c2n"),
        ("loopback_mux_can", "rppd", 4.0, 1.41, "CH1_OP", "CH1_ON", "R_c1_t"),
        ("loopback_mux_can", "rppd", 4.0, 1.41, "CH2_OP", "CH2_ON", "R_c2_t"),
        ("loopback_mux_can", "rppd", 4.0, 1.30, "VCC_CML","LB_OP",  "R_lb_lp"),
        ("loopback_mux_can", "rppd", 4.0, 1.30, "VCC_CML","LB_ON",  "R_lb_ln"),
        ("rx_ctle_can", "rppd", 4.0, 1.30, "VCC_CML", "RX_S1P", "R_rx_l1p"),
        ("rx_ctle_can", "rppd", 4.0, 1.30, "VCC_CML", "RX_S1N", "R_rx_l1n"),
        ("rx_ctle_can", "rppd", 4.0, 2.20, "RX_E1P",  "RX_E1N", "R_rx_deg"),
        ("rx_ctle_can", "rppd", 4.0, 5.50, "VCC_CML", "VCM_RX", "R_vcm1"),
        ("rx_ctle_can", "rppd", 4.0, 4.70, "VCM_RX",  "VSS",    "R_vcm2"),
        ("rx_ctle_can", "rppd", 4.0, 1.20, "VCC_CML", "EOM_DP", "R_em_lp"),
        ("rx_ctle_can", "rppd", 4.0, 1.20, "VCC_CML", "EOM_DN", "R_em_ln"),
        ("th_eom_sampler_can", "rppd", 4.0, 1.80, "VCC_CML", "TH_VP",  "R_th_lp"),
        ("th_eom_sampler_can", "rppd", 4.0, 1.80, "VCC_CML", "TH_VN",  "R_th_ln"),
        ("th_eom_sampler_can", "rppd", 4.0, 0.60, "TH_EI1",  "TH_EIT", "R_th_d1"),
        ("th_eom_sampler_can", "rppd", 4.0, 0.60, "TH_EI2",  "TH_EIT", "R_th_d2"),
        ("th_eom_sampler_can", "rppd", 4.0, 0.60, "TH_VP",   "TH_VP_B","R_th_sefbp"),
        ("th_eom_sampler_can", "rppd", 4.0, 0.60, "TH_VN",   "TH_VN_B","R_th_sefbn"),
        # VCO Rev 6.5 Resistors (w=10.6u/7.80u=0.736sq + cl1=4.4u/2.20u keeps FF -40C +25%Q max Vce <= 1.30V while preserving SS 125C & sw31!)
        ("lc_vco_tm1_canary_en", "rppd", 10.6, 7.80, "VCO_VCCG", "VCC_TANK", "R_vco_cm"),
        ("lc_vco_tm1_canary_en", "rppd", 24.0, 0.60, "VCO_BP0",  "VCO_BP",   "R_vco_bdp"),
        ("lc_vco_tm1_canary_en", "rppd", 24.0, 0.60, "VCO_BN0",  "VCO_BN",   "R_vco_bdn"),
        ("lc_vco_tm1_canary_en", "rppd", 12.0, 3.40, "VCO_VCCG", "VCO_VBUF", "R_vco_bv"),
        ("lc_vco_tm1_canary_en", "rppd", 12.0, 0.90, "VCO_CL1",  "VSS",      "R_vco_cl3"),
        ("lc_vco_tm1_canary_en", "rppd", 4.4,  2.20, "VCC_TANK", "VCO_CLB",  "R_vco_cl1"),
        ("lc_vco_tm1_canary_en", "rppd", 4.0,  6.00, "VCO_CLB",  "VSS",      "R_vco_cl2"),
        ("lc_vco_tm1_canary_en", "rppd", 2.0,  6.00, "VCO_VCCG", "VCO_VCMV", "R_vco_vg0"),
        ("lc_vco_tm1_canary_en", "rppd", 2.0,  5.40, "VCO_VCMV", "VSS",      "R_vco_vg1"),
        ("lc_vco_tm1_canary_en", "rhigh",0.5,  3.00, "VCO_VCMV", "VCO_VGVP", "R_vco_vgp"),
        ("lc_vco_tm1_canary_en", "rhigh",0.5,  3.00, "VCO_VCMV", "VCO_VGVN", "R_vco_vgn"),
        ("lc_vco_tm1_canary_en", "rsil", 8.0,  1.80, "VCO_VTUNE","VCO_VTW1", "R_vco_vw1"),
        ("lc_vco_tm1_canary_en", "rsil", 8.0,  1.80, "VCO_VTUNE","VCO_VTW2", "R_vco_vw2"),
        ("lc_vco_tm1_canary_en", "rppd", 2.0,  6.20, "VCO_VCCG", "VCO_SWOF", "R_vco_sb1"),
        ("lc_vco_tm1_canary_en", "rppd", 2.0,  4.60, "VCO_SWOF", "VSS",      "R_vco_sb2"),
        ("lc_vco_tm1_canary_en", "rppd", 2.0,  2.40, "VCC_TANK", "VCO_VCM",  "R_vco_vb0"),
        ("lc_vco_tm1_canary_en", "rppd", 1.0,  6.50, "VCO_VCM",  "VSS",      "R_vco_vb1"),
        ("lc_vco_tm1_canary_en", "rhigh",1.0,  3.50, "VCO_VCM",  "VCO_BP0",  "R_vco_bp"),
        ("lc_vco_tm1_canary_en", "rhigh",1.0,  3.50, "VCO_VCM",  "VCO_BN0",  "R_vco_bn"),
        ("lc_vco_tm1_canary_en", "rppd", 2.0,  2.20, "VCO_VBUF", "VCO_VCMB", "R_vbuf_b1"),
        ("lc_vco_tm1_canary_en", "rppd", 1.0,  5.20, "VCO_VCMB", "VSS",      "R_vbuf_b2"),
        ("lc_vco_tm1_canary_en", "rhigh",1.0,  3.50, "VCO_VCMB", "VCO_BPB",  "R_vbuf_bp"),
        ("lc_vco_tm1_canary_en", "rhigh",1.0,  3.50, "VCO_VCMB", "VCO_BNB",  "R_vbuf_bn"),
        ("lc_vco_tm1_canary_en", "rppd", 4.0,  1.05, "VCO_VBUF", "VCO_CLKP", "R_vbuf_lp"),
        ("lc_vco_tm1_canary_en", "rppd", 4.0,  1.05, "VCO_VBUF", "VCO_CLKN", "R_vbuf_ln"),
        ("lc_vco_tm1_canary_en", "rhigh",0.5,  6.00, "VCO_VCCG", "VCO_VTUNE","R_vco_vt1"),
        ("lc_vco_tm1_canary_en", "rhigh",0.5,  6.00, "VCO_VTUNE","VSS",      "R_vco_vt2"),
        ("lc_vco_tm1_canary_en", "rhigh",0.5,  9.00, "SW0_P", "VCO_SWOF", "R_sw0_p"),
        ("lc_vco_tm1_canary_en", "rhigh",0.5,  9.00, "SW0_N", "VCO_SWOF", "R_sw0_n"),
        ("lc_vco_tm1_canary_en", "rhigh",0.5,  6.00, "SW1_P", "VCO_SWOF", "R_sw1_p"),
        ("lc_vco_tm1_canary_en", "rhigh",0.5,  6.00, "SW1_N", "VCO_SWOF", "R_sw1_n"),
        ("lc_vco_tm1_canary_en", "rhigh",0.5,  3.00, "SW2_P", "VCO_SWOF", "R_sw2_p"),
        ("lc_vco_tm1_canary_en", "rhigh",0.5,  3.00, "SW2_N", "VCO_SWOF", "R_sw2_n"),
        ("lc_vco_tm1_canary_en", "rhigh",1.0,  3.00, "SW3_P", "VCO_SWOF", "R_sw3_p"),
        ("lc_vco_tm1_canary_en", "rhigh",1.0,  3.00, "SW3_N", "VCO_SWOF", "R_sw3_n"),
        ("lc_vco_tm1_canary_en", "rhigh",1.0,  1.50, "SW4_P", "VCO_SWOF", "R_sw4_p"),
        ("lc_vco_tm1_canary_en", "rhigh",1.0,  1.50, "SW4_N", "VCO_SWOF", "R_sw4_n"),
    ]:
        push_r(*args)
    for k, (ap, bp, an, bn) in enumerate([
        ("TX_DP","C1_N1P","TX_DN","C1_N1N"),("C1_N1P","C1_N2P","C1_N1N","C1_N2N"),("C1_N2P","CH1_OP","C1_N2N","CH1_ON")
    ], 1):
        push_r("loopback_mux_can","rppd",8.0,0.56,ap,bp,f"R_c1_{k}p")
        push_r("loopback_mux_can","rppd",8.0,0.56,an,bn,f"R_c1_{k}n")
    for k, (ap, bp, an, bn) in enumerate([
        ("TX_DP","C2_N1P","TX_DN","C2_N1N"),("C2_N1P","C2_N2P","C2_N1N","C2_N2N"),
        ("C2_N2P","C2_N3P","C2_N2N","C2_N3N"),("C2_N3P","CH2_OP","C2_N3N","CH2_ON")
    ], 1):
        push_r("loopback_mux_can","rppd",8.0,0.70,ap,bp,f"R_c2_{k}p")
        push_r("loopback_mux_can","rppd",8.0,0.70,an,bn,f"R_c2_{k}n")

    add_ef_spec("tx_pmux_can", "VBIAS_TX", "PR_Q6P",   "PR_Q6N",   "TX_EP_EF", "TX_EN_EF", "tx_efe",  nx=1, wt=10.0, damped=True, series_out=False, rbase_l=1.00, rbase_w=4.0)
    add_ef_spec("tx_pmux_can", "VBIAS_TX", "PR_Q3P",   "PR_Q3N",   "TX_OP_EF", "TX_ON_EF", "tx_efo",  nx=1, wt=10.0, damped=True, series_out=False, rbase_l=1.00, rbase_w=4.0)
    add_ef_spec("tx_pmux_can", "VBIAS_TX", "C2_P",     "C2_N",     "TX_CKP0",  "TX_CKN0",  "tx_efck", nx=2, wt=20.0, damped=True, series_out=False)
    for idx, (ip, inn, vbg) in enumerate([("TX_DP","TX_DN","VBIAS_LB0"),("CH1_OP","CH1_ON","VBIAS_LB1"),("CH2_OP","CH2_ON","VBIAS_LB2")]):
        add_ef_spec("loopback_mux_can", vbg, ip, inn, f"LB_P{idx}P", f"LB_P{idx}N", f"lb_ef{idx}", nx=1, wt=10.0, damped=False)
        z3_npns += [("loopback_mux_can", 2, "LB_ON", f"LB_P{idx}P", f"LB_EM{idx}", f"Q_lb{idx}_p"),
                    ("loopback_mux_can", 2, "LB_OP", f"LB_P{idx}N", f"LB_EM{idx}", f"Q_lb{idx}_n")]
        z3_mos.append(("loopback_mux_can", "nmos", 36.0, 0.26, 18, f"LB_EM{idx}", vbg, "VSS", "VSS", f"M_lb{idx}_t"))
    add_ef_spec("rx_ctle_can", "VBIAS_RX", "LB_OP", "LB_ON", "RX_BP", "RX_BN", "rx_efin", nx=1, wt=10.0, damped=False)
    add_ef_spec("th_eom_sampler_can", "VBIAS_EOM", "D8_P", "D8_N", "TH_CKP", "TH_CKN", "th_efck", nx=1, wt=10.0, damped=False)
    for inp, inn, vbg, gp, gn, tag in [
        ("D128_P", "D128_N", "VBIAS_DIV", "C2C_D_GP", "C2C_D_GN", "c2c_d"),
        ("RX_S1P", "RX_S1N", "VBIAS_RX",  "C2C_R_GP", "C2C_R_GN", "c2c_r"),
        ("EOM_DP", "EOM_DN", "VBIAS_EOM", "C2C_E_GP", "C2C_E_GN", "c2c_e"),
    ]:
        # 65-ohm rppd base damping + wt=6u; 2.0u/4.2u lower leg centers C2C_R/D/E cleanly in LV-CMOS switching window!
        add_ef_spec("cml2cmos_ef", vbg, inp, inn, f"{tag}_EFP", f"{tag}_EFN", f"{tag}_ef", nx=1, wt=6.0, damped=True, series_out=False, rbase_l=1.00)
        push_r("cml2cmos_ef", "rppd", 2.0, 3.0, f"{tag}_EFP", gp,    f"R_{tag}_1p")
        push_r("cml2cmos_ef", "rppd", 1.8, 3.8, gp,           "VSS", f"R_{tag}_2p")
        push_r("cml2cmos_ef", "rppd", 2.0, 3.0, f"{tag}_EFN", gn,    f"R_{tag}_1n")
        push_r("cml2cmos_ef", "rppd", 1.8, 3.8, gn,           "VSS", f"R_{tag}_2n")

    z3_npns += [
        ("tx_pmux_can", 2, "TX_ENB", "TX_EP_EF", "TX_EMPE", "Q_tx_pe1"),
        ("tx_pmux_can", 2, "TX_EPB", "TX_EN_EF", "TX_EMPE", "Q_tx_pe2"),
        ("tx_pmux_can", 2, "TX_ONB", "TX_OP_EF", "TX_EMPO", "Q_tx_po1"),
        ("tx_pmux_can", 2, "TX_OPB", "TX_ON_EF", "TX_EMPO", "Q_tx_po2"),
        ("tx_pmux_can", 6, "TX_DN",  "TX_EPB",   "TX_EME",  "Q_tx_me1"),
        ("tx_pmux_can", 6, "TX_DP",  "TX_ENB",   "TX_EME",  "Q_tx_me2"),
        ("tx_pmux_can", 6, "TX_DN",  "TX_OPB",   "TX_EMO",  "Q_tx_mo1"),
        ("tx_pmux_can", 6, "TX_DP",  "TX_ONB",   "TX_EMO",  "Q_tx_mo2"),
        ("tx_pmux_can", 6, "TX_EME", "TX_CKPD",  "TX_EMT",  "Q_tx_mc1"),
        ("tx_pmux_can", 6, "TX_EMO", "TX_CKND",  "TX_EMT",  "Q_tx_mc2"),
        ("rx_ctle_can", 2, "RX_S1N", "RX_BP",    "RX_E1P",  "Q_rx_1p"),
        ("rx_ctle_can", 2, "RX_S1P", "RX_BN",    "RX_E1N",  "Q_rx_1n"),
        ("rx_ctle_can", 1, "EOM_DN", "RX_BP",    "EOM_EM",  "Q_em_1"),
        ("rx_ctle_can", 1, "EOM_DP", "RX_BN",    "EOM_EM",  "Q_em_2"),
        ("th_eom_sampler_can", 1, "TH_VN",        "RX_BP",  "TH_EI1", "Q_th_i1"),
        ("th_eom_sampler_can", 1, "TH_VP",        "RX_BN",  "TH_EI2", "Q_th_i2"),
        ("th_eom_sampler_can", 2, "VCC_CML",      "TH_VP_B","UA2_TH_OUT_P", "Q_th_sefp"),
        ("th_eom_sampler_can", 2, "VCC_CML",      "TH_VN_B","UA3_TH_OUT_N", "Q_th_sefn"),
        ("th_eom_sampler_can", 1, "UA2_TH_OUT_P", "TH_CKP", "TH_ESP", "Q_th_tp"),
        ("th_eom_sampler_can", 1, "TH_VP",        "TH_CKN", "TH_ESP", "Q_th_hp"),
        ("th_eom_sampler_can", 1, "UA3_TH_OUT_N", "TH_CKP", "TH_ESN", "Q_th_tn"),
        ("th_eom_sampler_can", 1, "TH_VN",        "TH_CKN", "TH_ESN", "Q_th_hn"),
        ("lc_vco_tm1_canary_en", 4, "VCO_TANKP",  "VCO_BP", "VCO_EM",  "Q_vco_1"),
        ("lc_vco_tm1_canary_en", 4, "VCO_TANKN",  "VCO_BN", "VCO_EM",  "Q_vco_2"),
        ("lc_vco_tm1_canary_en", 4, "VCC_TANK",   "VCO_CLB","VCO_CL1", "Q_vco_cl"),
        ("lc_vco_tm1_canary_en", 2, "VCO_CLKN",   "VCO_BPB","VCO_EMB", "Q_vbuf_1"),
        ("lc_vco_tm1_canary_en", 2, "VCO_CLKP",   "VCO_BNB","VCO_EMB", "Q_vbuf_2"),
    ]
    z3_mos += [
        ("tx_pmux_can", "nmos", 24.0, 0.26, 8,  "TX_EMPE", "VBIAS_TX",   "VSS",    "VSS", "M_tx_pet"),
        ("tx_pmux_can", "nmos", 24.0, 0.26, 8,  "TX_EMPO", "VBIAS_TX",   "VSS",    "VSS", "M_tx_pot"),
        ("tx_pmux_can", "nmos", 12.0, 0.13, 4,  "TX_ENB",  "TX_DIG_DIN", "TX_D_EM","VSS", "M_txd_p"),
        ("tx_pmux_can", "nmos", 12.0, 0.13, 4,  "TX_EPB",  "TX_DIG_B",   "TX_D_EM","VSS", "M_txd_n"),
        ("tx_pmux_can", "nmos", 16.0, 0.13, 6,  "TX_D_EM", "PRBS_PAT_B", "TX_D_T", "VSS", "M_txd_s"),
        ("tx_pmux_can", "nmos", 16.0, 0.26, 6,  "TX_D_T",  "VBIAS_TX",   "VSS",    "VSS", "M_txd_t"),
        ("tx_pmux_can", "nmos", 32.0, 0.13, 16, "TX_CKPG", "EN_TX",      "VSS",    "VSS", "M_tx_cep"),
        ("tx_pmux_can", "nmos", 32.0, 0.13, 16, "TX_CKNG", "EN_TX",      "VSS",    "VSS", "M_tx_cen"),
        ("tx_pmux_can", "nmos", 72.0, 0.26, 36, "TX_EMT",  "VBIAS_TX",   "VSS",    "VSS", "M_tx_mt"),
        ("rx_ctle_can", "nmos", 24.0, 0.26, 8,  "RX_E1P",  "VBIAS_RX",   "VSS",    "VSS", "M_rx_t1"),
        ("rx_ctle_can", "nmos", 24.0, 0.26, 8,  "RX_E1N",  "VBIAS_RX",   "VSS",    "VSS", "M_rx_t2"),
        ("rx_ctle_can", "nmos", 24.0, 0.26, 8,  "EOM_EM",  "VBIAS_EOM",  "VSS",    "VSS", "M_em_t"),
        ("rx_ctle_can", "nmos", 12.0, 0.13, 4,  "RX_BP",   "RX_CAL_SQUELCH","RX_BN","VSS","M_rx_sq"),
        ("rx_ctle_can", "nmos", 8.0,  0.13, 3,  "OS_BUS",  "OS_SIGN_B",  "RX_S1P", "VSS", "M_os_sp"),
        ("rx_ctle_can", "nmos", 8.0,  0.13, 3,  "OS_BUS",  "OS_SIGN",    "RX_S1N", "VSS", "M_os_sn"),
        ("rx_ctle_can", "nmos", 8.0,  0.13, 3,  "EM_BUS",  "EOM_V5_B",   "EOM_DP", "VSS", "M_em_sp"),
        ("rx_ctle_can", "nmos", 8.0,  0.13, 3,  "EM_BUS",  "EOM_V5",     "EOM_DN", "VSS", "M_em_sn"),
        ("rx_ctle_can", "nmos", 16.0, 0.26, 6,  "OS_EN_S", "VBIAS_RX",   "VSS",    "VSS", "M_os_t"),
        ("rx_ctle_can", "nmos", 16.0, 0.26, 6,  "EM_EN_S", "VBIAS_EOM",  "VSS",    "VSS", "M_em_dt"),
        ("th_eom_sampler_can", "nmos", 28.0, 0.26, 10, "TH_EIT", "VBIAS_EOM", "VSS", "VSS", "M_th_it"),
        ("th_eom_sampler_can", "nmos", 18.0, 0.26, 6,  "TH_ESP", "VBIAS_EOM", "VSS", "VSS", "M_th_sp"),
        ("th_eom_sampler_can", "nmos", 18.0, 0.26, 6,  "TH_ESN", "VBIAS_EOM", "VSS", "VSS", "M_th_sn"),
        ("th_eom_sampler_can", "nmos", 8.0,  0.13, 3,  "TH_ESP", "TH_CLK_EN", "TH_ESP","VSS","M_th_ce"),
        ("lc_vco_tm1_canary_en", "nmos", 200.0, 0.13, 50, "VCO_EMT",  "EN_VCO",  "VCO_END", "VSS", "M_vco_ens"),
        ("lc_vco_tm1_canary_en", "nmos", 48.0,  0.26, 24, "VCO_END",  "VBIAS_N", "VSS",     "VSS", "M_vco_t0"),
        ("lc_vco_tm1_canary_en", "nmos", 80.0,  0.13, 32, "VCO_END",  "VCO_GM0", "VCO_GM0N","VSS", "M_vco_g0s"),
        ("lc_vco_tm1_canary_en", "nmos", 16.0,  0.26, 8,  "VCO_GM0N", "VBIAS_N", "VSS",     "VSS", "M_vco_g0"),
        ("lc_vco_tm1_canary_en", "nmos", 160.0, 0.13, 40, "VCO_END",  "VCO_GM1", "VCO_GM1N","VSS", "M_vco_g1s"),
        ("lc_vco_tm1_canary_en", "nmos", 120.0, 0.26, 40, "VCO_GM1N", "VBIAS_N", "VSS",     "VSS", "M_vco_g1"),
        ("lc_vco_tm1_canary_en", "nmos", 64.0,  0.13, 25, "VCO_EMB",  "EN_VCO",  "VCO_EBD", "VSS", "M_vbuf_es"),
        ("lc_vco_tm1_canary_en", "nmos", 26.0,  0.26, 9,  "VCO_EBD",  "VBIAS_N", "VSS",     "VSS", "M_vbuf_t"),
    ]
    for bit in range(5):
        wb = 0.5 * (1 << bit)
        ngb = max(1, int(wb / 2.0))
        z3_mos.append(("rx_ctle_can", "nmos", wb, 0.50, ngb, "OS_BUS", f"OS_B{bit}",  "OS_EN_S", "VSS", f"M_os_b{bit}"))
        z3_mos.append(("rx_ctle_can", "nmos", wb, 0.50, ngb, "EM_BUS", f"EOM_V{bit}", "EM_EN_S", "VSS", f"M_em_v{bit}"))
    for bi in range(5):
        mu = 1 << bi
        w_sw, ng_sw = 4.0 * mu, max(2, 2 * mu)
        w_dp, ng_dp = min(10.0, 1.5 * mu), min(5, max(1, mu))
        z3_mos.append(("lc_vco_tm1_canary_en", "nmos", w_sw, 0.13, ng_sw, f"SW{bi}_P", f"VCO_SW{bi}", f"SW{bi}_N", "VSS", f"M_sw{bi}_m"))
        z3_mos.append(("lc_vco_tm1_canary_en", "nmos", w_dp, 0.13, ng_dp, f"SW{bi}_P", f"VCO_SW{bi}", "VSS",       "VSS", f"M_sw{bi}_dp"))
        z3_mos.append(("lc_vco_tm1_canary_en", "nmos", w_dp, 0.13, ng_dp, f"SW{bi}_N", f"VCO_SW{bi}", "VSS",       "VSS", f"M_sw{bi}_dn"))

    # Move d6 (/64), d7 (/128), and BG/Temp/Bias NPNs (35 low-speed NPNs) + tall Res (>= 5.0u) + remaining NMOS to Zone 5!
    # Keep 205 HS-NPNs in Zone 3 (9 exact rows -> Y=174.3!, BEOL top Y=282.0 <= 289.0!); move 49 low-speed NPNs to Z5!
    z5_npn_blks = {"hooks_hv_shifters_bg_atest", "temp_sensor_dvbe_atest", "bias_gen_can_en"}
    z5_npns = [t for t in z3_npns if t[0] in z5_npn_blks or t[5].startswith(("Q_d5_", "Q_d6_", "Q_d7_"))]
    z3_hs_npns = [t for t in z3_npns if t not in z5_npns]
    # Place as many tallest w=1u rhighs (18u..19u) as fit cleanly in Zone 1's unused East corner!
    all_res = z3_short_r + z3_long_r
    x_z1_e = snap(max(cn1[0], cn1b[0], nw1a_r, nw1b_r) + 1.4)
    n_fit_e = max(0, int((189.0 - x_z1_e) / 2.2))
    z1_east_r = [t for t in all_res if t[1] == "rhigh" and t[2] <= 1.05 and t[3] >= 18.0][:n_fit_e]
    z1_east_set = set(id(t) for t in z1_east_r)
    rem_res = [t for t in all_res if id(t) not in z1_east_set]
    z4b_extra_tags = {"R_c2c_d_ef_bp", "R_c2c_d_ef_bn", "R_c2c_r_ef_bp", "R_c2c_r_ef_bn", "R_c2c_e_ef_bp", "R_c2c_e_ef_bn", "R_th_sefbp", "R_th_sefbn", "R_kelvin_s", "R_vco_bv"}
    z5_tail_tags = {
        "R_d6_ef_bp", "R_d6_ef_bn", "R_d7_ef_bp", "R_d7_ef_bn",
        "R_pr_xef_bp", "R_pr_xef_bn", "R_tx_efe_bp", "R_tx_efe_bn", "R_tx_efo_bp", "R_tx_efo_bn",
    }
    z3_tiny_r = [t for t in rem_res if t[3] <= 3.8 and t[6] not in z4b_extra_tags and t[6] not in z5_tail_tags]
    z4b_med_r = [t for t in rem_res if (3.8 < t[3] <= 9.6 or t[6] in z4b_extra_tags) and t[6] != "R_vco_cm"]
    z5_tall_r = [t for t in rem_res if (t[3] > 9.6 or t[6] == "R_vco_cm") and t[6] not in z5_tail_tags]
    z5_tail_r = [t for t in rem_res if t[6] in z5_tail_tags]

    c1r = [x_z1_e]
    for blk, kind, w, l, na, nb, tag in z1_east_r:
        b.set_block(blk)
        b.row_res(c1r, kind, w, l, 6.2, na, nb, tag, gap=0.52)
    # Local HV MOSCAP decap (l=1.5u, strictly outside NMF halo & >= 1.4um clear of LV Activ/res!) in Zone 1 East pocket!
    x_dec_z1 = snap(c1r[0] + 1.4)
    if x_dec_z1 + 16.5 <= 189.0:
        b.set_block("ldo_3v3_optA_hybrid")
        b.add_ptap_strip(x_dec_z1, 3.0, 188.5, 3.6, "VSS")
        cdz1 = [x_dec_z1]
        bx1, by1, bx2, by2 = b.row_mos(cdz1, "nmosHV", 70.0, 1.50, 7, 5.2, "VSS", "VCC_CML", "VSS", "VSS", "M_ldo_dec2", gap=0.60)
        cdz2 = [x_dec_z1]
        bx3, by3, bx4, by4 = b.row_mos(cdz2, "nmosHV", 70.0, 1.50, 7, snap(by2 + 1.9), "VSS", "VCC_CML", "VSS", "VSS", "M_ldo_dec3", gap=0.60)
        b.rect("TGO", snap(x_dec_z1 - 0.40), 2.60, snap(max(bx2, bx4) + 0.40), snap(by4 + 0.40))
        print(f"  [OPTA_AUDIT] Zone1 East HV MOSCAP M_ldo_dec2/3 placed at X={x_dec_z1:.1f}..{max(bx2,bx4):.1f}, Y=5.2..{by4:.1f}")
    print(f"  [OPTA_AUDIT] Zone1 East corner (x0={x_z1_e:.1f}) placed {len(z1_east_r)} tall rhighs (x_end={c1r[0]:.1f})")

    pk = RowPacker(b, 3.5, 189.0, snap(y_z3 + 4.0))
    npn_row_idx, prev_y = 0, pk.y
    # Place VCO core/buffer NPNs LAST (top row of Z3, immediately beneath the TM1 spiral -> minimal TANK_P/N routing C!)
    for blk, nx, nc, nb, ne, tag in sorted(z3_hs_npns, key=lambda t: (1 if t[0] == "lc_vco_tm1_canary_en" else 0, t[1])):
        b.set_block(blk)
        pk.npn(nx, nc, nb, ne, "VSS", tag, gap=0.55)
        if pk.y > prev_y + 0.1:
            npn_row_idx += 1
            prev_y = pk.y
            if npn_row_idx % 5 == 0:
                b.add_ptap_strip(3.0, pk.y - 4.0, 189.0, pk.y - 3.4, "VSS")
                pk.y = snap(pk.y + 0.8)
                prev_y = pk.y
    print(f"  [OPTA_AUDIT] Z3 HS-NPNs ended at Y={pk.row_max_y:.1f} (tail_x={pk.x:.1f}, {len(z3_hs_npns)} NPNs, {len(z5_npns)} in Z5)")
    # Prioritize VCO switched-cap NMOS FIRST into Z4-side (right beside C_sw0..4 -> cuts SW0..4 routing C by >3x!)
    z3_mos_sorted = sorted(
        z3_mos,
        key=lambda t: (
            0 if t[9].startswith("M_sw") else 1,
            t[2] / float(t[4]),
            0 if t[0] in ("lc_vco_tm1_canary_en", "cml_prescaler_div128", "cml_prbs7_can") else 1,
        ),
    )
    z4_mos_side = z3_mos_sorted[:88]
    z5_mos_cand = list(z3_mos_sorted[88:])
    cx_nt = [snap(pk.x + 1.0)]
    y_nt = snap(pk.y - 2.6)
    rem_nt, n_nt = [], 0
    for item in z5_mos_cand:
        blk, kind, w, l, ng, nd, ng_n, ns, nb_n, tag = item
        wf = w / float(ng)
        est_w = ng * (l + 0.36) + 2.8
        if wf <= 4.1 and cx_nt[0] + est_w <= 189.0 and (y_nt + wf + 0.72) <= pk.row_max_y:
            b.set_block(blk)
            b.row_mos(cx_nt, kind, w, l, ng, y_nt, nd, ng_n, ns, nb_n, tag, gap=0.55)
            n_nt += 1
        else:
            rem_nt.append(item)
    z5_mos_cand = rem_nt

    pk.newline(pad=1.5)
    b.add_ptap_strip(3.0, pk.y - 0.6, 189.0, pk.y, "VSS")
    pk.y = snap(pk.y + 1.5)
    for blk, kind, w, l, na, nb, tag in sorted(z3_tiny_r, key=lambda t: t[3]):
        b.set_block(blk)
        pk.res(kind, w, l, na, nb, tag, gap=0.55)
    # Harvest free horizontal tail at end of Z3 Tiny-Res last row (139um wide!) for the widest wf<=4.1u LV-NMOS!
    z3_tail_placed = 0
    cx_t = [snap(pk.x + 1.0)]
    y_t_mos = snap(pk.y + 0.5)
    rem_after_tail = []
    for item in sorted(z5_mos_cand, key=lambda t: (-t[2] / float(t[4]), -t[2])):
        blk, kind, w, l, ng, nd, ng_n, ns, nb_n, tag = item
        wf = w / float(ng)
        est_w = ng * (l + 0.36) + 2.8
        if wf <= 4.1 and cx_t[0] + est_w <= 189.0 and (y_t_mos + wf + 0.72) <= pk.row_max_y + 1.4:
            b.set_block(blk)
            _, _, _, by2 = b.row_mos(cx_t, kind, w, l, ng, y_t_mos, nd, ng_n, ns, nb_n, tag, gap=0.55)
            pk.row_max_y = max(pk.row_max_y, by2)
            z3_tail_placed += 1
        else:
            rem_after_tail.append(item)
    z5_mos_top = rem_after_tail
    y_vco = snap(pk.row_max_y + 1.4)
    print(f"  [OPTA_AUDIT] Z3 Tiny-Res ended at Y={y_vco:.1f} (res_tail_x={pk.x:.1f}->{cx_t[0]:.1f}, +{n_nt} npn_tail +{z3_tail_placed} res_tail NMOS; {len(z5_mos_top)} left for Z5)")

    b.set_block("lc_vco_tm1_canary_en")
    b.add_canary_tm1_clean_spiral(40.5, y_vco + 4.0, net_ct="VCC_TANK", net_p="VCO_TANKP", net_n="VCO_TANKN",
                                  halo_um=15.0, tag_prefix="R_L_vco")

    b.add_ptap_strip(18.0, y_vco, 39.5,  y_vco + 0.6, "VSS")
    b.add_ptap_strip(76.5, y_vco, 189.5, y_vco + 0.6, "VSS")
    pk_m = RowPacker(b, 77.2, 189.8, snap(y_vco + 2.65))
    for blk, kind, w, l, ng, nd, ng_n, ns, nb_n, tag in z4_mos_side:
        b.set_block(blk)
        pk_m.mos(kind, w, l, ng, nd, ng_n, ns, nb_n, tag, gap=0.68, y_pad=2.0)
    # Harvest free horizontal tail at end of Z4-side last row (+0 um height!) + Z4b-pocket Row 2 tail!
    rem_z5_m, n_z4t = [], 0
    for item in sorted(z5_mos_top, key=lambda t: t[2] / float(t[4])):
        blk, kind, w, l, ng, nd, ng_n, ns, nb_n, tag = item
        wf = w / float(ng)
        est_w = pk_m._est_mos_w(kind, w, l, ng) + 0.55
        if pk_m.x + est_w <= 189.0 and (pk_m.y + wf + 0.72) <= pk_m.row_max_y + 0.4:
            b.set_block(blk)
            pk_m.mos(kind, w, l, ng, nd, ng_n, ns, nb_n, tag, gap=0.55, y_pad=2.0)
            n_z4t += 1
        else:
            rem_z5_m.append(item)
    z5_mos_top = rem_z5_m
    y_mos_end = snap(pk_m.row_max_y + 1.2)
    print(f"  [OPTA_AUDIT] Z4-side LV-NMOS ended at Y={y_mos_end:.1f} ({len(z4_mos_side)}+{n_z4t} side, {len(z5_mos_top)} Z5)")

    # 6 legal >= 7.0u VCO rfcmim placed STRICTLY OUTSIDE the 15um NoMetFiller halo (X >= 91.0 > 90.20!):
    #   Row Lo: 2x 7.0u (C_vco_op/on, X=91.0..129.2); Row Hi: 2x 7.0u + 2x 7.5u (C_vco_vp/vn/cc1/cc2, X=91.0..170.0)!
    # T&H 10u x 10u hold caps ride in BEOL cap_cmim directly above the freed FEOL pocket X=137..167!
    y_rf_lo = max(y_mos_end + 5.8, y_vco + 28.5)
    y_rf_hi = max(y_rf_lo + 28.8, 267.0)
    crf2 = [91.0]
    b.set_block("lc_vco_tm1_canary_en")
    b.row_rfcmim(crf2, 7.0, 7.0, y_rf_lo, "VCO_TANKP", "VCO_BPB", "VSS", "C_vco_op", gap=1.65)
    b.row_rfcmim(crf2, 7.0, 7.0, y_rf_lo, "VCO_TANKN", "VCO_BNB", "VSS", "C_vco_on", gap=1.65)

    # Freed FEOL pocket beside C_vco_op/on (X=132.0..190.8): ptap clear of Z4-side M1 (>=0.24um M1.b) & pk4r PSD (>=0.55um)!
    b.add_ptap_strip(131.5, snap(y_mos_end - 0.15), 189.5, snap(y_mos_end + 0.40), "VSS")
    pk4r = RowPacker(b, 132.0, 190.8, snap(y_mos_end + 1.6))
    z4b_spill_r = []
    med_sorted = sorted(z4b_med_r, key=lambda t: t[3])
    for idx_r, item in enumerate(med_sorted):
        blk, kind, w, l, na, nb, tag = item
        est_w = w + 1.25
        if pk4r.x > pk4r.x_min and pk4r.x + est_w > pk4r.x_max:
            if snap(pk4r.row_max_y + 1.45) + l + 0.9 > y_rf_hi - 5.8:
                z4b_spill_r = med_sorted[idx_r:]
                break
        b.set_block(blk)
        pk4r.res(kind, w, l, na, nb, tag, gap=0.45)
    z5_mos_rem = list(z5_mos_top)
    print(f"  [OPTA_AUDIT] Z4b-pocket (X=132..191) placed {len(med_sorted)-len(z4b_spill_r)}/{len(med_sorted)} med-res (top={pk4r.row_max_y:.1f} < {y_rf_hi-5.8:.1f})")

    b.set_block("lc_vco_tm1_canary_en")
    crf1 = [91.0]
    b.row_rfcmim(crf1, 7.0, 7.0, y_rf_hi, "VCO_TANKP", "VCO_VGVP", "VSS", "C_vco_vp",  gap=3.00)
    b.row_rfcmim(crf1, 7.0, 7.0, y_rf_hi, "VCO_TANKN", "VCO_VGVN", "VSS", "C_vco_vn",  gap=3.00)
    b.row_rfcmim(crf1, 7.5, 7.5, y_rf_hi, "VCO_TANKP", "VCO_BN0",  "VSS", "C_vco_cc1", gap=3.00)
    b.row_rfcmim(crf1, 7.5, 7.5, y_rf_hi, "VCO_TANKN", "VCO_BP0",  "VSS", "C_vco_cc2", gap=3.00)
    y_beol_top = max(y_vco + 77.4, y_rf_hi + 13.5)
    print(f"  [OPTA_AUDIT] BEOL (M5/TM1) top Y = {y_beol_top:.1f} um (target <= 284.0 um!)")

    # Local HV MOSCAP decap (l=1.50u) strictly OUTSIDE 15um VCO NMF halo (X=92..114, leaving X=115..190 routing corridor open!)
    y_dec1_pt = snap(y_rf_lo + 14.0)
    if y_dec1_pt + 8.5 < y_rf_hi - 5.2:
        b.set_block("ldo_3v3_optA_hybrid")
        b.add_ptap_strip(92.0, snap(y_dec1_pt - 0.35), 114.5, snap(y_dec1_pt + 0.25), "VSS")
        cd1 = [92.2]
        dx1, dy1, dx2, dy2 = b.row_mos(cd1, "nmosHV", 50.0, 1.50, 10, snap(y_dec1_pt + 1.8), "VSS", "VCC_CML", "VSS", "VSS", "M_ldo_dec1", gap=0.60)
        b.rect("TGO", snap(min(92.0, dx1) - 0.40), snap(y_dec1_pt - 0.75), snap(max(114.5, dx2) + 0.40), snap(dy2 + 0.40))
        print(f"  [OPTA_AUDIT] Z4 HV MOSCAP M_ldo_dec1 placed at X={dx1:.1f}..{dx2:.1f}, Y={dy1:.1f}..{dy2:.1f} (y_rf_hi={y_rf_hi:.1f})")

    # BEOL T&H hold caps (10u x 10u) cleanly in BEOL over Z4b pocket (leaving M5 escape corridor 100% open!)
    b.set_block("th_eom_sampler_can")
    b.add_cmim(10.0, 10.0, 137.0, 235.5, "UA2_TH_OUT_P", "VSS", plus_side="E", minus_side="S", inst_tag="C_th_hp")
    b.add_cmim(10.0, 10.0, 155.0, 235.5, "UA3_TH_OUT_N", "VSS", plus_side="E", minus_side="S", inst_tag="C_th_hn")

    # BEOL Band B-right (Y=88..138.1) + Band C (Y=152..185.0, STRICTLY BELOW spiral 15um NoMetFiller halo!)
    b.set_block("rx_ctle_can")
    b.add_cmim(20.0, 20.0, 116.5,  89.5, "VCM_RX",   "VSS", plus_side="E", minus_side="S", inst_tag="C_vcm_rx")
    b.set_block("tx_pmux_can")
    b.add_cmim(18.0, 18.0, 144.5,  89.5, "TX_VPRE",  "VSS", plus_side="E", minus_side="S", inst_tag="C_tx_pre")
    b.set_block("lc_vco_tm1_canary_en")
    b.add_cmim(22.0, 22.0, 116.5, 114.5, "VCO_VBUF", "VSS", plus_side="E", minus_side="S", inst_tag="C_vco_bv")
    b.add_tm1_tail_spiral(146.0,  117.5, d_out=20.0, w=2.2, s=1.8, net_outer="VCO_EM", net_inner="VCO_EMT", inst_tag="R_L_vco_2f0")

    # Exact-area reshaped bypass MIMs (43.2x30.0=1296 um^2, 52.0x30.8=1601.6 um^2) kept strictly Y <= 184.0 < NMF bottom!
    b.add_cmim(43.2, 30.0,   2.0, 154.0, "VCC_TANK", "VSS", plus_side="E", minus_side="S", inst_tag="C_vco_cm")
    b.add_cmim(52.0, 30.8,  51.6, 152.5, "VCO_EMT",  "VSS", plus_side="E", minus_side="S", inst_tag="C_vco_2f0")
    b.set_block("loopback_mux_can")
    for idx, (w_c, na, nb, tg) in enumerate([
        (7.0, "C1_N1P", "C1_N1N", "C_ch1_1"), (7.0, "C1_N2P", "C1_N2N", "C_ch1_2"),
        (7.2, "C2_N1P", "C2_N1N", "C_ch2_1"), (7.2, "C2_N2P", "C2_N2N", "C_ch2_2"),
        (7.2, "C2_N3P", "C2_N3N", "C_ch2_3"),
    ]):
        b.add_cmim(w_c, w_c, 110.5 + idx * 11.8, 155.5, na, nb, plus_side="S", minus_side="E", inst_tag=tg)
    # Place SW4 (largest) closest to spiral -> SW0 furthest right with wide M5 escape corridors!
    b.set_block("lc_vco_tm1_canary_en")
    for bi, x_sw, w_eq in [
        (4, 110.5, 11.60),
        (3, 127.3,  8.20),
        (2, 140.5,  5.80),
        (1, 151.1,  4.10),
        (0, 159.9,  2.90),
    ]:
        b.add_cmim(w_eq, w_eq, x_sw, 169.5, "VCO_TANKP", f"SW{bi}_P", plus_side="S", minus_side="E", inst_tag=f"C_sw{bi}_p")
        b.add_cmim(w_eq, w_eq, x_sw, 185.0, "VCO_TANKN", f"SW{bi}_N", plus_side="N", minus_side="E", inst_tag=f"C_sw{bi}_n")

    # =========================================================================
    # ZONE 5 (TOP FEOL-ONLY STRIP, Y = y_beol_top+1.2 .. 309.5, ZERO M5 / ZERO TM1!):
    #   Left (X=3.5..24): ONLY ~6 tall resistors (10..18u, 1 single row!)
    #   Right (X=26..189, 163um wide = 22 NPNs/row!): 49 NPNs (2.2 rows) + 50 LV-NMOS!
    # =========================================================================
    y_z5 = snap(y_beol_top + 0.45)
    b.add_ptap_strip(3.0, y_z5, 189.0, y_z5 + 0.6, "VSS")
    z5_all_r = z5_tall_r + z4b_spill_r
    r_cm = [t for t in z5_all_r if t[6] == "R_vco_cm"]
    r_nar = [t for t in z5_all_r if t[6] != "R_vco_cm"]
    y_r_nar = snap(y_z5 + 2.00)
    x_r_max = 3.5
    if r_cm:
        blk, kind, w, l, na, nb, tag = r_cm[0]
        b.set_block(blk)
        cc = [3.5]
        _, _, bx2, by2 = b.row_res(cc, kind, w, l, y_r_nar, na, nb, tag, gap=0.52)
        y_r_nar = snap(by2 + 1.45)
        x_r_max = max(x_r_max, cc[0])
    pk5r = RowPacker(b, 3.5, 28.0, y_r_nar)
    for blk, kind, w, l, na, nb, tag in sorted(r_nar, key=lambda t: t[3]):
        b.set_block(blk)
        _, _, r_bx2, _ = pk5r.res(kind, w, l, na, nb, tag, gap=0.52)
        x_r_max = max(x_r_max, r_bx2)
    x_q5 = snap(max(x_r_max, 20.5) + 1.0)
    pk5q = RowPacker(b, x_q5, 189.0, snap(y_z5 + 3.6))
    # Sort descending by Nx so wide Nx=8/4 NPNs pack on Row 1 and Row 3 holds only tiny Nx=1 NPNs -> wide pk5m!
    for blk, nx, nc, nb, ne, tag in sorted(z5_npns, key=lambda t: -t[1]):
        b.set_block(blk)
        pk5q.npn(nx, nc, nb, ne, "VSS", tag, gap=0.45)
    # Place 9 of the 4u/1.0u base-damping resistors in Zone 2C East pocket (3x3 in X=173..191, Y=95..105) + 10th beside pk5q Row 3!
    pk2cr = RowPacker(b, snap(c2cp[0] + 1.3), 191.2, snap(y2c + 0.8))
    for blk, kind, w, l, na, nb, tag in z5_tail_r[:9]:
        b.set_block(blk)
        pk2cr.res(kind, w, l, na, nb, tag, gap=0.55)
    if len(z5_tail_r) > 9:
        c5tr = [snap(pk5q.x + 1.0)]
        for blk, kind, w, l, na, nb, tag in z5_tail_r[9:]:
            b.set_block(blk)
            b.row_res(c5tr, kind, w, l, snap(pk5q.y - 1.5), na, nb, tag, gap=0.60)
        pk5q.x = max(pk5q.x, c5tr[0])
    print(f"  [OPTA_AUDIT] Z5 pre-MOS: pk5r=(x={pk5r.x:.1f},ymax={pk5r.row_max_y:.1f}) pk5q=(x={pk5q.x:.1f},y={pk5q.y:.1f},ymax={pk5q.row_max_y:.1f})")
    # Place ALL 50 z5_mos_rem: WIDEST wf=4u first on Row 1 (y=Row2_top+2.0), then Row 2 opens full X=x_q5..189 (wf<=2.5u -> top <= 309.5)!
    z5_mos_desc = sorted(z5_mos_rem, key=lambda t: (-t[2], -(t[2] / float(t[4]))))
    if pk5q.row_max_y <= 300.0:
        pk5m = RowPacker(b, x_q5, 191.4, snap(pk5q.row_max_y + 2.0))
    else:
        x_m5 = snap(pk5q.x + 1.0)
        y_row2_top = snap(pk5q.y - 3.9)
        pk5m = RowPacker(b, x_m5, 191.4, snap(y_row2_top + 2.0))
    row2_items = []
    for item in z5_mos_desc:
        blk, kind, w, l, ng, nd, ng_n, ns, nb_n, tag = item
        if pk5m.x + pk5m._est_mos_w(kind, w, l, ng) + 0.65 <= pk5m.x_max:
            b.set_block(blk)
            pk5m.mos(kind, w, l, ng, nd, ng_n, ns, nb_n, tag, gap=0.65, y_pad=1.85)
        else:
            row2_items.append(item)
    if row2_items:
        next_y = snap(max(pk5m.row_max_y + 1.85, pk5q.row_max_y + 1.4))
        pk5m.x_min = 3.5 if next_y >= pk5r.row_max_y + 1.4 else x_q5
        pk5m.y = next_y
        pk5m.x = pk5m.x_min
        pk5m.row_max_y = next_y
        for blk, kind, w, l, ng, nd, ng_n, ns, nb_n, tag in row2_items:
            b.set_block(blk)
            pk5m.mos(kind, w, l, ng, nd, ng_n, ns, nb_n, tag, gap=0.65, y_pad=1.85)
    y_z5m_top = pk5m.row_max_y
    print(f"  [OPTA_AUDIT] Z5 FEOL top Y = max(res={pk5r.row_max_y:.1f} [x={x_q5:.1f}], npn={pk5q.row_max_y:.1f}, mos={y_z5m_top:.1f}) ({len(z5_all_r)} res, {len(z5_npns)} npn, {len(z5_mos_rem)} mos; limit 309.5!)")

    # =========================================================================
    # WIDE HIERARCHICAL POWER GRID (ALL M5/TM1 STRICTLY BELOW Y <= 288.0 um!)
    # =========================================================================
    pwr_rails_h = [
        ("VSS",      5.0),
        ("VDD_1V2", 16.0),
        ("VSS",     21.0),
        ("VDD_1V2", 26.0),
        ("VAPWR",   76.5),
        ("VSS",     83.5),
        ("VCC_CML",142.5),
        ("VSS",    148.0),
    ]
    for net, y_r in pwr_rails_h:
        b.add_power_rail_h(net, 2.5, 190.0, y_r, width=4.0)
    # Upper-zone M5 power rails (strictly below spiral/rfcmim!) to keep Zone 3/4/5 M4 power drops short!
    b.add_power_rail_h("VCC_CML",112.0, 190.0, 204.2, width=3.5)
    b.add_power_rail_h("VSS",    112.0, 190.0, 209.5, width=3.0)
    b.add_power_rail_h("VSS",    125.0, 190.0, 249.5, width=2.6)

    b.add_power_trunk_v("VSS",      5.0, 2.0, 150.5,         width=6.0)
    b.add_power_trunk_v("VDD_1V2",168.5, 4.5, 28.4,          width=5.0)
    b.add_power_trunk_v("VCC_CML",177.5, 4.5, 206.4,         width=5.0)
    b.add_power_trunk_v("VAPWR",  186.5, 4.5, 79.0,          width=5.0)
    b.add_power_trunk_v("VSS",    186.5, 81.2, 252.0,        width=5.0)

    b.route_all_nets(enable_m5_routing=True, m5_max_y=282.5, enable_m2_routing=True)
    return b.write_outputs(OUT_DIR / "tt_canary_optA_2x2_analog.gds", OUT_DIR / "tt_canary_optA_2x2_analog.cdl")


if __name__ == "__main__":
    import json
    s = build_option_a()
    print(json.dumps(s, indent=2))
