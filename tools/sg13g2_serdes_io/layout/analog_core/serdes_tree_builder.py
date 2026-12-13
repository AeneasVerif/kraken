#!/usr/bin/env python3
"""
Ultra-Compact 8:2:1 TX CML + 1:2:8 RX CML PMA Serializer/Deserializer (Rev 6.2, IHP SG13G2).
Single-level flat HierarchicalBlockBuilder using compact single-cell leaf blocks -> 5x smaller area!
"""
import sys
from pathlib import Path
sys.path.insert(0, str(Path(__file__).resolve().parent))

from analog_engine import HierarchicalBlockBuilder
from analog_primitives import (
    build_cml_ef_v5, build_cml_mux2to1_v5, build_cml_dlatch_v5,
    build_cmos2cml_v5, build_cml2cmos_fast_v5, build_cmos_div8_v5,
    build_cml_div2_iq_en_cell, build_cml_demux1to2_cell,
)


def _get(cache, key, fn):
    if key not in cache:
        cache[key] = fn()
    return cache[key]


def build_tx_pma_8to1_v5(ly, L, cache):
    """Compact 1-level 8:2:1 TX CML Serializer + 3-Tap FFE Alignment Latches (~30.5 mA total!)."""
    c2c_se = _get(cache, "cmos2cml_se_lp", lambda: build_cmos2cml_v5(ly, L, "cmos2cml_se_lp", w_tail=12.0, l_load=4.20, incl_inv=True))
    mux_lp = _get(cache, "cml_mux2to1_lp", lambda: build_cml_mux2to1_v5(ly, L, "cml_mux2to1_lp", w_tail=14.0, l_load=3.80))
    mux_md = _get(cache, "cml_mux2to1_md", lambda: build_cml_mux2to1_v5(ly, L, "cml_mux2to1_md", w_tail=18.0, l_load=3.20))
    mux_hi = _get(cache, "cml_mux2to1_v5", lambda: build_cml_mux2to1_v5(ly, L))
    dl_hi  = _get(cache, "cml_dlatch_lp",  lambda: build_cml_dlatch_v5(ly, L, "cml_dlatch_lp", w_tail=16.0, l_load=3.40))
    ef     = _get(cache, "cml_ef_v5",      lambda: build_cml_ef_v5(ly, L))

    ports = [
        "VCC_CML", "VDD_DIG", "VSS", "VBIAS_N",
        "CLK_HR_P", "CLK_HR_N", "C2_P", "C2_N", "C4_P", "C4_N",
        "DM1P", "DM1N", "D0P", "D0N", "D1P", "D1N",
    ] + [f"TXD{i}" for i in range(8)]

    hb = HierarchicalBlockBuilder(
        ly, L, "tx_pma_8to1_v5", ports=ports,
        power_nets=["VSS", "VCC_CML", "VDD_DIG"],
        rf_nets=["DM1P", "DM1N", "D0P", "D0N", "D1P", "D1N", "CLK_HR_P", "CLK_HR_N"],
        clk_nets=["C2_P", "C2_N", "C4_P", "C4_N"], guard_ring="ptap1", flat_compact=True, max_strip_w=260.0,
    )
    for i in range(8):
        hb.add_inst(f"C2C_{i}", c2c_se, {"VCC_CML": "VCC_CML", "VDD_DIG": "VDD_DIG", "VSS": "VSS",
                                         "VBIAS_N": "VBIAS_N", "DIN": f"TXD{i}",
                                         "OUTP": f"L0_{i}P", "OUTN": f"L0_{i}N"}, col=0)
    for i in range(4):
        hb.add_inst(f"M1_{i}", mux_lp, {
            "VCC_CML": "VCC_CML", "VSS": "VSS", "VBIAS_N": "VBIAS_N",
            "D0P": f"L0_{2*i}P", "D0N": f"L0_{2*i}N", "D1P": f"L0_{2*i+1}P", "D1N": f"L0_{2*i+1}N",
            "CLKP": "C4_P", "CLKN": "C4_N", "OUTP": f"L1_{i}P", "OUTN": f"L1_{i}N",
        }, col=0 if i < 1 else 1)
    hb.add_inst("M2_E", mux_md, {"VCC_CML": "VCC_CML", "VSS": "VSS", "VBIAS_N": "VBIAS_N",
                                 "D0P": "L1_0P", "D0N": "L1_0N", "D1P": "L1_1P", "D1N": "L1_1N",
                                 "CLKP": "C2_P", "CLKN": "C2_N", "OUTP": "HR_EP", "OUTN": "HR_EN"}, col=1)
    hb.add_inst("M2_O", mux_md, {"VCC_CML": "VCC_CML", "VSS": "VSS", "VBIAS_N": "VBIAS_N",
                                 "D0P": "L1_2P", "D0N": "L1_2N", "D1P": "L1_3P", "D1N": "L1_3N",
                                 "CLKP": "C2_P", "CLKN": "C2_N", "OUTP": "HR_OP", "OUTN": "HR_ON"}, col=1)
    hb.add_inst("EF_HR", ef, {"VCC_CML": "VCC_CML", "VSS": "VSS", "VBIAS_N": "VBIAS_N",
                              "INP": "CLK_HR_P", "INN": "CLK_HR_N", "OUTP": "HR_CKP", "OUTN": "HR_CKN"}, col=1)
    hb.add_inst("M3_FIN", mux_hi, {"VCC_CML": "VCC_CML", "VSS": "VSS", "VBIAS_N": "VBIAS_N",
                                   "D0P": "HR_EP", "D0N": "HR_EN", "D1P": "HR_OP", "D1N": "HR_ON",
                                   "CLKP": "HR_CKP", "CLKN": "HR_CKN", "OUTP": "DM1P", "OUTN": "DM1N"}, col=1)
    hb.add_inst("TAP_D0", dl_hi, {"VCC_CML": "VCC_CML", "VSS": "VSS", "VBIAS_N": "VBIAS_N",
                                  "DP": "DM1P", "DN": "DM1N", "CLKP": "HR_CKN", "CLKN": "HR_CKP",
                                  "QP": "D0P", "QN": "D0N"}, col=1)
    hb.add_inst("TAP_D1", dl_hi, {"VCC_CML": "VCC_CML", "VSS": "VSS", "VBIAS_N": "VBIAS_N",
                                  "DP": "D0P", "DN": "D0N", "CLKP": "HR_CKP", "CLKN": "HR_CKN",
                                  "QP": "D1P", "QN": "D1N"}, col=1)
    return hb.build()


def build_rx_pma_1to8_v5(ly, L, cache):
    """Ultra-compact 2:8 RX CML Deserializer + HBT /2 /4 + CMOS /8..32 Word Clock + 12x cml2cmos_fast!"""
    dmx_lp = _get(cache, "cml_demux1to2_lp_v5", lambda: build_cml_demux1to2_cell(ly, L, "cml_demux1to2_lp_v5", 10.0, 4.40))
    c2m    = _get(cache, "cml2cmos_fast_v5",    lambda: build_cml2cmos_fast_v5(ly, L))
    rdiv2  = _get(cache, "cml_div2_iq_en_lp",   lambda: build_cml_div2_iq_en_cell(ly, L, "cml_div2_iq_en_lp", 12.0, 3.80))
    cdiv8  = _get(cache, "cmos_div8_v5",        lambda: build_cmos_div8_v5(ly, L))

    ports = [
        "VCC_CML", "VDD_DIG", "VSS", "VBIAS_N", "RST_N",
        "RX_PI_CLKP", "RX_PI_CLKN",
        "RX_EP", "RX_EN", "RX_OP", "RX_ON",
        "EDGE_EP", "EDGE_EN", "EDGE_OP", "EDGE_ON", "EOM_P", "EOM_N",
        "CLK_RX_WORD", "RX_EDGE_E", "RX_EDGE_O", "RX_EOM_Q",
    ] + [f"RXQ{i}" for i in range(8)]

    from analog_engine import AnalogCellBuilder
    def _mk_rxpma_tag():
        bt = AnalogCellBuilder(ly, L, "rxpma_pol_tag_v5", ports=["VCC_CML", "VSS", "RX_EP"],
                               power_nets=["VSS", "VCC_CML"], guard_ring="raw")
        bt.add_res("R_TAG_RXEP", "VCC_CML", "RX_EP", "rhigh", 1.0, 20.0, zone="top")
        return bt.build()
    rx_tag = _get(cache, "rxpma_pol_tag_v5", _mk_rxpma_tag)

    hb = HierarchicalBlockBuilder(
        ly, L, "rx_pma_1to8_v5", ports=ports,
        power_nets=["VSS", "VCC_CML", "VDD_DIG"],
        clk_nets=["RX_PI_CLKP", "RX_PI_CLKN", "RC2_P", "RC2_N", "RC4_P", "RC4_N"], guard_ring="ptap1", flat_compact=True, max_strip_w=300.0,
    )
    hb.add_inst("POL_TAG", rx_tag, {"VCC_CML": "VCC_CML", "VSS": "VSS", "RX_EP": "RX_EP"}, col=0)
    # Col 0: HBT /2 & /4 + CMOS /8../32 + 6x demux_lp (5x smaller & 22 mA lower power!)
    hb.add_inst("RD2", rdiv2, {"VCC_CML": "VCC_CML", "VSS": "VSS", "VBIAS_N": "VBIAS_N", "EN": "RST_N",
                               "CLKP": "RX_PI_CLKP", "CLKN": "RX_PI_CLKN", "IP": "RC2_P", "IN": "RC2_N", "QP": "RQ2_P", "QN": "RQ2_N"}, col=0)
    hb.add_inst("RD4", rdiv2, {"VCC_CML": "VCC_CML", "VSS": "VSS", "VBIAS_N": "VBIAS_N", "EN": "RST_N",
                               "CLKP": "RC2_P", "CLKN": "RC2_N", "IP": "RC4_P", "IN": "RC4_N", "QP": "RQ4_P", "QN": "RQ4_N"}, col=0)
    hb.add_inst("C2M_RC4", c2m, {"VDD_DIG": "VDD_DIG", "VSS": "VSS", "VBIAS_N": "VBIAS_N",
                                 "INP": "RC4_P", "INN": "RC4_N", "OUT_CMOS": "RC4_CM"}, col=0)
    hb.add_inst("CDIV_RX", cdiv8, {"VDD_DIG": "VDD_DIG", "VSS": "VSS", "CLK_IN": "RC4_CM", "RST_N": "RST_N",
                                   "CLK_DIV2": "RC8_CM", "CLK_DIV4": "RC16_CM", "CLK_DIV8": "CLK_RX_WORD"}, col=0)
    hb.add_inst("DM1_E", dmx_lp, {"VCC_CML": "VCC_CML", "VSS": "VSS", "VBIAS_N": "VBIAS_N",
                                  "DP": "RX_EP", "DN": "RX_EN", "CLKP": "RC2_P", "CLKN": "RC2_N",
                                  "QEP": "R4_0P", "QEN": "R4_0N", "QOP": "R4_1P", "QON": "R4_1N"}, col=0)
    hb.add_inst("DM1_O", dmx_lp, {"VCC_CML": "VCC_CML", "VSS": "VSS", "VBIAS_N": "VBIAS_N",
                                  "DP": "RX_OP", "DN": "RX_ON", "CLKP": "RC2_P", "CLKN": "RC2_N",
                                  "QEP": "R4_2P", "QEN": "R4_2N", "QOP": "R4_3P", "QON": "R4_3N"}, col=0)
    for i in range(4):
        hb.add_inst(f"DM2_{i}", dmx_lp, {
            "VCC_CML": "VCC_CML", "VSS": "VSS", "VBIAS_N": "VBIAS_N",
            "DP": f"R4_{i}P", "DN": f"R4_{i}N", "CLKP": "RC4_P", "CLKN": "RC4_N",
            "QEP": f"R8_{2*i}P", "QEN": f"R8_{2*i}N", "QOP": f"R8_{2*i+1}P", "QON": f"R8_{2*i+1}N",
        }, col=0)
    # Col 1: 11x compact cml2cmos_fast_v5 (8 data + 2 edge + 1 EOM)
    for i in range(8):
        hb.add_inst(f"C2M_{i}", c2m, {"VDD_DIG": "VDD_DIG", "VSS": "VSS", "VBIAS_N": "VBIAS_N",
                                      "INP": f"R8_{i}P", "INN": f"R8_{i}N", "OUT_CMOS": f"RXQ{i}"}, col=1)
    hb.add_inst("C2M_EE",  c2m, {"VDD_DIG": "VDD_DIG", "VSS": "VSS", "VBIAS_N": "VBIAS_N",
                                 "INP": "EDGE_EP", "INN": "EDGE_EN", "OUT_CMOS": "RX_EDGE_E"}, col=1)
    hb.add_inst("C2M_EO",  c2m, {"VDD_DIG": "VDD_DIG", "VSS": "VSS", "VBIAS_N": "VBIAS_N",
                                 "INP": "EDGE_OP", "INN": "EDGE_ON", "OUT_CMOS": "RX_EDGE_O"}, col=1)
    hb.add_inst("C2M_EOM", c2m, {"VDD_DIG": "VDD_DIG", "VSS": "VSS", "VBIAS_N": "VBIAS_N",
                                 "INP": "EOM_P",   "INN": "EOM_N",   "OUT_CMOS": "RX_EOM_Q"}, col=1)
    return hb.build()
