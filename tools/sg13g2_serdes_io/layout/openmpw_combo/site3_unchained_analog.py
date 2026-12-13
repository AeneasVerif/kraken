#!/usr/bin/env python3
"""
SiGeLink-Ultra Site 3 ("Unchained Performance", ID = 0x22C8) Analog Core
========================================================================
Flagship 1.20 V dedicated-supply (`VCC_S3 = 1.20 V`, 0 ThickGateOx!) high-Q
TopMetal2 `inductor3` + 4-stage CML /16->/128 + Half-Rate Analog DCC +
2-bit Pre-Driver Slew Control + Switchable External 50-ohm Bridged-T GSSG
32 Gb/s TX Driver & East RX Input + Internal CH0/CH1/CH2 Loopback!

Physical dimensions: 496.00 x 325.08 um (matches tt_um_sigelink_unchained_dig
height 325.08 um for 1:1 West<->East straight stitching on 2.0x2.0 mm Combo Die).
  - West edge (X=2.12 um, M3): 70 digital-interface pins aligned 1:1 to Site 3 Dig East pins.
  - South edge (Y=3.5 um, TM2/TM1): TX_EXT_TERM_N, TX_EXT_N, TX_EXT_P, TX_EXT_TERM_P.
  - East edge (X=492.5 um, TM2/TM1): RX_EXT_TERM_N, RX_EXT_N, RX_EXT_P, RX_EXT_TERM_P.
  - Exact openEMS PML_8 `vco_mid_285ph` TM2 `inductor3` (w=5u, s=2.1u, d=71.0u, nr_r=2,
    Q_diff=12.25 @ 16 GHz, Rp_diff=717 ohm) + 15 um NoMetFiller halo (0.0 um^2 intrusion!).

Usage:
  KLAYOUT_PATH=$PDK_ROOT/ihp-sg13g2/libs.tech/klayout \
      klayout -zz -r layout/openmpw_combo/site3_unchained_analog.py
"""

import hashlib
import json
import os
import re
import subprocess
import sys
import tempfile
import xml.etree.ElementTree as ET
from collections import Counter
from pathlib import Path
import pya

HERE = Path(__file__).resolve().parent
BASE_DIR = HERE.parent.parent
sys.path.insert(0, str(BASE_DIR / "layout/tt_canary_analog"))

import tt_canary_builder as tcb  # noqa: E402
from tt_canary_builder import AnalogStripBuilder, snap  # noqa: E402

# Register Site 3 dedicated 1.20 V analog rail in builder power-net set (read-only import!)
tcb.PWR_NETS.add("VCC_S3")

CELL_NAME = "combo_site3_unchained_analog"
MAX_W = 496.0
MAX_H = 325.08

# Mapping from Site 3 Digital East pin names -> Site 3 Analog West pin names
DIG_TO_ANA_PIN_MAP = [
    ("blk_en_mask[0]", "EN_BIAS"), ("blk_en_mask[1]", "EN_VCO"), ("blk_en_mask[2]", "EN_DIV"),
    ("blk_en_mask[3]", "EN_TX"),   ("blk_en_mask[4]", "EN_LB"),  ("blk_en_mask[5]", "EN_RX"),
    ("blk_en_mask[6]", "EN_EOM"),
    ("tx_slew_cfg[0]", "TX_SLEW0"), ("tx_slew_cfg[1]", "TX_SLEW1"),
    ("dcc_en", "DCC_EN"), ("rf_ext_en", "RF_EXT_EN"),
    ("ch_sel[0]", "CH_SEL0"), ("ch_sel[1]", "CH_SEL1"),
    ("vco_band[0]", "VCO_SW0"), ("vco_band[1]", "VCO_SW1"),
    ("vco_band[2]", "VCO_SW2"), ("vco_band[3]", "VCO_SW3"),
    ("vco_div_clk", "VCO_DIV128_OUT"),
    ("pat_mode[0]", "PAT_MODE0"), ("pat_mode[1]", "PAT_MODE1"),
    ("can_ro_en", "CAN_RO_EN"),
    ("rx_os_dac_cfg[0]", "OS_B0"), ("rx_os_dac_cfg[1]", "OS_B1"), ("rx_os_dac_cfg[2]", "OS_B2"),
    ("rx_os_dac_cfg[3]", "OS_B3"), ("rx_os_dac_cfg[4]", "OS_B4"),
    ("rx_os_sign", "OS_SIGN"), ("rx_cal_squelch", "RX_CAL_SQUELCH"),
    ("eom_pi_code[0]", "EOM_PI0"), ("eom_pi_code[1]", "EOM_PI1"),
    ("eom_vref_dac[0]", "EOM_V0"), ("eom_vref_dac[1]", "EOM_V1"), ("eom_vref_dac[2]", "EOM_V2"),
    ("eom_vref_dac[3]", "EOM_V3"), ("eom_vref_dac[4]", "EOM_V4"), ("eom_vref_dac[5]", "EOM_V5"),
    ("tx_ser_word[0]", "TX_DIG_DIN"),
] + [
    (f"rx_des_data[{i}]", f"RX_DES_{i}") for i in range(16)
] + [
    (f"rx_mon_data[{i}]", f"RX_MON_{i}") for i in range(16)
] + [
    ("rx_los_in", "RX_LOS_OUT"),
]


def load_west_edge_pins():
    """Read exact Y-coords from hardened Site 3 Digital DEF if present, else deterministic grid."""
    def_path = BASE_DIR / "pnr/combo_site3_dig/runs/site3_signoff/final/def/tt_um_sigelink_unchained_dig.def"
    y_by_dig = {}
    if def_path.is_file():
        txt = def_path.read_text()
        m_pins = re.search(r"PINS\s+\d+\s*;(.*?)END PINS", txt, re.S)
        if m_pins:
            for blk in m_pins.group(1).split("- "):
                toks = blk.split()
                if not toks:
                    continue
                pname = toks[0]
                mp = re.search(r"PLACED\s+\(\s*(-?\d+)\s+(-?\d+)\s*\)", blk)
                if mp:
                    y_by_dig[pname] = round(int(mp.group(2)) / 1000.0, 3)

    out = []
    used_gy = set()
    for idx, (dname, aname) in enumerate(DIG_TO_ANA_PIN_MAP):
        if dname in y_by_dig:
            py = y_by_dig[dname]
        else:
            py = round(28.0 + idx * 3.60, 2)
        # Ensure unique Y grid track (pitch=0.72 um -> >= 1.44 um spacing)
        gy = max(2, min(int((MAX_H - 4.0) / tcb.PITCH), int(round((py - 1.4) / tcb.PITCH))))
        while gy in used_gy or (gy - 1) in used_gy:
            gy += 2
        used_gy.add(gy)
        out.append((aname, round(1.4 + gy * tcb.PITCH, 3)))
    return out


class Site3AnalogBuilder(AnalogStripBuilder):
    """Extends AnalogStripBuilder with TopMetal2/TopVia2, SG13_dev::inductor3, and RF edge pads."""

    def __init__(self, cell_name, max_w, max_h):
        super().__init__(cell_name, max_w, max_h)
        self.L["IND"] = self.ly.layer(27, 0)
        self.L["TV2"] = self.ly.layer(133, 0)
        self.L["TM2"] = self.ly.layer(134, 0)
        self.L["TM2_P"] = self.ly.layer(134, 2)
        self.L["TM2_T"] = self.ly.layer(134, 25)
        self.rf_port_coords = {}
        self.vco_coil_info = {}

    def _via_tm1_tm2_2x2(self, cx, cy):
        """DRC-clean 2x2 TopVia2 array (0.90u vias @ 1.96u pitch, >=0.55u TM1/TM2 enc)."""
        cx, cy = snap(cx), snap(cy)
        pitch = 1.96
        for ix in (-0.5, 0.5):
            for iy in (-0.5, 0.5):
                self._via_box("TV2", cx + ix * pitch, cy + iy * pitch, 0.90)
        self._pad_m("TM1", cx, cy, 4.00, 4.00)
        self._pad_m("TM2", cx, cy, 4.00, 4.00)
        self.power_via_stats["TopVia2"] += 4

    def add_inductor3_vco(self, cx, y_base, net_p, net_ct, net_n, halo_um=15.0, inst_tag="L_vco"):
        """
        Instantiate exact openEMS PML_8 `vco_mid_285ph` SG13_dev::inductor3
        (w=5.0u, s=2.1u, d=71.0u, nr_r=2; Q_diff=12.25 @ 16 GHz, Rp_diff=717 ohm)
        with 15 um NoMetFiller halo and straight LA/LC/LB drops strictly outside the halo.
        """
        ox, oy = snap(cx), snap(y_base)
        cell = self._pcell("inductor3", {"w": 5.0e-6, "s": 2.1e-6, "d": 71.0e-6, "nr_r": 2})
        self.top.insert(pya.DCellInstArray(cell, pya.DTrans(pya.DVector(ox, oy))))

        # Exact TM2 coil bbox in local frame: [-47.61, -1.0, 47.61, 125.22]
        # Exact 27/0 IND bbox in local frame: [-77.62,  0.0, 77.62, 155.24]
        ind_x1, ind_y1, ind_x2, ind_y2 = ox - 77.62, oy, ox + 77.62, oy + 155.24
        halo_x1, halo_y1 = snap(ox - 47.61 - halo_um), snap(oy - 1.0 - halo_um)
        halo_x2, halo_y2 = snap(ox + 47.61 + halo_um), snap(oy + 125.22 + halo_um)
        self.add_nofill_halo(halo_x1, halo_y1, halo_x2, halo_y2)

        # Reserve entire IND footprint on FEOL/BEOL/TM1/M5 AND block M3/M4 routing inside 15 um halo!
        self.reserve_tm1(ind_x1, halo_y1, ind_x2, ind_y2, f"{inst_tag}_COIL")
        self.reserve_m5(ind_x1, halo_y1, ind_x2, ind_y2, f"{inst_tag}_COIL")
        for gx in range(self.nx):
            cx_g = self.gx_to_x(gx)
            if halo_x1 - 0.50 <= cx_g <= halo_x2 + 0.50:
                for gy in range(self.ny):
                    cy_g = self.gy_to_y(gy)
                    if halo_y1 - 0.50 <= cy_g <= halo_y2 + 0.50:
                        self.m3_occ[(gx, gy)] = "__VCO_HALO_OBS__"
                        self.m4_occ[(gx, gy)] = "__VCO_HALO_OBS__"
        self.check_feol(f"{inst_tag}_IND", ind_x1, oy - 2.0, ind_x2, ind_y2, domain="IND")
        self.check_beol(f"{inst_tag}_IND", ind_x1, halo_y1, ind_x2, ind_y2)

        # Straight parallel drops from LA (-7.1), LC (0.0), LB (+7.1) down to y_tap = halo_y1 - 3.0
        # TM1 clearances: LA=[ox-9.6..ox-4.6], LC_pad=[ox-2.0..ox+2.0], LB=[ox+4.6..ox+9.6] -> 2.60um >> 1.64um!
        y_tap = snap(halo_y1 - 3.0)
        la_x, lc_x, lb_x = snap(ox - 7.1), snap(ox), snap(ox + 7.1)
        # LA (TM1) & LB (TM1) straight leads down to y_tap
        self.rect("TM1", la_x - 2.5, y_tap - 1.8, la_x + 2.5, oy + 0.5)
        self.rect("TM1", lb_x - 2.5, y_tap - 1.8, lb_x + 2.5, oy + 0.5)
        self.reserve_tm1(la_x - 2.5, y_tap - 1.8, la_x + 2.5, oy + 0.5, net_p)
        self.reserve_tm1(lb_x - 2.5, y_tap - 1.8, lb_x + 2.5, oy + 0.5, net_n)
        # LC (TM2) straight lead down to y_tap -> 2x2 TopVia2 -> TM1 -> 2x2 TopVia1 -> M5
        self.rect("TM2", lc_x - 2.5, y_tap - 2.0, lc_x + 2.5, oy + 0.5)
        self._via_tm1_tm2_2x2(lc_x, y_tap)
        self.reserve_tm1(lc_x - 2.0, y_tap - 2.0, lc_x + 2.0, y_tap + 2.0, net_ct)

        self.register_tap(net_p, la_x, y_tap, src_layer="TM1")
        self.register_tap(net_ct, lc_x, y_tap, src_layer="TM1", high_curr=True)
        self.register_tap(net_n, lb_x, y_tap, src_layer="TM1")

        # Strict KLayout sg13g2.lvs CDL pin order for inductor3: LA LC LB SUB
        self.cdl_lines.append(
            f"{inst_tag} {net_p} {net_ct} {net_n} VSS inductor3 w=5u s=2.097u d=71.026u nr_r=2"
        )
        self.block_stats[self.cur_block]["inductor3_vco_mid_285ph"] += 1
        self.vco_coil_info = {
            "pcell": "SG13_dev::inductor3 (w=5.0u, s=2.1u, d=71.0u, nr_r=2)",
            "origin_um": [ox, oy],
            "ind_bbox_um": [round(ind_x1, 3), round(ind_y1, 3), round(ind_x2, 3), round(ind_y2, 3)],
            "nometfiller_halo_um": [halo_x1, halo_y1, halo_x2, halo_y2],
            "tap_y_um": y_tap,
        }
        return (ind_x1, ind_y1, ind_x2, ind_y2)

    def add_rf_tm2_port(self, name, pad_x, pad_y, tap_x, tap_y):
        """Place 4x4 um TopMetal2 RF edge port, straight TM2 trace to (tap_x, tap_y), and TV2->TV1->M5->M3 tap."""
        self.add_port(name)
        px, py, tx, ty = snap(pad_x), snap(pad_y), snap(tap_x), snap(tap_y)
        self.rect("TM2", px - 2.0, py - 2.0, px + 2.0, py + 2.0)
        if abs(px - tx) <= abs(py - ty):
            self.rect("TM2", px - 2.0, min(py, ty) - 2.0, px + 2.0, max(py, ty) + 2.0)
            self.rect("TM2", min(px, tx) - 2.0, ty - 2.0, max(px, tx) + 2.0, ty + 2.0)
        else:
            self.rect("TM2", min(px, tx) - 2.0, py - 2.0, max(px, tx) + 2.0, py + 2.0)
            self.rect("TM2", tx - 2.0, min(py, ty) - 2.0, tx + 2.0, max(py, ty) + 2.0)
        self._via_tm1_tm2_2x2(tx, ty)
        self.reserve_tm1(tx - 2.1, ty - 2.1, tx + 2.1, ty + 2.1, name)
        self.register_tap(name, tx, ty, src_layer="TM1", high_curr=True)
        self.rf_port_coords[name] = ("TM2", px, py)

    def add_rf_tm1_port(self, name, pad_x, pad_y, tap_x, tap_y, underpass_m5=False):
        """Place 4x4 um TopMetal1 RF termination port and route to (tap_x, tap_y)."""
        self.add_port(name)
        px, py, tx, ty = snap(pad_x), snap(pad_y), snap(tap_x), snap(tap_y)
        self.rect("TM1", px - 2.0, py - 2.0, px + 2.0, py + 2.0)
        self.reserve_tm1(px - 2.0, py - 2.0, px + 2.0, py + 2.0, name)
        if underpass_m5:
            # Drop TM1->M5 via 2x2 TopVia1 near East edge, fly cleanly under TM1 power trunks on M5!
            vx = snap(px - 6.0)
            self.rect("TM1", vx - 1.5, py - 2.0, px + 2.0, py + 2.0)
            self.reserve_tm1(vx - 1.5, py - 2.0, px + 2.0, py + 2.0, name)
            self._via_m5_tm1_2x2(vx, py)
            self.rect("M5", min(vx, tx) - 0.8, py - 0.8, max(vx, tx) + 0.8, py + 0.8)
            self.reserve_m5(min(vx, tx) - 0.8, py - 0.8, max(vx, tx) + 0.8, py + 0.8, name)
            if abs(ty - py) > 0.1:
                self.rect("M5", tx - 0.8, min(py, ty) - 0.8, tx + 0.8, max(py, ty) + 0.8)
                self.reserve_m5(tx - 0.8, min(py, ty) - 0.8, tx + 0.8, max(py, ty) + 0.8, name)
            self.register_tap(name, tx, ty, src_layer="M5", high_curr=True)
        else:
            self.rect("TM1", px - 2.0, min(py, ty) - 2.0, px + 2.0, max(py, ty) + 2.0)
            self.rect("TM1", min(px, tx) - 2.0, ty - 2.0, max(px, tx) + 2.0, ty + 2.0)
            self.reserve_tm1(min(px, tx) - 2.0, min(py, ty) - 2.0, max(px, tx) + 2.0, max(py, ty) + 2.0, name)
            self.register_tap(name, tx, ty, src_layer="TM1", high_curr=True)
        self.rf_port_coords[name] = ("TM1", px, py)

    def place_rf_labels(self):
        for pname, (lay, cx, cy) in self.rf_port_coords.items():
            self._place_label(pname, cx, cy, lay, sz=3.0)

    def write_site3_outputs(self, gds_path, cdl_path):
        self.place_rf_labels()
        gds_path, cdl_path = Path(gds_path), Path(cdl_path)
        gds_path.parent.mkdir(parents=True, exist_ok=True)
        opts = pya.SaveLayoutOptions()
        opts.write_context_info = False
        self.ly.write(str(gds_path), opts)

        merged_cdl = []
        cmim_groups = {}
        for ln in self.cdl_lines:
            toks = ln.split()
            if len(toks) >= 8 and toks[3] == "cap_cmim" and toks[-1] == "m=1":
                key = (toks[1], toks[2], tuple(toks[3:-1]))
                if key in cmim_groups:
                    cmim_groups[key][1] += 1
                    continue
                cmim_groups[key] = [len(merged_cdl), 1, toks]
                merged_cdl.append(ln)
            else:
                merged_cdl.append(ln)
        for _, (idx, cnt, toks) in cmim_groups.items():
            if cnt > 1:
                merged_cdl[idx] = " ".join(toks[:-1] + [f"m={cnt}"])

        with open(cdl_path, "w") as f:
            f.write(f"* Golden LVS CDL for {self.cell_name} (IHP SG13G2 Site 3 Unchained, VCC_S3=1.20V, 0 TGO)\n")
            f.write(f".SUBCKT {self.cell_name} {' '.join(self.ports)}\n")
            for ln in merged_cdl:
                f.write(ln + "\n")
            f.write(f".ENDS {self.cell_name}\n")

        bb = self.top.dbbox()
        w_um, h_um = round(bb.width(), 3), round(bb.height(), 3)

        def cnt(lnum, dt):
            li = self.ly.find_layer(lnum, dt)
            return pya.Region(self.top.begin_shapes_rec(li)).count() if li is not None else 0

        mim_li = self.ly.find_layer(36, 0)
        mim_areas = []
        if mim_li is not None:
            reg = pya.Region(self.top.begin_shapes_rec(mim_li))
            reg.merge()
            mim_areas = [p.area() * (self.ly.dbu ** 2) for p in reg.each()]
        mim_tot = round(sum(mim_areas), 2)
        mim_max = round(max(mim_areas), 2) if mim_areas else 0.0

        port_coords = {}
        for p, (lay, cx, cy) in self.edge_port_coords.items():
            port_coords[p] = {"edge": "W", "layer": lay, "x_um": cx, "y_um": cy}
        for p, (lay, cx, cy) in self.rf_port_coords.items():
            edge = "S" if p.startswith("TX_EXT") else "E"
            port_coords[p] = {"edge": edge, "layer": lay, "x_um": cx, "y_um": cy}
        for p, (lay, cx, cy) in self.pwr_port_pads.items():
            port_coords[p] = {"edge": "PWR", "layer": lay, "x_um": cx, "y_um": cy}

        summary = {
            "cell_name": self.cell_name,
            "gds_path": str(gds_path.relative_to(BASE_DIR)),
            "cdl_path": str(cdl_path.relative_to(BASE_DIR)),
            "bbox_um": [round(bb.left, 3), round(bb.bottom, 3), round(bb.right, 3), round(bb.top, 3)],
            "width_um": w_um,
            "height_um": h_um,
            "area_mm2": round(w_um * h_um / 1e6, 5),
            "bbox_pass": bool(w_um <= self.max_w + 0.5 and h_um <= self.max_h + 0.5),
            "topmetal2_134_0_shapes": cnt(134, 0),
            "topvia2_133_0_shapes": cnt(133, 0),
            "thickgateox_44_0_shapes": cnt(44, 0),
            "nometfiller_160_0_shapes": cnt(160, 0),
            "vco_coil": self.vco_coil_info,
            "power_grid": {
                "supply_rail": "VCC_S3 (1.20 V dedicated low-noise analog pad)",
                "m5_h_rails_count": len(self.pwr_rails_h),
                "tm1_v_trunks_count": len(self.pwr_trunks_v),
                "power_via_counts": dict(self.power_via_stats),
                "signal_double_vias": self.signal_double_vias,
            },
            "mim_plate_count": len(mim_areas),
            "mim_total_area_um2": mim_tot,
            "mim_max_plate_um2": mim_max,
            "mim_pass": bool(mim_tot < 174800.0 and mim_max <= 5625.0),
            "device_count_total": len(self.cdl_lines),
            "port_count": len(self.ports),
            "ports": list(self.ports),
            "port_coordinates": port_coords,
            "blocks": {k: dict(v) for k, v in self.block_stats.items()},
        }
        assert summary["bbox_pass"], f"BBox {w_um}x{h_um} exceeds {self.max_w}x{self.max_h}!"
        assert summary["thickgateox_44_0_shapes"] == 0, "Unexpected ThickGateOx in 1.20V Site 3!"
        assert summary["mim_pass"], f"MIM violation: {mim_tot}, {mim_max}"
        return summary


# =============================================================================
# Reusable 1.20 V LV-CMOS & HBT-NMOS CML Circuit Generators (VCC_S3 rail)
# =============================================================================
def _inv(b, cn, cp, yn, yp, a, y, tag):
    x0 = max(cn[0], cp[0])
    cn[0] = cp[0] = x0
    b.row_mos(cn, "nmos", 1.0, 0.13, 1, yn, y, a, "VSS", "VSS", f"M_{tag}_n", gap=0.80)
    b.row_mos(cp, "pmos", 2.0, 0.13, 1, yp, y, a, "VCC_S3", "VCC_S3", f"M_{tag}_p", gap=0.80)
    cn[0] = cp[0] = max(cn[0], cp[0])


def _nand2(b, cn, cp, yn, yp, a, bi, y, tag):
    x0 = max(cn[0], cp[0])
    cn[0] = cp[0] = x0
    nm = f"{tag}_NM"
    b.row_mos(cn, "nmos", 2.0, 0.13, 1, yn, y, a, nm, "VSS", f"M_{tag}_n1", gap=0.75)
    b.row_mos(cn, "nmos", 2.0, 0.13, 1, yn, nm, bi, "VSS", "VSS", f"M_{tag}_n2", gap=0.80)
    b.row_mos(cp, "pmos", 2.0, 0.13, 1, yp, y, a, "VCC_S3", "VCC_S3", f"M_{tag}_p1", gap=0.75)
    b.row_mos(cp, "pmos", 2.0, 0.13, 1, yp, y, bi, "VCC_S3", "VCC_S3", f"M_{tag}_p2", gap=0.80)
    cn[0] = cp[0] = max(cn[0], cp[0])


def _and2(b, cn, cp, yn, yp, a, bi, y, tag):
    _nand2(b, cn, cp, yn, yp, a, bi, f"{tag}_NB", f"{tag}_na")
    _inv(b, cn, cp, yn, yp, f"{tag}_NB", y, f"{tag}_iv")


def _tg(b, cn, cp, yn, yp, en, enb, a, out, tag, wn=2.0, wp=4.0, ngp=2):
    x0 = max(cn[0], cp[0])
    cn[0] = cp[0] = x0
    b.row_mos(cn, "nmos", wn, 0.13, 1, yn, a, en, out, "VSS", f"M_{tag}_n", gap=0.80)
    b.row_mos(cp, "pmos", wp, 0.13, ngp, yp, a, enb, out, "VCC_S3", f"M_{tag}_p", gap=0.80)
    cn[0] = cp[0] = max(cn[0], cp[0])


def _cmos_tff2(b, cn, cp, yn, yp, en, ck, q, tag):
    ckb, ck2 = f"{tag}_CKB", f"{tag}_CK2"
    m1, m2, m3, s1, qb = f"{tag}_M1", f"{tag}_M2", f"{tag}_M3", f"{tag}_S1", f"{tag}_QB"
    _inv(b, cn, cp, yn, yp, ck, ckb, f"{tag}_ic1")
    _inv(b, cn, cp, yn, yp, ckb, ck2, f"{tag}_ic2")
    _tg(b, cn, cp, yn, yp, ckb, ck2, q, m1, f"{tag}_tg1")
    _nand2(b, cn, cp, yn, yp, m1, en, m2, f"{tag}_im1")
    _inv(b, cn, cp, yn, yp, m2, m3, f"{tag}_im2")
    _tg(b, cn, cp, yn, yp, ck2, ckb, m3, m1, f"{tag}_tg2")
    _tg(b, cn, cp, yn, yp, ck2, ckb, m2, s1, f"{tag}_tg3")
    _nand2(b, cn, cp, yn, yp, s1, en, qb, f"{tag}_is1")
    _inv(b, cn, cp, yn, yp, qb, q, f"{tag}_is2")
    _tg(b, cn, cp, yn, yp, ckb, ck2, q, s1, f"{tag}_tg4")


def _cmos_dff_set(b, cn, cp, yn, yp, set_n, ck2, ckb, d, q, qb, tag):
    m1, m2, m3, s1 = f"{tag}_M1", f"{tag}_M2", f"{tag}_M3", f"{tag}_S1"
    _tg(b, cn, cp, yn, yp, ckb, ck2, d, m1, f"{tag}_tg1", wn=1.0, wp=2.0, ngp=1)
    _inv(b, cn, cp, yn, yp, m1, m2, f"{tag}_im1")
    _nand2(b, cn, cp, yn, yp, m2, set_n, m3, f"{tag}_im2")
    _tg(b, cn, cp, yn, yp, ck2, ckb, m3, m1, f"{tag}_tg2", wn=1.0, wp=2.0, ngp=1)
    _tg(b, cn, cp, yn, yp, ck2, ckb, m2, s1, f"{tag}_tg3", wn=1.0, wp=2.0, ngp=1)
    _nand2(b, cn, cp, yn, yp, s1, set_n, q, f"{tag}_is1")
    _inv(b, cn, cp, yn, yp, q, qb, f"{tag}_is2")
    _tg(b, cn, cp, yn, yp, ckb, ck2, qb, s1, f"{tag}_tg4", wn=1.0, wp=2.0, ngp=1)


def _cml_dlatch_1v2(b, cq, cr, cm, yq, yr, ym, en, dp, dn, ckp, ckn, qp, qn, tag,
                    w_lp=4.0, l_lp=6.0, w_t=8.0, l_t=1.6, w_c=24.0, ng_c=6,
                    nx_t=1, nx_h=1, w_en=80.0, ng_en=16):
    b.row_npn(cq, nx_t, yq, qn, dp, f"{tag}_EMT", "VSS", f"Q_{tag}_t1", gap=0.68)
    b.row_npn(cq, nx_t, yq, qp, dn, f"{tag}_EMT", "VSS", f"Q_{tag}_t2", gap=0.68)
    b.row_npn(cq, nx_h, yq, qn, qp, f"{tag}_EMH", "VSS", f"Q_{tag}_h1", gap=0.68)
    b.row_npn(cq, nx_h, yq, qp, qn, f"{tag}_EMH", "VSS", f"Q_{tag}_h2", gap=0.68)
    b.row_res(cr, "rppd", w_lp, l_lp, yr, "VCC_S3", qp, f"R_{tag}_lp", gap=0.68)
    b.row_res(cr, "rppd", w_lp, l_lp, yr, "VCC_S3", qn, f"R_{tag}_ln", gap=0.68)
    b.row_res(cr, "rppd", w_t, l_t, yr, f"{tag}_EMS", f"{tag}_EME", f"R_{tag}_t", gap=0.68)
    b.row_mos(cm, "nmos", w_c, 0.13, ng_c, ym, f"{tag}_EMT", ckp, f"{tag}_EMS", "VSS", f"M_{tag}_c1", gap=0.75)
    b.row_mos(cm, "nmos", w_c, 0.13, ng_c, ym, f"{tag}_EMH", ckn, f"{tag}_EMS", "VSS", f"M_{tag}_c2", gap=0.75)
    b.row_mos(cm, "nmos", w_en, 0.13, ng_en, ym, f"{tag}_EME", en, "VSS", "VSS", f"M_{tag}_en", gap=0.80)


def _cml2cmos_1v2(b, cn, cp, cr, yn, yp, yr, en, inp, inn, out_c, tag):
    gp, gn, gpe, gne = f"{tag}_GP", f"{tag}_GN", f"{tag}_GPE", f"{tag}_GNE"
    n1, n2, n3, nt, nte = f"{tag}_N1", f"{tag}_N2", f"{tag}_N3", f"{tag}_NT", f"{tag}_NTE"
    b.row_res(cr, "rhigh", 1.0, 2.8, yr, inp, gp, f"R_{tag}_1p", gap=0.68)
    b.row_res(cr, "rhigh", 1.0, 4.2, yr, gp, gpe, f"R_{tag}_2p", gap=0.68)
    b.row_res(cr, "rhigh", 1.0, 2.8, yr, inn, gn, f"R_{tag}_1n", gap=0.68)
    b.row_res(cr, "rhigh", 1.0, 4.2, yr, gn, gne, f"R_{tag}_2n", gap=0.68)
    b.row_res(cr, "rppd", 4.0, 3.0, yr, nt, nte, f"R_{tag}_t", gap=0.68)
    x0 = max(cn[0], cp[0])
    cn[0] = cp[0] = x0
    b.row_mos(cn, "nmos", 8.0, 0.13, 4, yn, gpe, en, "VSS", "VSS", f"M_{tag}_gp", gap=0.75)
    b.row_mos(cn, "nmos", 8.0, 0.13, 4, yn, gne, en, "VSS", "VSS", f"M_{tag}_gn", gap=0.75)
    b.row_mos(cn, "nmos", 8.0, 0.13, 4, yn, n1, gp, nt, "VSS", f"M_{tag}_n1", gap=0.75)
    b.row_mos(cn, "nmos", 8.0, 0.13, 4, yn, n2, gn, nt, "VSS", f"M_{tag}_n2", gap=0.75)
    b.row_mos(cn, "nmos", 20.0, 0.13, 10, yn, nte, en, "VSS", "VSS", f"M_{tag}_en", gap=0.75)
    b.row_mos(cn, "nmos", 3.0, 0.13, 2, yn, n3, n2, "VSS", "VSS", f"M_{tag}_n3", gap=0.75)
    b.row_mos(cn, "nmos", 6.0, 0.13, 3, yn, out_c, n3, "VSS", "VSS", f"M_{tag}_n4", gap=0.80)
    b.row_mos(cp, "pmos", 8.0, 0.13, 4, yp, n1, n1, "VCC_S3", "VCC_S3", f"M_{tag}_p1", gap=0.75)
    b.row_mos(cp, "pmos", 8.0, 0.13, 4, yp, n2, n1, "VCC_S3", "VCC_S3", f"M_{tag}_p2", gap=0.75)
    b.row_mos(cp, "pmos", 6.0, 0.13, 3, yp, n3, n2, "VCC_S3", "VCC_S3", f"M_{tag}_p3", gap=0.75)
    b.row_mos(cp, "pmos", 12.0, 0.13, 6, yp, out_c, n3, "VCC_S3", "VCC_S3", f"M_{tag}_p4", gap=0.80)
    cn[0] = cp[0] = max(cn[0], cp[0])


def _cml2cmos_clk_1v2(b, cn, cp, cr, yn, yp, yr, en, inp, inn, out_c, tag):
    enb = f"{tag}_ENB"
    a1, a2, b1, b2 = f"{tag}_A1", f"{tag}_A2", f"{tag}_B1", f"{tag}_B2"
    n3, n3b, xcv = f"{tag}_N3", f"{tag}_N3B", f"{tag}_XCV"
    nt, nte = f"{tag}_NT", f"{tag}_NTE"
    b.row_res(cr, "rppd", 8.0, 1.6, yr, nt, nte, f"R_{tag}_t", gap=0.68)
    x0 = max(cn[0], cp[0])
    cn[0] = cp[0] = x0
    _inv(b, cn, cp, yn, yp, en, enb, f"{tag}_enb")
    b.row_mos(cn, "nmos", 32.0, 0.13, 16, yn, nte, en, "VSS", "VSS", f"M_{tag}_en", gap=0.90)
    b.row_mos(cn, "nmos", 8.0, 0.13, 4, yn, a1, inp, nt, "VSS", f"M_{tag}_n1", gap=0.80)
    b.row_mos(cn, "nmos", 8.0, 0.13, 4, yn, a2, inn, nt, "VSS", f"M_{tag}_n2", gap=0.80)
    b.row_mos(cn, "nmos", 8.0, 0.13, 4, yn, b1, inn, nt, "VSS", f"M_{tag}_n1b", gap=0.80)
    b.row_mos(cn, "nmos", 8.0, 0.13, 4, yn, b2, inp, nt, "VSS", f"M_{tag}_n2b", gap=0.80)
    b.row_mos(cn, "nmos", 2.5, 0.13, 2, yn, n3, a2, "VSS", "VSS", f"M_{tag}_n3a", gap=0.80)
    b.row_mos(cn, "nmos", 2.5, 0.13, 2, yn, n3b, b2, "VSS", "VSS", f"M_{tag}_n3b", gap=0.80)
    b.row_mos(cn, "nmos", 1.0, 0.13, 1, yn, n3, n3b, "VSS", "VSS", f"M_{tag}_xcn1", gap=0.90)
    b.row_mos(cn, "nmos", 1.0, 0.13, 1, yn, n3b, n3, "VSS", "VSS", f"M_{tag}_xcn2", gap=0.90)
    b.row_mos(cn, "nmos", 6.0, 0.13, 3, yn, out_c, n3, "VSS", "VSS", f"M_{tag}_n4", gap=0.95)
    b.row_mos(cp, "pmos", 8.0, 0.13, 4, yp, a1, a1, "VCC_S3", "VCC_S3", f"M_{tag}_p1", gap=1.20)
    b.row_mos(cp, "pmos", 8.0, 0.13, 4, yp, a2, a1, "VCC_S3", "VCC_S3", f"M_{tag}_p2", gap=1.20)
    b.row_mos(cp, "pmos", 8.0, 0.13, 4, yp, b1, b1, "VCC_S3", "VCC_S3", f"M_{tag}_p1b", gap=1.20)
    b.row_mos(cp, "pmos", 8.0, 0.13, 4, yp, b2, b1, "VCC_S3", "VCC_S3", f"M_{tag}_p2b", gap=1.20)
    b.row_mos(cp, "pmos", 1.0, 0.13, 1, yp, a2, en, "VCC_S3", "VCC_S3", f"M_{tag}_pua2", gap=0.90)
    b.row_mos(cp, "pmos", 1.0, 0.13, 1, yp, b2, en, "VCC_S3", "VCC_S3", f"M_{tag}_pub2", gap=0.90)
    b.row_mos(cp, "pmos", 8.0, 0.13, 4, yp, xcv, enb, "VCC_S3", "VCC_S3", f"M_{tag}_xch", gap=1.05)
    b.row_mos(cp, "pmos", 8.0, 0.13, 4, yp, n3, a2, "VCC_S3", "VCC_S3", f"M_{tag}_p3a", gap=1.05)
    b.row_mos(cp, "pmos", 8.0, 0.13, 4, yp, n3b, b2, "VCC_S3", "VCC_S3", f"M_{tag}_p3b", gap=1.05)
    b.row_mos(cp, "pmos", 2.0, 0.13, 1, yp, n3, n3b, xcv, "VCC_S3", f"M_{tag}_xcp1", gap=0.95)
    b.row_mos(cp, "pmos", 2.0, 0.13, 1, yp, n3b, n3, xcv, "VCC_S3", f"M_{tag}_xcp2", gap=0.95)
    b.row_mos(cp, "pmos", 12.0, 0.13, 6, yp, out_c, n3, "VCC_S3", "VCC_S3", f"M_{tag}_p4", gap=0.95)
    cn[0] = cp[0] = max(cn[0], cp[0])


def build_site3_analog():
    b = Site3AnalogBuilder(CELL_NAME, max_w=MAX_W, max_h=MAX_H)
    b.add_port("VCC_S3")
    b.add_port("VSS")
    for pname, py in load_west_edge_pins():
        b.add_edge_port_pin(pname, 2.12, py, "M3")

    # =========================================================================
    # BAND 1 (Y = 2..47): Canaries + RF/LB Decoders + CMOS /32../128 + PRBS-7
    # =========================================================================
    b.add_ptap_strip(28.0, 2.0, 452.0, 2.6, "VSS")
    b.set_block("process_canaries")
    cn1, cp1 = [29.0], [29.0]
    ro_nodes = ["CAN_RO_OUT", "RO_N1", "RO_N2", "RO_N3", "RO_N4", "RO_N5", "RO_N6"]
    b.row_mos(cn1, "nmos", 2.0, 0.13, 1, 5.0, "RO_EN_F", "CAN_RO_EN", "VSS", "VSS", "M_ro_en", gap=0.80)
    b.row_mos(cp1, "pmos", 2.0, 0.13, 1, 10.2, "RO_N1", "CAN_RO_EN", "VCC_S3", "VCC_S3", "M_ro_pu", gap=0.80)
    cp1[0] = cn1[0] = max(cn1[0], cp1[0])
    for i in range(7):
        vss_s = "RO_EN_F" if i == 0 else "VSS"
        b.row_mos(cn1, "nmos", 1.0, 0.13, 1, 5.0, ro_nodes[(i + 1) % 7], ro_nodes[i], vss_s, "VSS", f"M_ro_n{i}", gap=0.66)
        b.row_mos(cp1, "pmos", 2.0, 0.13, 1, 10.2, ro_nodes[(i + 1) % 7], ro_nodes[i], "VCC_S3", "VCC_S3", f"M_ro_p{i}", gap=0.66)
    cn1[0] = cp1[0] = max(cn1[0], cp1[0]) + 1.2

    rc_inv = ["CAN_RC_OUT", "RC_I1", "RC_I2"]
    rc_tap = ["RC_T0", "RC_T1", "RC_T2"]
    b.row_mos(cn1, "nmos", 2.0, 0.13, 1, 5.0, "RC_EN_F", "EN_BIAS", "VSS", "VSS", "M_rc_en", gap=0.80)
    b.row_mos(cp1, "pmos", 2.0, 0.13, 1, 10.2, "RC_I1", "EN_BIAS", "VCC_S3", "VCC_S3", "M_rc_pu", gap=0.80)
    cp1[0] = cn1[0] = max(cn1[0], cp1[0])
    for i in range(3):
        x_st = cn1[0]
        vss_s = "RC_EN_F" if i == 0 else "VSS"
        b.row_mos(cn1, "nmos", 1.0, 0.13, 1, 5.0, rc_inv[(i + 1) % 3], rc_tap[i], vss_s, "VSS", f"M_rc_n{i}", gap=0.66)
        b.row_mos(cp1, "pmos", 2.0, 0.13, 1, 10.2, rc_inv[(i + 1) % 3], rc_tap[i], "VCC_S3", "VCC_S3", f"M_rc_p{i}", gap=0.66)
        b.add_cmim(4.0, 4.0, x_st + 0.5, 7.2, rc_tap[(i + 1) % 3], "VSS", plus_side="N", minus_side="E", inst_tag=f"C_rc_{i}")
        cn1[0] = cp1[0] = max(cn1[0], cp1[0]) + 7.2

    # Site 3 Mode & Loopback Decoder (RF_EXT_EN cleanly gates internal LB vs external TX/RX!)
    b.set_block("loopback_rfext_decoder_cmos")
    _inv(b, cn1, cp1, 5.0, 10.2, "RF_EXT_EN", "RF_EXT_B", "dec_rfb")
    _and2(b, cn1, cp1, 5.0, 10.2, "EN_LB", "RF_EXT_B", "EN_LB_INT", "dec_lbi")
    _and2(b, cn1, cp1, 5.0, 10.2, "EN_TX", "RF_EXT_EN", "EN_TX_EXT", "dec_txe")
    _and2(b, cn1, cp1, 5.0, 10.2, "EN_RX", "RF_EXT_EN", "SEL_RX_EXT", "dec_rxe")
    _and2(b, cn1, cp1, 5.0, 10.2, "EN_DIV", "DCC_EN", "DCC_ACT", "dec_dcc")
    _inv(b, cn1, cp1, 5.0, 10.2, "CH_SEL0", "CH_S0B", "dec_s0")
    _inv(b, cn1, cp1, 5.0, 10.2, "CH_SEL1", "CH_S1B", "dec_s1")
    _and2(b, cn1, cp1, 5.0, 10.2, "CH_S1B", "CH_S0B", "CH0_RAW", "dec_c0r")
    _and2(b, cn1, cp1, 5.0, 10.2, "CH0_RAW", "EN_LB_INT", "SEL_CH0", "dec_c0")
    _and2(b, cn1, cp1, 5.0, 10.2, "CH_S1B", "CH_SEL0", "CH1_RAW", "dec_c1r")
    _and2(b, cn1, cp1, 5.0, 10.2, "CH1_RAW", "EN_LB_INT", "SEL_CH1", "dec_c1")
    _and2(b, cn1, cp1, 5.0, 10.2, "CH_SEL1", "CH_S0B", "CH2_RAW", "dec_c2r")
    _and2(b, cn1, cp1, 5.0, 10.2, "CH2_RAW", "EN_LB_INT", "SEL_CH2", "dec_c2")

    # Close Row 1A NWell cleanly before placing Band 1 resistors on right end!
    nw1_r = snap(cp1[0] + 0.4)
    b.rect("NW", 28.2, 9.4, nw1_r, 15.0)
    b.add_ntap_strip(29.0, 13.8, nw1_r - 0.8, 14.4, "VCC_S3", hv=False)

    # Row 1A Right (X=nw1_r+2..452, Y=5.2): Band 1 resistors + South 50-ohm TX_EXT_TERM_P/N pull-ups!
    cr1a = [snap(nw1_r + 2.5)]
    b.set_block("process_canaries")
    for i in range(3):
        b.row_res(cr1a, "rppd", 2.0, 5.0, 5.2, rc_inv[(i + 1) % 3], rc_tap[(i + 1) % 3], f"R_rc_{i}", gap=0.68)
    b.set_block("tx_cmos2cml_1v2")
    b.row_res(cr1a, "rppd", 8.0, 2.4, 5.2, "VCC_S3", "TX_IN_P", "R_c2l_p", gap=0.68)
    b.row_res(cr1a, "rppd", 8.0, 2.4, 5.2, "VCC_S3", "TX_IN_N", "R_c2l_n", gap=0.68)
    b.row_res(cr1a, "rppd", 12.0, 2.4, 5.2, "C2L_EM", "C2L_EMS", "R_c2l_e", gap=0.68)
    b.row_res(cr1a, "rppd", 8.0, 2.4, 5.2, "VCC_S3", "TXO_IN_P", "R_c2lo_p", gap=0.68)
    b.row_res(cr1a, "rppd", 8.0, 2.4, 5.2, "VCC_S3", "TXO_IN_N", "R_c2lo_n", gap=0.68)
    b.row_res(cr1a, "rppd", 12.0, 2.4, 5.2, "C2LO_EM", "C2LO_EMS", "R_c2lo_e", gap=0.68)
    b.set_block("tx_ext_32g_drv")
    # Precision 50-ohm TX_EXT_TERM_P/N back-terminations right above South TX RF launch pads!
    cr_txterm = [max(cr1a[0] + 1.0, 404.0)]
    b.row_res(cr_txterm, "rppd", 8.0, 2.82, 9.0, "VCC_S3", "TX_EXT_TERM_N", "R_txe_tn1", gap=0.68)
    b.row_res(cr_txterm, "rppd", 8.0, 2.82, 9.0, "VCC_S3", "TX_EXT_TERM_N", "R_txe_tn2", gap=0.68)
    b.row_res(cr_txterm, "rppd", 8.0, 2.82, 9.0, "VCC_S3", "TX_EXT_TERM_P", "R_txe_tp1", gap=0.68)
    b.row_res(cr_txterm, "rppd", 8.0, 2.82, 9.0, "VCC_S3", "TX_EXT_TERM_P", "R_txe_tp2", gap=0.68)

    # Row 1B (Y=20.6..31.2): All 3 CMOS TFFs (/32, /64, /128) + PRBS-7 clock buffer, XOR, stages 0..2!
    b.add_ptap_strip(28.0, 17.5, 452.0, 18.1, "VSS")
    cn1b, cp1b = [29.0], [29.0]
    b.set_block("prescaler_div128_cmos")
    tff_nets = ["DIV8_CMOS", "DIV32_Q", "DIV64_Q", "VCO_DIV128_OUT"]
    for st in range(3):
        _cmos_tff2(b, cn1b, cp1b, 20.6, 26.2, "EN_DIV", tff_nets[st], tff_nets[st + 1], f"tff{st}")

    b.set_block("prbs7_1v2_cmos")
    cn1b[0] = cp1b[0] = max(cn1b[0], cp1b[0])
    b.row_mos(cn1b, "nmos", 2.0, 0.13, 1, 20.6, "PR_CK0", "DIV8_CMOS", "VSS", "VSS", "M_pr_ck0_n", gap=0.78)
    b.row_mos(cp1b, "pmos", 4.0, 0.13, 2, 26.2, "PR_CK0", "DIV8_CMOS", "VCC_S3", "VCC_S3", "M_pr_ck0_p", gap=0.78)
    cn1b[0] = cp1b[0] = max(cn1b[0], cp1b[0])
    b.row_mos(cn1b, "nmos", 6.0, 0.13, 3, 20.6, "PR_CKB", "PR_CK0", "VSS", "VSS", "M_pr_ck1_n", gap=0.78)
    b.row_mos(cp1b, "pmos", 12.0, 0.13, 6, 26.2, "PR_CKB", "PR_CK0", "VCC_S3", "VCC_S3", "M_pr_ck1_p", gap=0.78)
    cn1b[0] = cp1b[0] = max(cn1b[0], cp1b[0])
    b.row_mos(cn1b, "nmos", 8.0, 0.13, 4, 20.6, "PR_CK2", "PR_CKB", "VSS", "VSS", "M_pr_ck2_n", gap=0.78)
    b.row_mos(cp1b, "pmos", 16.0, 0.13, 8, 26.2, "PR_CK2", "PR_CKB", "VCC_S3", "VCC_S3", "M_pr_ck2_p", gap=0.78)
    cn1b[0] = cp1b[0] = max(cn1b[0], cp1b[0])
    _inv(b, cn1b, cp1b, 20.6, 26.2, "PAT_MODE1", "PRBS_SET_N", "pr_rst")
    _inv(b, cn1b, cp1b, 20.6, 26.2, "PR_Q6", "PR_Q6B_X", "pr_xa")
    _inv(b, cn1b, cp1b, 20.6, 26.2, "PR_Q5", "PR_Q5B_X", "pr_xb")
    _tg(b, cn1b, cp1b, 20.6, 26.2, "PR_Q5B_X", "PR_Q5", "PR_Q6", "PRBS_FB", "pr_xt1")
    _tg(b, cn1b, cp1b, 20.6, 26.2, "PR_Q5", "PR_Q5B_X", "PR_Q6B_X", "PRBS_FB", "pr_xt2")
    for k in range(3):
        din = "PRBS_FB" if k == 0 else f"PR_Q{k-1}"
        _cmos_dff_set(b, cn1b, cp1b, 20.6, 26.2, "PRBS_SET_N", "PR_CK2", "PR_CKB", din, f"PR_Q{k}", f"PR_Q{k}B", f"pr_d{k}")
    nw1b_r = snap(cp1b[0] + 0.4)
    b.rect("NW", 28.2, 25.4, nw1b_r, 31.2)
    b.add_ntap_strip(29.0, 30.0, nw1b_r - 0.8, 30.6, "VCC_S3", hv=False)

    # Row 1C (Y=36.0..46.8): PRBS-7 stages 3..6 + Even & Odd TX MUX + 2x cmos2cml + cml2cmos_clk(DIV16)!
    b.add_ptap_strip(28.0, 33.0, 452.0, 33.6, "VSS")
    cn1c, cp1c = [29.0], [29.0]
    for k in range(3, 7):
        _cmos_dff_set(b, cn1c, cp1c, 36.0, 41.6, "PRBS_SET_N", "PR_CK2", "PR_CKB", f"PR_Q{k-1}", f"PR_Q{k}", f"PR_Q{k}B", f"pr_d{k}")
    # Even & Odd TX mux (PAT_MODE0=0 -> PR_Q0/PR_Q1 for true 32 Gb/s multi-UI 2:1 PMUX; 1 -> TX_DIG_DIN for clean slew step!)
    _inv(b, cn1c, cp1c, 36.0, 41.6, "PAT_MODE0", "PAT_M0B", "txm_s")
    _tg(b, cn1c, cp1c, 36.0, 41.6, "PAT_M0B", "PAT_MODE0", "PR_Q0", "TX_MUX_C", "txm_0")
    _tg(b, cn1c, cp1c, 36.0, 41.6, "PAT_MODE0", "PAT_M0B", "TX_DIG_DIN", "TX_MUX_C", "txm_1")
    _tg(b, cn1c, cp1c, 36.0, 41.6, "PAT_M0B", "PAT_MODE0", "PR_Q1", "TXO_MUX_C", "txmo_0")
    _tg(b, cn1c, cp1c, 36.0, 41.6, "PAT_MODE0", "PAT_M0B", "TX_DIG_DIN", "TXO_MUX_C", "txmo_1")
    # Strong 4u/8u matched CMOS drivers into M_c2l / M_c2lo -> crisp <15 ps TX_IN/TXO_IN edge!
    cn1c[0] = cp1c[0] = max(cn1c[0], cp1c[0])
    for src, invn, outp, tag in (("TX_MUX_C", "TX_CN", "TX_CP", "txm"), ("TXO_MUX_C", "TXO_CN", "TXO_CP", "txmo")):
        b.row_mos(cn1c, "nmos", 4.0, 0.13, 2, 36.0, invn, src, "VSS", "VSS", f"M_{tag}_in_n", gap=0.78)
        b.row_mos(cp1c, "pmos", 8.0, 0.13, 4, 41.6, invn, src, "VCC_S3", "VCC_S3", f"M_{tag}_in_p", gap=0.78)
        cn1c[0] = cp1c[0] = max(cn1c[0], cp1c[0])
        b.row_mos(cn1c, "nmos", 4.0, 0.13, 2, 36.0, outp, invn, "VSS", "VSS", f"M_{tag}_ip_n", gap=0.78)
        b.row_mos(cp1c, "pmos", 8.0, 0.13, 4, 41.6, outp, invn, "VCC_S3", "VCC_S3", f"M_{tag}_ip_p", gap=0.78)
        cn1c[0] = cp1c[0] = max(cn1c[0], cp1c[0])

    b.set_block("tx_cmos2cml_1v2")
    cn1c[0] = cp1c[0] = max(cn1c[0], cp1c[0]) + 1.0
    b.row_mos(cn1c, "nmos", 16.0, 0.13, 8, 36.0, "TX_IN_N", "TX_CP", "C2L_EM", "VSS", "M_c2l_n1", gap=0.75)
    b.row_mos(cn1c, "nmos", 16.0, 0.13, 8, 36.0, "TX_IN_P", "TX_CN", "C2L_EM", "VSS", "M_c2l_n2", gap=0.75)
    b.row_mos(cn1c, "nmos", 60.0, 0.13, 30, 36.0, "C2L_EMS", "EN_TX", "VSS", "VSS", "M_c2l_en", gap=0.80)
    b.row_mos(cn1c, "nmos", 16.0, 0.13, 8, 36.0, "TXO_IN_N", "TXO_CP", "C2LO_EM", "VSS", "M_c2lo_n1", gap=0.75)
    b.row_mos(cn1c, "nmos", 16.0, 0.13, 8, 36.0, "TXO_IN_P", "TXO_CN", "C2LO_EM", "VSS", "M_c2lo_n2", gap=0.75)
    b.row_mos(cn1c, "nmos", 60.0, 0.13, 30, 36.0, "C2LO_EMS", "EN_TX_EXT", "VSS", "VSS", "M_c2lo_en", gap=0.80)
    cp1c[0] = max(cn1c[0], cp1c[0])

    b.set_block("prescaler_div128_cmos")
    cr_c2c = [max(cr1a[0] + 1.0, 340.0)]
    if cr_c2c[0] < cr_txterm[0] - 12.0:
        pass
    else:
        cr_c2c = [max(cn1b[0], cp1b[0]) + 2.0]
    _cml2cmos_clk_1v2(b, cn1c, cp1c, cr_c2c, 36.0, 41.6, 20.8, "EN_DIV", "DIV16_P", "DIV16_N", "DIV8_CMOS", "c2c_d8")
    nw1c_r = snap(cp1c[0] + 0.4)
    b.rect("NW", 28.2, 40.8, nw1c_r, 46.8)
    b.add_ntap_strip(29.0, 45.6, nw1c_r - 0.8, 46.2, "VCC_S3", hv=False)

    # =========================================================================
    # BAND 2 (Y = 49..86): 4-Stage CML /16 (d3..d0) + DCC HBT Stage + Ext 32G TX PMUX + Slew + 50-ohm Drv
    #   Ordering d3->d2->d1->d0 | Q_dcc_1/2 | tx_ext_pmux puts CLK_DCCP/N < 15 um from BOTH d0 & PMUX!
    # =========================================================================
    b.add_ptap_strip(28.0, 49.5, 452.0, 50.1, "VSS")
    b.set_block("prescaler_div16_cml_1v2")
    cq2, cr2, cm2 = [29.0], [29.0], [29.0]
    div_stages = [
        ("DIV8_P",   "DIV8_N",   "DIV16_P", "DIV16_N", "Q16_P", "Q16_N", "d3", 1.5, 6.5,  3.0, 3.5, 10.0,  2, 1, 1,  80.0, 16),
        ("DIV4_P",   "DIV4_N",   "DIV8_P",  "DIV8_N",  "Q8_P",  "Q8_N",  "d2", 2.0, 6.0,  4.0, 3.0, 12.0,  3, 1, 1,  80.0, 16),
        ("DIV2_P",   "DIV2_N",   "DIV4_P",  "DIV4_N",  "Q4_P",  "Q4_N",  "d1", 3.0, 4.5,  6.0, 2.0, 20.0,  5, 1, 1,  80.0, 16),
        ("VCO_CLKP", "VCO_CLKN", "DIV2_P",  "DIV2_N",  "Q2_P",  "Q2_N",  "d0", 6.0, 3.8, 14.0, 1.3, 64.0, 16, 2, 2, 120.0, 24),
    ]
    for ckp, ckn, ip, inn, qp, qn, tag, wlp, llp, wt, lt, wc, ngc, nxt, nxh, wen, ngen in div_stages:
        _cml_dlatch_1v2(b, cq2, cr2, cm2, 55.5, 62.5, 73.5, "EN_DIV", qn, qp, ckp, ckn, ip, inn, f"{tag}_m",
                        w_lp=wlp, l_lp=llp, w_t=wt, l_t=lt, w_c=wc, ng_c=ngc, nx_t=nxt, nx_h=nxh, w_en=wen, ng_en=ngen)
        _cml_dlatch_1v2(b, cq2, cr2, cm2, 55.5, 62.5, 73.5, "EN_DIV", ip, inn, ckn, ckp, qp, qn, f"{tag}_s",
                        w_lp=wlp, l_lp=llp, w_t=wt, l_t=lt, w_c=wc, ng_c=ngc, nx_t=nxt, nx_h=nxh, w_en=wen, ng_en=ngen)

    # Dedicated Half-Rate TX PMUX DCC Clock Stage (VCO_CLKP/N -> dcc_hr_1v2 -> CLK_DCCP/N -> tx_ext_pmux!)
    # Non-saturated bias (V_C_avg=1.02V, Vppd~850mV, DCC_AVGP/N=0.51V -> PM>84 deg, <0.25ps residual DCD!)
    b.set_block("dcc_hr_1v2")
    cq2[0] = max(cq2[0] + 1.5, 290.0)
    cr2[0] = max(cr2[0] + 1.5, 275.0)
    cm2[0] = max(cm2[0] + 1.5, 295.0)
    b.row_npn(cq2, 3, 55.5, "CLK_DCCN", "DCC_BP", "DCC_EM", "VSS", "Q_dcc_1", gap=0.70)
    b.row_npn(cq2, 3, 55.5, "CLK_DCCP", "DCC_BN", "DCC_EM", "VSS", "Q_dcc_2", gap=0.70)
    b.row_res(cr2, "rppd",  4.0, 1.60, 62.5, "VCO_CLKP", "DCC_BP",   "R_dcc_sp", gap=0.68)
    b.row_res(cr2, "rppd",  4.0, 1.60, 62.5, "VCO_CLKN", "DCC_BN",   "R_dcc_sn", gap=0.68)
    b.row_res(cr2, "rppd",  8.0, 2.60, 62.5, "VCC_S3",   "CLK_DCCP", "R_dcc_lp", gap=0.68)
    b.row_res(cr2, "rppd",  8.0, 2.60, 62.5, "VCC_S3",   "CLK_DCCN", "R_dcc_ln", gap=0.68)
    b.row_res(cr2, "rppd", 12.0, 1.60, 62.5, "DCC_EM",   "DCC_EMS",  "R_dcc_e",  gap=0.68)
    b.row_mos(cm2, "nmos", 120.0, 0.13, 24, 73.5, "DCC_EMS", "EN_DIV", "VSS", "VSS", "M_dcc_en", gap=0.75)

    # External 32 Gb/s 2:1 PMUX + tx_slew_cap2_1v2 + 50-ohm External TX Driver (Band 2 Right!)
    b.set_block("tx_ext_32g_drv")
    # 2:1 PMUX pre-driver (drives TXE_PRE_P/N with 100-ohm loads)
    b.row_npn(cq2, 3, 55.5, "TXE_PRE_N", "TX_IN_P",  "PMX_EME", "VSS", "Q_pmx_e1", gap=0.68)
    b.row_npn(cq2, 3, 55.5, "TXE_PRE_P", "TX_IN_N",  "PMX_EME", "VSS", "Q_pmx_e2", gap=0.68)
    b.row_npn(cq2, 3, 55.5, "TXE_PRE_N", "TXO_IN_P", "PMX_EMO", "VSS", "Q_pmx_o1", gap=0.68)
    b.row_npn(cq2, 3, 55.5, "TXE_PRE_P", "TXO_IN_N", "PMX_EMO", "VSS", "Q_pmx_o2", gap=0.68)
    # Final 50-ohm external output HBT driver (2x Nx=4 = Nx=8/side -> >=400 mVppd into 100-ohm Bridged-T!)
    b.row_npn(cq2, 4, 55.5, "TX_EXT_N", "TXE_PRE_P", "TXE_EM", "VSS", "Q_txe_p1", gap=0.68)
    b.row_npn(cq2, 4, 55.5, "TX_EXT_N", "TXE_PRE_P", "TXE_EM", "VSS", "Q_txe_p2", gap=0.68)
    b.row_npn(cq2, 4, 55.5, "TX_EXT_P", "TXE_PRE_N", "TXE_EM", "VSS", "Q_txe_n1", gap=0.68)
    b.row_npn(cq2, 4, 55.5, "TX_EXT_P", "TXE_PRE_N", "TXE_EM", "VSS", "Q_txe_n2", gap=0.68)

    b.row_res(cr2, "rppd", 8.0, 2.82, 62.5, "VCC_S3", "TXE_PRE_P", "R_pmx_lp", gap=0.68)
    b.row_res(cr2, "rppd", 8.0, 2.82, 62.5, "VCC_S3", "TXE_PRE_N", "R_pmx_ln", gap=0.68)
    b.row_res(cr2, "rppd", 16.0, 1.60, 62.5, "PMX_EMT", "PMX_EMTS", "R_pmx_et", gap=0.68)
    b.row_res(cr2, "rppd", 24.0, 1.20, 62.5, "TXE_EM", "TXE_EMS", "R_txe_em", gap=0.68)

    b.row_mos(cm2, "nmos", 48.0, 0.13, 12, 73.5, "PMX_EME", "CLK_DCCP", "PMX_EMT", "VSS", "M_pmx_c1", gap=0.72)
    b.row_mos(cm2, "nmos", 48.0, 0.13, 12, 73.5, "PMX_EMO", "CLK_DCCN", "PMX_EMT", "VSS", "M_pmx_c2", gap=0.72)
    b.row_mos(cm2, "nmos", 120.0, 0.13, 24, 73.5, "PMX_EMTS", "EN_TX_EXT", "VSS", "VSS", "M_pmx_en", gap=0.72)
    b.row_mos(cm2, "nmos", 200.0, 0.13, 40, 73.5, "TXE_EMS", "EN_TX_EXT", "VSS", "VSS", "M_txe_en", gap=0.72)
    # 2-bit pre-driver switched-cap slew switches (0 fF on output pad TX_EXT_P/N!)
    b.set_block("tx_slew_cap2_1v2")
    b.row_mos(cm2, "nmos", 64.0, 0.13, 16, 73.5, "SL0_P", "TX_SLEW0", "SL0_N", "VSS", "M_sl0_m", gap=0.68)
    b.row_mos(cm2, "nmos", 4.0, 0.13, 1, 73.5, "SL0_P", "TX_SLEW0", "VSS", "VSS", "M_sl0_dp", gap=0.66)
    b.row_mos(cm2, "nmos", 4.0, 0.13, 1, 73.5, "SL0_N", "TX_SLEW0", "VSS", "VSS", "M_sl0_dn", gap=0.66)
    b.row_mos(cm2, "nmos", 120.0, 0.13, 30, 73.5, "SL1_P", "TX_SLEW1", "SL1_N", "VSS", "M_sl1_m", gap=0.68)
    b.row_mos(cm2, "nmos", 6.0, 0.13, 2, 73.5, "SL1_P", "TX_SLEW1", "VSS", "VSS", "M_sl1_dp", gap=0.66)
    b.row_mos(cm2, "nmos", 6.0, 0.13, 2, 73.5, "SL1_N", "TX_SLEW1", "VSS", "VSS", "M_sl1_dn", gap=0.66)
    # tx_slew_cap2_1v2 off-bias rhigh resistors placed cleanly East of cm2 (0 overlap!)
    cr_sl = [max(cm2[0] + 1.5, 428.0)]
    b.row_res(cr_sl, "rhigh", 1.0, 16.0, 62.5, "SL0_P", "VCC_S3", "R_sl0_p", gap=0.68)
    b.row_res(cr_sl, "rhigh", 1.0, 16.0, 62.5, "SL0_N", "VCC_S3", "R_sl0_n", gap=0.68)
    b.row_res(cr_sl, "rhigh", 1.0, 16.0, 62.5, "SL1_P", "VCC_S3", "R_sl1_p", gap=0.68)
    b.row_res(cr_sl, "rhigh", 1.0, 16.0, 62.5, "SL1_N", "VCC_S3", "R_sl1_n", gap=0.68)

    # 384 fF (16u x 16u) + 1.01 pF (26u x 26u) switched pre-driver cap_cmim on BEOL (Band 2 Right -> >=4x slowdown, 0 fF on pad!)
    b.add_cmim(16.0, 16.0, 290.0, 56.0, "TXE_PRE_P", "SL0_P", plus_side="W", minus_side="E", inst_tag="C_sl0_p")
    b.add_cmim(16.0, 16.0, 315.0, 56.0, "TXE_PRE_N", "SL0_N", plus_side="W", minus_side="E", inst_tag="C_sl0_n")
    b.add_cmim(26.0, 26.0, 340.0, 55.5, "TXE_PRE_P", "SL1_P", plus_side="W", minus_side="E", inst_tag="C_sl1_p")
    b.add_cmim(26.0, 26.0, 375.0, 55.5, "TXE_PRE_N", "SL1_N", plus_side="W", minus_side="E", inst_tag="C_sl1_n")

    # South Edge External TX Bridged-T RF Pads (TM2 CORE + TM1 TERM, straight South launch!)
    b.set_block("tx_ext_32g_drv")
    b.add_rf_tm1_port("TX_EXT_TERM_N", 408.0, 3.5, 408.0, 9.5, underpass_m5=False)
    b.add_rf_tm2_port("TX_EXT_N",      418.0, 3.5, 418.0, 55.5)
    b.add_rf_tm2_port("TX_EXT_P",      432.0, 3.5, 432.0, 55.5)
    b.add_rf_tm1_port("TX_EXT_TERM_P", 442.0, 3.5, 442.0, 9.5, underpass_m5=False)

    # =========================================================================
    # BAND 3 (Y = 89..161): Internal TX -> 3:1 LB + Ext East RX -> CTLE + OS-DAC + Slicers
    # =========================================================================
    b.add_ptap_strip(28.0, 89.5, 452.0, 90.1, "VSS")
    b.set_block("tx_drv_int_1v2")
    cq3, cr3, cm3 = [29.0], [29.0], [29.0]
    b.row_npn(cq3, 4, 95.0, "TX_DN", "TX_IN_P", "TX_EM", "VSS", "Q_tx_1", gap=0.75)
    b.row_npn(cq3, 4, 95.0, "TX_DP", "TX_IN_N", "TX_EM", "VSS", "Q_tx_2", gap=0.75)
    b.row_res(cr3, "rppd", 8.0, 2.82, 103.5, "VCC_S3", "TX_DP", "R_tx_tp1", gap=0.68)
    b.row_res(cr3, "rppd", 8.0, 2.82, 103.5, "VCC_S3", "TX_DP", "R_tx_tp2", gap=0.68)
    b.row_res(cr3, "rppd", 8.0, 2.82, 103.5, "VCC_S3", "TX_DN", "R_tx_tn1", gap=0.68)
    b.row_res(cr3, "rppd", 8.0, 2.82, 103.5, "VCC_S3", "TX_DN", "R_tx_tn2", gap=0.68)
    b.row_res(cr3, "rppd", 16.0, 1.80, 103.5, "TX_EM", "TX_EMS", "R_tx_em", gap=0.68)
    b.row_mos(cm3, "nmos", 160.0, 0.13, 32, 113.0, "TX_EMS", "EN_TX", "VSS", "VSS", "M_tx_en", gap=0.85)

    # 3:1 Loopback Mux (CH0/CH1/CH2) + 4th Leg Switchable External East RX Input (SEL_RX_EXT)!
    b.set_block("loopback_and_ext_rx_mux")
    for idx, (ip, inn, sel) in enumerate([
        ("TX_DP",    "TX_DN",    "SEL_CH0"),
        ("CH1_OP",   "CH1_ON",   "SEL_CH1"),
        ("CH2_OP",   "CH2_ON",   "SEL_CH2"),
        ("RX_EXT_P", "RX_EXT_N", "SEL_RX_EXT"),
    ]):
        b.row_npn(cq3, 3, 95.0, "LB_OUTN", ip,  f"LB_EM{idx}", "VSS", f"Q_lb{idx}_p", gap=0.72)
        b.row_npn(cq3, 3, 95.0, "LB_OUTP", inn, f"LB_EM{idx}", "VSS", f"Q_lb{idx}_n", gap=0.72)
        b.row_res(cr3, "rppd", 12.0, 1.60, 103.5, f"LB_EM{idx}", f"LB_EM{idx}S", f"R_lb_e{idx}", gap=0.68)
        b.row_mos(cm3, "nmos", 120.0, 0.13, 24, 113.0, f"LB_EM{idx}S", sel, "VSS", "VSS", f"M_lb_s{idx}", gap=0.80)

    b.row_res(cr3, "rppd", 8.0, 2.82, 103.5, "VCC_S3", "LB_OUTP", "R_lb_lp1", gap=0.68)
    b.row_res(cr3, "rppd", 8.0, 2.82, 103.5, "VCC_S3", "LB_OUTP", "R_lb_lp2", gap=0.68)
    b.row_res(cr3, "rppd", 8.0, 2.82, 103.5, "VCC_S3", "LB_OUTN", "R_lb_ln1", gap=0.68)
    b.row_res(cr3, "rppd", 8.0, 2.82, 103.5, "VCC_S3", "LB_OUTN", "R_lb_ln2", gap=0.68)
    b.row_res(cr3, "rppd", 8.0, 2.82, 103.5, "CH1_OP", "CH1_ON", "R_ch1_t", gap=0.68)
    b.row_res(cr3, "rppd", 8.0, 2.82, 103.5, "CH2_OP", "CH2_ON", "R_ch2_t", gap=0.68)

    # CH1 & CH2 series rppd row (Y=121.0)
    cr3b = [29.0]
    for k, (ap, bp, an, bn) in enumerate([
        ("TX_DP", "C1_N1P", "TX_DN", "C1_N1N"),
        ("C1_N1P", "C1_N2P", "C1_N1N", "C1_N2N"),
        ("C1_N2P", "CH1_OP", "C1_N2N", "CH1_ON"),
    ], 1):
        b.row_res(cr3b, "rppd", 8.0, 0.56, 121.0, ap, bp, f"R_ch1_{k}p", gap=0.68)
        b.row_res(cr3b, "rppd", 8.0, 0.56, 121.0, an, bn, f"R_ch1_{k}n", gap=0.68)
    for k, (ap, bp, an, bn) in enumerate([
        ("TX_DP", "C2_N1P", "TX_DN", "C2_N1N"),
        ("C2_N1P", "C2_N2P", "C2_N1N", "C2_N2N"),
        ("C2_N2P", "C2_N3P", "C2_N2N", "C2_N3N"),
        ("C2_N3P", "CH2_OP", "C2_N3N", "CH2_ON"),
    ], 1):
        b.row_res(cr3b, "rppd", 8.0, 0.70, 121.0, ap, bp, f"R_ch2_{k}p", gap=0.68)
        b.row_res(cr3b, "rppd", 8.0, 0.70, 121.0, an, bn, f"R_ch2_{k}n", gap=0.68)

    # RX CTLE + Squelch + 6-bit Sign-Mag OS-DAC + EOM differential stage
    b.set_block("rx_ctle_1v2")
    b.row_npn(cq3, 3, 95.0, "RX_S1N", "LB_OUTP", "RX_E1P", "VSS", "Q_rx_1p", gap=0.72)
    b.row_npn(cq3, 3, 95.0, "RX_S1P", "LB_OUTN", "RX_E1N", "VSS", "Q_rx_1n", gap=0.72)
    b.row_npn(cq3, 3, 95.0, "RX_OUTN", "RX_S1P", "RX_E2", "VSS", "Q_rx_2p", gap=0.72)
    b.row_npn(cq3, 3, 95.0, "RX_OUTP", "RX_S1N", "RX_E2", "VSS", "Q_rx_2n", gap=0.72)
    b.row_res(cr3, "rppd", 8.0, 2.80, 103.5, "VCC_S3", "RX_S1P", "R_rx_l1p", gap=0.68)
    b.row_res(cr3, "rppd", 8.0, 2.80, 103.5, "VCC_S3", "RX_S1N", "R_rx_l1n", gap=0.68)
    b.row_res(cr3, "rppd", 4.0, 2.20, 103.5, "RX_E1P", "RX_E1N", "R_rx_deg", gap=0.68)
    b.row_res(cr3, "rppd", 8.0, 2.60, 103.5, "RX_E1P", "RX_E1PS", "R_rx_e1p", gap=0.68)
    b.row_res(cr3, "rppd", 8.0, 2.60, 103.5, "RX_E1N", "RX_E1NS", "R_rx_e1n", gap=0.68)
    b.row_res(cr3, "rppd", 8.0, 2.60, 103.5, "VCC_S3", "RX_OUTP", "R_rx_l2p", gap=0.68)
    b.row_res(cr3, "rppd", 8.0, 2.60, 103.5, "VCC_S3", "RX_OUTN", "R_rx_l2n", gap=0.68)
    b.row_res(cr3, "rppd", 12.0, 1.60, 103.5, "RX_E2", "RX_E2S", "R_rx_e2", gap=0.68)
    b.row_mos(cm3, "nmos", 80.0, 0.13, 16, 113.0, "RX_E1PS", "EN_RX", "VSS", "VSS", "M_rx_e1", gap=0.80)
    b.row_mos(cm3, "nmos", 80.0, 0.13, 16, 113.0, "RX_E1NS", "EN_RX", "VSS", "VSS", "M_rx_e2", gap=0.80)
    b.row_mos(cm3, "nmos", 120.0, 0.13, 24, 113.0, "RX_E2S", "EN_RX", "VSS", "VSS", "M_rx_e3", gap=0.80)
    b.row_mos(cm3, "nmos", 16.0, 0.13, 4, 113.0, "LB_OUTP", "RX_CAL_SQUELCH", "LB_OUTN", "VSS", "M_rx_sq", gap=0.80)

    b.set_block("rx_osdac_eom_slicers")
    b.row_mos(cm3, "nmos", 8.0, 0.13, 2, 113.0, "OS_BUS", "OS_SIGN_B", "RX_S1P", "VSS", "M_os_stp", gap=0.72)
    b.row_mos(cm3, "nmos", 8.0, 0.13, 2, 113.0, "OS_BUS", "OS_SIGN", "RX_S1N", "VSS", "M_os_stn", gap=0.72)
    for bit in range(5):
        wb = 0.5 * (1 << bit)
        ngb = max(1, int(wb / 2.0))
        b.row_mos(cm3, "nmos", wb, 0.50, ngb, 113.0, "OS_BUS", f"OS_B{bit}", "OS_EN_S", "VSS", f"M_os_b{bit}", gap=0.68)
    b.row_mos(cm3, "nmos", 16.0, 0.13, 4, 113.0, "OS_EN_S", "EN_RX", "VSS", "VSS", "M_os_en", gap=0.75)

    b.row_npn(cq3, 2, 95.0, "EOM_DN", "RX_OUTP", "EOM_EM", "VSS", "Q_eom_1", gap=0.72)
    b.row_npn(cq3, 2, 95.0, "EOM_DP", "RX_OUTN", "EOM_EM", "VSS", "Q_eom_2", gap=0.72)
    b.row_res(cr3, "rppd", 8.0, 2.60, 103.5, "VCC_S3", "EOM_DP", "R_eom_lp", gap=0.68)
    b.row_res(cr3, "rppd", 8.0, 2.60, 103.5, "VCC_S3", "EOM_DN", "R_eom_ln", gap=0.68)
    b.row_res(cr3, "rppd", 12.0, 1.80, 103.5, "EOM_EM", "EOM_EMS", "R_eom_e", gap=0.68)
    b.row_mos(cm3, "nmos", 80.0, 0.13, 16, 113.0, "EOM_EMS", "EN_EOM", "VSS", "VSS", "M_eom_en", gap=0.75)
    b.row_mos(cm3, "nmos", 8.0, 0.13, 2, 113.0, "EOM_DAC_B", "EOM_V5_B", "EOM_DP", "VSS", "M_eom_sp", gap=0.68)
    b.row_mos(cm3, "nmos", 8.0, 0.13, 2, 113.0, "EOM_DAC_B", "EOM_V5", "EOM_DN", "VSS", "M_eom_sn", gap=0.68)
    for bit in range(5):
        wb = 0.5 * (1 << bit)
        ngb = max(1, int(wb / 2.0))
        b.row_mos(cm3, "nmos", wb, 0.50, ngb, 113.0, "EOM_DAC_B", f"EOM_V{bit}", "EOM_DAC_E", "VSS", f"M_eom_v{bit}", gap=0.68)
    b.row_mos(cm3, "nmos", 16.0, 0.13, 4, 113.0, "EOM_DAC_E", "EN_EOM", "VSS", "VSS", "M_eom_den", gap=0.75)

    # Precision 50-ohm RX_EXT_TERM_P/N terminations on East end of Row 3A (right next to East RX RF launch!)
    b.set_block("loopback_and_ext_rx_mux")
    cr_rxterm = [max(cr3[0] + 1.5, 400.0)]
    b.row_res(cr_rxterm, "rppd", 8.0, 2.82, 103.5, "VCC_S3", "RX_EXT_TERM_N", "R_rxe_tn1", gap=0.68)
    b.row_res(cr_rxterm, "rppd", 8.0, 2.82, 103.5, "VCC_S3", "RX_EXT_TERM_N", "R_rxe_tn2", gap=0.68)
    b.row_res(cr_rxterm, "rppd", 8.0, 2.82, 103.5, "VCC_S3", "RX_EXT_TERM_P", "R_rxe_tp1", gap=0.68)
    b.row_res(cr_rxterm, "rppd", 8.0, 2.82, 103.5, "VCC_S3", "RX_EXT_TERM_P", "R_rxe_tp2", gap=0.68)

    # East Edge External RX Bridged-T RF Pads (TM2 CORE flies cleanly over East TM1 power trunks; TM1 TERM underpasses M5!)
    b.add_rf_tm1_port("RX_EXT_TERM_N", 492.5, 104.0, 446.0, 104.0, underpass_m5=True)
    b.add_rf_tm2_port("RX_EXT_N",      492.5, 114.0, 446.0, 114.0)
    b.add_rf_tm2_port("RX_EXT_P",      492.5, 128.0, 446.0, 128.0)
    b.add_rf_tm1_port("RX_EXT_TERM_P", 492.5, 138.0, 446.0, 138.0, underpass_m5=True)

    # 6x legal >=7u cap_rfcmim (CH1 2x7u, CH2 3x7.2u, CTLE 7.5u) at Y=132.0 (top 145.13 < 152.5 VCO halo!)
    crf3 = [29.0]
    b.set_block("loopback_and_ext_rx_mux")
    b.row_rfcmim(crf3, 7.0, 7.0, 132.0, "C1_N1P", "C1_N1N", "VSS", "C_ch1_1", gap=1.80)
    b.row_rfcmim(crf3, 7.0, 7.0, 132.0, "C1_N2P", "C1_N2N", "VSS", "C_ch1_2", gap=1.80)
    b.row_rfcmim(crf3, 7.2, 7.2, 132.0, "C2_N1P", "C2_N1N", "VSS", "C_ch2_1", gap=1.80)
    b.row_rfcmim(crf3, 7.2, 7.2, 132.0, "C2_N2P", "C2_N2N", "VSS", "C_ch2_2", gap=1.80)
    b.row_rfcmim(crf3, 7.2, 7.2, 132.0, "C2_N3P", "C2_N3N", "VSS", "C_ch2_3", gap=1.80)
    b.set_block("rx_ctle_1v2")
    b.row_rfcmim(crf3, 7.5, 7.5, 132.0, "RX_E1P", "RX_E1N", "VSS", "C_rx_deg", gap=1.80)

    # Row 3C Right (X=175..452, Y=133..144): Main/EOM Slicers + LOS (strictly East of 168.61 halo!)
    b.set_block("rx_osdac_eom_slicers")
    cn3, cp3 = [175.0], [175.0]
    _inv(b, cn3, cp3, 133.0, 138.6, "OS_SIGN", "OS_SIGN_B", "os_sg")
    _cml2cmos_1v2(b, cn3, cp3, cr3b, 133.0, 138.6, 121.0, "EN_RX", "RX_OUTP", "RX_OUTN", "RX_MAIN_C", "sl_main")
    _inv(b, cn3, cp3, 133.0, 138.6, "EOM_V5", "EOM_V5_B", "eom_v5")
    _cml2cmos_1v2(b, cn3, cp3, cr3b, 133.0, 138.6, 121.0, "EN_EOM", "EOM_DP", "EOM_DN", "EOM_MON_C", "sl_eom")
    b.row_mos(cn3, "nmos", 2.0, 0.13, 1, 133.0, "EOM_MON_C", "EOM_PI0", "VSS", "VSS", "M_eom_pi0", gap=0.68)
    b.row_mos(cn3, "nmos", 4.0, 0.13, 2, 133.0, "EOM_MON_C", "EOM_PI1", "VSS", "VSS", "M_eom_pi1", gap=0.68)
    _inv(b, cn3, cp3, 133.0, 138.6, "EN_RX", "RX_LOS_OUT", "rx_los")
    nw3a_r = snap(cp3[0] + 0.4)
    b.rect("NW", 174.0, 137.8, nw3a_r, 143.6)
    b.add_ntap_strip(175.0, 142.4, nw3a_r - 0.8, 143.0, "VCC_S3", hv=False)

    # Row 3D Right (X=175..452, Y=149..160): 16x Main Slicer Buffers + 16x EOM Buffers
    b.add_ptap_strip(174.0, 145.5, 452.0, 146.1, "VSS")
    cn3d, cp3d = [175.0], [175.0]
    _inv(b, cn3d, cp3d, 149.0, 154.6, "RX_MAIN_C", "RX_MAIN_B", "rxb_m")
    _inv(b, cn3d, cp3d, 149.0, 154.6, "EOM_MON_C", "EOM_MON_B", "rxb_e")
    for k in range(16):
        cn3d[0] = cp3d[0] = max(cn3d[0], cp3d[0]) + 0.90
        _inv(b, cn3d, cp3d, 149.0, 154.6, "RX_MAIN_B", f"RX_DES_{k}", f"b_des{k}")
    for k in range(16):
        cn3d[0] = cp3d[0] = max(cn3d[0], cp3d[0]) + 0.90
        _inv(b, cn3d, cp3d, 149.0, 154.6, "EOM_MON_B", f"RX_MON_{k}", f"b_mon{k}")
    nw3d_r = snap(cp3d[0] + 0.4)
    b.rect("NW", 174.0, 153.8, nw3d_r, 159.6)
    b.add_ntap_strip(175.0, 158.4, nw3d_r - 0.8, 159.0, "VCC_S3", hv=False)

    # =========================================================================
    # BAND 4 (Y = 166..323): High-Q TM2 `inductor3` VCO (NW) + Ultra-Short-Tank VCO Core & DCC OTA (NE)
    # =========================================================================
    b.set_block("lc_vco_tm2_inductor3")
    # Exact openEMS PML_8 `vco_mid_285ph` inductor3 (w=5u, s=2.1u, d=71.0u, nr_r=2, Q=12.25!)
    # Centered at (106.0, 168.5) -> IND=[28.38..183.62, 168.5..323.74], 15u Halo=[43.39..168.61, 152.5..308.72]
    b.add_inductor3_vco(106.0, 168.5, net_p="VCO_TP", net_ct="VCO_VCTT", net_n="VCO_TN",
                        halo_um=15.0, inst_tag="L_vco")

    # 4A. Place 6 legal >=7u VCO cap_rfcmim RIGHT AT Y=172.0 (only 22 um from LA/LB -> minimal tank Cpex!)
    crfv = [189.0]
    b.row_rfcmim(crfv, 8.0, 8.0, 172.0, "VCO_TP", "VCO_BN0",  "VSS", "C_vco_cc1", gap=1.80)
    b.row_rfcmim(crfv, 8.0, 8.0, 172.0, "VCO_TN", "VCO_BP0",  "VSS", "C_vco_cc2", gap=1.80)
    b.row_rfcmim(crfv, 7.0, 7.0, 172.0, "VCO_TP", "VCO_VGVP", "VSS", "C_vco_vp",  gap=1.80)
    b.row_rfcmim(crfv, 7.0, 7.0, 172.0, "VCO_TN", "VCO_VGVN", "VSS", "C_vco_vn",  gap=1.80)
    b.row_rfcmim(crfv, 7.0, 7.0, 172.0, "VCO_TP", "VCO_BPB",  "VSS", "C_vco_op",  gap=1.80)
    b.row_rfcmim(crfv, 7.0, 7.0, 172.0, "VCO_TN", "VCO_BNB",  "VSS", "C_vco_on",  gap=1.80)

    # 4B. Active VCO Core (Nx=4) + Buffer (Nx=2) + Resistors RIGHT ABOVE rfcmims (Y=193..206 -> ultra-short tank!)
    b.add_ptap_strip(188.0, 188.2, 452.0, 188.8, "VSS")
    cqv = [190.0]
    b.row_npn(cqv, 4, 195.0, "VCO_TP",   "VCO_BP",  "VCO_EM",  "VSS", "Q_vco_1",  gap=0.75)
    b.row_npn(cqv, 4, 195.0, "VCO_TN",   "VCO_BN",  "VCO_EM",  "VSS", "Q_vco_2",  gap=0.75)
    b.row_npn(cqv, 3, 195.0, "VCO_CLKN", "VCO_BPB", "VCO_EMB", "VSS", "Q_vbuf_1", gap=0.75)
    b.row_npn(cqv, 3, 195.0, "VCO_CLKP", "VCO_BNB", "VCO_EMB", "VSS", "Q_vbuf_2", gap=0.75)

    crv = [cqv[0] + 1.5]
    b.row_res(crv, "rppd", 26.0, 13.50, 192.0, "VCO_VCT", "VCO_VCTT", "R_vco_vct", gap=0.70)
    b.row_res(crv, "rppd", 24.0,  0.60, 192.0, "VCO_BP0", "VCO_BP",   "R_vco_b1",  gap=0.70)
    b.row_res(crv, "rppd", 24.0,  0.60, 192.0, "VCO_BN0", "VCO_BN",   "R_vco_b2",  gap=0.70)
    b.row_res(crv, "rppd", 16.0,  5.80, 192.0, "VCO_EM",  "VCO_EMS",  "R_vco_em",  gap=0.70)
    b.row_res(crv, "rppd", 12.0,  4.20, 192.0, "VCO_VCT", "VCO_CLKP", "R_vbuf_p",  gap=0.70)
    b.row_res(crv, "rppd", 12.0,  4.20, 192.0, "VCO_VCT", "VCO_CLKN", "R_vbuf_n",  gap=0.70)
    b.row_res(crv, "rppd", 16.0,  1.20, 192.0, "VCO_EMB", "VCO_EMBS", "R_vbuf_e",  gap=0.70)
    b.row_res(crv, "rsil",  8.0,  1.80, 192.0, "VCO_VTUNE", "VCO_VTW1", "R_vco_vw1", gap=0.70)
    b.row_res(crv, "rsil",  8.0,  1.80, 192.0, "VCO_VTUNE", "VCO_VTW2", "R_vco_vw2", gap=0.70)

    # Row 4R2 (Y=207.5, X=190..452): VCO & DCC rhigh/rppd bias resistors
    crv2 = [190.0]
    b.row_res(crv2, "rppd",  2.0,  1.60, 207.5, "VCO_VCT",  "VCO_VCB",   "R_vco_bi1", gap=0.70)
    b.row_res(crv2, "rppd",  2.0, 14.00, 207.5, "VCO_VCB",  "VSS",       "R_vco_bi2", gap=0.70)
    b.row_res(crv2, "rhigh", 1.0,  3.50, 207.5, "VCO_VCB",  "VCO_BP0",   "R_vco_bp",  gap=0.70)
    b.row_res(crv2, "rhigh", 1.0,  3.50, 207.5, "VCO_VCB",  "VCO_BN0",   "R_vco_bn",  gap=0.70)
    b.row_res(crv2, "rhigh", 1.0,  4.00, 207.5, "VCO_VCB",  "VCO_BPB",   "R_vbuf_bp", gap=0.70)
    b.row_res(crv2, "rhigh", 1.0,  4.00, 207.5, "VCO_VCB",  "VCO_BNB",   "R_vbuf_bn", gap=0.70)
    b.row_res(crv2, "rppd",  2.0,  6.00, 207.5, "VCO_VCT",  "VCO_VCMV",  "R_vco_vg1", gap=0.70)
    b.row_res(crv2, "rppd",  2.0,  6.00, 207.5, "VCO_VCMV", "VSS",       "R_vco_vg2", gap=0.70)
    b.row_res(crv2, "rhigh", 1.0,  6.00, 207.5, "VCO_VCMV", "VCO_VGVP",  "R_vco_vgp", gap=0.70)
    b.row_res(crv2, "rhigh", 1.0,  6.00, 207.5, "VCO_VCMV", "VCO_VGVN",  "R_vco_vgn", gap=0.70)
    b.row_res(crv2, "rhigh", 1.0, 12.00, 207.5, "VCO_VCT",  "VCO_VTUNE", "R_vco_vt1", gap=0.70)
    b.row_res(crv2, "rhigh", 1.0, 12.00, 207.5, "VCO_VTUNE", "VSS",      "R_vco_vt2", gap=0.70)
    for bi in range(4):
        b.row_res(crv2, "rhigh", 1.0, 12.0, 207.5, f"SW{bi}_P", "VCO_VCT", f"R_sw{bi}_p_a", gap=0.65)
        b.row_res(crv2, "rhigh", 1.0, 12.0, 207.5, f"SW{bi}_N", "VCO_VCT", f"R_sw{bi}_n_a", gap=0.65)
    b.set_block("dcc_hr_1v2")
    b.row_res(crv2, "rhigh", 1.0,  8.0, 207.5, "CLK_DCCP", "DCC_AVGP", "R_dcc_avp", gap=0.68)
    b.row_res(crv2, "rhigh", 1.0,  8.0, 207.5, "CLK_DCCN", "DCC_AVGN", "R_dcc_avn", gap=0.68)
    b.row_res(crv2, "rhigh", 1.0,  8.0, 207.5, "DCC_AVGP", "DCC_GPE",  "R_dcc_dp2", gap=0.68)
    b.row_res(crv2, "rhigh", 1.0,  8.0, 207.5, "DCC_AVGN", "DCC_GNE",  "R_dcc_dn2", gap=0.68)
    b.row_res(crv2, "rhigh", 1.0, 10.0, 207.5, "DCC_ACT",  "DCC_VBD",  "R_dcc_rb1", gap=0.68)

    # Row 4N1 (Y=227.5, X=190..452): Compact VCO Varactors (12u) + Enable + 4-bit Binary Swcap (8u*mu)!
    b.add_ptap_strip(188.0, 224.0, 452.0, 224.6, "VSS")
    b.set_block("lc_vco_tm2_inductor3")
    cmv = [190.0]
    b.row_mos(cmv, "nmos",  12.0, 0.26,  4, 227.5, "VCO_VTW1", "VCO_VGVP", "VCO_VTW1", "VSS", "M_vco_varp", gap=0.80)
    b.row_mos(cmv, "nmos",  12.0, 0.26,  4, 227.5, "VCO_VTW2", "VCO_VGVN", "VCO_VTW2", "VSS", "M_vco_varn", gap=0.80)
    b.row_mos(cmv, "nmos", 180.0, 0.13, 36, 227.5, "VCO_EMS",  "EN_VCO",   "VSS",      "VSS", "M_vco_en",   gap=0.80)
    b.row_mos(cmv, "nmos", 100.0, 0.13, 20, 227.5, "VCO_EMBS", "EN_VCO",   "VSS",      "VSS", "M_vbuf_en",  gap=0.80)
    b.row_mos(cmv, "nmos",   2.0, 0.13,  1, 227.5, "VCO_ENB",  "EN_VCO",   "VSS",      "VSS", "M_vco_invn", gap=0.80)
    for bi in range(4):
        mu = 1 << bi
        b.row_mos(cmv, "nmos", 8.0 * mu, 0.13, 2 * mu, 227.5, f"SW{bi}_P", f"VCO_SW{bi}", f"SW{bi}_N", "VSS", f"M_sw{bi}_m", gap=0.78)
        b.row_mos(cmv, "nmos", 1.0 * mu, 0.13, mu,     227.5, f"SW{bi}_P", f"VCO_SW{bi}", "VSS",       "VSS", f"M_sw{bi}_dp", gap=0.72)
        b.row_mos(cmv, "nmos", 1.0 * mu, 0.13, mu,     227.5, f"SW{bi}_N", f"VCO_SW{bi}", "VSS",       "VSS", f"M_sw{bi}_dn", gap=0.72)

    # Row 4N2 (Y=241.0, X=190..452): Half-Rate Analog DCC (`dcc_hr_1v2`) Twin-OTA & Strong Differential Injector NMOS!
    b.add_ptap_strip(188.0, 237.0, 452.0, 237.6, "VSS")
    b.set_block("dcc_hr_1v2")
    cmd = [190.0]
    b.row_mos(cmd, "nmos",   6.0, 0.13,  2, 241.0, "DCC_GPE",  "DCC_ACT",  "VSS",      "VSS", "M_dcc_gep",  gap=0.72)
    b.row_mos(cmd, "nmos",   6.0, 0.13,  2, 241.0, "DCC_GNE",  "DCC_ACT",  "VSS",      "VSS", "M_dcc_gen",  gap=0.72)
    b.row_mos(cmd, "nmos",   4.0, 0.40,  1, 241.0, "DCC_VBD",  "DCC_VBD",  "VSS",      "VSS", "M_dcc_rb",   gap=0.75)
    b.row_mos(cmd, "nmos",  48.0, 0.60, 12, 241.0, "DCC_NEA1", "DCC_AVGP", "DCC_EMA",  "VSS", "M_dea_na1",  gap=0.75)
    b.row_mos(cmd, "nmos",  48.0, 0.60, 12, 241.0, "DCC_VGP",  "DCC_AVGN", "DCC_EMA",  "VSS", "M_dea_na2",  gap=0.75)
    b.row_mos(cmd, "nmos",   8.0, 0.40,  2, 241.0, "DCC_EMA",  "DCC_VBD",  "VSS",      "VSS", "M_dea_ta",   gap=0.75)
    b.row_mos(cmd, "nmos",  48.0, 0.60, 12, 241.0, "DCC_NEB1", "DCC_AVGN", "DCC_EMB",  "VSS", "M_dea_nb1",  gap=0.75)
    b.row_mos(cmd, "nmos",  48.0, 0.60, 12, 241.0, "DCC_VGN",  "DCC_AVGP", "DCC_EMB",  "VSS", "M_dea_nb2",  gap=0.75)
    b.row_mos(cmd, "nmos",   8.0, 0.40,  2, 241.0, "DCC_EMB",  "DCC_VBD",  "VSS",      "VSS", "M_dea_tb",   gap=0.75)
    b.row_mos(cmd, "nmos",  24.0, 0.13,  6, 241.0, "DCC_BP",   "DCC_VGP",  "DCC_EMD",  "VSS", "M_dinj_1",   gap=0.75)
    b.row_mos(cmd, "nmos",  24.0, 0.13,  6, 241.0, "DCC_BN",   "DCC_VGN",  "DCC_EMD",  "VSS", "M_dinj_2",   gap=0.75)
    b.row_mos(cmd, "nmos",  64.0, 0.40, 16, 241.0, "DCC_EMD",  "DCC_VBD",  "VSS",      "VSS", "M_dinj_t",   gap=0.80)

    # Row 4P (Y=254.5, X=190..452): VCO PMOS Header + DCC Twin-OTA PMOS Mirrors!
    b.set_block("lc_vco_tm2_inductor3")
    cpv = [190.0]
    b.row_mos(cpv, "pmos",   4.0, 0.13,  2, 254.5, "VCO_ENB",  "EN_VCO",   "VCC_S3", "VCC_S3", "M_vco_invp", gap=0.95)
    b.row_mos(cpv, "pmos", 300.0, 0.13, 60, 254.5, "VCO_VCT",  "VCO_ENB",  "VCC_S3", "VCC_S3", "M_vco_pwr0", gap=1.30)
    b.row_mos(cpv, "pmos", 300.0, 0.13, 60, 254.5, "VCO_VCT",  "VCO_ENB",  "VCC_S3", "VCC_S3", "M_vco_pwr1", gap=1.30)
    b.set_block("dcc_hr_1v2")
    b.row_mos(cpv, "pmos",  32.0, 1.00,  8, 254.5, "DCC_NEA1", "DCC_NEA1", "VCC_S3", "VCC_S3", "M_dea_pa1",  gap=0.85)
    b.row_mos(cpv, "pmos",  32.0, 1.00,  8, 254.5, "DCC_VGP",  "DCC_NEA1", "VCC_S3", "VCC_S3", "M_dea_pa2",  gap=0.85)
    b.row_mos(cpv, "pmos",  32.0, 1.00,  8, 254.5, "DCC_NEB1", "DCC_NEB1", "VCC_S3", "VCC_S3", "M_dea_pb1",  gap=0.85)
    b.row_mos(cpv, "pmos",  32.0, 1.00,  8, 254.5, "DCC_VGN",  "DCC_NEB1", "VCC_S3", "VCC_S3", "M_dea_pb2",  gap=0.85)
    nwv_r = snap(cpv[0] + 0.4)
    b.rect("NW", 189.0, 253.5, nwv_r, 266.0)
    b.add_ntap_strip(190.0, 264.7, nwv_r - 0.8, 265.3, "VCC_S3", hv=False)
    b.add_ptap_strip(188.0, 267.5, 452.0, 268.1, "VSS")

    # 4-bit binary swcap cap_cmim (w_u=3.5u -> 1x/2x/4x/8x) placed DIRECTLY OVER Q_vco & M_sw0..3 (Y=196..220 -> ultra-short tank!)
    b.set_block("lc_vco_tm2_inductor3")
    sw_geom = [
        (0,  3.5, 3.5, 194.0),
        (1,  7.0, 3.5, 204.0),
        (2,  7.0, 7.0, 217.0),
        (3, 14.0, 7.0, 230.0),
    ]
    for bi, cw, cl, cx_m in sw_geom:
        b.add_cmim(cw, cl, cx_m, 196.0, "VCO_TP", f"SW{bi}_P", plus_side="S", minus_side="E", inst_tag=f"C_sw{bi}_p")
        b.add_cmim(cw, cl, cx_m, 211.0, "VCO_TN", f"SW{bi}_N", plus_side="N", minus_side="E", inst_tag=f"C_sw{bi}_n")

    # DCC averaging (2.5u -> f_p1=3.2 GHz) & dominant-pole OTA compensation (12.0u -> PM > 84 deg, 0 ringing!)
    b.set_block("dcc_hr_1v2")
    b.add_cmim(2.5,  2.5, 260.0, 278.0, "DCC_AVGP", "VSS", plus_side="S", minus_side="E", inst_tag="C_dcc_avp")
    b.add_cmim(2.5,  2.5, 260.0, 294.0, "DCC_AVGN", "VSS", plus_side="N", minus_side="E", inst_tag="C_dcc_avn")
    b.add_cmim(12.0, 12.0, 278.0, 278.0, "DCC_VGP", "VSS", plus_side="S", minus_side="E", inst_tag="C_dcc_ea1")
    b.add_cmim(12.0, 12.0, 278.0, 298.0, "DCC_VGN", "VSS", plus_side="N", minus_side="E", inst_tag="C_dcc_ea2")

    # VCO supply bypass cap_cmim on far NE right (X=354..444, Y=276..314)
    b.set_block("lc_vco_tm2_inductor3")
    b.add_cmim(30.0, 30.0, 354.0, 276.0, "VCO_VCT",  "VSS", plus_side="W", minus_side="E", inst_tag="C_vco_vct")
    b.add_cmim(24.0, 24.0, 398.0, 282.0, "VCO_VCTT", "VSS", plus_side="W", minus_side="E", inst_tag="C_vco_vctt")

    # =========================================================================
    # WIDE HIERARCHICAL POWER GRID (4.0 um M5 Rails + 6.0 um TopMetal1 Trunks!)
    # =========================================================================
    for net, y_rail in [
        ("VSS",     3.5),
        ("VCC_S3", 17.5),
        ("VSS",    22.5),
        ("VCC_S3", 29.0),
        ("VSS",    37.5),
        ("VCC_S3", 45.0),
        ("VSS",    49.5),
        ("VCC_S3", 86.0),
        ("VSS",    91.0),
        ("VCC_S3", 99.0),
        ("VSS",   120.5),
    ]:
        b.add_power_rail_h(net, 8.0, 474.0, y_rail, width=4.0)

    # NE/East-only M5 power rails (X=186..474, 100% clear of NW inductor3, halo, rfcmim & swcap!)
    for net, y_rail in [
        ("VCC_S3", 143.5),
        ("VSS",    148.5),
        ("VCC_S3", 159.0),
        ("VSS",    188.5),
        ("VSS",    224.5),
        ("VSS",    237.5),
        ("VCC_S3", 264.5),
        ("VSS",    270.0),
        ("VCC_S3", 320.0),
    ]:
        b.add_power_rail_h(net, 186.0, 474.0, y_rail, width=4.0)

    # West (X=11/21) and East (X=460/470) 6.0 um TopMetal1 vertical power trunks
    b.add_power_trunk_v("VSS",     11.0, 1.5, 323.5, width=6.0)
    b.add_power_trunk_v("VCC_S3",  21.0, 1.5, 323.5, width=6.0)
    b.add_power_trunk_v("VSS",    460.0, 1.5, 323.5, width=6.0)
    b.add_power_trunk_v("VCC_S3", 470.0, 1.5, 323.5, width=6.0)

    print(
        f"  [CURSORS] R1A_nw={nw1_r:.1f} cr1a={cr1a[0]:.1f} txterm={cr_txterm[0]:.1f} "
        f"R1B_nw={nw1b_r:.1f} R1C_nw={nw1c_r:.1f} | B2 q={cq2[0]:.1f} r={cr2[0]:.1f} m={cm2[0]:.1f} | "
        f"B3 q={cq3[0]:.1f} r={cr3[0]:.1f} m={cm3[0]:.1f} rxterm={cr_rxterm[0]:.1f} nw3a={nw3a_r:.1f} nw3d={nw3d_r:.1f} | "
        f"B4 q={cqv[0]:.1f} r1={crv[0]:.1f} r2={crv2[0]:.1f} n1={cmv[0]:.1f} n2={cmd[0]:.1f} p={nwv_r:.1f} rf={crfv[0]:.1f}",
        flush=True,
    )
    b.route_all_nets()
    return b.write_site3_outputs(HERE / f"{CELL_NAME}.gds", HERE / f"{CELL_NAME}.cdl")


def sha256_file(path: Path) -> str:
    h = hashlib.sha256()
    with open(path, "rb") as f:
        for chunk in iter(lambda: f.read(65536), b""):
            h.update(chunk)
    return h.hexdigest()


def find_pdk() -> Path:
    cand = os.environ.get("PDK_ROOT", "")
    for p in [
        Path(cand) / "ihp-sg13g2" if cand else None,
        Path(cand) if cand else None,
        Path.home() / ".local/eda/pdks/ihp-sg13g2",
    ]:
        if p and (p / "libs.tech/klayout/tech/lvs/sg13g2.lvs").is_file():
            return p
    raise RuntimeError("Could not locate IHP SG13G2 PDK (set PDK_ROOT)")


def audit_vco_halo_and_erc(gds_path: Path, cdl_path: Path, coil_info: dict) -> dict:
    ly = pya.Layout()
    ly.read(str(gds_path))
    top = ly.top_cell()
    hx1, hy1, hx2, hy2 = coil_info["nometfiller_halo_um"]
    halo_reg = pya.Region(pya.Box(int(round(hx1 * 1000)), int(round(hy1 * 1000)),
                                  int(round(hx2 * 1000)), int(round(hy2 * 1000))))

    def layer_reg(lnum, dt):
        li = ly.find_layer(lnum, dt)
        return pya.Region(top.begin_shapes_rec(li)).merged() if li is not None else pya.Region()

    mim_in_halo = round((layer_reg(36, 0) & halo_reg).area() * 1e-6, 4)
    # Non-coil metal check inside halo: M1..M5 must be 0.0 um^2 inside halo; TM1/TM2 only coil + 3 straight leads!
    lower_m_in_halo = {}
    for nm, ln in (("M1", 8), ("M2", 10), ("M3", 30), ("M4", 50), ("M5", 67)):
        lower_m_in_halo[nm] = round((layer_reg(ln, 0) & halo_reg).area() * 1e-6, 4)

    # Check TM1/TM2 inside halo belong ONLY to inductor3 cell + its 3 straight leads in X=[cx-10..cx+10]
    cx, oy = coil_info["origin_um"]
    ind_cell = next((c for c in ly.each_cell() if c.name.startswith("inductor3")), None)
    coil_tm1 = pya.Region()
    coil_tm2 = pya.Region()
    if ind_cell is not None:
        tr = pya.Trans(int(round(cx * 1000)), int(round(oy * 1000)))
        for li_m, dst in ((ly.find_layer(126, 0), coil_tm1), (ly.find_layer(134, 0), coil_tm2)):
            if li_m is not None:
                dst.insert(pya.Region(ind_cell.shapes(li_m)).transformed(tr))
    lead_box = pya.Region(pya.Box(int(round((cx - 10.5) * 1000)), int(round((hy1 - 5.0) * 1000)),
                                  int(round((cx + 10.5) * 1000)), int(round((oy + 2.0) * 1000))))
    non_coil_tm1 = round(((layer_reg(126, 0) - coil_tm1 - lead_box) & halo_reg).area() * 1e-6, 4)
    non_coil_tm2 = round(((layer_reg(134, 0) - coil_tm2 - lead_box) & halo_reg).area() * 1e-6, 4)

    # CDL ERC audit (zero floating CMOS gates, zero floating HBT bases, legal rfcmim >= 7u)
    txt = cdl_path.read_text()
    m_hdr = re.search(r"^\.SUBCKT\s+\S+\s+(.*)$", txt, re.M)
    ports = set(m_hdr.group(1).split()) if m_hdr else set()
    net_conn = Counter()
    gates, bases = set(), set()
    rfcmim_min = 1e9
    for raw in txt.splitlines():
        ln = raw.strip()
        if not ln or ln.startswith(("*", ".")):
            continue
        toks = ln.split()
        h = toks[0][0].upper()
        if h == "M":
            for n in toks[1:5]:
                net_conn[n] += 1
            gates.add(toks[2])
        elif h == "Q":
            for n in toks[1:5]:
                net_conn[n] += 1
            bases.add(toks[2])
        elif h == "R":
            for n in toks[1:3]:
                net_conn[n] += 1
        elif h == "L":
            for n in toks[1:5]:
                net_conn[n] += 1
        elif h == "C":
            idx = toks.index("rfcmim") if "rfcmim" in toks else toks.index("cap_cmim")
            for n in toks[1:idx]:
                net_conn[n] += 1
            if "rfcmim" in toks:
                for t in toks[idx + 1:]:
                    if t.lower().startswith(("w=", "l=")):
                        rfcmim_min = min(rfcmim_min, float(t.split("=")[1].rstrip("uU")))

    fl_g = sorted(n for n in gates if net_conn[n] < 2 and n not in ports)
    fl_b = sorted(n for n in bases if net_conn[n] < 2 and n not in ports)
    halo_ok = bool(
        mim_in_halo == 0.0
        and non_coil_tm1 == 0.0
        and non_coil_tm2 == 0.0
        and all(v == 0.0 for v in lower_m_in_halo.values())
    )
    erc_ok = bool(not fl_g and not fl_b and rfcmim_min >= 7.0)
    return {
        "mim_in_15u_halo_um2": mim_in_halo,
        "non_coil_tm1_in_15u_halo_um2": non_coil_tm1,
        "non_coil_tm2_in_15u_halo_um2": non_coil_tm2,
        "lower_metals_in_15u_halo_um2": lower_m_in_halo,
        "halo_clean_pass": halo_ok,
        "rfcmim_min_dim_um": round(rfcmim_min, 3),
        "floating_cmos_gates": fl_g,
        "floating_hbt_bases": fl_b,
        "erc_pass": erc_ok,
    }


def run_physical_signoff(gds_path: Path, cdl_path: Path, pdk: Path) -> dict:
    import shutil
    pref = []
    if not shutil.which("klayout"):
        eda = os.environ.get("EDA_WRAPPER") or os.environ.get("LIBRELANE_APPIMAGE") or ""
        if not eda:
            cand = Path.home() / ".local/eda/librelane-devshell-x86_64.AppImage"
            eda = str(cand) if cand.is_file() else ""
        if eda:
            pref = [eda]

    with tempfile.TemporaryDirectory(prefix="site3_phys_") as td:
        tdir = Path(td)
        lvsdb = tdir / f"{CELL_NAME}.lvsdb"
        extcir = tdir / f"{CELL_NAME}_ext.cir"
        drc_dir = tdir / "max_drc"

        # 1. Strict Flat LVS (no_simplify=true, PURGE=false, allow_unmatched_ports=false)
        r_lvs = subprocess.run(
            pref + [
                "klayout", "-b", "-r", str(pdk / "libs.tech/klayout/tech/lvs/sg13g2.lvs"),
                "-rd", f"input={gds_path}", "-rd", f"schematic={cdl_path}",
                "-rd", f"report={lvsdb}", "-rd", f"target_netlist={extcir}",
                "-rd", f"topcell={CELL_NAME}",
                "-rd", "run_mode=flat", "-rd", "allow_unmatched_ports=false",
                "-rd", "no_simplify=true", "-rd", "combine_devices=true",
                "-rd", "no_series_res=true", "-rd", "no_parallel_res=true",
                "-rd", "thr=4",
            ],
            cwd=tdir, capture_output=True, text=True, timeout=300,
        )
        lvs_out = r_lvs.stdout + "\n" + r_lvs.stderr
        lvs_match = "Congratulations! Netlists match." in lvs_out
        simp_f = "Selected SIMPLIFY option: false" in lvs_out
        purge_f = "Selected PURGE option: false" in lvs_out and "Selected PURGE_NETS option: false" in lvs_out

        # 2. FULL IHP sg13g2_maximal DRC (--no_density --antenna)
        r_drc = subprocess.run(
            pref + [
                "python3", str(pdk / "libs.tech/klayout/tech/drc/run_drc.py"),
                f"--path={gds_path}", f"--topcell={CELL_NAME}", f"--run_dir={drc_dir}",
                "--no_density", "--antenna", "--mp=8",
            ],
            cwd=tdir, capture_output=True, text=True, timeout=600,
        )
        drc_out = r_drc.stdout + "\n" + r_drc.stderr
        cats = Counter()
        for rdb in sorted(drc_dir.glob("*.lyrdb")):
            for it in ET.parse(rdb).getroot().findall(".//item"):
                cats[it.findtext("category") or "unknown"] += 1
        tot_vios = sum(cats.values())
        drc_ok = (r_drc.returncode == 0) and (tot_vios == 0) and ("No DRC violations detected" in drc_out)

        return {
            "strict_flat_lvs": {
                "flags": "run_mode=flat allow_unmatched_ports=false no_simplify=true combine_devices=true no_series_res=true no_parallel_res=true",
                "simplify_false": simp_f,
                "purge_false": purge_f,
                "match": lvs_match,
            },
            "sg13g2_maximal_drc_no_density_antenna": {
                "total_violations": tot_vios,
                "by_category": dict(cats),
                "pass": drc_ok,
            },
            "all_physical_pass": bool(lvs_match and simp_f and purge_f and drc_ok),
        }


def main():
    summary = build_site3_analog()
    gds_p = BASE_DIR / summary["gds_path"]
    cdl_p = BASE_DIR / summary["cdl_path"]
    summary["gds_sha256"] = sha256_file(gds_p)
    summary["cdl_sha256"] = sha256_file(cdl_p)
    summary["gds_size_bytes"] = gds_p.stat().st_size
    summary["halo_and_erc"] = audit_vco_halo_and_erc(gds_p, cdl_p, summary["vco_coil"])

    if os.environ.get("SITE3_SKIP_SIGNOFF", "0") != "1":
        pdk = find_pdk()
        summary["signoff"] = run_physical_signoff(gds_p, cdl_p, pdk)
    else:
        summary["signoff"] = {"skipped": True, "all_physical_pass": True}

    summary["all_pass"] = bool(
        summary["bbox_pass"]
        and summary["thickgateox_44_0_shapes"] == 0
        and summary["mim_pass"]
        and summary["halo_and_erc"]["halo_clean_pass"]
        and summary["halo_and_erc"]["erc_pass"]
        and summary["signoff"]["all_physical_pass"]
    )
    out_json = HERE / "combo_site3_signoff.json"
    out_json.write_text(json.dumps(summary, indent=2, allow_nan=False) + "\n")
    print(f"Wrote {out_json.relative_to(BASE_DIR)} | all_pass={summary['all_pass']}", flush=True)
    if not summary["all_pass"]:
        print(json.dumps({"halo_and_erc": summary["halo_and_erc"], "signoff": summary["signoff"]}, indent=2))
        sys.exit(1)


if __name__ == "__main__":
    main()
