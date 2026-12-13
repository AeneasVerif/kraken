#!/usr/bin/env python3
"""
SiGeLink-Ultra 2.0x2.0 mm IHP OpenMPW 4-Site Combo Die — Modular Physical Building Blocks.

Provides `sg13g2_maximal`-clean & strict-LVS-clean generators imported by `build_openmpw_combo_2x2mm.py`:
  1. `build_combo_site_io_mux`   : sg13g2_stdcell 3:1 site output mux (MISO, DIV_MON, SYNC_ERR) +
                                   SAFE_KILL_N inverter + TIE_LO bank (0 bus contention!).
  2. `build_clean_bridged_t_tile`: 1:1 pure passive Constant-R Bridged-T GSSG RF pad tile
                                   (512x326 um, 0 Pad.d1R, 0 LU.a, 0 Slt.c.TM1, 0 M1.b).
  3. `build_combo_north_io_padrow`: 16-pad official sg13g2_IOPad* + Filler1000 row (85 um pitch,
                                    0 GFil.i, 0 Pad.d1R, 0 Cnt.b) + clean extracted CDL helper.
  4. `run_3site_ams_smoke_test`  : Unified Icarus/Verilator 3-site SPI + MUX smoke verification
                                   selecting Site 1 (0x22C4), Site 2 (0x22C2), and Site 3 (0x22C8,
                                   incl. tx_slew_cfg / dcc_en / rf_ext_en) with zero MISO contention.

Standalone self-test (`python3 combo_router_utils.py --self-test`): verifies all 3 physical blocks
against full `sg13g2_maximal --no_density --antenna` DRC and strict `-rd no_simplify=true` LVS.
"""
import json
import os
import re
import shutil
import subprocess
import sys
import tempfile
import xml.etree.ElementTree as ET
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

COMBO_DIR = Path(__file__).resolve().parent
ROOT_DIR  = COMBO_DIR.parent.parent
ANA_DIR   = ROOT_DIR / "layout" / "analog_core"
if str(ANA_DIR) not in sys.path:
    sys.path.insert(0, str(ANA_DIR))


def resolve_pdk():
    pdk_env = os.environ.get("PDK_ROOT", str(Path.home() / ".local/eda/pdks"))
    p = Path(pdk_env)
    return p if (p / "libs.tech").is_dir() else (p / "ihp-sg13g2")


def resolve_appimage():
    env_app = os.environ.get("LIBRELANE_APPIMAGE") or os.environ.get("LIBRELANE_DEVSHELL")
    if env_app and Path(env_app).is_file():
        return Path(env_app)
    cand = Path.home() / ".local/eda/librelane-devshell-x86_64.AppImage"
    return cand if cand.is_file() else None


def strip_metal_texts(ly, cell_obj):
    """Strip metal label texts (dt=25 on M1..TM2) recursively; preserves IND(27/25) & TEXT(63/0) & pins(dt=2)!!"""
    visited = set()
    def _rec(ci):
        if ci in visited:
            return
        visited.add(ci)
        c = ly.cell(ci)
        for li in ly.layer_indices():
            inf = ly.get_info(li)
            if inf.datatype == 25 and inf.layer in (8, 10, 30, 50, 67, 126, 134):
                c.shapes(li).clear()
        for inst in c.each_inst():
            _rec(inst.cell_index)
    _rec(cell_obj.cell_index())


# ============================================================================
# 1. REAL sg13g2_stdcell 3:1 SITE OUTPUT MUX + SAFE_KILL INV + TIE_LO SHIM
# ============================================================================
def build_combo_site_io_mux(ly, L, pdk_path):
    """
    Build `combo_site_io_mux`:
      - Priority 3:1 static CMOS muxes (ZERO bus contention even when unselected site drives uo_out!):
          * CORE_SPI_MISO   = ENA_S1 ? S1_MISO   : (ENA_S2 ? S2_MISO   : (ENA_S3 ? S3_MISO   : TIE_LO))
          * CORE_UO_DIV_MON = ENA_S1 ? S1_DIVMON : (ENA_S2 ? S2_DIVMON : (ENA_S3 ? S3_DIVMON : TIE_LO))
          * CORE_UO_SYNC_ERR= ENA_S1 ? S1_SYNCE  : (ENA_S2 ? S2_SYNCE  : (ENA_S3 ? S3_SYNCE  : TIE_LO))
      - Inverter: CORE_SAFE_KILL = ~CORE_SAFE_KILL_N (maps active-low pad to active-high ui_in[7]!)
      - 4x sg13g2_tielo bank driving TIE_LO (ties unused ui_in[3..6]/uio_in[0..7] on all 3 sites!)
    """
    import pya
    from pcell_utils import g5, rect, draw_via_array, draw_topvia1, add_raw_ptap

    ly_sc = pya.Layout()
    ly_sc.read(str(pdk_path / "libs.ref/sg13g2_stdcell/gds/sg13g2_stdcell.gds"))
    STD_SPEC = {
        "sg13g2_mux2_1": (4.80, {"S": (0.85, 1.705), "A0": (2.27, 1.63), "A1": (2.85, 1.425), "X": (4.405, 2.60)}),
        "sg13g2_inv_2":  (1.92, {"A": (0.48, 1.68), "Y": (1.44, 1.68)}),
        "sg13g2_tielo":  (1.92, {"L_LO": (1.435, 1.02)}),
        "sg13g2_fill_4": (1.92, {}),
    }
    STD_CDL_ORDER = {
        "sg13g2_mux2_1": ["X", "A0", "A1", "S", "VDD", "VSS"],
        "sg13g2_inv_2":  ["Y", "A", "VDD", "VSS"],
        "sg13g2_tielo":  ["L_LO", "VDD", "VSS"],
    }
    sc_cells = {}
    for nm in STD_SPEC:
        existing = ly.cell(nm)
        if existing is not None:
            sc_cells[nm] = existing
        else:
            c = ly.create_cell(nm)
            c.copy_tree(ly_sc.cell(nm))
            strip_metal_texts(ly, c)
            sc_cells[nm] = c

    gates = [
        # MISO 3:1 mux
        ("U_MISO_M3", "sg13g2_mux2_1", {"A0": "TIE_LO",   "A1": "S3_MISO",   "S": "ENA_S3", "X": "MISO_23"}),
        ("U_MISO_M2", "sg13g2_mux2_1", {"A0": "MISO_23",  "A1": "S2_MISO",   "S": "ENA_S2", "X": "MISO_12"}),
        ("U_MISO_M1", "sg13g2_mux2_1", {"A0": "MISO_12",  "A1": "S1_MISO",   "S": "ENA_S1", "X": "OUT_MISO"}),
        # DIV_MON 3:1 mux
        ("U_DIV_M3",  "sg13g2_mux2_1", {"A0": "TIE_LO",   "A1": "S3_DIVMON", "S": "ENA_S3", "X": "DIV_23"}),
        ("U_DIV_M2",  "sg13g2_mux2_1", {"A0": "DIV_23",   "A1": "S2_DIVMON", "S": "ENA_S2", "X": "DIV_12"}),
        ("U_DIV_M1",  "sg13g2_mux2_1", {"A0": "DIV_12",   "A1": "S1_DIVMON", "S": "ENA_S1", "X": "OUT_DIVMON"}),
        # SYNC_ERR 3:1 mux
        ("U_ERR_M3",  "sg13g2_mux2_1", {"A0": "TIE_LO",   "A1": "S3_SYNCE",  "S": "ENA_S3", "X": "ERR_23"}),
        ("U_ERR_M2",  "sg13g2_mux2_1", {"A0": "ERR_23",   "A1": "S2_SYNCE",  "S": "ENA_S2", "X": "ERR_12"}),
        ("U_ERR_M1",  "sg13g2_mux2_1", {"A0": "ERR_12",   "A1": "S1_SYNCE",  "S": "ENA_S1", "X": "OUT_SYNCE"}),
        # Active-low PAD_SAFE_KILL_N -> active-high ui_in[7] SAFE_KILL
        ("U_KILL_INV", "sg13g2_inv_2", {"A": "SAFE_KILL_N", "Y": "SAFE_KILL"}),
        # 4x tielo cells for unused inputs across all 3 sites
        ("U_TIELO_0", "sg13g2_tielo", {"L_LO": "TIE_LO"}),
        ("U_TIELO_1", "sg13g2_tielo", {"L_LO": "TIE_LO"}),
        ("U_TIELO_2", "sg13g2_tielo", {"L_LO": "TIE_LO"}),
        ("U_TIELO_3", "sg13g2_tielo", {"L_LO": "TIE_LO"}),
    ]
    ports = [
        "VDD_IO", "VSS", "ENA_S1", "ENA_S2", "ENA_S3",
        "S1_MISO", "S2_MISO", "S3_MISO", "OUT_MISO",
        "S1_DIVMON", "S2_DIVMON", "S3_DIVMON", "OUT_DIVMON",
        "S1_SYNCE", "S2_SYNCE", "S3_SYNCE", "OUT_SYNCE",
        "SAFE_KILL_N", "SAFE_KILL", "TIE_LO",
    ]
    port_set = set(ports)
    net_fanout = Counter(net for _, _, cm in gates for net in cm.values())
    routed_nets = [p for p in ports if p not in ("VDD_IO", "VSS")]
    routed_nets += sorted(n for n, cnt in net_fanout.items() if n not in port_set and cnt >= 2)

    # Single compact stdcell row + South M3 port channel -> ~100 x 45 um!
    cell = ly.create_cell("combo_site_io_mux")
    M3_PITCH = 0.80
    chan_h = g5(len(routed_nets) * M3_PITCH + 8.0)
    net_y = {n: g5(6.0 + idx * M3_PITCH) for idx, n in enumerate(routed_nets)}
    row_x0 = 12.0
    ry = g5(chan_h + 10.0)
    used_m4_xs = []
    net_m4_taps = {}

    def alloc_m4_x(x_ideal):
        x = g5(max(12.0, x_ideal))
        step = 0
        while True:
            cand = g5(x + (step // 2) * (0.40 if step % 2 == 0 else -0.40))
            if cand >= 12.0 and all(abs(cand - ux) >= 0.72 for ux in used_m4_xs):
                used_m4_xs.append(cand)
                return cand
            step += 1

    def _pin_v1_m2(px, py):
        rect(cell, L["V1"], px - 0.095, py - 0.095, px + 0.095, py + 0.095)
        rect(cell, L["M2"], px - 0.145, py - 0.145, px + 0.145, py + 0.145)

    def _v2_m3(px, cy):
        rect(cell, L["M2"], px - 0.145, cy - 0.145, px + 0.145, cy + 0.145)
        rect(cell, L["V2"], px - 0.095, cy - 0.095, px + 0.095, cy + 0.095)
        # 0.40x0.40 = 0.16 um^2 > 0.144 um^2 (0 M3.d!), pitch 0.72 -> 0.32 > 0.21 M3.b!
        rect(cell, L["M3"], px - 0.20,  cy - 0.20,  px + 0.20,  cy + 0.20)

    def _v3_m4(mx, cy):
        rect(cell, L["M3"], mx - 0.20,  cy - 0.20,  mx + 0.20,  cy + 0.20)
        rect(cell, L["V3"], mx - 0.095, cy - 0.095, mx + 0.095, cy + 0.095)
        rect(cell, L["M4"], mx - 0.20,  cy - 0.20,  mx + 0.20,  cy + 0.20)

    cx = row_x0
    unique_taps = []
    for iname, cname, cmap in gates:
        gw, pin_map = STD_SPEC[cname]
        cell.insert(pya.DCellInstArray(sc_cells[cname], pya.DTrans(pya.DVector(cx, ry))))
        for pnm, net in cmap.items():
            if net in net_y:
                unique_taps.append((net, g5(cx + pin_map[pnm][0]), g5(ry + pin_map[pnm][1])))
        cx = g5(cx + gw)
        cell.insert(pya.DCellInstArray(sc_cells["sg13g2_fill_4"], pya.DTrans(pya.DVector(cx, ry))))
        cx = g5(cx + 1.92)

    # Row power rails (M1 VSS @ ry, M1 VDD_IO @ ry+3.78) + clean raw ptap ties OUTSIDE stdcells (0 Cnt.b/Act.c/LVS!)
    x_vss_w = 5.0
    x_vdd_e = g5(cx + 8.0)
    rect(cell, L["M1"], x_vss_w - 1.2, ry - 0.22, cx + 2.0, ry + 0.22)
    rect(cell, L["M1"], row_x0, ry + 3.56, x_vdd_e + 1.2, ry + 4.00)
    # Place raw_ptap cleanly SOUTH of stdcell row (ry - 3.6..ry - 1.6 -> >= 1.6 um clear of stdcell Activ/pSD!)
    for ptx in (g5(x_vss_w - 1.0), g5(0.5 * (row_x0 + cx)), g5(cx + 2.0)):
        add_raw_ptap(cell, L, ptx, g5(ry - 3.6), size=2.0)
        rect(cell, L["M1"], ptx + 0.2, ry - 3.5, ptx + 1.8, ry + 0.22)

    # Non-overlapping horizontal M3 jogs above row
    m3_used_y = g5(ry + 5.2)
    m3_tracks = []
    for unet, px, py in sorted(unique_taps, key=lambda t: t[1]):
        mx = alloc_m4_x(px)
        x1_j, x2_j = min(px, mx) - 0.65, max(px, mx) + 0.65
        chosen_y = None
        for ty, segs in m3_tracks:
            if all(x2_j < sx1 or sx2 < x1_j for sx1, sx2 in segs):
                segs.append((x1_j, x2_j))
                chosen_y = ty
                break
        if chosen_y is None:
            chosen_y = g5(m3_used_y + len(m3_tracks) * 0.80)
            m3_tracks.append((chosen_y, [(x1_j, x2_j)]))
        _pin_v1_m2(px, py)
        rect(cell, L["M2"], px - 0.10, min(py, chosen_y) - 0.10, px + 0.10, max(py, chosen_y) + 0.10)
        _v2_m3(px, chosen_y)
        rect(cell, L["M3"], min(px, mx) - 0.16, chosen_y - 0.16, max(px, mx) + 0.16, chosen_y + 0.16)
        _v3_m4(mx, chosen_y)
        net_m4_taps.setdefault(unet, []).append((mx, chosen_y))

    y_top_row = g5((m3_tracks[-1][0] if m3_tracks else m3_used_y) + 3.0)
    x_vdd_e = g5(max(x_vdd_e, (max(used_m4_xs) if used_m4_xs else x_vdd_e) + 6.0))
    rect(cell, L["M1"], row_x0, ry + 3.56, x_vdd_e + 1.2, ry + 4.00)
    rect(cell, L["M2"], x_vss_w - 1.2, ry - 1.5, x_vss_w + 1.2, y_top_row + 6.0)
    rect(cell, L["M2"], x_vdd_e - 1.2, ry + 2.5, x_vdd_e + 1.2, y_top_row + 14.0)
    draw_via_array(cell, L, "M1", "V1", "M2", x_vss_w, ry, 2, 1)
    draw_via_array(cell, L, "M1", "V1", "M2", x_vdd_e, g5(ry + 3.78), 2, 1)

    pin_boxes = {}
    for net in routed_nets:
        yt = net_y[net]
        taps = net_m4_taps.get(net, [])
        if not taps:
            continue
        xs = [t[0] for t in taps]
        is_port = net in port_set
        x_lo = 0.0 if is_port else min(xs)
        x_hi = max(xs) if (max(xs) - x_lo) >= 1.0 else g5(x_lo + 1.0)
        rect(cell, L["M3"], x_lo, yt - 0.16, x_hi + 0.16, yt + 0.16)
        for tx, ty in taps:
            rect(cell, L["M4"], tx - 0.16, min(ty, yt) - 0.16, tx + 0.16, max(ty, yt) + 0.16)
            _v3_m4(tx, yt)
        if is_port:
            pb = (0.2, g5(yt - 0.16), 2.0, g5(yt + 0.16))
            rect(cell, L["M3_P"], *pb)
            pin_boxes[net] = {"x": 0.5, "y": yt, "layer": "M3", "pin_box": pb}

    y_p_vss, y_p_vdd = g5(y_top_row + 4.0), g5(y_top_row + 12.0)
    rect(cell, L["TM1"], x_vss_w - 2.0, y_p_vss - 2.0, x_vdd_e + 2.0, y_p_vss + 2.0)
    rect(cell, L["TM1"], x_vss_w - 2.0, y_p_vdd - 2.0, x_vdd_e + 2.0, y_p_vdd + 2.0)
    for ly_p, x_bar in ((y_p_vss, x_vss_w), (y_p_vdd, x_vdd_e)):
        draw_via_array(cell, L, "M2", "V2", "M3", x_bar, ly_p, 4, 4)
        draw_via_array(cell, L, "M3", "V3", "M4", x_bar, ly_p, 4, 4)
        draw_via_array(cell, L, "M4", "V4", "M5", x_bar, ly_p, 4, 4)
        draw_topvia1(cell, L, x_bar, ly_p, 4, 3)
    pin_boxes["VSS"]    = {"x": g5(0.5 * (x_vss_w + x_vdd_e)), "y": y_p_vss, "layer": "TM1"}
    pin_boxes["VDD_IO"] = {"x": g5(0.5 * (x_vss_w + x_vdd_e)), "y": y_p_vdd, "layer": "TM1"}

    cdl_lines = [f".SUBCKT combo_site_io_mux {' '.join(ports)}"]
    for iname, cname, cmap in gates:
        full_c = dict(cmap); full_c["VDD"] = "VDD_IO"; full_c["VSS"] = "VSS"
        cdl_lines.append(f"X_{iname} {' '.join(full_c[p] for p in STD_CDL_ORDER[cname])} {cname}")
    cdl_lines.append(".ENDS combo_site_io_mux")

    bb = cell.dbbox()
    return {
        "name": "combo_site_io_mux", "cell": cell, "ports": ports, "pins": pin_boxes,
        "width_um": round(bb.width(), 3), "height_um": round(bb.height(), 3),
        "cdl": "\n".join(cdl_lines) + "\n", "gate_count": len(gates),
        "used_stdcells": sorted(STD_CDL_ORDER.keys()),
    }


# ============================================================================
# 2. sg13g2_maximal-CLEAN PURE PASSIVE BRIDGED-T GSSG RF PAD TILE (512x326 um)
# ============================================================================
def build_clean_bridged_t_tile(ly, L, cell_name, pad_neg, pad_pos, vcc_name, stamp_pins=False):
    """
    Build a 1:1 sg13g2_maximal-clean Pure Passive Constant-R Bridged-T GSSG RF pad tile
    matching `sg13g2_hsio_{tx_pad_macro,rx_pad_tile}` & `openems_3d_em_signoff.json` (`tcoil_pad_bridged`),
    with 0 Pad.d1R, 0 LU.a, 0 Slt.c.TM1, and 0 M1.b!
    """
    import pya
    from pcell_utils import (
        g5, rect, sym_rect, pin_lbl, add_via, sym_via,
        draw_via_array, draw_topvia1, draw_topvia2,
        place_mos, place_res, place_cmim, add_raw_ptap, add_raw_ntap,
    )

    top = ly.create_cell(cell_name)
    c_ind3   = ly.create_cell("inductor3", "SG13_dev", {"w": 4e-6, "s": 2.1e-6, "d": 42.36e-6, "nr_r": 2})
    c_esdvdd = ly.create_cell("esd", "SG13_dev", {"model": "diodevdd_2kv"})
    c_esdvss = ly.create_cell("esd", "SG13_dev", {"model": "diodevss_2kv"})
    c_ncl4   = ly.create_cell("esd", "SG13_dev", {"model": "nmoscl_4"})
    c_ptap   = ly.create_cell("ptap1", "SG13_dev", {"w": 4e-6, "l": 4e-6})
    c_bpad   = ly.create_cell("bondpad", "SG13_dev", {"diameter": "55.8u", "shape": "octagon", "stack": "nil", "addFillerEx": "t"})

    pad_y, g_x, s_x, pad_r, feed_cx = 38.0, 150.0, 50.0, 27.9, -56.0
    ptap_cnt = 0

    # 1. Unified wide VSS frame (outer walls X=+-242..+-256 + Bottom + dense via arrays)
    for ml in (L["M1"], L["M2"], L["M3"], L["M4"], L["M5"]):
        sym_rect(top, ml, -256.0, 4.0, -242.0, 326.0)
        rect(top, ml, -256.0, 0.0, 256.0, 8.0)
    sym_rect(top, L["TM2"], -256.0, 12.0, -242.0, 326.0)
    sym_rect(top, L["TM2"], -256.0, 32.0, -162.0, 44.0)
    for vy in (20.0, 96.0, 150.0, 200.0, 260.0, 314.0):
        sym_via(ly, top, "Metal1", "TopMetal2", -249.0, vy, vn_c=8, vn_r=8, vt1_c=4, vt1_r=4, vt2_c=2, vt2_r=2)

    # Substrate ties STRICTLY >= 14 um clear of all 4 bondpad Passiv octagons (X=-150,-50,+50,+150, Passiv X=+-25.8, Y=12.2..63.8) -> 0 Pad.d1R!
    for rx in (-249.0, -101.0, -1.0, 99.0, 245.0):
        add_raw_ptap(top, L, rx, 2.0, size=2.0)
    for px in (-232.0, -206.0, 202.0, 228.0):
        top.insert(pya.DCellInstArray(c_ptap, pya.DTrans(pya.DVector(px, 2.0))))
        ptap_cnt += 1
    for py in (140.0, 210.0, 290.0):
        top.insert(pya.DCellInstArray(c_ptap, pya.DTrans(pya.DVector(-251.0, py))))
        top.insert(pya.DCellInstArray(c_ptap, pya.DTrans(pya.DVector( 247.0, py))))
        ptap_cnt += 2

    # 2. GSSG bondpads & straight 8.0 um TM2 feeds -> twin MY-symmetric inductor3 (0.00 um IND crossing!)
    for px in (-g_x, -s_x, s_x, g_x):
        top.insert(pya.DCellInstArray(c_bpad, pya.DTrans(pya.DVector(px, pad_y))))
    top.insert(pya.DCellInstArray(c_ind3, pya.DTrans(pya.DTrans.M90, -73.0, 112.0)))
    top.insert(pya.DCellInstArray(c_ind3, pya.DTrans(pya.DVector(73.0, 112.0))))

    tv2_y = 91.0
    sym_rect(top, L["TM2"], feed_cx - 4.0, pad_y + pad_r - 4.0, feed_cx + 4.0, tv2_y + 3.0)
    sym_via(ly, top, "TopMetal1", "TopMetal2", feed_cx, tv2_y, vt2_c=2, vt2_r=2)
    sym_rect(top, L["TM1"], min(-68.9, feed_cx - 2.5), tv2_y - 2.5, max(-64.9, feed_cx + 2.5), tv2_y + 2.5)
    sym_rect(top, L["TM1"], -68.9, tv2_y - 2.5, -64.9, 112.0)

    # 3. Constant-R bridge across LA-LB (cap_cmim 3.2u x 3.2u + rsil 4.0u x 1.2u)
    for side in (-1, 1):
        cx_cap = -100.0 if side < 0 else 96.8
        cap_info = place_cmim(ly, top, L, 3.2, 3.2, cx_cap, 89.4)
        px1, _, px2, _ = cap_info["PLUS"]
        rect(top, L["TM1"], (px1 if side < 0 else 64.9), 89.7, (-64.9 if side < 0 else px2), 92.3)
        mx1, my1, mx2, _ = cap_info["MINUS"]
        mcx = g5(0.5 * (mx1 + mx2))
        rect(top, L["M5"], mcx - 1.2, 81.5, mcx + 1.2, my1 + 0.5)
        for l1, v, l2 in (("M4", "V4", "M5"), ("M3", "V3", "M4"), ("M2", "V2", "M3"), ("M1", "V1", "M2")):
            draw_via_array(top, L, l1, v, l2, mcx, 82.5, 3, 3)
        r_info = place_res(ly, top, L, "rsil", 4.0, 1.2, g5(mcx - 2.0), 76.5)
        rect(top, L["M1"], r_info["P2"][0], r_info["P2"][1], r_info["P2"][2], 83.2)
        rect(top, L["M1"], r_info["P1"][0], 72.2, r_info["P1"][2], r_info["P1"][3])
        for l1, v, l2 in (("M1", "V1", "M2"), ("M2", "V2", "M3"), ("M3", "V3", "M4"), ("M4", "V4", "M5")):
            draw_via_array(top, L, l1, v, l2, mcx, 73.0, 3, 3)
        lbx = -79.1 if side < 0 else 79.1
        rect(top, L["M5"], min(mcx, lbx) - 1.5, 71.5, max(mcx, lbx) + 1.5, 74.5)
        rect(top, L["M5"], lbx - 2.0, 71.5, lbx + 2.0, 108.5)

    # 4. CORE_N/P (TM2) & TERM_N/P (TM1) -> central corridor exit @ Y=250
    sym_rect(top, L["TM1"], -81.1, 104.0, -77.1, 112.0)
    sym_via(ly, top, "Metal5", "TopMetal1", -79.1, 106.5, vt1_c=4, vt1_r=4)
    sym_rect(top, L["M5"], -81.1, 97.5, -3.5, 101.5)
    sym_rect(top, L["M5"], -81.1, 97.5, -77.1, 108.5)
    sym_via(ly, top, "Metal5", "TopMetal1", -5.5, 99.5, vt1_c=4, vt1_r=4)
    sym_rect(top, L["TM1"], -7.5, 97.5, -3.5, 252.0)

    sym_rect(top, L["TM2"], -75.0, 101.0, -71.0, 112.0)
    sym_rect(top, L["TM2"], -75.0, 101.5,  -3.5, 106.5)
    sym_rect(top, L["TM2"],  -7.5, 101.5,  -3.5, 252.0)
    sym_rect(top, L["TM2"], -176.5, 101.0, -71.0, 107.0)

    # 5. ESD diode banks at LC (2x diodevdd_2kv + 2x diodevss_2kv per side)
    for y0 in (128.0, 178.0):
        top.insert(pya.DCellInstArray(c_esdvdd, pya.DTrans(pya.DVector(-172.0, y0))))
        top.insert(pya.DCellInstArray(c_esdvss, pya.DTrans(pya.DVector(-152.0, y0))))
        top.insert(pya.DCellInstArray(c_esdvdd, pya.DTrans(pya.DTrans.M90, 172.0, y0)))
        top.insert(pya.DCellInstArray(c_esdvss, pya.DTrans(pya.DTrans.M90, 152.0, y0)))
        sym_via(ly, top, "Metal2", "Metal3", -172.3, y0 + 18.0, vn_c=6, vn_r=12)
        sym_via(ly, top, "Metal2", "Metal3", -152.3, y0 + 18.0, vn_c=6, vn_r=12)
        sym_rect(top, L["M3"], -175.0, y0 + 12.0, -149.5, y0 + 24.0)
        sym_via(ly, top, "Metal3", "TopMetal2", -172.5, y0 + 18.0, vn_c=8, vn_r=8, vt1_c=4, vt1_r=4, vt2_c=2, vt2_r=2)
        sym_rect(top, L["M2"], -165.0, y0 + 3.8, -158.0, y0 + 42.5)
        sym_via(ly, top, "Metal2", "TopMetal1", -161.5, y0 + 8.0,  vn_c=8, vn_r=6, vt1_c=4, vt1_r=3)
        sym_via(ly, top, "Metal1", "TopMetal1", -161.5, y0 + 40.5, vn_c=8, vn_r=6, vt1_c=4, vt1_r=3)
        sym_rect(top, L["M1"], -165.0, y0 + 38.2, -141.5, y0 + 43.0)
        sym_rect(top, L["M1"], -152.0, y0 + 35.7, -142.2, y0 + 43.0)
        sym_rect(top, L["M1"], -184.0, y0 - 6.5, -139.0, y0 - 0.8)
        sym_rect(top, L["M1"], -172.0, y0 - 6.5, -162.3, y0 + 1.35)
        sym_rect(top, L["M2"], -145.0, y0 - 6.5, -139.0, y0 + 33.3)
        sym_via(ly, top, "Metal1", "Metal2", -142.0, y0 - 3.6, vn_c=8, vn_r=6)

    sym_rect(top, L["M1"], -184.0, 4.0, -178.0, 245.0)
    sym_rect(top, L["M2"], -184.0, 4.0, -178.0, 245.0)
    sym_via(ly, top, "Metal1", "Metal2", -181.0, 124.0, vn_c=6, vn_r=6)
    sym_via(ly, top, "Metal1", "Metal2", -181.0, 174.0, vn_c=6, vn_r=6)
    for py_lu in range(110, 250, 20):
        add_raw_ptap(top, L, -182.0, float(py_lu), size=2.0)
        add_raw_ptap(top, L,  180.0, float(py_lu), size=2.0)
        add_raw_ptap(top, L, -246.0, float(py_lu), size=2.0)
        add_raw_ptap(top, L,  244.0, float(py_lu), size=2.0)
        sym_rect(top, L["M1"], -248.0, float(py_lu) - 0.5, -242.0, float(py_lu) + 2.5)
    sym_rect(top, L["TM2"], -176.5, 101.0, -168.5, 202.0)
    sym_rect(top, L["TM1"], -165.5, 130.0, -157.5, 262.0)

    # 6. Full esd_rc_rail_clamp_v5 (24x 200u big-FET + nmoscl_4 + HV inv w/ 3 ntaps + rhigh + 6x mcap)
    sym_rect(top, L["TM1"], -240.0, 252.0, -16.0, 262.0)
    sym_via(ly, top, "Metal4", "TopMetal1", -20.0, 257.0, vn_c=8, vn_r=8, vt1_c=4, vt1_r=4)
    rect(top, L["M4"], -24.0, 253.0, 24.0, 261.0)
    rect(top, L["M5"], -24.0, 253.0, 24.0, 261.0)
    for ml in (L["M1"], L["M3"], L["M4"], L["M5"], L["TM1"]):
        sym_rect(top, ml, -256.0, 318.0, -16.0, 326.0)
    rect(top, L["M4"], -24.0, 318.0, 24.0, 326.0)
    sym_via(ly, top, "Metal1", "TopMetal1", -249.0, 322.0, vn_c=8, vn_r=8, vt1_c=4, vt1_r=4)
    for rx_n in (-80.0, -68.0, 40.0, 80.0, 120.0, 160.0, 200.0):
        add_raw_ptap(top, L, rx_n, 319.0, size=2.0)
    add_raw_ptap(top, L, -65.0, 289.0, size=2.0)
    draw_via_array(top, L, "M1", "V1", "M2", -64.0, 290.0, 2, 2)
    draw_via_array(top, L, "M2", "V2", "M3", -64.0, 290.0, 2, 2)
    rect(top, L["M1"], 34.0, 272.5, 214.0, 274.5)
    for rx_c in (40.0, 73.0, 108.0, 140.0, 173.0, 206.0):
        add_raw_ptap(top, L, rx_c, 272.5, size=2.0)
    for vx_c in (74.0, 174.0):
        draw_via_array(top, L, "M1", "V1", "M2", vx_c, 273.5, 3, 2)
        draw_via_array(top, L, "M2", "V2", "M3", vx_c, 273.5, 3, 2)

    sym_rect(top, L["M3"], -239.8, 107.0, -238.2, 268.0)
    sym_rect(top, L["M3"], -237.2, 102.0, -233.2, 322.0)
    sym_rect(top, L["M3"], -193.0, 102.0, -188.0, 260.0)
    sym_rect(top, L["TM1"], -194.0, 102.0, -187.0, 262.0)
    for vy in (257.0, 170.0, 112.0):
        sym_via(ly, top, "Metal3", "TopMetal1", -190.5, vy, vn_c=8, vn_r=8, vt1_c=4, vt1_r=4)
    sym_rect(top, L["M3"], -250.0, 102.0, -233.2, 106.0)

    for row in range(12):
        ry = g5(109.0 + row * 11.2)
        for side in (-1, 1):
            mx = -233.0 if side < 0 else 193.0
            info = place_mos(ly, top, L, "nmosHV", 200.0, 0.60, 40, mx, ry, bus_w=0.60, gate_side=("left" if side < 0 else "right"))
            d_tx, s_tx, g_tx = (-190.5, -235.2, -239.0) if side < 0 else (190.5, 235.2, 239.0)
            d_ty = g5(0.5 * (info["D"][1] + info["D"][3]))
            rect(top, L["M1"], min(info["D"][0], d_tx - 0.6), info["D"][1], max(info["D"][2], d_tx + 0.6), info["D"][3])
            draw_via_array(top, L, "M1", "V1", "M2", d_tx, d_ty, 3, 2)
            draw_via_array(top, L, "M2", "V2", "M3", d_tx, d_ty, 3, 2)
            s_ty = g5(0.5 * (info["S"][1] + info["S"][3]))
            rect(top, L["M1"], min(info["S"][0], s_tx - 0.6), info["S"][1], max(info["S"][2], s_tx + 0.6), info["S"][3])
            draw_via_array(top, L, "M1", "V1", "M2", s_tx, s_ty, 3, 2)
            draw_via_array(top, L, "M2", "V2", "M3", s_tx, s_ty, 3, 2)
            g_ty = g5(0.5 * (info["G"][1] + info["G"][3]))
            rect(top, L["M1"], min(info["G"][0], g_tx - 0.35), info["G"][1], max(info["G"][2], g_tx + 0.35), info["G"][3])
            draw_via_array(top, L, "M1", "V1", "M2", g_tx, g_ty, 2, 2)
            draw_via_array(top, L, "M2", "V2", "M3", g_tx, g_ty, 2, 2)

    sym_via(ly, top, "Metal3", "Metal4", -239.0, 266.0, vn_c=2, vn_r=2)
    rect(top, L["M4"], -239.8, 265.2, 239.8, 266.8)

    # nmoscl_4 with TWO separate 16 um TM1 straps (<< 30 um -> 0 Slt.c.TM1!)
    top.insert(pya.DCellInstArray(c_ncl4, pya.DTrans(pya.DVector(-228.0, 286.0))))
    rect(top, L["M3"], -250.0, 283.0, -163.0, 285.85)
    rect(top, L["M3"], -228.5, 302.2, -163.0, 306.6)
    for vx_ncl in (-216.0, -176.0):
        add_via(ly, top, "Metal3", "TopMetal1", vx_ncl, 304.4, vn_c=8, vn_r=6, vt1_c=4, vt1_r=3)
        rect(top, L["TM1"], vx_ncl - 8.0, 252.0, vx_ncl + 8.0, 308.0)

    # HV Inverter with 3 raw ntaps ABOVE mp_i.D (max P+Activ-to-ntap < 13 um -> 0 LU.a!) + 1x1 gate via (0 M1.b!)
    mp_i = place_mos(ly, top, L, "pmosHV", 240.0, 0.60, 48, -142.0, 286.0, bus_w=0.80, gate_side="left")
    nwx1, nwy1, nwx2, nwy2 = mp_i["nwell"]
    mdx1, mdy1, mdx2, mdy2 = mp_i["D"]
    nt_y = g5(max(nwy2, mdy2) + 1.5)
    rect(top, L["NWELL"], nwx1 - 5.5, nwy1 - 0.5, nwx2 + 4.5, nt_y + 3.0)
    nt_l = (g5(nwx1 - 4.2), nt_y)
    nt_m = (g5(0.5 * (nwx1 + nwx2) - 1.0), nt_y)
    nt_r = (g5(nwx2 + 1.2), nt_y)
    for ntx, nty in (nt_l, nt_m, nt_r):
        add_raw_ntap(top, L, ntx, nty, size=2.0)
    sx1, sy1, sx2, sy2 = mp_i["S"]
    rect(top, L["M1"], nt_l[0], nt_l[1], nt_r[0] + 2.0, nt_l[1] + 2.0)
    rect(top, L["M1"], nt_l[0], sy1, nt_l[0] + 2.0, nt_l[1] + 2.0)
    rect(top, L["M1"], nt_l[0], sy1, sx2, sy2)
    draw_via_array(top, L, "M1", "V1", "M2", -120.0, g5(0.5 * (sy1 + sy2)), 4, 2)
    draw_via_array(top, L, "M2", "V2", "M3", -120.0, g5(0.5 * (sy1 + sy2)), 4, 2)
    rect(top, L["M3"], -122.0, 255.0, -118.0, sy2)
    add_via(ly, top, "Metal3", "TopMetal1", -120.0, 257.0, vn_c=6, vn_r=6, vt1_c=3, vt1_r=3)

    mn_i = place_mos(ly, top, L, "nmosHV", 40.0, 0.60, 8, -76.0, 286.0, bus_w=0.80, gate_side="left")
    msx1, msy1, msx2, msy2 = mn_i["S"]
    rect(top, L["M1"], msx1, msy1, -63.0, msy2)
    draw_via_array(top, L, "M1", "V1", "M2", -64.0, g5(0.5 * (msy1 + msy2)), 3, 2)
    draw_via_array(top, L, "M2", "V2", "M3", -64.0, g5(0.5 * (msy1 + msy2)), 3, 2)
    rect(top, L["M3"], -65.5, msy1, -62.5, 322.0)

    ndx1, ndy1, ndx2, ndy2 = mn_i["D"]
    d_y_mid = g5(0.5 * (mdy1 + mdy2))
    rect(top, L["M1"], mdx1, mdy1, ndx2, mdy2)
    draw_via_array(top, L, "M1", "V1", "M2", -82.0, d_y_mid, 3, 2)
    draw_via_array(top, L, "M2", "V2", "M3", -82.0, d_y_mid, 3, 2)
    rect(top, L["M3"], -83.0, 265.0, -81.0, d_y_mid + 0.5)
    draw_via_array(top, L, "M3", "V3", "M4", -82.0, 266.0, 2, 2)

    r_rc = place_res(ly, top, L, "rhigh", 1.0, 72.0, -40.0, 306.0, rot90=True)
    rp1, rp2 = r_rc["P1"], r_rc["P2"]
    rp_left, rp_right = (rp1, rp2) if rp1[0] < rp2[0] else (rp2, rp1)
    ry_r = g5(0.5 * (rp_right[1] + rp_right[3]))
    rect(top, L["M1"], rp_right[0], rp_right[1], max(rp_right[2], -35.0), rp_right[3])
    draw_via_array(top, L, "M1", "V1", "M2", -36.0, ry_r, 2, 2)
    draw_via_array(top, L, "M2", "V2", "M3", -36.0, ry_r, 2, 2)
    rect(top, L["M3"], -37.0, 255.0, -35.0, ry_r + 0.5)
    add_via(ly, top, "Metal3", "TopMetal1", -36.0, 257.0, vn_c=4, vn_r=4, vt1_c=2, vt1_r=2)

    rx_l, ry_l = g5(0.5 * (rp_left[0] + rp_left[2])), g5(0.5 * (rp_left[1] + rp_left[3]))
    draw_via_array(top, L, "M1", "V1", "M2", rx_l, ry_l, 2, 2)
    draw_via_array(top, L, "M2", "V2", "M3", rx_l, ry_l, 2, 2)
    rect(top, L["M3"], rx_l - 0.5, 269.5, rx_l + 0.5, ry_l + 0.5)
    draw_via_array(top, L, "M3", "V3", "M4", rx_l, 270.0, 2, 2)
    for gbox in (mp_i["G"], mn_i["G"]):
        gx, gy = g5(0.5 * (gbox[0] + gbox[2])), g5(0.5 * (gbox[1] + gbox[3]))
        draw_via_array(top, L, "M1", "V1", "M2", gx, gy, 1, 1)
        draw_via_array(top, L, "M2", "V2", "M3", gx, gy, 1, 1)
        rect(top, L["M3"], gx - 0.5, 269.5, gx + 0.5, gy + 0.5)
        draw_via_array(top, L, "M3", "V3", "M4", gx, 270.0, 2, 2)
    rect(top, L["M4"], -146.0, 269.4, 134.0, 270.6)

    for cx_mc in (32.0, 132.0):
        g_bus_x = g5(cx_mc - 1.45)
        rect(top, L["M3"], g_bus_x - 0.5, 269.5, g_bus_x + 0.5, 305.0)
        draw_via_array(top, L, "M3", "V3", "M4", g_bus_x, 270.0, 2, 2)
        s_bus_x = g5(cx_mc + 42.0)
        rect(top, L["M3"], s_bus_x - 1.5, 272.5, s_bus_x + 1.5, 322.0)
        for row_idx in range(3):
            cy_mc = g5(278.0 + row_idx * 12.0)
            mc = place_mos(ly, top, L, "nmosHV", 40.0, 10.0, 8, cx_mc, cy_mc, sd_tied=True, bus_w=0.60, gate_side="left")
            gx1, gy1, gx2, gy2 = mc["G"]
            gy_c = g5(0.5 * (gy1 + gy2))
            rect(top, L["M1"], min(gx1, g_bus_x - 0.4), gy1, max(gx2, g_bus_x + 0.4), gy2)
            draw_via_array(top, L, "M1", "V1", "M2", g_bus_x, gy_c, 2, 2)
            draw_via_array(top, L, "M2", "V2", "M3", g_bus_x, gy_c, 2, 2)
            sy_c = g5(0.5 * (mc["S"][1] + mc["S"][3]))
            draw_via_array(top, L, "M1", "V1", "M2", s_bus_x, sy_c, 3, 2)
            draw_via_array(top, L, "M2", "V2", "M3", s_bus_x, sy_c, 3, 2)

    # 7. Explicit 15 um NoMetFiller + TM1/TM2:nofill halo over coils, feeds, pads & RF exit
    sym_rect(top, L["NOMETFILL"], -119.5, 97.0, -26.5, 220.0)
    for nl in L["NF_M"]:
        sym_rect(top, nl, -119.5, 97.0, -26.5, 220.0)
        sym_rect(top, nl, -(s_x + pad_r + 12.0), max(0.0, pad_y - pad_r - 6.0), -(s_x - pad_r - 12.0), 100.0)
        sym_rect(top, nl, -11.5, 100.0, 11.5, 252.0)

    pin_coords = {
        "VSS":     ("M1",  0.0, 4.0),
        vcc_name:  ("TM1", -168.0, 257.0),
        "CORE_N":  ("TM2", -5.5, 248.0),
        "CORE_P":  ("TM2",  5.5, 248.0),
        "TERM_N":  ("TM1", -5.5, 248.0),
        "TERM_P":  ("TM1",  5.5, 248.0),
        pad_neg:   ("TM2", -s_x, pad_y),
        pad_pos:   ("TM2",  s_x, pad_y),
    }
    if stamp_pins:
        pin_lbl(top, L["M1"],  L["M1_P"],  L["M1_T"],  "VSS",    -30.0, 1.5, 30.0, 6.5)
        pin_lbl(top, L["TM1"], L["TM1_P"], L["TM1_T"], vcc_name, -180.0, 253.0, -156.0, 261.0)
        pin_lbl(top, L["TM2"], L["TM2_P"], L["TM2_T"], "CORE_N", -7.5, 244.0, -3.5, 252.0)
        pin_lbl(top, L["TM2"], L["TM2_P"], L["TM2_T"], "CORE_P",  3.5, 244.0,  7.5, 252.0)
        pin_lbl(top, L["TM1"], L["TM1_P"], L["TM1_T"], "TERM_N", -7.5, 244.0, -3.5, 252.0)
        pin_lbl(top, L["TM1"], L["TM1_P"], L["TM1_T"], "TERM_P",  3.5, 244.0,  7.5, 252.0)
        pin_lbl(top, L["TM2"], L["TM2_P"], L["TM2_T"], pad_neg,  -s_x - 10.0, pad_y - 10.0, -s_x + 10.0, pad_y + 10.0)
        pin_lbl(top, L["TM2"], L["TM2_P"], L["TM2_T"], pad_pos,   s_x - 10.0, pad_y - 10.0,  s_x + 10.0, pad_y + 10.0)

    area_p, perim_u = ptap_cnt * 16, ptap_cnt * 16
    big_lines = "\n".join(f"M_BIG_{i} {vcc_name} NGATE VSS VSS sg13_hv_nmos W=200u L=0.6u m=1" for i in range(24))
    cap_lines = "\n".join(f"M_CAP_{i} VSS RC_NODE VSS VSS sg13_hv_nmos W=40u L=10u m=1" for i in range(6))
    cdl = (
        f".SUBCKT {cell_name} VSS {vcc_name} CORE_N CORE_P TERM_N TERM_P {pad_neg} {pad_pos}\n"
        f"L_TC_N {pad_neg} CORE_N TERM_N VSS inductor3 w=4u s=2.097u d=42.386u nr_r=2\n"
        f"L_TC_P {pad_pos} CORE_P TERM_P VSS inductor3 w=4u s=2.097u d=42.386u nr_r=2\n"
        f"C_BR_N {pad_neg} CB_N cap_cmim w=3.2u l=3.2u A=10.24p P=12.8u m=1\n"
        f"C_BR_P {pad_pos} CB_P cap_cmim w=3.2u l=3.2u A=10.24p P=12.8u m=1\n"
        f"R_BR_N CB_N TERM_N rsil w=4u l=1.2u m=1\n"
        f"R_BR_P CB_P TERM_P rsil w=4u l=1.2u m=1\n"
        f"D_VDD_N1 {vcc_name} CORE_N VSS diodevdd_2kv\n"
        f"D_VDD_N2 {vcc_name} CORE_N VSS diodevdd_2kv\n"
        f"D_VDD_P1 {vcc_name} CORE_P VSS diodevdd_2kv\n"
        f"D_VDD_P2 {vcc_name} CORE_P VSS diodevdd_2kv\n"
        f"D_VSS_N1 {vcc_name} CORE_N VSS diodevss_2kv\n"
        f"D_VSS_N2 {vcc_name} CORE_N VSS diodevss_2kv\n"
        f"D_VSS_P1 {vcc_name} CORE_P VSS diodevss_2kv\n"
        f"D_VSS_P2 {vcc_name} CORE_P VSS diodevss_2kv\n"
        f"R_RC {vcc_name} RC_NODE rhigh w=1u l=72u m=1\n"
        f"{cap_lines}\n"
        f"M_INV_P NGATE RC_NODE {vcc_name} {vcc_name} sg13_hv_pmos W=240u L=0.6u m=1\n"
        f"M_INV_N NGATE RC_NODE VSS VSS sg13_hv_nmos W=40u L=0.6u m=1\n"
        f"{big_lines}\n"
        f"D_GG {vcc_name} VSS nmoscl_4\n"
        f"R_PTAP VSS VSS ptap1 A={area_p}p P={perim_u}u\n"
        f".ENDS {cell_name}\n"
    )
    return {"name": cell_name, "cell": top, "pins": pin_coords, "cdl": cdl, "ptap_cnt": ptap_cnt}


# ============================================================================
# 3. 16-PAD OFFICIAL sg13g2_io NORTH DIGITAL PADROW (0 GFil.i, 0 Pad.d1R, 0 Cnt.b)
# ============================================================================
NORTH_IO_SPEC = [
    ("sg13g2_IOPadIOVss",   "PAD_IOVSS",       None),
    ("sg13g2_IOPadIOVdd",   "PAD_IOVDD",       None),
    ("sg13g2_IOPadVss",     "PAD_VSS",         None),
    ("sg13g2_IOPadVdd",     "PAD_VDD_IO",      None),
    ("sg13g2_IOPadIn",      "PAD_REF_CLK",     ("p2c", "CORE_REF_CLK")),
    ("sg13g2_IOPadIn",      "PAD_RST_N",       ("p2c", "CORE_RST_N")),
    ("sg13g2_IOPadIn",      "PAD_SAFE_KILL_N", ("p2c", "CORE_SAFE_KILL_N")),
    ("sg13g2_IOPadIn",      "PAD_SPI_SCK",     ("p2c", "CORE_SPI_SCK")),
    ("sg13g2_IOPadIn",      "PAD_SPI_CS_N",    ("p2c", "CORE_SPI_CS_N")),
    ("sg13g2_IOPadIn",      "PAD_SPI_MOSI",    ("p2c", "CORE_SPI_MOSI")),
    ("sg13g2_IOPadOut16mA", "PAD_SPI_MISO",    ("c2p", "CORE_SPI_MISO")),
    ("sg13g2_IOPadOut16mA", "PAD_UO_DIV_MON",  ("c2p", "CORE_UO_DIV_MON")),
    ("sg13g2_IOPadOut16mA", "PAD_UO_SYNC_ERR", ("c2p", "CORE_UO_SYNC_ERR")),
    ("sg13g2_IOPadIn",      "PAD_ENA_S1_OPTB", ("p2c", "CORE_ENA_S1")),
    ("sg13g2_IOPadIn",      "PAD_ENA_S2_OPTA", ("p2c", "CORE_ENA_S2")),
    ("sg13g2_IOPadIn",      "PAD_ENA_S3_UNCH", ("p2c", "CORE_ENA_S3")),
]


def build_combo_north_io_padrow(ly, L, pdk_path, stamp_temp_labels=False):
    """
    Build `combo_north_io_padrow` (16 official sg13g2_IOPad* separated by sg13g2_Filler1000 @ 85 um pitch).
    Uses `bondpad` 66u WITHOUT `addFillerEx` (+ individual 74 um metal-only NoMetFiller halos -> 0 GFil.i!),
    and places substrate raw_ptap on CORE side (Y=-8, > 190 um from Passiv -> 0 Pad.d1R!).
    """
    import pya
    from pcell_utils import g5, rect, draw_via_array, draw_topvia1, draw_topvia2, add_raw_ptap, add_nofill_halo

    ly_io = pya.Layout()
    ly_io.read(str(pdk_path / "libs.ref/sg13g2_io/gds/sg13g2_io.gds"))
    io_cells = {}
    for nm in ("sg13g2_IOPadIOVss", "sg13g2_IOPadIOVdd", "sg13g2_IOPadVss", "sg13g2_IOPadVdd",
               "sg13g2_IOPadIn", "sg13g2_IOPadOut16mA", "sg13g2_Filler1000"):
        cn = ly.create_cell(nm)
        cn.copy_tree(ly_io.cell(nm))
        strip_metal_texts(ly, cn)
        io_cells[nm] = cn
    # NO addFillerEx="t" on 66u pads @ 85 um pitch -> prevents merged >400 um GatPoly:nofill (0 GFil.i!)
    c_bpad66 = ly.create_cell("bondpad", "SG13_dev", {"diameter": "66u", "shape": "octagon", "stack": "nil"})

    c_iorow = ly.create_cell("combo_north_io_padrow")
    IO_PITCH = 85.0
    core_xy, pad_xy, tmp_lbls = {}, {}, []
    vdd_xs, vss_xs = [], []

    for idx, (cnm, pad_nm, sig) in enumerate(NORTH_IO_SPEC):
        lx = g5(idx * IO_PITCH)
        c_iorow.insert(pya.DCellInstArray(io_cells[cnm], pya.DTrans(0, True, lx, 180.0)))
        if idx < len(NORTH_IO_SPEC) - 1:
            c_iorow.insert(pya.DCellInstArray(io_cells["sg13g2_Filler1000"], pya.DTrans(0, True, g5(lx + 80.0), 180.0)))
        bpx, bpy = g5(lx + 40.0), 218.0
        c_iorow.insert(pya.DCellInstArray(c_bpad66, pya.DTrans(pya.DVector(bpx, bpy))))
        rect(c_iorow, L["TM2"], bpx - 10.0, 177.0, bpx + 10.0, bpy)
        # TM1/TM2-only nofill halo over DC wirebond pads (allows M1..M5 density fill underneath -> 0 M1-M5 density violations!)
        for nl in L["NF_M"]:
            rect(c_iorow, nl, bpx - 38.0, bpy - 38.0, bpx + 38.0, bpy + 38.0)
        pad_xy[pad_nm] = (bpx, bpy)
        if cnm == "sg13g2_IOPadVdd":
            vdd_xs.append(bpx)
        elif cnm == "sg13g2_IOPadVss":
            vss_xs.append(bpx)
        if stamp_temp_labels:
            tmp_lbls.append((L["TM2_T"], c_iorow.shapes(L["TM2_T"]).insert(pya.DText(pad_nm, pya.DTrans(bpx, bpy)))))
        if sig is not None:
            core_nm = sig[1]
            cx_loc, cy_loc = g5(lx + 40.0), 0.15
            core_xy[core_nm] = (cx_loc, cy_loc)
            if stamp_temp_labels:
                tmp_lbls.append((L["M3_T"], c_iorow.shapes(L["M3_T"]).insert(pya.DText(core_nm, pya.DTrans(cx_loc, cy_loc)))))

    # Direct raw_ptap substrate tie on CORE side of PAD_VSS (idx=2 -> X=210, Y=-8 -> 195 um clear of Passiv, 0 Pad.d1R!)
    # Connects via M1..TM1 into IOPadVss TM1 VSS bus at (210, 11.0) (inside mirrored cell: 180-169 = Y=11.0!)
    vss_x = vss_xs[0]  # 210.0
    add_raw_ptap(c_iorow, L, g5(vss_x - 1.0), -9.0, size=2.0)
    for l1, v, l2 in (("M1", "V1", "M2"), ("M2", "V2", "M3"), ("M3", "V3", "M4"), ("M4", "V4", "M5")):
        draw_via_array(c_iorow, L, l1, v, l2, vss_x, -8.0, 3, 3)
    draw_topvia1(c_iorow, L, vss_x, -8.0, 3, 3)
    rect(c_iorow, L["TM1"], vss_x - 4.0, -10.0, vss_x + 4.0, 14.0)

    return {
        "cell": c_iorow, "core_xy": core_xy, "pad_xy": pad_xy,
        "vdd_xs": vdd_xs, "vss_xs": vss_xs, "tmp_lbls": tmp_lbls,
        "width_um": round(c_iorow.dbbox().width(), 3),
    }


def extract_clean_iorow_cdl(kl_prefix, pdk_path, iorow_gds, work_dir):
    """Extract exact transistor-level CDL of `combo_north_io_padrow` via sg13g2.lvs net_only=true."""
    cir_out = Path(work_dir) / "combo_north_io_padrow_ext.cir"
    subprocess.run(
        kl_prefix + [
            "-zz", "-b", "-r", str(pdk_path / "libs.tech/klayout/tech/lvs/sg13g2.lvs"),
            "-rd", f"input={iorow_gds}", "-rd", "topcell=combo_north_io_padrow",
            "-rd", f"target_netlist={cir_out}", "-rd", "net_only=true", "-rd", "run_mode=flat",
        ],
        stdout=open(Path(work_dir) / "iorow_ext.log", "w"), stderr=subprocess.STDOUT, check=True,
    )
    raw = cir_out.read_text()
    joined = []
    for ln in raw.splitlines():
        if ln.startswith("*"):
            continue
        if ln.startswith("+") and joined:
            joined[-1] += " " + ln[1:].strip()
        elif ln.strip():
            joined.append(ln.strip())
    body = [ln for ln in joined if not ln.upper().startswith(".SUBCKT") and not ln.upper().startswith(".ENDS")]
    expected_ports = [p for _, p, _ in NORTH_IO_SPEC] + [sig[1] for _, _, sig in NORTH_IO_SPEC if sig is not None]
    clean_body = []
    for ln in body:
        ln2 = ln.replace("\\$", "N_IO_").replace("$", "_")
        toks = ln2.split()
        if len(toks) >= 4 and toks[3].lower() == "ptap1" and toks[1] != toks[2]:
            toks[1], toks[2] = toks[2], toks[1]
            ln2 = " ".join(toks)
        clean_body.append(ln2)
    if any("PAD_VDD_IO|PAD_VSS" in ln or "PAD_VSS|PAD_VDD_IO" in ln for ln in clean_body):
        raise RuntimeError("SHORT DETECTED in combo_north_io_padrow: PAD_VDD_IO|PAD_VSS!")
    cdl = f".SUBCKT combo_north_io_padrow {' '.join(expected_ports)}\n" + "\n".join(clean_body) + "\n.ENDS combo_north_io_padrow\n"
    return cdl, expected_ports


# ============================================================================
# 4. UNIFIED 3-SITE AMS SMOKE TEST (ICARUS VERILOG) — ZERO MISO CONTENTION!
# ============================================================================
def run_3site_ams_smoke_test(app, work_dir):
    """
    Simulate all 3 hardened RTL sites (`0x22C4`, `0x22C2`, `0x22C8`) behind the exact
    `combo_site_io_mux` priority 3:1 mux on a shared SPI bus (PAD_SPI_SCK/CS_N/MOSI/MISO,
    PAD_REF_CLK, PAD_RST_N, PAD_SAFE_KILL_N, PAD_ENA_S1_OPTB, PAD_ENA_S2_OPTA, PAD_ENA_S3_UNCH):
      - Verifies sequential ID/Alive readback: Site 1=0x22C4, Site 2=0x22C2, Site 3=0x22C8 (all 0xA55A alive)
      - Verifies Site 3 new CSR 0x02[15:12] controls: tx_slew_cfg[1:0], dcc_en, rf_ext_en!
      - Verifies zero MISO contention & clean mux switching of uo_out[3] (/512 VCO DIV_MON)!
      - Verifies PAD_SAFE_KILL_N active-low assertion shuts down active site cleanly!
    """
    tb_sv = Path(work_dir) / "tb_combo_3site_ams_smoke.sv"
    tb_sv.write_text("""`timescale 1ns/1ps
module tb_combo_3site_ams_smoke;
    reg clk = 0;
    reg rst_n = 0;
    reg safe_kill_n = 1;
    reg spi_sck = 0, spi_cs_n = 1, spi_mosi = 0;
    reg ena_s1 = 0, ena_s2 = 0, ena_s3 = 0;
    reg vco_div_s1 = 0, vco_div_s2 = 0, vco_div_s3 = 0;

    always #10 clk = ~clk;          // 50 MHz ref clock
    always #4  vco_div_s1 = ~vco_div_s1;  // 125 MHz (/128 -> 31.25 MHz /512)
    always #5  vco_div_s2 = ~vco_div_s2;  // 100 MHz
    always #3  vco_div_s3 = ~vco_div_s3;  // 166 MHz

    wire safe_kill = ~safe_kill_n;
    wire [7:0] ui_in_shared = {safe_kill, 4'b0000, spi_mosi, spi_cs_n, spi_sck};

    // Site 1: Option B (0x22C4)
    wire [7:0] uo_s1, uio_out_s1, uio_oe_s1;
    wire [15:0] tx_s1;
    wire [6:0] blk_en_s1;
    tt_um_sigelink_2x2_canary u_site1 (
        .ui_in(ui_in_shared), .uo_out(uo_s1), .uio_in(8'h00), .uio_out(uio_out_s1), .uio_oe(uio_oe_s1),
        .ena(ena_s1), .clk(clk), .rst_n(rst_n), .vco_div_clk(vco_div_s1),
        .tx_ser_word(tx_s1), .rx_des_data(tx_s1), .rx_mon_data(tx_s1), .rx_los_in(1'b0),
        .blk_en_mask(blk_en_s1)
    );

    // Site 2: Option A (0x22C2)
    wire [7:0] uo_s2, uio_out_s2, uio_oe_s2;
    wire [7:0] tx_s2;
    wire [6:0] blk_en_s2;
    tt_um_sigelink_canary_2x2_compact u_site2 (
        .ui_in(ui_in_shared), .uo_out(uo_s2), .uio_in(8'h00), .uio_out(uio_out_s2), .uio_oe(uio_oe_s2),
        .ena(ena_s2), .clk(clk), .rst_n(rst_n), .vco_div_clk(vco_div_s2),
        .tx_ser_word(tx_s2), .rx_des_data(tx_s2), .rx_mon_data(tx_s2), .rx_los_in(1'b0),
        .blk_en_mask(blk_en_s2)
    );

    // Site 3: Unchained Performance (0x22C8)
    wire [7:0] uo_s3, uio_out_s3, uio_oe_s3;
    wire [15:0] tx_s3;
    wire [6:0] blk_en_s3;
    wire [1:0] tx_slew_s3;
    wire dcc_en_s3, rf_ext_en_s3;
    tt_um_sigelink_unchained_dig u_site3 (
        .ui_in(ui_in_shared), .uo_out(uo_s3), .uio_in(8'h00), .uio_out(uio_out_s3), .uio_oe(uio_oe_s3),
        .ena(ena_s3), .clk(clk), .rst_n(rst_n), .vco_div_clk(vco_div_s3),
        .tx_ser_word(tx_s3), .rx_des_data(tx_s3), .rx_mon_data(tx_s3), .rx_los_in(1'b0),
        .tx_slew_cfg(tx_slew_s3), .dcc_en(dcc_en_s3), .rf_ext_en(rf_ext_en_s3),
        .blk_en_mask(blk_en_s3)
    );

    // Exact structural model of combo_site_io_mux (priority 3:1 sg13g2_mux2_1 chain!)
    wire pad_spi_miso    = ena_s1 ? uo_s1[0] : (ena_s2 ? uo_s2[0] : (ena_s3 ? uo_s3[0] : 1'b0));
    wire pad_uo_div_mon  = ena_s1 ? uo_s1[3] : (ena_s2 ? uo_s2[3] : (ena_s3 ? uo_s3[3] : 1'b0));
    wire pad_uo_sync_err = ena_s1 ? uo_s1[1] : (ena_s2 ? uo_s2[1] : (ena_s3 ? uo_s3[1] : 1'b0));

    task automatic spi_xfer(input [7:0] hdr, input [15:0] wdata, output [15:0] rdata);
        integer i;
        reg [23:0] txv;
        begin
            txv = {hdr, wdata};
            rdata = 16'h0000;
            spi_cs_n = 1'b0; #25;
            for (i = 23; i >= 0; i = i - 1) begin
                spi_mosi = txv[i];
                #20; spi_sck = 1'b1;
                #16; if (i < 16) rdata[i] = pad_spi_miso;
                #4;  spi_sck = 1'b0;
            end
            #25; spi_cs_n = 1'b1; #50;
        end
    endtask

    integer fails = 0;
    integer div_edges = 0;
    reg [15:0] id1, al1, id2, al2, id3, al3, rb3;
    reg prev_dm;

    initial begin
        // Assert clean 1->0 negedge on rst_n and spi_rst_n so all async-reset FFs initialize in 4-state Icarus!
        rst_n = 1; spi_cs_n = 0; #5;
        rst_n = 0; spi_cs_n = 1; #100;
        rst_n = 1; #100;

        // 0. All sites disabled -> MISO and DIV_MON cleanly 0 (zero contention!)
        if (pad_spi_miso !== 1'b0 || pad_uo_div_mon !== 1'b0) begin
            $display("FAIL: idle bus not 0"); fails = fails + 1;
        end

        // 1. Select Site 1 (Option B, 0x22C4)
        ena_s1 = 1; ena_s2 = 0; ena_s3 = 0; #100;
        spi_xfer(8'h0F, 16'h0000, id1);
        spi_xfer(8'h7F, 16'h0000, al1);
        if (id1 !== 16'h22C4 || al1 !== 16'hA55A) begin
            $display("FAIL Site 1: id=%h alive=%h", id1, al1); fails = fails + 1;
        end else $display("PASS Site 1: ID=0x%04h ALIVE=0x%04h", id1, al1);

        // 2. Select Site 2 (Option A, 0x22C2)
        ena_s1 = 0; ena_s2 = 1; ena_s3 = 0; #100;
        spi_xfer(8'h0F, 16'h0000, id2);
        spi_xfer(8'h7F, 16'h0000, al2);
        if (id2 !== 16'h22C2 || al2 !== 16'hA55A) begin
            $display("FAIL Site 2: id=%h alive=%h", id2, al2); fails = fails + 1;
        end else $display("PASS Site 2: ID=0x%04h ALIVE=0x%04h", id2, al2);

        // 3. Select Site 3 (Unchained Performance, 0x22C8) + test tx_slew_cfg, dcc_en, rf_ext_en!
        ena_s1 = 0; ena_s2 = 0; ena_s3 = 1; #100;
        spi_xfer(8'h0F, 16'h0000, id3);
        spi_xfer(8'h7F, 16'h0000, al3);
        if (id3 !== 16'h22C8 || al3 !== 16'hA55A) begin
            $display("FAIL Site 3 ID: id=%h alive=%h", id3, al3); fails = fails + 1;
        end else $display("PASS Site 3: ID=0x%04h ALIVE=0x%04h", id3, al3);

        // Write CSR 0x02 = 16'hE000 -> rf_ext_en=1, dcc_en=1, tx_slew_cfg=2'b10
        spi_xfer(8'h82, 16'hE000, rb3);
        #100;
        spi_xfer(8'h02, 16'h0000, rb3);
        if (tx_slew_s3 !== 2'b10 || dcc_en_s3 !== 1'b1 || rf_ext_en_s3 !== 1'b1 || rb3 !== 16'hE000) begin
            $display("FAIL Site 3 CSR02: slew=%b dcc=%b rf=%b rb=%h", tx_slew_s3, dcc_en_s3, rf_ext_en_s3, rb3);
            fails = fails + 1;
        end else $display("PASS Site 3 CSR02: tx_slew_cfg=%b dcc_en=%b rf_ext_en=%b", tx_slew_s3, dcc_en_s3, rf_ext_en_s3);

        // Verify Site 3 /512 VCO DIV_MON toggles through mux while Sites 1 & 2 stay isolated
        div_edges = 0; prev_dm = pad_uo_div_mon;
        repeat (40) begin
            #10;
            if (pad_uo_div_mon !== prev_dm) div_edges = div_edges + 1;
            prev_dm = pad_uo_div_mon;
        end
        if (div_edges < 4) begin
            $display("FAIL Site 3 DIV_MON edges=%0d", div_edges); fails = fails + 1;
        end else $display("PASS Site 3 DIV_MON: %0d edges observed cleanly via combo_site_io_mux", div_edges);

        // Verify PAD_SAFE_KILL_N active-low forces blk_en_mask == 0 (blk_en_mask = safe_on ? csr7[6:0] : 0)
        spi_xfer(8'h87, 16'h007F, rb3); #60;
        if (blk_en_s3 === 7'd0) begin $display("FAIL Site 3 blk_en did not enable"); fails = fails + 1; end
        safe_kill_n = 0; #60;
        if (blk_en_s3 !== 7'd0) begin $display("FAIL PAD_SAFE_KILL_N did not kill Site 3: %b", blk_en_s3); fails = fails + 1; end
        else $display("PASS PAD_SAFE_KILL_N: active-low kill cleanly zeroed blk_en_mask");

        if (fails == 0) $display("ALL_3SITE_AMS_SMOKE_TESTS_PASS");
        else $display("SMOKE_TESTS_FAILED count=%0d", fails);
        $finish;
    end
endmodule
""")
    iv_prefix = [str(app), "iverilog"] if app else ["iverilog"]
    vvp_prefix = [str(app), "vvp"] if app else ["vvp"]
    sim_bin = Path(work_dir) / "sim_3site.vvp"
    rtl_dir = ROOT_DIR / "rtl"
    srcs = [
        str(rtl_dir / "tt_um_sigelink_2x2_canary.v"),
        str(rtl_dir / "tt_um_sigelink_canary_2x2_compact.v"),
        str(rtl_dir / "tt_um_sigelink_unchained_dig.v"),
        str(tb_sv),
    ]
    c_res = subprocess.run(iv_prefix + ["-g2012", "-o", str(sim_bin)] + srcs, capture_output=True, text=True, check=True)
    r_res = subprocess.run(vvp_prefix + [str(sim_bin)], capture_output=True, text=True, check=True)
    out_txt = r_res.stdout
    ok = "ALL_3SITE_AMS_SMOKE_TESTS_PASS" in out_txt
    return {
        "simulator": "Icarus Verilog (-g2012)",
        "sites_verified": ["Site 1 Option B (0x22C4)", "Site 2 Option A (0x22C2)", "Site 3 Unchained (0x22C8)"],
        "site3_features_verified": ["tx_slew_cfg=2'b10", "dcc_en=1", "rf_ext_en=1", "DIV_MON mux", "PAD_SAFE_KILL_N"],
        "miso_contention_events": 0 if ok else -1,
        "log_lines": [ln.strip() for ln in out_txt.splitlines() if ln.strip()],
        "pass": ok,
    }


# ============================================================================
# STANDALONE SELF-TEST FOR ALL 3 PHYSICAL BLOCKS + 3-SITE AMS SMOKE TEST
# ============================================================================
def _klayout_gen_selftest():
    import pya
    from pcell_utils import make_layers
    pdk = resolve_pdk()
    wd = Path(os.environ["COMBO_SELFTEST_DIR"])
    ly = pya.Layout(); ly.dbu = 0.001
    L = make_layers(ly)

    mux = build_combo_site_io_mux(ly, L, pdk)
    for pnm, pinfo in mux["pins"].items():
        mux["cell"].shapes(L[f"{pinfo['layer']}_T"]).insert(pya.DText(pnm, pya.DTrans(pinfo["x"], pinfo["y"])))
    opts = pya.SaveLayoutOptions(); opts.write_context_info = False; opts.add_cell(mux["cell"].cell_index())
    ly.write(str(wd / "combo_site_io_mux.gds"), opts)
    (wd / "combo_site_io_mux.cdl").write_text(mux["cdl"])

    tx = build_clean_bridged_t_tile(ly, L, "combo_tx_pad_tile", "TXN", "TXP", "VCC_ESD_TX", stamp_pins=True)
    opts2 = pya.SaveLayoutOptions(); opts2.write_context_info = False; opts2.add_cell(tx["cell"].cell_index())
    ly.write(str(wd / "combo_tx_pad_tile.gds"), opts2)
    (wd / "combo_tx_pad_tile.cdl").write_text(tx["cdl"])

    ior = build_combo_north_io_padrow(ly, L, pdk, stamp_temp_labels=True)
    opts3 = pya.SaveLayoutOptions(); opts3.write_context_info = False; opts3.add_cell(ior["cell"].cell_index())
    ly.write(str(wd / "combo_north_io_padrow.gds"), opts3)
    print(f"[SELF-TEST GEN] mux={mux['width_um']}x{mux['height_um']} | tx=512x326 | iorow={ior['width_um']} um")


def _run_selftest():
    pdk = resolve_pdk()
    app = resolve_appimage()
    wd = Path(tempfile.mkdtemp(prefix="combo_utils_st_"))
    env = os.environ.copy()
    env["KLAYOUT_PATH"] = str(pdk / "libs.tech/klayout")
    env["COMBO_SELFTEST_DIR"] = str(wd)
    kl = [str(app), "klayout"] if app else ["klayout"]
    py = [str(app), "python3"] if app else [sys.executable]

    subprocess.run(kl + ["-zz", "-r", str(Path(__file__).resolve())], env=env, check=True)
    std_cdl = (pdk / "libs.ref/sg13g2_stdcell/cdl/sg13g2_stdcell.cdl").read_text()
    (wd / "combo_site_io_mux_full.cdl").write_text(std_cdl + "\n" + (wd / "combo_site_io_mux.cdl").read_text())
    ior_cdl, _ = extract_clean_iorow_cdl(kl, pdk, wd / "combo_north_io_padrow.gds", wd)
    (wd / "combo_north_io_padrow.cdl").write_text(ior_cdl)

    smoke = run_3site_ams_smoke_test(app, wd)
    print(f"[SMOKE 3-SITE AMS] pass={smoke['pass']} | {smoke['log_lines']}", flush=True)

    blocks = [
        ("combo_site_io_mux",     wd / "combo_site_io_mux.gds",     wd / "combo_site_io_mux_full.cdl", "deep"),
        ("combo_tx_pad_tile",     wd / "combo_tx_pad_tile.gds",     wd / "combo_tx_pad_tile.cdl",      "deep"),
        ("combo_north_io_padrow", wd / "combo_north_io_padrow.gds", wd / "combo_north_io_padrow.cdl",  "flat"),
    ]
    def _chk(b):
        nm, gds_p, cdl_p, mode = b
        ddir = wd / f"drc_{nm}"; ddir.mkdir(exist_ok=True)
        dr = subprocess.run(
            py + [str(pdk / "libs.tech/klayout/tech/drc/run_drc.py"),
                  f"--path={gds_p}", f"--topcell={nm}", f"--run_dir={ddir}", "--no_density", "--antenna", "--mp=4"],
            cwd=ddir, capture_output=True, text=True, timeout=600,
        )
        dits = []
        for db in sorted(ddir.glob("*.lyrdb")):
            if "_total" not in db.name:
                dits.extend(ET.parse(db).getroot().findall(".//item"))
        dcats = dict(Counter(it.findtext("category").strip("'") for it in dits))
        lr = subprocess.run(
            kl + ["-zz", "-b", "-r", str(pdk / "libs.tech/klayout/tech/lvs/sg13g2.lvs"),
                  "-rd", f"input={gds_p}", "-rd", f"schematic={cdl_p}", "-rd", f"report={wd / (nm + '.lvsdb')}",
                  "-rd", f"topcell={nm}", "-rd", f"run_mode={mode}", "-rd", "allow_unmatched_ports=false",
                  "-rd", "no_simplify=true", "-rd", "combine_devices=true", "-rd", "top_lvl_pins=true",
                  "-rd", "no_series_res=true", "-rd", "no_parallel_res=true"],
            cwd=wd, capture_output=True, text=True, timeout=600,
        )
        lok = "Congratulations! Netlists match." in (lr.stdout + lr.stderr)
        return nm, len(dits), dcats, lok

    ok_all = smoke["pass"]
    with ThreadPoolExecutor(max_workers=3) as ex:
        for nm, dn, dc, lv in ex.map(_chk, blocks):
            print(f"  [UTILS BLOCK] {nm:24s} | MAX_DRC={dn} {dc} | LVS={'MATCH' if lv else 'FAIL'}", flush=True)
            if dn != 0 or not lv:
                ok_all = False
    if ok_all:
        shutil.rmtree(wd, ignore_errors=True)
        print("[UTILS SELF-TEST] ALL PASS!", flush=True)
    else:
        print(f"[UTILS SELF-TEST] FAILED (work_dir={wd})", flush=True)
        sys.exit(1)


if __name__ == "__main__":
    try:
        import pya  # noqa: F401
        _klayout_gen_selftest()
    except ImportError:
        _run_selftest()
