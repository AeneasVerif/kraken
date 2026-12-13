#!/usr/bin/env python3
"""
SiGeLink-Ultra OpenMPW 2x2mm Combo — Site 4 First-Silicon Calibration & ESD TLP Coupons (IHP SG13G2).

Builds 7 compact, 100 um probe-ready (55.8 um octagonal bondpad) characterization coupons:
  1. cal_gsg_open      : 100 um G-S-G open de-embedding standard (TM2 open stub)
  2. cal_gsg_short     : 100 um G-S-G short de-embedding standard (TM1/TM2 ground plane)
  3. cal_gsg_thru      : 2x facing 100 um G-S-G pads + 150 um 50-ohm TM2 CPW over TM1 shield
  4. cal_tm1_ind_clean : Exact 69.4 um 2-turn diff TM1 canary spiral (0 TM2, 15 um NoMetFiller)
  5. cal_tm1_ind_ovtm2 : Identical 69.4 um TM1 spiral + grounded overhead TM2 straps (w=10u, p=40u)
  6. cal_tm2_ind_vco   : Standalone TM2 inductor3 VCO coil (w=5u, s=2.1u, d=71u, nr_r=2, 15 um halo)
  7. cal_esd_tlp_pad   : Destructive ESD TLP coupon (55.8 um RF pad + Bridged-T inductor3 +
                         diodevdd/vss_2kv + 24u 35-ohm rppd + secondary CDM diodes +
                         esd_rc_rail_clamp_v5 + nmoscl_4 on dedicated TLP_PAD/TLP_VDD/TLP_VSS pads)

Signoff gates per coupon and combined top cell `combo_site4_coupons`:
  - Full IHP `sg13g2_maximal` DRC (`run_drc.py --no_density --antenna`): 0 violations
  - Ultra-strict Flat LVS (`no_simplify=true, allow_unmatched_ports=false, no_series_res=true,
    no_parallel_res=true, combine_devices=true`): MATCH for all device-bearing coupons & combined top.
"""
import hashlib
import json
import os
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

TOP_NAME = "combo_site4_coupons"


def _inside_klayout():
    try:
        import pya  # noqa: F401
        return True
    except ImportError:
        return False


def _sha256(path):
    h = hashlib.sha256()
    with open(path, "rb") as fp:
        for chunk in iter(lambda: fp.read(65536), b""):
            h.update(chunk)
    return h.hexdigest()


def _portable_rel(path):
    p = Path(path).resolve()
    try:
        return str(p.relative_to(ROOT_DIR))
    except ValueError:
        return p.name


def _resolve_pdk():
    pdk_env = os.environ.get("PDK_ROOT", str(Path.home() / ".local/eda/pdks"))
    p = Path(pdk_env)
    return p if (p / "libs.tech").is_dir() else (p / "ihp-sg13g2")


def _resolve_appimage():
    env_app = os.environ.get("LIBRELANE_APPIMAGE") or os.environ.get("LIBRELANE_DEVSHELL")
    if env_app and Path(env_app).is_file():
        return Path(env_app)
    cand = Path.home() / ".local/eda/librelane-devshell-x86_64.AppImage"
    if cand.is_file():
        return cand
    return None


# ============================================================================
# SHARED HELPER PRIMITIVES FOR SITE 4 COUPONS
# ============================================================================
def _add_gnd_ptap_stack(cell, L, gx, gy):
    """Direct raw ptap (pwell->VSS) stacked cleanly up to TM2, placed >= 15 um from any bondpad."""
    from pcell_utils import g5, add_raw_ptap, draw_via_array, draw_topvia1, draw_topvia2
    gx, gy = g5(gx), g5(gy)
    add_raw_ptap(cell, L, g5(gx - 1.0), g5(gy - 1.0), size=2.0)
    for l1, v, l2 in (("M1", "V1", "M2"), ("M2", "V2", "M3"), ("M3", "V3", "M4"), ("M4", "V4", "M5")):
        draw_via_array(cell, L, l1, v, l2, gx, gy, 3, 3)
    draw_topvia1(cell, L, gx, gy, 3, 3)
    draw_topvia2(cell, L, gx, gy, 2, 2)


def _draw_canary_tm1_spiral(cell, L, ox, oy):
    """Draw exact 69.4 um 2-turn center-tapped differential TM1 canary spiral (0 TM2, 1:1 openEMS)."""
    from pcell_utils import g5, rect
    tm1_rects = [
        # Outer loop
        (-34.7,  4.0,  -5.0,  8.0),
        (  5.0,  4.0,  34.7,  8.0),
        (-34.7,  4.0, -30.7, 73.4),
        ( 30.7,  4.0,  34.7, 73.4),
        (-34.7, 69.4,   5.1, 73.4),
        (  1.1, 63.2,   5.1, 73.4),
        (  7.5, 69.4,  34.7, 73.4),
        # Inner loop
        (-28.5, 10.2,  28.5, 14.2),
        (-28.5, 10.2, -24.5, 67.2),
        ( 24.5, 10.2,  28.5, 67.2),
        (-28.5, 63.2,  -1.5, 67.2),
        (  1.1, 63.2,  28.5, 67.2),
        # Symmetric center tap CT stub + LA / LB launch stubs
        ( -2.0, -1.0,   2.0, 10.5),
        ( -9.0, -3.5,  -5.0,  4.5),
        (  5.0, -3.5,   9.0,  4.5),
    ]
    for x1, y1, x2, y2 in tm1_rects:
        rect(cell, L["TM1"], ox + x1, oy + y1, ox + x2, oy + y2)

    # M5 underpass connecting Top-R outer (7.5..11.5, 69.4..73.4) to Top-L inner (-5.5..-1.5, 63.2..67.2)
    rect(cell, L["M5"], ox - 5.5, oy + 63.2, ox + 11.5, oy + 67.2)
    rect(cell, L["M5"], ox + 7.5, oy + 63.2, ox + 11.5, oy + 73.4)

    # Dense 4x4 TopVia1 arrays (0.42u @ 0.84u pitch, 0.53u enclosure)
    for bx, by in ((8.03, 69.93), (-4.97, 63.73)):
        for ix in range(4):
            for iy in range(4):
                vx = g5(ox + bx + ix * 0.84)
                vy = g5(oy + by + iy * 0.84)
                rect(cell, L["TV1"], vx, vy, vx + 0.42, vy + 0.42)


def _draw_topvia2_rect(cell, L, cx, cy, nx=2, ny=2):
    """Draw DRC-clean TopVia2 array (0.90u @ 1.96u pitch) with TM1/TM2 enc >= 0.55u."""
    from pcell_utils import draw_topvia2
    draw_topvia2(cell, L, cx, cy, nx, ny)


# ============================================================================
# BUILD ALL 7 SITE 4 CALIBRATION & ESD COUPONS INTO AN EXISTING LAYOUT
# ============================================================================
def build_site4_coupons(ly, L, stamp_cell_pins=False):
    """
    Create all 7 Site 4 coupon cells inside `ly` and return dict of coupon metadata:
      cal_gsg_open, cal_gsg_short, cal_gsg_thru,
      cal_tm1_ind_clean, cal_tm1_ind_ovtm2, cal_tm2_ind_vco, cal_esd_tlp_pad.
    All coordinates snapped to 5 nm; ZERO Pad.d1R, Pad.kR, LU.a, LU.b, Slt.c.*!
    """
    import pya
    from pcell_utils import (
        g5, rect, sym_rect, pin_lbl, add_via, sym_via,
        draw_via_array, draw_topvia1, draw_topvia2,
        place_mos, place_res, place_cmim, add_raw_ptap, add_raw_ntap, add_nofill_halo,
    )

    c_bp = ly.create_cell(
        "bondpad", "SG13_dev",
        {"diameter": "55.8u", "shape": "octagon", "stack": "nil", "addFillerEx": "t"},
    )
    c_ind3_tc  = ly.create_cell("inductor3", "SG13_dev", {"w": 4.0e-6, "s": 2.1e-6, "d": 42.36e-6, "nr_r": 2})
    c_ind3_vco = ly.create_cell("inductor3", "SG13_dev", {"w": 5.0e-6, "s": 2.1e-6, "d": 71.0e-6,  "nr_r": 2})
    c_evdd     = ly.create_cell("esd", "SG13_dev", {"model": "diodevdd_2kv"})
    c_evss     = ly.create_cell("esd", "SG13_dev", {"model": "diodevss_2kv"})
    c_ncl4     = ly.create_cell("esd", "SG13_dev", {"model": "nmoscl_4"})

    Y_PAD = 38.0  # Passiv Y=[12.2..63.8], TM2 Y=[10.1..65.9]
    out = {}

    def _stamp_pin(cell, layer_key, pname, cx, cy, half=8.0):
        if not stamp_cell_pins:
            return
        pin_lbl(cell, L[layer_key], L[f"{layer_key}_P"], L[f"{layer_key}_T"],
                pname, cx - half, cy - half, cx + half, cy + half)

    # -------------------------------------------------------------------------
    # 1. cal_gsg_open: 100 um 3-pad G-S-G open de-embedding stub
    # -------------------------------------------------------------------------
    c_op = ly.create_cell("cal_gsg_open")
    for px in (-100.0, 0.0, 100.0):
        c_op.insert(pya.DCellInstArray(c_bp, pya.DTrans(pya.DVector(px, Y_PAD))))
    # Open S launch stub (8 um TM2, Y=62..80) + G arms & TM2/TM1 return bridge at Y=94..102 (14 um clear of S!)
    rect(c_op, L["TM2"],   -4.0, 62.0,   4.0,  80.0)
    rect(c_op, L["TM2"], -104.0, 62.0, -96.0, 102.0)
    rect(c_op, L["TM2"],   96.0, 62.0, 104.0, 102.0)
    rect(c_op, L["TM2"], -104.0, 94.0, 104.0, 102.0)
    rect(c_op, L["TM1"], -104.0, 94.0, 104.0, 102.0)
    _draw_topvia2_rect(c_op, L, -100.0, 98.0, 2, 2)
    _draw_topvia2_rect(c_op, L,  100.0, 98.0, 2, 2)
    add_nofill_halo(c_op, L, -142.0, 0.0, 142.0, 118.0, all_metals=True)
    _stamp_pin(c_op, "TM2", "PAD_S", 0.0, Y_PAD)
    _stamp_pin(c_op, "TM2", "VSS", -100.0, Y_PAD)
    bb = c_op.dbbox()
    out["cal_gsg_open"] = {
        "name": "cal_gsg_open", "cell": c_op, "has_devices": False, "lvs_mode": None,
        "width_um": round(bb.width(), 3), "height_um": round(bb.height(), 3),
        "pad_pitch_um": 100.0, "pad_pattern": "GSG",
        "sig_pads": [("PAD_CAL_OPEN", 0.0, Y_PAD)], "gnd_pt": (0.0, 98.0),
        "ports": [], "cdl": "",
    }

    # -------------------------------------------------------------------------
    # 2. cal_gsg_short: 100 um 3-pad G-S-G shorted cleanly to TM1/TM2 ground plane
    # -------------------------------------------------------------------------
    c_sh = ly.create_cell("cal_gsg_short")
    for px in (-100.0, 0.0, 100.0):
        c_sh.insert(pya.DCellInstArray(c_bp, pya.DTrans(pya.DVector(px, Y_PAD))))
        rect(c_sh, L["TM2"], px - 4.0, 62.0, px + 4.0, 102.0)
    # 20 um wide (< 30 um Slt.c.TM1/TM2!) solid TM1 + TM2 ground shorting plane at Y=82..102
    rect(c_sh, L["TM2"], -104.0, 82.0, 104.0, 102.0)
    rect(c_sh, L["TM1"], -104.0, 82.0, 104.0, 102.0)
    for vx in (-100.0, -50.0, 0.0, 50.0, 100.0):
        _draw_topvia2_rect(c_sh, L, vx, 92.0, 3, 3)
    add_nofill_halo(c_sh, L, -142.0, 0.0, 142.0, 118.0, all_metals=True)
    _stamp_pin(c_sh, "TM2", "VSS", 0.0, 92.0)
    bb = c_sh.dbbox()
    out["cal_gsg_short"] = {
        "name": "cal_gsg_short", "cell": c_sh, "has_devices": False, "lvs_mode": None,
        "width_um": round(bb.width(), 3), "height_um": round(bb.height(), 3),
        "pad_pitch_um": 100.0, "pad_pattern": "GSG",
        "sig_pads": [], "gnd_pt": (0.0, 92.0),
        "ports": [], "cdl": "",
    }

    # -------------------------------------------------------------------------
    # 3. cal_gsg_thru: 2x facing 100 um G-S-G + 150 um 50-ohm TM2 CPW over TM1 shield
    # -------------------------------------------------------------------------
    # South pads @ Y=38.0 (TM2 top=65.9), North pads @ Y=260.0 (TM2 bot=232.1)
    # Exact 150.0 um uniform 50-ohm CPW section: Y=[74.0..224.0] (8.1 um > 5.0 um TM2.bR from S bondpads!)
    # Signal w=3.2u (X=-1.6..+1.6), gap=6.4u, lateral TM2 GND rails w=6.0u (X=+-8.0..+-14.0),
    # TM1 ground shield w=28.0u (X=-14.0..+14.0 < 30.0u Slt.c.TM1!) stitched with 1x2 TopVia2 at X=+-11.0!
    c_th = ly.create_cell("cal_gsg_thru")
    Y_PAD_N = 260.0
    for py in (Y_PAD, Y_PAD_N):
        for px in (-100.0, 0.0, 100.0):
            c_th.insert(pya.DCellInstArray(c_bp, pya.DTrans(pya.DVector(px, py))))
    # Straight 3.2 um 50-ohm TM2 signal conductor between facing S pads
    rect(c_th, L["TM2"], -1.6, Y_PAD, 1.6, Y_PAD_N)
    # Lateral 6.0 um TM2 coplanar ground rails + 28.0 um TM1 ground shield across exact 150.0 um CPW
    rect(c_th, L["TM2"], -14.0, 74.0,  -8.0, 224.0)
    rect(c_th, L["TM2"],   8.0, 74.0,  14.0, 224.0)
    rect(c_th, L["TM1"], -14.0, 74.0,  14.0, 224.0)
    for vy in (78.0, 102.0, 126.0, 149.0, 172.0, 196.0, 220.0):
        _draw_topvia2_rect(c_th, L, -11.0, vy, 1, 2)
        _draw_topvia2_rect(c_th, L,  11.0, vy, 1, 2)
    # Transverse TM2 arms tying lateral coplanar rails to all 4 outer G pads (>= 8.1 um clear of S bondpads!)
    for sx in (-1, 1):
        gx = sx * 100.0
        rect(c_th, L["TM2"], gx - 4.0, Y_PAD,   gx + 4.0, 82.0)
        rect(c_th, L["TM2"], gx - 4.0, 216.0,   gx + 4.0, Y_PAD_N)
        if sx < 0:
            rect(c_th, L["TM2"], -104.0, 74.0,  -8.0, 82.0)
            rect(c_th, L["TM2"], -104.0, 216.0, -8.0, 224.0)
        else:
            rect(c_th, L["TM2"],    8.0, 74.0, 104.0, 82.0)
            rect(c_th, L["TM2"],    8.0, 216.0, 104.0, 224.0)
    add_nofill_halo(c_th, L, -142.0, 0.0, 142.0, 298.0, all_metals=True)
    _stamp_pin(c_th, "TM2", "PAD_S", 0.0, Y_PAD)
    _stamp_pin(c_th, "TM2", "VSS", -100.0, Y_PAD)
    bb = c_th.dbbox()
    out["cal_gsg_thru"] = {
        "name": "cal_gsg_thru", "cell": c_th, "has_devices": False, "lvs_mode": None,
        "width_um": round(bb.width(), 3), "height_um": round(bb.height(), 3),
        "pad_pitch_um": 100.0, "pad_pattern": "2x_facing_GSG",
        "cpw_length_um": 150.0, "cpw_tm2_w_um": 3.2, "cpw_gap_um": 6.4, "cpw_tm1_shield_w_um": 28.0,
        "sig_pads": [("PAD_CAL_THRU", 0.0, Y_PAD)], "gnd_pt": (-100.0, 78.0),
        "ports": [], "cdl": "",
    }

    # -------------------------------------------------------------------------
    # 4 & 5. cal_tm1_ind_clean & cal_tm1_ind_ovtm2 (Exact 69.4 um TM1 canary spiral!)
    # -------------------------------------------------------------------------
    def _build_tm1_canary_coupon(cname, with_ovtm2=False):
        c = ly.create_cell(cname)
        for px in (-150.0, -50.0, 50.0, 150.0):
            c.insert(pya.DCellInstArray(c_bp, pya.DTrans(pya.DVector(px, Y_PAD))))

        # Spiral origin at (0.0, 120.0) -> TM1 OD = 69.4 um spanning X=[-34.7..+34.7], Y=[124.0..193.4]
        _draw_canary_tm1_spiral(c, L, 0.0, 120.0)

        # Differential LA (-9..-5, 116.5) & LB (+5..+9, 116.5) routed on TM1 OUTSIDE 15 um halo to X=+-50, Y=84
        # Strictly ZERO TM2 inside spiral + 15 um halo (X=[-49.7..+49.7], Y=[101.5..208.4])!
        sym_rect(c, L["TM1"],  -9.0, 82.0,  -5.0, 118.0)
        sym_rect(c, L["TM1"], -54.0, 82.0,  -5.0,  86.0)
        _draw_topvia2_rect(c, L, -50.0, 84.0, 2, 2)
        _draw_topvia2_rect(c, L,  50.0, 84.0, 2, 2)
        # Straight 8.0 um TM2 launch from S pads (Y=38..87, 14.5 um south of spiral halo Y=101.5!)
        sym_rect(c, L["TM2"], -54.0, Y_PAD, -46.0, 87.0)

        # Outer GSSG ground frame at X=+-150 (Y=38..224) + top bar at Y=216..224 (strictly outside halo!)
        sym_rect(c, L["TM2"], -154.0, Y_PAD, -146.0, 224.0)
        if with_ovtm2:
            # Grounded TT shuttle overhead TM2 straps: w=10.0u, pitch=40.0u at X=-40, 0, +40 (Y=96..224)
            # Tied at BOTH north (Y=216..224) and south (Y=96..102 -> 9.0 um > 5.0 um clear of S TM2 @ Y<=87!)
            # directly to the outer G_left/G_right TM2 ground rails!
            rect(c, L["TM2"], -154.0, 216.0, 154.0, 224.0)
            rect(c, L["TM2"], -154.0,  96.0, 154.0, 102.0)
            for cx_st in (-40.0, 0.0, 40.0):
                rect(c, L["TM2"], cx_st - 5.0, 96.0, cx_st + 5.0, 224.0)
        else:
            # Strictly ZERO TM2 above spiral! Close top ground bridge on TM1 at Y=216..224 (outside halo!)
            rect(c, L["TM1"], -154.0, 216.0, 154.0, 224.0)
            _draw_topvia2_rect(c, L, -150.0, 220.0, 3, 2)
            _draw_topvia2_rect(c, L,  150.0, 220.0, 3, 2)

        # Explicit 15 um NoMetFiller + NF_ALL halo around spiral + pads (identical surroundings for A/B correlation!)
        add_nofill_halo(c, L, -49.7, 101.5, 49.7, 208.4, all_metals=True)
        add_nofill_halo(c, L, -192.0, 0.0, 192.0, 94.0, all_metals=True)
        _stamp_pin(c, "TM2", "PAD_S", -50.0, Y_PAD)
        _stamp_pin(c, "TM2", "VSS",  -150.0, Y_PAD)

        # Verify TM2 shape count inside spiral halo [-49.7..+49.7, 101.5..208.4]
        halo_r = pya.Region(pya.DBox(-49.7, 101.5, 49.7, 208.4).to_itype(ly.dbu))
        tm2_in_halo = (pya.Region(c.begin_shapes_rec(L["TM2"])) & halo_r).count()
        if not with_ovtm2:
            assert tm2_in_halo == 0, f"{cname} must have 0 TM2 in spiral halo, got {tm2_in_halo}"
        else:
            assert tm2_in_halo >= 3, f"{cname} must have overhead TM2 straps in halo, got {tm2_in_halo}"

        bb = c.dbbox()
        return {
            "name": cname, "cell": c, "has_devices": False, "lvs_mode": None,
            "width_um": round(bb.width(), 3), "height_um": round(bb.height(), 3),
            "pad_pitch_um": 100.0, "pad_pattern": "GSSG",
            "spiral_od_um": 69.4, "spiral_turns": 2, "tm2_shapes_in_halo": tm2_in_halo,
            "overhead_tm2_straps": ({"width_um": 10.0, "pitch_um": 40.0, "centers_x_um": [-40.0, 0.0, 40.0]} if with_ovtm2 else None),
            "sig_pads": [(f"PAD_{cname.upper()}", -50.0, Y_PAD)],
            "gnd_pt": (0.0, 220.0), "gnd_layer": ("TM2" if with_ovtm2 else "TM1"),
            "ports": [], "cdl": "",
        }

    out["cal_tm1_ind_clean"] = _build_tm1_canary_coupon("cal_tm1_ind_clean", with_ovtm2=False)
    out["cal_tm1_ind_ovtm2"] = _build_tm1_canary_coupon("cal_tm1_ind_ovtm2", with_ovtm2=True)

    # -------------------------------------------------------------------------
    # 6. cal_tm2_ind_vco: Standalone TM2 inductor3 VCO coil (w=5u, s=2.1u, d=71u, nr_r=2)
    # -------------------------------------------------------------------------
    c_vc = ly.create_cell("cal_tm2_ind_vco")
    for px in (-150.0, -50.0, 50.0, 150.0):
        c_vc.insert(pya.DCellInstArray(c_bp, pya.DTrans(pya.DVector(px, Y_PAD))))
    c_vc.insert(pya.DCellInstArray(c_ind3_vco, pya.DTrans(pya.DVector(0.0, 118.0))))
    vbb = c_ind3_vco.dbbox()
    add_nofill_halo(c_vc, L, vbb.left - 15.0, 118.0 + vbb.bottom - 15.0, vbb.right + 15.0, 118.0 + vbb.top + 15.0, all_metals=True)
    add_nofill_halo(c_vc, L, -192.0, 0.0, 192.0, 94.0, all_metals=True)
    # LA (-9.6..-4.6, 118 TM1) & LB (+4.6..+9.6, 118 TM1) -> S1/S2 pads (+-50, 38)
    sym_rect(c_vc, L["TM1"],  -9.6, 90.0,  -4.6, 118.0)
    sym_rect(c_vc, L["TM1"], -54.0, 90.0,  -4.6,  96.0)
    _draw_topvia2_rect(c_vc, L, -50.0, 93.0, 3, 2)
    _draw_topvia2_rect(c_vc, L,  50.0, 93.0, 3, 2)
    sym_rect(c_vc, L["TM2"], -54.0, Y_PAD, -46.0, 96.0)
    # Center tap LC (-2.5..+2.5, 118 TM2) -> M5 @ Y=104 -> G_left (-150, 104)
    rect(c_vc, L["TM2"], -2.5, 102.0, 2.5, 118.0)
    _draw_topvia2_rect(c_vc, L, 0.0, 104.0, 2, 2)
    draw_topvia1(c_vc, L, 0.0, 104.0, 3, 3)
    rect(c_vc, L["M5"], -152.0, 102.0, 2.0, 106.0)
    draw_topvia1(c_vc, L, -150.0, 104.0, 4, 3)
    _draw_topvia2_rect(c_vc, L, -150.0, 104.0, 3, 2)
    # Outer ground frame + top TM1 bridge + direct raw ptap substrate tie (76 um clear of bondpads!)
    sym_rect(c_vc, L["TM2"], -154.0, Y_PAD, -146.0, 296.0)
    rect(c_vc, L["TM1"], -154.0, 288.0, 154.0, 296.0)
    _draw_topvia2_rect(c_vc, L, -150.0, 292.0, 3, 2)
    _draw_topvia2_rect(c_vc, L,  150.0, 292.0, 3, 2)
    _add_gnd_ptap_stack(c_vc, L, -150.0, 140.0)
    _stamp_pin(c_vc, "TM2", "PAD_A", -50.0, Y_PAD)
    _stamp_pin(c_vc, "TM2", "PAD_B",  50.0, Y_PAD)
    _stamp_pin(c_vc, "TM1", "VSS",     0.0, 292.0, half=3.0)
    cdl_vc = (
        ".SUBCKT cal_tm2_ind_vco PAD_A PAD_B VSS\n"
        "L_VCO PAD_A VSS PAD_B VSS inductor3 w=5u s=2.097u d=71.026u nr_r=2\n"
        ".ENDS cal_tm2_ind_vco\n"
    )
    bb = c_vc.dbbox()
    out["cal_tm2_ind_vco"] = {
        "name": "cal_tm2_ind_vco", "cell": c_vc, "has_devices": True, "lvs_mode": "deep",
        "width_um": round(bb.width(), 3), "height_um": round(bb.height(), 3),
        "pad_pitch_um": 100.0, "pad_pattern": "GSSG",
        "pcell": {"cell": "inductor3", "w_um": 5.0, "s_um": 2.1, "d_um": 71.0, "nr_r": 2},
        "sig_pads": [("PAD_CAL_VCO_A", -50.0, Y_PAD), ("PAD_CAL_VCO_B", 50.0, Y_PAD)],
        "gnd_pt": (0.0, 292.0), "gnd_layer": "TM1",
        "ports": ["PAD_A", "PAD_B", "VSS"], "cdl": cdl_vc,
    }

    # -------------------------------------------------------------------------
    # 7. cal_esd_tlp_pad: Destructive Standalone ESD TLP Test Coupon!
    #    1x 55.8 um RF pad (TLP_PAD) + Bridged-T inductor3 (cap_cmim + rsil) +
    #    2x primary diodevdd/vss_2kv at LC + 24u 35-ohm rppd (w=24u, l=2.95u) +
    #    1x secondary CDM diodevdd/vss_2kv + full esd_rc_rail_clamp_v5 (4800u big-FET +
    #    rhigh 1u/72u + 6x 40u/10u HV-NMOS cap + HV inv) + nmoscl_4
    #    Wired to dedicated TLP_VSS (-100, 38), TLP_PAD (0, 38), TLP_VDD (+100, 38) pads!
    #    ZERO Pad.d1R (all Activ Y>=84 >= 20 um from Passiv!), ZERO LU.a (3 ntaps on Xmp_i!),
    #    ZERO Slt.c.TM1/TM2 (all straps <= 18 um!), ZERO Pad.kR!
    # -------------------------------------------------------------------------
    c_tlp = ly.create_cell("cal_esd_tlp_pad")
    for px in (-100.0, 0.0, 100.0):
        c_tlp.insert(pya.DCellInstArray(c_bp, pya.DTrans(pya.DVector(px, Y_PAD))))

    # 7a. Outer West TLP_VSS trunk (X=-186..-172) & East TLP_VDD trunk (X=+172..+186)
    #     TLP_VSS pad (-100, 38) exits WEST on TM2; TLP_VDD pad (+100, 38) exits EAST on TM2!
    for ml in (L["M1"], L["M2"], L["M3"], L["M4"], L["M5"], L["TM1"], L["TM2"]):
        rect(c_tlp, ml, -186.0, 28.0, -172.0, 326.0)  # West TLP_VSS rail (14 um < 30 um!)
    rect(c_tlp, L["TM2"], -186.0, 32.0, -112.0, 44.0)  # TLP_VSS pad -> West rail
    for vy in (38.0, 108.0, 170.0, 232.0, 316.0):
        add_via(ly, c_tlp, "Metal1", "TopMetal2", -179.0, vy, vn_c=6, vn_r=6, vt1_c=4, vt1_r=4, vt2_c=2, vt2_r=2)

    for ml in (L["M3"], L["M4"], L["M5"], L["TM1"], L["TM2"]):
        rect(c_tlp, ml, 172.0, 28.0, 186.0, 256.0)     # East TLP_VDD rail (14 um < 30 um!)
    rect(c_tlp, L["TM2"], 112.0, 32.0, 186.0, 44.0)    # TLP_VDD pad -> East rail
    for vy in (38.0, 108.0, 170.0, 249.0):
        add_via(ly, c_tlp, "Metal3", "TopMetal2", 179.0, vy, vn_c=6, vn_r=6, vt1_c=4, vt1_r=4, vt2_c=2, vt2_r=2)

    # North TLP_VDD TM1 bus (Y=244..254, 10 um wide) & North TLP_VSS bus (Y=316..326, 10 um wide)
    rect(c_tlp, L["TM1"], -168.0, 244.0, 186.0, 254.0)
    for ml in (L["M1"], L["M3"], L["M4"], L["M5"], L["TM1"]):
        rect(c_tlp, ml, -186.0, 316.0, 184.0, 326.0)

    # 7b. Bridged-T inductor3 (w=4u, s=2.1u, d=42.36u, nr_r=2) at (0.0, 114.0)
    c_tlp.insert(pya.DCellInstArray(c_ind3_tc, pya.DTrans(pya.DVector(0.0, 114.0))))
    # Straight 8.0 um TM2 feed from TLP_PAD (0, 38) into LA (-6.1, 88) -> 0.00 um IND crossing!
    rect(c_tlp, L["TM2"], -10.1, 60.0, -2.1, 91.0)
    _draw_topvia2_rect(c_tlp, L, -6.1, 88.0, 2, 2)
    rect(c_tlp, L["TM1"],  -8.1, 85.5, -4.1, 114.0)

    # Bridge: cap_cmim (3.2u x 3.2u) + rsil (4.0u x 1.2u) across LA - LB
    ci_b = place_cmim(ly, c_tlp, L, 3.2, 3.2, -26.0, 86.4)
    rect(c_tlp, L["TM1"], ci_b["PLUS"][0], 86.7, -4.1, 89.3)
    mcx = g5(0.5 * (ci_b["MINUS"][0] + ci_b["MINUS"][2]))
    rect(c_tlp, L["M5"], mcx - 1.2, 80.5, mcx + 1.2, ci_b["MINUS"][1] + 0.5)
    for l1, v, l2 in (("M4", "V4", "M5"), ("M3", "V3", "M4"), ("M2", "V2", "M3"), ("M1", "V1", "M2")):
        draw_via_array(c_tlp, L, l1, v, l2, mcx, 81.5, 3, 3)
    ri_b = place_res(ly, c_tlp, L, "rsil", 4.0, 1.2, g5(mcx - 2.0), 75.5)
    rect(c_tlp, L["M1"], ri_b["P2"][0], ri_b["P2"][1], ri_b["P2"][2], 82.2)
    rect(c_tlp, L["M1"], ri_b["P1"][0], 71.2, ri_b["P1"][2], ri_b["P1"][3])
    for l1, v, l2 in (("M1", "V1", "M2"), ("M2", "V2", "M3"), ("M3", "V3", "M4"), ("M4", "V4", "M5")):
        draw_via_array(c_tlp, L, l1, v, l2, mcx, 72.0, 3, 3)
    # Route M5 from rsil.P1 to LB (+6.1, 106.5) -> 4x4 TopVia1 into LB TM1
    rect(c_tlp, L["M5"], mcx - 1.2, 70.5, 8.1, 73.5)
    rect(c_tlp, L["M5"], 4.1, 70.5, 8.1, 108.5)
    rect(c_tlp, L["TM1"], 4.1, 104.0, 8.1, 114.0)
    draw_topvia1(c_tlp, L, 6.1, 106.5, 4, 4)

    # Center tap LC (TLP_CORE): drop south on TM2 to Y=101 (10 um > 5 um TM2.bR from LA feed @ Y<=91!)
    # Branch WEST to primary ESD diode bank (X=-98) AND EAST to 24u 35-ohm rppd (X=+82)!
    rect(c_tlp, L["TM2"], -2.0, 101.0, 2.0, 114.0)
    rect(c_tlp, L["TM2"], -102.0, 101.0, 86.0, 107.0)

    # 7c. Primary ESD Diode Bank on West (2x diodevdd_2kv @ X=-98 + 2x diodevss_2kv @ X=-78, Y=118 & 168)
    for y0 in (118.0, 168.0):
        c_tlp.insert(pya.DCellInstArray(c_evdd, pya.DTrans(pya.DVector(-98.0, y0))))
        c_tlp.insert(pya.DCellInstArray(c_evss, pya.DTrans(pya.DVector(-78.0, y0))))
        # PAD (TLP_CORE) M2->M3->TM2 HBM stack
        add_via(ly, c_tlp, "Metal2", "Metal3", -98.3, y0 + 18.0, vn_c=6, vn_r=10)
        add_via(ly, c_tlp, "Metal2", "Metal3", -78.3, y0 + 18.0, vn_c=6, vn_r=10)
        rect(c_tlp, L["M3"], -101.0, y0 + 12.0, -75.5, y0 + 24.0)
        add_via(ly, c_tlp, "Metal3", "TopMetal2", -98.5, y0 + 18.0, vn_c=8, vn_r=8, vt1_c=4, vt1_r=4, vt2_c=2, vt2_r=2)
        # VDD (TLP_VDD) strap -> TM1 trunk at X=-87.5
        rect(c_tlp, L["M2"], -91.0, y0 + 3.8, -84.0, y0 + 42.5)
        add_via(ly, c_tlp, "Metal2", "TopMetal1", -87.5, y0 + 8.0,  vn_c=6, vn_r=6, vt1_c=4, vt1_r=3)
        add_via(ly, c_tlp, "Metal1", "TopMetal1", -87.5, y0 + 40.5, vn_c=6, vn_r=6, vt1_c=4, vt1_r=3)
        rect(c_tlp, L["M1"], -91.0, y0 + 38.2, -67.5, y0 + 43.0)
        rect(c_tlp, L["M1"], -78.0, y0 + 35.7, -68.2, y0 + 43.0)
        # VSS (TLP_VSS) return -> vertical M1/M2 trunk at X=-110..-104
        rect(c_tlp, L["M1"], -110.0, y0 - 6.5, -65.0, y0 - 0.8)
        rect(c_tlp, L["M1"],  -98.0, y0 - 6.5, -88.3, y0 + 1.35)
        rect(c_tlp, L["M2"],  -71.0, y0 - 6.5, -65.0, y0 + 33.3)
        add_via(ly, c_tlp, "Metal1", "Metal2", -68.0, y0 - 3.6, vn_c=6, vn_r=6)
    rect(c_tlp, L["TM2"], -102.0, 101.0, -94.0, 192.0)  # Primary TLP_CORE TM2 trunk
    rect(c_tlp, L["TM1"],  -91.5, 120.0, -83.5, 254.0)  # Primary TLP_VDD TM1 trunk
    # Vertical M1/M2 VSS trunk for West ESD bank (Y=96..236 -> bridges WEST at Y=96..102 to West TLP_VSS wall, clear of nmoscl_4!)
    rect(c_tlp, L["M1"], -110.0, 96.0, -104.0, 236.0)
    rect(c_tlp, L["M2"], -110.0, 96.0, -104.0, 236.0)
    rect(c_tlp, L["M1"], -180.0, 96.0, -104.0, 102.0)
    rect(c_tlp, L["M2"], -180.0, 96.0, -104.0, 102.0)
    add_via(ly, c_tlp, "Metal1", "Metal2", -107.0, 114.0, vn_c=6, vn_r=6)
    add_via(ly, c_tlp, "Metal1", "Metal2", -107.0, 164.0, vn_c=6, vn_r=6)

    # 7d. Secondary 24u 35-ohm rppd (w=24u, l=2.95u) + Secondary CDM Clamp (1x diodevdd + 1x diodevss) on East!
    #     Placed at X=[70..108], strictly outside IND (X<=61.3) and clear of East Xm_big (X>=124)!
    r_sec = place_res(ly, c_tlp, L, "rppd", 24.0, 2.95, 70.0, 120.0)
    # P1 (bottom) -> TLP_CORE east TM2 branch @ (82.0, 104.0) via full-width M1/M3->TM2 stack
    rect(c_tlp, L["M1"], r_sec["P1"][0], 101.5, r_sec["P1"][2], r_sec["P1"][3])
    add_via(ly, c_tlp, "Metal1", "TopMetal2", 82.0, 104.0, vn_c=8, vn_r=6, vt1_c=4, vt1_r=3, vt2_c=2, vt2_r=2)
    # P2 (top, TLP_SEC) -> Secondary CDM diodes at (70.0, 152.0) & (90.0, 152.0)
    # Route M3 on LEFT channel (X=67..73) past VDD via @ (80.5, 160), then EAST across Y=166..176!
    y_cdm = 152.0
    c_tlp.insert(pya.DCellInstArray(c_evdd, pya.DTrans(pya.DVector(70.0, y_cdm))))
    c_tlp.insert(pya.DCellInstArray(c_evss, pya.DTrans(pya.DVector(90.0, y_cdm))))
    rect(c_tlp, L["M1"], r_sec["P2"][0], r_sec["P2"][1], r_sec["P2"][2], 134.0)
    add_via(ly, c_tlp, "Metal1", "Metal3", 71.0, 130.0, vn_c=6, vn_r=6)
    rect(c_tlp, L["M3"], 67.5, 127.0, 73.5, 176.0)
    rect(c_tlp, L["M3"], 67.5, 165.0, 93.0, 176.0)
    add_via(ly, c_tlp, "Metal2", "Metal3", 69.7, y_cdm + 18.0, vn_c=6, vn_r=10)
    add_via(ly, c_tlp, "Metal2", "Metal3", 89.7, y_cdm + 18.0, vn_c=6, vn_r=10)
    # Secondary CDM VDD -> North TLP_VDD TM1 bus @ Y=244..254
    rect(c_tlp, L["M2"], 77.0, y_cdm + 3.8, 84.0, y_cdm + 42.5)
    add_via(ly, c_tlp, "Metal2", "TopMetal1", 80.5, y_cdm + 8.0,  vn_c=6, vn_r=6, vt1_c=4, vt1_r=3)
    add_via(ly, c_tlp, "Metal1", "TopMetal1", 80.5, y_cdm + 40.5, vn_c=6, vn_r=6, vt1_c=4, vt1_r=3)
    rect(c_tlp, L["M1"], 77.0, y_cdm + 38.2, 100.5, y_cdm + 43.0)
    rect(c_tlp, L["M1"], 90.0, y_cdm + 35.7,  99.8, y_cdm + 43.0)
    rect(c_tlp, L["TM1"], 76.5, y_cdm + 6.0, 84.5, 254.0)
    # Secondary CDM VSS -> M1/M2 trunk at X=106..112 -> up to North TLP_VSS bus @ Y=316..326!
    rect(c_tlp, L["M1"], 68.0, y_cdm - 6.5, 112.0, y_cdm - 0.8)
    rect(c_tlp, L["M1"], 70.0, y_cdm - 6.5,  79.7, y_cdm + 1.35)
    rect(c_tlp, L["M2"], 97.0, y_cdm - 6.5, 103.0, y_cdm + 33.3)
    add_via(ly, c_tlp, "Metal1", "Metal2", 100.0, y_cdm - 3.6, vn_c=6, vn_r=6)
    rect(c_tlp, L["M1"], 106.0, 104.0, 112.0, 260.0)
    rect(c_tlp, L["M2"], 106.0, 104.0, 112.0, 260.0)
    add_via(ly, c_tlp, "Metal1", "Metal3", 109.0, 252.0, vn_c=6, vn_r=6)
    rect(c_tlp, L["M3"], 106.0, 248.0, 112.0, 322.0)

    # 7e. Full esd_rc_rail_clamp_v5: 24x Xm_big (sg13_hv_nmos w=200u l=0.6u ng=40 -> 4800u!)
    #     West flank: 12 rows @ X=-160..-120, Y=106..230; East flank: 12 rows @ X=+120..+160, Y=106..230!
    #     West buses: NGATE @ X=-167.0 (M3), VSS @ X=-163.2 (M3), VDD @ X=-116.5 (M3+TM1)
    #     East buses: NGATE @ X=+113.0 (M3), VSS @ X=+116.8 (M3), VDD @ X=+163.5 (M3+TM1)
    rect(c_tlp, L["M3"],  -167.8, 104.0, -166.2, 264.0)   # West NGATE M3
    rect(c_tlp, L["M3"],  -165.0,  96.0, -161.2, 322.0)   # West VSS M3
    rect(c_tlp, L["M3"],  -180.0,  96.0, -161.2, 100.0)   # Tie West VSS M3 to outer West rail
    rect(c_tlp, L["M3"],  -118.5, 100.0, -114.5, 252.0)   # West VDD M3
    rect(c_tlp, L["TM1"], -119.5, 100.0, -113.5, 254.0)   # West VDD TM1 -> North TLP_VDD
    for vy in (110.0, 170.0, 249.0):
        add_via(ly, c_tlp, "Metal3", "TopMetal1", -116.5, vy, vn_c=6, vn_r=6, vt1_c=3, vt1_r=3)

    rect(c_tlp, L["M3"],   113.0, 104.0,  114.6, 264.0)   # East NGATE M3 (2.4 um clear of East VSS @ 116.8!)
    rect(c_tlp, L["M3"],   116.0,  96.0,  119.8, 322.0)   # East VSS M3 -> North TLP_VSS bus @ Y=316..326!
    rect(c_tlp, L["M3"],   161.5, 100.0,  165.5, 252.0)   # East VDD M3
    rect(c_tlp, L["M3"],   161.5, 100.0,  180.0, 106.0)   # Tie East VDD M3 to outer East rail!
    rect(c_tlp, L["TM1"],  160.5, 100.0,  166.5, 254.0)   # East VDD TM1 -> North TLP_VDD
    for vy in (110.0, 170.0, 249.0):
        add_via(ly, c_tlp, "Metal3", "TopMetal1", 163.5, vy, vn_c=6, vn_r=6, vt1_c=3, vt1_r=3)

    for row in range(12):
        ry = g5(107.0 + row * 11.2)
        # West row (gate_side="left" -> gate at X ~ -160.7, S->-163.2, D->-116.5)
        iw = place_mos(ly, c_tlp, L, "nmosHV", 200.0, 0.60, 40, -160.0, ry, bus_w=0.60, gate_side="left")
        d_ty = g5(0.5 * (iw["D"][1] + iw["D"][3]))
        rect(c_tlp, L["M1"], iw["D"][0], iw["D"][1], -115.5, iw["D"][3])
        draw_via_array(c_tlp, L, "M1", "V1", "M2", -116.5, d_ty, 3, 2)
        draw_via_array(c_tlp, L, "M2", "V2", "M3", -116.5, d_ty, 3, 2)
        s_ty = g5(0.5 * (iw["S"][1] + iw["S"][3]))
        rect(c_tlp, L["M1"], -164.2, iw["S"][1], iw["S"][2], iw["S"][3])
        draw_via_array(c_tlp, L, "M1", "V1", "M2", -163.2, s_ty, 3, 2)
        draw_via_array(c_tlp, L, "M2", "V2", "M3", -163.2, s_ty, 3, 2)
        g_ty = g5(0.5 * (iw["G"][1] + iw["G"][3]))
        rect(c_tlp, L["M1"], -167.5, iw["G"][1], iw["G"][2], iw["G"][3])
        draw_via_array(c_tlp, L, "M1", "V1", "M2", -167.0, g_ty, 2, 2)
        draw_via_array(c_tlp, L, "M2", "V2", "M3", -167.0, g_ty, 2, 2)

        # East row (gate_side="left" -> gate at X ~ +119.3 -> X=+113.8 NGATE, S->+117.8 VSS, D->+163.5 VDD)
        ie = place_mos(ly, c_tlp, L, "nmosHV", 200.0, 0.60, 40, 120.0, ry, bus_w=0.60, gate_side="left")
        d_ty = g5(0.5 * (ie["D"][1] + ie["D"][3]))
        rect(c_tlp, L["M1"], ie["D"][0], ie["D"][1], 164.5, ie["D"][3])
        draw_via_array(c_tlp, L, "M1", "V1", "M2", 163.5, d_ty, 3, 2)
        draw_via_array(c_tlp, L, "M2", "V2", "M3", 163.5, d_ty, 3, 2)
        s_ty = g5(0.5 * (ie["S"][1] + ie["S"][3]))
        rect(c_tlp, L["M1"], 116.8, ie["S"][1], ie["S"][2], ie["S"][3])
        draw_via_array(c_tlp, L, "M1", "V1", "M2", 117.8, s_ty, 3, 2)
        draw_via_array(c_tlp, L, "M2", "V2", "M3", 117.8, s_ty, 3, 2)
        g_ty = g5(0.5 * (ie["G"][1] + ie["G"][3]))
        rect(c_tlp, L["M1"], 113.2, ie["G"][1], ie["G"][2], ie["G"][3])
        draw_via_array(c_tlp, L, "M1", "V1", "M2", 113.8, g_ty, 2, 2)
        draw_via_array(c_tlp, L, "M2", "V2", "M3", 113.8, g_ty, 2, 2)

    # Periodic raw ptaps along West & East Xm_big (strictly Y >= 108 -> >= 44 um clear of Passiv -> 0 Pad.d1R, 0 LU.b!)
    for py_lu in range(108, 248, 20):
        add_raw_ptap(c_tlp, L, -176.0, float(py_lu), size=2.0)  # Tied inside West TLP_VSS M1 wall!
        add_raw_ptap(c_tlp, L, -108.0, float(py_lu), size=2.0)  # Tied inside West ESD M1 VSS trunk!
        add_raw_ptap(c_tlp, L,  108.0, float(py_lu), size=2.0)  # Tied inside East ESD M1 VSS trunk!

    # Horizontal M4 NGATE bus at Y=260.0 connecting West (-167.0) & East (+113.8) Xm_big trunks
    draw_via_array(c_tlp, L, "M3", "V3", "M4", -167.0, 260.0, 2, 2)
    draw_via_array(c_tlp, L, "M3", "V3", "M4",  113.8, 260.0, 2, 2)
    rect(c_tlp, L["M4"], -167.8, 259.2, 114.6, 260.8)

    # 7f. Foundry nmoscl_4 rail clamp on Left North Shoulder at (-160.0, 278.0)
    #     bbox=(-2.25,-3.02)..(66.88,20.68) -> X=[-162.25..-93.12], Y=[275.0..298.7]
    c_tlp.insert(pya.DCellInstArray(c_ncl4, pya.DTrans(pya.DVector(-160.0, 278.0))))
    rect(c_tlp, L["M3"], -180.0, 275.0, -95.0, 277.85)  # VSS rail -> West TLP_VSS wall
    rect(c_tlp, L["M3"], -160.5, 294.2, -95.0, 298.6)   # VDD rail
    # Two separate 14 um TM1 straps (<< 30 um Slt.c.TM1!) from nmoscl_4 VDD down to North TLP_VDD bus!
    for vx_ncl in (-148.0, -108.0):
        add_via(ly, c_tlp, "Metal3", "TopMetal1", vx_ncl, 296.4, vn_c=6, vn_r=6, vt1_c=4, vt1_r=3)
        rect(c_tlp, L["TM1"], vx_ncl - 7.0, 244.0, vx_ncl + 7.0, 300.0)

    # 7g. HV Inverter (Xmp_i 240u/0.6u ng=48 + Xmn_i 40u/0.6u ng=8) + RC Timer (Xr_rc 1u/72u)
    #     Xmp_i @ (-82.0, 278.0) -> 48.6 um wide [-82.0..-33.4]
    mp_i = place_mos(ly, c_tlp, L, "pmosHV", 240.0, 0.60, 48, -82.0, 278.0, bus_w=0.80, gate_side="left")
    nwx1, nwy1, nwx2, nwy2 = mp_i["nwell"]
    mdx1, mdy1, mdx2, mdy2 = mp_i["D"]
    # Extended NWell enclosing 3 raw ntaps ABOVE mp_i.D (Y = mdy2 + 1.5 -> strictly clear of NGATE!)
    # and connect LEFT ntap down at X=nwx1-4.0 (strictly clear of mp_i.G & mp_i.D!) to mp_i.S -> TLP_VDD!
    nt_y = g5(max(nwy2, mdy2) + 1.5)
    rect(c_tlp, L["NWELL"], nwx1 - 5.5, nwy1 - 0.5, nwx2 + 4.5, nt_y + 3.0)
    nt_l = (g5(nwx1 - 4.2), nt_y)
    nt_m = (g5(0.5 * (nwx1 + nwx2) - 1.0), nt_y)
    nt_r = (g5(nwx2 + 1.2), nt_y)
    for ntx, nty in (nt_l, nt_m, nt_r):
        add_raw_ntap(c_tlp, L, ntx, nty, size=2.0)
    sx1, sy1, sx2, sy2 = mp_i["S"]
    rect(c_tlp, L["M1"], nt_l[0], nt_l[1], nt_r[0] + 2.0, nt_l[1] + 2.0)
    rect(c_tlp, L["M1"], nt_l[0], sy1, nt_l[0] + 2.0, nt_l[1] + 2.0)
    rect(c_tlp, L["M1"], nt_l[0], sy1, sx2, sy2)
    draw_via_array(c_tlp, L, "M1", "V1", "M2", -58.0, g5(0.5 * (sy1 + sy2)), 4, 2)
    draw_via_array(c_tlp, L, "M2", "V2", "M3", -58.0, g5(0.5 * (sy1 + sy2)), 4, 2)
    rect(c_tlp, L["M3"], -60.0, 247.0, -56.0, sy2)
    add_via(ly, c_tlp, "Metal3", "TopMetal1", -58.0, 249.0, vn_c=6, vn_r=6, vt1_c=3, vt1_r=3)

    # Xmn_i @ (-20.0, 278.0)
    mn_i = place_mos(ly, c_tlp, L, "nmosHV", 40.0, 0.60, 8, -20.0, 278.0, bus_w=0.80, gate_side="left")
    msx1, msy1, msx2, msy2 = mn_i["S"]
    rect(c_tlp, L["M1"], msx1, msy1, -7.0, msy2)
    draw_via_array(c_tlp, L, "M1", "V1", "M2", -8.0, g5(0.5 * (msy1 + msy2)), 3, 2)
    draw_via_array(c_tlp, L, "M2", "V2", "M3", -8.0, g5(0.5 * (msy1 + msy2)), 3, 2)
    rect(c_tlp, L["M3"], -9.5, msy1, -6.5, 322.0)
    # Local raw ptap beside Xmn_i tied to VSS M3 trunk at (-8.0, 282.0)
    add_raw_ptap(c_tlp, L, -9.0, 281.0, size=2.0)
    draw_via_array(c_tlp, L, "M1", "V1", "M2", -8.0, 282.0, 2, 2)
    draw_via_array(c_tlp, L, "M2", "V2", "M3", -8.0, 282.0, 2, 2)

    # NGATE = Xmp_i.D + Xmn_i.D -> M4 NGATE bar @ Y=260.0 via M3 at X=-26.0
    mdx1, mdy1, mdx2, mdy2 = mp_i["D"]
    ndx1, ndy1, ndx2, ndy2 = mn_i["D"]
    d_y_mid = g5(0.5 * (mdy1 + mdy2))
    rect(c_tlp, L["M1"], mdx1, mdy1, ndx2, mdy2)
    draw_via_array(c_tlp, L, "M1", "V1", "M2", -26.0, d_y_mid, 3, 2)
    draw_via_array(c_tlp, L, "M2", "V2", "M3", -26.0, d_y_mid, 3, 2)
    rect(c_tlp, L["M3"], -27.0, 259.0, -25.0, d_y_mid + 0.5)
    draw_via_array(c_tlp, L, "M3", "V3", "M4", -26.0, 260.0, 2, 2)

    # Xr_rc (rhigh w=1u l=72u rot90) at (-6.0, 304.0) -> spans X=[-78.6..-5.4], Y=[303.8..305.2]
    r_rc = place_res(ly, c_tlp, L, "rhigh", 1.0, 72.0, -6.0, 304.0, rot90=True)
    rp1, rp2 = r_rc["P1"], r_rc["P2"]
    rp_left, rp_right = (rp1, rp2) if rp1[0] < rp2[0] else (rp2, rp1)
    # Right end -> TLP_VDD TM1 @ Y=249 via M3 at X=-2.0
    ry_r = g5(0.5 * (rp_right[1] + rp_right[3]))
    rect(c_tlp, L["M1"], rp_right[0], rp_right[1], max(rp_right[2], -1.0), rp_right[3])
    draw_via_array(c_tlp, L, "M1", "V1", "M2", -2.0, ry_r, 2, 2)
    draw_via_array(c_tlp, L, "M2", "V2", "M3", -2.0, ry_r, 2, 2)
    rect(c_tlp, L["M3"], -3.0, 247.0, -1.0, ry_r + 0.5)
    add_via(ly, c_tlp, "Metal3", "TopMetal1", -2.0, 249.0, vn_c=4, vn_r=4, vt1_c=2, vt1_r=2)

    # RC_NODE = r_rc.left + Xmp_i.G + Xmn_i.G + 6x Xm_cap.G -> M4 bar at Y=264.0 (4.0 um clear of NGATE @ 260.0!)
    rx_l, ry_l = g5(0.5 * (rp_left[0] + rp_left[2])), g5(0.5 * (rp_left[1] + rp_left[3]))
    draw_via_array(c_tlp, L, "M1", "V1", "M2", rx_l, ry_l, 2, 2)
    draw_via_array(c_tlp, L, "M2", "V2", "M3", rx_l, ry_l, 2, 2)
    rect(c_tlp, L["M3"], rx_l - 0.5, 263.5, rx_l + 0.5, ry_l + 0.5)
    draw_via_array(c_tlp, L, "M3", "V3", "M4", rx_l, 264.0, 2, 2)
    for gbox in (mp_i["G"], mn_i["G"]):
        gx, gy = g5(0.5 * (gbox[0] + gbox[2])), g5(0.5 * (gbox[1] + gbox[3]))
        # 1x1 V1/V2 exact 0.40x0.40 pad matches g_box -> keeps 0.30 um >> 0.18 um M1.b to mp_i/mn_i S bus!
        draw_via_array(c_tlp, L, "M1", "V1", "M2", gx, gy, 1, 1)
        draw_via_array(c_tlp, L, "M2", "V2", "M3", gx, gy, 1, 1)
        rect(c_tlp, L["M3"], gx - 0.5, 263.5, gx + 0.5, gy + 0.5)
        draw_via_array(c_tlp, L, "M3", "V3", "M4", gx, 264.0, 2, 2)
    rect(c_tlp, L["M4"], -88.0, 263.4, 100.0, 264.6)

    # 7h. 6x Xm_cap (sg13_hv_nmos w=40u l=10u ng=8, sd_tied=True) on Right North Shoulder:
    #     2-col x 3-row at X = +8.0, +98.0 (each 83.9u -> spans X=[+6..+183]), Y = 274, 286, 298!
    rect(c_tlp, L["M1"], 10.0, 266.5, 178.0, 268.5)
    for rx_c in (14.0, 48.0, 82.0, 114.0, 146.0, 174.0):
        add_raw_ptap(c_tlp, L, rx_c, 266.5, size=2.0)
    for rx_n in (-140.0, -80.0, -20.0, 40.0, 100.0, 150.0):
        add_raw_ptap(c_tlp, L, rx_n, 319.0, size=2.0)
    for cx_mc in (8.0, 98.0):
        g_bus_x = g5(cx_mc - 1.45)
        rect(c_tlp, L["M3"], g_bus_x - 0.5, 263.5, g_bus_x + 0.5, 301.0)
        draw_via_array(c_tlp, L, "M3", "V3", "M4", g_bus_x, 264.0, 2, 2)
        s_bus_x = g5(cx_mc + 42.0)
        rect(c_tlp, L["M3"], s_bus_x - 1.5, 266.5, s_bus_x + 1.5, 322.0)
        draw_via_array(c_tlp, L, "M1", "V1", "M2", s_bus_x, 267.5, 3, 2)
        draw_via_array(c_tlp, L, "M2", "V2", "M3", s_bus_x, 267.5, 3, 2)
        for row_idx in range(3):
            cy_mc = g5(274.0 + row_idx * 12.0)
            mc = place_mos(ly, c_tlp, L, "nmosHV", 40.0, 10.0, 8, cx_mc, cy_mc, sd_tied=True, bus_w=0.60, gate_side="left")
            gx1, gy1, gx2, gy2 = mc["G"]
            gy_c = g5(0.5 * (gy1 + gy2))
            rect(c_tlp, L["M1"], min(gx1, g_bus_x - 0.4), gy1, max(gx2, g_bus_x + 0.4), gy2)
            draw_via_array(c_tlp, L, "M1", "V1", "M2", g_bus_x, gy_c, 2, 2)
            draw_via_array(c_tlp, L, "M2", "V2", "M3", g_bus_x, gy_c, 2, 2)
            sy_c = g5(0.5 * (mc["S"][1] + mc["S"][3]))
            draw_via_array(c_tlp, L, "M1", "V1", "M2", s_bus_x, sy_c, 3, 2)
            draw_via_array(c_tlp, L, "M2", "V2", "M3", s_bus_x, sy_c, 3, 2)

    # Explicit 15 um NoMetFiller halo over T-coil + RF pad & straight feed
    add_nofill_halo(c_tlp, L, -46.5, 99.0, 46.5, 222.0, all_metals=False)
    for nl in L["NF_M"]:
        rect(c_tlp, nl, -142.0, 0.0, 142.0, 94.0)

    _stamp_pin(c_tlp, "TM2", "TLP_PAD",    0.0, Y_PAD)
    _stamp_pin(c_tlp, "TM2", "TLP_VDD",  100.0, Y_PAD)
    _stamp_pin(c_tlp, "TM2", "TLP_VSS", -100.0, Y_PAD)

    big_lines = "\n".join(f"M_BIG_{i} TLP_VDD NGATE TLP_VSS TLP_VSS sg13_hv_nmos W=200u L=0.6u m=1" for i in range(24))
    cap_lines = "\n".join(f"M_CAP_{i} TLP_VSS RC_NODE TLP_VSS TLP_VSS sg13_hv_nmos W=40u L=10u m=1" for i in range(6))
    cdl_tlp = (
        ".SUBCKT cal_esd_tlp_pad TLP_PAD TLP_VDD TLP_VSS\n"
        "* Bridged-T inductor3 + cap_cmim + rsil constant-R bridge\n"
        "L_TC TLP_PAD TLP_CORE TLP_TERM TLP_VSS inductor3 w=4u s=2.097u d=42.386u nr_r=2\n"
        "C_BR TLP_PAD N_BR cap_cmim w=3.2u l=3.2u A=10.24p P=12.8u m=1\n"
        "R_BR N_BR TLP_TERM rsil w=4u l=1.2u m=1\n"
        "* Primary 2x 2kV ESD diodes at center tap LC (TLP_CORE)\n"
        "D_VP1 TLP_VDD TLP_CORE TLP_VSS diodevdd_2kv\n"
        "D_VP2 TLP_VDD TLP_CORE TLP_VSS diodevdd_2kv\n"
        "D_VN1 TLP_VDD TLP_CORE TLP_VSS diodevss_2kv\n"
        "D_VN2 TLP_VDD TLP_CORE TLP_VSS diodevss_2kv\n"
        "* Secondary 24u 35-ohm rppd + secondary CDM ESD diodes\n"
        "R_SEC TLP_CORE TLP_SEC rppd w=24u l=2.95u m=1\n"
        "D_CDM_P TLP_VDD TLP_SEC TLP_VSS diodevdd_2kv\n"
        "D_CDM_N TLP_VDD TLP_SEC TLP_VSS diodevss_2kv\n"
        "* Full esd_rc_rail_clamp_v5 (4800u big-FET + RC timer + HV inv) + nmoscl_4\n"
        "R_RC TLP_VDD RC_NODE rhigh w=1u l=72u m=1\n"
        f"{cap_lines}\n"
        "M_INV_P NGATE RC_NODE TLP_VDD TLP_VDD sg13_hv_pmos W=240u L=0.6u m=1\n"
        "M_INV_N NGATE RC_NODE TLP_VSS TLP_VSS sg13_hv_nmos W=40u L=0.6u m=1\n"
        f"{big_lines}\n"
        "D_GG TLP_VDD TLP_VSS nmoscl_4\n"
        ".ENDS cal_esd_tlp_pad\n"
    )
    bb = c_tlp.dbbox()
    out["cal_esd_tlp_pad"] = {
        "name": "cal_esd_tlp_pad", "cell": c_tlp, "has_devices": True, "lvs_mode": "deep",
        "width_um": round(bb.width(), 3), "height_um": round(bb.height(), 3),
        "pad_pitch_um": 100.0, "pad_pattern": "GSG_TLP (TLP_VSS / TLP_PAD / TLP_VDD)",
        "sig_pads": [("PAD_TLP_PAD", 0.0, Y_PAD), ("PAD_TLP_VDD", 100.0, Y_PAD)],
        "gnd_pt": (-100.0, Y_PAD), "gnd_layer": "TM2",
        "ports": ["TLP_PAD", "TLP_VDD", "TLP_VSS"], "cdl": cdl_tlp,
    }
    return out


# ============================================================================
# KLAYOUT-SIDE GENERATOR (COMBINED GDS + PER-COUPON STANDALONE STAGING GDS)
# ============================================================================
def generate_site4_gds():
    import pya
    from pcell_utils import g5, make_layers, rect, pin_lbl

    work_dir = Path(os.environ.get("SITE4_WORK_DIR", "/tmp/site4_coupons_work"))
    work_dir.mkdir(parents=True, exist_ok=True)

    ly = pya.Layout(); ly.dbu = 0.001
    L = make_layers(ly)
    coupons = build_site4_coupons(ly, L, stamp_cell_pins=True)

    # Export each coupon standalone GDS & CDL for individual maximal-DRC + strict flat LVS
    opts = pya.SaveLayoutOptions(); opts.write_context_info = False
    for nm, info in coupons.items():
        opts_c = pya.SaveLayoutOptions(); opts_c.write_context_info = False
        opts_c.add_cell(info["cell"].cell_index())
        ly.write(str(work_dir / f"{nm}.gds"), opts_c)
        if info["cdl"]:
            (work_dir / f"{nm}.cdl").write_text(info["cdl"])

    # Now build combined `combo_site4_coupons` reference array with >= 200 um probe clearance
    # Erase internal cell pin labels before placing into combined top cell so top has clean ports!
    top = ly.create_cell(TOP_NAME)
    placements = [
        ("cal_gsg_open",       200.0,   50.0),
        ("cal_gsg_short",      700.0,   50.0),
        ("cal_gsg_thru",      1200.0,   50.0),
        ("cal_tm1_ind_clean",  250.0,  450.0),
        ("cal_tm1_ind_ovtm2",  850.0,  450.0),
        ("cal_tm2_ind_vco",    250.0,  850.0),
        ("cal_esd_tlp_pad",    850.0,  850.0),
    ]
    for nm, ox, oy in placements:
        c = coupons[nm]["cell"]
        for li in ly.layer_indices():
            inf = ly.get_info(li)
            if inf.datatype in (2, 25) and inf.layer in (8, 10, 30, 50, 67, 126, 134):
                c.shapes(li).clear()
        top.insert(pya.DCellInstArray(c, pya.DTrans(pya.DVector(ox, oy))))

    # Stamp clean top-level ports for the 2 device-bearing coupons in combo_site4_coupons (shared substrate VSS!)
    # Tie cal_tm2_ind_vco VSS to cal_esd_tlp_pad TLP_VSS on TM1 at Y=1142 so top-level VSS is one clean net!
    rect(top, L["TM1"], 250.0 - 4.0, 1142.0 - 4.0, 675.0, 1142.0 + 4.0)
    rect(top, L["TM1"], 664.0, 1138.0, 678.0, 1176.0)
    pin_lbl(top, L["TM2"], L["TM2_P"], L["TM2_T"], "VCO_PAD_A", 200.0 - 8.0, 888.0 - 8.0, 200.0 + 8.0, 888.0 + 8.0)
    pin_lbl(top, L["TM2"], L["TM2_P"], L["TM2_T"], "VCO_PAD_B", 300.0 - 8.0, 888.0 - 8.0, 300.0 + 8.0, 888.0 + 8.0)
    pin_lbl(top, L["TM2"], L["TM2_P"], L["TM2_T"], "TLP_PAD",   850.0 - 8.0, 888.0 - 8.0, 850.0 + 8.0, 888.0 + 8.0)
    pin_lbl(top, L["TM2"], L["TM2_P"], L["TM2_T"], "TLP_VDD",   950.0 - 8.0, 888.0 - 8.0, 950.0 + 8.0, 888.0 + 8.0)
    pin_lbl(top, L["TM2"], L["TM2_P"], L["TM2_T"], "VSS",       750.0 - 8.0, 888.0 - 8.0, 750.0 + 8.0, 888.0 + 8.0)

    out_gds = COMBO_DIR / f"{TOP_NAME}.gds"
    opts_top = pya.SaveLayoutOptions(); opts_top.write_context_info = False
    opts_top.add_cell(top.cell_index())
    ly.write(str(out_gds), opts_top)

    out_cdl = COMBO_DIR / f"{TOP_NAME}.cdl"
    combined_cdl = (
        f"* Golden CDL for Site 4 Calibration & ESD TLP Coupons ({TOP_NAME})\n\n"
        + coupons["cal_tm2_ind_vco"]["cdl"] + "\n"
        + coupons["cal_esd_tlp_pad"]["cdl"] + "\n"
        + f".SUBCKT {TOP_NAME} VCO_PAD_A VCO_PAD_B TLP_PAD TLP_VDD VSS\n"
        + "X_VCO_CAL VCO_PAD_A VCO_PAD_B VSS cal_tm2_ind_vco\n"
        + "X_TLP_ESD TLP_PAD TLP_VDD VSS cal_esd_tlp_pad\n"
        + f".ENDS {TOP_NAME}\n"
    )
    out_cdl.write_text(combined_cdl)

    meta = {}
    for nm, info in coupons.items():
        meta[nm] = {k: v for k, v in info.items() if k not in ("cell", "cdl")}
    bb_top = top.dbbox()
    (work_dir / "site4_meta.json").write_text(json.dumps({
        "top_name": TOP_NAME,
        "top_bbox_um": [round(bb_top.left, 3), round(bb_top.bottom, 3), round(bb_top.right, 3), round(bb_top.top, 3)],
        "coupons": meta,
    }, indent=2))
    print(f"[SITE4 GEN] Wrote {out_gds.name} ({len(coupons)} coupons, {bb_top.width():.1f}x{bb_top.height():.1f} um)")


# ============================================================================
# CONTROLLER: FULL sg13g2_maximal DRC (--no_density --antenna) + ULTRA-STRICT FLAT LVS
# ============================================================================
def run_signoff():
    pdk = _resolve_pdk()
    app = _resolve_appimage()
    work_dir = Path(tempfile.mkdtemp(prefix="site4_coupons_sig_"))
    env = os.environ.copy()
    env["KLAYOUT_PATH"] = str(pdk / "libs.tech/klayout")
    env["SITE4_WORK_DIR"] = str(work_dir)

    kl_prefix = [str(app), "klayout"] if app else ["klayout"]
    py_prefix = [str(app), "python3"] if app else [sys.executable]

    print("=== [SITE4 1/2] Generating all 7 Site 4 Calibration & ESD Coupons ===", flush=True)
    subprocess.run(kl_prefix + ["-zz", "-r", str(Path(__file__).resolve())], env=env, check=True)
    meta = json.loads((work_dir / "site4_meta.json").read_text())

    print("=== [SITE4 2/2] Running Full sg13g2_maximal DRC (--no_density --antenna) + Strict Flat LVS ===", flush=True)
    targets = [(nm, work_dir / f"{nm}.gds", (work_dir / f"{nm}.cdl" if info["has_devices"] else None), info["has_devices"])
               for nm, info in meta["coupons"].items()]
    targets.append((TOP_NAME, COMBO_DIR / f"{TOP_NAME}.gds", COMBO_DIR / f"{TOP_NAME}.cdl", True))

    def _verify_one(item):
        nm, gds_p, cdl_p, has_dev = item
        drc_dir = work_dir / f"drc_{nm}"
        drc_dir.mkdir(exist_ok=True)
        drc_res = subprocess.run(
            py_prefix + [
                str(pdk / "libs.tech/klayout/tech/drc/run_drc.py"),
                f"--path={gds_p}", f"--topcell={nm}",
                f"--run_dir={drc_dir}", "--no_density", "--antenna", "--mp=4",
            ],
            cwd=drc_dir, capture_output=True, text=True, timeout=600,
        )
        drc_items = []
        for db in sorted(drc_dir.glob("*.lyrdb")):
            if "_total" in db.name:
                continue
            drc_items.extend(ET.parse(db).getroot().findall(".//item"))
        drc_cats = dict(Counter(it.findtext("category").strip("'") for it in drc_items))
        drc_ok = (drc_res.returncode == 0 and len(drc_items) == 0)

        lvs_rec = {"applicable": has_dev}
        if has_dev and cdl_p is not None:
            lvsdb = work_dir / f"{nm}.lvsdb"
            extcir = work_dir / f"{nm}_ext.cir"
            lvs_res = subprocess.run(
                kl_prefix + [
                    "-zz", "-b", "-r", str(pdk / "libs.tech/klayout/tech/lvs/sg13g2.lvs"),
                    "-rd", f"input={gds_p}", "-rd", f"schematic={cdl_p}",
                    "-rd", f"report={lvsdb}", "-rd", f"target_netlist={extcir}",
                    "-rd", f"topcell={nm}", "-rd", "run_mode=deep",
                    "-rd", "allow_unmatched_ports=false", "-rd", "no_simplify=true",
                    "-rd", "combine_devices=true", "-rd", "top_lvl_pins=true",
                    "-rd", "no_series_res=true", "-rd", "no_parallel_res=true", "-rd", "thr=4",
                ],
                cwd=work_dir, capture_output=True, text=True, timeout=600,
            )
            lvs_out = lvs_res.stdout + "\n" + lvs_res.stderr
            lvs_ok = (
                "Congratulations! Netlists match." in lvs_out
                and "Selected SIMPLIFY option: false" in lvs_out
                and "Selected PURGE option: false" in lvs_out
                and "Selected PURGE_NETS option: false" in lvs_out
                and "Selected SERIES_RES option: false" in lvs_out
                and "Selected PARALLEL_RES option: false" in lvs_out
                and "Selected TOP_LVL_PINS option: true" in lvs_out
            )
            verdict = next((ln.strip() for ln in lvs_out.splitlines() if "Congratulations! Netlists match." in ln), "MISMATCH")
            if not lvs_ok:
                (work_dir / f"{nm}_lvs_fail.log").write_text(lvs_out)
            lvs_rec.update({
                "run_mode": "deep",
                "no_simplify": True,
                "top_lvl_pins": True,
                "allow_unmatched_ports": False,
                "no_series_res": True,
                "no_parallel_res": True,
                "match": lvs_ok,
                "verdict": verdict,
            })
        else:
            lvs_rec["match"] = True
            lvs_rec["verdict"] = "N/A (pure passive metal de-embedding/spiral coupon, 0 active/PDK devices)"

        return nm, {
            "sg13g2_maximal_drc_no_density_antenna_violations": len(drc_items),
            "sg13g2_maximal_drc_by_category": drc_cats,
            "sg13g2_maximal_drc_passed": drc_ok,
            "flat_lvs": lvs_rec,
            "pass": drc_ok and lvs_rec["match"],
        }, drc_res.stderr[-600:] if not drc_ok else ""

    results = {}
    all_ok = True
    with ThreadPoolExecutor(max_workers=4) as ex:
        for nm, rec, err_tail in ex.map(_verify_one, targets):
            results[nm] = rec
            if not rec["pass"]:
                all_ok = False
            print(
                f"  [{nm:20s}] MAX_DRC={rec['sg13g2_maximal_drc_no_density_antenna_violations']} "
                f"{rec['sg13g2_maximal_drc_by_category']} | "
                f"LVS={'MATCH' if rec['flat_lvs']['match'] else 'FAIL'} | PASS={rec['pass']}",
                flush=True,
            )
            if not rec["pass"] and err_tail:
                print(f"    err_tail: {err_tail}", flush=True)

    gds_out = COMBO_DIR / f"{TOP_NAME}.gds"
    cdl_out = COMBO_DIR / f"{TOP_NAME}.cdl"
    signoff = {
        "schema_version": "1.0-openmpw-combo-site4-coupons",
        "top_cell": TOP_NAME,
        "gds_file": _portable_rel(gds_out),
        "cdl_file": _portable_rel(cdl_out),
        "gds_size_bytes": gds_out.stat().st_size,
        "gds_sha256": _sha256(gds_out),
        "cdl_sha256": _sha256(cdl_out),
        "coupon_count": len(meta["coupons"]),
        "drc_deck": "run_drc.py --no_density --antenna (sg13g2_maximal + FEOL/BEOL/LU/TGO/OffGrid + antenna)",
        "lvs_settings": "run_mode=deep, allow_unmatched_ports=false, no_simplify=true, combine_devices=true, top_lvl_pins=true, no_series_res=true, no_parallel_res=true",
        "coupons": {nm: {**meta["coupons"][nm], "verification": results[nm]} for nm in meta["coupons"]},
        "combined_top_verification": results[TOP_NAME],
        "all_gates_pass": all_ok,
    }
    out_json = COMBO_DIR / "site4_coupons_signoff.json"
    out_json.write_text(json.dumps(signoff, indent=2) + "\n")
    print(f"=== SITE 4 SIGNOFF COMPLETE: all_gates_pass={all_ok} | work_dir={work_dir} ===", flush=True)
    if all_ok:
        shutil.rmtree(work_dir, ignore_errors=True)
    else:
        sys.exit(1)


if __name__ == "__main__":
    if _inside_klayout():
        generate_site4_gds()
    else:
        run_signoff()
