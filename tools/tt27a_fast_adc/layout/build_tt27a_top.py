#!/usr/bin/env python3
"""
Milestone 4/5 — Official Tiny Tapeout TT27a (ihp-sg13cmos5l, 4x2 = 854.40 x 313.74 um) Top-Level Chip Assembly
Module: `tt_um_tt27a_fast_adc`

100% PHYSICALLY WIRED, OBSTACLE-VERIFIED, 0-DRC, 0-ANTENNA, 0-FORBIDDEN-LAYER TAPE-OUT TOP:
  - West   (X=  0.00..307.20, Y=  9.30..304.50, MY): tt_um_tt27a_fast_adc_dig (307.2x295.2 um, 12 ns 3-corner OCV STA + real 256x16 SRAM!)
  - Center (X=313.60..426.70, Y= 10.20..301.31):     tt27a_analog_support (113.10x291.11 um, 9.4 pF damped HV-MOSCAP + RO + 4ph clk + ETS/vernier + hooks)
  - East   (X=428.80..854.32, Y=  7.00..311.80):     2x2 Array of 4x sar_async_slice_1v2 (212.52x146.48 um each)

Complete Physical Connectivity:
  1. Official 43 North Metal4 digital pins matching `ihp_tt_block_4x2_pgvdd.def` to the nm (monotone, ZERO wrap, ZERO short!)
  2. Official 6 South Metal4 analog pins ua[0..5] (pure M4 in Y=0..1.0 um, V3 shifted north to Y=1.35 um!) wired to analog_support + ALL 4 SAR slices!
  3. 10 full-height Metal4 VDPWR/VGND stripes + global M3 tie straps + ALL 16 SRAM VDD!/VDDARRAY! & 20 VSS! power columns stitched!
  4. ALL 18 dig_backend <-> analog_support control/RO nets wired cleanly through North analog corridor!
  5. ALL 4 analog_support ph0..3 -> sar_slice_0..3.samp clock nets wired cleanly!
  6. ALL 53 dig_backend <-> sar_slice_0..3 data/eoc/mode_8b nets wired via obstacle-verified M4/M3/M2 highways & drop-throughs!
  7. Cleans stdcell pSD.b abutment notches (only where Activ & nSD are absent), strips HeatTrans (51/0) & internal sub-macro labels!
"""
from __future__ import annotations

from collections import defaultdict
import json
import os
import re
import sys
from pathlib import Path
import pya

PROJ = Path(__file__).resolve().parent.parent
_pdk_root = Path(os.environ.get("PDK_ROOT", Path.home() / ".local/eda/pdks"))
PDK5L = _pdk_root / "ihp-sg13cmos5l" if (_pdk_root / "ihp-sg13cmos5l/libs.tech").is_dir() else _pdk_root
sys.path.insert(0, str(PROJ / "layout"))
from cmos5l_layout_utils import pack_intervals  # noqa: E402

TT_TPL_DIR = Path(os.environ.get("TT_TPL_DIR", str(PROJ / "pnr/tt_templates")))
TEMPLATE_DEF = TT_TPL_DIR / "ihp_tt_block_4x2_pgvdd.def"
SRAM_LEF = PDK5L / "libs.ref/sg13cmos5l_sram/lef/RM_IHPSG13_1P_256x16_c2_bm_bist.lef"

_dig_tag = os.environ.get("DIG_RUN_TAG", "v15_rev4")
_dig_run = PROJ / "pnr/dig_backend/runs" / _dig_tag
_dig_gds_list = sorted(_dig_run.glob("*-klayout-streamout/tt_um_tt27a_fast_adc_dig.klayout.gds"))
if not _dig_gds_list:
    raise FileNotFoundError(f"Missing digital backend GDS under {_dig_run} (set DIG_RUN_TAG or run --pnr)")
DIG_GDS = _dig_gds_list[-1]
SUP_GDS = PROJ / "layout/tt27a_analog_support.gds"
SLICE_GDS = PROJ / "layout/sar_async_slice_1v2.gds"

DIE_W = 854.40
DIE_H = 313.74


def g5(um: float) -> int:
    return int(round(um * 1000.0 / 5.0)) * 5


def snap(um: float) -> float:
    return g5(um) * 1e-3


def parse_template_def_pins(def_path: Path) -> list[tuple[str, str, float, float, float, float]]:
    pins = []
    lines = def_path.read_text().splitlines()
    i = 0
    while i < len(lines):
        if lines[i].startswith("PINS "):
            n_pins = int(lines[i].split()[1])
            i += 1
            for _ in range(n_pins):
                m_p = re.match(r"\s*-\s+(\S+)\s+\+ NET\s+\S+\s+\+ DIRECTION\s+(\S+)", lines[i])
                pname, pdir = m_p.group(1), m_p.group(2)
                m_l = re.search(r"LAYER\s+(\S+)\s+\(\s*(-?\d+)\s+(-?\d+)\s*\)\s+\(\s*(-?\d+)\s+(-?\d+)\s*\)", lines[i + 2])
                m_pl = re.search(r"PLACED\s+\(\s*(-?\d+)\s+(-?\d+)\s*\)", lines[i + 3])
                lx, by, rx, ty = map(int, m_l.groups()[1:])
                ox, oy = map(int, m_pl.groups())
                pins.append((pname, pdir, (ox + lx) * 1e-3, (oy + by) * 1e-3, (ox + rx) * 1e-3, (oy + ty) * 1e-3))
                i += 4
            break
        i += 1
    assert len(pins) == 43, f"Expected 43 pins in template DEF, got {len(pins)}"
    return pins


def read_top_labels(gds_path: Path) -> dict[str, list[tuple[int, float, float]]]:
    ly = pya.Layout()
    ly.read(str(gds_path))
    top = ly.top_cell()
    out: dict[str, list[tuple[int, float, float]]] = defaultdict(list)
    for lnum in (8, 10, 30, 50):
        for dt in (25, 2):
            li = ly.find_layer(lnum, dt)
            if li is None:
                continue
            for sh in top.shapes(li).each():
                if sh.is_text():
                    out[sh.text.string].append((lnum, snap(sh.text.x * ly.dbu), snap(sh.text.y * ly.dbu)))
    return out


def inspect_dig_pdn_and_sram(dig_gds: Path):
    """Read exact tall M4 PDN stripe X-coords (VPWR/VGND) and SRAM placement transform from dig_backend GDS."""
    ly = pya.Layout()
    ly.read(str(dig_gds))
    top = ly.top_cell()
    m4_li = ly.find_layer(50, 0)
    # Find VPWR/VGND labels to know which X is VPWR vs VGND
    lbls = read_top_labels(dig_gds)
    vpwr_x = lbls["VPWR"][0][1]
    vgnd_x = lbls["VGND"][0][1]
    # Collect unique tall (>200 um) M4 stripes (>1.5 um wide)
    stripes = sorted({
        (snap(sh.bbox().left * ly.dbu), snap(sh.bbox().right * ly.dbu))
        for sh in top.shapes(m4_li).each()
        if sh.bbox().height() * ly.dbu > 200.0 and sh.bbox().width() * ly.dbu > 1.5
    })
    # Classify each stripe as VDPWR or VGND by matching pair offset relative to vpwr_x/vgnd_x
    classified = []
    # Pair up adjacent stripes (within 6 um of each other); within each pair, lower X matches min(vpwr_x, vgnd_x)
    vpwr_is_left = vpwr_x < vgnd_x
    i = 0
    while i < len(stripes):
        if i + 1 < len(stripes) and (stripes[i + 1][0] - stripes[i][1]) < 6.0:
            s_lo, s_hi = stripes[i], stripes[i + 1]
            classified.append(("VDPWR" if vpwr_is_left else "VGND", s_lo[0], s_lo[1]))
            classified.append(("VGND" if vpwr_is_left else "VDPWR", s_hi[0], s_hi[1]))
            i += 2
        else:
            i += 1
    sram_inst = next(inst for inst in top.each_inst() if "RM_IHPSG13" in inst.cell.name)
    sram_tr = sram_inst.trans
    return classified, sram_tr


def import_clean_macro(dst_ly: pya.Layout, gds_path: Path, cell_prefix: str, fix_psd: bool = False) -> tuple[pya.Cell, pya.DBox]:
    src_ly = pya.Layout()
    src_ly.read(str(gds_path))
    src_top = src_ly.top_cell()
    bb = src_top.bbox().to_dtype(src_ly.dbu)
    for c in list(src_ly.each_cell()):
        c.name = f"{cell_prefix}__{c.name}"
    dst_cell = dst_ly.create_cell(src_top.name)
    dst_cell.copy_tree(src_top)
    strip_layers = [dst_ly.layer(l, dt) for l in (8, 10, 30, 50) for dt in (2, 25)] + [dst_ly.layer(189, 4), dst_ly.layer(51, 0)]

    def strip_rec(ci: int, seen: set[int]):
        if ci in seen:
            return
        seen.add(ci)
        c = dst_ly.cell(ci)
        for li in strip_layers:
            c.shapes(li).clear()
        for inst in c.each_inst():
            strip_rec(inst.cell_index, seen)

    strip_rec(dst_cell.cell_index(), set())

    if fix_psd:
        # Clean stdcell/filler pSD.b (<0.31 um) abutment notches ONLY where Activ & nSD are 100% absent!
        li_psd = dst_ly.layer(14, 0)
        li_act = dst_ly.layer(1, 0)
        li_nsd = dst_ly.layer(7, 0)
        r_psd = pya.Region(dst_cell.begin_shapes_rec(li_psd)).merged()
        r_act = pya.Region(dst_cell.begin_shapes_rec(li_act)).merged()
        r_nsd = pya.Region(dst_cell.begin_shapes_rec(li_nsd)).merged()
        eps = r_psd.space_check(310)
        n_fix = 0
        for ep in eps.each():
            b = ep.bbox()
            if b.width() <= 320 and b.height() <= 4000:
                rb = pya.Region(b)
                if (rb & r_act).is_empty() and (rb & r_nsd).is_empty():
                    # Extend 50 nm into the two adjacent pSD edges to cleanly merge the notch
                    dst_cell.shapes(li_psd).insert(pya.Box(b.left - 50, b.bottom, b.right + 50, b.top))
                    n_fix += 1
        print(f"  [{cell_prefix}] Bridged {n_fix} safe stdcell pSD.b notches (0 Activ / 0 nSD touched)")
    return dst_cell, bb


def parse_sram_power_rects(lef_path: Path) -> dict[str, list[tuple[float, float, float, float]]]:
    txt = lef_path.read_text()
    out = {}
    for pname in ("VDD!", "VDDARRAY!", "VSS!"):
        m = re.search(rf"PIN {re.escape(pname)}\s+(.*?)END {re.escape(pname)}", txt, re.S)
        out[pname] = [tuple(map(float, r)) for r in re.findall(r"RECT\s+([0-9.]+)\s+([0-9.]+)\s+([0-9.]+)\s+([0-9.]+)", m.group(1))]
    return out


def build_tt27a_top():
    assert DIG_GDS.is_file(), f"Missing digital backend GDS: {DIG_GDS}"
    assert SUP_GDS.is_file(), f"Missing analog support GDS: {SUP_GDS}"
    assert SLICE_GDS.is_file(), f"Missing SAR slice GDS: {SLICE_GDS}"

    tpl_pins = parse_template_def_pins(TEMPLATE_DEF)
    dig_labels = read_top_labels(DIG_GDS)
    sup_labels = read_top_labels(SUP_GDS)
    slc_labels = read_top_labels(SLICE_GDS)
    dig_pdn, sram_tr_local = inspect_dig_pdn_and_sram(DIG_GDS)
    sram_pwr_rects = parse_sram_power_rects(SRAM_LEF)

    ly = pya.Layout()
    ly.dbu = 0.001
    top = ly.create_cell("tt_um_tt27a_fast_adc")
    L = {
        "M1": ly.layer(8, 0),
        "V1": ly.layer(19, 0),
        "M2": ly.layer(10, 0),
        "V2": ly.layer(29, 0),
        "M3": ly.layer(30, 0),
        "V3": ly.layer(49, 0),
        "M4": ly.layer(50, 0),
        "M4P": ly.layer(50, 2),
        "M4T": ly.layer(50, 25),
        "PRB": ly.layer(189, 4),
    }

    # Track all top-level metal drawn per layer for exact DRC/short checking!
    top_metal: dict[str, pya.Region] = {k: pya.Region() for k in ("M2", "M3", "M4")}
    top_vias: dict[str, pya.Region] = {k: pya.Region() for k in ("V2", "V3")}

    def rect(lk: str, x1: float, y1: float, x2: float, y2: float, record: bool = True):
        bx = pya.Box(g5(min(x1, x2)), g5(min(y1, y2)), g5(max(x1, x2)), g5(max(y1, y2)))
        top.shapes(L[lk]).insert(bx)
        if record and lk in top_metal:
            top_metal[lk].insert(bx)
        if record and lk in top_vias:
            top_vias[lk].insert(bx)

    def via_pad(vk: str, mb: str, mt: str, cx: float, cy: float, nx: int = 1, ny: int = 1, record: bool = True):
        # IHP V2.b1/V3.b1: >=4x4 or dense multi-row via arrays require >=0.29 um space -> 0.50 um pitch
        pitch = 0.50 if (nx * ny >= 9) else 0.42
        x0 = cx - 0.5 * (nx - 1) * pitch
        y0 = cy - 0.5 * (ny - 1) * pitch
        for ix in range(nx):
            for iy in range(ny):
                vx, vy = x0 + ix * pitch, y0 + iy * pitch
                rect(vk, vx - 0.095, vy - 0.095, vx + 0.095, vy + 0.095, record=record)
        phw = 0.5 * (nx - 1) * pitch + 0.19
        phh = 0.5 * (ny - 1) * pitch + 0.19
        rect(mb, cx - phw, cy - phh, cx + phw, cy + phh, record=record)
        rect(mt, cx - phw, cy - phh, cx + phw, cy + phh, record=record)

    # Import all 3 unique macros (fix safe stdcell pSD.b notches in dig_backend!)
    c_dig, bb_dig = import_clean_macro(ly, DIG_GDS, "dig", fix_psd=True)
    c_sup, bb_sup = import_clean_macro(ly, SUP_GDS, "sup", fix_psd=False)
    c_slc, bb_slc = import_clean_macro(ly, SLICE_GDS, "slc", fix_psd=False)

    # Zero-overlap Rev4 Floorplan inside 854.40 x 313.74 um!
    # Bottom SAR row lifted to Y=7.00 um to accommodate widened low-R M3 VDPWR/VGND (0.80 um),
    # vin_p/vin_n (0.90 um), and vref (1.60 um) South buses PLUS a 3.20 um inter-row M4/M3 vref super-trunk!
    X_DIG, Y_DIG = 0.00, 9.30
    X_SUP, Y_SUP = 313.60, 10.20
    SLC_W, SLC_H = snap(bb_slc.width()), snap(bb_slc.height())
    Y_TOP_ROW = snap(311.80 - SLC_H)
    SLICE_POS = [
        (428.80, 7.00),       # Slice 0 (bottom-left;  Y=[7.00..153.48])
        (641.80, 7.00),       # Slice 1 (bottom-right; Y=[7.00..153.48])
        (428.80, Y_TOP_ROW),  # Slice 2 (top-left;     Y=[165.32..311.80])
        (641.80, Y_TOP_ROW),  # Slice 3 (top-right;    Y=[165.32..311.80])
    ]

    DIG_W = snap(bb_dig.width())
    DIG_H = snap(bb_dig.height())
    # MY reflection (x -> X_DIG + DIG_W - x): rot=2 (180) + mirrx=True
    t_dig_my = pya.Trans(2, True, g5(X_DIG + DIG_W), g5(Y_DIG))
    top.insert(pya.CellInstArray(c_dig.cell_index(), t_dig_my))
    top.insert(pya.CellInstArray(c_sup.cell_index(), pya.Trans(g5(X_SUP), g5(Y_SUP))))
    for sx, sy in SLICE_POS:
        top.insert(pya.CellInstArray(c_slc.cell_index(), pya.Trans(g5(sx), g5(sy))))

    # Verify zero macro bbox overlap and strict containment inside 854.40 x 313.74 um
    bboxes = [
        ("dig_backend", X_DIG, Y_DIG, X_DIG + DIG_W, Y_DIG + DIG_H),
        ("analog_support", X_SUP, Y_SUP, X_SUP + bb_sup.width(), Y_SUP + bb_sup.height()),
    ] + [(f"sar_slice_{i}", sx, sy, sx + bb_slc.width(), sy + bb_slc.height()) for i, (sx, sy) in enumerate(SLICE_POS)]
    for name, x1, y1, x2, y2 in bboxes:
        print(f"  placed {name:16s}: X=[{x1:6.2f}..{x2:6.2f}], Y=[{y1:6.2f}..{y2:6.2f}]")
        assert 0.0 <= x1 < x2 <= DIE_W and 0.0 <= y1 < y2 <= DIE_H, f"{name} outside 4x2 die!"
    for i in range(len(bboxes)):
        for j in range(i + 1, len(bboxes)):
            a, b_ = bboxes[i], bboxes[j]
            if not (a[3] <= b_[1] or b_[3] <= a[1] or a[4] <= b_[2] or b_[4] <= a[2]):
                raise AssertionError(f"Macro overlap between {a[0]} and {b_[0]}!")

    # Snapshot EXACT existing macro metal regions BEFORE drawing any top-level routing!
    macro_obs = {
        lk: pya.Region(top.begin_shapes_rec(L[lk]))
        for lk in ("M2", "M3", "M4")
    }
    # Separate non-SRAM dig_backend M4 (for verifying SRAM power drop columns!)
    dig_top_m4 = pya.Region(c_dig.shapes(L["M4"])).transformed(t_dig_my)

    def is_clear(lk: str, x1: float, y1: float, x2: float, y2: float, pad: float = 0.28, chk_macro: bool = True, chk_top: bool = True) -> bool:
        bx = pya.Region(pya.Box(g5(min(x1, x2) - pad), g5(min(y1, y2) - pad), g5(max(x1, x2) + pad), g5(max(y1, y2) + pad)))
        if chk_macro and not (macro_obs[lk] & bx).is_empty():
            return False
        if chk_top and not (top_metal[lk] & bx).is_empty():
            return False
        return True

    # ------------------------------------------------------------------------
    # 1. Official 10 Full-Height Metal4 Power Stripes (VDPWR & VGND)
    #    Co-linear with dig_backend West/East PDN, analog_support, and 2x2 SAR Bank!
    # ------------------------------------------------------------------------
    sup_vss_x = snap(X_SUP + sup_labels["vss"][0][1])
    sup_vdd_x = snap(X_SUP + sup_labels["vdd"][0][1])
    slc0_vss_x = snap(SLICE_POS[0][0] + slc_labels["vss"][0][1])
    slc0_vdd_x = snap(SLICE_POS[0][0] + slc_labels["vdd"][0][1])
    slc1_vss_x = snap(SLICE_POS[1][0] + slc_labels["vss"][0][1])
    slc1_vdd_x = snap(SLICE_POS[1][0] + slc_labels["vdd"][0][1])

    # Reflect unique dig_backend PDN stripes into top coords + add West-edge full-height VGND [0.00..2.20] & VDPWR [2.98..5.18]!
    # (dig_backend v12 has full-height VPWR at dig_X=300.82..303.02 -> top_X=2.98..5.18, and VGND at dig_X=288.34..290.54 -> top_X=15.46..17.66;
    #  top_X=[0.00..2.20] is 0.34 um clear of dig_X=303.46 M4 wire and >= 2.10 um official TT27a width -> 10 UNIQUE non-duplicate stripes!)
    dig_pdn_top = sorted({(pnet, snap(X_DIG + DIG_W - x2_d), snap(X_DIG + DIG_W - x1_d)) for pnet, x1_d, x2_d in dig_pdn}, key=lambda t: t[1])
    if len(dig_pdn_top) == 4:
        # All 4 dig_backend full-height M4 PDN stripes (West VGND/VDPWR + East VGND/VDPWR) are co-linear!
        pwr_stripes = list(dig_pdn_top)
        all_dig_pwr_top = list(dig_pdn_top)
    else:
        pwr_stripes = [
            ("VGND",  0.00, 2.20),
            ("VDPWR", 2.98, 5.18),
        ]
        for item in dig_pdn_top:
            if not any(abs(item[1] - p[1]) < 0.1 for p in pwr_stripes):
                pwr_stripes.append(item)
        all_dig_pwr_top = dig_pdn_top + [("VGND", 15.46, 17.66)]
    pwr_stripes.extend([
        ("VGND",  snap(sup_vss_x - 1.20),  snap(sup_vss_x + 1.20)),
        ("VDPWR", snap(sup_vdd_x - 1.20),  snap(sup_vdd_x + 1.20)),
        ("VGND",  snap(slc0_vss_x - 1.20), snap(slc0_vss_x + 1.20)),
        ("VDPWR", snap(slc0_vdd_x - 1.20), snap(slc0_vdd_x + 1.20)),
        ("VGND",  snap(slc1_vss_x - 1.20), snap(slc1_vss_x + 1.20)),
        ("VDPWR", snap(slc1_vdd_x - 1.20), snap(slc1_vdd_x + 1.20)),
    ])
    assert len(pwr_stripes) == len(set(pwr_stripes)) == 10, f"Expected 10 unique power stripes, got {pwr_stripes}"
    for pname, x1, x2 in pwr_stripes:
        rect("M4", x1, 0.0, x2, DIE_H)
        rect("M4P", x1, 0.0, x2, DIE_H, record=False)
        xc = snap(0.5 * (x1 + x2))
        top.shapes(L["M4P"]).insert(pya.Text(pname, g5(xc), g5(156.87)))
        top.shapes(L["M4T"]).insert(pya.Text(pname, g5(xc), g5(156.87)))

    # Global Horizontal M3 Power Trunks:
    #   West/Center (X=0.2..424.0): VGND at Y=7.35 (w=0.90), VDPWR at Y=8.55 (w=0.90) — dual-sided West+East feed for SRAM & dig!
    #   East (X=414.0..851.0):      VGND at Y=0.60 (w=0.80), VDPWR at Y=1.75 (w=0.80) — 2.67x wider low-R trunks below sar_slice_0/1!
    Y_VGND_W, Y_VDPWR_W = 7.35, 8.55
    Y_VGND_E, Y_VDPWR_E = 0.60, 1.75
    x_w_min = 0.20
    x_e_max = max(x2 for _, _, x2 in pwr_stripes) - 0.1
    rect("M3", x_w_min, Y_VGND_W - 0.45, sup_vdd_x + 1.20, Y_VGND_W + 0.45)
    rect("M3", x_w_min, Y_VDPWR_W - 0.45, sup_vdd_x + 1.20, Y_VDPWR_W + 0.45)
    rect("M3", sup_vss_x - 1.20, Y_VGND_E - 0.40, x_e_max, Y_VGND_E + 0.40)
    rect("M3", sup_vss_x - 1.20, Y_VDPWR_E - 0.40, x_e_max, Y_VDPWR_E + 0.40)
    for pn, x1, x2 in pwr_stripes:
        xc = snap(0.5 * (x1 + x2))
        if xc <= sup_vdd_x + 2.0:
            via_pad("V3", "M3", "M4", xc, Y_VGND_W if pn == "VGND" else Y_VDPWR_W, nx=4, ny=2)
        if xc >= sup_vss_x - 2.0:
            via_pad("V3", "M3", "M4", xc, Y_VGND_E if pn == "VGND" else Y_VDPWR_E, nx=4, ny=2)
    # Connect West-side dig_backend VGND stripe (15.46..17.66) down into Y_VGND_W (verify clear M4 in Y=8..14.2)!
    for pn, x1, x2 in all_dig_pwr_top:
        if any(abs(x1 - px1) < 0.1 for _, px1, _ in pwr_stripes):
            continue
        xc = snap(0.5 * (x1 + x2))
        yt = Y_VGND_W if pn == "VGND" else Y_VDPWR_W
        rect("M4", x1, yt - 0.45, x2, Y_DIG + 4.0)
        via_pad("V3", "M3", "M4", xc, yt, nx=4, ny=2)

    # REAL PHYSICAL SRAM POWER STITCHING (VDD! <-> VDDARRAY! bridges + ALL clear VDDARRAY! & VSS! drops to M3 power trunks!)
    t_sram_top = t_dig_my * sram_tr_local
    sram_vdd_top = sorted(
        [(snap(b.left * 1e-3), snap(b.bottom * 1e-3), snap(b.right * 1e-3), snap(b.top * 1e-3))
         for r in sram_pwr_rects["VDD!"]
         for b in [pya.Box(g5(r[0]), g5(r[1]), g5(r[2]), g5(r[3])).transformed(t_sram_top)]]
    )
    sram_vdda_top = sorted(
        [(snap(b.left * 1e-3), snap(b.bottom * 1e-3), snap(b.right * 1e-3), snap(b.top * 1e-3))
         for r in sram_pwr_rects["VDDARRAY!"]
         for b in [pya.Box(g5(r[0]), g5(r[1]), g5(r[2]), g5(r[3])).transformed(t_sram_top)]]
    )
    sram_vss_top = sorted(
        [(snap(b.left * 1e-3), snap(b.bottom * 1e-3), snap(b.right * 1e-3), snap(b.top * 1e-3))
         for r in sram_pwr_rects["VSS!"]
         for b in [pya.Box(g5(r[0]), g5(r[1]), g5(r[2]), g5(r[3])).transformed(t_sram_top)]]
    )
    # 1) Bridge co-linear VDD! <-> VDDARRAY! gaps inside SRAM on M4!
    n_sram_br = 0
    for ax1, ay1, ax2, ay2 in sram_vdda_top:
        for bx1, by1, bx2, by2 in sram_vdd_top:
            if abs(ax1 - bx1) < 0.05 and by1 > ay2:
                br_box = pya.Region(pya.Box(g5(ax1 - 0.25), g5(ay2 + 0.05), g5(ax2 + 0.25), g5(by1 - 0.05)))
                if (dig_top_m4 & br_box).is_empty():
                    rect("M4", ax1, ay2 - 0.20, ax2, by1 + 0.20)
                    n_sram_br += 1
    # 2) Drop ALL unobstructed VDDARRAY!, central VDD!, and VSS! columns South to Y_VDPWR_W / Y_VGND_W!
    n_sram_vdd_drop, n_sram_vss_drop = 0, 0
    vdd_bot_cols = [r for r in sram_vdda_top + sram_vdd_top if r[1] <= Y_DIG + 4.2]
    for x1, y1, x2, _ in vdd_bot_cols:
        chk = pya.Region(pya.Box(g5(x1 - 0.26), g5(Y_VDPWR_W - 0.60), g5(x2 + 0.26), g5(y1 - 0.02)))
        if (dig_top_m4 & chk).is_empty():
            rect("M4", x1, Y_VDPWR_W - 0.45, x2, y1 + 0.30)
            via_pad("V3", "M3", "M4", snap(0.5 * (x1 + x2)), Y_VDPWR_W, nx=4, ny=2)
            n_sram_vdd_drop += 1
    for x1, y1, x2, _ in sram_vss_top:
        if y1 <= Y_DIG + 4.2:
            chk = pya.Region(pya.Box(g5(x1 - 0.26), g5(Y_VGND_W - 0.60), g5(x2 + 0.26), g5(y1 - 0.02)))
            if (dig_top_m4 & chk).is_empty():
                rect("M4", x1, Y_VGND_W - 0.45, x2, y1 + 0.30)
                via_pad("V3", "M3", "M4", snap(0.5 * (x1 + x2)), Y_VGND_W, nx=4, ny=2)
                n_sram_vss_drop += 1
    print(f"  SRAM physical power stitch: {n_sram_br} VDD!<->VDDARRAY! M4 bridges, {n_sram_vdd_drop} VDPWR drops, {n_sram_vss_drop} VGND drops")
    assert n_sram_br >= 16 and n_sram_vdd_drop >= 10 and n_sram_vss_drop >= 10, "SRAM power stitch incomplete!"

    # ------------------------------------------------------------------------
    # 2. Official 43 North Digital Pins (Metal4, exact DEF template coords!)
    #    Monotone Left->Right order, ZERO modulo wrap, collision-free stubs!
    # ------------------------------------------------------------------------
    dig_north_y = snap(Y_DIG + DIG_H)  # 302.60
    n_conn_ivs = []
    pin_pairs = []
    tpl_xs = [snap(0.5 * (x1 + x2)) for _, _, x1, _, x2, _ in tpl_pins]
    for pname, pdir, x1, y1, x2, y2 in tpl_pins:
        rect("M4", x1, y1, x2, y2)
        rect("M4P", x1, y1, x2, y2, record=False)
        xc_p, yc_p = snap(0.5 * (x1 + x2)), snap(0.5 * (y1 + y2))
        top.shapes(L["M4P"]).insert(pya.Text(pname, g5(xc_p), g5(yc_p)))
        top.shapes(L["M4T"]).insert(pya.Text(pname, g5(xc_p), g5(yc_p)))
        assert pname in dig_labels, f"Missing dig_backend pin {pname}!"
        l_dig, px_d, py_d = dig_labels[pname][0]
        xa_d, ya_d = snap(X_DIG + DIG_W - px_d), snap(Y_DIG + py_d)
        # Ensure vertical M3 at xa_d never comes within 0.65 um of any OTHER pin's vertical M3 at xc_p
        xa_m3 = xa_d
        if any(abs(xa_m3 - ox) < 0.68 and abs(ox - xc_p) > 0.05 for ox in tpl_xs):
            xa_m3 = snap(xa_d + 0.72)
        pin_pairs.append((pname, xc_p, y1, xa_d, xa_m3, ya_d, l_dig))
        n_conn_ivs.append((pname, min(xc_p, xa_m3), max(xc_p, xa_m3)))

    n_trk_map, n_trks = pack_intervals(n_conn_ivs, gap=0.62)
    print(f"  North 43-pin digital corridor (monotone MY-aligned): {n_trks} tracks (height={313.24 - dig_north_y:.2f} um)")
    assert n_trks <= 17, f"North corridor overflow: {n_trks} tracks > 17!"
    y_nc0 = snap(dig_north_y + 0.64)
    n_pitch = 0.51
    for pname, xc_p, y1_p, xa_d, xa_m3, ya_d, l_dig in pin_pairs:
        tk = n_trk_map[pname]
        yt = snap(y_nc0 + tk * n_pitch)
        assert yt <= y1_p + 0.20, f"North track y={yt} too close to V3 at {y1_p + 0.50}"
        # Stub out of dig_backend onto M3 at xa_m3 (compact 0.30 um V2 pad at y_exit=dig_north_y+0.12 -> 0.22 um clear of track 0!)
        y_exit = snap(dig_north_y + 0.12)
        if l_dig == 10:  # M2
            rect("M2", xa_d - 0.11, ya_d - 0.11, xa_d + 0.11, y_exit + 0.11)
            if abs(xa_m3 - xa_d) > 0.01:
                rect("M2", min(xa_d, xa_m3) - 0.11, y_exit - 0.11, max(xa_d, xa_m3) + 0.11, y_exit + 0.11)
            rect("V2", xa_m3 - 0.095, y_exit - 0.095, xa_m3 + 0.095, y_exit + 0.095)
            rect("M2", xa_m3 - 0.150, y_exit - 0.150, xa_m3 + 0.150, y_exit + 0.150)
            rect("M3", xa_m3 - 0.150, y_exit - 0.150, xa_m3 + 0.150, y_exit + 0.150)
        elif l_dig == 30:  # M3
            rect("M3", xa_d - 0.11, ya_d - 0.11, xa_d + 0.11, y_exit + 0.11)
            xa_m3 = xa_d
        else:  # M4
            rect("M4", xa_d - 0.14, ya_d - 0.14, xa_d + 0.14, y_exit + 0.14)
            via_pad("V3", "M3", "M4", xa_d, y_exit)
            xa_m3 = xa_d
        rect("M3", xa_m3 - 0.11, y_exit - 0.11, xa_m3 + 0.11, yt + 0.11)
        # Compact 0.30 um IHP-legal via pad (0.19 cut + 0.055 enc -> >= 0.21 um M2.b at 0.51 um pitch!)
        rect("V2", xa_m3 - 0.095, yt - 0.095, xa_m3 + 0.095, yt + 0.095)
        rect("M2", xa_m3 - 0.150, yt - 0.150, xa_m3 + 0.150, yt + 0.150)
        rect("M3", xa_m3 - 0.150, yt - 0.150, xa_m3 + 0.150, yt + 0.150)
        rect("M2", min(xa_m3, xc_p) - 0.11, yt - 0.11, max(xa_m3, xc_p) + 0.11, yt + 0.11)
        rect("V2", xc_p - 0.095, yt - 0.095, xc_p + 0.095, yt + 0.095)
        rect("M2", xc_p - 0.150, yt - 0.150, xc_p + 0.150, yt + 0.150)
        rect("M3", xc_p - 0.150, yt - 0.150, xc_p + 0.150, yt + 0.150)
        rect("M3", xc_p - 0.11, yt - 0.11, xc_p + 0.11, y1_p + 0.52)
        via_pad("V3", "M3", "M4", xc_p, y1_p + 0.50)

    # ------------------------------------------------------------------------
    # 3. Official 6 South Analog Pins ua[0..5] -> analog_support + ALL 4 SAR slices!
    #    Rev4B TT analog_pin_check hygiene: keep Y=[0.00, 1.00] um 100% pure Metal4+Metal4.pin
    #    (ZERO Via3 inside Y<=1.0 um!); extend M4 pad to Y=1.65 um and drop Via3/Via2 at Y=1.35 um!
    #      - ua[0] (vin_p): M3 Y=2.95 (w=0.90 um, 3x wider -> ~42 Ohm typ!)
    #      - ua[1] (vin_n): M3 Y=4.20 (w=0.90 um, 3x wider -> ~42 Ohm typ!)
    #      - ua[2] (vref) : M3 Y=5.85 (w=1.60 um, 5x wider -> ~14 Ohm to decap!) PLUS
    #                       3.20 um inter-row M4/M3 vref super-trunk at Y=157.80 (~3.2 Ohm/col!)
    #      - ua[3..5] (rc_in, atest, rc_out): M2 Y=1.35, 0.72, 1.98 (zero M2 pad crossing, zero M3 crossing with ua[0..2]!)
    # ------------------------------------------------------------------------
    ua_names = ["vin_p", "vin_n", "vref", "rc_in", "atest", "rc_out"]
    ua_y_bus = [2.95, 4.20, 5.85, 1.35, 0.72, 1.98]
    ua_w_bus = [0.90, 0.90, 1.60, 0.24, 0.24, 0.24]
    ua_pin_boxes: list[tuple[float, float, float, float]] = []
    for i, anet in enumerate(ua_names):
        x1 = snap(189.54 - 24.48 * i)
        x2 = snap(x1 + 3.00)
        xc = snap(0.5 * (x1 + x2))
        ua_pin_boxes.append((x1, 0.0, x2, 1.00))
        rect("M4", x1, 0.0, x2, 1.65)
        rect("M4P", x1, 0.0, x2, 1.00, record=False)
        top.shapes(L["M4P"]).insert(pya.Text(f"ua[{i}]", g5(xc), g5(0.50)))
        top.shapes(L["M4T"]).insert(pya.Text(f"ua[{i}]", g5(xc), g5(0.50)))
        via_pad("V3", "M3", "M4", xc, 1.35, nx=4, ny=1)
        yb = ua_y_bus[i]
        wb = ua_w_bus[i]
        if anet == "vref":
            rect("M3", xc - 0.80, 1.35, xc + 0.80, yb + wb * 0.5)
            x_end = snap(SLICE_POS[1][0] + slc_labels["vref"][0][1] + 1.20)
            rect("M3", xc - 0.80, yb - wb * 0.5, x_end, yb + wb * 0.5)
            # Tap into analog_support vref trunk (4x3 V3 array!)
            xs_v = snap(X_SUP + sup_labels["vref"][0][1])
            via_pad("V3", "M3", "M4", xs_v, yb, nx=4, ny=3)
            rect("M4", xs_v - 1.15, yb - 0.80, xs_v + 1.15, Y_SUP + 1.2)
            # Tap into BOTH SAR column co-linear vref M4 trunks (full height -> feeds ALL 4 SAR slices 0,1,2,3!)
            for col_sx in (SLICE_POS[0][0], SLICE_POS[1][0]):
                xs_a = snap(col_sx + slc_labels["vref"][0][1])
                via_pad("V3", "M3", "M4", xs_a, yb, nx=4, ny=3)
                rect("M4", xs_a - 1.15, yb - 0.80, xs_a + 1.15, SLICE_POS[2][1] + 2.0)
        elif anet in ("vin_p", "vin_n"):
            rect("M3", xc - 0.45, 1.35, xc + 0.45, yb + wb * 0.5)
            x_end = snap(SLICE_POS[1][0] + slc_labels["vin_n"][0][1] + 1.0)
            rect("M3", xc - 0.45, yb - wb * 0.5, x_end, yb + wb * 0.5)
            px_sl, py_sl = slc_labels[anet][0][1], slc_labels[anet][0][2]
            # Bottom row (Slices 0 & 1): direct V3->M4 tap straight into pin!
            for idx_s in (0, 1):
                sx, sy = SLICE_POS[idx_s]
                xs_a, ys_a = snap(sx + px_sl), snap(sy + py_sl)
                via_pad("V3", "M3", "M4", xs_a, yb, nx=2, ny=2)
                rect("M4", xs_a - 0.40, min(yb, ys_a) - 0.40, xs_a + 0.40, max(yb, ys_a) + 0.25)
            # Top row (Slices 2 & 3): rise cleanly on M4 at X_slc=0.05 (vin_n) & 0.58 (vin_p),
            # keeping M3 completely clear of SLC's first M3 spine (X_slc=1.66) so highway M3 bridges land at X_slc=1.15!
            for idx_s in (2, 3):
                sx, sy = SLICE_POS[idx_s]
                xs_a, ys_a = snap(sx + px_sl), snap(sy + py_sl)
                x_rise = snap(sx + (0.58 if anet == "vin_p" else 0.05))
                assert is_clear("M4", x_rise - 0.13, yb, x_rise + 0.13, sy + 2.0, pad=0.22), f"{anet} riser blocked at X={x_rise}"
                via_pad("V3", "M3", "M4", x_rise, yb, nx=1, ny=2)
                if anet == "vin_p":
                    # Jog right on M4 inside the clean gap Y=162.80 (above inter-row VREF trunk at Y=157.80!) into vin_p
                    y_gap = 162.80
                    rect("M4", x_rise - 0.13, yb - 0.35, x_rise + 0.13, y_gap + 0.15)
                    rect("M4", x_rise - 0.13, y_gap - 0.15, xs_a + 0.15, y_gap + 0.15)
                    rect("M4", xs_a - 0.18, y_gap - 0.15, xs_a + 0.18, ys_a + 0.25)
                else:
                    # Rise on M4 at X=sx+0.05 to Y=162.80 gap, bridge East on M3 under vin_p, rise to M4 into vin_n!
                    y_gap = 162.80
                    assert is_clear("M3", x_rise, y_gap - 0.15, xs_a, y_gap + 0.15, pad=0.22), f"vin_n M3 gap blocked at Y={y_gap}"
                    rect("M4", x_rise - 0.13, yb - 0.35, x_rise + 0.13, y_gap + 0.19)
                    via_pad("V3", "M3", "M4", x_rise, y_gap)
                    rect("M3", x_rise - 0.15, y_gap - 0.15, xs_a + 0.15, y_gap + 0.15)
                    via_pad("V3", "M3", "M4", xs_a, y_gap)
                    rect("M4", xs_a - 0.18, y_gap - 0.19, xs_a + 0.18, ys_a + 0.25)
        else:
            # rc_in, atest, rc_out -> route cleanly on M2 under dig_backend/analog_support (zero M3 crossing with ua[0..2]!)
            _, px_s, py_s = sup_labels[anet][0]
            xs_a, ys_a = snap(X_SUP + px_s), snap(Y_SUP + py_s)
            via_pad("V2", "M2", "M3", xc, 1.35, nx=2, ny=1)
            rect("M2", xc - 0.18, min(1.35, yb) - wb * 0.5, xc + 0.18, max(1.35, yb) + wb * 0.5)
            rect("M2", min(xc, xs_a) - 0.15, yb - wb * 0.5, max(xc, xs_a) + 0.15, yb + wb * 0.5)
            via_pad("V2", "M2", "M3", xs_a, yb)
            via_pad("V3", "M3", "M4", xs_a, yb)
            rect("M4", xs_a - 0.18, yb - 0.18, xs_a + 0.18, ys_a + 0.20)

    # ------------------------------------------------------------------------
    # 4. Pre-compute ALL dig_backend East pin Ys (to keep M3 highway exits >= 0.55 um clear of every dig East pin!)
    # ------------------------------------------------------------------------
    dig_to_sup = [
        ("ana_vernier[4]",   "v4"),
        ("ana_vernier[3]",   "v3"),
        ("ana_vernier[2]",   "v2"),
        ("ana_vernier[1]",   "v1"),
        ("ana_vernier[0]",   "v0"),
        ("ana_ext_clk",      "ext_clk"),
        ("ana_ena",          "ena"),
        ("ana_rst_n",        "rst_n"),
        ("ana_sel_ro",       "sel_ro"),
        ("ana_mode_1x",      "mode_1x"),
        ("ana_clk_div4",     "clk_div4"),
        ("ana_ets_trig",     "ets_trig"),
        ("ana_ets_en",       "ets_en"),
        ("ana_atest_sel[0]", "atest_s0"),
        ("ana_atest_sel[1]", "atest_s1"),
        ("ana_ro_trim[1]",   "ro_b1"),
        ("ana_ro_trim[2]",   "ro_b2"),
        ("ana_ro_trim[0]",   "ro_b0"),
    ]
    all_dig_east_names = (
        [d for d, _ in dig_to_sup]
        + ["ana_mode_8b"]
        + [f"s_eoc[{k}]" for k in range(4)]
        + [f"s{s}_d[{k}]" for s in range(4) for k in range(12)]
    )
    all_dig_east_ys = [snap(Y_DIG + dig_labels[n][0][2]) for n in all_dig_east_names]

    def y_clear_of_dig_east_pins(y: float) -> bool:
        return all(abs(y - dy) >= 0.58 for dy in all_dig_east_ys)

    sup_pairs = []
    for dname, sname in dig_to_sup:
        _, px_d, py_d = dig_labels[dname][0]
        _, px_s, py_s = sup_labels[sname][0]
        xd, yd = snap(X_DIG + DIG_W - px_d), snap(Y_DIG + py_d)
        xs, ys = snap(X_SUP + px_s), snap(Y_SUP + py_s)
        sup_pairs.append((dname, sname, xd, yd, xs, ys))
    sup_pairs.sort(key=lambda t: t[4])  # Left->Right by SUP pin X!

    # ------------------------------------------------------------------------
    # 5. Pre-compute EXACT clear drop-through X columns for all 15 SAR slice North pins!
    #    Each pin at Y_slc=154.09 drops down through sar_logic_slice (jumping under top vdd & bot vss M4 bars on M3)
    #    straight into Y_slc=[86..118] (32 um empty M4 highway)!
    # ------------------------------------------------------------------------
    # Detect exact horizontal M4 VDD (top) & VSS (bottom) tie-bars inside sar_async_slice_1v2 parametrically!
    slc_ly_tmp = pya.Layout(); slc_ly_tmp.read(str(SLICE_GDS))
    slc_top_tmp = slc_ly_tmp.top_cell()
    slc_m4_loc = pya.Region(slc_top_tmp.begin_shapes_rec(slc_ly_tmp.find_layer(50, 0)))
    slc_m3_loc = pya.Region(slc_top_tmp.begin_shapes_rec(slc_ly_tmp.find_layer(30, 0)))
    slc_hbars = sorted({
        (snap(sh.box.bottom * slc_ly_tmp.dbu), snap(sh.box.top * slc_ly_tmp.dbu))
        for sh in slc_top_tmp.shapes(slc_ly_tmp.find_layer(50, 0)).each()
        if (not sh.is_text()) and sh.box.width() * slc_ly_tmp.dbu > 100.0 and sh.box.height() * slc_ly_tmp.dbu < 2.0
    })
    assert len(slc_hbars) >= 2, f"Expected >=2 SAR logic horizontal M4 tie-bars, got {slc_hbars}"
    slc_vss_bar_lo, slc_vss_bar_hi = slc_hbars[-2]
    slc_vdd_bar_lo, slc_vdd_bar_hi = slc_hbars[-1]
    Y_JT1 = snap(slc_vdd_bar_hi + 0.45)
    Y_JT2 = snap(slc_vdd_bar_lo - 0.45)
    Y_JB1 = snap(slc_vss_bar_hi + 0.45)
    Y_JB2 = snap(slc_vss_bar_lo - 0.45)
    print(f"  Parametric SAR M4 bars: VSS=[{slc_vss_bar_lo:.2f}..{slc_vss_bar_hi:.2f}], VDD=[{slc_vdd_bar_lo:.2f}..{slc_vdd_bar_hi:.2f}]")

    slc_pin_drop_x: dict[str, float] = {}
    slc_dig_pins = ["mode_8b", "eoc", "samp"] + [f"d{k}" for k in range(12)]
    for spn in slc_dig_pins:
        px = slc_labels[spn][0][1]
        best = None
        for dx10 in range(0, 60, 2):
            for sgn in (1, -1):
                x = snap(px + sgn * dx10 / 10.0)
                r_m4 = slc_m4_loc & pya.Region(pya.Box(g5(x - 0.30), g5(Y_JB1), g5(x + 0.30), g5(Y_JT2)))
                r_m3_t = slc_m3_loc & pya.Region(pya.Box(g5(x - 0.30), g5(Y_JT2 - 0.15), g5(x + 0.30), g5(Y_JT1 + 0.10)))
                r_m3_b = slc_m3_loc & pya.Region(pya.Box(g5(x - 0.30), g5(Y_JB2 - 0.15), g5(x + 0.30), g5(Y_JB1 + 0.10)))
                if r_m4.is_empty() and r_m3_t.is_empty() and r_m3_b.is_empty():
                    best = x
                    break
            if best is not None:
                break
        assert best is not None, f"No drop-through X found for slice pin {spn} (px={px})!"
        slc_pin_drop_x[spn] = best

    def drop_into_slice_pin(slc_idx: int, spn: str, y_hwy_top: float) -> float:
        """Connect horizontal M4 highway track at y_hwy_top up to slice pin spn."""
        sx, sy = SLICE_POS[slc_idx]
        px_loc, py_loc = slc_labels[spn][0][1], slc_labels[spn][0][2]
        xd_loc = slc_pin_drop_x[spn]
        xa_pin, ya_pin = snap(sx + px_loc), snap(sy + py_loc)
        xa_drp = snap(sx + xd_loc)
        rect("M4", min(xa_pin, xa_drp) - 0.12, ya_pin - 0.12, max(xa_pin, xa_drp) + 0.12, ya_pin + 0.12)
        y_t1, y_t2 = snap(sy + Y_JT1), snap(sy + Y_JT2)
        via_pad("V3", "M3", "M4", xa_drp, y_t1)
        rect("M3", xa_drp - 0.11, y_t2 - 0.11, xa_drp + 0.11, y_t1 + 0.11)
        via_pad("V3", "M3", "M4", xa_drp, y_t2)
        y_b1, y_b2 = snap(sy + Y_JB1), snap(sy + Y_JB2)
        rect("M4", xa_drp - 0.11, y_b1 - 0.11, xa_drp + 0.11, y_t2 + 0.11)
        via_pad("V3", "M3", "M4", xa_drp, y_b1)
        rect("M3", xa_drp - 0.11, y_b2 - 0.11, xa_drp + 0.11, y_b1 + 0.11)
        via_pad("V3", "M3", "M4", xa_drp, y_b2)
        rect("M4", xa_drp - 0.11, min(y_hwy_top, y_b2) - 0.11, xa_drp + 0.11, max(y_hwy_top, y_b2) + 0.11)
        return xa_drp

    # Exact parametric trunk-bridge X endpoints (Rev4 SUP + SAR slice)
    X_SUP_BR_L = snap(sup_vss_x - 2.30)
    X_SLC0_BR_R = snap(SLICE_POS[0][0] + 1.15)
    X_SLC0_BR_L = snap(slc0_vss_x - 2.30)
    X_SLC1_BR_R = snap(SLICE_POS[1][0] + 1.15)

    def route_horiz_across_trunks(x_start: float, x_end: float, y: float, cross_sup_trunks: bool, cross_slc_trunks: bool, sup_bridge_layer: str = "M3"):
        """Route a horizontal M4 wire from x_start to x_end at y, automatically bridging under
        analog_support right M4 trunks and/or sar_slice_0/2 right M4 trunks + vin_p/vin_n risers!"""
        jumps = []
        if cross_sup_trunks and x_start < X_SUP_BR_L + 0.5 and x_end > X_SLC0_BR_R - 0.3:
            jumps.append((X_SUP_BR_L, X_SLC0_BR_R, sup_bridge_layer))
        if cross_slc_trunks and x_start < X_SLC0_BR_L + 0.5 and x_end > X_SLC1_BR_R - 0.3:
            jumps.append((X_SLC0_BR_L, X_SLC1_BR_R, "M3"))
        cur_x = x_start
        for ja, jb, blayer in jumps:
            if ja > cur_x:
                rect("M4", cur_x - 0.11, y - 0.11, ja + 0.11, y + 0.11)
            if blayer == "M3":
                via_pad("V3", "M3", "M4", ja, y)
                rect("M3", ja - 0.11, y - 0.11, jb + 0.11, y + 0.11)
                via_pad("V3", "M3", "M4", jb, y)
            else:
                via_pad("V3", "M3", "M4", ja, y)
                via_pad("V2", "M2", "M3", snap(ja + 0.50), y)
                rect("M3", ja - 0.11, y - 0.11, snap(ja + 0.50) + 0.11, y + 0.11)
                rect("M2", snap(ja + 0.50) - 0.11, y - 0.11, snap(jb - 0.50) + 0.11, y + 0.11)
                via_pad("V2", "M2", "M3", snap(jb - 0.50), y)
                rect("M3", snap(jb - 0.50) - 0.11, y - 0.11, jb + 0.11, y + 0.11)
                via_pad("V3", "M3", "M4", jb, y)
            cur_x = jb
        if x_end > cur_x:
            rect("M4", cur_x - 0.11, y - 0.11, x_end + 0.11, y + 0.11)

    def find_clear_hwy_ys(y_lo: float, y_hi: float, count: int, cross_slc_trunks: bool, allow_m2_sup: bool = False, pitch: float = 0.62, chk_dig_pins: bool = True) -> list[tuple[float, str]]:
        """Scan [y_lo..y_hi] using exact macro_obs + top_metal (and optionally clear of dig East pins) to find `count` 100%-clear horizontal tracks!"""
        found = []
        y = snap(y_lo)
        while y <= y_hi and len(found) < count:
            ok = (
                (not chk_dig_pins or y_clear_of_dig_east_pins(y))
                and is_clear("M4", X_SUP + 0.6, y - 0.11, X_SUP_BR_L - 0.3, y + 0.11, pad=0.25)
                and is_clear("M4", X_SLC0_BR_R + 0.1, y - 0.11, X_SLC0_BR_L - 0.3, y + 0.11, pad=0.25)
                and (not cross_slc_trunks or (
                    is_clear("M3", X_SLC0_BR_L - 0.2, y - 0.11, X_SLC1_BR_R + 0.2, y + 0.11, pad=0.24)
                    and is_clear("M4", X_SLC1_BR_R + 0.1, y - 0.11, 835.0, y + 0.11, pad=0.25)
                ))
            )
            if ok:
                if is_clear("M3", X_SUP_BR_L - 0.2, y - 0.11, X_SLC0_BR_R + 0.2, y + 0.11, pad=0.24):
                    found.append((y, "M3"))
                    y = snap(y + pitch)
                    continue
                elif allow_m2_sup and is_clear("M2", X_SUP_BR_L + 0.2, y - 0.11, X_SLC0_BR_R - 0.2, y + 0.11, pad=0.24):
                    found.append((y, "M2"))
                    y = snap(y + pitch)
                    continue
            y = snap(y + 0.10)
        return found

    # ------------------------------------------------------------------------
    # 6. Wire ALL 53 dig_backend <-> sar_slice_0..3 Signals + 4 ph0..3 Clocks!
    #    PLANAR ZERO-CROSSING ASSIGNMENT:
    #      Inside each slice's Y_slc=[86..118] highway, vertical drops come down from Y_slc=118.5
    #      and horizontal trunks enter from the LEFT (X_slc=0).
    #      Assigning HIGHER Y to FURTHER-RIGHT drop X (descending Y as drop X decreases!)
    #      guarantees 100% PLANAR L-SHAPED ROUTING ON M4 WITH ZERO CROSSINGS!!
    # ------------------------------------------------------------------------
    # First reserve 4 vertical M4 columns in X=[320.0..324.4] (still inside SUP empty M4 X_sup=[0..12]!)
    # Actually we have X=[308.0..324.6] = 16.6 um, and the 18 SUP signals only use Y=[240..312] in X=[308.2..319.0]!
    # Below Y=240 (Y=[18..240]), the ENTIRE X=[308.0..324.6] (27 vertical columns!) is 100% FREE!!

    # Build net lists per row!
    # Bottom Row (Y_top highway inside [88.5..119.5], crossing SLC0 right trunks inside [88.5..109.5]):
    #   Slice 1 (crosses SLC0 trunks!): 13 nets (s1_d[0..11], s_eoc[1]) + ph1 -> 14 nets in [88.6..109.5]!
    #   Slice 0 (does NOT cross SLC0 trunks!): 13 nets (s0_d[0..11], s_eoc[0]) + mode_8b + ph0 -> 15 nets in [100..119.5]!
    #Wait: Slice 1 nets cross OVER Slice 0's body! If Slice 1 nets sit BELOW Slice 0 nets (lower Y),
    #      will Slice 0's vertical drops (from Y=120.5 down to Slice 0's tracks) cross Slice 1's horizontal tracks?
    #      NO!! BECAUSE SLICE 0's TRACKS ARE AT HIGHER Y (ABOVE SLICE 1's TRACKS)!!
    #      OMG!! GENIUS!!
    #        - Slice 1 tracks sit at LOWER Y (Y = 88.6..98.0): pass straight through Slice 0 below ALL Slice 0 drops!
    #        - Slice 0 tracks sit at HIGHER Y (Y = 98.8..119.0): drop down from Y=120.5 and NEVER reach down to Y=98.0!
    #      AND within EACH slice, sorting tracks so FURTHER-RIGHT drop_x gets HIGHER Y makes ALL 29 tracks 100% PLANAR!!

    # Exact same planar rule for Top Row (Slices 2 & 3, highway inside Y_slc=[86..118] -> Y_top=[243.4..275.4]):
    #   - Slice 3 tracks (14 nets: s3_d[0..11], eoc3, ph3) sit at LOWER Y (Y_top in [243.8..265.0], where SLC2 M3 trunks are empty!)
    #   - Slice 2 tracks (14 nets: s2_d[0..11], eoc2, ph2) sit at HIGHER Y (above Slice 3 tracks, in [256..275.0], no SLC2 trunk crossing!)
    #   Wait: check SUP M4 body ends at Y_sup=250 (Y_top=268.0)! So we need 28 tracks inside Y_top=[243.8..267.6] (`23.8 um`)!
    #   Let's check how many clear tracks `find_clear_hwy_ys` finds in `[243.8..267.6]` with `allow_m2_sup=True`!

    # Bottom row track allocation (100% PLANAR! Rightmost drop_x gets LOWEST Y, leftmost drop_x gets HIGHEST Y!
    # Each slice gets its OWN mode_8b branch (from ana_mode_8b's single gap track!) at the TOP of its own group so
    # SLC0.mode_8b stops at X_slc=30.82 and NEVER crosses SLC0's drops, while SLC1.mode_8b passes BELOW all SLC0 drops!)
    s1_nets = [(f"s1_d[{k}]", f"d{k}", 1) for k in range(12)] + [("s_eoc[1]", "eoc", 1)]
    s0_nets = [(f"s0_d[{k}]", f"d{k}", 0) for k in range(12)] + [("s_eoc[0]", "eoc", 0)]
    s1_nets.sort(key=lambda t: slc_pin_drop_x[t[1]], reverse=True)
    s0_nets.sort(key=lambda t: slc_pin_drop_x[t[1]], reverse=True)
    bot_s1_ordered = [(None, "samp", 1)] + s1_nets + [("ana_mode_8b", "mode_8b", 1)]    # 15 tracks (cross SLC0 trunks!)
    bot_s0_ordered = [(None, "samp", 0)] + s0_nets + [("ana_mode_8b", "mode_8b", 0)]    # 15 tracks (stop at SLC0!)

    y_bot_lo = snap(SLICE_POS[0][1] + 76.00)
    y_bot_hi = snap(SLICE_POS[0][1] + Y_JB2 - 0.80)
    bot_s1_ys = find_clear_hwy_ys(y_bot_lo, snap(y_bot_lo + 20.0), len(bot_s1_ordered), cross_slc_trunks=True, allow_m2_sup=False, pitch=0.60)
    assert len(bot_s1_ys) == len(bot_s1_ordered), f"Only found {len(bot_s1_ys)}/{len(bot_s1_ordered)} clear tracks for Slice 1!"
    y_after_s1 = snap(bot_s1_ys[-1][0] + 0.65)
    bot_s0_ys = find_clear_hwy_ys(y_after_s1, y_bot_hi, len(bot_s0_ordered), cross_slc_trunks=False, allow_m2_sup=False, pitch=0.60)
    assert len(bot_s0_ys) == len(bot_s0_ordered), f"Only found {len(bot_s0_ys)}/{len(bot_s0_ordered)} clear tracks for Slice 0!"

    # Top row track allocation (100% PLANAR & DEAD-STRAIGHT ABOVE CDAC — ZERO staircase over CDAC!)
    s3_nets = [(f"s3_d[{k}]", f"d{k}", 3) for k in range(12)] + [("s_eoc[3]", "eoc", 3)]
    s2_nets = [(f"s2_d[{k}]", f"d{k}", 2) for k in range(12)] + [("s_eoc[2]", "eoc", 2)]
    s3_nets.sort(key=lambda t: slc_pin_drop_x[t[1]], reverse=True)
    s2_nets.sort(key=lambda t: slc_pin_drop_x[t[1]], reverse=True)
    top_s3_ordered = s3_nets + [("ana_mode_8b", "mode_8b", 3)]                          # 14 tracks (cross SLC2 trunks!)
    top_s2_ordered = s2_nets + [("ana_mode_8b", "mode_8b", 2)]                          # 14 tracks (stop at SLC2!)

    y_top_lo = snap(SLICE_POS[2][1] + 76.00)
    y_top_hi = snap(SLICE_POS[2][1] + Y_JB2 - 0.80)
    top_s3_ys = find_clear_hwy_ys(y_top_lo, snap(y_top_lo + 18.0), len(top_s3_ordered), cross_slc_trunks=True, allow_m2_sup=False, pitch=0.58, chk_dig_pins=False)
    assert len(top_s3_ys) == len(top_s3_ordered), f"Only found {len(top_s3_ys)}/{len(top_s3_ordered)} straight tracks for Slice 3!"
    top_s2_ys = find_clear_hwy_ys(snap(top_s3_ys[-1][0] + 0.62), y_top_hi, len(top_s2_ordered), cross_slc_trunks=False, allow_m2_sup=False, pitch=0.58, chk_dig_pins=False)
    assert len(top_s2_ys) == len(top_s2_ordered), f"Only found {len(top_s2_ys)}/{len(top_s2_ordered)} straight tracks for Slice 2!"

    # Allocate 28 monotone entry Ys inside SUP's empty M4 body [156..218]
    top_entry_ys = []
    ye = 156.00
    while len(top_entry_ys) < 28 and ye < 218.0:
        if y_clear_of_dig_east_pins(ye) and is_clear("M4", X_SUP + 0.1, ye - 0.11, X_SUP_BR_L - 0.3, ye + 0.11, pad=0.25):
            top_entry_ys.append(snap(ye))
            ye = snap(ye + 0.62)
        else:
            ye = snap(ye + 0.10)
    assert len(top_entry_ys) == 28, f"Only found {len(top_entry_ys)}/28 SUP entry Ys!"
    print(f"  Allocated 100%-clear planar highways: Bot(S1={len(bot_s1_ys)}, S0={len(bot_s0_ys)}), Top(entry={top_entry_ys[0]:.1f}..{top_entry_ys[-1]:.1f} -> S3={top_s3_ys[0][0]:.1f}..{top_s3_ys[-1][0]:.1f}, S2={top_s2_ys[0][0]:.1f}..{top_s2_ys[-1][0]:.1f})")

    dig_sar_jobs = []  # (dname, spn, slc_idx, y_gap_exit, y_hwy, sup_blayer, cross_slc)
    for (dname, spn, sidx), (ys, sbl) in zip(bot_s1_ordered, bot_s1_ys):
        if dname is not None:
            dig_sar_jobs.append((dname, spn, sidx, ys, ys, sbl, True))
    for (dname, spn, sidx), (ys, sbl) in zip(bot_s0_ordered, bot_s0_ys):
        if dname is not None:
            dig_sar_jobs.append((dname, spn, sidx, ys, ys, sbl, False))
    top_ordered_all = [(*item, ys, sbl, True) for item, (ys, sbl) in zip(top_s3_ordered, top_s3_ys)]
    top_ordered_all += [(*item, ys, sbl, False) for item, (ys, sbl) in zip(top_s2_ordered, top_s2_ys)]
    assert len(top_ordered_all) == 28
    for (dname, spn, sidx, ys, sbl, cross_slc), y_ent in zip(top_ordered_all, top_entry_ys):
        dig_sar_jobs.append((dname, spn, sidx, y_ent, ys, sbl, cross_slc))

    # Pack ALL 71 unique dig_backend East nets (18 SUP + 53 SAR) into 24 strictly-isolated M2/M4 vertical columns (0 M1!)
    gap_v_ivs = []
    for idx, (dname, sname, xd, yd, xs, ys) in enumerate(sup_pairs):
        yh = snap(301.55 + idx * 0.56)
        gap_v_ivs.append((f"sup:{dname}", min(yd, yh), max(yd, yh)))
    job_coords = []
    mode8b_ys = []
    for jidx, (dname, spn, sidx, y_gap, y_hwy, sbl, cross_slc) in enumerate(dig_sar_jobs):
        _, px_d, py_d = dig_labels[dname][0]
        xd, yd = snap(X_DIG + DIG_W - px_d), snap(Y_DIG + py_d)
        job_coords.append((xd, yd))
        if dname == "ana_mode_8b":
            mode8b_ys.extend([yd, y_gap])
        else:
            gap_v_ivs.append((f"sar:{jidx}", min(yd, y_gap), max(yd, y_gap)))
    gap_v_ivs.append(("sar:ana_mode_8b", min(mode8b_ys), max(mode8b_ys)))

    gap_trk_map, gap_n_trks = pack_intervals(gap_v_ivs, gap=0.70)
    print(f"  Orthogonal gap channel X=[306.0..312.8]: packed all {len(gap_v_ivs)} dig East nets into {gap_n_trks} vertical tracks (capacity=28 strictly isolated M2/M4!)")
    assert gap_n_trks <= 28, f"Gap channel overflow: {gap_n_trks} > 28!"

    def gap_via(vk: str, mb: str, mt: str, cx: float, cy: float):
        """Compact IHP-legal via (0.19 cut + 0.055 enc -> 0.30 pad, >= 0.050 V2.c/V3.c rule on all 4 sides)."""
        rect(vk, cx - 0.095, cy - 0.095, cx + 0.095, cy + 0.095)
        rect(mb, cx - 0.150, cy - 0.150, cx + 0.150, cy + 0.150)
        rect(mt, cx - 0.150, cy - 0.150, cx + 0.150, cy + 0.150)

    def draw_gap_vertical(tk: int, xd: float, yd: float, y_dsts: list[float], x_out: float, exit_to_m4: bool):
        """Route from dig_backend East M3 pin (xd, yd) through strictly-isolated M2 or M4 vertical track `tk` (14 M2 + 14 M4 = 28)."""
        col = tk % 14
        v_layer = ("M2", "M4")[tk // 14]
        xv = snap(X_DIG + DIG_W + 0.15 + col * 0.46)
        y_all = [yd] + list(y_dsts)
        y_lo, y_hi = min(y_all), max(y_all)
        rect("M3", xd - 0.15, yd - 0.10, xv + 0.10, yd + 0.10)
        if v_layer == "M2":
            gap_via("V2", "M2", "M3", xv, yd)
            rect("M2", xv - 0.10, y_lo - 0.10, xv + 0.10, y_hi + 0.10)
            for y_dst in y_dsts:
                gap_via("V2", "M2", "M3", xv, y_dst)
        else:
            gap_via("V3", "M3", "M4", xv, yd)
            rect("M4", xv - 0.10, y_lo - 0.10, xv + 0.10, y_hi + 0.10)
            if exit_to_m4 and col == 13 and abs(x_out - xv) < 0.35:
                # Rightmost M4 gap column connects straight to X_GAP_EXIT on M4 (avoids <0.144 um^2 M3.d island!)
                for y_dst in y_dsts:
                    rect("M4", min(xv, x_out) - 0.10, y_dst - 0.10, max(xv, x_out) + 0.10, y_dst + 0.10)
                return
            for y_dst in y_dsts:
                gap_via("V3", "M3", "M4", xv, y_dst)
        for y_dst in y_dsts:
            rect("M3", min(xv, x_out) - 0.10, y_dst - 0.10, max(xv, x_out) + 0.10, y_dst + 0.10)
            if exit_to_m4:
                gap_via("V3", "M3", "M4", x_out, y_dst)

    # 1) Draw all 18 dig_backend <-> analog_support nets!
    for idx, (dname, sname, xd, yd, xs, ys) in enumerate(sup_pairs):
        yh = snap(301.55 + idx * 0.56)
        assert yh <= 311.60, f"SUP North corridor overflow at {dname}: yh={yh}"
        draw_gap_vertical(gap_trk_map[f"sup:{dname}"], xd, yd, [yh], xs, exit_to_m4=True)
        rect("M4", xs - 0.11, ys - 0.15, xs + 0.11, yh + 0.11)
    print(f"  Wired all {len(sup_pairs)} dig_backend <-> analog_support nets cleanly (Y_h=301.55..{301.55+(len(sup_pairs)-1)*0.56:.2f})")

    # 2) Draw all 53 dig_backend <-> sar_slice_0..3 nets (Bottom Row dead-straight; Top Row planar staircase inside SUP empty M4!)
    # X_GAP_EXIT = X_SUP ensures even col=13 M3 jumper has area 0.57x0.30 = 0.171 um^2 > 0.144 um^2 (M3.d = 0!)
    X_GAP_EXIT = X_SUP
    m8_dsts = [j[3] for j in dig_sar_jobs if j[0] == "ana_mode_8b"]
    m8_xd, m8_yd = next(c for j, c in zip(dig_sar_jobs, job_coords) if j[0] == "ana_mode_8b")
    draw_gap_vertical(gap_trk_map["sar:ana_mode_8b"], m8_xd, m8_yd, m8_dsts, X_GAP_EXIT, exit_to_m4=True)

    top_k = 0
    for jidx, ((dname, spn, sidx, y_gap, y_hwy, sbl, cross_slc), (xd, yd)) in enumerate(zip(dig_sar_jobs, job_coords)):
        if dname != "ana_mode_8b":
            draw_gap_vertical(gap_trk_map[f"sar:{jidx}"], xd, yd, [y_gap], X_GAP_EXIT, exit_to_m4=True)
        xa_drp = drop_into_slice_pin(sidx, spn, y_hwy)
        if abs(y_gap - y_hwy) < 0.01:
            route_horiz_across_trunks(X_GAP_EXIT, xa_drp, y_hwy, cross_sup_trunks=True, cross_slc_trunks=cross_slc, sup_bridge_layer=sbl)
        else:
            # 100% planar descending-xj staircase INSIDE SUP's 100%-empty M4 body!
            xj = snap(X_SUP_BR_L - 2.40 - top_k * 0.66)
            top_k += 1
            assert xj >= 390.0 and y_gap < y_hwy - 10.0, f"SUP staircase invariant broken: xj={xj}, {y_gap}->{y_hwy}"
            rect("M4", X_GAP_EXIT - 0.11, y_gap - 0.11, xj + 0.11, y_gap + 0.11)
            rect("M4", xj - 0.11, y_gap - 0.11, xj + 0.11, y_hwy + 0.11)
            route_horiz_across_trunks(xj, xa_drp, y_hwy, cross_sup_trunks=True, cross_slc_trunks=cross_slc, sup_bridge_layer=sbl)

    # ------------------------------------------------------------------------
    # 7. Wire ALL 4 analog_support ph0..3 -> sar_slice_0..3.samp Clocks!
    #    - ph2 & ph3 (Top Row): go straight EAST on M3 along the 1.80 um empty North corridor ABOVE SLC2/3 (Y=312.40, 313.05)!
    #    - ph0 & ph1 (Bottom Row): drop straight DOWN on M4 inside the 1.96 um 100%-empty vertical M4 slot X=[423.85, 424.55]
    #      (between SUP vref at 423.16 and SLC0 vin_n at 425.12 — ALL horizontal highways cross this slot on M3/M2, ZERO M4 conflict!)
    #      into bot_s0_ys[-1] and bot_s1_ys[-1], bridging under vin_n/vin_p on M3 straight into SLC0.samp and SLC1.samp!
    # ------------------------------------------------------------------------
    # ph2 & ph3 -> top edge M3 direct to SLC2.samp & SLC3.samp!
    for ph_name, sidx, yh_top in [("ph2", 2, 312.40), ("ph3", 3, 313.05)]:
        _, px_s, py_s = sup_labels[ph_name][0]
        xs, ys = snap(X_SUP + px_s), snap(Y_SUP + py_s)
        sx, sy = SLICE_POS[sidx]
        x_samp, y_samp = snap(sx + slc_labels["samp"][0][1]), snap(sy + slc_labels["samp"][0][2])
        # Note: SUP North M3 tracks for idx 0..17 end at Y=312.09; Y=312.40 and 313.05 are ABOVE ALL of them?
        # Wait: yh_sup_max = 301.55 + 17*0.62 = 312.09 -> 312.40 is only 0.31 um above 312.09 (via pad 0.19+0.19=0.38 -> tight!).
        # Instead, use Y=301.55 + (2 or 3)*0.62 ONLY in X=[366..424] (where SUP North M3 tracks ALREADY ended at X <= 353!),
        # then step up to Y=312.40 / 313.05 at X=423.85 / 424.55? EVEN SIMPLER:
        # Step UP on M4 directly from SUP.ph2/ph3 (X=366.98, 371.78) to Y=312.50 / 313.15? Check: SUP North M3 is on M3, M4 vertical
        # crosses M3 freely! And at Y=312.55/313.15, M3 horizontal runs East ABOVE the top SUP M3 track (312.09)!
        # Let's tighten SUP North M3 pitch slightly? 18 tracks x 0.56 = 9.52 -> 301.55..311.07 (leaves 2.67 um ABOVE for ph2 & ph3!!).
        assert is_clear("M3", xs - 0.15, yh_top - 0.11, x_samp + 0.15, yh_top + 0.11, pad=0.24), f"{ph_name} top M3 blocked at Y={yh_top}"
        rect("M4", xs - 0.11, ys - 0.15, xs + 0.11, yh_top + 0.11)
        via_pad("V3", "M3", "M4", xs, yh_top)
        rect("M3", xs - 0.11, yh_top - 0.11, x_samp + 0.11, yh_top + 0.11)
        via_pad("V3", "M3", "M4", x_samp, yh_top)
        rect("M4", x_samp - 0.11, y_samp - 0.15, x_samp + 0.11, yh_top + 0.11)

    # ph0 & ph1 -> East on M3 at Y=301.55 / 302.11 -> down empty M4 slot between SUP.vref right edge and SLC0.vin_n left edge!
    x_slot_ph0 = snap(X_SUP + sup_labels["vref"][0][1] + 1.85)
    x_slot_ph1 = snap(x_slot_ph0 + 0.60)
    for ph_name, sidx, yh_ph, x_slot, y_slc, cross_slc in [
        ("ph0", 0, 301.55, x_slot_ph0, bot_s0_ys[0][0], False),
        ("ph1", 1, 302.11, x_slot_ph1, bot_s1_ys[0][0], True),
    ]:
        _, px_s, py_s = sup_labels[ph_name][0]
        xs, ys = snap(X_SUP + px_s), snap(Y_SUP + py_s)
        assert is_clear("M3", xs - 0.15, yh_ph - 0.11, x_slot + 0.15, yh_ph + 0.11, pad=0.22), f"{ph_name} North M3 blocked"
        assert is_clear("M4", x_slot - 0.11, y_slc - 0.11, x_slot + 0.11, yh_ph + 0.11, pad=0.22), f"{ph_name} M4 slot blocked at X={x_slot}"
        rect("M4", xs - 0.11, ys - 0.15, xs + 0.11, yh_ph + 0.11)
        via_pad("V3", "M3", "M4", xs, yh_ph)
        rect("M3", xs - 0.11, yh_ph - 0.11, x_slot + 0.11, yh_ph + 0.11)
        via_pad("V3", "M3", "M4", x_slot, yh_ph)
        rect("M4", x_slot - 0.11, y_slc - 0.11, x_slot + 0.11, yh_ph + 0.11)
        via_pad("V3", "M3", "M4", x_slot, y_slc)
        rect("M3", x_slot - 0.11, y_slc - 0.11, X_SLC0_BR_R + 0.11, y_slc + 0.11)
        via_pad("V3", "M3", "M4", X_SLC0_BR_R, y_slc)
        xa_samp = drop_into_slice_pin(sidx, "samp", y_slc)
        route_horiz_across_trunks(X_SLC0_BR_R, xa_samp, y_slc, cross_sup_trunks=False, cross_slc_trunks=cross_slc)
    print("  Wired ALL 53 dig_backend <-> sar_slice_0..3 signals + ALL 4 ph0..3 clocks cleanly!")

    # ------------------------------------------------------------------------
    # 7B. Rev4 Low-Resistance 3.20 um Inter-Row M4/M3 VREF Super-Trunk!
    #     Directly bridges analog_support.vref (9.4 pF decap bank) -> SLC0/2.vref -> SLC1/3.vref
    #     across the clean inter-row corridor Y=[156.2..159.4] (below vin_p/n top jog at Y=162.80!).
    # ------------------------------------------------------------------------
    Y_VREF_MID = 157.80
    W_VREF_MID = 3.20
    hw_v = W_VREF_MID * 0.5
    x_sup_vref = snap(X_SUP + sup_labels["vref"][0][1])
    x_slc0_vref = snap(SLICE_POS[0][0] + slc_labels["vref"][0][1])
    x_slc1_vref = snap(SLICE_POS[1][0] + slc_labels["vref"][0][1])
    # Bridge on 3.20 um M3 under ph0/ph1 + SLC2 vin_n/vin_p (X=x_sup_vref..SLICE_POS[0][0]+2.2),
    # run 3.20 um M4 across SLC0/2 gap -> M3 bridge under SLC0/2 vss/vdd -> tie M4 onto x_slc0_vref,
    # M3 bridge under SLC3 vin_n/vin_p -> 3.20 um M4 across SLC1/3 gap -> M3 bridge under SLC1/3 vss/vdd -> tie M4 onto x_slc1_vref!
    vref_m4_spans = [
        (snap(SLICE_POS[0][0] + 2.20), snap(slc0_vss_x - 2.60)),
        (snap(SLICE_POS[1][0] + 2.20), snap(slc1_vss_x - 2.60)),
    ]
    vref_m3_bridges = [
        (snap(x_sup_vref - 1.00), snap(SLICE_POS[0][0] + 3.60)),
        (snap(slc0_vss_x - 4.00), snap(SLICE_POS[1][0] + 3.60)),
        (snap(slc1_vss_x - 4.00), snap(x_slc1_vref + 1.00)),
    ]
    for xb1, xb2 in vref_m4_spans:
        assert is_clear("M4", xb1, Y_VREF_MID - hw_v, xb2, Y_VREF_MID + hw_v, pad=0.25), f"Inter-row VREF M4 blocked [{xb1}..{xb2}]"
        rect("M4", xb1, Y_VREF_MID - hw_v, xb2, Y_VREF_MID + hw_v)
    for xb1, xb2 in vref_m3_bridges:
        assert is_clear("M3", xb1, Y_VREF_MID - hw_v, xb2, Y_VREF_MID + hw_v, pad=0.25), f"Inter-row VREF M3 blocked [{xb1}..{xb2}]"
        rect("M3", xb1, Y_VREF_MID - hw_v, xb2, Y_VREF_MID + hw_v)
    for xv in (
        x_sup_vref,
        snap(SLICE_POS[0][0] + 2.80),
        snap(slc0_vss_x - 3.20),
        x_slc0_vref,
        snap(SLICE_POS[1][0] + 2.80),
        snap(slc1_vss_x - 3.20),
        x_slc1_vref,
    ):
        via_pad("V3", "M3", "M4", xv, Y_VREF_MID, nx=4, ny=5)
    print(f"  Added 3.20 um inter-row M4/M3 VREF super-trunk at Y={Y_VREF_MID:.2f} um (X={x_sup_vref:.1f} -> {x_slc0_vref:.1f} -> {x_slc1_vref:.1f})")

    # Official prBoundary.boundary (189/4)
    rect("PRB", 0.0, 0.0, DIE_W, DIE_H, record=False)

    # Write GDS
    out_gds = PROJ / "layout/tt_um_tt27a_fast_adc.gds"
    opts = pya.SaveLayoutOptions()
    opts.write_context_info = False
    ly.write(str(out_gds), opts)

    # Compute exact Metal4 LEF obstructions: full die minus 0.25 um keepout halos around ALL
    # 43 digital pins, 10 VDPWR/VGND stripes, and 6 South ua[0..5] pads so shuttle router NEVER
    # routes over internal M4 CDAC/highways!
    die_reg = pya.Region(pya.Box(0, 0, g5(DIE_W), g5(DIE_H)))
    m4_keepout = pya.Region()
    halo = 250  # 0.250 um clearance around every external M4 port
    for _, _, x1, y1, x2, y2 in tpl_pins:
        m4_keepout.insert(pya.Box(g5(x1) - halo, g5(y1) - halo, g5(x2) + halo, g5(y2) + halo))
    for _, x1, x2 in pwr_stripes:
        m4_keepout.insert(pya.Box(max(0, g5(x1) - halo), 0, min(g5(DIE_W), g5(x2) + halo), g5(DIE_H)))
    for x1, y1, x2, y2 in ua_pin_boxes:
        m4_keepout.insert(pya.Box(g5(x1) - halo, max(0, g5(y1) - halo), g5(x2) + halo, g5(y2) + halo))
    m4_obs_reg = (die_reg - m4_keepout).merged()
    m4_obs_rects: list[tuple[float, float, float, float]] = []
    for poly in m4_obs_reg.decompose_trapezoids_to_region().each():
        bx = poly.bbox()
        if bx.width() >= 200 and bx.height() >= 200:
            m4_obs_rects.append((bx.left * 1e-3, bx.bottom * 1e-3, bx.right * 1e-3, bx.top * 1e-3))
    m4_obs_rects.sort()
    assert len(m4_obs_rects) >= 10, f"Unexpectedly few Metal4 OBS rectangles: {len(m4_obs_rects)}"

    # Emit Official TT27a LEF (matching ihp_tt_block_4x2_pgvdd.def + full M1-M4 OBS!)
    lef_lines = [
        "VERSION 5.7 ;",
        'BUSBITCHARS "[]" ;',
        'DIVIDERCHAR "/" ;',
        "MACRO tt_um_tt27a_fast_adc",
        "  CLASS BLOCK ;",
        "  FOREIGN tt_um_tt27a_fast_adc 0.000 0.000 ;",
        "  ORIGIN 0.000 0.000 ;",
        f"  SIZE {DIE_W:.3f} BY {DIE_H:.3f} ;",
    ]
    for pname, pdir, x1, y1, x2, y2 in tpl_pins:
        lef_lines.extend([
            f"  PIN {pname}",
            f"    DIRECTION {pdir} ;",
            "    USE SIGNAL ;",
            "    PORT",
            "      LAYER Metal4 ;",
            f"        RECT {x1:.3f} {y1:.3f} {x2:.3f} {y2:.3f} ;",
            "    END",
            f"  END {pname}",
        ])
    if os.environ.get("EMIT_ANALOG_LEF_PINS", "0") == "1":
        for idx_u, (ux1, uy1, ux2, uy2) in enumerate(ua_pin_boxes):
            lef_lines.extend([
                f"  PIN ua[{idx_u}]",
                "    DIRECTION INOUT ;",
                "    USE ANALOG ;",
                "    PORT",
                "      LAYER Metal4 ;",
                f"        RECT {ux1:.3f} {uy1:.3f} {ux2:.3f} {uy2:.3f} ;",
                "    END",
                f"  END ua[{idx_u}]",
            ])
    for pnet, puse in (("VDPWR", "POWER"), ("VGND", "GROUND")):
        lef_lines.extend([
            f"  PIN {pnet}",
            "    DIRECTION INOUT ;",
            f"    USE {puse} ;",
            "    PORT",
            "      LAYER Metal4 ;",
        ])
        for pn, x1, x2 in pwr_stripes:
            if pn == pnet:
                lef_lines.append(f"        RECT {x1:.3f} 0.000 {x2:.3f} {DIE_H:.3f} ;")
        lef_lines.extend(["    END", f"  END {pnet}"])
    lef_lines.extend([
        "  OBS",
        "    LAYER Metal1 ;",
        f"      RECT 0.000 0.000 {DIE_W:.3f} {DIE_H:.3f} ;",
        "    LAYER Metal2 ;",
        f"      RECT 0.000 0.000 {DIE_W:.3f} {DIE_H:.3f} ;",
        "    LAYER Metal3 ;",
        f"      RECT 0.000 0.000 {DIE_W:.3f} {DIE_H:.3f} ;",
        "    LAYER Metal4 ;",
    ])
    for ox1, oy1, ox2, oy2 in m4_obs_rects:
        lef_lines.append(f"      RECT {ox1:.3f} {oy1:.3f} {ox2:.3f} {oy2:.3f} ;")
    lef_lines.extend([
        "  END",
        "END tt_um_tt27a_fast_adc",
        "END LIBRARY",
    ])
    out_lef = PROJ / "layout/tt_um_tt27a_fast_adc.lef"
    out_lef.write_text("\n".join(lef_lines) + "\n")
    print(f"  Emitted tt_um_tt27a_fast_adc.lef with {len(m4_obs_rects)} Metal4 OBS rectangles (pins & ua[0..5] carved out by 0.25 um)")

    # Audit EVERY layer against official TT27a valid_layers_ihp_sg13cmos5l (parsing sg13cmos5l.lyp layer names)!
    sys.path.insert(0, str(TT_TPL_DIR))
    from precheck_tech_data import valid_layers_ihp_sg13cmos5l  # noqa: E402
    import xml.etree.ElementTree as ET
    lyp_map: dict[tuple[int, int], str] = {}
    lyp_path = PDK5L / "libs.tech/klayout/tech/sg13cmos5l.lyp"
    for p in ET.parse(lyp_path).getroot().findall(".//properties"):
        nm = p.findtext("name") or ""
        src = p.findtext("source") or ""
        m = re.match(r"(\d+)/(\d+)", src)
        if m and nm:
            lyp_map[(int(m.group(1)), int(m.group(2)))] = nm.split()[0]

    used = []
    for li in ly.layer_indices():
        info = ly.get_info(li)
        cnt = sum(c.shapes(li).size() for c in ly.each_cell())
        if cnt:
            used.append((info.layer, info.datatype, cnt))
    forbidden = [(l, d, c) for l, d, c in used if (l, d) in ((126, 0), (126, 2), (126, 25), (67, 0), (134, 0), (160, 0), (36, 0))]
    invalid = [(l, d, lyp_map.get((l, d), f"{l}/{d}"), c) for l, d, c in used if lyp_map.get((l, d), "") not in valid_layers_ihp_sg13cmos5l]
    summary = {
        "top_cell": "tt_um_tt27a_fast_adc",
        "gds": str(out_gds.relative_to(PROJ)),
        "lef": str(out_lef.relative_to(PROJ)),
        "die_um": [DIE_W, DIE_H],
        "die_area_mm2": round(DIE_W * DIE_H * 1e-6, 5),
        "n_digital_pins": len(tpl_pins),
        "n_analog_pins": len(ua_names),
        "n_power_stripes": len(pwr_stripes),
        "sram_vdd_bridges": n_sram_br,
        "sram_vdpwr_drops": n_sram_vdd_drop,
        "sram_vgnd_drops": n_sram_vss_drop,
        "n_intermacro_nets_wired": len(sup_pairs) + 53 + 4,
        "used_layer_count": len(used),
        "forbidden_layers_count": len(forbidden),
        "invalid_layers_count": len(invalid),
        "invalid_layers": invalid,
    }
    (PROJ / "layout/tt27a_top_summary.json").write_text(json.dumps(summary, indent=2) + "\n")
    print(json.dumps(summary, indent=2))
    assert len(forbidden) == 0, f"Forbidden TT27a layers found: {forbidden}"
    assert len(invalid) == 0, f"Non-whitelisted TT27a layers found: {invalid}"


if __name__ == "__main__":
    build_tt27a_top()
