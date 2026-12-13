#!/usr/bin/env python3
"""
SiGeLink-Ultra Wave-2A Official-Template Tiny Tapeout IHP Top-Level Assemblies
==============================================================================
Builds BOTH official-template, strictly TopMetal2-free TT IHP top assemblies:
  1. Option B (`tt_um_sigelink_digital_4x2_top`):
       - Exact official `ihp_tt_block_4x2_pgvdd.def` outline: 854.400 x 313.740 um
       - prBoundary.boundary (189/4) = (0, 0) .. (854.400, 313.740)
       - Wave 1 digital macro (`wave1_optB_signoff`, 393.600 x 313.740, r0, NO MY-flip)
         at (0.0, 0.0) -> all 43 North Metal4 pins match template DEF to 0 nm!
       - Wave 2A analog strip (`tt_canary_optB_4x2_analog`, 438.07 x 297.30) at (404.0, 4.0)
       - 66 straight parallel Metal3 center-gutter bridges + continuous ptap1 substrate guard
       - Wide TopMetal1 (>= 3.0/6.0 um) VDPWR/VGND stripes + wide M5/TM1 power bridges
         with dense TopVia1 arrays (ZERO A* routing on power!)
       - Strictly 45 official ports (43 digital + VDPWR + VGND); ZERO rogue ports,
         ZERO VAPWR, ZERO ua[], ZERO TopMetal2, ZERO ThickGateOx!
  2. Option A (`tt_um_sigelink_analog_2x2_top`):
       - Exact official `ihp_tt_analog_2x2.def` outline: 419.520 x 313.740 um
       - prBoundary.boundary (189/4) = (0, 0) .. (419.520, 313.740)
       - Wave 2A analog strip (`tt_canary_optA_2x2_analog`) on West half (2.0, 1.0)
       - Wave 1 digital macro (`wave1_optA_signoff`, 220.800 x 313.740, r0, NO MY-flip)
         on East half (198.720, 0.0)
       - 58 direct center-gutter digital<->analog bridges + continuous ptap1 substrate guard
       - 43 top-edge official Metal4 digital pins routed across top Metal5/Metal4 corridors
         to exact `ihp_tt_analog_2x2.def` coordinates (x=29.76..191.04, y=313.24)
       - 8 bottom-edge official TopMetal1 ua[0..7] pins at exact DEF coordinates
         (x=19.68..191.04, y=1.0, 1.75x2.0 um)
       - Wide TopMetal1 VDPWR, VGND, and VAPWR (5.0 um custom 3.3V analog rail, explicitly
         documented as OpenMPW/custom-rail platform requirement per M2 P0-13)
       - Strictly 54 official ports (43 digital + 8 ua[0..7] + VDPWR + VGND + VAPWR);
         ZERO rogue ports, ZERO TopMetal2!

Usage:
  QT_QPA_PLATFORM=offscreen klayout -b -r layout/top_assemblies/build_tt_top_assemblies.py
  Optional env: TT_ONLY=optB | optA
"""

import hashlib
import heapq
import json
import os
import re
import shutil
import subprocess
import sys
import tempfile
import xml.etree.ElementTree as ET
from collections import Counter
from pathlib import Path
import pya

HERE = Path(__file__).resolve().parent
BASE_DIR = HERE.parent.parent
OUT_DIR = Path(os.environ.get("TOP_OUT_DIR", str(HERE)))
OUT_DIR.mkdir(parents=True, exist_ok=True)

# IHP SG13G2 GDS Layer/Datatype constants
L_ACT   = (1, 0)
L_PSD   = (14, 0)
L_CONT  = (6, 0)
L_M1    = (8, 0)
L_V1    = (19, 0)
L_M2    = (10, 0)
L_V2    = (29, 0)
L_M3    = (30, 0)
L_V3    = (49, 0)
L_M4    = (50, 0)
L_M4_P  = (50, 2)
L_M4_T  = (50, 25)
L_V4    = (66, 0)
L_M5    = (67, 0)
L_TV1   = (125, 0)
L_TM1   = (126, 0)
L_TM1_P = (126, 2)
L_TM1_T = (126, 25)
L_PRB   = (189, 4)  # prBoundary.boundary in IHP SG13G2 (verified in precheck_tech_data.py!)

PIN_AND_TEXT_LAYERS = [
    (8, 2), (8, 25), (10, 2), (10, 25), (30, 2), (30, 25),
    (50, 2), (50, 25), (67, 2), (67, 25), (126, 2), (126, 25),
    (189, 0), (189, 4),
]


def dbu(um: float) -> int:
    return int(round(um * 1000.0))


def snap(um: float, g: float = 0.005) -> float:
    return round(round(um / g) * g, 4)


def box_um(x1: float, y1: float, x2: float, y2: float) -> pya.Box:
    return pya.Box(dbu(min(x1, x2)), dbu(min(y1, y2)), dbu(max(x1, x2)), dbu(max(y1, y2)))


def add_rect(cell, li, x1, y1, x2, y2):
    cell.shapes(li).insert(box_um(x1, y1, x2, y2))


def find_pdk() -> Path:
    cand = os.environ.get("PDK_ROOT", "")
    for p in [
        Path(cand) / "ihp-sg13g2" if cand else None,
        Path(cand) if cand else None,
        Path.home() / ".local/eda/pdks/ihp-sg13g2",
    ]:
        if p and (p / "libs.ref/sg13g2_stdcell/cdl/sg13g2_stdcell.cdl").is_file():
            return p
    raise RuntimeError("Could not find IHP SG13G2 PDK stdcell CDL (set PDK_ROOT)")


def parse_def_template(def_path: Path):
    """Parse DIEAREA and exact official PINS from Tiny Tapeout template DEF."""
    txt = def_path.read_text()
    m_die = re.search(r"DIEAREA\s+\(\s*0\s+0\s*\)\s+\(\s*(\d+)\s+(\d+)\s*\)\s*;", txt)
    assert m_die, f"Missing DIEAREA in {def_path}"
    w_um = int(m_die.group(1)) / 1000.0
    h_um = int(m_die.group(2)) / 1000.0
    pins = {}
    pat = re.compile(
        r"-\s+(\S+)\s+\+\s+NET\s+\S+\s+\+\s+DIRECTION\s+(\S+)\s+\+\s+USE\s+(\S+)\s+"
        r"\+\s+PORT\s+\+\s+LAYER\s+(\S+)\s+\(\s*(-?\d+)\s+(-?\d+)\s*\)\s+\(\s*(-?\d+)\s+(-?\d+)\s*\)\s+"
        r"\+\s+PLACED\s+\(\s*(-?\d+)\s+(-?\d+)\s*\)\s+\S+\s*;"
    )
    for m in pat.finditer(txt):
        nm, direc, use, lyr, lx, by, rx, ty, ox, oy = m.groups()
        x1 = (int(ox) + int(lx)) / 1000.0
        y1 = (int(oy) + int(by)) / 1000.0
        x2 = (int(ox) + int(rx)) / 1000.0
        y2 = (int(oy) + int(ty)) / 1000.0
        pins[nm] = {"dir": direc, "use": use, "layer": lyr, "rect": (x1, y1, x2, y2)}
    return w_um, h_um, pins


def parse_lef_pins(lef_path: Path):
    """Parse signal & power pin rects from a macro LEF."""
    txt = lef_path.read_text()
    sig_pins = {}
    pwr_pins = {}
    for nm, direc, use, body in re.findall(
        r"PIN\s+(\S+)\s+DIRECTION\s+(\S+)\s*;\s+USE\s+(\S+)\s*;(.*?)END\s+\1", txt, re.S
    ):
        rects = []
        for lyr, x1, y1, x2, y2 in re.findall(
            r"LAYER\s+(\S+)\s*;\s+RECT\s+(\S+)\s+(\S+)\s+(\S+)\s+(\S+)\s*;", body
        ):
            rects.append((lyr, float(x1), float(y1), float(x2), float(y2)))
        if use in ("POWER", "GROUND"):
            pwr_pins[nm] = rects
        elif rects:
            sig_pins[nm] = rects
    return sig_pins, pwr_pins


def extract_text_pins(ly, cell, ox, oy):
    """Return dict pin_name -> (layer_num, gx, gy) from text labels in cell."""
    out = {}
    for li in ly.layer_indices():
        info = ly.get_info(li)
        if info.datatype == 25 and info.layer in (8, 10, 30, 50, 67, 126):
            for sh in cell.shapes(li).each():
                if sh.is_text():
                    nm = sh.text.string
                    out.setdefault(nm, []).append((info.layer, sh.dtext.x + ox, sh.dtext.y + oy))
    return out


def copy_subcell_clean(dst_ly, src_gds: Path, prefix: str, strip_top_pins=True):
    """Copy a GDS macro into dst_ly with unique prefixed cell names; strip child pin/text/boundary on top."""
    src_ly = pya.Layout()
    src_ly.read(str(src_gds))
    src_top = src_ly.top_cell()
    cell_map = {}
    for ci in range(src_ly.cells()):
        sc = src_ly.cell(ci)
        cname = f"{prefix}_{sc.name}" if sc.cell_index() != src_top.cell_index() else f"{prefix}_{sc.name}"
        cell_map[sc.cell_index()] = dst_ly.create_cell(cname)

    strip_set = set(PIN_AND_TEXT_LAYERS) if strip_top_pins else set()
    # Strip text labels (x,25) from all child cells to prevent rogue port promotion,
    # and strip metal pin shapes (x,2) ONLY from stdcells / non-foundry-device cells —
    # NEVER strip Metal2.pin (10,2) from npn13G2* PyCells (required by sg13g2_maximal emi2Pin -> transG2!).
    leaf_text_strip = {(8, 25), (10, 25), (30, 25), (50, 25), (67, 25), (126, 25)}
    leaf_pin_strip  = {(8, 2), (10, 2), (30, 2), (50, 2), (67, 2), (126, 2)}
    for ci in range(src_ly.cells()):
        sc = src_ly.cell(ci)
        dc = cell_map[ci]
        is_src_top = (ci == src_top.cell_index())
        is_foundry_dev = any(k in sc.name.lower() for k in ("npn13g2", "rfcmim", "cmim", "rppd", "rhigh", "rsil", "svaricap"))
        for li in src_ly.layer_indices():
            info = src_ly.get_info(li)
            if is_src_top and (info.layer, info.datatype) in strip_set:
                continue
            if strip_top_pins and (info.layer, info.datatype) in leaf_text_strip:
                continue
            if strip_top_pins and (not is_foundry_dev) and (info.layer, info.datatype) in leaf_pin_strip:
                continue
            dli = dst_ly.layer(info.layer, info.datatype)
            dc.shapes(dli).insert(sc.shapes(li))
        for inst in sc.each_inst():
            ni = inst.cell_inst.dup()
            ni.cell_index = cell_map[inst.cell_index].cell_index()
            dc.insert(ni)
    return cell_map[src_top.cell_index()], src_top.name


def add_via_stack(ly, cell, x, y, l_from, l_to):
    """Insert DRC-clean SG13G2 via stack between levels 1..6 (1=M1..5=M5, 6=TM1)."""
    x, y = snap(x), snap(y)
    lm = {1: ly.layer(*L_M1), 2: ly.layer(*L_M2), 3: ly.layer(*L_M3), 4: ly.layer(*L_M4), 5: ly.layer(*L_M5), 6: ly.layer(*L_TM1)}
    lv = {1: ly.layer(*L_V1), 2: ly.layer(*L_V2), 3: ly.layer(*L_V3), 4: ly.layer(*L_V4), 5: ly.layer(*L_TV1)}
    for k in range(l_from, l_to):
        if k < 5:
            add_rect(cell, lm[k],     x - 0.19, y - 0.20, x + 0.19, y + 0.20)
            add_rect(cell, lv[k],     x - 0.095, y - 0.095, x + 0.095, y + 0.095)
            add_rect(cell, lm[k + 1], x - 0.19, y - 0.20, x + 0.19, y + 0.20)
        else:
            add_rect(cell, lm[5], x - 0.35, y - 0.35, x + 0.35, y + 0.35)
            add_rect(cell, lv[5], x - 0.21, y - 0.21, x + 0.21, y + 0.21)
            add_rect(cell, lm[6], x - 0.85, y - 0.85, x + 0.85, y + 0.85)


def add_topvia1_array(ly, cell, cx, cy, nx=3, ny=3):
    """Dense nx x ny TopVia1 array connecting wide M5 <-> TopMetal1 power bars (0 DRC)."""
    cx, cy = snap(cx), snap(cy)
    p = 0.84
    sx = (nx - 1) * p + 0.42
    sy = (ny - 1) * p + 0.42
    add_rect(cell, ly.layer(*L_M5),  cx - 0.5 * sx - 0.24, cy - 0.5 * sy - 0.24, cx + 0.5 * sx + 0.24, cy + 0.5 * sy + 0.24)
    add_rect(cell, ly.layer(*L_TM1), cx - 0.5 * sx - 0.48, cy - 0.5 * sy - 0.48, cx + 0.5 * sx + 0.48, cy + 0.5 * sy + 0.48)
    x0 = cx - 0.5 * (nx - 1) * p
    y0 = cy - 0.5 * (ny - 1) * p
    li_tv1 = ly.layer(*L_TV1)
    for ix in range(nx):
        for iy in range(ny):
            vx, vy = snap(x0 + ix * p), snap(y0 + iy * p)
            add_rect(cell, li_tv1, vx - 0.21, vy - 0.21, vx + 0.21, vy + 0.21)
    return nx * ny


def add_via4_array(ly, cell, cx, cy, nx=4, ny=4):
    cx, cy = snap(cx), snap(cy)
    p = 0.44
    sx = (nx - 1) * p + 0.19 + 0.22
    sy = (ny - 1) * p + 0.19 + 0.22
    add_rect(cell, ly.layer(*L_M4), cx - 0.5 * sx, cy - 0.5 * sy, cx + 0.5 * sx, cy + 0.5 * sy)
    add_rect(cell, ly.layer(*L_M5), cx - 0.5 * sx, cy - 0.5 * sy, cx + 0.5 * sx, cy + 0.5 * sy)
    x0 = cx - 0.5 * (nx - 1) * p
    y0 = cy - 0.5 * (ny - 1) * p
    li_v4 = ly.layer(*L_V4)
    for ix in range(nx):
        for iy in range(ny):
            vx, vy = snap(x0 + ix * p), snap(y0 + iy * p)
            add_rect(cell, li_v4, vx - 0.095, vy - 0.095, vx + 0.095, vy + 0.095)
    return nx * ny


def add_ptap_guard_bar(ly, cell, x1, y1, x2, y2):
    """Continuous substrate ptap1 guard strip (Activ + pSD + Cont + M1) in the digital/analog gutter."""
    x1, y1, x2, y2 = snap(x1), snap(y1), snap(x2), snap(y2)
    add_rect(cell, ly.layer(*L_ACT), x1, y1, x2, y2)
    add_rect(cell, ly.layer(*L_PSD), x1 - 0.18, y1 - 0.18, x2 + 0.18, y2 + 0.18)
    add_rect(cell, ly.layer(*L_M1),  x1 + 0.05, y1 + 0.05, x2 - 0.05, y2 - 0.05)
    li_c = ly.layer(*L_CONT)
    cx = snap(0.5 * (x1 + x2))
    y = snap(y1 + 0.40)
    cnt = 0
    while y <= y2 - 0.40:
        add_rect(cell, li_c, cx - 0.08, y - 0.08, cx + 0.08, y + 0.08)
        y = snap(y + 0.50)
        cnt += 1
    return cnt


def strip_blackbox_stubs(spice_text: str) -> str:
    out, lines, i = [], spice_text.splitlines(), 0
    while i < len(lines):
        if lines[i].startswith("* Black-box entry subcircuit"):
            i += 1
            while i < len(lines) and not lines[i].strip().lower().startswith(".ends"):
                i += 1
            i += 1
            continue
        out.append(lines[i])
        i += 1
    return "\n".join(out) + "\n"


def parse_subckt_ports(cdl_text: str, subckt_name: str):
    lines = cdl_text.splitlines()
    for i, ln in enumerate(lines):
        m = re.match(rf"^\s*\.subckt\s+{re.escape(subckt_name)}\s+(.*)$", ln, re.I)
        if m:
            hdr = m.group(1)
            j = i + 1
            while j < len(lines) and lines[j].lstrip().startswith("+"):
                hdr += " " + lines[j].lstrip()[1:]
                j += 1
            return hdr.split()
    raise RuntimeError(f"Subckt {subckt_name} not found!")


def extract_used_stdcells(dig_sp_txt: str, stdcell_cdl_path: Path) -> str:
    """Inline ONLY the sg13g2_* stdcell subckts instantiated by dig_sp_txt (path-free CDL!)."""
    used = set(re.findall(r"\b(sg13g2_[a-zA-Z0-9_]+)\b", dig_sp_txt))
    txt = stdcell_cdl_path.read_text()
    blocks = []
    for m in re.finditer(r"(^\.SUBCKT\s+(\S+).*?^\.ENDS[^\n]*)", txt, re.M | re.S | re.I):
        if m.group(2) in used:
            blocks.append(m.group(1))
    return "\n\n".join(blocks) + "\n"


def write_official_lef(lef_path: Path, macro_name: str, w_um: float, h_um: float, def_pins: dict, pwr_stripes: dict):
    """Emit official Tiny Tapeout LEF matching precheck_pin_check.py verbatim."""
    lines = [
        "VERSION 5.7 ;",
        'BUSBITCHARS "[]" ;',
        'DIVIDERCHAR "/" ;',
        f"MACRO {macro_name}",
        "  CLASS BLOCK ;",
        f"  FOREIGN {macro_name} ;",
        "  ORIGIN 0.000 0.000 ;",
        f"  SIZE {w_um:.3f} BY {h_um:.3f} ;",
    ]
    for pname in sorted(def_pins):
        info = def_pins[pname]
        x1, y1, x2, y2 = info["rect"]
        lines += [
            f"  PIN {pname}",
            f"    DIRECTION {info['dir']} ;",
            f"    USE {info['use']} ;",
            "    PORT",
            f"      LAYER {info['layer']} ;",
            f"        RECT {x1:.3f} {y1:.3f} {x2:.3f} {y2:.3f} ;",
            "    END",
            f"  END {pname}",
        ]
    for pname in sorted(pwr_stripes):
        use = "GROUND" if pname == "VGND" else "POWER"
        lines += [
            f"  PIN {pname}",
            "    DIRECTION INOUT ;",
            f"    USE {use} ;",
            "    PORT",
            "      LAYER TopMetal1 ;",
        ]
        for x1, y1, x2, y2 in pwr_stripes[pname]:
            lines.append(f"        RECT {x1:.3f} {y1:.3f} {x2:.3f} {y2:.3f} ;")
        lines += ["    END", f"  END {pname}"]
    lines += [f"END {macro_name}", "END LIBRARY", ""]
    lef_path.write_text("\n".join(lines))


def stamp_official_pins_in_gds(ly, top, def_pins: dict, pwr_stripes: dict):
    """Stamp exact official Metal4.pin/TopMetal1.pin + text labels in GDS top cell."""
    l_map = {
        "Metal4":    (ly.layer(*L_M4),  ly.layer(*L_M4_P),  ly.layer(*L_M4_T)),
        "TopMetal1": (ly.layer(*L_TM1), ly.layer(*L_TM1_P), ly.layer(*L_TM1_T)),
    }
    for pname, info in sorted(def_pins.items()):
        x1, y1, x2, y2 = info["rect"]
        lm, lp, lt = l_map[info["layer"]]
        add_rect(top, lm, x1, y1, x2, y2)
        add_rect(top, lp, x1, y1, x2, y2)
        top.shapes(lt).insert(pya.DText(pname, pya.DTrans(0.5 * (x1 + x2), 0.5 * (y1 + y2))))
    lm, lp, lt = l_map["TopMetal1"]
    for pname, rects in sorted(pwr_stripes.items()):
        for idx, (x1, y1, x2, y2) in enumerate(rects):
            add_rect(top, lm, x1, y1, x2, y2)
            add_rect(top, lp, x1, y1, x2, y2)
            if idx == 0:
                top.shapes(lt).insert(pya.DText(pname, pya.DTrans(0.5 * (x1 + x2), 0.5 * (y1 + y2))))


def audit_top_gds(ly, top, tile_w, tile_h):
    def cnt(lnum, dt):
        li = ly.find_layer(lnum, dt)
        return pya.Region(top.begin_shapes_rec(li)).count() if li is not None else 0

    bb = top.dbbox()
    li_mim = ly.find_layer(36, 0)
    mim_areas = []
    if li_mim is not None:
        reg_mim = pya.Region(top.begin_shapes_rec(li_mim)).merged()
        for poly in reg_mim.each():
            mim_areas.append(poly.area() * 1e-6)
    mim_area = round(sum(mim_areas), 2)
    mim_max = round(max(mim_areas), 2) if mim_areas else 0.0
    return {
        "bbox_um": [round(bb.left, 3), round(bb.bottom, 3), round(bb.right, 3), round(bb.top, 3)],
        "width_um": round(bb.width(), 3),
        "height_um": round(bb.height(), 3),
        "area_mm2": round((bb.width() * bb.height()) / 1e6, 5),
        "template_w_um": tile_w,
        "template_h_um": tile_h,
        "exact_outline_match": bool(abs(bb.width() - tile_w) < 0.01 and abs(bb.height() - tile_h) < 0.01),
        "topmetal2_134_0_shapes": cnt(134, 0),
        "topvia2_133_0_shapes": cnt(133, 0),
        "thickgateox_44_0_shapes": cnt(44, 0),
        "nometfiller_160_0_shapes": cnt(160, 0),
        "mim_plate_count": len(mim_areas),
        "mim_total_area_um2": mim_area,
        "mim_pct_of_Mim_gR_174720um2": round(mim_area / 174720.0 * 100.0, 2),
        "mim_max_plate_um2": mim_max,
        "mim_g_limit_um2": 5625.0,
        "mim_pass": bool(mim_area < 174720.0 and mim_max <= 5625.0),
    }


def write_top_cdl(cdl_out: Path, top_name: str, top_ports: list, dig_name: str, dig_sp_txt: str,
                  ana_name: str, ana_cdl_txt: str, dig_to_net: dict, ana_to_net: dict, pdk: Path):
    std_txt = extract_used_stdcells(dig_sp_txt, pdk / "libs.ref/sg13g2_stdcell/cdl/sg13g2_stdcell.cdl")
    dig_ports = parse_subckt_ports(dig_sp_txt, dig_name)
    ana_ports = parse_subckt_ports(ana_cdl_txt, ana_name)

    def map_dig(p):
        if p in dig_to_net:
            return dig_to_net[p]
        if p in top_ports:
            return p
        return f"NC_DIG_{p.replace('[', '_').replace(']', '')}"

    def map_ana(p):
        if p in ana_to_net:
            return ana_to_net[p]
        if p in top_ports:
            return p
        raise RuntimeError(f"Unmapped analog port {p} in {top_name}!")

    dig_nets = [map_dig(p) for p in dig_ports]
    ana_nets = [map_ana(p) for p in ana_ports]

    with open(cdl_out, "w") as fp:
        fp.write(f"* Self-Contained Transistor-Level Official-Template CDL for {top_name} (IHP SG13G2)\n")
        fp.write("* Wave-2A: ZERO rogue top ports, ZERO hardcoded paths, 100% official TT template ports!\n\n")
        fp.write(std_txt + "\n")
        fp.write(dig_sp_txt + "\n")
        fp.write(ana_cdl_txt + "\n")
        fp.write(f".SUBCKT {top_name} " + " ".join(top_ports) + "\n")
        fp.write(f"XDIG " + " ".join(dig_nets) + f" {dig_name}\n")
        fp.write(f"XANA " + " ".join(ana_nets) + f" {ana_name}\n")
        fp.write(f".ENDS {top_name}\n")


# =============================================================================
# OPTION B: Official TT 4x2 Digital-Tile Top Assembly (854.400 x 313.740 um)
# =============================================================================
def build_option_b_top(pdk: Path):
    top_name = "tt_um_sigelink_digital_4x2_top"
    def_path = BASE_DIR / "pnr/tt_templates/ihp_tt_block_4x2_pgvdd.def"
    dig_dir  = BASE_DIR / "pnr/tt_2x2_canary_dig/runs/wave1_optB_signoff/final"
    dig_gds  = dig_dir / "gds/tt_um_sigelink_2x2_canary.gds"
    dig_lef  = dig_dir / "lef/tt_um_sigelink_2x2_canary.lef"
    dig_sp   = dig_dir / "spice/tt_um_sigelink_2x2_canary.spice"
    ana_gds  = BASE_DIR / "layout/tt_canary_analog/tt_canary_optB_4x2_analog.gds"
    ana_cdl  = BASE_DIR / "layout/tt_canary_analog/tt_canary_optB_4x2_analog.cdl"

    tile_w, tile_h, def_pins = parse_def_template(def_path)
    dig_sig_lef, dig_pwr_lef = parse_lef_pins(dig_lef)

    print(f"\n=== Building {top_name} ({tile_w:.3f} x {tile_h:.3f} um, Official 4x2 Template) ===", flush=True)
    ly = pya.Layout()
    ly.dbu = 0.001
    top = ly.create_cell(top_name)
    add_rect(top, ly.layer(*L_PRB), 0.0, 0.0, tile_w, tile_h)

    c_dig, dig_orig = copy_subcell_clean(ly, dig_gds, "digB")
    c_ana, ana_orig = copy_subcell_clean(ly, ana_gds, "anaB")
    dig_ox, dig_oy = 0.0, 0.0
    ana_ox, ana_oy = 404.0, 4.0
    top.insert(pya.DCellInstArray(c_dig, pya.DTrans(pya.DVector(dig_ox, dig_oy))))
    top.insert(pya.DCellInstArray(c_ana, pya.DTrans(pya.DVector(ana_ox, ana_oy))))

    # Read exact analog pin coordinates from source GDS before stripping
    ly_a_src = pya.Layout(); ly_a_src.read(str(ana_gds))
    ana_txt = extract_text_pins(ly_a_src, ly_a_src.top_cell(), ana_ox, ana_oy)

    # 66 direct 1:1 digital <-> analog signal bridges (all horizontally aligned -> straight M3 bridges!)
    stitch_sig = [
        ("blk_en_mask[0]", "EN_BIAS"), ("blk_en_mask[1]", "EN_VCO"), ("blk_en_mask[2]", "EN_DIV"),
        ("blk_en_mask[3]", "EN_TX"),   ("blk_en_mask[4]", "EN_LB"),  ("blk_en_mask[5]", "EN_RX"),
        ("blk_en_mask[6]", "EN_EOM"),  ("ch_sel[0]",      "CH_SEL0"),("ch_sel[1]",      "CH_SEL1"),
        ("vco_band[0]",    "VCO_SW0"), ("vco_band[1]",    "VCO_SW1"),("vco_band[2]",    "VCO_SW2"),
        ("vco_band[3]",    "VCO_SW3"), ("vco_div_clk",    "VCO_DIV128_OUT"),
        ("pat_mode[0]",    "PAT_MODE0"),("pat_mode[1]",   "PAT_MODE1"),
        ("can_ro_en",      "CAN_RO_EN"),
        ("rx_os_dac_cfg[0]","OS_B0"),  ("rx_os_dac_cfg[1]","OS_B1"), ("rx_os_dac_cfg[2]","OS_B2"),
        ("rx_os_dac_cfg[3]","OS_B3"),  ("rx_os_dac_cfg[4]","OS_B4"), ("rx_os_sign",      "OS_SIGN"),
        ("rx_cal_squelch", "RX_CAL_SQUELCH"),
        ("eom_pi_code[0]", "EOM_PI0"), ("eom_pi_code[1]", "EOM_PI1"),
        ("eom_vref_dac[0]","EOM_V0"),  ("eom_vref_dac[1]","EOM_V1"), ("eom_vref_dac[2]", "EOM_V2"),
        ("eom_vref_dac[3]","EOM_V3"),  ("eom_vref_dac[4]","EOM_V4"), ("eom_vref_dac[5]", "EOM_V5"),
        ("tx_ser_word[0]", "TX_DIG_DIN"),
        ("rx_los_in",      "RX_LOS_OUT"),
    ]
    for k in range(16):
        stitch_sig.append((f"rx_des_data[{k}]", f"RX_DES_{k}"))
        stitch_sig.append((f"rx_mon_data[{k}]", f"RX_MON_{k}"))

    li_m3 = ly.layer(*L_M3)
    li_m4 = ly.layer(*L_M4)
    dig_to_net = {"VPWR": "VDPWR", "VGND": "VGND"}
    ana_to_net = {"VDPWR": "VDPWR", "VSS": "VGND"}
    # Track vertical Z-jog intervals per xj column AND auto-underpass on M2 if another anaB M3 net blocks west of (ax, ay)
    li_m2 = ly.layer(*L_M2)
    ana_m3_reg = pya.Region(ly_a_src.top_cell().begin_shapes_rec(ly_a_src.find_layer(*L_M3))).transformed(
        pya.Trans(dbu(ana_ox), dbu(ana_oy))
    ).merged()
    zjog_cols = [401.20, 401.70, 402.20, 402.70, 403.20, 403.70]
    zjog_used = {xc: [] for xc in zjog_cols}
    for dp, ap in stitch_sig:
        net_nm = f"INT_{ap}"
        dig_to_net[dp] = net_nm
        ana_to_net[ap] = net_nm
        _, dx1, dy1, dx2, dy2 = dig_sig_lef[dp][0]
        dx = snap(0.5 * (dx1 + dx2) + dig_ox)
        dy = snap(0.5 * (dy1 + dy2) + dig_oy)
        _, ax, ay = ana_txt[ap][0]
        ax, ay = snap(ax), snap(ay)
        # Detect any OTHER anaB M3 net blocking west of (ax, ay) (e.g. VCO_SW2 bus west of VCO_SW3 pin) -> M2 underpass!
        my_a_m3 = ana_m3_reg.interacting(pya.Region(box_um(ax - 0.15, ay - 0.15, ax + 0.15, ay + 0.15)))
        obs_w = (ana_m3_reg - my_a_m3) & pya.Region(box_um(403.80, ay - 0.30, ax - 0.25, ay + 0.30))
        if not obs_w.is_empty():
            x_exit = 404.20
            add_via_stack(ly, top, ax, ay, 2, 3)
            add_rect(top, li_m2, x_exit - 0.12, ay - 0.12, ax + 0.12, ay + 0.12)
            add_via_stack(ly, top, x_exit, ay, 2, 3)
            x_bridge_end = x_exit
        else:
            x_bridge_end = ax + 0.15
        if abs(dy - ay) <= 0.08:
            ym = snap(0.5 * (dy + ay))
            add_rect(top, li_m3, dx - 0.10, ym - 0.12, x_bridge_end, ym + 0.12)
        else:
            ylo, yhi = min(dy, ay), max(dy, ay)
            xj = None
            for cand_x in zjog_cols:
                if all(yhi + 0.45 < olo or ylo - 0.45 > ohi for olo, ohi in zjog_used[cand_x]):
                    xj = cand_x
                    zjog_used[cand_x].append((ylo, yhi))
                    break
            assert xj is not None, f"Option B center gutter Z-jog columns exhausted for {dp}->{ap} ({dy}->{ay})"
            add_rect(top, li_m3, dx - 0.10, dy - 0.12, xj + 0.12, dy + 0.12)
            add_rect(top, li_m3, xj - 0.12, ylo - 0.12, xj + 0.12, yhi + 0.12)
            add_rect(top, li_m3, xj - 0.12, ay - 0.12, x_bridge_end, ay + 0.12)

    # Continuous ptap1 substrate guard bar in center gutter (x=396.5..399.5, y=8.0..306.0)
    # Tied up to VGND TM1 ONLY at y=16.0 and y=296.0 (strictly outside y=49..214 signal bridges!)
    n_grd_c = add_ptap_guard_bar(ly, top, 396.5, 8.0, 399.5, 306.0)
    li_tm1 = ly.layer(*L_TM1)
    li_m5  = ly.layer(*L_M5)
    for y_t in (16.0, 296.0):
        add_via_stack(ly, top, 398.0, y_t, 1, 6)
        add_rect(top, li_tm1, 380.0, y_t - 1.5, 416.0, y_t + 1.5)

    # Wide TopMetal1 Power Grid:
    #   - Keep ALL 11 digital VPWR & 11 digital VGND full-height (0..313.74, w=3.0) TM1 stripes
    #   - Extend ALL 4 analog 6.0um TM1 trunks (VSS @ 416,830; VDPWR @ 426,840) to full height 0..313.74!
    #   - Bridge dig East VGND (380.8) <-> ana West VSS (416.0) directly on TM1 at y=16 & y=296 (above!)
    #   - Bridge dig East VPWR (374.8) <-> ana West VDPWR (426.0) on wide 4.0um M5 underpasses
    #     at y=2.0..6.0 (below ana!) & y=308.0..312.0 (above ana!) with 3x3 TopVia1 arrays (36 TopVia1!)
    pwr_stripes = {"VDPWR": [], "VGND": []}
    for lyr, x1, y1, x2, y2 in dig_pwr_lef["VPWR"]:
        if lyr == "TopMetal1":
            pwr_stripes["VDPWR"].append((x1 + dig_ox, y1 + dig_oy, x2 + dig_ox, y2 + dig_oy))
    for lyr, x1, y1, x2, y2 in dig_pwr_lef["VGND"]:
        if lyr == "TopMetal1":
            pwr_stripes["VGND"].append((x1 + dig_ox, y1 + dig_oy, x2 + dig_ox, y2 + dig_oy))
    # 4 analog 6.0um TM1 trunks extended to full 0..313.74 height
    for net, xc in [("VGND", 416.0), ("VDPWR", 426.0), ("VGND", 830.0), ("VDPWR", 840.0)]:
        pwr_stripes[net].append((xc - 3.0, 0.0, xc + 3.0, tile_h))

    tv1_cnt = 0
    # Bottom VDPWR M5 bridge @ y=1.5 (0.5..2.5, strictly below digB VGND M5 pad @ 3.47 and anaB @ 5.2!)
    add_rect(top, li_m5, 373.0, 0.5, 429.0, 2.5)
    tv1_cnt += add_topvia1_array(ly, top, 374.8, 1.5, nx=2, ny=2)
    tv1_cnt += add_topvia1_array(ly, top, 426.0, 1.5, nx=4, ny=2)
    # Top VDPWR M5 bridge @ y=311.6 (309.8..312.8: merges cleanly into digB VPWR M5 @ 309.65..310.27, clears VGND @ 306.49!)
    add_rect(top, li_m5, 373.0, 309.8, 429.0, 312.8)
    tv1_cnt += add_topvia1_array(ly, top, 374.8, 311.6, nx=2, ny=2)
    tv1_cnt += add_topvia1_array(ly, top, 426.0, 311.6, nx=4, ny=2)
    # Extra VGND TM1 bridge at y=305.0 & y=8.0 between dig East VGND (380.8) and ana West VGND (416.0)
    add_rect(top, li_tm1, 379.5, 294.5, 419.0, 297.5)
    add_rect(top, li_tm1, 379.5, 14.5, 419.0, 17.5)

    stamp_official_pins_in_gds(ly, top, def_pins, pwr_stripes)

    audit = audit_top_gds(ly, top, tile_w, tile_h)
    assert audit["topmetal2_134_0_shapes"] == 0 and audit["topvia2_133_0_shapes"] == 0
    assert audit["thickgateox_44_0_shapes"] == 0, f"Option B MUST have 0 ThickGateOx! Got {audit['thickgateox_44_0_shapes']}"
    assert audit["exact_outline_match"], f"Option B bbox mismatch: {audit}"

    gds_out = OUT_DIR / f"{top_name}.gds"
    lef_out = OUT_DIR / f"{top_name}.lef"
    cdl_out = OUT_DIR / f"{top_name}.cdl"
    opts = pya.SaveLayoutOptions(); opts.write_context_info = False
    ly.write(str(gds_out), opts)
    write_official_lef(lef_out, top_name, tile_w, tile_h, def_pins, pwr_stripes)

    top_ports = sorted(list(def_pins.keys()) + ["VDPWR", "VGND"])
    write_top_cdl(
        cdl_out, top_name, top_ports,
        dig_orig, strip_blackbox_stubs(dig_sp.read_text()),
        ana_orig, ana_cdl.read_text(),
        dig_to_net, ana_to_net, pdk,
    )
    print(f"  Wrote {gds_out.name}, {lef_out.name}, {cdl_out.name} ({len(top_ports)} official ports, 0 rogue, {tv1_cnt} bridge TopVia1)")
    return {
        **audit,
        "top_name": top_name,
        "template_def": "pnr/tt_templates/ihp_tt_block_4x2_pgvdd.def",
        "gds_path": f"layout/top_assemblies/{top_name}.gds",
        "lef_path": f"layout/top_assemblies/{top_name}.lef",
        "cdl_path": f"layout/top_assemblies/{top_name}.cdl",
        "uses_vapwr": False,
        "digital_macro_origin_um": [dig_ox, dig_oy],
        "digital_macro_orientation": "R0 (no MY-flip)",
        "analog_macro_origin_um": [ana_ox, ana_oy],
        "stitched_signal_bridges": len(stitch_sig),
        "ptap1_guard_contacts": n_grd_c,
        "bridge_topvia1_count": tv1_cnt,
        "top_port_count": len(top_ports),
        "rogue_promoted_ports": 0,
    }


# =============================================================================
# OPTION A: Official TT 2x2 Analog-Tile Top Assembly (419.520 x 313.740 um)
# =============================================================================
def _route_top_channel_m4_m5(ly, top, pin_pairs, y_min=284.5, y_max=313.5, x_min=24.0, x_max=414.0):
    """
    Deterministic 2-layer (M4+M5) A* + West-TM1 top-edge bus router for Option A's 43 official
    North Metal4 digital pins:
      - East half (digA, x=199.20..418.56, y=284.76..313.32): native OpenROAD grid (0.48um M4 x-pitch,
        0.42um M5 y-pitch) 2-layer (M4, M5) obstacle-avoiding A* router routing cleanly around BOTH digA
        M4 routes AND digA M5 PDN/signal wires to 43 exact M5 entry ports at x=199.20!
      - Every one of the 19 input pins gets a gate-adjacent M4 -> V4 -> M5(0.62x0.62) -> TV1 -> TM1 -> TV1 -> M5
        antenna jumper placed inside an empty digA TM1 corridor (0 um M5 wire on gate side -> 0 Ant.b_Metal5!),
        and occupies the top 21 West lanes (short <= 9.5 um TM1 risers -> 0 Ant.b_TopMetal1!).
      - West half (anaA, x=29.76..199.20, 100% empty M5 & TM1 above y=284.4): 43 straight M5(H) lanes
        aligned to the 0.42um grid + TM1(V) risers (w=1.64um, pitch=3.84um) up to official DEF Metal4 pins.
    Strictly 0 TopMetal2, 0 anaA interference, 0 digA M4/M5/TM1 shorts, 0 DRC, 0 Antenna!
    """
    li_m4, li_v4 = ly.layer(*L_M4), ly.layer(*L_V4)
    li_m5, li_tv1, li_tm1 = ly.layer(*L_M5), ly.layer(*L_TV1), ly.layer(*L_TM1)

    # Native OpenROAD SG13G2 grid over digA: M4 x-pitch = 0.48um (aligns to ALL 43 digA pins to 0.000um!),
    # M5 y-pitch = 0.42um (aligns to ALL digA M5 tracks to 0.000um!).
    # Extend East digA routing canvas down to y=269.64 (-36 rows = +15.12um) strictly inside digA (x>=199.20)
    # so pins effortlessly bypass any internal digA M5 signal congestion while West half stays >=284.76!
    Y_OFF = 36
    ex_min, ep_x = 199.20, 0.48
    ey_min, ep_y = snap(284.76 - Y_OFF * 0.42), 0.42  # 269.64
    enx = int(round((418.56 - ex_min) / ep_x)) + 1    # 458 cols (199.20 .. 418.56)
    eny = int(round((313.32 - ey_min) / ep_y)) + 1    # 105 rows (269.64 .. 313.32)
    def egx2x(ix): return snap(ex_min + ix * ep_x)
    def egy2y(iy): return snap(ey_min + iy * ep_y)
    def ex2gx(x):  return max(0, min(enx - 1, int(round((x - ex_min) / ep_x))))
    def ey2gy(y):  return max(0, min(eny - 1, int(round((y - ey_min) / ep_y))))

    # 43 West M5 lanes strictly on the 0.42um grid AND 100% clear of ALL 7 digA M5 PDN pad bands!
    #   lanes 0..21  (22 output pins): iy = Y_OFF + (0..3, 8..13, 17..22, 26..31) (y = 284.76 .. 297.78)
    #   natural 1.68um PDN gap clears lane 21's TopVia1 by 0.97um >> 0.21um!
    #   lanes 22..42 (2 outputs + ALL 19 input pins): iy = Y_OFF + (35..40, 44..49, 53..58, 62..64) (y = 299.46 .. 311.64)
    lane_iy = [
        Y_OFF + r for r in (
            list(range(0, 4)) + list(range(8, 14)) + list(range(17, 23)) + list(range(26, 32))
            + list(range(35, 41)) + list(range(44, 50)) + list(range(53, 59)) + list(range(62, 65))
        )
    ]
    assert len(lane_iy) == len(pin_pairs)

    ewin = pya.Region(box_um(ex_min - 2.0, ey_min - 1.5, 420.0, 314.5))
    raw_m4 = (pya.Region(top.begin_shapes_rec(li_m4)) & ewin).merged()
    raw_m5 = (pya.Region(top.begin_shapes_rec(li_m5)) & ewin).merged()
    raw_tm1 = (pya.Region(top.begin_shapes_rec(li_tm1)) & ewin).merged()

    def raster_e(reg):
        blk = bytearray(enx * eny)
        for poly in reg.merged().each():
            for trap in poly.decompose_trapezoids():
                bb = trap.bbox()
                ix0 = max(0, int((bb.left * 0.001 - ex_min) / ep_x))
                ix1 = min(enx - 1, int((bb.right * 0.001 - ex_min) / ep_x) + 1)
                iy0 = max(0, int((bb.bottom * 0.001 - ey_min) / ep_y))
                iy1 = min(eny - 1, int((bb.top * 0.001 - ey_min) / ep_y) + 1)
                for ix in range(ix0, ix1 + 1):
                    cx = dbu(egx2x(ix))
                    if bb.left <= cx <= bb.right:
                        base = ix * eny
                        for iy in range(iy0, iy1 + 1):
                            cy = dbu(egy2y(iy))
                            if bb.bottom <= cy <= bb.top:
                                blk[base + iy] = 1
        return blk

    # Wire bloat: half-w 0.10um + M4.b/M5.b 0.21um + 0.005um = 315nm (exact: fits adjacent 0.42um/0.48um tracks!)
    blk_m5_static = raster_e(raw_m5.sized(315))
    # Pre-rasterize anisotropic Via4 pad clearance using exact trapezoid decomposition (0 bbox bloat!)
    def raster_aniso(reg, bx_nm, by_nm):
        blk = bytearray(enx * eny)
        for poly in reg.merged().each():
            for trap in poly.decompose_trapezoids():
                bb = trap.bbox()
                l, r = bb.left - bx_nm, bb.right + bx_nm
                b, t = bb.bottom - by_nm, bb.top + by_nm
                ix0 = max(0, int((l * 0.001 - ex_min) / ep_x))
                ix1 = min(enx - 1, int((r * 0.001 - ex_min) / ep_x) + 1)
                iy0 = max(0, int((b * 0.001 - ey_min) / ep_y))
                iy1 = min(eny - 1, int((t * 0.001 - ey_min) / ep_y) + 1)
                for ix in range(ix0, ix1 + 1):
                    cx = dbu(egx2x(ix))
                    if l <= cx <= r:
                        base = ix * eny
                        for iy in range(iy0, iy1 + 1):
                            cy = dbu(egy2y(iy))
                            if b <= cy <= t:
                                blk[base + iy] = 1
        return blk

    blk_m5_v4_static = raster_aniso(raw_m5, 365, 315)
    blk_m5_tv1_static = raster_aniso(raw_m5, 530, 530)  # 0.31 M5 TV1 pad + 0.22 M5.b = 0.53um
    blk_tm1_static = raster_aniso(raw_tm1, 2360, 2480)  # TM1.b 1.66 + half-w 0.70/0.82
    m4_drc_obs = raw_m4.sized(215).merged()
    m5_drc_obs = raw_m5.sized(215).merged()
    tm1_drc_obs = raw_tm1.sized(1660).merged()  # TM1.b = 1.64um + 20nm margin!

    blk_routed_m4 = bytearray(enx * eny)
    blk_routed_m5 = bytearray(enx * eny)
    used_v4_cells = set()  # (ix, iy) where Via4 placed (forbid dx<=1 & dy<=1 neighbors -> 0 M4.b/M5.b/V4.b!)

    def _is_input_pin(nm):
        return nm in ("clk", "ena", "rst_n") or nm.startswith(("ui_in[", "uio_in["))

    out_pins = sorted([p for p in pin_pairs if not _is_input_pin(p[0])], key=lambda t: t[3])
    in_pins  = sorted([p for p in pin_pairs if _is_input_pin(p[0])],     key=lambda t: t[3])
    ordered  = out_pins[:22] + sorted(out_pins[22:] + in_pins, key=lambda t: t[3])
    assigned = [(k, ordered[k], lane_iy[k], egy2y(lane_iy[k])) for k in range(len(ordered))]

    # Empty digA TM1 corridors (x ranges clear of all 34um-pitch TM1 PDN stripes, >=1.8um margin)
    empty_corridors = [
        (202.0, 204.5), (221.5, 238.5), (255.5, 272.5), (289.5, 306.5),
        (323.5, 340.5), (357.5, 374.5), (391.5, 408.5),
    ]

    def v4_legal(ix, iy, blk_m4_v4, blk_m5_v4):
        if ix <= 1 or ix >= enx - 2 or iy < 0 or iy >= eny - 2:
            return False
        if blk_m4_v4[ix * eny + iy] or blk_m5_v4[ix * eny + iy]:
            return False
        for dx in (-1, 0, 1):
            for dy in (-1, 0, 1):
                if (ix + dx, iy + dy) in used_v4_cells:
                    return False
        return True

    def astar_2layer(start_state, goal_state, blk_m4, blk_m5, blk_m4_v4, blk_m5_v4, allow_layer_change=True):
        """2-layer (M4=0 vertical-preferred, M5=1 horizontal-preferred) A* router."""
        sx_i, sy_i, sl = start_state
        gx_i, gy_i, gl = goal_state
        pq = [(abs(gx_i - sx_i) + abs(gy_i - sy_i) + (8 if sl != gl else 0), 0, start_state)]
        g_c = {start_state: 0}
        par = {start_state: None}
        vis = set()
        exp = 0
        while pq and exp < 200000:
            _, gc, u = heapq.heappop(pq)
            if u in vis:
                continue
            vis.add(u)
            exp += 1
            if u == goal_state:
                path, cur = [], u
                while cur is not None:
                    path.append(cur)
                    cur = par[cur]
                path.reverse()
                return path
            ux, uy, ul = u
            if ul == 0:
                v_pen = 5 if ux < 22 else 1
                moves = ((ux, uy - 1, 0, v_pen), (ux, uy + 1, 0, v_pen), (ux - 1, uy, 0, 12), (ux + 1, uy, 0, 12))
            else:
                # Strict Manhattan HV routing: M5 moves HORIZONTALLY ONLY (never creates vertical M5 walls!)
                moves = ((ux - 1, uy, 1, 1), (ux + 1, uy, 1, 1))
            for vx, vy, vl, sc in moves:
                if not (0 <= vx < enx and 0 <= vy < eny):
                    continue
                nxt = (vx, vy, vl)
                if nxt in vis:
                    continue
                if nxt != goal_state:
                    if (blk_m4 if vl == 0 else blk_m5)[vx * eny + vy]:
                        continue
                ng = gc + sc
                if ng < g_c.get(nxt, 1 << 30):
                    g_c[nxt] = ng
                    par[nxt] = u
                    h = abs(gx_i - vx) + abs(gy_i - vy) + (8 if vl != gl else 0)
                    heapq.heappush(pq, (ng + h, ng, nxt))
            if allow_layer_change:
                nl = 1 - ul
                nxt = (ux, uy, nl)
                if nxt not in vis:
                    if not (blk_m4 if nl == 0 else blk_m5)[ux * eny + uy] and v4_legal(ux, uy, blk_m4_v4, blk_m5_v4):
                        ng = gc + 10
                        if ng < g_c.get(nxt, 1 << 30):
                            g_c[nxt] = ng
                            par[nxt] = u
                            h = abs(gx_i - ux) + abs(gy_i - uy) + (8 if nl != gl else 0)
                            heapq.heappush(pq, (ng + h, ng, nxt))
        return None

    def commit_path(path, allow_overlap_start=False):
        nonlocal m4_drc_obs, m5_drc_obs
        added_m4 = pya.Region()
        added_m5 = pya.Region()
        for idx, (ux, uy, ul) in enumerate(path):
            if ul == 0:
                blk_routed_m4[ux * eny + uy] = 1
            else:
                blk_routed_m5[ux * eny + uy] = 1
            if idx + 1 < len(path):
                vx, vy, vl = path[idx + 1]
                x0, y0 = egx2x(ux), egy2y(uy)
                x1, y1 = egx2x(vx), egy2y(vy)
                if ul == vl:
                    r = box_um(min(x0, x1) - 0.10, min(y0, y1) - 0.10, max(x0, x1) + 0.10, max(y0, y1) + 0.10)
                    if ul == 0:
                        top.shapes(li_m4).insert(r)
                        added_m4.insert(r)
                    else:
                        top.shapes(li_m5).insert(r)
                        added_m5.insert(r)
                else:
                    # Via4 transition at (x0, y0)
                    used_v4_cells.add((ux, uy))
                    # Block immediate horizontal neighbors on M5 (due to +-0.15 pad) and vertical on M4 (+-0.15 pad)
                    for dx in (-1, 0, 1):
                        if 0 <= ux + dx < enx:
                            blk_routed_m5[(ux + dx) * eny + uy] = 1
                    for dy in (-1, 0, 1):
                        if 0 <= uy + dy < eny:
                            blk_routed_m4[ux * eny + (uy + dy)] = 1
                    r4 = box_um(x0 - 0.10, y0 - 0.15, x0 + 0.10, y0 + 0.15)
                    r5 = box_um(x0 - 0.15, y0 - 0.10, x0 + 0.15, y0 + 0.10)
                    top.shapes(li_m4).insert(r4)
                    top.shapes(li_v4).insert(box_um(x0 - 0.095, y0 - 0.095, x0 + 0.095, y0 + 0.095))
                    top.shapes(li_m5).insert(r5)
                    added_m4.insert(r4)
                    added_m5.insert(r5)
        # Ensure every newly added M4/M5 island satisfies IHP M4.d / M5.d min-area >= 0.144 um^2!
        for lyr_i, reg_a, obs_reg in ((li_m4, added_m4, m4_drc_obs), (li_m5, added_m5, m5_drc_obs)):
            for poly in reg_a.merged().each():
                if poly.area() * 1e-6 < 0.148:
                    bb = poly.bbox()
                    cx = 0.5 * (bb.left + bb.right) * 0.001
                    cy = 0.5 * (bb.bottom + bb.top) * 0.001
                    # Try vertical extension (0.20 x 0.80 = 0.16 um^2) then horizontal (0.80 x 0.20 = 0.16 um^2)
                    ext_cands = [
                        box_um(cx - 0.10, cy - 0.40, cx + 0.10, cy + 0.40),
                        box_um(cx - 0.10, cy - 0.15, cx + 0.10, cy + 0.65),
                        box_um(cx - 0.10, cy - 0.65, cx + 0.10, cy + 0.15),
                        box_um(cx - 0.40, cy - 0.10, cx + 0.40, cy + 0.10),
                        box_um(cx - 0.15, cy - 0.10, cx + 0.65, cy + 0.10),
                        box_um(cx - 0.65, cy - 0.10, cx + 0.15, cy + 0.10),
                    ]
                    if lyr_i == li_m5:
                        ext_cands = ext_cands[3:] + ext_cands[:3]
                    for ec in ext_cands:
                        if (obs_reg & pya.Region(ec)).is_empty():
                            top.shapes(lyr_i).insert(ec)
                            reg_a.insert(ec)
                            break
        if not added_m4.is_empty():
            m4_drc_obs = (m4_drc_obs | added_m4.sized(215)).merged()
        if not added_m5.is_empty():
            m5_drc_obs = (m5_drc_obs | added_m5.sized(215)).merged()

    # Reserve exclusive M5 West-entry corridors (ix=0..18, x=199.20..207.84, 0 digA M5!) for each pin's own iy_l
    # so NO routed pin can ever steal or seal off another pin's West entry lane!
    for _, _, iy_l, _ in assigned:
        for ix_r in range(0, 19):
            blk_routed_m5[ix_r * eny + iy_l] = 1

    # Route input pins FIRST (so they claim clean TM1 antenna jumpers near their digA pin), then output pins
    # sorted by sx ascending (shortest horizontal spans first -> minimal congestion!).
    route_order = sorted(
        assigned,
        key=lambda item: (0 if _is_input_pin(item[1][0]) else 1, item[1][1]),
    )
    routed = 0
    n_jumpers = 0

    for k, (pname, sx, sy, tx, ty), iy_l, yk in route_order:
        sx_i = ex2gx(sx)
        sy_i = eny - 1  # y = 313.32, immediately below pin y = 313.54
        my_stub = raw_m4.interacting(pya.Region(box_um(sx - 0.25, sy - 0.40, sx + 0.25, sy + 0.30)))
        other_m4 = raw_m4 - my_stub
        blk_m4 = raster_e(other_m4.sized(315))
        blk_m4_v4 = raster_aniso(other_m4, 315, 365)
        blk_m5 = bytearray(blk_m5_static)
        blk_m5_v4 = bytearray(blk_m5_v4_static)
        for idx_b in range(enx * eny):
            if blk_routed_m4[idx_b]:
                blk_m4[idx_b] = 1
                blk_m4_v4[idx_b] = 1
            if blk_routed_m5[idx_b]:
                blk_m5[idx_b] = 1
                blk_m5_v4[idx_b] = 1
        # Unblock my own exclusive West entry corridor (ix=0..18, iy_l) on M5 (and its Via4 mask!)
        for ix_r in range(0, 19):
            blk_m5[ix_r * eny + iy_l] = 0
            blk_m5_v4[ix_r * eny + iy_l] = blk_m5_v4_static[ix_r * eny + iy_l]
        # Connect pin center (sx, sy) down to grid start (sx, 313.32)
        gx0, gy0 = egx2x(sx_i), egy2y(sy_i)
        pin_cap = box_um(min(sx, gx0) - 0.10, min(sy, gy0) - 0.10, max(sx, gx0) + 0.10, max(sy, gy0) + 0.10)
        top.shapes(li_m4).insert(pin_cap)

        if _is_input_pin(pname):
            # Find nearest clean minimal-area TM1 antenna jumper (ix1=gate M4->TV1, ix2=ix1-2=west TV1->M5)
            # 2 * 0.48 = 0.96um TV1 pitch >= 0.84um (TV1.a+TV1.b) -> compact 2.34 x 1.64 = 3.84 um^2 TM1 (tm1_ratio <= 21!)
            cands = []
            for c0, c1 in empty_corridors:
                ix_lo = ex2gx(c0) + 2
                ix_hi = ex2gx(c1)
                for ix1 in range(ix_lo, ix_hi + 1):
                    ix2 = ix1 - 2
                    x1_u, x2_u = egx2x(ix1), egx2x(ix2)
                    if x2_u < c0 or x1_u > c1 or abs(ix1 - sx_i) > 130:
                        continue
                    for iy_g in range(3, eny - 4):
                        if blk_tm1_static[ix1 * eny + iy_g] or blk_tm1_static[ix2 * eny + iy_g]:
                            continue
                        if blk_m5_tv1_static[ix1 * eny + iy_g] or blk_m5_tv1_static[ix2 * eny + iy_g]:
                            continue
                        if blk_m4[ix1 * eny + iy_g] or blk_m4_v4[ix1 * eny + iy_g]:
                            continue
                        if blk_routed_m5[ix1 * eny + iy_g] or blk_routed_m5[ix2 * eny + iy_g]:
                            continue
                        # Prefer jumpers close to sx AND high up near y=300..310 (short p_gate -> minimal M4/M5 ratio!)
                        pdn_pen = 0 if (iy_g in lane_iy) else 40
                        dist = abs(ix1 - sx_i) + abs(iy_g - iy_l) + pdn_pen
                        cands.append((dist, ix1, ix2, iy_g))
            cands.sort()
            placed = None
            my_m4_obs_reg = (other_m4.sized(215) | (m4_drc_obs - raw_m4.sized(215))).merged()
            astar_tries = 0
            pg_ok = 0
            pw_ok = 0
            for _, ix1, ix2, iy_g in cands:
                x1_u, x2_u, yg_u = egx2x(ix1), egx2x(ix2), egy2y(iy_g)
                tm1_box = pya.Region(box_um(x2_u - 0.69, yg_u - 0.82, x1_u + 0.69, yg_u + 0.82))
                if not (tm1_drc_obs & tm1_box).is_empty():
                    continue
                p5_1 = pya.Region(box_um(x1_u - 0.31, yg_u - 0.31, x1_u + 0.31, yg_u + 0.31))
                p5_2 = pya.Region(box_um(x2_u - 0.31, yg_u - 0.31, x2_u + 0.31, yg_u + 0.31))
                if not (m5_drc_obs & (p5_1 | p5_2)).is_empty():
                    continue
                p4_1 = pya.Region(box_um(x1_u - 0.10, yg_u - 0.15, x1_u + 0.10, yg_u + 0.15))
                if not (my_m4_obs_reg & p4_1).is_empty():
                    continue
                astar_tries += 1
                if astar_tries > 25:
                    break
                # 1. Short route from digA pin (sx_i, sy_i, 0) -> jumper gate side (ix1, iy_g, 0)
                #    Block ix2's M5 pad (+ West exit stub ix2-2..ix2) so p_gate NEVER touches or blocks p_west!
                blk_m5_g = bytearray(blk_m5)
                blk_m5_v4_g = bytearray(blk_m5_v4)
                for dx in range(-2, 1):
                    for dy in range(-1, 2):
                        if 0 <= ix2 + dx < enx and 0 <= iy_g + dy < eny:
                            blk_m5_g[(ix2 + dx) * eny + (iy_g + dy)] = 1
                            blk_m5_v4_g[(ix2 + dx) * eny + (iy_g + dy)] = 1
                p_gate = astar_2layer((sx_i, sy_i, 0), (ix1, iy_g, 0), blk_m4, blk_m5_g, blk_m4_v4, blk_m5_v4_g, allow_layer_change=True)
                if p_gate is None:
                    continue
                pg_ok += 1
                # Temporarily block p_gate and ix1 jumper pads so p_west never touches gate side!
                blk_m4_t = bytearray(blk_m4)
                blk_m5_t = bytearray(blk_m5)
                blk_m4_v4_t = bytearray(blk_m4_v4)
                blk_m5_v4_t = bytearray(blk_m5_v4)
                for ux, uy, ul in p_gate:
                    if ul == 0:
                        blk_m4_t[ux * eny + uy] = 1
                        blk_m4_v4_t[ux * eny + uy] = 1
                    else:
                        blk_m5_t[ux * eny + uy] = 1
                        blk_m5_v4_t[ux * eny + uy] = 1
                for dx in range(-1, 2):
                    for dy in range(-1, 2):
                        if 0 <= ix1 + dx < enx and 0 <= iy_g + dy < eny:
                            blk_m5_t[(ix1 + dx) * eny + (iy_g + dy)] = 1
                            blk_m4_t[(ix1 + dx) * eny + (iy_g + dy)] = 1
                            blk_m5_v4_t[(ix1 + dx) * eny + (iy_g + dy)] = 1
                            blk_m4_v4_t[(ix1 + dx) * eny + (iy_g + dy)] = 1
                # Ensure ix2 itself is clear on M5 as start state
                blk_m5_t[ix2 * eny + iy_g] = 0
                p_west = astar_2layer((ix2, iy_g, 1), (0, iy_l, 1), blk_m4_t, blk_m5_t, blk_m4_v4_t, blk_m5_v4_t, allow_layer_change=True)
                if p_west is not None:
                    pw_ok += 1
                    placed = (ix1, ix2, iy_g, p_gate, p_west)
                    break
            assert placed is not None, f"Option A input pin {pname} ({sx:.2f},{sy:.2f}) -> y={yk:.2f} failed (cands={len(cands)} tries={astar_tries} pg_ok={pg_ok} pw_ok={pw_ok})!"
            ix1, ix2, iy_g, p_gate, p_west = placed
            x1_u, x2_u, yg_u = egx2x(ix1), egx2x(ix2), egy2y(iy_g)
            # Commit compact jumper geometry: M4(0.20x0.30 -> 0 M4.b!) -> V4 -> M5(0.62) -> TV1 -> TM1(2.34x1.64) -> TV1 -> M5(0.62)
            r4_j = box_um(x1_u - 0.10, yg_u - 0.15, x1_u + 0.10, yg_u + 0.15)
            r5_j1 = box_um(x1_u - 0.31, yg_u - 0.31, x1_u + 0.31, yg_u + 0.31)
            r5_j2 = box_um(x2_u - 0.31, yg_u - 0.31, x2_u + 0.31, yg_u + 0.31)
            rtm_j = box_um(x2_u - 0.69, yg_u - 0.82, x1_u + 0.69, yg_u + 0.82)
            top.shapes(li_m4).insert(r4_j)
            top.shapes(li_v4).insert(box_um(x1_u - 0.095, yg_u - 0.095, x1_u + 0.095, yg_u + 0.095))
            top.shapes(li_m5).insert(r5_j1)
            top.shapes(li_tv1).insert(box_um(x1_u - 0.21, yg_u - 0.21, x1_u + 0.21, yg_u + 0.21))
            top.shapes(li_tm1).insert(rtm_j)
            top.shapes(li_tv1).insert(box_um(x2_u - 0.21, yg_u - 0.21, x2_u + 0.21, yg_u + 0.21))
            top.shapes(li_m5).insert(r5_j2)
            m4_drc_obs = (m4_drc_obs | pya.Region(r4_j).sized(215)).merged()
            m5_drc_obs = (m5_drc_obs | (pya.Region(r5_j1) | pya.Region(r5_j2)).sized(215)).merged()
            tm1_drc_obs = (tm1_drc_obs | pya.Region(rtm_j).sized(1660)).merged()
            for jx_i in (ix1, ix2):
                used_v4_cells.add((jx_i, iy_g))
                for dx in range(-1, 2):
                    for dy in range(-1, 2):
                        if 0 <= jx_i + dx < enx and 0 <= iy_g + dy < eny:
                            blk_routed_m5[(jx_i + dx) * eny + (iy_g + dy)] = 1
                            if jx_i == ix1:
                                blk_routed_m4[(jx_i + dx) * eny + (iy_g + dy)] = 1
            commit_path(p_gate)
            commit_path(p_west)
            n_jumpers += 1
        else:
            p_out = astar_2layer((sx_i, sy_i, 0), (0, iy_l, 1), blk_m4, blk_m5, blk_m4_v4, blk_m5_v4, allow_layer_change=True)
            assert p_out is not None, f"Option A output pin {pname} ({sx:.2f},{sy:.2f}) -> y={yk:.2f} 2-layer route failed!"
            commit_path(p_out)

        # West half (100% empty M5 & TM1 over anaA above y=284.4):
        #   - Lanes 22..42 (ALL 19 input pins + 2 outputs, sorted by increasing tx): EVERY lane j > k stops >= 3.84um
        #     EAST of tx[k], so the vertical M5 line from (tx, yk) -> (tx, ty) is 100% EMPTY! Using 0.20um M5 riser
        #     instead of 1.64um TM1 eliminates 100% of West TM1 antenna area -> 0 Ant.b_TopMetal1 / 0 Ant.b_TopMetal2!
        #   - Lanes 0..21 (22 output pins, zero gate antenna): cross upper lanes on TM1(V) risers (w=1.64um, pitch=3.84um).
        if k >= 22:
            add_rect(top, li_m5, tx - 0.15, yk - 0.10, ex_min + 0.15, yk + 0.10)
            add_rect(top, li_m5, tx - 0.10, yk - 0.10, tx + 0.10, ty + 0.15)
            add_rect(top, li_m5, tx - 0.15, ty - 0.15, tx + 0.15, ty + 0.15)
            add_rect(top, li_v4, tx - 0.095, ty - 0.095, tx + 0.095, ty + 0.095)
            add_rect(top, li_m4, tx - 0.18, ty - 0.18, tx + 0.18, ty + 0.18)
        else:
            add_rect(top, li_m5, tx - 0.36, yk - 0.10, ex_min + 0.15, yk + 0.10)
            tv_y = snap(yk + 0.25)
            add_rect(top, li_m5,  tx - 0.36, yk - 0.10,   tx + 0.36, tv_y + 0.36)
            add_rect(top, li_tv1, tx - 0.21, tv_y - 0.21, tx + 0.21, tv_y + 0.21)
            y_tv_top = 312.90
            add_rect(top, li_tm1, tx - 0.82, tv_y - 0.69, tx + 0.82, y_tv_top + 0.72)
            add_rect(top, li_tv1, tx - 0.21, y_tv_top - 0.21, tx + 0.21, y_tv_top + 0.21)
            add_rect(top, li_m5,  tx - 0.36, y_tv_top - 0.36, tx + 0.36, ty + 0.18)
            add_rect(top, li_v4,  tx - 0.095, ty - 0.095, tx + 0.095, ty + 0.095)
            add_rect(top, li_m4,  tx - 0.18, ty - 0.18, tx + 0.18, ty + 0.18)
        routed += 1

    # Post-route M4.d min-area closure pass: expand any isolated M4 island (< 0.148 um^2, e.g. standalone r4_j)
    # to >= 0.160 um^2 strictly DRC-clear of all other M4 shapes (0 M4.d, 0 M4.b!).
    m4_all_top = (pya.Region(top.begin_shapes_rec(li_m4)) & ewin).merged()
    n_m4_fixed = 0
    for poly in m4_all_top.each():
        if poly.area() * 1e-6 < 0.148:
            bb = poly.bbox()
            cx = snap(0.5 * (bb.left + bb.right) * 0.001)
            cy = snap(0.5 * (bb.bottom + bb.top) * 0.001)
            others = (m4_all_top - pya.Region(poly)).sized(220)
            fixed_this = False
            for ec in [
                box_um(cx - 0.10, cy - 0.42, cx + 0.10, cy + 0.42),
                box_um(cx - 0.10, cy - 0.15, cx + 0.10, cy + 0.70),
                box_um(cx - 0.10, cy - 0.70, cx + 0.10, cy + 0.15),
                box_um(cx - 0.20, cy - 0.20, cx + 0.20, cy + 0.20),
                box_um(cx - 0.42, cy - 0.10, cx + 0.42, cy + 0.10),
                box_um(cx - 0.15, cy - 0.10, cx + 0.70, cy + 0.10),
                box_um(cx - 0.70, cy - 0.10, cx + 0.15, cy + 0.10),
            ]:
                if (others & pya.Region(ec)).is_empty():
                    top.shapes(li_m4).insert(ec)
                    m4_all_top = (m4_all_top | pya.Region(ec)).merged()
                    n_m4_fixed += 1
                    fixed_this = True
                    break
            assert fixed_this, f"Failed M4.d min-area expansion at ({cx},{cy})"

    print(f"  [OPTA_TOP_CH] Routed {routed}/43 top-edge pins via 2-layer M4/M5 A* ({n_jumpers}/19 input TM1 antenna jumpers, {n_m4_fixed} M4.d pads expanded)", flush=True)
    return routed


def build_option_a_top(pdk: Path):
    top_name = "tt_um_sigelink_analog_2x2_top"
    def_path = BASE_DIR / "pnr/tt_templates/ihp_tt_analog_2x2.def"
    dig_dir  = BASE_DIR / "pnr/tt_2x2_compact_dig/runs/wave1_optA_signoff/final"
    dig_gds  = dig_dir / "gds/tt_um_sigelink_canary_2x2_compact.gds"
    dig_lef  = dig_dir / "lef/tt_um_sigelink_canary_2x2_compact.lef"
    dig_sp   = dig_dir / "spice/tt_um_sigelink_canary_2x2_compact.spice"
    ana_gds  = BASE_DIR / "layout/tt_canary_analog/tt_canary_optA_2x2_analog.gds"
    ana_cdl  = BASE_DIR / "layout/tt_canary_analog/tt_canary_optA_2x2_analog.cdl"

    tile_w, tile_h, def_pins = parse_def_template(def_path)
    dig_sig_lef, dig_pwr_lef = parse_lef_pins(dig_lef)

    print(f"\n=== Building {top_name} ({tile_w:.3f} x {tile_h:.3f} um, Official 2x2 Analog Template) ===", flush=True)
    ly = pya.Layout()
    ly.dbu = 0.001
    top = ly.create_cell(top_name)
    add_rect(top, ly.layer(*L_PRB), 0.0, 0.0, tile_w, tile_h)

    c_dig, dig_orig = copy_subcell_clean(ly, dig_gds, "digA")
    c_ana, ana_orig = copy_subcell_clean(ly, ana_gds, "anaA")
    dig_ox, dig_oy = 198.720, 0.0
    # ana_ox=0.0 puts anaA at [0.50..196.27] (full 2.45um center gutter!); ana_oy=-0.35 puts anaA top at 312.49 (0.25um clear of all 43 DEF M4 pins!)
    ana_ox, ana_oy = 0.0, -0.35
    top.insert(pya.DCellInstArray(c_dig, pya.DTrans(pya.DVector(dig_ox, dig_oy))))
    top.insert(pya.DCellInstArray(c_ana, pya.DTrans(pya.DVector(ana_ox, ana_oy))))

    ly_a_src = pya.Layout(); ly_a_src.read(str(ana_gds))
    ana_txt = extract_text_pins(ly_a_src, ly_a_src.top_cell(), ana_ox, ana_oy)

    # 58 digital <-> analog center-gutter bridges (x=194.2..198.92, pitch 2.52um!)
    stitch_sig = [
        ("blk_en_mask[0]", "EN_LDO"),    ("blk_en_mask[1]", "EN_VCO"),     ("blk_en_mask[2]", "EN_DIV"),
        ("blk_en_mask[3]", "EN_TX"),     ("blk_en_mask[4]", "EN_LB"),      ("blk_en_mask[5]", "EN_RX"),
        ("blk_en_mask[6]", "EN_EOM"),    ("vref_ext_sel",   "VREF_EXT_SEL"),
        ("atest_sel[0]",   "ATEST_SEL0"),("atest_sel[1]",   "ATEST_SEL1"), ("atest_sel[2]",   "ATEST_SEL2"),
        ("temp_10x_sel",   "TEMP_10X_SEL"),
        ("ch_sel[0]",      "CH_SEL0"),   ("ch_sel[1]",      "CH_SEL1"),
        ("vco_band[0]",    "VCO_SW0"),   ("vco_band[1]",    "VCO_SW1"),    ("vco_band[2]",    "VCO_SW2"),
        ("vco_band[3]",    "VCO_SW3"),   ("clk_src_sel[0]", "VCO_SW4"),
        ("vco_gm_boost[0]","VCO_GM0"),   ("vco_gm_boost[1]","VCO_GM1"),    ("vco_div_clk",    "VCO_DIV128_OUT"),
        ("prbs_pat_sel",   "PRBS_PAT_SEL"),("th_clk_en",    "TH_CLK_EN"),  ("can_ro_en",      "CAN_RO_EN"),
        ("rx_os_dac_cfg[0]","OS_B0"),    ("rx_os_dac_cfg[1]","OS_B1"),     ("rx_os_dac_cfg[2]","OS_B2"),
        ("rx_os_dac_cfg[3]","OS_B3"),    ("rx_os_dac_cfg[4]","OS_B4"),     ("rx_os_sign",     "OS_SIGN"),
        ("rx_cal_squelch", "RX_CAL_SQUELCH"),
        ("eom_pi_code[0]", "EOM_PI0"),   ("eom_pi_code[1]", "EOM_PI1"),
        ("eom_vref_dac[0]","EOM_V0"),    ("eom_vref_dac[1]","EOM_V1"),     ("eom_vref_dac[2]","EOM_V2"),
        ("eom_vref_dac[3]","EOM_V3"),    ("eom_vref_dac[4]","EOM_V4"),     ("eom_vref_dac[5]","EOM_V5"),
        ("tx_ser_word[0]", "TX_DIG_DIN"),("rx_los_in",      "RX_LOS_OUT"),
    ]
    for k in range(8):
        stitch_sig.append((f"rx_des_data[{k}]", f"RX_DES_{k}"))
        stitch_sig.append((f"rx_mon_data[{k}]", f"RX_MON_{k}"))

    li_m3, li_m4, li_m5, li_tm1 = ly.layer(*L_M3), ly.layer(*L_M4), ly.layer(*L_M5), ly.layer(*L_TM1)
    dig_to_net = {"VPWR": "VDPWR", "VGND": "VGND"}
    ana_to_net = {
        "VAPWR": "VAPWR", "VDD_1V2": "VDPWR", "VSS": "VGND",
        "UA0_ATEST_OUT": "ua[0]", "UA1_VCO_DIV_ANA": "ua[1]", "UA2_TH_OUT_P": "ua[2]",
        "UA3_TH_OUT_N":  "ua[3]", "UA4_VREF_EXT":    "ua[4]", "UA5_KELVIN_VSENSE": "ua[5]",
        "UA6_CAN_RO_OUT":"ua[6]", "UA7_CAN_RC_OUT":  "ua[7]",
    }

    # Sort stitch_sig by dy so Even/Odd alternating M3 / M4 gutter bridges get 5.04um same-layer pitch (0 M3.b/M4.b!)
    # If anaA has internal M3 routing east of (ax, ay) (e.g., RX_DES_0..7, RX_MON_0..7 at x=195.27..195.65),
    # automatically underpass cleanly on M1 (ax -> 196.40) before entering the center gutter (0 M3 shorts!).
    li_m1 = ly.layer(*L_M1)
    ana_m3_east_reg = pya.Region(ly_a_src.top_cell().begin_shapes_rec(ly_a_src.find_layer(*L_M3))).transformed(
        pya.Trans(dbu(ana_ox), dbu(ana_oy))
    )
    stitch_ordered = sorted(stitch_sig, key=lambda pair: 0.5 * (dig_sig_lef[pair[0]][0][2] + dig_sig_lef[pair[0]][0][4]))
    n_m1_underpass = 0
    for idx_s, (dp, ap) in enumerate(stitch_ordered):
        net_nm = f"INT_{ap}"
        dig_to_net[dp] = net_nm
        ana_to_net[ap] = net_nm
        _, dx1, dy1, dx2, dy2 = dig_sig_lef[dp][0]
        dx = snap(0.5 * (dx1 + dx2) + dig_ox)
        dy = snap(0.5 * (dy1 + dy2) + dig_oy)
        _, ax, ay = ana_txt[ap][0]
        ax, ay = snap(ax), snap(ay)
        # Detect any anaA internal M3 obstruction east of (ax, ay) before entering center gutter
        m3_obs_e = ana_m3_east_reg & pya.Region(box_um(ax + 0.25, ay - 0.32, 196.70, ay + 0.32))
        if not m3_obs_e.is_empty():
            x_exit = 196.40
            add_via_stack(ly, top, ax, ay, 1, 3)
            add_rect(top, li_m1, ax - 0.10, ay - 0.10, x_exit + 0.10, ay + 0.10)
            add_via_stack(ly, top, x_exit, ay, 1, 3)
            x_bridge_start = x_exit
            n_m1_underpass += 1
        else:
            x_bridge_start = ax - 0.15
        if idx_s % 2 == 0:
            # Even bridge: pure Metal3 Z-jog at xj=197.60 (5.04um vertical pitch between adjacent even bridges!)
            xj = 197.60
            add_rect(top, li_m3, x_bridge_start, ay - 0.11, xj + 0.11, ay + 0.11)
            add_rect(top, li_m3, xj - 0.11, min(dy, ay) - 0.11, xj + 0.11, max(dy, ay) + 0.11)
            add_rect(top, li_m3, xj - 0.11, dy - 0.11, dx + 0.15, dy + 0.11)
        else:
            # Odd bridge: M3 -> Via3 (197.00, ay -> 0.54um clear of anaA right edge 196.27!) -> M4 Z-jog -> Via3 (198.20, dy) -> M3!
            xa_v, xd_v = 197.00, 198.20
            add_rect(top, li_m3, x_bridge_start, ay - 0.11, xa_v + 0.19, ay + 0.11)
            add_via_stack(ly, top, xa_v, ay, 3, 4)
            add_rect(top, li_m4, xa_v - 0.11, min(dy, ay) - 0.11, xa_v + 0.11, max(dy, ay) + 0.11)
            add_rect(top, li_m4, xa_v - 0.11, dy - 0.11, xd_v + 0.19, dy + 0.11)
            add_via_stack(ly, top, xd_v, dy, 3, 4)
            add_rect(top, li_m3, xd_v - 0.19, dy - 0.11, dx + 0.15, dy + 0.11)

    # Continuous ptap1 substrate guard bar in center gutter (x=197.0..198.0, clears anaA 196.27 & digA 198.72!),
    # tied directly to digA existing VGND M5 PDN pads at k=1 (11.34) & k=31 (238.14) — ZERO redundant TopVia1s!
    n_grd_c = add_ptap_guard_bar(ly, top, 197.0, 10.0, 198.0, 280.0)
    for y_g in (11.34, 238.14):
        add_via_stack(ly, top, 197.5, y_g, 1, 5)
        add_rect(top, li_m5, 196.8, y_g - 0.31, 217.9, y_g + 0.31)

    # 8 bottom-edge official ua[0..7] pins: obstacle-avoiding M3/M4 drop from (ax, 1.67) to y=0.55 clear of anaA M3/M4/M5,
    # then clean M3->V3->M4->V4->M5->TV1->TM1 (TV1 at y=0.69 -> M5 0.37..1.00 >= 0.10 TV1.c, TM1 0.00..1.95!)
    ua_map = [
        ("ua[0]", "UA0_ATEST_OUT"), ("ua[1]", "UA1_VCO_DIV_ANA"), ("ua[2]", "UA2_TH_OUT_P"),
        ("ua[3]", "UA3_TH_OUT_N"),  ("ua[4]", "UA4_VREF_EXT"),    ("ua[5]", "UA5_KELVIN_VSENSE"),
        ("ua[6]", "UA6_CAN_RO_OUT"),("ua[7]", "UA7_CAN_RC_OUT"),
    ]
    bot_win = pya.Region(box_um(0.0, 0.0, 198.0, 3.5))
    li_v3 = ly.layer(*L_V3)
    for ua_nm, ana_p in ua_map:
        bot_m3_raw = (pya.Region(top.begin_shapes_rec(li_m3)) & bot_win).merged()
        bot_v3_raw = (pya.Region(top.begin_shapes_rec(li_v3)) & bot_win).merged()
        bot_m4_raw = (pya.Region(top.begin_shapes_rec(li_m4)) & bot_win).merged()
        bot_m5_raw = (pya.Region(top.begin_shapes_rec(li_m5)) & bot_win).merged()
        ux1, uy1, ux2, uy2 = def_pins[ua_nm]["rect"]
        ux, uy = snap(0.5 * (ux1 + ux2)), snap(0.5 * (uy1 + uy2))
        _, ax, ay = ana_txt[ana_p][0]
        ax, ay = snap(ax), snap(ay)
        pin_reg = pya.Region(box_um(ax - 0.25, ay - 0.25, ax + 0.25, ay + 0.25))
        my_m3 = bot_m3_raw.interacting(pin_reg)
        my_v3 = bot_v3_raw.interacting(pin_reg)
        my_m4 = bot_m4_raw.interacting(my_v3) if not my_v3.is_empty() else pya.Region()
        obs3 = (bot_m3_raw - my_m3).sized(240)
        obs4 = (bot_m4_raw - my_m4).sized(240)
        obs5 = bot_m5_raw.sized(240)
        routed_ua = False

        def _finish_ua_drop(xd, from_lyr):
            add_via_stack(ly, top, xd, 0.48, from_lyr, 5)
            add_rect(top, li_m5,  xd - 0.32, 0.30, xd + 0.32, 1.00)
            add_rect(top, ly.layer(*L_TV1), xd - 0.21, 0.48, xd + 0.21, 0.90)
            add_rect(top, li_tm1, min(xd, ux) - 0.85, 0.00, max(xd, ux) + 0.85, 1.95)

        # Step 1: Drop from (ax, ay) to the 100%-empty y=0.48 sub-strip bus on M3 or M4
        cand_drop = [0.0] + [round(0.62 * s * d, 2) for d in range(1, 14) for s in (1, -1)]
        drop_res = None  # (x_drop, lyr_at_bus)
        for dx_u in cand_drop:
            xd = snap(ax + dx_u)
            h_bar = pya.Region(box_um(min(ax, xd) - 0.11, ay - 0.11, max(ax, xd) + 0.11, ay + 0.11))
            v_bar = pya.Region(box_um(xd - 0.11, 0.35, xd + 0.11, ay + 0.11))
            if (obs3 & (h_bar | v_bar)).is_empty():
                add_rect(top, li_m3, min(ax, xd) - 0.11, ay - 0.11, max(ax, xd) + 0.11, ay + 0.11)
                add_rect(top, li_m3, xd - 0.11, 0.48 - 0.11, xd + 0.11, ay + 0.11)
                drop_res = (xd, 3)
                break
        if drop_res is None and not my_m4.is_empty():
            v4_bar = pya.Region(box_um(ax - 0.11, 0.35, ax + 0.11, ay + 0.11))
            if (obs4 & v4_bar).is_empty():
                add_rect(top, li_m4, ax - 0.11, 0.48 - 0.11, ax + 0.11, ay + 0.11)
                drop_res = (ax, 4)
        if drop_res is None:
            for dx_u in cand_drop:
                xd = snap(ax + dx_u)
                h_bar = pya.Region(box_um(min(ax, xd) - 0.11, ay - 0.11, max(ax, xd) + 0.11, ay + 0.11))
                v3_pad = pya.Region(box_um(xd - 0.19, ay - 0.19, xd + 0.19, ay + 0.19))
                v4_bar = pya.Region(box_um(xd - 0.11, 0.35, xd + 0.11, ay + 0.19))
                if (obs3 & (h_bar | v3_pad)).is_empty() and (obs4 & (v3_pad | v4_bar)).is_empty():
                    add_rect(top, li_m3, min(ax, xd) - 0.11, ay - 0.11, max(ax, xd) + 0.11, ay + 0.11)
                    add_via_stack(ly, top, xd, ay, 3, 4)
                    add_rect(top, li_m4, xd - 0.11, 0.48 - 0.11, xd + 0.11, ay + 0.11)
                    drop_res = (xd, 4)
                    break
        assert drop_res is not None, f"Failed M3/M4 vertical drop for {ua_nm} ({ana_p} at {ax},{ay})"
        x_bus, lyr_bus = drop_res
        # Step 2: Walk horizontally along the 100%-empty y=0.48 sub-strip bus to nearest clear M5/TV1 landing xd_tv!
        cand_tv = [0.0] + [round(0.50 * s * d, 2) for d in range(1, 30) for s in (1, -1)]
        for dx_tv in cand_tv:
            xd_tv = snap(x_bus + dx_tv)
            if xd_tv < 2.0 or xd_tv > 194.0:
                continue
            p5_pad = pya.Region(box_um(xd_tv - 0.32, 0.30, xd_tv + 0.32, 1.00))
            p4_pad = pya.Region(box_um(xd_tv - 0.19, 0.28, xd_tv + 0.19, 0.68))
            bus_bar = pya.Region(box_um(min(x_bus, xd_tv) - 0.11, 0.48 - 0.11, max(x_bus, xd_tv) + 0.11, 0.48 + 0.11))
            obs_b = obs3 if lyr_bus == 3 else obs4
            if (obs5 & p5_pad).is_empty() and (obs4 & p4_pad).is_empty() and (obs_b & bus_bar).is_empty():
                li_b = li_m3 if lyr_bus == 3 else li_m4
                add_rect(top, li_b, min(x_bus, xd_tv) - 0.11, 0.48 - 0.11, max(x_bus, xd_tv) + 0.11, 0.48 + 0.11)
                _finish_ua_drop(xd_tv, lyr_bus)
                routed_ua = True
                break
        assert routed_ua, f"Failed clean bottom M5/TV1 landing for {ua_nm} ({ana_p} at {ax},{ay})"

    # Route ALL 43 official top-edge digital Metal4 pins from optA_dig (x=207..409) -> DEF (x=29.76..191.04)
    top_pin_pairs = []
    for pname, info in sorted(def_pins.items()):
        if pname.startswith("ua["):
            continue
        tx1, ty1, tx2, ty2 = info["rect"]
        tx, ty = snap(0.5 * (tx1 + tx2)), snap(0.5 * (ty1 + ty2))
        _, sx1, sy1, sx2, sy2 = dig_sig_lef[pname][0]
        sx, sy = snap(0.5 * (sx1 + sx2) + dig_ox), snap(0.5 * (sy1 + sy2) + dig_oy)
        top_pin_pairs.append((pname, sx, sy, tx, ty))
    n_top_routed = _route_top_channel_m4_m5(ly, top, top_pin_pairs, y_min=284.5, y_max=313.5)

    # Wide TopMetal1 Power Grid (VDPWR, VGND, VAPWR):
    #   - Keep ALL digital VPWR (VDPWR) & VGND full-height (0..313.74, w=3.0) TM1 stripes
    #   - Dedicated 5.0um full-height VAPWR stripe in clean TM1 corridor x=195.0..200.0, y=4.0..313.74
    #     tied directly to analog VAPWR trunk (x=186..191) via wide 4.0um TM1 bridges at y=40 & y=74!
    #   - Tie analog VSS trunk (x=4..10) & East VSS trunk (x=186..191, y=82..253) to digital VGND (x=215.06..218.06)
    #     via wide 4.0um M5 underpasses at y=5.5 & y=84.5 with dense TopVia1 arrays!
    #   - Tie analog VDD_1V2 trunk (x=168..173) to digital VDPWR (x=209.06..212.06) via wide 4.0um M5 bridge at y=27.0!
    pwr_stripes = {"VDPWR": [], "VGND": [], "VAPWR": []}
    for lyr, x1, y1, x2, y2 in dig_pwr_lef["VPWR"]:
        if lyr == "TopMetal1":
            pwr_stripes["VDPWR"].append((x1 + dig_ox, y1 + dig_oy, x2 + dig_ox, y2 + dig_oy))
    for lyr, x1, y1, x2, y2 in dig_pwr_lef["VGND"]:
        if lyr == "TopMetal1":
            pwr_stripes["VGND"].append((x1 + dig_ox, y1 + dig_oy, x2 + dig_ox, y2 + dig_oy))
    # Dedicated 5.0 um VAPWR stripe (by=4.0 <= 10 um, ty=313.74 -> 0 <= 10 um, clears ua[0] @ y<=2.0!)
    pwr_stripes["VAPWR"].append((195.0, 4.0, 200.0, tile_h))
    # Tie VAPWR stripe <-> analog VAPWR trunk (x_local=186.5 -> x_global=187.0) directly on TM1!
    add_rect(top, li_tm1, 186.5, 38.0, 198.0, 44.0)
    add_rect(top, li_tm1, 186.5, 70.0, 198.0, 76.0)

    tv1_cnt = 0
    # Bridge analog VDD_1V2 M5 rails (y=14..18 & 24..28) -> digA VDPWR (x=210.56, stops < 215.19 VGND!)
    # At y=15.12, digA ALREADY has VPWR M5+TopVia1 pad -> merge M5 directly (0 redundant TV1!); at y=26.40 add fresh 2x2 TV1!
    add_rect(top, li_m5, 188.5, 14.32, 211.9, 15.92)
    add_rect(top, li_m5, 188.5, 25.40, 212.0, 27.40)
    tv1_cnt += add_topvia1_array(ly, top, 210.56, 26.40, nx=2, ny=2)
    # Bridge analog VSS rails (y=3.78 & 147.42 merge directly into anaA VSS M5 rails;
    # y=102.06 & 238.14 have 0 anaA M5 hits and tie directly into anaA's East VSS TM1 trunk via 2x2 TopVia1 arrays!)
    # All 4 bridges land directly on digA's existing VGND M5+TopVia1 pads (3.78 + 7.56*k), clearing VPWR by >2.3um!
    add_rect(top, li_m5, 189.0, 3.18, 217.9, 4.38)
    add_rect(top, li_m5, 187.0, 147.42 - 0.70, 217.9, 147.42 + 0.70)
    for y_vss in (109.62, 238.14):
        add_rect(top, li_m5, 187.0, y_vss - 0.31, 217.9, y_vss + 0.31)
        tv1_cnt += add_topvia1_array(ly, top, 188.5, y_vss, nx=2, ny=2)

    stamp_official_pins_in_gds(ly, top, def_pins, pwr_stripes)

    audit = audit_top_gds(ly, top, tile_w, tile_h)
    assert audit["topmetal2_134_0_shapes"] == 0 and audit["topvia2_133_0_shapes"] == 0
    assert audit["exact_outline_match"], f"Option A bbox mismatch: {audit}"

    gds_out = OUT_DIR / f"{top_name}.gds"
    lef_out = OUT_DIR / f"{top_name}.lef"
    cdl_out = OUT_DIR / f"{top_name}.cdl"
    opts = pya.SaveLayoutOptions(); opts.write_context_info = False
    ly.write(str(gds_out), opts)
    write_official_lef(lef_out, top_name, tile_w, tile_h, def_pins, pwr_stripes)

    top_ports = sorted(list(def_pins.keys()) + ["VDPWR", "VGND", "VAPWR"])
    write_top_cdl(
        cdl_out, top_name, top_ports,
        dig_orig, strip_blackbox_stubs(dig_sp.read_text()),
        ana_orig, ana_cdl.read_text(),
        dig_to_net, ana_to_net, pdk,
    )
    print(f"  Wrote {gds_out.name}, {lef_out.name}, {cdl_out.name} ({len(top_ports)} official ports, 0 rogue, {n_top_routed} top-ch nets, {tv1_cnt} bridge TopVia1)")
    return {
        **audit,
        "top_name": top_name,
        "template_def": "pnr/tt_templates/ihp_tt_analog_2x2.def",
        "gds_path": f"layout/top_assemblies/{top_name}.gds",
        "lef_path": f"layout/top_assemblies/{top_name}.lef",
        "cdl_path": f"layout/top_assemblies/{top_name}.cdl",
        "uses_vapwr": True,
        "platform_caveat_m2_p0_13": (
            "Option A includes a 3.3V VAPWR rail and SG13G2 BiCMOS HBT layers (EmWind/TRANS). "
            "Stock public TTIHP analog tiles do not yet expose a 3.3V VAPWR pin or whitelist HBT layers; "
            "Option A targets OpenMPW / custom-waiver TTIHP analog submissions, while Option B (4x2) runs "
            "natively on stock 1.20V VDPWR with 0 VAPWR, 0 ua[], 0 TopMetal2, and 0 ThickGateOx."
        ),
        "digital_macro_origin_um": [dig_ox, dig_oy],
        "digital_macro_orientation": "R0 (no MY-flip)",
        "analog_macro_origin_um": [ana_ox, ana_oy],
        "stitched_signal_bridges": len(stitch_sig),
        "top_channel_routed_pins": n_top_routed,
        "ua_pins_wired": len(ua_map),
        "ptap1_guard_contacts": n_grd_c,
        "bridge_topvia1_count": tv1_cnt,
        "top_port_count": len(top_ports),
        "rogue_promoted_ports": 0,
    }


def sha256_file(path: Path) -> str:
    h = hashlib.sha256()
    with path.open("rb") as fp:
        for chunk in iter(lambda: fp.read(65536), b""):
            h.update(chunk)
    return h.hexdigest()


def audit_top_cdl_erc(cdl_path: Path, top_name: str) -> dict:
    """Hierarchical device count + floating CMOS gate / HBT base ERC audit on top CDL."""
    raw_lines = []
    for ln in cdl_path.read_text().splitlines():
        if ln.startswith("+") and raw_lines:
            raw_lines[-1] += " " + ln[1:].strip()
        else:
            raw_lines.append(ln)
    subckts = {}
    cur = None
    for raw in raw_lines:
        s = raw.strip()
        if not s or s.startswith("*"):
            continue
        m = re.match(r"^\.subckt\s+(\S+)\s+(.*)$", s, re.I)
        if m:
            cur = {"ports": m.group(2).split(), "lines": []}
            subckts[m.group(1)] = cur
            continue
        if re.match(r"^\.ends\b", s, re.I):
            cur = None
            continue
        if cur is not None:
            cur["lines"].append(s)

    top_ports = subckts[top_name]["ports"]
    rogue = [p for p in top_ports if p.startswith(("INT_", "NC_", "ANA_", "DIG_"))]
    net_conn = Counter()
    gate_nets = set()
    base_nets = set()
    counts = Counter()

    def walk(cname: str, pmap: dict, prefix: str):
        sc = subckts[cname]
        def rn(n: str) -> str:
            return pmap[n] if n in pmap else f"{prefix}{n}"
        for ln in sc["lines"]:
            toks = ln.split()
            h = toks[0][0].upper()
            if h == "X":
                sub_ref = toks[-1]
                if sub_ref in subckts:
                    actuals = [rn(t) for t in toks[1:-1]]
                    child_pmap = dict(zip(subckts[sub_ref]["ports"], actuals))
                    walk(sub_ref, child_pmap, f"{prefix}{toks[0]}.")
                else:
                    counts["other"] += 1
            elif h == "M":
                counts["mos"] += 1
                counts["total"] += 1
                d, g, s_n, b = rn(toks[1]), rn(toks[2]), rn(toks[3]), rn(toks[4])
                for n in (d, g, s_n, b):
                    net_conn[n] += 1
                gate_nets.add(g)
            elif h == "Q":
                counts["bjt"] += 1
                counts["total"] += 1
                c, b_n, e, sub = rn(toks[1]), rn(toks[2]), rn(toks[3]), rn(toks[4])
                for n in (c, b_n, e, sub):
                    net_conn[n] += 1
                base_nets.add(b_n)
            elif h in ("R", "C", "D", "L"):
                counts["total"] += 1
                end_i = 3
                if h == "C" and ("rfcmim" in toks or "cap_rfcmim" in toks):
                    end_i = toks.index("rfcmim") if "rfcmim" in toks else toks.index("cap_rfcmim")
                elif h == "C" and "cap_cmim" in toks:
                    end_i = toks.index("cap_cmim")
                for n in toks[1:end_i]:
                    net_conn[rn(n)] += 1

    walk(top_name, {p: p for p in top_ports}, "")
    port_set = set(top_ports)
    flt_gates = [n for n in gate_nets if net_conn[n] < 2 and n not in port_set]
    flt_bases = [n for n in base_nets if net_conn[n] < 2 and n not in port_set]
    return {
        "top_ports": len(top_ports),
        "rogue_promoted_ports": len(rogue),
        "total_mos": counts["mos"],
        "total_bjt": counts["bjt"],
        "total_devices": counts["total"],
        "floating_cmos_gates": len(flt_gates),
        "floating_hbt_bases": len(flt_bases),
    }


def run_official_pin_check(gds_path: Path, lef_path: Path, def_path: Path, top_name: str, uses_vapwr: bool) -> dict:
    """Invoke official Tiny Tapeout `pnr/tt_templates/precheck_pin_check.py` (requires gdstk)."""
    cands = []
    for env_k in ("PYTHON_EM", "GDSTK_PYTHON"):
        if os.environ.get(env_k):
            cands.append(os.environ[env_k])
    cands.extend([
        str(Path.home() / ".mamba/envs/em/bin/python"),
        shutil.which("python3") or "python3",
    ])
    py_bin = None
    for c in cands:
        if not c or not Path(c).is_file():
            continue
        r = subprocess.run([c, "-c", "import gdstk"], capture_output=True)
        if r.returncode == 0:
            py_bin = c
            break
    assert py_bin is not None, "Could not locate Python with gdstk for official precheck_pin_check.py"

    tmpl_dir = BASE_DIR / "pnr/tt_templates"
    code = f"""
import logging, sys, types
logging.basicConfig(level=logging.INFO)
sys.path.insert(0, {str(tmpl_dir)!r})
pf = types.ModuleType("precheck_failure")
class PrecheckFailure(Exception):
    pass
pf.PrecheckFailure = PrecheckFailure
sys.modules["precheck_failure"] = pf
import precheck_tech_data
sys.modules["tech_data"] = precheck_tech_data
import precheck_pin_check
precheck_pin_check.pin_check(
    gds={str(gds_path)!r},
    lef={str(lef_path)!r},
    template_def={str(def_path)!r},
    toplevel={top_name!r},
    uses_vapwr={bool(uses_vapwr)!r},
    tech="ihp-sg13g2",
)
print("PRECHECK_PIN_CHECK_OK")
"""
    r = subprocess.run([py_bin, "-c", code], capture_output=True, text=True, timeout=120)
    out = r.stdout + "\n" + r.stderr
    passed = (r.returncode == 0 and "PRECHECK_PIN_CHECK_OK" in out)
    if not passed:
        print(f"  [PIN_CHECK FAIL {top_name}]:\n{out[-800:]}", flush=True)
    return {"passed": passed, "errors": 0 if passed else 1}


def run_klayout_top_signoff(gds_path: Path, cdl_path: Path, top_name: str, pdk: Path) -> dict:
    """Run KLayout Main DRC (no_density), Antenna DRC, and Ultra-Strict Flat LVS."""
    kl_cmd = os.environ.get("KLAYOUT_BIN", "klayout").split()
    with tempfile.TemporaryDirectory(prefix=f"tt_top_sig_{top_name}_") as td:
        tdir = Path(td)
        drcdb = tdir / f"{top_name}.drc.lyrdb"
        antdb = tdir / f"{top_name}.ant.lyrdb"
        lvsdb = tdir / f"{top_name}.lvsdb"
        extcir = tdir / f"{top_name}_ext.cir"

        subprocess.run(
            kl_cmd + [
                "-b", "-r", str(pdk / "libs.tech/klayout/tech/drc/ihp-sg13g2.drc"),
                "-rd", f"input={gds_path}", "-rd", f"topcell={top_name}",
                "-rd", f"report={drcdb}", "-rd", "no_density=true", "-rd", "thr=4",
            ],
            cwd=tdir, capture_output=True, text=True, timeout=600,
        )
        drc_items = ET.parse(drcdb).getroot().findall(".//item") if drcdb.is_file() else []
        drc_cats = dict(Counter(it.findtext("category") for it in drc_items))

        subprocess.run(
            kl_cmd + [
                "-b", "-r", str(pdk / "libs.tech/klayout/tech/drc/rule_decks/antenna.drc"),
                "-rd", f"input={gds_path}", "-rd", f"topcell={top_name}",
                "-rd", f"report={antdb}", "-rd", "thr=4",
            ],
            cwd=tdir, capture_output=True, text=True, timeout=600,
        )
        ant_items = ET.parse(antdb).getroot().findall(".//item") if antdb.is_file() else []
        ant_cats = dict(Counter(it.findtext("category") for it in ant_items))

        lvs_res = subprocess.run(
            kl_cmd + [
                "-b", "-r", str(pdk / "libs.tech/klayout/tech/lvs/sg13g2.lvs"),
                "-rd", f"input={gds_path}", "-rd", f"schematic={cdl_path}",
                "-rd", f"report={lvsdb}", "-rd", f"target_netlist={extcir}",
                "-rd", f"topcell={top_name}", "-rd", "run_mode=flat",
                "-rd", "allow_unmatched_ports=false", "-rd", "no_simplify=true",
                "-rd", "combine_devices=true", "-rd", "top_lvl_pins=true",
                "-rd", "no_series_res=true", "-rd", "no_parallel_res=true", "-rd", "thr=4",
            ],
            cwd=tdir, capture_output=True, text=True, timeout=600,
        )
        lvs_out = lvs_res.stdout + "\n" + lvs_res.stderr
        lvs_ok = (
            "Congratulations! Netlists match." in lvs_out
            and "Selected SIMPLIFY option: false" in lvs_out
            and "Selected PURGE option: false" in lvs_out
            and "Selected PURGE_NETS option: false" in lvs_out
            and "Selected SERIES_RES option: false" in lvs_out
            and "Selected PARALLEL_RES option: false" in lvs_out
        )
        lvs_verdict = next(
            (ln.strip() for ln in lvs_out.splitlines() if "Congratulations! Netlists match." in ln),
            "",
        )

        # Full IHP sg13g2_maximal DRC (--no_density --antenna)
        max_drc_dir = tdir / "max_drc"
        max_drc_dir.mkdir(exist_ok=True)
        py_drc = shutil.which("python3") or "python3"
        max_drc_res = subprocess.run(
            [
                py_drc, str(pdk / "libs.tech/klayout/tech/drc/run_drc.py"),
                f"--path={gds_path}", f"--topcell={top_name}",
                f"--run_dir={max_drc_dir}", "--no_density", "--antenna", "--mp=8",
            ],
            cwd=max_drc_dir, capture_output=True, text=True, timeout=900,
        )
        max_drc_out = max_drc_res.stdout + "\n" + max_drc_res.stderr
        max_drc_items = []
        for db in sorted(max_drc_dir.glob("*.lyrdb")):
            if "_total" in db.name:
                continue
            max_drc_items.extend(ET.parse(db).getroot().findall(".//item"))
        max_drc_cats = dict(Counter(it.findtext("category") for it in max_drc_items))
        max_drc_ok = (max_drc_res.returncode == 0 and len(max_drc_items) == 0)

        if not lvs_ok or len(drc_items) or len(ant_items) or not max_drc_ok:
            print(
                f"  [SIGNOFF {top_name}] DRC={len(drc_items)} {drc_cats} ANT={len(ant_items)} {ant_cats} "
                f"MAX_DRC={len(max_drc_items)} {max_drc_cats} (rc={max_drc_res.returncode}) LVS={lvs_ok}",
                flush=True,
            )
            if not max_drc_ok and not max_drc_items:
                print(f"  [MAX_DRC LOG TAIL {top_name}]:\n{max_drc_out[-800:]}", flush=True)
        return {
            "klayout_main_drc_no_density_violations": len(drc_items),
            "klayout_main_drc_by_category": drc_cats,
            "klayout_main_drc_passed": len(drc_items) == 0,
            "klayout_antenna_drc_violations": len(ant_items),
            "klayout_antenna_drc_by_category": ant_cats,
            "klayout_antenna_drc_passed": len(ant_items) == 0,
            "sg13g2_maximal_drc_no_density_antenna_violations": len(max_drc_items),
            "sg13g2_maximal_drc_by_category": max_drc_cats,
            "sg13g2_maximal_drc_passed": max_drc_ok,
            "sg13g2_maximal_drc_deck": "run_drc.py --no_density --antenna (sg13g2_maximal + FEOL/BEOL/LU/TGO/OffGrid + antenna)",
            "klayout_flat_lvs_ultra_strict_match": lvs_ok,
            "klayout_flat_lvs_ultra_strict_verdict": lvs_verdict,
            "lvs_settings": "run_mode=flat, allow_unmatched_ports=false, no_simplify=true, combine_devices=true, top_lvl_pins=true, no_series_res=true, no_parallel_res=true",
        }


def main():
    pdk = find_pdk()
    only = os.environ.get("TT_ONLY", "").strip().lower()
    run_sig = os.environ.get("TT_SKIP_SIGNOFF", "0") != "1"
    built = {}
    if only in ("", "optb", "b"):
        built["option_b_4x2_stock_ttihp_primary"] = build_option_b_top(pdk)
    if only in ("", "opta", "a"):
        built["option_a_2x2_analog_openmpw"] = build_option_a_top(pdk)

    all_pass = True
    for key, rec in built.items():
        gds_p = BASE_DIR / rec["gds_path"]
        lef_p = BASE_DIR / rec["lef_path"]
        cdl_p = BASE_DIR / rec["cdl_path"]
        def_p = BASE_DIR / rec["template_def"]
        top_name = rec["top_name"]
        rec["cell_name"] = top_name
        rec["gds_size_bytes"] = gds_p.stat().st_size
        rec["gds_sha256"] = sha256_file(gds_p)
        rec["lef_sha256"] = sha256_file(lef_p)
        rec["cdl_sha256"] = sha256_file(cdl_p)
        erc = audit_top_cdl_erc(cdl_p, top_name)
        rec["erc_summary"] = erc
        if run_sig:
            pin_res = run_official_pin_check(gds_p, lef_p, def_p, top_name, rec["uses_vapwr"])
            kl_res = run_klayout_top_signoff(gds_p, cdl_p, top_name, pdk)
            rec["verification"] = {
                "official_tt_precheck_pin_check_passed": pin_res["passed"],
                "official_tt_precheck_pin_check_errors": pin_res["errors"],
                "template_def_outline_match": rec["exact_outline_match"],
                **kl_res,
            }
            top_ok = bool(
                pin_res["passed"]
                and rec["exact_outline_match"]
                and rec["topmetal2_134_0_shapes"] == 0
                and rec["topvia2_133_0_shapes"] == 0
                and (rec["uses_vapwr"] or rec["thickgateox_44_0_shapes"] == 0)
                and rec["mim_pass"]
                and erc["rogue_promoted_ports"] == 0
                and erc["floating_cmos_gates"] == 0
                and erc["floating_hbt_bases"] == 0
                and kl_res["klayout_main_drc_passed"]
                and kl_res["klayout_antenna_drc_passed"]
                and kl_res["sg13g2_maximal_drc_passed"]
                and kl_res["klayout_flat_lvs_ultra_strict_match"]
            )
            all_pass = all_pass and top_ok
            print(
                f"  [SIGN {top_name}] pin={pin_res['passed']} DRC={kl_res['klayout_main_drc_no_density_violations']} "
                f"ANT={kl_res['klayout_antenna_drc_violations']} MAX_DRC={kl_res['sg13g2_maximal_drc_no_density_antenna_violations']} "
                f"LVS={kl_res['klayout_flat_lvs_ultra_strict_match']} "
                f"ERC={erc['floating_cmos_gates']}/{erc['floating_hbt_bases']} PASS={top_ok}",
                flush=True,
            )

    out_p = OUT_DIR / "tt_top_assemblies_signoff.json"
    if run_sig and (only == "" or os.environ.get("TT_MERGE_EXISTING", "0") == "1"):
        prev = json.loads(out_p.read_text()) if (only != "" and out_p.is_file()) else {}
        optb_rec = built.get("option_b_4x2_stock_ttihp_primary") or prev.get("option_b_4x2_stock_ttihp_primary")
        opta_rec = built.get("option_a_2x2_analog_openmpw") or prev.get("option_a_2x2_analog_openmpw")
        if optb_rec and opta_rec:
            def _rec_ok(r):
                v = r.get("verification", {})
                e = r.get("erc_summary", {})
                return bool(
                    v.get("official_tt_precheck_pin_check_passed")
                    and r.get("exact_outline_match")
                    and r.get("topmetal2_134_0_shapes") == 0
                    and r.get("topvia2_133_0_shapes") == 0
                    and (r.get("uses_vapwr") or r.get("thickgateox_44_0_shapes") == 0)
                    and r.get("mim_pass")
                    and e.get("rogue_promoted_ports") == 0
                    and e.get("floating_cmos_gates") == 0
                    and e.get("floating_hbt_bases") == 0
                    and v.get("klayout_main_drc_passed")
                    and v.get("klayout_antenna_drc_passed")
                    and v.get("sg13g2_maximal_drc_passed")
                    and v.get("klayout_flat_lvs_ultra_strict_match")
                )
            merged_pass = _rec_ok(optb_rec) and _rec_ok(opta_rec)
            report = {
                "schema_version": "2.2-rev65-official-tt-top-signoff-maximal-drc",
                "title": "SiGeLink-Ultra Official-Template Tiny Tapeout IHP Top-Level Assemblies Signoff (Rev 6.5 Hardened)",
                "generator_script": "layout/top_assemblies/build_tt_top_assemblies.py",
                "option_b_4x2_stock_ttihp_primary": optb_rec,
                "option_a_2x2_analog_openmpw": opta_rec,
                "all_tt_top_assemblies_pass": merged_pass,
            }
            out_p.write_text(json.dumps(report, indent=2, allow_nan=False) + "\n")
            print(f"Wrote {out_p.relative_to(BASE_DIR)} | all_tt_top_assemblies_pass={merged_pass}", flush=True)
            if not merged_pass:
                sys.exit(1)


if __name__ == "__main__":
    main()
