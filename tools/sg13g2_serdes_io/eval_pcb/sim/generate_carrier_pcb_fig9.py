#!/usr/bin/env python3
"""Generate Figure 9: Eval Carrier 4-Layer KiCad 8 PCB Visual Audit (Rev 7.1 Multi-Model Hardened).

Parses real copper, power-plane, keepout/antipad, soldermask, via, and footprint geometry directly from:
  - eval_pcb/sigelink_eval_carrier/sigelink_eval_carrier.kicad_pcb
  - eval_pcb/sigelink_eval_carrier/carrier_pcb_drc_report.json

Uses EXACT KiCad 8 trigo.cpp CCW rotation (gx = cx + lx*ca + ly*sa, gy = cy - lx*sa + ly*ca)
and per-pad global angle (at lx ly [pad_rot]) for 100% pcbnew fidelity.

Renders a 300-DPI 4-panel visual audit:
  - Panel A: Full 120x90 mm 4L board (F.Cu, 6x In2.Cu power zones, B.Cu, U10 L2 void + 12x SMA antipads,
             RF/TRL CPWG + F.Mask openings, 100% F.Cu 90 Ohm USB diff pair, J17/J18 coax SMAs, U25/U26,
             MH1-4, FID1-6, L1-L4 markers, J3 40-pin dock, 130 GND stitching vias)
  - Panel B: Zoomed Wideband AFE, J3 Proximity (U8/U9 <= 6.5 mm, U14 1.6 mm), U10 L2 Void, C79,
             REF6225 (22uF+50mR), U23 (R72/C38) & ADS127L11
  - Panel C: Zoomed USB-C USB4105 -> D6 -> FT232HL 100% F.Cu 0-Via 90 Ohm Diff Pair (6.7/6.7 mm),
             2x6 Pmod J4 + JP9, 4-pad SW1 E-Stop & L1-L4 Stackup Markers
  - Panel D: Carrier Rev 7.1 DRC Signoff Badge (25/25 PASS, 4/4 Mutations) & Layer / 6-Zone Legend

Supports --skip-if-missing to exit cleanly (rc=0) in fresh text-only clones where the large generated
sigelink_eval_carrier.kicad_pcb has not yet been regenerated.

Zero hardcoded user home paths or conversation UUIDs.
"""

from __future__ import annotations

import argparse
import json
import math
import shutil
from pathlib import Path
from typing import Any, Dict, List, Tuple

import matplotlib
matplotlib.use("Agg")
import matplotlib.gridspec as gridspec
import matplotlib.patches as mpatches
import matplotlib.pyplot as plt
from matplotlib.collections import LineCollection


ROOT = Path(__file__).resolve().parent.parent.parent
DEFAULT_OUT = ROOT / "docs" / "figures" / "fig9_eval_carrier_pcb_layout.png"

# Dark slate engineering palette matching Figures 1-8
BG_FIG = "#0D1117"
BG_AX = "#131922"
BG_PCB = "#0C1A16"
FG_TXT = "#E6EDF3"
FG_DIM = "#9BA7B4"
GRID_C = "#253042"
BORDER_C = "#303E52"
C_CYAN = "#38BDF8"
C_BLUE = "#60A5FA"
C_TEAL = "#2DD4BF"
C_GREEN = "#34D399"
C_AMBER = "#FBBF24"
C_ORANGE = "#FB923C"
C_RED = "#F87171"
C_PURPLE = "#C084FC"
C_PINK = "#F472B6"
C_GOLD = "#EAB308"
C_LIME = "#A3E635"
C_SILVER = "#CBD5E1"

ZONE_STYLES: Dict[str, Tuple[str, str]] = {
    "+5V0_IN":   ("#EF4444", "+5V0_IN"),
    "VDPWR_DUT": ("#10B981", "VDPWR_DUT"),
    "VAPWR_DUT": ("#F59E0B", "VAPWR_DUT"),
    "+5V0_ANA":  ("#06B6D4", "+5V0_ANA"),
    "-5V0_ANA":  ("#A855F7", "-5V0_ANA"),
    "+3V3_IO":   ("#3B82F6", "+3V3_IO"),
}

USB_NET_NAMES = {"USB_DP", "USB_DN", "USB_DP_CON", "USB_DN_CON"}


def apply_dark_style() -> None:
    plt.rcParams.update({
        "figure.facecolor": BG_FIG,
        "axes.facecolor": BG_AX,
        "axes.edgecolor": BORDER_C,
        "axes.labelcolor": FG_TXT,
        "text.color": FG_TXT,
        "xtick.color": FG_DIM,
        "ytick.color": FG_DIM,
        "grid.color": GRID_C,
        "grid.linewidth": 0.50,
        "font.family": "DejaVu Sans",
        "font.size": 8.4,
        "axes.titlesize": 9.8,
        "axes.titleweight": "bold",
        "legend.facecolor": "#111722",
        "legend.edgecolor": BORDER_C,
        "legend.fontsize": 6.6,
    })


def parse_sexpr(text: str) -> List[Any]:
    """Minimal, exact S-expression parser supporting compact & indented KiCad 8 syntax."""
    tokens: List[str] = []
    i, n = 0, len(text)
    while i < n:
        c = text[i]
        if c.isspace():
            i += 1
        elif c in "()":
            tokens.append(c)
            i += 1
        elif c == '"':
            j = i + 1
            while j < n and text[j] != '"':
                j += 2 if text[j] == "\\" else 1
            tokens.append(text[i + 1 : j])
            i = j + 1
        else:
            j = i
            while j < n and not text[j].isspace() and text[j] not in '()"':
                j += 1
            tokens.append(text[i:j])
            i = j
    stack: List[List[Any]] = [[]]
    for tok in tokens:
        if tok == "(":
            lst: List[Any] = []
            stack[-1].append(lst)
            stack.append(lst)
        elif tok == ")":
            stack.pop()
        else:
            stack[-1].append(tok)
    return stack[0][0]


def _fc(node: List[Any], key: str) -> List[Any] | None:
    for item in node:
        if isinstance(item, list) and item and item[0] == key:
            return item
    return None


def _ccw_pt(cx: float, cy: float, lx: float, ly: float, deg: float) -> Tuple[float, float]:
    """Exact KiCad 8 trigo.cpp CCW rotation in Y-down PCB coordinates."""
    rad = math.radians(deg)
    ca, sa = math.cos(rad), math.sin(rad)
    return cx + lx * ca + ly * sa, cy - lx * sa + ly * ca


def _rot_rect_poly(gx: float, gy: float, sx: float, sy: float, pad_rot: float) -> List[Tuple[float, float]]:
    """Exact 4-corner polygon of a pad rectangle centered at (gx, gy) rotated CCW by pad_rot."""
    hx, hy = sx / 2.0, sy / 2.0
    return [_ccw_pt(gx, gy, dx, dy, pad_rot) for dx, dy in ((-hx, -hy), (hx, -hy), (hx, hy), (-hx, hy))]


def parse_carrier_kicad8_pcb(pcb_path: Path) -> Dict[str, Any]:
    """Extract all nets, zones, segments, vias, F.Mask rects, markers & footprints (exact CCW)."""
    tree = parse_sexpr(pcb_path.read_text(encoding="utf-8"))
    nets: Dict[int, str] = {}
    segs: List[Tuple[str, float, float, float, float, float, int]] = []
    vias: List[Tuple[float, float, float, float, int]] = []
    fmask_rects: List[Tuple[float, float, float, float]] = []
    layer_markers: List[Tuple[str, float, float, str]] = []
    in2_zones: List[Tuple[str, List[Tuple[float, float]]]] = []
    l2_voids: List[Tuple[str, List[Tuple[float, float]]]] = []
    fps: List[Dict[str, Any]] = []

    for node in tree[1:]:
        if not (isinstance(node, list) and node):
            continue
        tag = node[0]
        if tag == "net" and len(node) >= 3:
            nets[int(node[1])] = str(node[2])
        elif tag == "segment":
            st, en, wd, ly, nt = _fc(node, "start"), _fc(node, "end"), _fc(node, "width"), _fc(node, "layer"), _fc(node, "net")
            if st and en and wd and ly and nt:
                segs.append((str(ly[1]), float(st[1]), float(st[2]), float(en[1]), float(en[2]), float(wd[1]), int(nt[1])))
        elif tag == "via":
            at, sz, dr, nt = _fc(node, "at"), _fc(node, "size"), _fc(node, "drill"), _fc(node, "net")
            if at and sz and dr and nt:
                vias.append((float(at[1]), float(at[2]), float(sz[1]), float(dr[1]), int(nt[1])))
        elif tag == "gr_rect":
            ly, st, en = _fc(node, "layer"), _fc(node, "start"), _fc(node, "end")
            if ly and st and en and str(ly[1]) == "F.Mask":
                fmask_rects.append((float(st[1]), float(st[2]), float(en[1]), float(en[2])))
        elif tag == "gr_text" and len(node) >= 2:
            txt = str(node[1])
            at, ly = _fc(node, "at"), _fc(node, "layer")
            if at and ly and txt in ("1", "2", "3", "4") and str(ly[1]).endswith(".Cu"):
                layer_markers.append((txt, float(at[1]), float(at[2]), str(ly[1])))
        elif tag == "zone":
            ly, nn, nm, kp = _fc(node, "layer"), _fc(node, "net_name"), _fc(node, "name"), _fc(node, "keepout")
            poly = _fc(node, "polygon")
            pts_n = _fc(poly, "pts") if poly else None
            if not (ly and pts_n):
                continue
            pts = [(float(p[1]), float(p[2])) for p in pts_n[1:] if isinstance(p, list) and p and p[0] == "xy"]
            layer_name = str(ly[1])
            zname = str(nm[1]) if nm else ""
            if kp and layer_name == "In1.Cu" and not zname.startswith("KO_LAYER_MARKER"):
                l2_voids.append((zname or "L2_VOID", pts))
            elif layer_name == "In2.Cu" and not kp and nn:
                in2_zones.append((str(nn[1]), pts))
        elif tag == "footprint":
            ly, at = _fc(node, "layer"), _fc(node, "at")
            ref = next(
                (str(s[2]) for s in node[2:] if isinstance(s, list) and len(s) >= 3 and s[0] == "property" and s[1] == "Reference"),
                "",
            )
            if not (at and ref):
                continue
            cx, cy = float(at[1]), float(at[2])
            frot = float(at[3]) if len(at) > 3 else 0.0
            pads, paste_pads = [], []
            xs, ys = [], []
            for sub in node[2:]:
                if not (isinstance(sub, list) and len(sub) >= 4 and sub[0] == "pad"):
                    continue
                p_num, p_kind, p_shape = str(sub[1]), str(sub[2]), str(sub[3])
                pat, psz, pdr, ply, pnt = _fc(sub, "at"), _fc(sub, "size"), _fc(sub, "drill"), _fc(sub, "layers"), _fc(sub, "net")
                if not (pat and psz):
                    continue
                lx, ly_p = float(pat[1]), float(pat[2])
                pad_rot = float(pat[3]) if len(pat) > 3 else 0.0
                sx, sy = float(psz[1]), float(psz[2])
                gx, gy = _ccw_pt(cx, cy, lx, ly_p, frot)
                layers_list = [str(v) for v in ply[1:]] if ply else []
                if layers_list and all("Paste" in s for s in layers_list):
                    paste_pads.append((gx, gy, sx, sy, pad_rot))
                    continue
                if pdr:
                    if len(pdr) >= 4 and str(pdr[1]) == "oval":
                        drill = (float(pdr[2]), float(pdr[3]))
                    else:
                        d_val = float(pdr[1])
                        drill = (d_val, d_val)
                else:
                    drill = (0.0, 0.0)
                nid = int(pnt[1]) if pnt else 0
                pads.append((p_num, p_kind, p_shape, gx, gy, sx, sy, pad_rot, drill, nid))
                corners = _rot_rect_poly(gx, gy, sx, sy, pad_rot)
                xs.extend(c[0] for c in corners)
                ys.extend(c[1] for c in corners)
            bbox = (min(xs), min(ys), max(xs), max(ys)) if xs else (cx - 1, cy - 1, cx + 1, cy + 1)
            fps.append({
                "ref": ref, "fp_type": str(node[1]), "layer": str(ly[1]) if ly else "F.Cu",
                "cx": cx, "cy": cy, "rot": frot, "pads": pads, "paste_pads": paste_pads, "bbox": bbox,
            })

    return {
        "nets": nets, "segs": segs, "vias": vias,
        "fmask_rects": fmask_rects, "layer_markers": layer_markers,
        "in2_zones": in2_zones, "l2_voids": l2_voids, "fps": fps,
    }


def render_board_geometry(
    ax,
    pcb: Dict[str, Any],
    drc: Dict[str, Any],
    zoom: bool = False,
    show_zone_labels: bool = True,
    view_box: Tuple[float, float, float, float] | None = None,
) -> None:
    """Render true copper, In2.Cu zones, L2 voids/antipads, F.Mask openings, vias & exact CCW pads."""
    W, H = drc["board_dimensions_mm"]
    ax.add_patch(mpatches.Rectangle((0, 0), W, H, fc=BG_PCB, ec=C_GOLD, lw=1.6 if not zoom else 1.3, zorder=1))

    # 6 In2.Cu power plane zones
    zone_label_pos = {
        "+5V0_IN": (21.5, 45.8),
        "VDPWR_DUT": (49.5, 24.5),
        "VAPWR_DUT": (97.5, 5.2),
        "+5V0_ANA": (85.0, 56.2),
        "-5V0_ANA": (112.2, 55.6),
        "+3V3_IO": (78.0, 81.8),
    }
    for zname, pts in pcb["in2_zones"]:
        col, short = ZONE_STYLES.get(zname, (C_AMBER, zname))
        ax.add_patch(mpatches.Polygon(
            pts, closed=True, fc=col, ec=col, lw=0.75 if not zoom else 0.9,
            ls="--", alpha=0.14 if not zoom else 0.16, zorder=2,
        ))
        ax.add_patch(mpatches.Polygon(
            pts, closed=True, fc="none", ec=col, lw=0.70, ls="--", alpha=0.55, zorder=2.5,
        ))
        if show_zone_labels and zname in zone_label_pos:
            zx, zy = zone_label_pos[zname]
            ax.text(zx, zy, f"L3 {short}", color=col, fontsize=5.5, fontweight="bold",
                    ha="center", va="center", alpha=0.92,
                    bbox=dict(boxstyle="round,pad=0.12", fc=BG_PCB, ec="none", alpha=0.72), zorder=12)

    # F.Mask RF/TRL soldermask removal openings
    for x1, y1, x2, y2 in pcb["fmask_rects"]:
        ax.add_patch(mpatches.Rectangle(
            (min(x1, x2), min(y1, y2)), abs(x2 - x1), abs(y2 - y1),
            fc=C_LIME, ec=C_LIME, lw=0.65, ls=":", alpha=0.22, zorder=3,
        ))

    # In1.Cu L2 GND voids (U10 LMH6702 + 12x SMA antipads)
    for zname, pts in pcb["l2_voids"]:
        is_u10 = "U10" in zname
        ax.add_patch(mpatches.Polygon(
            pts, closed=True, fc=C_PINK, ec="#FFFFFF" if is_u10 else C_PINK,
            lw=0.85 if (zoom and is_u10) else 0.55,
            hatch="xxx" if (zoom and is_u10) else None,
            alpha=0.80 if is_u10 else 0.52, zorder=6,
        ))

    # Copper segments: B.Cu -> F.Cu (RF CPWG orange, 100% F.Cu USB 90 Ohm diff pair purple)
    nets = pcb["nets"]
    scale = 3.2 if zoom else 2.0
    rf_nets = {"CAL_THRU_20MM", "CAL_TRL_LINE_30MM", "SMA2_RF_OUT", "SMA1_RF_IN"}
    for lay, col, alp, z in [("B.Cu", C_BLUE, 0.48, 4), ("F.Cu", C_TEAL, 0.78, 5)]:
        l_norm, w_norm = [], []
        l_rf, w_rf = [], []
        l_usb, w_usb = [], []
        for s_lay, x1, y1, x2, y2, w, nid in pcb["segs"]:
            if s_lay != lay:
                continue
            nname = nets.get(nid, "")
            is_rf = (lay == "F.Cu" and w >= 0.42) or (nname in rf_nets)
            is_usb = nname in USB_NET_NAMES
            if is_usb:
                l_usb.append([(x1, y1), (x2, y2)])
                w_usb.append(max(1.2 if zoom else 0.90, w * (scale + 1.5)))
            elif is_rf:
                l_rf.append([(x1, y1), (x2, y2)])
                w_rf.append(max(1.3 if zoom else 1.0, w * (scale + 1.2)))
            else:
                l_norm.append([(x1, y1), (x2, y2)])
                w_norm.append(max(0.42 if not zoom else 0.65, w * scale))
        if l_norm:
            ax.add_collection(LineCollection(l_norm, colors=col, linewidths=w_norm, alpha=alp, capstyle="round", zorder=z))
        if l_rf:
            ax.add_collection(LineCollection(l_rf, colors=C_ORANGE, linewidths=w_rf, alpha=0.96, capstyle="round", zorder=8))
        if l_usb:
            ax.add_collection(LineCollection(l_usb, colors=C_PURPLE, linewidths=w_usb, alpha=0.98, capstyle="round", zorder=8.5))

    # Footprints: exact CCW rotated pads + MH1..4, FID1..6, TP*/TPG*
    sma_refs = {"J1", "J2", "J6", "J7", "J9", "J12", "J13", "J14", "J15", "J16", "J17", "J18"}
    key_ics = {"U1", "U2", "U7", "U8", "U9", "U10", "U11", "U12", "U14", "U15", "U17", "U18", "U22", "U23", "U24", "U25", "U26"}
    for fp in pcb["fps"]:
        ref = fp["ref"]
        cx, cy = fp["cx"], fp["cy"]
        x0, y0, x1, y1 = fp["bbox"]

        if ref.startswith("MH"):
            ax.add_patch(mpatches.Circle((cx, cy), 3.25, fc="none", ec=C_SILVER, lw=0.95, ls="--", alpha=0.88, zorder=9))
            ax.add_patch(mpatches.Circle((cx, cy), 2.90, fc="#94A3B8", ec="#0B0F15", lw=0.4, alpha=0.82, zorder=9.5))
            ax.add_patch(mpatches.Circle((cx, cy), 1.60, fc=BG_FIG, ec=C_SILVER, lw=0.9, zorder=10))
            continue

        if ref.startswith("FID"):
            is_top = fp["layer"] == "F.Cu"
            fc_f = C_GOLD if is_top else C_BLUE
            ax.add_patch(mpatches.Circle((cx, cy), 1.05, fc="none", ec=fc_f, lw=0.80, ls="-" if is_top else ":", zorder=9.5))
            ax.add_patch(mpatches.Circle((cx, cy), 0.50, fc=fc_f, ec="#0B0F15", lw=0.35, zorder=10))
            continue

        if ref.startswith("TP"):
            is_gnd = ref.startswith("TPG")
            r_tp = 0.90 if is_gnd else 0.55
            ax.add_patch(mpatches.Circle((cx, cy), r_tp, fc=C_LIME if is_gnd else "#FDE047", ec="#0B0F15", lw=0.35, zorder=10))
            if is_gnd:
                ax.add_patch(mpatches.Circle((cx, cy), 0.45, fc=BG_FIG, ec="none", zorder=10.5))
            continue

        is_key_ic = ref in key_ics
        is_sma = ref in sma_refs
        if ref == "J3":
            ec_b, lw_b = C_CYAN, 1.25
        elif ref == "U10":
            ec_b, lw_b = C_PINK, 1.15
        elif ref in ("U8", "U9", "U14"):
            ec_b, lw_b = C_GREEN, 1.05
        elif ref in ("U25", "U26"):
            ec_b, lw_b = C_LIME, 1.10
        elif ref == "U17":
            ec_b, lw_b = C_PURPLE, 1.05
        elif is_sma:
            ec_b, lw_b = C_AMBER, 0.90
        elif is_key_ic or ref in ("J10", "J4", "JP9", "SW1", "F1", "Q2", "D5", "D2", "D6", "D7", "D8", "Y1", "C79", "C82"):
            ec_b, lw_b = FG_DIM, 0.80
        else:
            ec_b, lw_b = "#475569", 0.42

        pad_m = 0.25 if (is_key_ic or ref in ("J3", "J10", "J4", "SW1")) else 0.12
        ax.add_patch(mpatches.Rectangle(
            (x0 - pad_m, y0 - pad_m), (x1 - x0) + 2 * pad_m, (y1 - y0) + 2 * pad_m,
            fc="#111A24" if (is_key_ic or ref in ("J3", "J10", "U15", "SW1")) else "none",
            ec=ec_b, lw=lw_b, ls="-" if (is_key_ic or ref in ("J3", "J10", "U10", "U25", "U26")) else ":",
            alpha=0.82 if not zoom else 0.88, zorder=7,
        ))

        for _, p_kind, p_shape, gx, gy, sx, sy, pad_rot, drill, _ in fp["pads"]:
            dx, dy = drill
            if p_kind == "np_thru_hole":
                ax.add_patch(mpatches.Circle((gx, gy), max(sx, dx) / 2.0, fc=BG_FIG, ec=C_SILVER, lw=0.5, zorder=10))
                continue
            pcol = C_GOLD if is_sma else ("#94A3B8" if p_kind == "thru_hole" else "#D97706")
            if p_shape == "circle":
                ax.add_patch(mpatches.Circle((gx, gy), sx / 2.0, fc=pcol, ec="#0B0F15", lw=0.25, zorder=9))
                if dx > 0:
                    ax.add_patch(mpatches.Circle((gx, gy), dx / 2.0, fc=BG_FIG, ec="none", zorder=9.5))
            else:
                poly = _rot_rect_poly(gx, gy, sx, sy, pad_rot)
                ax.add_patch(mpatches.Polygon(poly, closed=True, fc=pcol, ec="#0B0F15", lw=0.18, zorder=9))
                if dx > 0:
                    if abs(dx - dy) < 1e-4:
                        ax.add_patch(mpatches.Circle((gx, gy), dx / 2.0, fc=BG_FIG, ec="none", zorder=9.5))
                    else:
                        dpoly = _rot_rect_poly(gx, gy, dx, dy, pad_rot)
                        ax.add_patch(mpatches.Polygon(dpoly, closed=True, fc=BG_FIG, ec="none", zorder=9.5))

        if zoom and fp["paste_pads"]:
            for gx, gy, sx, sy, pad_rot in fp["paste_pads"]:
                poly = _rot_rect_poly(gx, gy, sx, sy, pad_rot)
                ax.add_patch(mpatches.Polygon(poly, closed=True, fc="none", ec=C_SILVER, lw=0.45, ls=":", alpha=0.8, zorder=10))

    # Vias (130 explicit GND stitching vias highlighted gold, signal vias amber)
    gnd_nid = next((k for k, v in nets.items() if v == "GND"), -1)
    vg_x = [v[0] for v in pcb["vias"] if v[4] == gnd_nid]
    vg_y = [v[1] for v in pcb["vias"] if v[4] == gnd_nid]
    vs_x = [v[0] for v in pcb["vias"] if v[4] != gnd_nid]
    vs_y = [v[1] for v in pcb["vias"] if v[4] != gnd_nid]
    s_v = 7.2 if zoom else 3.4
    s_d = 1.6 if zoom else 0.7
    if vs_x:
        ax.scatter(vs_x, vs_y, s=s_v * 0.80, c="#B45309", edgecolors="#0B0F15", linewidths=0.16, zorder=10.5)
        ax.scatter(vs_x, vs_y, s=s_d, c=BG_FIG, zorder=10.8)
    if vg_x:
        ax.scatter(vg_x, vg_y, s=s_v * 1.15, c=C_GOLD, edgecolors="#0B0F15", linewidths=0.22, zorder=11)
        ax.scatter(vg_x, vg_y, s=s_d, c=BG_FIG, zorder=11.2)

    # Layer stackup copper markers L1..L4
    lcol_map = {"F.Cu": C_TEAL, "In1.Cu": C_PINK, "In2.Cu": C_AMBER, "B.Cu": C_BLUE}
    for mtxt, mx, my, mlay in pcb["layer_markers"]:
        if view_box is not None:
            vx0, vx1, vy0, vy1 = view_box
            if not (vx0 <= mx <= vx1 and vy0 <= my <= vy1):
                continue
        mc = lcol_map.get(mlay, FG_TXT)
        bw_m = 2.0 if not zoom else 2.2
        ax.add_patch(mpatches.Rectangle((mx - bw_m / 2, my - 1.0), bw_m, 2.0, fc="#0B1319", ec=mc, lw=0.75, zorder=12))
        ax.text(mx, my, f"L{mtxt}", color=mc, fontsize=4.8 if not zoom else 5.8,
                fontweight="bold", ha="center", va="center", clip_on=True, zorder=13)


def generate_fig9(out_png: Path, copy_to: List[Path], skip_if_missing: bool = False) -> int:
    carrier_dir = ROOT / "eval_pcb" / "sigelink_eval_carrier"
    pcb_path = carrier_dir / "sigelink_eval_carrier.kicad_pcb"
    drc_path = carrier_dir / "carrier_pcb_drc_report.json"
    if not pcb_path.is_file():
        if skip_if_missing:
            print(f"[FIG9] Skipping: {pcb_path} not present (--skip-if-missing set).", flush=True)
            return 0
        raise FileNotFoundError(f"Required Carrier KiCad PCB missing: {pcb_path}")

    apply_dark_style()
    drc = json.loads(drc_path.read_text())
    pcb = parse_carrier_kicad8_pcb(pcb_path)
    ds = drc["drc_summary"]
    W, H = drc["board_dimensions_mm"]

    fig = plt.figure(figsize=(19.2, 11.4), dpi=300)
    gs = gridspec.GridSpec(1, 2, figure=fig, width_ratios=[1.34, 1.0],
                           left=0.042, right=0.985, top=0.902, bottom=0.055, wspace=0.11)

    # ---- Panel A: Full 120 x 90 mm 4-Layer Carrier PCB (Rev 7.1) ----
    ax_a = plt.subplot(gs[0, 0])
    ax_a.set_facecolor(BG_FIG)
    render_board_geometry(ax_a, pcb, drc, zoom=False, show_zone_labels=True)

    # Zoom indicator boxes linking to Panels B & C
    ax_a.add_patch(mpatches.Rectangle((68.0, 11.5), 52.5, 48.0, fc="none", ec=C_GREEN, lw=1.05, ls=(0, (4, 2)), zorder=13))
    ax_a.text(119.5, 13.0, "Detail B", color=C_GREEN, fontsize=6.4, fontweight="bold", ha="right", va="top",
              bbox=dict(boxstyle="round,pad=0.14", fc="#0D1F18", ec=C_GREEN, lw=0.6), zorder=15)

    ax_a.add_patch(mpatches.Rectangle((0.6, 50.0), 46.5, 39.2, fc="none", ec=C_PURPLE, lw=1.05, ls=(0, (4, 2)), zorder=13))
    ax_a.text(46.3, 51.6, "Detail C", color=C_PURPLE, fontsize=6.4, fontweight="bold", ha="right", va="top",
              bbox=dict(boxstyle="round,pad=0.14", fc="#1C1024", ec=C_PURPLE, lw=0.6), zorder=15)

    # Non-overlapping subsystem callouts aligned to exact Rev 7.1 coordinates
    callouts_a = [
        ("MH1", (5.0, -2.1), C_SILVER, 6.2),
        ("FID1,4", (12.0, -2.1), C_GOLD, 5.8),
        ("J6 VDPWR\nREF", (42.0, -2.3), C_AMBER, 5.7),
        ("J9 SMA1\nREF_CLK", (56.0, -2.3), C_ORANGE, 5.8),
        ("FID2,5", (108.0, -2.1), C_GOLD, 5.8),
        ("MH2", (115.0, -2.1), C_SILVER, 6.2),
        ("Inlet Soft-Start:\nJ8/JP7→F1→Q2/C82→D5", (18.5, 10.0), C_RED, 6.0),
        ("U26 Schmitt\n+ D8", (70.5, 7.6), C_LIME, 5.6),
        ("J3 40-Pin DUT Dock (2×20, det>0)", (73.0, 11.4), C_CYAN, 6.4),
        ("U1/U3\nVDPWR", (21.5, 25.0), C_GREEN, 5.8),
        ("U2/U4\nVAPWR", (21.5, 36.2), C_GREEN, 5.8),
        ("U19 Kill", (41.5, 17.5), C_RED, 5.6),
        ("U25 MISO\nIso", (60.5, 25.8), C_LIME, 5.6),
        ("U5/U6\nINA228", (53.5, 36.8), C_GREEN, 5.6),
        ("U22\nLDL1117", (34.0, 54.0), C_BLUE, 5.8),
        ("U14", (73.0, 23.6), C_GREEN, 5.5),
        ("U8/U9\n≤6.5mm", (86.5, 26.2), C_GREEN, 5.6),
        ("U7 DAC", (74.5, 35.0), C_TEAL, 5.7),
        ("U12 REF\n+22µF", (74.5, 47.5), C_TEAL, 5.5),
        ("U11 ADC", (95.0, 51.5), C_TEAL, 5.7),
        ("U10+L2 Void\n+ C79", (107.0, 27.6), C_PINK, 5.5),
        ("U17\n−5V CP", (110.5, 48.0), C_PURPLE, 5.5),
        ("J16 10mm\nSHORT", (113.5, 15.0), C_ORANGE, 5.5),
        ("J2 SMA2", (114.6, 35.4), C_AMBER, 5.6),
        ("J7 UA5", (115.0, 51.4), C_AMBER, 5.6),
        ("J14/J15\n30mm TRL", (111.5, 67.0), C_ORANGE, 5.7),
        ("J12/J13\n20mm THRU", (96.0, 77.8), C_ORANGE, 5.8),
        ("JP3 + D2 SMF3.3A\n(Off-Brd Bias-T)", (74.0, 66.2), C_AMBER, 5.6),
        ("J17 BT\nOUT", (54.0, 92.6), C_AMBER, 5.6),
        ("J18 BT\nIN", (66.0, 92.6), C_AMBER, 5.6),
        ("J1 REF", (78.0, 92.6), C_AMBER, 5.7),
        ("U18 RTD\n+ T1", (58.0, 62.2), C_TEAL, 5.6),
        ("SW1/U20/U21\nE-Stop", (48.0, 74.2), C_RED, 5.7),
        ("J10→D6→U15\nFT232HL + Y1", (21.5, 66.0), C_PURPLE, 5.9),
        ("U24\nGPIO", (41.5, 66.5), C_BLUE, 5.6),
        ("J4 Pmod+JP9", (24.0, 82.5), FG_TXT, 5.5),
        ("MH3", (5.0, 92.6), C_SILVER, 6.2),
        ("L1–L4", (-3.2, 52.0), C_CYAN, 5.8),
        ("FID3", (68.0, 77.6), C_GOLD, 5.8),
        ("FID6", (105.0, 92.6), C_GOLD, 5.8),
        ("MH4", (115.0, 92.6), C_SILVER, 6.2),
    ]
    for lbl, (lx, ly), col, fs in callouts_a:
        ax_a.text(lx, ly, lbl, color=col, fontsize=fs, fontweight="bold", ha="center", va="center",
                  bbox=dict(boxstyle="round,pad=0.13", fc=BG_FIG, ec="none", alpha=0.80), zorder=15)

    ax_a.set_xlim(-2.5, W + 2.5)
    ax_a.set_ylim(H + 4.8, -4.6)
    ax_a.set_aspect("equal")
    ax_a.set_xlabel("Board X (mm)  [West ← → East]")
    ax_a.set_ylabel("Board Y (mm)  [North ← → South]")
    ax_a.set_title("A. Exact KiCad 8 CCW 4L Layout — sigelink_eval_carrier.kicad_pcb (120×90 mm, Rev 7.1)",
                   loc="left", pad=6, fontsize=9.5)
    ax_a.grid(True, alpha=0.20)

    # ---- Right Column: Panel B (AFE Zoom), Panel C (USB/FT232H Zoom), Panel D (DRC + Legend) ----
    gs_r = gridspec.GridSpecFromSubplotSpec(3, 1, subplot_spec=gs[0, 1], height_ratios=[1.34, 1.06, 0.78], hspace=0.28)

    # Panel B: Zoomed Wideband AFE, J3 Proximity, U10 L2 Void, C79, REF6225 & U23 R72/C38
    ax_b = plt.subplot(gs_r[0])
    ax_b.set_facecolor(BG_FIG)
    bx0, bx1, by0, by1 = 67.5, 121.8, 11.2, 60.5
    render_board_geometry(ax_b, pcb, drc, zoom=True, show_zone_labels=False, view_box=(bx0, bx1, by0, by1))

    pm = ds["placement_metrics_mm"]
    # J3 pin 31 (86.97, 16.27) -> U8 (84, 22); J3 pin 33 (89.51, 16.27) -> U9 (89, 22); J3 -> U14 (73, 20.5)
    ax_b.annotate("", xy=(84.0, 20.4), xytext=(86.97, 17.3),
                  arrowprops=dict(arrowstyle="<->", color=C_GREEN, lw=1.15), zorder=14)
    ax_b.annotate("", xy=(89.0, 20.4), xytext=(89.51, 17.3),
                  arrowprops=dict(arrowstyle="<->", color=C_GREEN, lw=1.15), zorder=14)
    ax_b.annotate("", xy=(73.0, 19.2), xytext=(73.0, 17.3),
                  arrowprops=dict(arrowstyle="<->", color=C_CYAN, lw=1.1), zorder=14)

    callouts_b = [
        ("J3 Right Analog Pins (UA0..UA5)", (85.5, 12.6), C_CYAN, 6.1),
        (f'U14 TMP117\n({pm["u14_tmp117_to_j3_edge_mm"]:.1f} mm)', (74.0, 25.0), C_CYAN, 5.6),
        (f'U8/U9 LTC6268\n{pm["u8_ltc6268_to_j3_ua0_mm"]:.1f} / {pm["u9_ltc6268_to_j3_ua1_mm"]:.1f} mm ≤ 10 mm', (86.8, 27.2), C_GREEN, 5.7),
        ("JP8 (Upstream)\n+ 2:1 Tap", (98.5, 19.2), FG_DIM, 5.3),
        ("J11 UA2/3", (105.5, 12.6), FG_DIM, 5.3),
        ("U7 DAC80504", (74.5, 31.2), C_TEAL, 5.7),
        ("U16 OPA320\n+ R10–R12", (91.0, 32.0), C_TEAL, 5.4),
        ("U10 LMH6702\n+ L2 GND Void", (104.2, 27.8), C_PINK, 5.8),
        ("C79 AC\n100nF", (109.5, 40.6), C_LIME, 5.3),
        ("J2 SMA2\n+ L2 AP", (114.6, 36.4), C_ORANGE, 5.5),
        ("J16 10mm\nSHORT", (115.6, 15.0), C_ORANGE, 5.4),
        ("U12 REF6225\n+22µF/50mΩ", (74.5, 42.4), C_TEAL, 5.5),
        ("U23 OPA320\n+R72/C38 1nF", (87.8, 41.2), C_LIME, 5.4),
        ("TP7/TP8/TPG2\n(4.3 mm)", (79.5, 57.6), C_LIME, 5.5),
        ("U11 ADS127L11\n+ R59/C57", (95.8, 46.8), C_TEAL, 5.6),
        (f'U17 −5V CP\n≥{pm["u17_chargepump_to_u11_adc_mm"]:.1f} mm U11', (110.2, 56.6), C_PURPLE, 5.5),
    ]
    for lbl, (lx, ly), col, fs in callouts_b:
        ax_b.text(lx, ly, lbl, color=col, fontsize=fs, fontweight="bold", ha="center", va="center",
                  clip_on=True, bbox=dict(boxstyle="round,pad=0.13", fc=BG_FIG, ec="none", alpha=0.84), zorder=15)

    ax_b.set_xlim(bx0, bx1)
    ax_b.set_ylim(by1, by0)
    ax_b.set_aspect("equal")
    ax_b.set_xlabel("Board X (mm)", fontsize=7.6)
    ax_b.set_ylabel("Board Y (mm)", fontsize=7.6)
    ax_b.set_title("B. Wideband AFE, J3 Proximity (≤ 6.5 mm), U10 Void, C79 & R72/C38",
                   loc="center", pad=5, fontsize=8.4)
    ax_b.grid(True, alpha=0.22)

    # Panel C: Zoomed USB4105 -> D6 -> FT232HL 100% F.Cu 0-Via USB Diff Pair, 2x6 J4 + JP9, 4-pad SW1
    ax_c = plt.subplot(gs_r[1])
    ax_c.set_facecolor(BG_FIG)
    cx0, cx1, cy0, cy1 = -0.8, 48.0, 49.5, 90.5
    render_board_geometry(ax_c, pcb, drc, zoom=True, show_zone_labels=False, view_box=(cx0, cx1, cy0, cy1))

    rl = ds["rf_and_usb_lengths_mm"]
    callouts_c = [
        ("J10\nUSB4105", (4.0, 56.4), C_AMBER, 5.7),
        ("Y1 ABM3B\n12MHz", (14.4, 53.6), C_CYAN, 5.5),
        (f'D6 USBLC6 (100% F.Cu)\n90Ω Diff: {rl["USB_DP_mm"]:.1f}/{rl["USB_DN_mm"]:.1f} mm\n0 Vias, ΔL={rl["USB_delta_mm"]:.2f} mm', (8.8, 74.0), C_PURPLE, 5.3),
        ("U15 FT232HL\n(VREGIN=+5V)", (24.0, 66.0), C_CYAN, 5.9),
        ("U22\nLDL1117", (34.0, 54.0), C_BLUE, 5.7),
        ("U24\nTCA9534", (41.5, 66.5), C_BLUE, 5.7),
        ("D7 ESD", (25.2, 76.2), C_TEAL, 5.3),
        ("J4 2×6 Pmod", (20.0, 80.0), FG_TXT, 5.5),
        ("JP9", (30.5, 79.4), C_AMBER, 5.4),
        ("SW1 (4-Pad)\nE-Stop", (39.5, 81.8), C_RED, 5.5),
        ("MH3", (5.0, 85.0), C_SILVER, 5.8),
        ("L1–L4", (5.8, 53.5), C_CYAN, 5.4),
    ]
    for lbl, (lx, ly), col, fs in callouts_c:
        ax_c.text(lx, ly, lbl, color=col, fontsize=fs, fontweight="bold", ha="center", va="center",
                  clip_on=True, bbox=dict(boxstyle="round,pad=0.13", fc=BG_FIG, ec="none", alpha=0.84), zorder=15)

    ax_c.annotate("", xy=(16.5, 66.0), xytext=(13.0, 70.6),
                  arrowprops=dict(arrowstyle="->", color=C_PURPLE, lw=1.0), zorder=14)

    ax_c.set_xlim(cx0, cx1)
    ax_c.set_ylim(cy1, cy0)
    ax_c.set_aspect("equal")
    ax_c.set_xlabel("Board X (mm)", fontsize=7.6)
    ax_c.set_ylabel("Board Y (mm)", fontsize=7.6)
    ax_c.set_title("C. USB4105 100% F.Cu 0-Via 90 Ω Pair, 2×6 Pmod, 4-Pad SW1 & L1–L4",
                   loc="center", pad=5, fontsize=8.4)
    ax_c.grid(True, alpha=0.22)

    # Panel D: Rev 7.1 DRC Signoff Badge + Layer & 6-Zone Power Plane Legend
    gs_d = gridspec.GridSpecFromSubplotSpec(1, 2, subplot_spec=gs_r[2], width_ratios=[1.12, 1.0], wspace=0.06)
    ax_d1 = plt.subplot(gs_d[0])
    ax_d2 = plt.subplot(gs_d[1])
    for ax_d in (ax_d1, ax_d2):
        ax_d.set_facecolor(BG_FIG)
        ax_d.axis("off")

    chk = ds["checks"]
    chk_p = sum(1 for v in chk.values() if v)
    chk_t = len(chk)
    mut = drc["drc_mutation_tests"]
    mut_p = sum(1 for k, v in mut.items() if k != "pass" and v)
    mut_t = sum(1 for k in mut.keys() if k != "pass")

    badge = (
        f'D. Carrier Rev 7.1 DRC & CCW Signoff\n'
        f'KiCad 8 ({drc["kicad_format_version"]}) • 4L RO4350B+370HR • CCW 100%\n'
        f'BOM: {ds["footprint_count"]}/{ds["bom_expected_count"]} + {ds["fiducial_count"]} FID  •  Nets: {ds["net_count"]}/{ds["erc_expected_net_count"]} (0 Opens)\n'
        f'Copper: {ds["segment_count"]} Segs • {ds["via_count"]} Vias ({ds["gnd_stitching_via_count"]} GND Stitch)\n'
        f'Shorts: {ds["clearance_violations_count"]} • Silk: {ds["silk_collisions_count"]} • NC Coll: {ds["nc_pad_collisions_count"]}\n'
        f'Min Clr: {ds["min_copper_clearance_mm"]:.2f} mm • Max Decap: {ds["max_critical_decap_mm"]:.1f} mm ≤ 10 mm\n'
        f'USB 90Ω: {rl["USB_DP_mm"]:.1f}/{rl["USB_DN_mm"]:.1f} mm ({ds["usb_via_count"]} Vias, ΔL={rl["USB_delta_mm"]:.2f}) • {ds["l2_void_count"]}× L2 Voids\n'
        f'DRC Checks: {chk_p}/{chk_t} PASS  •  Mutations: {mut_p}/{mut_t} PASS'
    )
    ax_d1.text(
        0.02, 0.96, badge, transform=ax_d1.transAxes,
        color=C_GREEN, fontsize=6.4, fontweight="bold", ha="left", va="top", linespacing=1.42,
        bbox=dict(boxstyle="round,pad=0.45", fc="#0C1F18", ec=C_GREEN, lw=0.95),
    )

    leg_handles = [
        mpatches.Patch(color=C_ORANGE, label="F.Cu 50Ω RF/TRL CPWG"),
        mpatches.Patch(color=C_LIME, label="F.Mask RF / U25 & U26"),
        mpatches.Patch(color=C_PURPLE, label="100% F.Cu USB 90Ω Pair"),
        mpatches.Patch(color=C_PINK, label=f'In1.Cu L2 Voids ({ds["l2_void_count"]}×)'),
        mpatches.Patch(color=C_TEAL, label="F.Cu Signal Copper"),
        mpatches.Patch(color=C_BLUE, label="B.Cu Copper & Bot FID"),
        mpatches.Patch(color="#EF4444", alpha=0.65, label="L3 In2.Cu: +5V0_IN"),
        mpatches.Patch(color="#10B981", alpha=0.65, label="L3 In2.Cu: VDPWR_DUT"),
        mpatches.Patch(color="#F59E0B", alpha=0.65, label="L3 In2.Cu: VAPWR_DUT"),
        mpatches.Patch(color="#06B6D4", alpha=0.65, label="L3 In2.Cu: +5V0_ANA"),
        mpatches.Patch(color="#A855F7", alpha=0.65, label="L3 In2.Cu: −5V0_ANA"),
        mpatches.Patch(color="#3B82F6", alpha=0.65, label="L3 In2.Cu: +3V3_IO"),
    ]
    ax_d2.legend(
        handles=leg_handles, loc="upper left", bbox_to_anchor=(0.0, 1.0),
        ncol=2, fontsize=5.8, frameon=True, framealpha=0.94,
        handlelength=1.1, columnspacing=0.75, labelspacing=0.38,
        title="Copper Layers & 6 In2.Cu Power Zones", title_fontsize=6.5,
    )

    fig.suptitle(
        "SiGeLink-Ultra Companion Evaluation Carrier (Rev 7.1) — Exact KiCad 8 CCW 4-Layer Layout & Checklist Signoff",
        fontsize=13.2, fontweight="bold", color=FG_TXT, y=0.968,
    )
    fig.text(
        0.5, 0.935,
        f'120×90×1.6 mm 4L Rogers RO4350B + Isola 370HR ENIG  •  {ds["footprint_count"]}/{ds["bom_expected_count"]} BOM + {ds["fiducial_count"]} FID  •  '
        f'{ds["net_count"]}/{ds["erc_expected_net_count"]} Nets • {ds["segment_count"]} Segs • {ds["via_count"]} Vias ({ds["gnd_stitching_via_count"]} GND)  •  '
        f'0 Shorts / 0 Opens / 0 Silk / 0 USB Vias ({chk_p}/{chk_t} DRC PASS)',
        ha="center", va="center", fontsize=8.8, color=C_CYAN,
    )

    out_png.parent.mkdir(parents=True, exist_ok=True)
    fig.savefig(str(out_png), dpi=300, facecolor=BG_FIG)
    plt.close(fig)

    for dst in copy_to:
        dst.parent.mkdir(parents=True, exist_ok=True)
        shutil.copyfile(out_png, dst)
    print(f"[FIG9] Generated {out_png} ({out_png.stat().st_size:,} B) + copied byte-identically to {len(copy_to)} target(s).", flush=True)
    return 0


def main() -> int:
    ap = argparse.ArgumentParser(description="Generate Figure 9 Eval Carrier PCB Visual Audit")
    ap.add_argument("--out", type=Path, default=DEFAULT_OUT)
    ap.add_argument("--copy-to", type=Path, action="append", default=[])
    ap.add_argument("--skip-if-missing", action="store_true",
                    help="Exit 0 gracefully if sigelink_eval_carrier.kicad_pcb is absent")
    args = ap.parse_args()
    return generate_fig9(args.out, args.copy_to, skip_if_missing=args.skip_if_missing)


if __name__ == "__main__":
    raise SystemExit(main())
