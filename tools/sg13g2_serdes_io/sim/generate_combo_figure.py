#!/usr/bin/env python3
"""SiGeLink-Ultra 4-Site 2.0 x 2.0 mm IHP OpenMPW Combo Die Figure Generator (Figure 7).

Extracts real GDSII polygons via headless KLayout from:
  - layout/openmpw_combo/sigelink_openmpw_combo_2x2mm_unfilled.gds (2000 x 2000 um)
  - layout/openmpw_combo/combo_site3_unchained_analog.gds (493.29 x 322.54 um)

and plots Figure 7 (`fig7_openmpw_combo_2x2mm.png`, 300 DPI, 2-panel):
  - Left : Full 2000 x 2000 um 4-Site Combo Die polygon floorplan with color-coded
           layers, clean non-overlapping site/pad callouts, and measured TX<->VCO /
           TX<->RX isolation & RF launch geometry.
  - Right: Top = Site 3 (0x22C8) real KLayout analog polygon zoom;
           Bottom = Site 3 real BiCMOS RC-PEX corner tuning/SOA, 3.98x tx_slew_cap2_1v2
           rise-time control, and 10.1x dcc_hr_1v2 duty-cycle suppression charts.

Zero hardcoded user home paths or conversation UUIDs.
"""

from __future__ import annotations

import argparse
import json
import os
import shutil
import struct
import subprocess
import sys
import tempfile
from pathlib import Path

import matplotlib
matplotlib.use("Agg")
import matplotlib.gridspec as gridspec
import matplotlib.patches as mpatches
import matplotlib.pyplot as plt
import numpy as np
from PIL import Image, ImageDraw

ROOT = Path(__file__).resolve().parent.parent

# Dark slate palette matching Figures 1-6 & SI characterization suite
BG_FIG = "#0D1117"
BG_AX = "#131922"
BG_CARD = "#161E2B"
FG_TXT = "#E6EDF3"
FG_DIM = "#9BA7B4"
GRID_C = "#253042"
BORDER_C = "#303E52"
C_CYAN = "#38BDF8"
C_BLUE = "#60A5FA"
C_TEAL = "#2DD4BF"
C_GREEN = "#34D399"
C_LIME = "#A3E635"
C_AMBER = "#FBBF24"
C_ORANGE = "#FB923C"
C_RED = "#F87171"
C_PURPLE = "#C084FC"
C_PINK = "#F472B6"
C_SILVER = "#CBD5E1"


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
        "grid.linewidth": 0.6,
        "font.family": "DejaVu Sans",
        "font.size": 9.0,
        "axes.titlesize": 10.5,
        "axes.titleweight": "bold",
        "legend.facecolor": "#111722",
        "legend.edgecolor": BORDER_C,
        "legend.fontsize": 7.8,
    })


def load_json(rel_path: str) -> dict:
    return json.loads((ROOT / rel_path).read_text())


def find_klayout_cmd() -> list[str]:
    for env_key in ("EDA_SHELL", "EDA_DEVSHELL", "LIBRELANE_APPIMAGE"):
        val = os.environ.get(env_key, "").strip()
        if val and os.path.isfile(val) and os.access(val, os.X_OK):
            return [val, "klayout"]
    default_app = Path.home() / ".local/eda/librelane-devshell-x86_64.AppImage"
    if default_app.is_file() and os.access(default_app, os.X_OK):
        return [str(default_app), "klayout"]
    kl = shutil.which("klayout")
    if kl:
        return [kl]
    raise RuntimeError("KLayout not found; set EDA_SHELL or add klayout to PATH.")


KLAYOUT_EXTRACT_SRC = r'''
import json, struct, sys, pya

cfg_path = sys.argv[1]
out_dir = sys.argv[2]
with open(cfg_path, "r") as fp:
    jobs = json.load(fp)

for job in jobs:
    ly = pya.Layout()
    ly.read(job["gds"])
    tname = job.get("top_cell")
    tc = ly.cell(tname) if tname else ly.top_cell()
    if tc is None:
        raise RuntimeError(f"Cell {tname!r} not found in {job['gds']}")
    dbu = ly.dbu
    bb = tc.bbox()
    bbox_um = [bb.left * dbu, bb.bottom * dbu, bb.right * dbu, bb.top * dbu]
    min_dim_dbu = int(round(job.get("min_dim_um", 0.0) / dbu))
    out_path = f"{out_dir}/{job['name']}.bin"
    with open(out_path, "wb") as out:
        out.write(struct.pack("<4dI", bbox_um[0], bbox_um[1], bbox_um[2], bbox_um[3], len(job["layers"])))
        for spec in job["layers"]:
            lnum, dnum = spec["layer"], spec["datatype"]
            li = ly.find_layer(lnum, dnum)
            boxes = []
            polys = []
            if li is not None:
                it = tc.begin_shapes_rec(li)
                while not it.at_end():
                    sh = it.shape()
                    if not sh.is_text():
                        tr = it.trans()
                        if sh.is_box():
                            b = sh.box.transformed(tr)
                            if min_dim_dbu <= 0 or (b.width() >= min_dim_dbu or b.height() >= min_dim_dbu):
                                boxes.append((b.left * dbu, b.bottom * dbu, b.right * dbu, b.top * dbu))
                        elif sh.is_polygon() or sh.is_path():
                            p = (sh.polygon if sh.is_polygon() else sh.path.polygon()).transformed(tr)
                            pb = p.bbox()
                            if min_dim_dbu <= 0 or (pb.width() >= min_dim_dbu or pb.height() >= min_dim_dbu):
                                pts = [(pt.x * dbu, pt.y * dbu) for pt in p.each_point_hull()]
                                if len(pts) >= 3:
                                    polys.append(pts)
                    it.next()
            out.write(struct.pack("<IIII", lnum, dnum, len(boxes), len(polys)))
            if boxes:
                buf = bytearray(len(boxes) * 16)
                off = 0
                for x0, y0, x1, y1 in boxes:
                    struct.pack_into("<4f", buf, off, x0, y0, x1, y1)
                    off += 16
                out.write(buf)
            for pts in polys:
                out.write(struct.pack("<I", len(pts)))
                buf = bytearray(len(pts) * 8)
                off = 0
                for x, y in pts:
                    struct.pack_into("<2f", buf, off, x, y)
                    off += 8
                out.write(buf)
'''


def extract_gds_geometries(jobs: list[dict]) -> dict[str, dict]:
    kl_cmd = find_klayout_cmd()
    with tempfile.TemporaryDirectory(prefix="combo_gds_extract_") as td:
        td_p = Path(td)
        cfg_p = td_p / "jobs.json"
        cfg_p.write_text(json.dumps(jobs))
        wrapper_p = td_p / "run_extract.py"
        wrapper_p.write_text(
            f"import sys\nsys.argv = ['extract_polys.py', {str(cfg_p)!r}, {str(td_p)!r}]\n"
            + KLAYOUT_EXTRACT_SRC
        )
        env = dict(os.environ)
        env["QT_QPA_PLATFORM"] = "offscreen"
        proc = subprocess.run(
            kl_cmd + ["-zz", "-b", "-r", str(wrapper_p)],
            env=env, capture_output=True, text=True, timeout=240,
        )
        if proc.returncode != 0:
            raise RuntimeError(f"KLayout extraction failed (rc={proc.returncode}):\n{proc.stdout}\n{proc.stderr}")
        results = {}
        for job in jobs:
            data = (td_p / f"{job['name']}.bin").read_bytes()
            off = 0
            x0, y0, x1, y1, n_layers = struct.unpack_from("<4dI", data, off)
            off += 36
            layers_out = {}
            for _ in range(n_layers):
                lnum, dnum, n_boxes, n_polys = struct.unpack_from("<IIII", data, off)
                off += 16
                if n_boxes:
                    boxes = np.frombuffer(data, dtype="<f4", count=n_boxes * 4, offset=off).reshape(n_boxes, 4).copy()
                    off += n_boxes * 16
                else:
                    boxes = np.zeros((0, 4), dtype=np.float32)
                polys = []
                for _p in range(n_polys):
                    (n_pts,) = struct.unpack_from("<I", data, off)
                    off += 4
                    pts = np.frombuffer(data, dtype="<f4", count=n_pts * 2, offset=off).reshape(n_pts, 2).copy()
                    off += n_pts * 8
                    polys.append(pts)
                layers_out[(lnum, dnum)] = {"boxes": boxes, "polys": polys}
            results[job["name"]] = {"bbox": (x0, y0, x1, y1), "layers": layers_out}
        return results


def hex_rgba(hex_c: str, alpha: int) -> tuple[int, int, int, int]:
    h = hex_c.lstrip("#")
    return (int(h[0:2], 16), int(h[2:4], 16), int(h[4:6], 16), alpha)


def rasterize_gds_layers(
    gds_data: dict,
    layer_styles: list[tuple[tuple[int, int], str, int, bool]],
    width_px: int,
    pad_frac: float = 0.01,
    supersample: int = 2,
    bg_hex: str = "#0B1018",
) -> tuple[Image.Image, tuple[float, float, float, float]]:
    bx0, by0, bx1, by1 = gds_data["bbox"]
    bw = max(bx1 - bx0, 1.0)
    bh = max(by1 - by0, 1.0)
    mx = bw * pad_frac
    my = bh * pad_frac
    ex0, ex1 = bx0 - mx, bx1 + mx
    ey0, ey1 = by0 - my, by1 + my
    ew, eh = ex1 - ex0, ey1 - ey0

    height_px = max(64, int(round(width_px * (eh / ew))))
    sw, sh = width_px * supersample, height_px * supersample
    sx, sy = sw / ew, sh / eh
    base = Image.new("RGBA", (sw, sh), hex_rgba(bg_hex, 255))

    for ld_key, color_hex, alpha, outline_only in layer_styles:
        ld = gds_data["layers"].get(ld_key)
        if not ld:
            continue
        boxes, polys = ld["boxes"], ld["polys"]
        if len(boxes) == 0 and len(polys) == 0:
            continue
        overlay = Image.new("RGBA", (sw, sh), (0, 0, 0, 0))
        draw = ImageDraw.Draw(overlay)
        rgba = hex_rgba(color_hex, alpha)
        outline_rgba = hex_rgba(color_hex, min(255, alpha + 45))

        if len(boxes) > 0:
            px0 = np.floor((boxes[:, 0] - ex0) * sx).astype(np.int32)
            px1 = np.ceil((boxes[:, 2] - ex0) * sx).astype(np.int32)
            py0 = np.floor((ey1 - boxes[:, 3]) * sy).astype(np.int32)
            py1 = np.ceil((ey1 - boxes[:, 1]) * sy).astype(np.int32)
            px1 = np.maximum(px1, px0 + 1)
            py1 = np.maximum(py1, py0 + 1)
            if outline_only:
                for x0i, y0i, x1i, y1i in zip(px0.tolist(), py0.tolist(), px1.tolist(), py1.tolist()):
                    draw.rectangle(
                        [x0i, y0i, x1i, y1i],
                        fill=hex_rgba(color_hex, max(16, alpha // 5)),
                        outline=outline_rgba,
                        width=max(2, supersample),
                    )
            else:
                for x0i, y0i, x1i, y1i in zip(px0.tolist(), py0.tolist(), px1.tolist(), py1.tolist()):
                    draw.rectangle([x0i, y0i, x1i, y1i], fill=rgba)

        for pts in polys:
            coords = list(zip(((pts[:, 0] - ex0) * sx).tolist(), ((ey1 - pts[:, 1]) * sy).tolist()))
            if outline_only:
                draw.polygon(coords, fill=hex_rgba(color_hex, max(16, alpha // 5)), outline=outline_rgba)
            else:
                draw.polygon(coords, fill=rgba)

        base = Image.alpha_composite(base, overlay)

    if supersample > 1:
        base = base.resize((width_px, height_px), Image.Resampling.LANCZOS)
    return base, (ex0, ex1, ey0, ey1)


def build_fig7(out_dir: Path, also_copy: Path | None) -> Path:
    combo_so = load_json("layout/openmpw_combo/openmpw_combo_signoff.json")
    s3_phy = load_json("layout/openmpw_combo/combo_site3_signoff.json")
    s4_so = load_json("layout/openmpw_combo/site4_coupons_signoff.json")
    s3_pex = load_json("sim/results/site3_unchained_signoff.json")

    print("[FIG7] Extracting real GDSII polygons via KLayout batch pass...")
    gds_jobs = [
        {
            "name": "combo_2x2",
            "gds": str(ROOT / "layout/openmpw_combo/sigelink_openmpw_combo_2x2mm_unfilled.gds"),
            "top_cell": "sigelink_openmpw_combo_2x2mm",
            "min_dim_um": 0.9,
            "layers": [
                {"layer": 39, "datatype": 0},   # EdgeSeal
                {"layer": 50, "datatype": 0},   # Metal4
                {"layer": 67, "datatype": 0},   # Metal5
                {"layer": 36, "datatype": 0},   # MIM
                {"layer": 126, "datatype": 0},  # TopMetal1
                {"layer": 134, "datatype": 0},  # TopMetal2
                {"layer": 33, "datatype": 0},   # EmWind (HBT)
                {"layer": 9, "datatype": 0},    # Passiv bondpads
                {"layer": 27, "datatype": 0},   # IND keepout
                {"layer": 160, "datatype": 0},  # NoMetFiller
            ],
        },
        {
            "name": "site3_ana",
            "gds": str(ROOT / "layout/openmpw_combo/combo_site3_unchained_analog.gds"),
            "top_cell": "combo_site3_unchained_analog",
            "min_dim_um": 0.0,
            "layers": [
                {"layer": 1, "datatype": 0},    # Activ
                {"layer": 8, "datatype": 0},    # Metal1
                {"layer": 30, "datatype": 0},   # Metal3
                {"layer": 50, "datatype": 0},   # Metal4
                {"layer": 67, "datatype": 0},   # Metal5
                {"layer": 36, "datatype": 0},   # MIM
                {"layer": 126, "datatype": 0},  # TopMetal1
                {"layer": 134, "datatype": 0},  # TopMetal2
                {"layer": 33, "datatype": 0},   # EmWind (HBT)
                {"layer": 27, "datatype": 0},   # IND
                {"layer": 160, "datatype": 0},  # NoMetFiller
            ],
        },
    ]
    gds_map = extract_gds_geometries(gds_jobs)

    combo_styles = [
        ((39, 0), "#94A3B8", 220, False),   # EdgeSeal
        ((50, 0), "#2563EB", 145, False),   # Metal4
        ((67, 0), "#10B981", 175, False),   # Metal5
        ((36, 0), "#E879F9", 215, False),   # MIM
        ((126, 0), "#F59E0B", 220, False),  # TopMetal1
        ((134, 0), "#E2E8F0", 240, False),  # TopMetal2
        ((33, 0), "#F43F5E", 235, False),   # EmWind HBT
        ((9, 0), "#38BDF8", 235, False),    # Passiv pads
        ((27, 0), "#FDE047", 170, True),    # IND keepout
        ((160, 0), "#84CC16", 150, True),   # NoMetFiller
    ]
    s3_styles = [
        ((1, 0), "#1F6F50", 145, False),    # Activ
        ((8, 0), "#475569", 130, False),    # Metal1
        ((30, 0), "#3B82F6", 155, False),   # Metal3
        ((50, 0), "#06B6D4", 170, False),   # Metal4
        ((67, 0), "#10B981", 190, False),   # Metal5
        ((36, 0), "#E879F9", 215, False),   # MIM
        ((126, 0), "#F59E0B", 225, False),  # TopMetal1
        ((134, 0), "#E2E8F0", 245, False),  # TopMetal2
        ((33, 0), "#F43F5E", 240, False),   # EmWind HBT
        ((27, 0), "#FDE047", 170, True),    # IND
        ((160, 0), "#84CC16", 175, True),   # NoMetFiller
    ]

    img_combo, ext_combo = rasterize_gds_layers(gds_map["combo_2x2"], combo_styles, width_px=2000, pad_frac=0.0)
    img_s3, ext_s3 = rasterize_gds_layers(gds_map["site3_ana"], s3_styles, width_px=1500, pad_frac=0.025)

    # Extract verbatim metrics from primary JSONs
    iso = combo_so["floorplan_and_isolation"]["isolation_metrics_um"]
    n_ports = combo_so["floorplan_and_isolation"]["top_ports_count"]
    fill_tot = sum(v["filler_polys"] for v in combo_so["signoff_gates"]["fill_and_sealring_isolation"]["fill_isolation"].values())
    rc = s3_pex["analog_rc_pex_signoff"]
    dig_ss = s3_pex["digital_core_signoff"]["opensta_strict_250ps_5pct_ocv"]["corners"]["SS_1p08V_125C"]
    dig_ss_fmax = 1000.0 / (4.0 - dig_ss["setup_wns_ns"])

    fig = plt.figure(figsize=(19.2, 11.2), facecolor=BG_FIG)
    fig.suptitle(
        "SiGeLink-Ultra — 4-Site 2.0 × 2.0 mm (4.00 mm²) IHP OpenMPW Combo Die (sigelink_openmpw_combo_2x2mm)",
        fontsize=14.4, fontweight="bold", color=FG_TXT, y=0.972,
    )
    fig.text(
        0.5, 0.938,
        f"Real KLayout GDSII Polygons & Site 3 (0x22C8) Real BiCMOS RC-PEX  |  {n_ports} Ports (0 Rogue) · 0 sg13g2_maximal DRC · 0 Density DRC (9 Layers) · 0/{fill_tot:,} Fill Overlaps · no_simplify=true LVS MATCH · 3-Site AMS PASS",
        ha="center", fontsize=8.9, color=FG_DIM,
    )

    outer = gridspec.GridSpec(1, 2, figure=fig, width_ratios=[1.12, 1.0], wspace=0.14, top=0.905, bottom=0.075, left=0.042, right=0.975)

    # =========================================================================
    # LEFT PANEL: Full 2000 x 2000 um 4-Site OpenMPW Combo Die Floorplan
    # =========================================================================
    axL = fig.add_subplot(outer[0, 0])
    axL.set_facecolor("#090D14")
    axL.imshow(img_combo, extent=ext_combo, origin="upper", aspect="equal")
    axL.set_xlim(-175, 2175)
    axL.set_ylim(-165, 2165)
    axL.set_xlabel("X (µm)  —  Exact 2000.0 × 2000.0 µm (5 × 5 Density Tiles, SG13_dev::sealring)", fontweight="bold")
    axL.set_ylabel("Y (µm)", fontweight="bold")
    axL.set_title("A. Full 2000 × 2000 µm 4-Site Combo Die GDSII Floorplan (Pre-Fill Real Polygons)", loc="left", pad=8)

    def draw_box(ax, x0, y0, x1, y1, col, ls="--", lw=1.3):
        ax.add_patch(mpatches.Rectangle((x0, y0), x1 - x0, y1 - y0, fill=False, edgecolor=col, linestyle=ls, linewidth=lw, zorder=6))

    # Region outlines matching exact GDS cell bounding boxes
    draw_box(axL, 245.0, 1295.0, 1099.4, 1608.7, C_GREEN, ls="-", lw=1.5)       # Site 1 OptB
    draw_box(axL, 1445.0, 1455.0, 1864.5, 1768.7, C_CYAN, ls="-", lw=1.5)       # Site 2 OptA
    draw_box(axL, 604.0, 500.0, 1026.4, 825.1, C_PURPLE, ls="-", lw=1.4)        # Site 3 Dig
    draw_box(axL, 1073.2, 501.2, 1566.5, 823.7, C_PINK, ls="-", lw=1.5)         # Site 3 Ana
    draw_box(axL, 1164.0, 65.0, 1676.0, 391.0, C_ORANGE, ls="--", lw=1.35)      # South TX GSSG
    draw_box(axL, 1609.0, 482.0, 1935.0, 994.0, C_ORANGE, ls="--", lw=1.35)     # East RX GSSG
    draw_box(axL, 1230.0, 1495.8, 1331.7, 1550.2, C_LIME, ls="-", lw=1.2)       # IO Mux
    # Site 4 7 coupons in amber dashed boxes
    for (x0, y0, x1, y1) in [
        (68.0, 62.0, 352.0, 180.0),       # cal_gsg_open
        (600.0, 62.0, 972.0, 388.0),      # cal_esd_tlp_pad
        (190.0, 320.0, 574.0, 544.0),     # cal_tm1_ind_clean
        (190.0, 610.0, 574.0, 834.0),     # cal_tm1_ind_ovtm2
        (190.0, 900.0, 574.0, 1196.0),    # cal_tm2_ind_vco
        (1138.0, 1300.0, 1422.0, 1418.0), # cal_gsg_short
        (1640.0, 1103.0, 1938.0, 1387.0), # cal_gsg_thru
    ]:
        draw_box(axL, x0, y0, x1, y1, C_AMBER, ls=":", lw=1.25)

    # Margin Callouts (ZERO overlap with interior silicon!)
    pill = lambda ec, fc="#0F1724": dict(boxstyle="round,pad=0.26", facecolor=fc, edgecolor=ec, lw=1.05, alpha=0.95)
    arr = lambda c: dict(arrowstyle="-|>,head_length=0.45,head_width=0.28", color=c, lw=1.2)

    # Top margin: North IO + NE UA0..5 pads
    axL.annotate(
        "North Digital IO: 16× sg13g2_io (SPI, REF_CLK, RST_N, SAFE_KILL_N, ENA_S1..3, DIV_MON)",
        xy=(720, 1936), xytext=(720, 2075), ha="center", va="center", fontsize=7.0, fontweight="bold",
        color=C_SILVER, bbox=pill(C_BLUE), arrowprops=arr(C_BLUE), zorder=10,
    )
    axL.annotate(
        "NE OptA Pads\nPAD_UA0..5 (105–248 µm)",
        xy=(1715, 1930), xytext=(1805, 2075), ha="center", va="center", fontsize=6.8, fontweight="bold",
        color=C_CYAN, bbox=pill(C_CYAN), arrowprops=arr(C_CYAN), zorder=10,
    )

    # West margin: Isolated dual-bondwire power column
    axL.text(
        -95, 1060,
        "West Isolated Power Column (15 Pads: 2× VDPWR_S1/S2, 2× VAPWR_S2, 2× VDD_S3, 2× VCC_S3, 5× VSS)",
        ha="center", va="center", rotation=90, fontsize=6.9, fontweight="bold",
        color=C_TEAL, bbox=pill(C_TEAL), zorder=10,
    )
    axL.annotate("", xy=(65, 1060), xytext=(-45, 1060), arrowprops=arr(C_TEAL), zorder=10)

    # Bottom margin: Site 4 Open, ESD TLP, and South TX GSSG
    axL.annotate(
        "S4: GSG Open",
        xy=(210, 62), xytext=(210, -85), ha="center", va="center", fontsize=6.9, fontweight="bold",
        color=C_AMBER, bbox=pill(C_AMBER), arrowprops=arr(C_AMBER), zorder=10,
    )
    axL.annotate(
        "S4: ESD TLP Pad\n(674 µm to VCO)",
        xy=(786, 62), xytext=(786, -85), ha="center", va="center", fontsize=6.8, fontweight="bold",
        color=C_AMBER, bbox=pill(C_AMBER), arrowprops=arr(C_AMBER), zorder=10,
    )
    axL.annotate(
        f"South TX 100 µm Bridged-T GSSG\nLaunch to edge: {iso['tx_launch_to_tile_edge_um']:.1f} µm",
        xy=(1420, 65), xytext=(1490, -85), ha="center", va="center", fontsize=6.9, fontweight="bold",
        color=C_ORANGE, bbox=pill(C_ORANGE), arrowprops=arr(C_ORANGE), zorder=10,
    )

    # East margin: East RX GSSG + S4 Thru + Site 2 OptA
    axL.text(
        2085, 738,
        f"East RX 100 µm Bridged-T GSSG ({iso['rx_launch_to_tile_edge_um']:.1f} µm launch)",
        ha="center", va="center", rotation=270, fontsize=6.9, fontweight="bold",
        color=C_ORANGE, bbox=pill(C_ORANGE), zorder=10,
    )
    axL.annotate("", xy=(1940, 738), xytext=(2038, 738), arrowprops=arr(C_ORANGE), zorder=10)

    axL.text(
        2085, 1245,
        "S4: GSG Thru",
        ha="center", va="center", rotation=270, fontsize=6.8, fontweight="bold",
        color=C_AMBER, bbox=pill(C_AMBER), zorder=10,
    )
    axL.annotate("", xy=(1942, 1245), xytext=(2042, 1245), arrowprops=arr(C_AMBER), zorder=10)

    axL.text(
        2085, 1612,
        "Site 2: OptA 0x22C2\n420×314 µm (R180)",
        ha="center", va="center", rotation=270, fontsize=6.9, fontweight="bold",
        color=C_CYAN, bbox=pill(C_CYAN), zorder=10,
    )
    axL.annotate("", xy=(1868, 1612), xytext=(2026, 1612), arrowprops=arr(C_CYAN), zorder=10)

    # Interior Open-Bay Callouts (sitting strictly in wide open corridors!)
    # Open Bay NW-Center (X=620..1120, Y=860..1245)
    axL.annotate(
        "Site 1: Option B (0x22C4)\n854.4 × 313.7 µm verbatim\n1.20 V TT Canary (0 TM2)",
        xy=(720, 1295), xytext=(865, 1170), ha="center", va="center", fontsize=7.0, fontweight="bold",
        color=C_GREEN, bbox=pill(C_GREEN, "#0D201A"), arrowprops=arr(C_GREEN), zorder=10,
    )
    axL.annotate(
        "Site 4 (7/7 DRC=0, LVS MATCH)\nTM1 Clean · TM1 OvTM2 · TM2 VCO\n(min 674.2 µm to Site 3 VCO)",
        xy=(574, 960), xytext=(865, 975), ha="center", va="center", fontsize=6.7, fontweight="bold",
        color=C_AMBER, bbox=pill(C_AMBER, "#20190D"), arrowprops=arr(C_AMBER), zorder=10,
    )

    # Open Bay NE-Center (X=1150..1600, Y=900..1250)
    axL.annotate(
        "S4: GSG Short",
        xy=(1280, 1300), xytext=(1355, 1195), ha="center", va="center", fontsize=6.8, fontweight="bold",
        color=C_AMBER, bbox=pill(C_AMBER), arrowprops=arr(C_AMBER), zorder=10,
    )
    axL.annotate(
        "IO Mux (14 gates)",
        xy=(1280, 1552), xytext=(1280, 1606), ha="center", va="center", fontsize=6.4, fontweight="bold",
        color=C_LIME, bbox=pill(C_LIME), arrowprops=arr(C_LIME), zorder=10,
    )
    axL.annotate(
        "Site 3: Unchained (0x22C8)\nDig 422×325 + Ana 493×323 µm\nTM2 VCO · 32G RF · Slew · DCC",
        xy=(1320, 824), xytext=(1370, 1020), ha="center", va="center", fontsize=7.0, fontweight="bold",
        color=C_PINK, bbox=pill(C_PINK, "#221122"), arrowprops=arr(C_PINK), zorder=10,
    )
    # Also pointer from Site 3 badge to Site 3 Dig
    axL.annotate("", xy=(950, 825), xytext=(1215, 970), arrowprops=arr(C_PURPLE), zorder=9)

    # Measured Isolation Dimension Arrows (TX<->VCO = 548.7 um, TX<->RX = 605.8 um)
    # Site 3 VCO center in global coords: S3A_OX(1072)+106 = 1178, S3A_OY(500)+246 = 746
    # South TX coil center: ~(1420, 228); East RX coil center: ~(1772, 738)
    axL.annotate(
        "", xy=(1178, 746), xytext=(1420, 228),
        arrowprops=dict(arrowstyle="<|-|>,head_length=0.45,head_width=0.25", color=C_CYAN, lw=1.4, ls="--"),
        zorder=9,
    )
    axL.text(
        1255, 455, f"TX↔VCO\n{iso['tx_coil_to_vco_um']:.1f} µm",
        ha="center", va="center", fontsize=6.7, fontweight="bold", color=C_CYAN,
        bbox=dict(boxstyle="round,pad=0.20", facecolor="#091521", edgecolor=C_CYAN, lw=0.85, alpha=0.94), zorder=11,
    )
    axL.annotate(
        "", xy=(1772, 738), xytext=(1420, 228),
        arrowprops=dict(arrowstyle="<|-|>,head_length=0.45,head_width=0.25", color=C_LIME, lw=1.4, ls="--"),
        zorder=9,
    )
    axL.text(
        1755, 365, f"TX↔RX Coil\n{iso['tx_coil_to_rx_coil_um']:.1f} µm",
        ha="center", va="center", fontsize=6.7, fontweight="bold", color=C_LIME,
        bbox=dict(boxstyle="round,pad=0.20", facecolor="#111F0D", edgecolor=C_LIME, lw=0.85, alpha=0.94), zorder=11,
    )

    # Layer Legend Strip along figure bottom
    legend_layers = [
        ("TopMetal2 (134/0)", "#E2E8F0"),
        ("TopMetal1 (126/0)", "#F59E0B"),
        ("Passiv Pads (9/0)", "#38BDF8"),
        ("Metal5 (67/0)", "#10B981"),
        ("Metal4 (50/0)", "#2563EB"),
        ("MIM Cap (36/0)", "#E879F9"),
        ("HBT EmWind (33/0)", "#F43F5E"),
        ("IND Keepout (27/0)", "#FDE047"),
        ("NoMetFiller (160/0)", "#84CC16"),
        ("EdgeSeal (39/0)", "#94A3B8"),
    ]
    handles = [mpatches.Patch(facecolor=c, edgecolor="#0B1018", label=lbl) for lbl, c in legend_layers]
    fig.legend(
        handles=handles, loc="lower center", ncol=10, frameon=True,
        facecolor="#111722", edgecolor=BORDER_C, fontsize=7.3,
        bbox_to_anchor=(0.50, 0.008), handlelength=1.1, columnspacing=0.95,
    )

    # =========================================================================
    # RIGHT PANEL: Top = Site 3 Analog Zoom | Bottom = Site 3 Real RC-PEX Summary
    # =========================================================================
    right_gs = gridspec.GridSpecFromSubplotSpec(2, 1, subplot_spec=outer[0, 1], height_ratios=[1.12, 1.0], hspace=0.30)

    # --- Top-Right: Site 3 (0x22C8) Real KLayout Analog Zoom ---
    axR1 = fig.add_subplot(right_gs[0, 0])
    axR1.set_facecolor("#090D14")
    axR1.imshow(img_s3, extent=ext_s3, origin="upper", aspect="equal")
    axR1.set_xlim(-25, 545)
    axR1.set_ylim(-28, 355)
    axR1.set_xlabel("Site 3 Analog Local X (µm)", fontweight="bold")
    axR1.set_ylabel("Local Y (µm)", fontweight="bold")
    axR1.set_title(
        f"B. Site 3 (0x22C8) Unchained Analog Zoom ({s3_phy['width_um']:.2f} × {s3_phy['height_um']:.2f} µm · 0.0 µm² Halo · 0 TGO · 0 DRC · Flat LVS MATCH)",
        loc="left", fontsize=9.3, pad=6,
    )

    # Clean non-overlapping callouts inside/around Site 3 zoom
    axR1.annotate(
        "TM2 inductor3 VCO\n(w=5u, d=71u, 0.0 µm² halo)",
        xy=(106, 246), xytext=(106, 336), ha="center", va="center", fontsize=6.8, fontweight="bold",
        color=C_CYAN, bbox=pill(C_CYAN), arrowprops=arr(C_CYAN), zorder=10,
    )
    axR1.annotate(
        "VCO Core + 4b SwCap +\ndcc_hr_1v2 Twin-OTA",
        xy=(305, 240), xytext=(335, 336), ha="center", va="center", fontsize=6.8, fontweight="bold",
        color=C_PURPLE, bbox=pill(C_PURPLE), arrowprops=arr(C_PURPLE), zorder=10,
    )
    axR1.annotate(
        "RX CTLE + 3:1 LB + OS-DAC/EOM",
        xy=(260, 125), xytext=(110, 126), ha="center", va="center", fontsize=6.6, fontweight="bold",
        color=C_TEAL, bbox=pill(C_TEAL), arrowprops=arr(C_TEAL), zorder=10,
    )
    axR1.annotate(
        "4-Stg CML /16 +\nPRBS-7 + CMOS /8",
        xy=(260, 56), xytext=(108, 32), ha="center", va="center", fontsize=6.6, fontweight="bold",
        color=C_GREEN, bbox=pill(C_GREEN), arrowprops=arr(C_GREEN), zorder=10,
    )
    axR1.annotate(
        "tx_slew_cap2_1v2\n+ 32G Ext TX Drv",
        xy=(390, 68), xytext=(318, -14), ha="center", va="center", fontsize=6.6, fontweight="bold",
        color=C_AMBER, bbox=pill(C_AMBER), arrowprops=arr(C_AMBER), zorder=10,
    )
    axR1.annotate(
        "South TX_EXT_P/N",
        xy=(425, 3.5), xytext=(456, -14), ha="center", va="center", fontsize=6.6, fontweight="bold",
        color=C_ORANGE, bbox=pill(C_ORANGE), arrowprops=arr(C_ORANGE), zorder=10,
    )
    axR1.annotate(
        "East\nRX_EXT",
        xy=(492.5, 121), xytext=(516, 185), ha="center", va="center", fontsize=6.6, fontweight="bold",
        color=C_ORANGE, bbox=pill(C_ORANGE), arrowprops=arr(C_ORANGE), zorder=10,
    )
    axR1.text(
        -12, 162, "70-Pin Dig↔Ana M3 Bus",
        ha="center", va="center", rotation=90, fontsize=6.4, fontweight="bold",
        color=C_SILVER, bbox=dict(boxstyle="round,pad=0.16", facecolor="#111722", edgecolor=BORDER_C, lw=0.8), zorder=10,
    )

    # --- Bottom-Right: Two Quantitative Site 3 Real RC-PEX Summary Charts ---
    bot_gs = gridspec.GridSpecFromSubplotSpec(1, 2, subplot_spec=right_gs[1, 0], width_ratios=[1.12, 1.0], wspace=0.26)

    # B1: Site 3 Real RC-PEX VCO Corners & SOA
    axB1 = fig.add_subplot(bot_gs[0, 0])
    tt_lo = rc["tt27_1v20_vco_div_prbs"]["sw15"]["RES_F_GHZ"]
    tt_hi = rc["tt27_1v20_vco_div_prbs"]["sw0"]["RES_F_GHZ"]
    ss_lo = rc["ss125_1v14_x1p58r_rcpex"]["corners"]["ss125_sw15"]["RES_F_GHZ"]
    ss_hi = rc["ss125_1v14_x1p58r_rcpex"]["corners"]["ss125_sw0"]["RES_F_GHZ"]
    ff_f = rc["ffm40_1v26_hiq25_timestep_halving_soa"]["ff_0p5ps"]["RES_F_GHZ"]
    ff_vce = rc["ffm40_1v26_hiq25_timestep_halving_soa"]["ff_0p5ps"]["max_vce_all_V"]
    tx32_mv = rc["tt27_ext_rf_32g_tx_rx"]["result"]["RES_TX32_PP"] * 1000.0
    off_ua = rc["off_leakage_1v20_27C_uA"]

    y_pos = np.array([2.0, 1.0, 0.0])
    # y=2.0: TT 27°C / 1.20 V RC-PEX
    axB1.barh(2.0, tt_hi - tt_lo, left=tt_lo, height=0.44, color=C_CYAN, alpha=0.90, edgecolor="#0B1018", lw=0.9)
    axB1.text(tt_hi + 0.18, 2.0, f"{tt_lo:.2f}–{tt_hi:.2f} GHz", va="center", ha="left", fontsize=7.4, fontweight="bold", color=C_CYAN)
    # y=1.0: SS 125°C / 1.14 V ×1.58 R RC-PEX
    axB1.barh(1.0, ss_hi - ss_lo, left=ss_lo, height=0.44, color=C_GREEN, alpha=0.90, edgecolor="#0B1018", lw=0.9)
    axB1.text(ss_hi + 0.18, 1.0, f"{ss_lo:.2f}–{ss_hi:.2f} GHz (/128)", va="center", ha="left", fontsize=7.3, fontweight="bold", color=C_GREEN)
    # y=0.0: FF -40°C / 1.26 V +25% Q @ 0.5 ps SOA extreme
    axB1.scatter([ff_f], [0.0], color=C_AMBER, s=68, zorder=6, edgecolor="#0B1018", linewidth=0.9)
    axB1.plot([12.0, ff_f], [0.0, 0.0], color=C_AMBER, lw=1.6, ls=":", alpha=0.75)
    axB1.text(ff_f - 0.12, 0.24, f"{ff_f:.2f} GHz · Vce={ff_vce:.3f} V (<1.35 V)", va="bottom", ha="right", fontsize=7.0, fontweight="bold", color=C_AMBER)

    axB1.axvline(16.0, color=C_RED, linestyle="--", linewidth=1.2, label="16.0 GHz Half-Rate Target")
    axB1.set_yticks(y_pos)
    axB1.set_yticklabels(["TT 27°C\n1.20V RC-PEX", "SS 125°C\n1.14V ×1.58R", "FF -40°C\n+25%Q (0.5ps)"], fontsize=7.6)
    axB1.set_xlim(11.8, 21.8)
    axB1.set_ylim(-0.92, 2.72)
    axB1.set_xlabel("Site 3 Real BiCMOS RC-PEX Frequency (GHz)", fontsize=8.0, fontweight="bold")
    axB1.set_title("C. Site 3 Real RC-PEX Corners & SOA", loc="left", fontsize=9.2, pad=5)
    axB1.grid(axis="x", linestyle="--", alpha=0.45)
    axB1.legend(loc="upper right", fontsize=6.9, framealpha=0.92)
    axB1.text(
        0.02, 0.04,
        f"Ext 32G TX: {tx32_mv:.1f} mVppd | Off: {off_ua:.3f} µA\nDig OCV SS: +{dig_ss['setup_wns_ns']:.3f} ns ({dig_ss_fmax:.1f} MHz) · 3/3 GLS 9/9",
        transform=axB1.transAxes, ha="left", va="bottom", fontsize=6.5, color=FG_TXT,
        bbox=dict(boxstyle="round,pad=0.25", facecolor=BG_CARD, edgecolor=C_BLUE, lw=0.85),
    )

    # B2: Site 3 Real RC-PEX tx_slew_cap2_1v2 (3.98x) & dcc_hr_1v2 (10.1x)
    axB2 = fig.add_subplot(bot_gs[0, 1])
    sl = rc["tt27_tx_slew_cap2"]
    codes = ["00", "01", "10", "11"]
    tr_vals = [sl[f"slew_{c}"]["RES_TR_PS"] for c in codes]
    bar_cols = [C_CYAN, C_BLUE, C_PURPLE, C_PINK]
    x_sl = np.arange(4)
    axB2.bar(x_sl, tr_vals, width=0.56, color=bar_cols, alpha=0.90, edgecolor="#0B1018", lw=0.9)
    for i, v in enumerate(tr_vals):
        axB2.text(i, v + 3.2, f"{v:.1f} ps", ha="center", va="bottom", fontsize=7.4, fontweight="bold", color=bar_cols[i])
    axB2.set_xticks(x_sl)
    axB2.set_xticklabels([f"slew\n{c}" for c in codes], fontsize=7.8)
    axB2.set_ylabel("Real RC-PEX TX Rise Time (ps)", fontsize=8.0, fontweight="bold")
    axB2.set_ylim(0, 168)
    axB2.grid(axis="y", linestyle="--", alpha=0.45)
    axB2.set_title("D. Site 3 Real RC-PEX Slew & DCC", loc="left", fontsize=9.2, pad=5)

    dcc = rc["tt27_dcc_hr_1v2"]["result"]
    dcc_ratio = dcc["RES_DCD_OFF_PS"] / dcc["RES_DCD_ON_PS"]
    axB2.text(
        0.03, 0.95,
        f"tx_slew_cap2_1v2: {sl['slowdown_11_vs_00_x']:.2f}× slowdown\n"
        f"(594–608 mVppd steady; 0 fF pad @ 00)\n"
        f"dcc_hr_1v2 @ {dcc['RES_F_GHZ']:.2f} GHz:\n"
        f"DCD {dcc['RES_DCD_OFF_PS']:.3f} → {dcc['RES_DCD_ON_PS']:.3f} ps ({dcc_ratio:.1f}×)",
        transform=axB2.transAxes, ha="left", va="top", fontsize=6.7, color=FG_TXT,
        bbox=dict(boxstyle="round,pad=0.28", facecolor="#10241D", edgecolor=C_GREEN, lw=0.9),
    )

    out_dir.mkdir(parents=True, exist_ok=True)
    dst = out_dir / "fig7_openmpw_combo_2x2mm.png"
    fig.savefig(dst, dpi=300, facecolor=fig.get_facecolor(), bbox_inches="tight", pad_inches=0.16)
    plt.close(fig)
    if also_copy is not None and also_copy.resolve() != out_dir.resolve():
        also_copy.mkdir(parents=True, exist_ok=True)
        shutil.copy2(dst, also_copy / "fig7_openmpw_combo_2x2mm.png")
    return dst


def main() -> int:
    parser = argparse.ArgumentParser(description="Generate Figure 7 (4-Site 2.0x2.0 mm IHP OpenMPW Combo Die).")
    parser.add_argument("--out-dir", type=Path, default=ROOT / "docs/figures", help="Primary output directory")
    parser.add_argument("--also-copy", type=Path, default=None, help="Optional second directory for byte-identical copy")
    args = parser.parse_args()
    apply_dark_style()
    out_p = build_fig7(args.out_dir, args.also_copy)
    print(f"  [OK] {out_p} ({out_p.stat().st_size:,} B)")
    return 0


if __name__ == "__main__":
    sys.exit(main())
