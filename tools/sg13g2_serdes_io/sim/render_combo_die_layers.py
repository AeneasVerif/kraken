#!/usr/bin/env python3
"""
High-Resolution 3x3 Layer-by-Layer Visual Inspector for the 2.0 x 2.0 mm
4-Site IHP OpenMPW Combo Die (`sigelink_openmpw_combo_2x2mm.gds`).

Extracts real GDSII polygon bounding boxes/rectangles via KLayout (`pya`) and renders
a crisp 300-DPI 3x3 dark-theme panel view (FEOL/HBT, M1-M2, M3, M4, M5, MIM+Halos,
TM1, TM2, and Composite Floorplan) into our local artifact directory.
"""

from __future__ import annotations

import json
import os
import subprocess
import sys
import tempfile
from pathlib import Path


EXTRACT_PY = r"""
import json, sys, pya
from pathlib import Path

gds_path = sys.argv[1]
out_json = sys.argv[2]
max_polys_per_grp = int(sys.argv[3])

ly = pya.Layout()
ly.read(gds_path)
top = ly.cell("sigelink_openmpw_combo_2x2mm")
if top is None:
    tops = ly.top_cells()
    top = max(tops, key=lambda c: c.dbbox().area())
dbu = ly.dbu
bbox = top.dbbox()

groups = {
    "FEOL_HBT": [(1,0), (5,0), (33,0), (26,0), (44,0)],
    "M1_M2":    [(8,0), (10,0)],
    "M3":       [(30,0)],
    "M4":       [(50,0)],
    "M5":       [(67,0)],
    "MIM_HALO": [(36,0), (160,0), (27,0)],
    "TM1":      [(126,0)],
    "TM2":      [(134,0)],
    "PAD_SEAL": [(9,0), (9,2), (39,0)],
}

out = {"top": top.name, "bbox": [bbox.left, bbox.bottom, bbox.right, bbox.top], "groups": {}, "subcells": []}
for inst in top.each_inst():
    cb = inst.dbbox()
    nm = inst.cell.name
    if cb.area() > 5000.0 and "FILL" not in nm.upper() and "SEALRING" not in nm.upper():
        out["subcells"].append({"name": nm, "box": [round(cb.left,1), round(cb.bottom,1), round(cb.right,1), round(cb.top,1)]})

for gname, lspecs in groups.items():
    rects = []
    for lnum, dt in lspecs:
        li = ly.find_layer(lnum, dt)
        if li is None:
            continue
        it = top.begin_shapes_rec(li)
        step = 1
        cnt = 0
        while not it.at_end():
            sh = it.shape()
            if not sh.is_text():
                b = sh.bbox().transformed(it.trans())
                w_um = b.width() * dbu
                h_um = b.height() * dbu
                if w_um * h_um >= 1.5 or lnum in (33, 36, 126, 134, 9, 160, 27):
                    if cnt % step == 0:
                        rects.append([round(b.left*dbu, 2), round(b.bottom*dbu, 2), round(w_um, 2), round(h_um, 2), lnum])
                    cnt += 1
                    if len(rects) >= max_polys_per_grp:
                        rects = rects[::2]
                        step *= 2
            it.next()
    out["groups"][gname] = rects
Path(out_json).write_text(json.dumps(out))
print("Extracted", gds_path, "top=", top.name, "subcells=", len(out["subcells"]), {k: len(v) for k, v in out["groups"].items()})
"""


def render(gds_path: Path, out_png: Path, max_polys: int = 35000) -> None:
    import matplotlib
    matplotlib.use("Agg")
    import matplotlib.pyplot as plt
    from matplotlib.collections import PatchCollection
    from matplotlib.patches import Rectangle

    app = os.environ.get("EDA_SHELL") or os.environ.get("LIBRELANE_APPIMAGE") or str(Path.home() / ".local/eda/librelane-devshell-x86_64.AppImage")
    kl_cmd = [app, "klayout"] if (app and Path(app).is_file()) else ["klayout"]
    with tempfile.TemporaryDirectory(prefix="combo_render_") as td:
        td_p = Path(td)
        ext_py = td_p / "extract.py"
        ext_py.write_text(EXTRACT_PY)
        data_json = td_p / "layers.json"
        run_py = td_p / "run.py"
        run_py.write_text(
            f"import sys\nsys.argv = ['extract.py', {str(gds_path)!r}, {str(data_json)!r}, {str(max_polys)!r}]\n"
            f"exec(open({str(ext_py)!r}).read())\n"
        )
        r = subprocess.run(kl_cmd + ["-b", "-r", str(run_py)], capture_output=True, text=True, timeout=240)
        if r.returncode != 0 or not data_json.is_file():
            raise RuntimeError(f"KLayout extract failed: {r.stderr[-600:]}")
        data = json.loads(data_json.read_text())

    x0, y0, x1, y1 = data["bbox"]
    panels = [
        ("1. FEOL Active + HBT EmWind + TGO", ["FEOL_HBT"], {1: "#2dd4bf", 5: "#f43f5e", 33: "#fbbf24", 26: "#fb923c", 44: "#a855f7"}),
        ("2. Metal 1 + Metal 2", ["M1_M2"], {8: "#38bdf8", 10: "#818cf8"}),
        ("3. Metal 3", ["M3"], {30: "#60a5fa"}),
        ("4. Metal 4", ["M4"], {50: "#22d3ee"}),
        ("5. Metal 5", ["M5"], {67: "#34d399"}),
        ("6. MIM Caps + IND / NoMetFiller Halos", ["MIM_HALO"], {36: "#e879f9", 160: "#84cc16", 27: "#facc15"}),
        ("7. TopMetal1 (2 um)", ["TM1"], {126: "#f97316"}),
        ("8. TopMetal2 (3 um) + Bondpads", ["TM2", "PAD_SEAL"], {134: "#f8fafc", 9: "#38bdf8", 39: "#94a3b8"}),
        ("9. Full Composite 4-Site Die Floorplan", ["M3", "M4", "M5", "MIM_HALO", "TM1", "TM2", "PAD_SEAL"],
         {30: "#1d4ed8", 50: "#0891b2", 67: "#10b981", 36: "#e879f9", 160: "#84cc16", 27: "#facc15", 126: "#f97316", 134: "#f8fafc", 9: "#38bdf8", 39: "#64748b"}),
    ]

    fig, axes = plt.subplots(3, 3, figsize=(18, 18), dpi=200, facecolor="#0b1020")
    fig.suptitle(
        f"SiGeLink-Ultra 4-Site OpenMPW Combo Die — Layer-by-Layer GDSII Audit\n"
        f"{data['top']} ({x1-x0:.1f} x {y1-y0:.1f} um = {(x1-x0)*(y1-y0)/1e6:.2f} mm^2)",
        color="#f8fafc", fontsize=15, fontweight="bold", y=0.985,
    )
    for ax, (title, grps, cmap) in zip(axes.flat, panels):
        ax.set_facecolor("#0f172a")
        ax.set_xlim(x0 - 30, x1 + 30)
        ax.set_ylim(y0 - 30, y1 + 30)
        ax.set_aspect("equal")
        ax.set_title(title, color="#e2e8f0", fontsize=10.5, fontweight="bold", pad=6)
        ax.tick_params(colors="#94a3b8", labelsize=7)
        for sp in ax.spines.values():
            sp.set_color("#334155")
        by_layer = {}
        for g in grps:
            for rx, ry, rw, rh, ln in data["groups"].get(g, []):
                by_layer.setdefault(ln, []).append(Rectangle((rx, ry), rw, rh))
        for ln, rects in by_layer.items():
            if not rects:
                continue
            alpha = 0.35 if ln in (160, 27) else 0.78
            pc = PatchCollection(rects, facecolor=cmap.get(ln, "#cbd5e1"), edgecolor="none", alpha=alpha)
            ax.add_collection(pc)
        if "Composite" in title:
            for sc in data["subcells"][:18]:
                bx0, by0, bx1, by1 = sc["box"]
                ax.add_patch(Rectangle((bx0, by0), bx1 - bx0, by1 - by0, fill=False, edgecolor="#fde047", lw=0.8, ls="--"))
                ax.text((bx0 + bx1) / 2, (by0 + by1) / 2, sc["name"][:22], color="#fef08a", fontsize=6.5, ha="center", va="center",
                        bbox=dict(boxstyle="round,pad=0.15", fc="#0f172a", ec="none", alpha=0.75))

    plt.tight_layout(rect=[0, 0, 1, 0.96])
    out_png.parent.mkdir(parents=True, exist_ok=True)
    fig.savefig(out_png, facecolor=fig.get_facecolor())
    plt.close(fig)
    print(f"Saved {out_png} ({out_png.stat().st_size} B)")


if __name__ == "__main__":
    root = Path(__file__).resolve().parent.parent
    gds_arg = Path(sys.argv[1]) if len(sys.argv) > 1 else root / "layout/openmpw_combo/sigelink_openmpw_combo_2x2mm_unfilled.gds"
    png_arg = Path(sys.argv[2]) if len(sys.argv) > 2 else root / "docs/figures/combo_die_2x2mm_layer_by_layer.png"
    render(gds_arg, png_arg)
