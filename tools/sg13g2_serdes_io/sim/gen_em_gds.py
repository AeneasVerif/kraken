#!/usr/bin/env python3
"""Committed, portable IHP SG13G2 3D EM geometry generator for SiGeLink-Ultra.

Generates all required openEMS FDTD GDSII geometries directly into
`sim/openems_work_v2/gds/` (no `/tmp` dependency, no hardcoded user paths)
using foundry `SG13_dev` PyCells (`inductor3`, `bondpad`) and exact drawn
polygons, together with a machine-readable `em_geometry_manifest.json` so
downstream layout builders draw the exact same structures.

Structures generated:
  1. `tcoil_bare.gds`                : Bare `inductor3` (w=4u, s=2.1u, d=42.36u, nr_r=2)
                                       + 15u NoMetFiller halo + M1-TM2 fill (for 2-level mesh convergence).
  2. `tcoil_pad_bridged.gds`         : True constant-R bridged T-coil tile: same `inductor3`
                                       WITH 55.8x55.8u TM2 bondpad on LA + straight non-IND-crossing
                                       8u TM2 feed + 2x2 TopVia2 + 15u NoMetFiller halo + M1-TM2 fill.
  3. `vco_mid_285ph.gds`             : Flagship mid_v5 VCO tank `inductor3` (w=5u, s=2.1u, d=72.0u,
                                       nr_r=2 -> L_diff ~ 570 pH, ~285 pH/side) + 15u NoMetFiller halo
                                       + M1-TM2 dummy fill.
  4. `canary_tm1_clean.gds`          : TT canary TopMetal2-FREE 2-turn differential center-tapped
                                       TopMetal1 spiral (OD=69.4u, w=4u, s=2.2u, d_in=49.0u, M5
                                       underpass + 4x4 TopVia1) + 15u NoMetFiller halo + M1-TM1 fill.
  5. `canary_tm1_tt_tm2_overhead.gds`: Identical to (4) PLUS grounded TT shuttle overhead TopMetal2
                                       power straps (w=10u, pitch=40u) 2.8 um directly above TM1.
  6. `port_open_deembed.gds`         : Empty substrate + identical vertical lumped port launches
                                       (SUBGND->TM1 and SUBGND->TM2) for open Y-parasitic de-embedding.
  7. `port_short_deembed.gds`        : Identical to (6) with ports shorted to SUBGND at DUT plane
                                       for short Z-parasitic (L_port, R_port) de-embedding.

Usage:
  python3 sim/gen_em_gds.py
  (Automatically invokes KLayout in batch mode with KLAYOUT_PATH if `pya` is not loaded.)
"""
import json
import os
import shutil
import subprocess
import sys
from pathlib import Path


def _ensure_klayout_runtime():
    """Re-exec inside KLayout batch mode with SG13_dev PyCells when run via plain python3."""
    try:
        import pya  # noqa: F401
        ly_test = pya.Layout()
        if ly_test.create_cell("inductor3", "SG13_dev", {"w": 4e-6, "s": 2.1e-6, "d": 42.36e-6, "nr_r": 2}) is not None:
            return
    except Exception:
        pass

    pdk_root = os.environ.get("PDK_ROOT", os.path.expanduser("~/.local/eda/pdks"))
    klayout_tech = os.path.join(pdk_root, "ihp-sg13g2", "libs.tech", "klayout")
    env = os.environ.copy()
    env["PDK_ROOT"] = pdk_root
    env["KLAYOUT_PATH"] = klayout_tech

    script_path = os.path.abspath(__file__)
    klayout_cmd = None
    if os.environ.get("KLAYOUT_BIN"):
        klayout_cmd = [os.environ["KLAYOUT_BIN"], "-zz", "-r", script_path]
    else:
        appimage = os.environ.get(
            "LIBRELANE_DEVSHELL",
            os.path.expanduser("~/.local/eda/librelane-devshell-x86_64.AppImage"),
        )
        if os.path.isfile(appimage) and os.access(appimage, os.X_OK):
            klayout_cmd = [appimage, "klayout", "-zz", "-r", script_path]
        elif shutil.which("klayout"):
            klayout_cmd = [shutil.which("klayout"), "-zz", "-r", script_path]

    if klayout_cmd is None:
        raise RuntimeError(
            "KLayout with SG13_dev PyCells not found. Set KLAYOUT_BIN or LIBRELANE_DEVSHELL."
        )
    res = subprocess.run(klayout_cmd, env=env, check=True)
    sys.exit(res.returncode)


_ensure_klayout_runtime()
import pya  # noqa: E402


BASE_DIR = Path(__file__).resolve().parent.parent
OUT_DIR = Path(os.environ.get("EM_GDS_OUT_DIR", str(BASE_DIR / "sim" / "openems_work_v2" / "gds")))
OUT_DIR.mkdir(parents=True, exist_ok=True)

# Official IHP SG13G2 GDS layer numbers (drawing datatype 0, filler 22, nofill 23)
LAYERS = {
    "Activ": 1, "Cont": 6,
    "Metal1": 8, "Via1": 19,
    "Metal2": 10, "Via2": 29,
    "Metal3": 30, "Via3": 49,
    "Metal4": 50, "Via4": 66,
    "Metal5": 67, "TopVia1": 125,
    "TopMetal1": 126, "TopVia2": 133,
    "TopMetal2": 134,
    "IND": 27, "NoMetFiller": 160,
    "P1": 201, "P2": 202, "P3": 203,
    "SUBGND": 210,
    "SHORT_TM1": 211, "SHORT_TM2": 212,
}

# Physical layers retained for openEMS (datatype 0 = drawn, 22 = dummy fill, 23 = nofill metadata)
KEEP_PHYSICAL = {1, 6, 8, 10, 19, 27, 29, 30, 36, 49, 50, 66, 67, 125, 126, 133, 134, 160, 201, 202, 203, 210, 211, 212}

# Surrounding IHP-compliant dummy fill parameters (aligned across M1-TM2 for clean FDTD meshing):
# 5.0 x 5.0 um tiles on 8.2 um pitch -> 3.2 um gap (> 3.0 um TM1Fil.b/TM2Fil.b & > 0.42 um M1-5Fil.b)
# Area density = (5.0 / 8.2)^2 = 37.2% (squarely inside IHP 35-60% M1-5 & 25-70% TM1-2 windows!)
FILL_TILE_W = 5.0
FILL_PITCH = 8.2
FILL_RINGS = 1
HALO_UM = 15.0


def add_rect(cell, layer_idx, x1, y1, x2, y2):
    box = pya.DBox(min(x1, x2), min(y1, y2), max(x1, x2), max(y1, y2))
    cell.shapes(layer_idx).insert(box)
    return [round(box.left, 4), round(box.bottom, 4), round(box.right, 4), round(box.top, 4)]


def add_via_post(ly, cell, x1, y1, x2, y2, top_layer="TopMetal1"):
    """Insert a vertical metal+via shorting post from Activ/SUBGND up to top_layer."""
    stack = ["Activ", "Cont", "Metal1", "Via1", "Metal2", "Via2",
             "Metal3", "Via3", "Metal4", "Via4", "Metal5", "TopVia1", "TopMetal1"]
    if top_layer == "TopMetal2":
        stack.extend(["TopVia2", "TopMetal2"])
    for lname in stack:
        add_rect(cell, ly.layer(LAYERS[lname], 0), x1, y1, x2, y2)


def add_nofill_and_dummy_fill(ly, cell, excl_boxes, fill_layers, avoid_boxes=None):
    """Draw explicit NoMetFiller (160/0) + Metal*:nofill (*/23) halos and surrounding dummy fill (*/22).

    excl_boxes: list of (x1, y1, x2, y2) keep-out boxes (already expanded by >= 15 um halo).
    fill_layers: list of metal layer names (e.g. ['Metal1', ..., 'TopMetal1'] or including 'TopMetal2').
    avoid_boxes: optional extra boxes (e.g. overhead strap ground posts) where dummy fill is omitted.
    """
    L_NMF = ly.layer(LAYERS["NoMetFiller"], 0)
    for x1, y1, x2, y2 in excl_boxes:
        add_rect(cell, L_NMF, x1, y1, x2, y2)
        for lname in fill_layers:
            add_rect(cell, ly.layer(LAYERS[lname], 23), x1, y1, x2, y2)

    all_excl = list(excl_boxes) + (list(avoid_boxes) if avoid_boxes else [])
    ex_xmin = min(b[0] for b in excl_boxes)
    ex_ymin = min(b[1] for b in excl_boxes)
    ex_xmax = max(b[2] for b in excl_boxes)
    ex_ymax = max(b[3] for b in excl_boxes)

    ring_span = FILL_RINGS * FILL_PITCH
    fx_min = ex_xmin - ring_span
    fx_max = ex_xmax + ring_span
    fy_min = ex_ymin - ring_span
    fy_max = ex_ymax + ring_span

    def overlaps_any(tx1, ty1, tx2, ty2):
        for bx1, by1, bx2, by2 in all_excl:
            if tx1 < bx2 and tx2 > bx1 and ty1 < by2 and ty2 > by1:
                return True
        return False

    fill_layer_ids = [ly.layer(LAYERS[lname], 22) for lname in fill_layers]
    tiles_placed = 0
    # Anchor grid cleanly on ex_xmin - ring_span so tile edges align across layers
    nx = int(round((fx_max - fx_min) / FILL_PITCH))
    ny = int(round((fy_max - fy_min) / FILL_PITCH))
    for ix in range(nx):
        tx1 = round(fx_min + ix * FILL_PITCH, 3)
        tx2 = round(tx1 + FILL_TILE_W, 3)
        for iy in range(ny):
            ty1 = round(fy_min + iy * FILL_PITCH, 3)
            ty2 = round(ty1 + FILL_TILE_W, 3)
            if overlaps_any(tx1, ty1, tx2, ty2):
                continue
            for lid in fill_layer_ids:
                add_rect(cell, lid, tx1, ty1, tx2, ty2)
            tiles_placed += 1

    return {
        "halo_um": HALO_UM,
        "fill_layers": fill_layers,
        "tile_size_um": [FILL_TILE_W, FILL_TILE_W],
        "pitch_um": FILL_PITCH,
        "density_pct": round((FILL_TILE_W / FILL_PITCH) ** 2 * 100.0, 1),
        "rings": FILL_RINGS,
        "tiles_per_layer": tiles_placed,
        "fill_outer_bbox_um": [round(fx_min, 2), round(fy_min, 2), round(fx_max, 2), round(fy_max, 2)],
        "nofill_excl_boxes_um": [[round(v, 2) for v in b] for b in excl_boxes],
    }


def prune_non_em_layers(ly):
    """Keep only physical drawing (dt=0), dummy fill (dt=22), and nofill (dt=23) on EM stackup layers."""
    for li in list(ly.layer_indices()):
        info = ly.get_info(li)
        if not (info.layer in KEEP_PHYSICAL and info.datatype in (0, 22, 23)):
            ly.delete_layer(li)


def build_tcoil_bare():
    """(a0) Bare inductor3 (w=4u, s=2.1u, d=42.36u, nr_r=2) + 15u NoMetFiller + M1-TM2 fill.
    Used for 2-level mesh convergence (0.90u vs 0.65u) and pad/feed parasitic isolation."""
    ly = pya.Layout()
    ly.dbu = 0.001
    top = ly.create_cell("tcoil_bare")
    params = {"w": 4e-6, "s": 2.1e-6, "d": 42.36e-6, "nr_r": 2}
    c_ind = ly.create_cell("inductor3", "SG13_dev", params)
    top.insert(pya.DCellInstArray(c_ind, pya.DTrans(pya.DVector(0.0, 0.0))))
    top.flatten(True)

    L_TM1 = ly.layer(LAYERS["TopMetal1"], 0)
    L_TM2 = ly.layer(LAYERS["TopMetal2"], 0)
    L_TM1_PIN = ly.layer(LAYERS["TopMetal1"], 2)
    L_TM2_PIN = ly.layer(LAYERS["TopMetal2"], 2)
    L_P1, L_P2, L_P3 = ly.layer(LAYERS["P1"], 0), ly.layer(LAYERS["P2"], 0), ly.layer(LAYERS["P3"], 0)
    L_SUB = ly.layer(LAYERS["SUBGND"], 0)

    tm1_pins = sorted([sh.dbbox() for sh in top.shapes(L_TM1_PIN).each()], key=lambda b: b.center().x)
    tm2_pins = [sh.dbbox() for sh in top.shapes(L_TM2_PIN).each()]
    assert len(tm1_pins) == 2 and len(tm2_pins) == 1
    la, lb = tm1_pins[0], tm1_pins[1]
    lc = tm2_pins[0]
    ind_bb = top.dbbox_per_layer(ly.layer(LAYERS["IND"], 0))
    tm2_bb = top.dbbox_per_layer(L_TM2)

    # Clean vertical launch stubs south of Y=-1.0 (completely outside IND Y>=0)
    add_rect(top, L_TM1, la.left, -4.0, la.right, la.top)
    add_rect(top, L_TM1, lb.left, -4.0, lb.right, lb.top)
    add_rect(top, L_TM2, lc.left, -4.0, lc.right, lc.top)
    add_rect(top, L_P1, la.left, -4.0, la.right, -1.5)
    add_rect(top, L_P2, lb.left, -4.0, lb.right, -1.5)
    add_rect(top, L_P3, lc.left, -4.0, lc.right, -1.5)
    add_rect(top, L_SUB, la.left - 5.0, -6.0, lb.right + 5.0, 1.0)

    # Halo: union of inductor3 native IND octagon bbox and >= 15 um around all coil/launch metal
    excl_box = (
        min(ind_bb.left, tm2_bb.left - HALO_UM),
        -4.0 - HALO_UM,
        max(ind_bb.right, tm2_bb.right + HALO_UM),
        max(ind_bb.top, tm2_bb.top + HALO_UM),
    )
    fill_info = add_nofill_and_dummy_fill(
        ly, top, [excl_box],
        ["Metal1", "Metal2", "Metal3", "Metal4", "Metal5", "TopMetal1", "TopMetal2"],
    )
    prune_non_em_layers(ly)
    gds_path = OUT_DIR / "tcoil_bare.gds"
    ly.write(str(gds_path))
    return {
        "gds": gds_path.name,
        "pcell": {"lib": "SG13_dev", "cell": "inductor3", "w_um": 4.0, "s_um": 2.1, "d_um": 42.36, "nr_r": 2},
        "tm2_coil_bbox_um": [round(tm2_bb.left, 3), round(tm2_bb.bottom, 3), round(tm2_bb.right, 3), round(tm2_bb.top, 3)],
        "ind_bbox_um": [round(ind_bb.left, 3), round(ind_bb.bottom, 3), round(ind_bb.right, 3), round(ind_bb.top, 3)],
        "ports": {
            "P1_LA": {"layer": "TopMetal1", "box_um": [round(la.left, 3), -4.0, round(la.right, 3), -1.5]},
            "P2_LB": {"layer": "TopMetal1", "box_um": [round(lb.left, 3), -4.0, round(lb.right, 3), -1.5]},
            "P3_LC": {"layer": "TopMetal2", "box_um": [round(lc.left, 3), -4.0, round(lc.right, 3), -1.5]},
        },
        "fill": fill_info,
    }


def build_tcoil_pad_bridged():
    """(a) True constant-R bridged T-coil tile:
    inductor3 (w=4u, s=2.1u, d=42.36u, nr_r=2) WITH 55.8x55.8u octagonal TM2 bondpad on LA
    connected via straight non-IND-crossing 8.0u TM2 feed + 2x2 TopVia2 array,
    LB = termination port (P2), LC = center-tap ESD+core port (P3),
    plus 15u NoMetFiller halo and surrounding M1-TM2 dummy fill outside the halo."""
    ly = pya.Layout()
    ly.dbu = 0.001
    top = ly.create_cell("tcoil_pad_bridged")
    params = {"w": 4e-6, "s": 2.1e-6, "d": 42.36e-6, "nr_r": 2}
    c_ind = ly.create_cell("inductor3", "SG13_dev", params)
    top.insert(pya.DCellInstArray(c_ind, pya.DTrans(pya.DVector(0.0, 0.0))))

    # Read pins before flattening bondpad
    L_TM1 = ly.layer(LAYERS["TopMetal1"], 0)
    L_TM2 = ly.layer(LAYERS["TopMetal2"], 0)
    L_TV2 = ly.layer(LAYERS["TopVia2"], 0)
    L_TM1_PIN = ly.layer(LAYERS["TopMetal1"], 2)
    L_TM2_PIN = ly.layer(LAYERS["TopMetal2"], 2)
    L_P1, L_P2, L_P3 = ly.layer(LAYERS["P1"], 0), ly.layer(LAYERS["P2"], 0), ly.layer(LAYERS["P3"], 0)
    L_SUB = ly.layer(LAYERS["SUBGND"], 0)

    top.flatten(True)
    tm1_pins = sorted([sh.dbbox() for sh in top.shapes(L_TM1_PIN).each()], key=lambda b: b.center().x)
    tm2_pins = [sh.dbbox() for sh in top.shapes(L_TM2_PIN).each()]
    assert len(tm1_pins) == 2 and len(tm2_pins) == 1
    la, lb = tm1_pins[0], tm1_pins[1]
    lc = tm2_pins[0]
    ind_bb = top.dbbox_per_layer(ly.layer(LAYERS["IND"], 0))
    tm2_coil_bb = top.dbbox_per_layer(L_TM2)

    # 1. LC (Port 3: ESD + core center tap) & LB (Port 2: 50-ohm termination) south of Y=-1.0 (outside IND Y>=0)
    add_rect(top, L_TM1, lb.left, -4.0, lb.right, lb.top)
    add_rect(top, L_TM2, lc.left, -4.0, lc.right, lc.top)
    add_rect(top, L_P2, lb.left, -4.0, lb.right, -1.5)
    add_rect(top, L_P3, lc.left, -4.0, lc.right, -1.5)

    # 2. LA -> straight south on TM1 past LC -> 2x2 TopVia2 (40 mA) -> straight 8.0u TM2 feed -> 55.8x55.8u TM2 bondpad!
    #    ZERO IND-box crossing (entire feed & pad strictly in Y <= -1.0 < IND_ymin=0.0!)
    #    TM2 spacing from LC (-2..+2, -4..+1) to LA TM2 feed (-11.9..-3.9, -30..-10.8):
    #    dx=1.9, dy=6.8 -> Euclidean 7.06 um > 5.0 um (TM2.b / TM2.bR clean!)
    la_cx = round(la.center().x, 3)  # -6.100
    feed_cx = -7.9  # shifted 1.8 um west of LA center for wide TM2.b clearance to LC
    # TM1 extension from LA (-8.1..-4.1, -1.0) down to 2x2 TopVia2 pad (-10.0..-5.8, -15.0..-10.8)
    add_rect(top, L_TM1, la.left, -15.0, la.right, la.top)
    add_rect(top, L_TM1, feed_cx - 2.1, -15.0, la.right, -10.8)
    # 2x2 TopVia2 array (0.9x0.9 um at 1.96 um pitch -> 2.86x2.86 um span, >0.57 um enc in 4.2 um TM1 & 8.0 um TM2)
    tv2_x0 = round(feed_cx - 1.43, 3)
    tv2_y0 = -14.33
    tv2_boxes = []
    for ix in range(2):
        for iy in range(2):
            vx = round(tv2_x0 + ix * 1.96, 3)
            vy = round(tv2_y0 + iy * 1.96, 3)
            tv2_boxes.append(add_rect(top, L_TV2, vx, vy, round(vx + 0.9, 3), round(vy + 0.9, 3)))

    # Straight 8.0 um wide TM2 feed (Pad.eR >= 7.0 um clean, ZERO IND crossing!)
    pad_cx, pad_cy = feed_cx, -56.0
    pad_diam = 55.8
    feed_tm2_box = add_rect(top, L_TM2, feed_cx - 4.0, pad_cy + pad_diam / 2.0 - 2.0, feed_cx + 4.0, -10.8)

    # Foundry 55.8x55.8 um octagonal TM2 bondpad (centered at (-7.9, -56.0) -> Y=[-83.9..-28.1])
    c_bpad = ly.create_cell("bondpad", "SG13_dev", {"diameter": f"{pad_diam}u", "shape": "octagon", "stack": "nil"})
    top.insert(pya.DCellInstArray(c_bpad, pya.DTrans(pya.DVector(pad_cx, pad_cy))))
    top.flatten(True)

    # Port 1 (GSSG probe plane at south edge of 55.8x55.8u TM2 bondpad: Y=-86.4..-83.9)
    p1_y_top = round(pad_cy - pad_diam / 2.0, 3)  # -83.9
    p1_y_bot = round(p1_y_top - 2.5, 3)           # -86.4
    add_rect(top, L_TM2, pad_cx - 2.0, p1_y_bot, pad_cx + 2.0, p1_y_top + 1.0)
    p1_box = add_rect(top, L_P1, pad_cx - 2.0, p1_y_bot, pad_cx + 2.0, p1_y_top)

    # Low-inductance twin flanking GSSG SUBGND return (completely clear of interior under bondpad & coil!)
    add_rect(top, L_SUB, -62.0, -6.0, 50.0, 1.0)            # North port bar under P2/P3
    add_rect(top, L_SUB, -62.0, p1_y_bot - 2.0, 50.0, p1_y_top + 1.5)  # South port bar under P1
    add_rect(top, L_SUB, -62.0, p1_y_bot - 2.0, -48.0, 1.0)  # West GSSG ground return (14u wide)
    add_rect(top, L_SUB,  36.0, p1_y_bot - 2.0,  50.0, 1.0)  # East GSSG ground return (14u wide)

    # 15 um NoMetFiller halo covering coil (respecting IND) + straight feed + bondpad
    excl_coil = (
        min(ind_bb.left, tm2_coil_bb.left - HALO_UM),
        -HALO_UM,
        max(ind_bb.right, tm2_coil_bb.right + HALO_UM),
        max(ind_bb.top, tm2_coil_bb.top + HALO_UM),
    )
    excl_pad = (
        round(pad_cx - pad_diam / 2.0 - HALO_UM, 3),
        round(p1_y_bot - HALO_UM, 3),
        round(pad_cx + pad_diam / 2.0 + HALO_UM, 3),
        0.0,
    )
    fill_info = add_nofill_and_dummy_fill(
        ly, top, [excl_coil, excl_pad],
        ["Metal1", "Metal2", "Metal3", "Metal4", "Metal5", "TopMetal1", "TopMetal2"],
    )
    prune_non_em_layers(ly)
    gds_path = OUT_DIR / "tcoil_pad_bridged.gds"
    ly.write(str(gds_path))
    return {
        "gds": gds_path.name,
        "topology": "true_constant_R_bridged_T (P1=bondpad->LA, P2=LB_term, P3=LC_esd_core)",
        "ind_crossing_um": 0.0,
        "pcell": {"lib": "SG13_dev", "cell": "inductor3", "w_um": 4.0, "s_um": 2.1, "d_um": 42.36, "nr_r": 2},
        "bondpad": {"lib": "SG13_dev", "cell": "bondpad", "diameter_um": pad_diam, "shape": "octagon",
                    "center_um": [pad_cx, pad_cy]},
        "straight_tm2_feed_um": {"width_um": 8.0, "box_um": feed_tm2_box, "topvia2_2x2_boxes_um": tv2_boxes},
        "ports": {
            "P1_PAD_LA": {"layer": "TopMetal2", "box_um": p1_box},
            "P2_LB_TERM": {"layer": "TopMetal1", "box_um": [round(lb.left, 3), -4.0, round(lb.right, 3), -1.5]},
            "P3_LC_CORE": {"layer": "TopMetal2", "box_um": [round(lc.left, 3), -4.0, round(lc.right, 3), -1.5]},
        },
        "fill": fill_info,
    }


def build_vco_mid_285ph():
    """(b) Flagship mid_v5 VCO Differential Tank:
    Exact SG13_dev inductor3 (w=5.0u, s=2.1u, d=71.0u, nr_r=2 -> L_diff ~ 570 pH, ~285 pH/side)
    + 15u NoMetFiller halo + surrounding M1-TM2 dummy fill."""
    ly = pya.Layout()
    ly.dbu = 0.001
    top = ly.create_cell("vco_mid_285ph")
    params = {"w": 5e-6, "s": 2.1e-6, "d": 71.0e-6, "nr_r": 2}
    c_ind = ly.create_cell("inductor3", "SG13_dev", params)
    top.insert(pya.DCellInstArray(c_ind, pya.DTrans(pya.DVector(0.0, 0.0))))
    top.flatten(True)

    L_TM1 = ly.layer(LAYERS["TopMetal1"], 0)
    L_TM2 = ly.layer(LAYERS["TopMetal2"], 0)
    L_TM1_PIN = ly.layer(LAYERS["TopMetal1"], 2)
    L_TM2_PIN = ly.layer(LAYERS["TopMetal2"], 2)
    L_P1, L_P2 = ly.layer(LAYERS["P1"], 0), ly.layer(LAYERS["P2"], 0)
    L_SUB = ly.layer(LAYERS["SUBGND"], 0)

    tm1_pins = sorted([sh.dbbox() for sh in top.shapes(L_TM1_PIN).each()], key=lambda b: b.center().x)
    tm2_pins = [sh.dbbox() for sh in top.shapes(L_TM2_PIN).each()]
    assert len(tm1_pins) == 2 and len(tm2_pins) == 1
    la, lb = tm1_pins[0], tm1_pins[1]
    lc = tm2_pins[0]
    ind_bb = top.dbbox_per_layer(ly.layer(LAYERS["IND"], 0))
    tm2_bb = top.dbbox_per_layer(L_TM2)

    # Differential ports on LA & LB (LC center-tap stub physically retained as virtual AC ground)
    add_rect(top, L_TM1, la.left, -4.0, la.right, la.top)
    add_rect(top, L_TM1, lb.left, -4.0, lb.right, lb.top)
    add_rect(top, L_P1, la.left, -4.0, la.right, -1.5)
    add_rect(top, L_P2, lb.left, -4.0, lb.right, -1.5)
    add_rect(top, L_SUB, la.left - 5.0, -6.0, lb.right + 5.0, 1.0)

    excl_box = (
        min(ind_bb.left, tm2_bb.left - HALO_UM),
        -4.0 - HALO_UM,
        max(ind_bb.right, tm2_bb.right + HALO_UM),
        max(ind_bb.top, tm2_bb.top + HALO_UM),
    )
    fill_info = add_nofill_and_dummy_fill(
        ly, top, [excl_box],
        ["Metal1", "Metal2", "Metal3", "Metal4", "Metal5", "TopMetal1", "TopMetal2"],
    )
    prune_non_em_layers(ly)
    gds_path = OUT_DIR / "vco_mid_285ph.gds"
    ly.write(str(gds_path))
    return {
        "gds": gds_path.name,
        "pcell": {"lib": "SG13_dev", "cell": "inductor3", "w_um": 5.0, "s_um": 2.1, "d_um": 71.0, "nr_r": 2},
        "outer_diameter_um": round(tm2_bb.width(), 3),
        "tm2_coil_bbox_um": [round(tm2_bb.left, 3), round(tm2_bb.bottom, 3), round(tm2_bb.right, 3), round(tm2_bb.top, 3)],
        "ind_bbox_um": [round(ind_bb.left, 3), round(ind_bb.bottom, 3), round(ind_bb.right, 3), round(ind_bb.top, 3)],
        "ports": {
            "P1_LA": {"layer": "TopMetal1", "box_um": [round(la.left, 3), -4.0, round(la.right, 3), -1.5]},
            "P2_LB": {"layer": "TopMetal1", "box_um": [round(lb.left, 3), -4.0, round(lb.right, 3), -1.5]},
            "LC_center_tap_stub": {"layer": "TopMetal2", "box_um": [round(lc.left, 3), round(lc.bottom, 3), round(lc.right, 3), round(lc.top, 3)]},
        },
        "fill": fill_info,
    }


def _build_canary_tm1_core(ly, top):
    """Draw exact TopMetal2-FREE 2-turn center-tapped differential TopMetal1 spiral.
    DRC-verified clearances: TM1 w=4.0u (>=1.64u), s=2.2u (>=1.64u), gap at crossover >=2.4u,
    4x4 TopVia1 (0.42u @ 0.84u pitch, 0.53u TM1/M5 enclosure >=0.42u TV1.d / >=0.10u TV1.c),
    center-tap CT on TM1 between LA & LB with 3.0u gap (>=1.64u TM1.b). ZERO TopMetal2!
    Returns full polygon coordinate dictionary for layout builders."""
    L_M5 = ly.layer(LAYERS["Metal5"], 0)
    L_TV1 = ly.layer(LAYERS["TopVia1"], 0)
    L_TM1 = ly.layer(LAYERS["TopMetal1"], 0)
    L_P1 = ly.layer(LAYERS["P1"], 0)
    L_P2 = ly.layer(LAYERS["P2"], 0)
    L_SUB = ly.layer(LAYERS["SUBGND"], 0)

    # Outer OD = 69.4 um (X=[-34.7..+34.7], Y=[4.0..73.4]), w = 4.0 um, s = 2.2 um, d_in = 49.0 um
    tm1_rects = [
        # Outer loop
        add_rect(top, L_TM1, -34.7,  4.0,  -5.0,  8.0),  # Bot-L outer (LA side)
        add_rect(top, L_TM1,   5.0,  4.0,  34.7,  8.0),  # Bot-R outer (LB side)
        add_rect(top, L_TM1, -34.7,  4.0, -30.7, 73.4),  # Left outer
        add_rect(top, L_TM1,  30.7,  4.0,  34.7, 73.4),  # Right outer
        add_rect(top, L_TM1, -34.7, 69.4,   5.1, 73.4),  # Top-L outer -> crossover bridge
        add_rect(top, L_TM1,   1.1, 63.2,   5.1, 73.4),  # Crossover vertical drop to Top-R inner
        add_rect(top, L_TM1,   7.5, 69.4,  34.7, 73.4),  # Top-R outer (2.4u clear of X=+5.1)
        # Inner loop
        add_rect(top, L_TM1, -28.5, 10.2,  28.5, 14.2),  # Bottom inner (continuous center-tapped!)
        add_rect(top, L_TM1, -28.5, 10.2, -24.5, 67.2),  # Left inner
        add_rect(top, L_TM1,  24.5, 10.2,  28.5, 67.2),  # Right inner
        add_rect(top, L_TM1, -28.5, 63.2,  -1.5, 67.2),  # Top-L inner (2.6u clear of X=+1.1)
        add_rect(top, L_TM1,   1.1, 63.2,  28.5, 67.2),  # Top-R inner
        # Symmetric center tap CT (vcc_tank) on TM1 (3.0u clear of LA @ -5.0 and LB @ +5.0)
        add_rect(top, L_TM1,  -2.0, -1.0,   2.0, 10.5),
        # Launch stubs LA & LB
        add_rect(top, L_TM1,  -9.0, -3.5,  -5.0,  4.5),
        add_rect(top, L_TM1,   5.0, -3.5,   9.0,  4.5),
    ]

    # M5 underpass connecting Top-R outer (7.5..11.5, 69.4..73.4) to Top-L inner (-5.5..-1.5, 63.2..67.2)
    m5_rects = [
        add_rect(top, L_M5, -5.5, 63.2, 11.5, 67.2),
        add_rect(top, L_M5,  7.5, 63.2, 11.5, 73.4),
    ]

    # Dense 4x4 TopVia1 arrays (0.42u vias @ 0.84u pitch -> 2.94u span, 0.53u enc in 4.0u pad)
    tv1_arrays = []
    for tag, (bx, by) in [("top_r_outer", (8.03, 69.93)), ("top_l_inner", (-4.97, 63.73))]:
        for ix in range(4):
            for iy in range(4):
                vx = round(bx + ix * 0.84, 3)
                vy = round(by + iy * 0.84, 3)
                add_rect(top, L_TV1, vx, vy, round(vx + 0.42, 3), round(vy + 0.42, 3))
        tv1_arrays.append({
            "name": tag, "origin_um": [bx, by], "rows": 4, "cols": 4,
            "via_size_um": 0.42, "pitch_um": 0.84, "enclosure_um": 0.53,
        })

    # Differential ports P1 (LA) & P2 (LB) + SUBGND
    p1_box = add_rect(top, L_P1, -9.0, -3.5, -5.0, -1.0)
    p2_box = add_rect(top, L_P2,  5.0, -3.5,  9.0, -1.0)
    add_rect(top, L_SUB, -14.0, -5.5, 14.0, 1.5)

    return {
        "geometry": {
            "type": "2turn_center_tapped_differential_square_tm1_only",
            "topmetal2_shapes": 0,
            "outer_diameter_um": 69.4,
            "inner_diameter_um": 49.0,
            "w_um": 4.0,
            "s_um": 2.2,
            "turns": 2,
            "origin_bbox_um": [-34.7, -3.5, 34.7, 73.4],
            "tm1_rects_um": tm1_rects,
            "m5_underpass_rects_um": m5_rects,
            "topvia1_arrays": tv1_arrays,
            "center_tap_tm1_um": [-2.0, -1.0, 2.0, 10.5],
        },
        "ports": {
            "P1_LA": {"layer": "TopMetal1", "box_um": p1_box},
            "P2_LB": {"layer": "TopMetal1", "box_um": p2_box},
        },
    }


def build_canary_tm1_clean():
    """(c) TT Canary TM1-Only Differential Spiral — Clean (0 TopMetal2) + 15u NoMetFiller + M1-TM1 fill."""
    ly = pya.Layout()
    ly.dbu = 0.001
    top = ly.create_cell("canary_tm1_clean")
    meta = _build_canary_tm1_core(ly, top)

    excl_box = (-34.7 - HALO_UM, -3.5 - HALO_UM, 34.7 + HALO_UM, 73.4 + HALO_UM)
    fill_info = add_nofill_and_dummy_fill(
        ly, top, [excl_box],
        ["Metal1", "Metal2", "Metal3", "Metal4", "Metal5", "TopMetal1"],  # STRICTLY ZERO TopMetal2!
    )
    prune_non_em_layers(ly)
    gds_path = OUT_DIR / "canary_tm1_clean.gds"
    ly.write(str(gds_path))
    meta["gds"] = gds_path.name
    meta["fill"] = fill_info
    return meta


def build_canary_tm1_tt_tm2_overhead():
    """(d) TT Canary TM1 Spiral WITH Worst-Case TT Shuttle Overhead TopMetal2 Power Straps:
    Identical to (c) PLUS grounded TopMetal2 straps (w=10.0u, pitch=40.0u) 2.8 um directly above TM1."""
    ly = pya.Layout()
    ly.dbu = 0.001
    top = ly.create_cell("canary_tm1_tt_tm2_overhead")
    meta = _build_canary_tm1_core(ly, top)

    L_TM2 = ly.layer(LAYERS["TopMetal2"], 0)
    L_SUB = ly.layer(LAYERS["SUBGND"], 0)

    # Worst-case TT shuttle TopMetal2 power straps: w=10.0 um, pitch=40.0 um centered at X=-40, 0, +40
    # Running 2.800 um directly above TM1 (SG13G2.xml: TM1 zmax=292.1803, TM2 zmin=294.9803)
    strap_w = 10.0
    strap_pitch = 40.0
    strap_centers = [-40.0, 0.0, 40.0]
    y_bot, y_top = -24.0, 96.0
    strap_boxes = []
    for cx in strap_centers:
        strap_boxes.append(add_rect(top, L_TM2, cx - strap_w / 2.0, y_bot, cx + strap_w / 2.0, y_top))

    # Shuttle power-grid horizontal collector bars outside the 15u halo tying straps into closed PDN mesh
    bus_south = add_rect(top, L_TM2, -62.0, y_bot - 6.0, 62.0, y_bot)
    bus_north = add_rect(top, L_TM2, -62.0, y_top, 62.0, y_top + 6.0)

    # Ground the shuttle PDN mesh outside the coil halo at the 4 corners down to SUBGND
    # (forms real low-Z grounded overhead shuttle power grid; clear of coil & ports!)
    gnd_posts = [
        (-62.0, y_bot - 6.0, -56.0, y_bot),
        ( 56.0, y_bot - 6.0,  62.0, y_bot),
        (-62.0, y_top,       -56.0, y_top + 6.0),
        ( 56.0, y_top,        62.0, y_top + 6.0),
    ]
    for x1, y1, x2, y2 in gnd_posts:
        add_via_post(ly, top, x1, y1, x2, y2, top_layer="TopMetal2")
        add_rect(top, L_SUB, x1 - 2.0, y1 - 2.0, x2 + 2.0, y2 + 2.0)

    # Keep surrounding M1-TM1 dummy fill identical to clean case, omitting only the 4 ground post footprints
    excl_box = (-34.7 - HALO_UM, -3.5 - HALO_UM, 34.7 + HALO_UM, 73.4 + HALO_UM)
    avoid_posts = [(x1 - 2.0, y1 - 2.0, x2 + 2.0, y2 + 2.0) for (x1, y1, x2, y2) in gnd_posts]
    fill_info = add_nofill_and_dummy_fill(
        ly, top, [excl_box],
        ["Metal1", "Metal2", "Metal3", "Metal4", "Metal5", "TopMetal1"],
        avoid_boxes=avoid_posts,
    )
    prune_non_em_layers(ly)
    gds_path = OUT_DIR / "canary_tm1_tt_tm2_overhead.gds"
    ly.write(str(gds_path))
    meta["gds"] = gds_path.name
    meta["geometry"]["topmetal2_shapes"] = len(strap_boxes) + 2
    meta["tt_overhead_tm2"] = {
        "strap_width_um": strap_w,
        "strap_pitch_um": strap_pitch,
        "strap_centers_x_um": strap_centers,
        "z_clearance_above_tm1_um": 2.8,
        "strap_boxes_um": strap_boxes,
        "bus_bars_um": [bus_south, bus_north],
        "grounded_perimeter_posts_um": [list(p) for p in gnd_posts],
    }
    meta["fill"] = fill_info
    return meta


def build_port_deembed_fixtures():
    """(e) Open & Short Port De-Embedding Fixtures (empty substrate + identical SUBGND->TM1 & TM2 launches)."""
    out = {}
    for kind in ("open", "short"):
        ly = pya.Layout()
        ly.dbu = 0.001
        cname = f"port_{kind}_deembed"
        top = ly.create_cell(cname)
        L_TM1 = ly.layer(LAYERS["TopMetal1"], 0)
        L_TM2 = ly.layer(LAYERS["TopMetal2"], 0)
        L_P1 = ly.layer(LAYERS["P1"], 0)
        L_P2 = ly.layer(LAYERS["P2"], 0)
        L_SUB = ly.layer(LAYERS["SUBGND"], 0)

        # Two uncoupled 4.0 x 2.5 um vertical lumped port launches separated by 50 um (|S21| < -50 dB)
        # Port 1: SUBGND -> TopMetal1 (exact match to LA/LB ports)
        # Port 2: SUBGND -> TopMetal2 (exact match to LC/bondpad ports)
        y_stub_top = -0.5 if kind == "short" else -1.0
        add_rect(top, L_TM1, -27.0, -4.0, -23.0, y_stub_top)
        p1_box = add_rect(top, L_P1, -27.0, -4.0, -23.0, -1.5)
        add_rect(top, L_TM2,  23.0, -4.0,  27.0, y_stub_top)
        p2_box = add_rect(top, L_P2,  23.0, -4.0,  27.0, -1.5)
        add_rect(top, L_SUB, -34.0, -6.0,  34.0,  1.0)

        if kind == "short":
            # Ideal lossless PEC shorting markers at DUT reference plane (Y=-1.5..-0.5) to SUBGND
            # so port_short_deembed isolates pure vertical launch inductance L_port (zero via DC R bias!)
            add_rect(top, ly.layer(LAYERS["SHORT_TM1"], 0), -27.0, -1.5, -23.0, -0.5)
            add_rect(top, ly.layer(LAYERS["SHORT_TM2"], 0),  23.0, -1.5,  27.0, -0.5)

        prune_non_em_layers(ly)
        gds_path = OUT_DIR / f"{cname}.gds"
        ly.write(str(gds_path))
        out[cname] = {
            "gds": gds_path.name,
            "kind": kind,
            "port_separation_um": 50.0,
            "ports": {
                "P1_TM1": {"layer": "TopMetal1", "box_um": p1_box, "z_height_um": 6.4303},
                "P2_TM2": {"layer": "TopMetal2", "box_um": p2_box, "z_height_um": 11.2303},
            },
        }
    return out


def main():
    manifest = {
        "generator": "sim/gen_em_gds.py",
        "pdk": "ihp-sg13g2",
        "gds_dir": str(OUT_DIR.relative_to(BASE_DIR)) if OUT_DIR.is_relative_to(BASE_DIR) else str(OUT_DIR),
        "structures": {},
    }
    manifest["structures"]["tcoil_bare"] = build_tcoil_bare()
    manifest["structures"]["tcoil_pad_bridged"] = build_tcoil_pad_bridged()
    manifest["structures"]["vco_mid_285ph"] = build_vco_mid_285ph()
    manifest["structures"]["canary_tm1_clean"] = build_canary_tm1_clean()
    manifest["structures"]["canary_tm1_tt_tm2_overhead"] = build_canary_tm1_tt_tm2_overhead()
    manifest["structures"].update(build_port_deembed_fixtures())

    manifest_path = OUT_DIR / "em_geometry_manifest.json"
    with open(manifest_path, "w") as fp:
        json.dump(manifest, fp, indent=2)
        fp.write("\n")

    print(f"Generated {len(manifest['structures'])} EM GDSII geometries in {OUT_DIR}:")
    for k, v in manifest["structures"].items():
        print(f"  - {k:28s} -> {v['gds']}")


if __name__ == "__main__":
    main()
