#!/usr/bin/env python3
"""
Portable IHP SG13G2 PyCell & Physical Layout Utilities for SiGeLink-Ultra.
All geometry snapped to 5 nm manufacturing grid; zero hardcoded workspace paths.
"""
import math
import pya

GRID = 0.005  # 5 nm IHP SG13G2 manufacturing grid


def g5(v):
    """Snap micron value to 5 nm grid."""
    return round(round(v / GRID) * GRID, 4)


def make_layers(ly):
    """Return canonical IHP SG13G2 layer index dictionary."""
    return {
        "ACTIV": ly.layer(1, 0),
        "POLY":  ly.layer(5, 0),
        "CONT":  ly.layer(6, 0),
        "M1":    ly.layer(8, 0),   "M1_P":  ly.layer(8, 2),   "M1_T":  ly.layer(8, 25),
        "PASS":  ly.layer(9, 0),   "PASS_SB": ly.layer(9, 36),
        "M2":    ly.layer(10, 0),  "M2_P":  ly.layer(10, 2),  "M2_T":  ly.layer(10, 25),
        "PSD":   ly.layer(14, 0),
        "V1":    ly.layer(19, 0),
        "V2":    ly.layer(29, 0),
        "M3":    ly.layer(30, 0),  "M3_P":  ly.layer(30, 2),  "M3_T":  ly.layer(30, 25),
        "NWELL": ly.layer(31, 0),
        "NBULAY": ly.layer(32, 0),
        "MIM":   ly.layer(36, 0),
        "DFPAD": ly.layer(41, 0),  "DFPAD_SB": ly.layer(41, 36),
        "V3":    ly.layer(49, 0),
        "M4":    ly.layer(50, 0),  "M4_P":  ly.layer(50, 2),  "M4_T":  ly.layer(50, 25),
        "V4":    ly.layer(66, 0),
        "M5":    ly.layer(67, 0),  "M5_P":  ly.layer(67, 2),  "M5_T":  ly.layer(67, 25),
        "TV1":   ly.layer(125, 0),
        "TM1":   ly.layer(126, 0), "TM1_P": ly.layer(126, 2), "TM1_T": ly.layer(126, 25),
        "TV2":   ly.layer(133, 0),
        "TM2":   ly.layer(134, 0), "TM2_P": ly.layer(134, 2), "TM2_T": ly.layer(134, 25),
        "NOMETFILL": ly.layer(160, 0),
        "NF_M":  [ly.layer(126, 23), ly.layer(134, 23)],
        "NF_ALL": [ly.layer(l, 23) for l in (8, 10, 30, 50, 67, 126, 134)],
    }


def rect(cell, layer, x1, y1, x2, y2):
    x1, y1, x2, y2 = g5(min(x1, x2)), g5(min(y1, y2)), g5(max(x1, x2)), g5(max(y1, y2))
    cell.shapes(layer).insert(pya.DBox(x1, y1, x2, y2))


def sym_rect(cell, layer, x1, y1, x2, y2):
    """Insert exact MY-mirrored rectangle pair around X=0 -> 0.000 um P/N skew."""
    rect(cell, layer, x1, y1, x2, y2)
    rect(cell, layer, -x2, y1, -x1, y2)


def pin_lbl(cell, ml, pl, tl, name, x1, y1, x2, y2):
    x1, y1, x2, y2 = g5(min(x1, x2)), g5(min(y1, y2)), g5(max(x1, x2)), g5(max(y1, y2))
    b = pya.DBox(x1, y1, x2, y2)
    cell.shapes(ml).insert(b)
    cell.shapes(pl).insert(b)
    cell.shapes(tl).insert(pya.DText(name, pya.DTrans(pya.DVector(g5(0.5 * (x1 + x2)), g5(0.5 * (y1 + y2))))))


def metal_pin(cell, L, mname, name, x1, y1, x2, y2):
    """Create a labeled pin on M1/M2/M3/M4/M5/TM1/TM2."""
    pin_lbl(cell, L[mname], L[f"{mname}_P"], L[f"{mname}_T"], name, x1, y1, x2, y2)


def add_via(ly, cell, b_l, t_l, cx, cy, vn_c=2, vn_r=2, vt1_c=2, vt1_r=2, vt2_c=2, vt2_r=2):
    vc = ly.create_cell("via_stack", "SG13_dev", {
        "b_layer": b_l, "t_layer": t_l,
        "vn_columns": int(vn_c), "vn_rows": int(vn_r),
        "vt1_columns": int(vt1_c), "vt1_rows": int(vt1_r),
        "vt2_columns": int(vt2_c), "vt2_rows": int(vt2_r),
    })
    cell.insert(pya.DCellInstArray(vc, pya.DTrans(pya.DVector(g5(cx), g5(cy)))))
    return vc


def sym_via(ly, cell, b_l, t_l, x_left, cy, vn_c=8, vn_r=8, vt1_c=4, vt1_r=4, vt2_c=2, vt2_r=2):
    add_via(ly, cell, b_l, t_l, x_left, cy, vn_c, vn_r, vt1_c, vt1_r, vt2_c, vt2_r)
    add_via(ly, cell, b_l, t_l, -x_left, cy, vn_c, vn_r, vt1_c, vt1_r, vt2_c, vt2_r)


def draw_via_array(cell, L, layer_bot, layer_via, layer_top, cx, cy, nx=2, ny=2):
    """Direct DRC-clean via array for M1..M5 (avoids excessive unique via_stack cells in large arrays)."""
    cx, cy = g5(cx), g5(cy)
    vsize = 0.19
    vspace = 0.29 if (nx >= 3 or ny >= 3) else 0.22
    pitch = vsize + vspace
    tot_w = nx * vsize + (nx - 1) * vspace
    tot_h = ny * vsize + (ny - 1) * vspace
    x0 = g5(cx - tot_w / 2.0)
    y0 = g5(cy - tot_h / 2.0)
    for ix in range(nx):
        for iy in range(ny):
            vx = g5(x0 + ix * pitch)
            vy = g5(y0 + iy * pitch)
            rect(cell, L[layer_via], vx, vy, vx + vsize, vy + vsize)
    enc = 0.08
    mx1, my1, mx2, my2 = g5(x0 - enc), g5(y0 - enc), g5(x0 + tot_w + enc), g5(y0 + tot_h + enc)
    # Guarantee minimum area (0.144 um^2 for M2-M5 -> min 0.40x0.40)
    if (mx2 - mx1) < 0.40:
        d = (0.40 - (mx2 - mx1)) / 2.0
        mx1, mx2 = g5(mx1 - d), g5(mx2 + d)
    if (my2 - my1) < 0.40:
        d = (0.40 - (my2 - my1)) / 2.0
        my1, my2 = g5(my1 - d), g5(my2 + d)
    rect(cell, L[layer_bot], mx1, my1, mx2, my2)
    rect(cell, L[layer_top], mx1, my1, mx2, my2)
    return (mx1, my1, mx2, my2)


def draw_topvia1(cell, L, cx, cy, nx=2, ny=2):
    """Direct DRC-clean M5->TopVia1->TM1 array."""
    cx, cy = g5(cx), g5(cy)
    vsize = 0.42
    vspace = 0.42
    pitch = vsize + vspace
    tot_w = nx * vsize + (nx - 1) * vspace
    tot_h = ny * vsize + (ny - 1) * vspace
    x0 = g5(cx - tot_w / 2.0)
    y0 = g5(cy - tot_h / 2.0)
    for ix in range(nx):
        for iy in range(ny):
            vx = g5(x0 + ix * pitch)
            vy = g5(y0 + iy * pitch)
            rect(cell, L["TV1"], vx, vy, vx + vsize, vy + vsize)
    # M5 enc >= 0.10, TM1 enc >= 0.42 and TM1 min width >= 1.64
    m5_enc = 0.20
    tm1_enc = 0.45
    rect(cell, L["M5"], x0 - m5_enc, y0 - m5_enc, x0 + tot_w + m5_enc, y0 + tot_h + m5_enc)
    tx1, ty1, tx2, ty2 = g5(x0 - tm1_enc), g5(y0 - tm1_enc), g5(x0 + tot_w + tm1_enc), g5(y0 + tot_h + tm1_enc)
    if (tx2 - tx1) < 1.64:
        d = (1.64 - (tx2 - tx1)) / 2.0
        tx1, tx2 = g5(tx1 - d), g5(tx2 + d)
    if (ty2 - ty1) < 1.64:
        d = (1.64 - (ty2 - ty1)) / 2.0
        ty1, ty2 = g5(ty1 - d), g5(ty2 + d)
    rect(cell, L["TM1"], tx1, ty1, tx2, ty2)
    return (tx1, ty1, tx2, ty2)


def draw_topvia2(cell, L, cx, cy, nx=2, ny=2):
    """Direct DRC-clean TM1->TopVia2->TM2 array."""
    cx, cy = g5(cx), g5(cy)
    vsize = 0.90
    vspace = 1.06
    pitch = vsize + vspace
    tot_w = nx * vsize + (nx - 1) * vspace
    tot_h = ny * vsize + (ny - 1) * vspace
    x0 = g5(cx - tot_w / 2.0)
    y0 = g5(cy - tot_h / 2.0)
    for ix in range(nx):
        for iy in range(ny):
            vx = g5(x0 + ix * pitch)
            vy = g5(y0 + iy * pitch)
            rect(cell, L["TV2"], vx, vy, vx + vsize, vy + vsize)
    enc = 0.55
    rect(cell, L["TM1"], x0 - enc, y0 - enc, x0 + tot_w + enc, y0 + tot_h + enc)
    rect(cell, L["TM2"], x0 - enc, y0 - enc, x0 + tot_w + enc, y0 + tot_h + enc)


def stack_m1_to_m5(cell, L, cx, cy, nx=2, ny=2):
    """Compact DRC-clean M1->M2->M3->M4->M5 via stack."""
    draw_via_array(cell, L, "M1", "V1", "M2", cx, cy, nx, ny)
    draw_via_array(cell, L, "M2", "V2", "M3", cx, cy, nx, ny)
    draw_via_array(cell, L, "M3", "V3", "M4", cx, cy, nx, ny)
    draw_via_array(cell, L, "M4", "V4", "M5", cx, cy, nx, ny)


def stack_m1_to_tm1(cell, L, cx, cy, nx=3, ny=3, tv1_n=2):
    stack_m1_to_m5(cell, L, cx, cy, nx, ny)
    return draw_topvia1(cell, L, cx, cy, tv1_n, tv1_n)


def stack_m1_to_tm2(cell, L, cx, cy, nx=4, ny=4, tv1_n=2, tv2_n=2):
    stack_m1_to_tm1(cell, L, cx, cy, nx, ny, tv1_n)
    draw_topvia2(cell, L, cx, cy, tv2_n, tv2_n)


def _unique_sorted_boxes(cell, layer):
    """Return deduplicated list of (x1, y1, x2, y2) sorted by x1."""
    seen = set()
    out = []
    for s in cell.shapes(layer).each():
        b = s.dbbox()
        t = (round(b.left, 4), round(b.bottom, 4), round(b.right, 4), round(b.top, 4))
        if t not in seen:
            seen.add(t)
            out.append(t)
    out.sort(key=lambda r: (r[0], r[1]))
    return out


def place_mos(ly, cell, L, pcell_name, w_um, l_um, ng, x, y,
              sd_tied=False, bus_w=0.45, gate_side="left", mirror_x=False):
    """
    Instantiate SG13_dev nmos / pmos / nmosHV at (x, y) and draw DRC-clean
    Gate poly strap + contact, Source M1 bus (bottom), and Drain M1 bus (top).

    Parameters:
      pcell_name: "nmos", "pmos", or "nmosHV"
      w_um: total width in microns (e.g., 16.0)
      l_um: gate length in microns (e.g., 0.26)
      ng: number of gate fingers (auto-clamped so w_um/ng >= 0.15 um for SG13G2 DRC!)
      sd_tied: if True (e.g. HV-NMOS varactor), ties ALL S/D fingers to one common M1 bus (both top & bottom)
    Returns dict with exact coordinates:
      {
        "D": (x1, y1, x2, y2), "S": (x1, y1, x2, y2), "G": (x1, y1, x2, y2),
        "bbox": (x1, y1, x2, y2), "nwell": (x1, y1, x2, y2) or None,
        "w_eff": float, "l_eff": float, "ng": int
      }
    """
    ng = int(ng)
    min_wf = 0.30 if "HV" in pcell_name else 0.16
    while ng > 1 and (w_um / ng) < min_wf:
        ng -= 1
    # Snap per-finger width to 5 nm so total W matches LVS cleanly!
    wf = g5(w_um / ng)
    w_eff = round(wf * ng, 4)

    c_mos = ly.create_cell(pcell_name, "SG13_dev", {
        "w": w_eff * 1e-6, "l": l_um * 1e-6, "ng": ng
    })
    x, y = g5(x), g5(y)
    tr = pya.DTrans(pya.DTrans.M90, x, y) if mirror_x else pya.DTrans(pya.DVector(x, y))
    cell.insert(pya.DCellInstArray(c_mos, tr))

    m1_boxes = _unique_sorted_boxes(c_mos, L["M1"])
    poly_boxes = _unique_sorted_boxes(c_mos, L["POLY"])
    act_boxes = _unique_sorted_boxes(c_mos, L["ACTIV"])

    def xf(lx, ly_v):
        return (g5(x - lx) if mirror_x else g5(x + lx)), g5(y + ly_v)

    def xfb(bx):
        x1, y1 = xf(bx[0], bx[1])
        x2, y2 = xf(bx[2], bx[3])
        return (min(x1, x2), min(y1, y2), max(x1, x2), max(y1, y2))

    m1_g = sorted([xfb(b) for b in m1_boxes], key=lambda r: r[0])
    poly_g = sorted([xfb(b) for b in poly_boxes], key=lambda r: r[0])
    act_g = [xfb(b) for b in act_boxes]

    act_ymin = min(b[1] for b in act_g)
    act_ymax = max(b[3] for b in act_g)
    poly_ymin = min(b[1] for b in poly_g)
    poly_ymax = max(b[3] for b in poly_g)
    poly_xmin = min(b[0] for b in poly_g)
    poly_xmax = max(b[2] for b in poly_g)
    m1_xmin = min(b[0] for b in m1_g)
    m1_xmax = max(b[2] for b in m1_g)

    # Gate poly horizontal strap at bottom (overlaps poly overhang, >=0.16um below Activ -> 0 Gat.d!)
    # Check GatPoly bottom overhang: typically act_ymin - 0.18 (or -0.13 for tiny W).
    gp_top = g5(min(poly_ymin + 0.04, act_ymin - 0.14))
    gp_bot = g5(gp_top - 0.36)
    # Gate contact pad placed cleanly to left or right of M1 fingers (>=0.75 um clear of Activ!)
    if gate_side == "left":
        gcx = g5(min(m1_xmin, poly_xmin) - 0.72)
        rect(cell, L["POLY"], gcx - 0.20, gp_bot, poly_xmax, gp_top)
    else:
        gcx = g5(max(m1_xmax, poly_xmax) + 0.72)
        rect(cell, L["POLY"], poly_xmin, gp_bot, gcx + 0.20, gp_top)
    # Connect every gate finger cleanly down into gp_bot..gp_top
    for pb in poly_g:
        rect(cell, L["POLY"], pb[0], gp_bot, pb[2], pb[1] + 0.05)

    gcy = g5(0.5 * (gp_bot + gp_top))
    rect(cell, L["CONT"], gcx - 0.08, gcy - 0.08, gcx + 0.08, gcy + 0.08)
    g_box = (g5(gcx - 0.20), g5(gcy - 0.20), g5(gcx + 0.20), g5(gcy + 0.20))
    rect(cell, L["M1"], *g_box)

    # Source bus (bottom, well below gate M1 pad by >= 0.30 um) & Drain bus (top, well above Activ)
    s_top = g5(g_box[1] - 0.30)
    s_bot = g5(s_top - bus_w)
    d_bot = g5(max(act_ymax, poly_ymax) + 0.35)
    d_top = g5(d_bot + bus_w)

    # Ensure M1 bus spans all fingers cleanly and meets min area
    bx1, bx2 = g5(m1_xmin), g5(m1_xmax)
    if (bx2 - bx1) < 0.45:
        bx2 = g5(bx1 + 0.45)

    s_box = (bx1, s_bot, bx2, s_top)
    d_box = (bx1, d_bot, bx2, d_top)

    if sd_tied:
        # Tie ALL S/D fingers to BOTH bottom and top buses (varactor / bulk cap)
        rect(cell, L["M1"], *s_box)
        rect(cell, L["M1"], *d_box)
        for mb in m1_g:
            rect(cell, L["M1"], mb[0], s_top - 0.10, mb[2], d_bot + 0.10)
    else:
        rect(cell, L["M1"], *s_box)
        rect(cell, L["M1"], *d_box)
        for idx, mb in enumerate(m1_g):
            if idx % 2 == 0:
                # Source finger -> bottom bus (M1 flies cleanly over GatPoly strap!)
                rect(cell, L["M1"], mb[0], s_top - 0.10, mb[2], mb[1] + 0.12)
            else:
                # Drain finger -> top bus
                rect(cell, L["M1"], mb[0], mb[3] - 0.12, mb[2], d_bot + 0.10)

    nw_boxes = _unique_sorted_boxes(c_mos, L["NWELL"])
    nw_box = None
    if nw_boxes:
        nwg = [xfb(b) for b in nw_boxes]
        nw_box = (
            min(b[0] for b in nwg), min(b[1] for b in nwg),
            max(b[2] for b in nwg), max(b[3] for b in nwg)
        )

    bb = c_mos.dbbox()
    bb_g = xfb((bb.left, bb.bottom, bb.right, bb.top))
    full_bb = (
        min(bb_g[0], g_box[0], s_box[0], d_box[0]),
        min(bb_g[1], g_box[1], s_box[1], d_box[1]),
        max(bb_g[2], g_box[2], s_box[2], d_box[2]),
        max(bb_g[3], g_box[3], s_box[3], d_box[3]),
    )
    return {
        "D": d_box, "S": s_box, "G": g_box,
        "bbox": full_bb, "nwell": nw_box,
        "w_eff": w_eff, "l_eff": l_um, "ng": ng,
    }


def place_npn(ly, cell, L, nx, x, y, mirror_x=False, col_pad_h=1.2, base_pad_h=0.55):
    """
    Place npn13G2(Nx=nx) at (x, y) and add DRC-clean full-width M1 Collector/Base landing pads
    (guaranteed 0 CntB.h1!). Returns exact global boxes for C (M1), B (M1), E (M2), bbox.
    """
    c_npn = ly.create_cell("npn13G2", "SG13_dev", {"Nx": int(nx)})
    x, y = g5(x), g5(y)
    tr = pya.DTrans(pya.DTrans.M90, x, y) if mirror_x else pya.DTrans(pya.DVector(x, y))
    cell.insert(pya.DCellInstArray(c_npn, tr))

    def xf(lx, ly_v):
        return (g5(x - lx) if mirror_x else g5(x + lx)), g5(y + ly_v)

    def xfb(lx1, ly1, lx2, ly2):
        ax1, ay1 = xf(lx1, ly1)
        ax2, ay2 = xf(lx2, ly2)
        return (min(ax1, ax2), min(ay1, ay2), max(ax1, ax2), max(ay1, ay2))

    # Local npn13G2 geometry (verified across Nx=1..8):
    # Collector M1 pin: (-0.925, 1.01..1.46) .. (-0.925 + 1.85*Nx, ...) -> right edge = -0.925 + 1.85*Nx
    # Base M1 pin:      (-0.975, -1.26..-1.02) .. (-0.975 + 1.85*Nx + 0.10)
    # Emitter M2:       (-0.925, -0.785..0.77) .. (-0.925 + 1.85*Nx)
    rx_col = -0.925 + 1.85 * nx
    rx_bas = -0.975 + 1.85 * nx + 0.10
    # Add full-width M1 collector bar extending slightly past ContBar edges (0.10 um) to guarantee 0 CntB.h1
    c_box = xfb(-1.025, 0.96, rx_col + 0.10, 1.02 + col_pad_h)
    b_box = xfb(-1.05, -1.02 - base_pad_h, rx_bas + 0.08, -0.98)
    e_box = xfb(-0.925, -0.785, rx_col, 0.77)
    rect(cell, L["M1"], *c_box)
    rect(cell, L["M1"], *b_box)

    bb = c_npn.dbbox()
    bb_g = xfb(bb.left, bb.bottom, bb.right, bb.top)
    return {"C": c_box, "B": b_box, "E": e_box, "bbox": bb_g}


def place_npnv(ly, cell, L, nx, le_um, x, y, mirror_x=False):
    """
    Place npn13G2V(Nx=nx, le=le_um) at (x, y).
    For Nx=4, le=2.5u: bbox=(0,0)..(14.76,8.70), C_M1=(2.70,6.60..7.25,12.06), B_M1=(3.345,1.45..2.10,11.415), E_M2=(2.70,2.82..5.88,12.06).
    """
    c_npnv = ly.create_cell("npn13G2V", "SG13_dev", {"Nx": int(nx), "le": le_um * 1e-6})
    x, y = g5(x), g5(y)
    tr = pya.DTrans(pya.DTrans.M90, x, y) if mirror_x else pya.DTrans(pya.DVector(x, y))
    cell.insert(pya.DCellInstArray(c_npnv, tr))

    def xfb(lx1, ly1, lx2, ly2):
        ax1 = g5(x - lx1) if mirror_x else g5(x + lx1)
        ax2 = g5(x - lx2) if mirror_x else g5(x + lx2)
        return (min(ax1, ax2), g5(y + min(ly1, ly2)), max(ax1, ax2), g5(y + max(ly1, ly2)))

    m1p = _unique_sorted_boxes(c_npnv, L["M1_P"])
    m2p = _unique_sorted_boxes(c_npnv, L["M2_P"])
    # Higher Y M1_P is Collector, lower Y M1_P is Base
    m1p_sorted = sorted(m1p, key=lambda b: b[1])
    b_loc = m1p_sorted[0]
    c_loc = m1p_sorted[-1]
    e_loc = m2p[0]

    c_box = xfb(*c_loc)
    b_box = xfb(*b_loc)
    e_box = xfb(*e_loc)
    bb = c_npnv.dbbox()
    return {"C": c_box, "B": b_box, "E": e_box, "bbox": xfb(bb.left, bb.bottom, bb.right, bb.top)}


def place_res(ly, cell, L, pcell_name, w_um, l_um, x, y, mirror_x=False, rot90=False):
    """
    Place rppd or rhigh at (x, y). Returns P1 (bottom/left terminal M1), P2 (top/right terminal M1), bbox.
    """
    c_res = ly.create_cell(pcell_name, "SG13_dev", {"w": w_um * 1e-6, "l": l_um * 1e-6})
    x, y = g5(x), g5(y)
    if rot90:
        tr = pya.DTrans(pya.DTrans.R90, x, y)
    elif mirror_x:
        tr = pya.DTrans(pya.DTrans.M90, x, y)
    else:
        tr = pya.DTrans(pya.DVector(x, y))
    cell.insert(pya.DCellInstArray(c_res, tr))

    m1p = _unique_sorted_boxes(c_res, L["M1_P"])
    m1p.sort(key=lambda b: b[1])  # bottom first, top second

    def tbox(b):
        pts = [
            tr.trans(pya.DPoint(b[0], b[1])),
            tr.trans(pya.DPoint(b[2], b[1])),
            tr.trans(pya.DPoint(b[2], b[3])),
            tr.trans(pya.DPoint(b[0], b[3])),
        ]
        xs = [g5(p.x) for p in pts]
        ys = [g5(p.y) for p in pts]
        return (min(xs), min(ys), max(xs), max(ys))

    bb = c_res.dbbox()
    return {
        "P1": tbox(m1p[0]),
        "P2": tbox(m1p[-1]),
        "bbox": tbox((bb.left, bb.bottom, bb.right, bb.top)),
    }


def place_cmim(ly, cell, L, w_um, l_um, x, y):
    """Place cap_cmim at (x, y). Returns PLUS (TM1), MINUS (M5), bbox."""
    c_cap = ly.create_cell("cmim", "SG13_dev", {"w": w_um * 1e-6, "l": l_um * 1e-6})
    x, y = g5(x), g5(y)
    cell.insert(pya.DCellInstArray(c_cap, pya.DTrans(pya.DVector(x, y))))
    tm1 = _unique_sorted_boxes(c_cap, L["TM1"])[0]
    m5 = _unique_sorted_boxes(c_cap, L["M5"])[0]
    bb = c_cap.dbbox()
    return {
        "PLUS":  (g5(x + tm1[0]), g5(y + tm1[1]), g5(x + tm1[2]), g5(y + tm1[3])),
        "MINUS": (g5(x + m5[0]),  g5(y + m5[1]),  g5(x + m5[2]),  g5(y + m5[3])),
        "bbox":  (g5(x + bb.left), g5(y + bb.bottom), g5(x + bb.right), g5(y + bb.top)),
    }


def place_rfcmim(ly, cell, L, w_um, l_um, x, y, mirror_x=False):
    """Place rfcmim at (x, y). Returns PLUS (TM1), MINUS (M5), TIE (M1 bottom bar), bbox."""
    c_cap = ly.create_cell("rfcmim", "SG13_dev", {"w": w_um * 1e-6, "l": l_um * 1e-6})
    x, y = g5(x), g5(y)
    tr = pya.DTrans(pya.DTrans.M90, x, y) if mirror_x else pya.DTrans(pya.DVector(x, y))
    cell.insert(pya.DCellInstArray(c_cap, tr))

    def tbox(b):
        pts = [
            tr.trans(pya.DPoint(b[0], b[1])),
            tr.trans(pya.DPoint(b[2], b[3])),
        ]
        xs = [g5(p.x) for p in pts]
        ys = [g5(p.y) for p in pts]
        return (min(xs), min(ys), max(xs), max(ys))

    tm1p = _unique_sorted_boxes(c_cap, L["TM1_P"])[0]
    m5p = _unique_sorted_boxes(c_cap, L["M5_P"])[0]
    m1p = _unique_sorted_boxes(c_cap, L["M1_P"])[0]
    bb = c_cap.dbbox()
    return {
        "PLUS":  tbox(tm1p),
        "MINUS": tbox(m5p),
        "TIE":   tbox(m1p),
        "bbox":  tbox((bb.left, bb.bottom, bb.right, bb.top)),
    }


def add_raw_ptap(cell, L, x, y, size=2.0):
    """
    DRC-clean direct pwell-to-M1 substrate tie (Activ + pSD + 2x2 Cont + M1, NO ptap1 marker)
    so sg13g2.lvs connects pwell directly to VSS!
    """
    x, y = g5(x), g5(y)
    rect(cell, L["ACTIV"], x, y, x + size, y + size)
    rect(cell, L["PSD"],   x - 0.20, y - 0.20, x + size + 0.20, y + size + 0.20)
    rect(cell, L["M1"],    x + 0.05, y + 0.05, x + size - 0.05, y + size - 0.05)
    for ix in range(3):
        for iy in range(3):
            cx = g5(x + 0.45 + ix * 0.48)
            cy = g5(y + 0.45 + iy * 0.48)
            rect(cell, L["CONT"], cx, cy, cx + 0.16, cy + 0.16)


def add_raw_ntap(cell, L, x, y, size=2.0):
    """
    DRC-clean direct NWell-to-M1 well tie (n+ Activ + 3x3 Cont + M1 inside NWell, NO ntap1 marker)
    so sg13g2.lvs connects NWell directly to the PMOS bulk rail!
    """
    x, y = g5(x), g5(y)
    rect(cell, L["ACTIV"], x, y, x + size, y + size)
    rect(cell, L["M1"],    x + 0.05, y + 0.05, x + size - 0.05, y + size - 0.05)
    for ix in range(3):
        for iy in range(3):
            cx = g5(x + 0.45 + ix * 0.48)
            cy = g5(y + 0.45 + iy * 0.48)
            rect(cell, L["CONT"], cx, cy, cx + 0.16, cy + 0.16)


def add_ptap_guard_ring(ly, cell, L, x1, y1, x2, y2, tap_w=4.0, step=18.0, m1_w=2.0):
    """
    Place a closed 4-sided M1 + ptap1 guard ring enclosing [x1, y1]..[x2, y2],
    plus one direct raw ptap substrate tie on the South rail (between the first two ptap1 cells)
    so pwell ties directly to VSS in sg13g2.lvs!
    Returns (count, total_area_p, total_perim_u) for exact LVS CDL ptap1 matching!
    """
    c_ptap = ly.create_cell("ptap1", "SG13_dev", {"w": tap_w * 1e-6, "l": tap_w * 1e-6})
    x1, y1, x2, y2 = g5(x1), g5(y1), g5(x2), g5(y2)
    coords = set()

    # Bottom and top edges
    nx = max(2, int(math.ceil((x2 - x1 - tap_w) / step)) + 1)
    bot_xs = []
    for i in range(nx):
        px = g5(x1 + i * (x2 - x1 - tap_w) / max(1, nx - 1))
        bot_xs.append(px)
        coords.add((px, y1))
        coords.add((px, g5(y2 - tap_w)))

    # Left and right edges (interior points)
    ny = max(2, int(math.ceil((y2 - y1 - tap_w) / step)) + 1)
    for j in range(1, ny - 1):
        py = g5(y1 + j * (y2 - y1 - tap_w) / max(1, ny - 1))
        coords.add((x1, py))
        coords.add((g5(x2 - tap_w), py))

    for px, py in sorted(coords):
        cell.insert(pya.DCellInstArray(c_ptap, pya.DTrans(pya.DVector(px, py))))

    # Direct raw ptap substrate tie centered between first two South ptap1 cells (clear of ptap1 pSD by >= 1.5 um!)
    raw_x = g5(0.5 * (bot_xs[0] + tap_w + bot_xs[1]) - 1.0)
    add_raw_ptap(cell, L, raw_x, g5(y1 + 1.0), size=2.0)

    # Closed 4-sided M1 ring connecting all ptap1 tiles + raw ptap tie
    rect(cell, L["M1"], x1, y1, x2, y1 + tap_w)              # South
    rect(cell, L["M1"], x1, y2 - tap_w, x2, y2)              # North
    rect(cell, L["M1"], x1, y1, x1 + tap_w, y2)              # West
    rect(cell, L["M1"], x2 - tap_w, y1, x2, y2)              # East

    n = len(coords)
    area_p = round(n * tap_w * tap_w, 4)
    perim_u = round(n * 4.0 * tap_w, 4)
    return n, area_p, perim_u


def box_center(b):
    return g5(0.5 * (b[0] + b[2])), g5(0.5 * (b[1] + b[3]))


def add_nofill_halo(cell, L, x1, y1, x2, y2, all_metals=True):
    """Draw explicit NoMetFiller (160/0) + Metal*:nofill (*/23) keep-out box."""
    rect(cell, L["NOMETFILL"], x1, y1, x2, y2)
    for nl in (L["NF_ALL"] if all_metals else L["NF_M"]):
        rect(cell, nl, x1, y1, x2, y2)


def add_nbulay_guard_ring(cell, L, x1, y1, x2, y2, nw_w=4.0, nbl_inset=0.8):
    """
    Draw a 4-segment split NWell + buried nBuLay (32/0) substrate-isolation ring
    with 2.5 um corner breaks -> prevents closed eddy-current loops AND eliminates
    `nwell_holes` in IHP sg13g2.lvs (preserving diodevdd/diodevss & ptap1 inside!).
    All 4 NWell segments are strapped together on M1 with raw ntap ties.
    Returns list of ntap M1 centers [(tx, ty), ...] to strap to quiet VCC_IO/VCC_CML.
    """
    x1, y1, x2, y2 = g5(x1), g5(y1), g5(x2), g5(y2)
    gap = g5(nw_w + 2.5)
    ni = nbl_inset
    # South & North full-width segments (with nBuLay strictly inset >= 0.8 um inside NWell)
    rect(cell, L["NWELL"],  x1,      y1,          x2,      y1 + nw_w)
    rect(cell, L["NBULAY"], x1 + ni, y1 + ni,     x2 - ni, y1 + nw_w - ni)
    rect(cell, L["NWELL"],  x1,      y2 - nw_w,   x2,      y2)
    rect(cell, L["NBULAY"], x1 + ni, y2 - nw_w + ni, x2 - ni, y2 - ni)
    # West & East side segments separated by 2.5 um corner gaps from South/North NWell -> ZERO nwell_holes!
    if (y2 - y1) > (2.0 * gap + 4.0):
        rect(cell, L["NWELL"],  x1,          y1 + gap,      x1 + nw_w,      y2 - gap)
        rect(cell, L["NBULAY"], x1 + ni,     y1 + gap + ni, x1 + nw_w - ni, y2 - gap - ni)
        rect(cell, L["NWELL"],  x2 - nw_w,   y1 + gap,      x2,             y2 - gap)
        rect(cell, L["NBULAY"], x2 - nw_w + ni, y1 + gap + ni, x2 - ni,     y2 - gap - ni)
        add_raw_ntap(cell, L, g5(x1 + 1.0), g5(0.5 * (y1 + y2) - 1.0), size=2.0)
        add_raw_ntap(cell, L, g5(x2 - nw_w + 1.0), g5(0.5 * (y1 + y2) - 1.0), size=2.0)
    # Raw ntap ties on South & North rails + closed M1 strap joining all 4 segments cleanly
    taps = []
    for tx in (g5(x1 + nw_w + 4.0), g5(0.5 * (x1 + x2) - 1.0), g5(x2 - nw_w - 6.0)):
        add_raw_ntap(cell, L, tx, g5(y1 + 1.0), size=2.0)
        add_raw_ntap(cell, L, tx, g5(y2 - nw_w + 1.0), size=2.0)
        taps.append((g5(tx + 1.0), g5(y1 + 2.0)))
    rect(cell, L["M1"], x1 + 1.0, y1 + 1.0, x2 - 1.0, y1 + 3.0)
    rect(cell, L["M1"], x1 + 1.0, y2 - 3.0, x2 - 1.0, y2 - 1.0)
    rect(cell, L["M1"], x1 + 1.0, y1 + 1.0, x1 + 3.0, y2 - 1.0)
    rect(cell, L["M1"], x2 - 3.0, y1 + 1.0, x2 - 1.0, y2 - 1.0)
    return taps


def route_manhattan(cell, L, layer, p1, p2, w=0.40, horiz_first=True):
    """Connect two (x, y) points with a clean Manhattan path on `layer`."""
    x1, y1 = g5(p1[0]), g5(p1[1])
    x2, y2 = g5(p2[0]), g5(p2[1])
    hw = g5(w / 2.0)
    if horiz_first:
        rect(cell, L[layer], min(x1, x2) - hw, y1 - hw, max(x1, x2) + hw, y1 + hw)
        rect(cell, L[layer], x2 - hw, min(y1, y2) - hw, x2 + hw, max(y1, y2) + hw)
    else:
        rect(cell, L[layer], x1 - hw, min(y1, y2) - hw, x1 + hw, max(y1, y2) + hw)
        rect(cell, L[layer], min(x1, x2) - hw, y2 - hw, max(x1, x2) + hw, y2 + hw)
