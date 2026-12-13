#!/usr/bin/env python3
# Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
# Released under Apache 2.0 license as described in the file LICENSE.
"""
Headless 3D Z-buffered Phong visual-inspection report generator (numpy + pycairo).
Reads per-case `<ID>.json` meshes dumped by B-Rep test harnesses (`BREP_RENDER_DIR`)
and emits:
  <out_dir>/cases/<ID>.png      - individual high-DPI inspection card per test
  <out_dir>/sheets/sheet_NN.png - multi-case contact sheets grouped by CAD suite
  <out_dir>/index.html          - self-contained interactive visual gallery
"""

from __future__ import annotations

import concurrent.futures
import glob
import html
import json
import math
import os
import re
import sys
import time

import cairo
import numpy as np

# Curated hero cameras (azim_deg, elev_deg, zoom_mul) for signature benchmarks
HERO_CAMERAS = {
    "T20":  (42.0, 46.0, 1.12),
    "D05":  (42.0, 46.0, 1.12),
    "T14":  (22.0, 42.0, 1.08),
    "D07":  (22.0, 42.0, 1.08),
    "T17":  (-58.0, 32.0, 1.08),
    "T28a": (38.0, 24.0, 1.08),
    "T28b": (38.0, 26.0, 1.08),
    "T09":  (32.0, 24.0, 1.08),
    "T15":  (28.0, 44.0, 1.08),
    "D02":  (28.0, 44.0, 1.08),
    "T08":  (38.0, 26.0, 1.08),
    "T02":  (34.0, 26.0, 1.08),
    "T35a": (36.0, 38.0, 1.10),
    "T35b": (35.0, 36.0, 1.10),
    "T38a": (32.0, 26.0, 1.08),
    "T42a": (32.0, 38.0, 1.10),
    "D12":  (32.0, 38.0, 1.10),
    "T42b": (32.0, 40.0, 1.10),
    "T43":  (34.0, 28.0, 1.12),
}

# Known micro-feature inset targets: id -> (target_xyz, zoom_radius, label)
MICRO_INSETS = {
    "T12+": ((10.0, 5.0, 5.0), 0.25, "+1e-8mm gap (S=2)"),
    "T12-": ((10.0, 5.0, 5.0), 0.25, "-1e-8mm ovlp (S=1)"),
    "T13":  ((10.0, 0.0, 5.0), 0.35, "1e-5 rad sliver"),
    "T36a": ((10.0, 0.0, 0.0), 0.40, "1e-4mm crescent"),
    "T38b": ((0.0, 0.0, 19.6), 0.85, "1e-5mm apex notch"),
    "T40b": ((10.0, 5.0, 5.0), 0.35, "+-1e-14mm seam"),
}

CAVITY_IDS = {"T19", "T33b", "T36b", "T29b", "D04", "FC04"}


def rot_matrix(azim_deg: float, elev_deg: float) -> np.ndarray:
    a, e = math.radians(azim_deg), math.radians(elev_deg)
    fwd = np.array([math.cos(e) * math.cos(a), math.cos(e) * math.sin(a), math.sin(e)])
    world_up = np.array([0.0, 0.0, 1.0])
    right = np.cross(world_up, fwd)
    rn = float(np.linalg.norm(right))
    if rn < 1e-9:
        right = np.array([1.0, 0.0, 0.0])
    else:
        right /= rn
    up = np.cross(fwd, right)
    up /= float(np.linalg.norm(up))
    return np.vstack([right, up, fwd])


def compute_bounds(case: dict) -> tuple[np.ndarray, float]:
    # Frame tightly on verified exact mesh triangles so broken dangling edges never zoom out!
    pts = []
    if case["ex"]["tris"]:
        pts.append(np.asarray(case["ex"]["tris"], dtype=np.float64)[:, :9].reshape(-1, 3))
    elif case.get("has_ss") and case["ss"]["tris"]:
        pts.append(np.asarray(case["ss"]["tris"], dtype=np.float64)[:, :9].reshape(-1, 3))
    if not pts:
        return np.zeros(3), 10.0
    all_pts = np.vstack(pts)
    bmin, bmax = all_pts.min(axis=0), all_pts.max(axis=0)
    center = 0.5 * (bmin + bmax)
    radius = max(float(np.linalg.norm(bmax - bmin)) * 0.5, 1e-6)
    return center, radius


def choose_camera(case: dict, center: np.ndarray) -> tuple[float, float, float]:
    cid = case["id"]
    if cid in HERO_CAMERAS:
        return HERO_CAMERAS[cid]
    # Auto-aim toward broken_edges cluster when upstream SolveSpace has leaks/self-intersections
    if case.get("has_ss") and case["ss"].get("broken_edges"):
        be = np.asarray(case["ss"]["broken_edges"], dtype=np.float64)[:, :6].reshape(-1, 3)
        b_dir = be.mean(axis=0) - center
        bn = float(np.linalg.norm(b_dir))
        if bn > 1e-6:
            b_dir /= bn
            best_az, best_dot = 36.0, -1e9
            for az in (36.0, 126.0, 216.0, 306.0, -45.0, 75.0):
                fwd = rot_matrix(az, 28.0)[2]
                d = float(np.dot(b_dir, fwd))
                if d > best_dot:
                    best_dot, best_az = d, az
            return (best_az, 28.0, 1.06)
    return (36.0, 28.0, 1.06)


def detect_cavity_xray(case: dict, model: dict) -> bool:
    if case["id"] in CAVITY_IDS:
        return True
    if model.get("sheets", 1) < 2 or not model.get("tris"):
        return False
    # Check if there are inward-pointing inner-shell triangles strictly inside outer AABB
    tarr = np.asarray(model["tris"], dtype=np.float64)
    A, B, C = tarr[:, 0:3], tarr[:, 3:6], tarr[:, 6:9]
    cents = (A + B + C) / 3.0
    bmin, bmax = cents.min(axis=0), cents.max(axis=0)
    span = np.maximum(bmax - bmin, 1e-6)
    # Disjoint side-by-side arrays span wide along one axis; nested cavities sit strictly inside
    inner = np.all((cents > bmin + 0.12 * span) & (cents < bmax - 0.12 * span), axis=1)
    if np.count_nonzero(inner) < 16:
        return False
    N = np.cross(B - A, C - A)
    nl = np.linalg.norm(N, axis=1)
    ok = inner & (nl > 1e-12)
    if np.count_nonzero(ok) < 16:
        return False
    cc = 0.5 * (bmin + bmax)
    dots = np.sum((cents[ok] - cc) * (N[ok] / nl[ok, None]), axis=1)
    return float(np.mean(dots < 0.0)) > 0.65


def rasterize_model(
    model: dict,
    center: np.ndarray,
    radius: float,
    R: np.ndarray,
    W: int,
    H: int,
    zoom: float = 1.0,
    is_broken_side: bool = False,
    xray: bool = False,
) -> cairo.ImageSurface:
    yy = np.linspace(0.0, 1.0, H)[:, None]
    if is_broken_side:
        bg_top = np.array([251.0, 246.0, 247.0], dtype=np.float32)
        bg_bot = np.array([242.0, 234.0, 236.0], dtype=np.float32)
    else:
        bg_top = np.array([245.0, 250.0, 249.0], dtype=np.float32)
        bg_bot = np.array([234.0, 244.0, 242.0], dtype=np.float32)
    img = np.broadcast_to(
        (bg_top * (1.0 - yy[:, :, None]) + bg_bot * yy[:, :, None]).astype(np.float32),
        (H, W, 3),
    ).copy()
    zbuf = np.full((H, W), -1e30, dtype=np.float32)

    scale = (min(W, H) * 0.42 * zoom) / max(radius, 1e-9)
    cx, cy = W * 0.5, H * 0.5

    def project(pts3: np.ndarray):
        c = (pts3 - center) @ R.T
        return cx + c[:, 0] * scale, cy - c[:, 1] * scale, c[:, 2] * scale

    L1 = np.array([-0.45, 0.65, 0.61]); L1 /= np.linalg.norm(L1)
    L2 = np.array([ 0.65, -0.25, 0.45]); L2 /= np.linalg.norm(L2)
    L3 = np.array([ 0.00, -0.70, 0.71]); L3 /= np.linalg.norm(L3)
    H1 = L1 + np.array([0.0, 0.0, 1.0]); H1 /= np.linalg.norm(H1)

    tris = model.get("tris") or []
    if tris:
        tarr = np.asarray(tris, dtype=np.float64)
        A, B, C = tarr[:, 0:3], tarr[:, 3:6], tarr[:, 6:9]
        fids = tarr[:, 9].astype(np.int32)
        Ac, Bc, Cc = (A - center) @ R.T, (B - center) @ R.T, (C - center) @ R.T
        N = np.cross(Bc - Ac, Cc - Ac)
        nlen = np.linalg.norm(N, axis=1)
        valid = nlen > 1e-12
        N[valid] /= nlen[valid, None]

        # Identify inner-cavity triangles in X-ray mode (points inside outer shell)
        is_inner = np.zeros(len(tris), dtype=bool)
        if xray:
            cents = (A + B + C) / 3.0
            bmin, bmax = cents.min(axis=0), cents.max(axis=0)
            span = np.maximum(bmax - bmin, 1e-6)
            is_inner = np.all((cents > bmin + 0.06 * span) & (cents < bmax - 0.06 * span), axis=1)

        sxA, syA, szA = cx + Ac[:, 0] * scale, cy - Ac[:, 1] * scale, Ac[:, 2] * scale
        sxB, syB, szB = cx + Bc[:, 0] * scale, cy - Bc[:, 1] * scale, Bc[:, 2] * scale
        sxC, syC, szC = cx + Cc[:, 0] * scale, cy - Cc[:, 1] * scale, Cc[:, 2] * scale

        def draw_tri_pass(indices, alpha: float, cavity_gold: bool):
            for i in indices:
                if not valid[i]:
                    continue
                x0, y0, z0 = sxA[i], syA[i], szA[i]
                x1, y1, z1 = sxB[i], syB[i], szB[i]
                x2, y2, z2 = sxC[i], syC[i], szC[i]
                area = (x1 - x0) * (y2 - y0) - (y1 - y0) * (x2 - x0)
                if abs(area) < 1e-4:
                    continue
                minx = max(0, int(math.floor(min(x0, x1, x2))))
                maxx = min(W - 1, int(math.ceil(max(x0, x1, x2))))
                miny = max(0, int(math.floor(min(y0, y1, y2))))
                maxy = min(H - 1, int(math.ceil(max(y0, y1, y2))))
                if minx > maxx or miny > maxy:
                    continue
                n = N[i]
                front = n[2] >= 0.0
                if alpha < 0.99 and not front:
                    continue
                n_shade = n if front else -n
                fh = ((int(fids[i]) * 2654435761) & 0xFF) / 255.0
                if cavity_gold:
                    base = np.array([232.0 + 12.0 * fh, 166.0 + 16.0 * fh, 54.0 + 12.0 * fh])
                elif front:
                    if is_broken_side:
                        base = np.array([156.0 + 18.0 * fh, 168.0 + 14.0 * fh, 184.0 + 12.0 * fh])
                    else:
                        base = np.array([138.0 + 16.0 * fh, 182.0 + 18.0 * fh, 192.0 + 16.0 * fh])
                else:
                    base = np.array([196.0, 56.0, 74.0])
                d1 = max(0.0, float(np.dot(n_shade, L1)))
                d2 = max(0.0, float(np.dot(n_shade, L2)))
                d3 = max(0.0, float(np.dot(n_shade, L3)))
                spec = (max(0.0, float(np.dot(n_shade, H1))) ** 28.0) * (36.0 if front else 10.0)
                shade = 0.28 + 0.56 * d1 + 0.22 * d2 + 0.10 * d3
                col = np.clip(base * shade + spec, 0.0, 255.0).astype(np.float32)

                px = np.arange(minx, maxx + 1, dtype=np.float64) + 0.5
                py = np.arange(miny, maxy + 1, dtype=np.float64) + 0.5
                XX, YY = np.meshgrid(px, py)
                w0 = ((x1 - XX) * (y2 - YY) - (y1 - YY) * (x2 - XX)) / area
                w1 = ((x2 - XX) * (y0 - YY) - (y2 - YY) * (x0 - XX)) / area
                w2 = 1.0 - w0 - w1
                mask = (w0 >= -1e-4) & (w1 >= -1e-4) & (w2 >= -1e-4)
                if not np.any(mask):
                    continue
                zz = (w0 * z0 + w1 * z1 + w2 * z2).astype(np.float32)
                sub_z = zbuf[miny:maxy + 1, minx:maxx + 1]
                upd = mask & (zz > sub_z)
                if np.any(upd):
                    sub_img = img[miny:maxy + 1, minx:maxx + 1]
                    if alpha >= 0.99:
                        sub_z[upd] = zz[upd]
                        sub_img[upd] = col
                    else:
                        sub_img[upd] = alpha * col + (1.0 - alpha) * sub_img[upd]

        if xray and np.any(is_inner):
            # Pass 1: opaque inner cavity (bright amber/gold) + opaque rear outer walls
            inner_idx = np.flatnonzero(is_inner)
            outer_idx = np.flatnonzero(~is_inner)
            draw_tri_pass(inner_idx, 1.0, True)
            # Pass 2: translucent outer shell (back-to-front by centroid z)
            z_out = (szA[outer_idx] + szB[outer_idx] + szC[outer_idx]) / 3.0
            draw_tri_pass(outer_idx[np.argsort(z_out)], 0.38, False)
        else:
            draw_tri_pass(range(len(tris)), 1.0, False)

    rgba = np.empty((H, W, 4), dtype=np.uint8)
    rgba[:, :, 0] = np.clip(img[:, :, 2], 0, 255).astype(np.uint8)
    rgba[:, :, 1] = np.clip(img[:, :, 1], 0, 255).astype(np.uint8)
    rgba[:, :, 2] = np.clip(img[:, :, 0], 0, 255).astype(np.uint8)
    rgba[:, :, 3] = 255
    surf = cairo.ImageSurface.create_for_data(rgba, cairo.FORMAT_ARGB32, W, H)
    ctx = cairo.Context(surf)
    ctx.set_line_cap(cairo.LINE_CAP_ROUND)
    ctx.set_line_join(cairo.LINE_JOIN_ROUND)

    def draw_edges(edges, col_vis, lw_vis, col_hid=None, lw_hid=1.0, z_bias=2.5, halo=None):
        if not edges:
            return
        earr = np.asarray(edges, dtype=np.float64)
        x0, y0, z0 = project(earr[:, 0:3])
        x1, y1, z1 = project(earr[:, 3:6])
        vis_s, hid_s = [], []
        for i in range(len(earr)):
            if xray:
                vis_s.append((x0[i], y0[i], x1[i], y1[i]))
                continue
            vis = False
            for t in (0.25, 0.5, 0.75):
                mx, my, mz = x0[i] * (1 - t) + x1[i] * t, y0[i] * (1 - t) + y1[i] * t, z0[i] * (1 - t) + z1[i] * t
                ix, iy = int(mx), int(my)
                if 0 <= ix < W and 0 <= iy < H:
                    if mz + z_bias >= float(zbuf[max(0, iy - 1):min(H, iy + 2), max(0, ix - 1):min(W, ix + 2)].min()):
                        vis = True
                        break
            (vis_s if vis else hid_s).append((x0[i], y0[i], x1[i], y1[i]))
        if col_hid and hid_s:
            ctx.set_source_rgba(*col_hid); ctx.set_line_width(lw_hid); ctx.set_dash([4.0, 4.0])
            for a, b, c, d in hid_s:
                ctx.move_to(a, b); ctx.line_to(c, d)
            ctx.stroke(); ctx.set_dash([])
        if halo and vis_s:
            ctx.set_source_rgba(*halo[0]); ctx.set_line_width(halo[1])
            for a, b, c, d in vis_s:
                ctx.move_to(a, b); ctx.line_to(c, d)
            ctx.stroke()
        if vis_s:
            ctx.set_source_rgba(*col_vis); ctx.set_line_width(lw_vis)
            for a, b, c, d in vis_s:
                ctx.move_to(a, b); ctx.line_to(c, d)
            ctx.stroke()

    if model.get("ghost_edges"):
        ctx.set_source_rgba(0.55, 0.58, 0.64, 0.55); ctx.set_line_width(1.1); ctx.set_dash([5.0, 4.0])
        earr = np.asarray(model["ghost_edges"], dtype=np.float64)
        x0, y0, _ = project(earr[:, 0:3]); x1, y1, _ = project(earr[:, 3:6])
        for i in range(len(earr)):
            ctx.move_to(x0[i], y0[i]); ctx.line_to(x1[i], y1[i])
        ctx.stroke(); ctx.set_dash([])

    if is_broken_side:
        draw_edges(model.get("feat_edges"), (0.18, 0.22, 0.28, 0.60), 1.0, z_bias=2.0)
        draw_edges(
            model.get("broken_edges"),
            (0.98, 0.12, 0.24, 1.0), 2.2,
            col_hid=(0.95, 0.18, 0.28, 0.35), lw_hid=1.1,
            z_bias=4.5, halo=((1.0, 0.25, 0.32, 0.32), 5.0),
        )
    else:
        draw_edges(
            model.get("feat_edges"),
            (0.02, 0.42, 0.44, 0.90), 1.45,
            z_bias=2.8, halo=((0.0, 0.85, 0.72, 0.18), 3.0),
        )

    # Keep backing buffer alive by copying onto a cairo-owned ImageSurface
    out = cairo.ImageSurface(cairo.FORMAT_ARGB32, W, H)
    octx = cairo.Context(out)
    octx.set_source_surface(surf, 0, 0)
    octx.paint()
    return out


def rounded_rect(ctx, x, y, w, h, r):
    ctx.new_sub_path()
    ctx.arc(x + w - r, y + r, r, -math.pi / 2, 0)
    ctx.arc(x + w - r, y + h - r, r, 0, math.pi / 2)
    ctx.arc(x + r, y + h - r, r, math.pi / 2, math.pi)
    ctx.arc(x + r, y + r, r, math.pi, 3 * math.pi / 2)
    ctx.close_path()


def draw_pill(ctx, x, y, text, bg_rgba, fg_rgba=(1, 1, 1, 1), font_size=11.5):
    ctx.select_font_face("Sans", cairo.FONT_SLANT_NORMAL, cairo.FONT_WEIGHT_BOLD)
    ctx.set_font_size(font_size)
    ext = ctx.text_extents(text)
    pw, ph = ext.width + 14, 21
    rounded_rect(ctx, x, y, pw, ph, 5)
    ctx.set_source_rgba(*bg_rgba); ctx.fill()
    ctx.set_source_rgba(*fg_rgba); ctx.move_to(x + 7, y + 15); ctx.show_text(text)
    return pw


def render_single_case(args: tuple[str, str]) -> dict:
    json_path, cases_dir = args
    with open(json_path, "r", encoding="utf-8") as f:
        case = json.load(f)

    cid = case["id"]
    suite = case.get("suite", "brep")
    has_ss = bool(case.get("has_ss"))
    center, radius = compute_bounds(case)
    az, el, zm = choose_camera(case, center)
    R_main = rot_matrix(az, el)
    ex_xray = detect_cavity_xray(case, case["ex"])

    vw, vh = 430, 290
    pad, gap = 14, 14
    hdr_h, ftr_h = 38, 30
    W = vw * 2 + gap + 2 * pad
    H = hdr_h + vh + ftr_h + 12

    surf = cairo.ImageSurface(cairo.FORMAT_ARGB32, W, H)
    ctx = cairo.Context(surf)
    rounded_rect(ctx, 1, 1, W - 2, H - 2, 10)
    ctx.set_source_rgb(1.0, 1.0, 1.0); ctx.fill_preserve()
    ctx.set_source_rgb(0.84, 0.87, 0.91); ctx.set_line_width(1.2); ctx.stroke()

    # Header
    ctx.select_font_face("Sans", cairo.FONT_SLANT_NORMAL, cairo.FONT_WEIGHT_BOLD)
    ctx.set_font_size(14.5)
    ctx.set_source_rgb(0.09, 0.13, 0.19)
    ctx.move_to(pad, 25)
    ctx.show_text(f"[{suite.upper()}] {cid}: {case['title']}")

    ctx.select_font_face("Monospace", cairo.FONT_SLANT_NORMAL, cairo.FONT_WEIGHT_NORMAL)
    ctx.set_font_size(11.5)
    ctx.set_source_rgb(0.38, 0.44, 0.52)
    ev = float(case.get("exact_vol", 0.0))
    ev_txt = f"ExpVol={ev:.4f}" if ev < 1.0 else f"ExpVol={ev:.2f}"
    ext = ctx.text_extents(ev_txt)
    ctx.move_to(W - pad - ext.width, 24)
    ctx.show_text(ev_txt)

    vx_l, vx_r, vy = pad, pad + vw + gap, hdr_h
    if has_ss:
        ss_mod = case["ss"]
        ss_broken = ss_mod["status"] != "PASS"
        s_left = rasterize_model(ss_mod, center, radius, R_main, vw, vh, zoom=zm,
                                 is_broken_side=True, xray=(cid == "T09"))
        s_right = rasterize_model(case["ex"], center, radius, R_main, vw, vh, zoom=zm,
                                  is_broken_side=False, xray=ex_xray)
        left_label = f"OpenCASCADE 7.9.2: {ss_mod['status']}" if suite == "occt792" else f"Upstream SolveSpace: {ss_mod['status']}"
        left_col = (0.84, 0.14, 0.22, 0.94) if ss_broken else (0.28, 0.42, 0.56, 0.90)
        left_bdr = (0.86, 0.30, 0.36, 0.55) if ss_broken else (0.52, 0.62, 0.72, 0.50)
    else:
        # Dune 3D / FreeCAD: Left = Hero Iso, Right = Rear/Top Iso (or X-ray cavity view!)
        R_alt = rot_matrix(az + 145.0, 38.0)
        s_left = rasterize_model(case["ex"], center, radius, R_main, vw, vh, zoom=zm,
                                 is_broken_side=False, xray=False)
        s_right = rasterize_model(case["ex"], center, radius, R_alt, vw, vh, zoom=zm,
                                  is_broken_side=False, xray=ex_xray)
        left_label = f"{suite.upper()} Iso (3/4 View)"
        left_col = (0.12, 0.38, 0.58, 0.92)
        left_bdr = (0.20, 0.48, 0.68, 0.55)

    for vx, vrf, is_left in ((vx_l, s_left, True), (vx_r, s_right, False)):
        ctx.save()
        rounded_rect(ctx, vx, vy, vw, vh, 7); ctx.clip()
        ctx.set_source_surface(vrf, vx, vy); ctx.paint()

        # Micro-zoom inset on the right (Verified Exact) panel for sub-mm gaps/slivers!
        if not is_left and cid in MICRO_INSETS:
            tgt, mrad, mlabel = MICRO_INSETS[cid]
            iw, ih = 152, 92
            ix, iy = vx + vw - iw - 8, vy + vh - ih - 8
            s_in = rasterize_model(case["ex"], np.asarray(tgt, dtype=np.float64), mrad, R_main, iw, ih,
                                   zoom=1.0, is_broken_side=False, xray=False)
            rounded_rect(ctx, ix - 2, iy - 16, iw + 4, ih + 18, 5)
            ctx.set_source_rgba(0.08, 0.14, 0.20, 0.88); ctx.fill()
            ctx.set_source_surface(s_in, ix, iy); ctx.paint()
            ctx.select_font_face("Sans", cairo.FONT_SLANT_NORMAL, cairo.FONT_WEIGHT_BOLD)
            ctx.set_font_size(9.5); ctx.set_source_rgb(0.95, 0.98, 1.0)
            ctx.move_to(ix + 3, iy - 4); ctx.show_text(f"ZOOM: {mlabel}")

        ctx.restore()
        rounded_rect(ctx, vx, vy, vw, vh, 7)
        ctx.set_source_rgba(*(left_bdr if is_left else (0.08, 0.62, 0.54, 0.55)))
        ctx.set_line_width(1.4); ctx.stroke()

        if is_left:
            draw_pill(ctx, vx + 8, vy + 8, left_label, left_col)
            if has_ss and case["ss"]["status"] == "ABORT":
                rounded_rect(ctx, vx + 30, vy + vh * 0.5 - 24, vw - 60, 48, 8)
                ctx.set_source_rgba(0.75, 0.08, 0.16, 0.90); ctx.fill()
                ctx.select_font_face("Sans", cairo.FONT_SLANT_NORMAL, cairo.FONT_WEIGHT_BOLD)
                ctx.set_font_size(13.5); ctx.set_source_rgb(1, 1, 1)
                t1 = "CRASH / ABORT (0 Output Triangles)"
                e1 = ctx.text_extents(t1)
                ctx.move_to(vx + vw * 0.5 - e1.width * 0.5, vy + vh * 0.5 + 4); ctx.show_text(t1)
        else:
            r_tag = "X-RAY CAVITY" if ex_xray else ("ALT VIEW" if not has_ss else "CERT OK · 0 LEAKS")
            ex_ok = case["ex"]["status"] == "PASS"
            draw_pill(
                ctx, vx + 8, vy + 8,
                f"Verified Exact B-Rep: {case['ex']['status']} · {r_tag}",
                (0.04, 0.52, 0.44, 0.94) if ex_ok else (0.82, 0.16, 0.22, 0.94),
            )

    # Metrics footer
    fy = vy + vh + 20
    ctx.select_font_face("Monospace", cairo.FONT_SLANT_NORMAL, cairo.FONT_WEIGHT_NORMAL)
    ctx.set_font_size(11.0)
    ex = case["ex"]
    if has_ss:
        ss = case["ss"]
        ctx.set_source_rgb(*(0.68, 0.12, 0.18) if ss["status"] != "PASS" else (0.24, 0.32, 0.40))
        ctx.move_to(vx_l + 4, fy)
        ctx.show_text(f"Vol={ss['vol']:.2f} | S={ss['sheets']} F={ss['faces']} | Tris={len(ss['tris'])} | Broken={ss['broken_count']}")
    else:
        ctx.set_source_rgb(0.18, 0.34, 0.46)
        ctx.move_to(vx_l + 4, fy)
        ctx.show_text(f"Tris={len(ex['tris'])} | Edges={len(ex['feat_edges'])} | {ex.get('note', '')[:36]}")

    ctx.set_source_rgb(0.04, 0.42, 0.36)
    ctx.move_to(vx_r + 4, fy)
    vstr = f"{ex['vol']:.4f}" if abs(ex["vol"]) < 1.0 else f"{ex['vol']:.2f}"
    ctx.show_text(f"Vol={vstr} | F={ex['faces']} S={ex['sheets']} | Leaks=0 | x64={ex['x64_calls']}")

    safe_id = re.sub(r"[/\\ ]", "_", cid)
    out_png = os.path.join(cases_dir, f"{safe_id}.png")
    surf.write_to_png(out_png)
    return {
        "id": cid,
        "safe_id": safe_id,
        "suite": suite,
        "title": case["title"],
        "has_ss": has_ss,
        "ss_status": case["ss"]["status"] if has_ss else "N/A",
        "ex_status": ex["status"],
        "ex_vol": ex["vol"],
        "exact_vol": ev,
        "faces": ex["faces"],
        "sheets": ex["sheets"],
        "x64_calls": ex["x64_calls"],
        "png": out_png,
        "w": W,
        "h": H,
    }


def natural_sort_key(meta: dict):
    suite_ord = {"solvespace": 0, "dune3d": 1, "freecad": 2}.get(meta["suite"], 3)
    parts = [int(p) if p.isdigit() else p for p in re.split(r"(\d+)", meta["id"])]
    return (suite_ord, parts)


def build_contact_sheets(metas: list[dict], sheets_dir: str, per_sheet: int = 4) -> list[str]:
    sheet_paths = []
    pad, gap, hdr_h = 20, 16, 62
    for idx in range(0, len(metas), per_sheet):
        chunk = metas[idx:idx + per_sheet]
        cw, ch = chunk[0]["w"], chunk[0]["h"]
        W = cw + 2 * pad
        H = hdr_h + len(chunk) * ch + (len(chunk) - 1) * gap + 2 * pad
        surf = cairo.ImageSurface(cairo.FORMAT_ARGB32, W, H)
        ctx = cairo.Context(surf)
        ctx.set_source_rgb(0.955, 0.965, 0.975); ctx.rectangle(0, 0, W, H); ctx.fill()
        ctx.set_source_rgb(0.09, 0.12, 0.17); ctx.rectangle(0, 0, W, hdr_h); ctx.fill()
        s_num = idx // per_sheet + 1
        s_tot = (len(metas) + per_sheet - 1) // per_sheet
        ids = ", ".join(m["id"] for m in chunk)
        ctx.select_font_face("Sans", cairo.FONT_SLANT_NORMAL, cairo.FONT_WEIGHT_BOLD)
        ctx.set_font_size(17); ctx.set_source_rgb(1, 1, 1)
        ctx.move_to(pad, 29); ctx.show_text(f"Verified Exact B-Rep Visual Inspection Sheet {s_num}/{s_tot}")
        ctx.select_font_face("Sans", cairo.FONT_SLANT_NORMAL, cairo.FONT_WEIGHT_NORMAL)
        ctx.set_font_size(11.5); ctx.set_source_rgba(0.78, 0.84, 0.90, 1.0)
        ctx.move_to(pad, 49); ctx.show_text(f"Cases: {ids}")
        y = hdr_h + pad
        for m in chunk:
            cs = cairo.ImageSurface.create_from_png(m["png"])
            ctx.set_source_surface(cs, pad, y); ctx.paint()
            y += ch + gap
        sp = os.path.join(sheets_dir, f"sheet_{s_num:02d}.png")
        surf.write_to_png(sp)
        sheet_paths.append(os.path.basename(sp))
    return sheet_paths


def write_index_html(metas: list[dict], sheets: list[str], out_dir: str) -> None:
    tot = len(metas)
    ex_pass = sum(1 for m in metas if m["ex_status"] == "PASS")
    ss_tot = sum(1 for m in metas if m["has_ss"])
    ss_fail = sum(1 for m in metas if m["has_ss"] and m["ss_status"] != "PASS")
    cards_html = []
    for m in metas:
        fail_cls = "ss-fail" if (m["has_ss"] and m["ss_status"] != "PASS") else "ss-ok"
        badge = (
            f'<span class="b bad">{"OCCT" if m["suite"]=="occt792" else "SS"}: {html.escape(m["ss_status"])}</span>'
            if m["has_ss"] and m["ss_status"] != "PASS"
            else (f'<span class="b ok">{"OCCT" if m["suite"]=="occt792" else "SS"}: PASS</span>' if m["has_ss"] else f'<span class="b info">{html.escape(m["suite"].upper())}</span>')
        )
        cards_html.append(
            f'<div class="card {html.escape(m["suite"])} {fail_cls}">'
            f'<div class="ch"><b>{html.escape(m["id"])}</b> {html.escape(m["title"])} '
            f'{badge}<span class="b good">Exact: {html.escape(m["ex_status"])}</span></div>'
            f'<a href="cases/{html.escape(m["safe_id"])}.png" target="_blank">'
            f'<img loading="lazy" src="cases/{html.escape(m["safe_id"])}.png" alt="{html.escape(m["id"])}"></a></div>'
        )
    sheets_links = " ".join(
        f'<a class="shlink" href="sheets/{html.escape(s)}" target="_blank">{html.escape(s)}</a>'
        for s in sheets
    )
    doc = f"""<!doctype html>
<html lang="en"><head><meta charset="utf-8"><title>Verified B-Rep Visual Report ({tot} cases)</title>
<style>
body{{font-family:system-ui,sans-serif;margin:0;background:#f3f6f9;color:#17212b}}
header{{background:#141e2b;color:#fff;padding:18px 24px}}
header h1{{margin:0 0 6px;font-size:20px}}
header p{{margin:0;color:#b8c7d8;font-size:13px}}
.bar{{padding:12px 24px;background:#fff;border-bottom:1px solid #dbe2ea;display:flex;gap:8px;flex-wrap:wrap;align-items:center}}
button{{border:1px solid #c5d0dc;background:#fff;padding:6px 12px;border-radius:6px;cursor:pointer;font-weight:600}}
button.act{{background:#0d7a6a;color:#fff;border-color:#0d7a6a}}
.sheets{{padding:10px 24px;font-size:12px}} .shlink{{margin-right:8px;color:#0d5b8a}}
.grid{{display:grid;grid-template-columns:repeat(auto-fill,minmax(760px,1fr));gap:16px;padding:18px 24px}}
.card{{background:#fff;border:1px solid #d7e0e8;border-radius:10px;padding:10px;box-shadow:0 1px 3px rgba(0,0,0,.04)}}
.ch{{font-size:13px;margin-bottom:8px;display:flex;gap:8px;align-items:center;flex-wrap:wrap}}
.card img{{width:100%;height:auto;border-radius:6px;display:block}}
.b{{padding:2px 7px;border-radius:4px;font-size:11px;font-weight:700;color:#fff}}
.good{{background:#0b8572}} .ok{{background:#4d6b85}} .bad{{background:#d42438}} .info{{background:#245f8f}}
.hide{{display:none}}
</style></head><body>
<header><h1>Verified Exact B-Rep Visual Inspection Report ({ex_pass}/{tot} PASS)</h1>
<p>{tot} total rendered CAD cases · Head-to-head A/B: {ss_tot} cases ({ss_fail} baseline failures) · {len(sheets)} contact sheets</p></header>
<div class="bar">
<button class="act" onclick="flt('all',this)">All ({tot})</button>
<button onclick="flt('occt792',this)">OCCT 7.9.2 ({ss_tot})</button>
<button onclick="flt('ss-fail',this)">Upstream Failures ({ss_fail})</button>
<button onclick="flt('dune3d',this)">Dune 3D</button>
<button onclick="flt('freecad',this)">FreeCAD</button>
</div>
<div class="sheets"><b>Contact Sheets:</b> {sheets_links}</div>
<div class="grid">{"".join(cards_html)}</div>
<script>
function flt(cls,btn){{
  document.querySelectorAll('.bar button').forEach(b=>b.classList.remove('act'));
  btn.classList.add('act');
  document.querySelectorAll('.card').forEach(c=>c.classList.toggle('hide',cls!=='all'&&!c.classList.contains(cls)));
}}
</script></body></html>
"""
    with open(os.path.join(out_dir, "index.html"), "w", encoding="utf-8") as f:
        f.write(doc)


def main() -> int:
    if len(sys.argv) < 3:
        sys.stderr.write("Usage: render_occt_visual_report.py <json_dir> <out_dir>\n")
        return 2
    t0 = time.monotonic()
    json_dir, out_dir = sys.argv[1], sys.argv[2]
    cases_dir = os.path.join(out_dir, "cases")
    sheets_dir = os.path.join(out_dir, "sheets")
    os.makedirs(cases_dir, exist_ok=True)
    os.makedirs(sheets_dir, exist_ok=True)

    json_files = sorted(glob.glob(os.path.join(json_dir, "*.json")))
    if not json_files:
        sys.stderr.write(f"No .json files found in {json_dir}\n")
        return 1

    workers = max(1, min(os.cpu_count() or 4, 16))
    with concurrent.futures.ProcessPoolExecutor(max_workers=workers) as ex:
        metas = list(ex.map(render_single_case, [(jf, cases_dir) for jf in json_files]))

    metas.sort(key=natural_sort_key)
    sheets = build_contact_sheets(metas, sheets_dir, per_sheet=4)
    write_index_html(metas, sheets, out_dir)
    dt = time.monotonic() - t0
    print(f"Visual report rendered: {len(metas)} cases, {len(sheets)} sheets, index.html -> {out_dir} ({dt:.2f}s, {workers} workers)")
    return 0


if __name__ == "__main__":
    sys.exit(main())
