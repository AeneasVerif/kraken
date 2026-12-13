#!/usr/bin/env python3
"""
Generate 4 publication-grade static SVG charts (zero external dependencies)
from benchmark CSVs into bench/plots/ (or --plots-dir).
"""

import csv
import math
import os
import statistics
from collections import defaultdict

import argparse
BASE = os.path.dirname(os.path.abspath(__file__))
ROC_CSV = os.path.join(BASE, "results/topm_roc_pareto.csv")
PATH_CSV = os.path.join(BASE, "results/card_path_elbow.csv")
PLOTS_DIR = os.path.join(BASE, "plots")

M_CUTS = [1, 2, 3, 5, 10, 15, 20]
BUDGETS = ["1ms", "5ms", "20ms", "100ms", "1000ms", "CERT-OPT"]

SOLVER_STYLE = {
    "bwen_l0_card_pool_comp": ("Ours Comp-Dist (M<=20)", "#0f766e", 3.0, ""),
    "bwen_l0_card_pool": ("Ours Raw (M<=20)", "#2563eb", 2.4, ""),
    "bwen_l0_card_M1": ("Ours (M=1)", "#16a34a", 2.2, "6,3"),
    "SeqNoGood_BnB": ("SeqNoGood_BnB (M<=20)", "#d97706", 2.1, ""),
    "abess_beam": ("abess_beam (M<=20)", "#7c3aed", 2.0, ""),
    "El0ps_card": ("El0ps_card (M=1)", "#dc2626", 2.0, "6,3"),
    "L0BnB": ("L0BnB (M=1)", "#ea580c", 1.8, "2,3"),
    "OMP_NNLS": ("OMP_NNLS (M=1)", "#64748b", 1.6, "4,3"),
}


def read_csv(path):
    with open(path) as f:
        return list(csv.DictReader(f))


def esc(s):
    return (
        str(s)
        .replace("&", "&amp;")
        .replace("<", "&lt;")
        .replace(">", "&gt;")
        .replace('"', "&quot;")
    )


def svg_wrap(width, height, body):
    return (
        f'<?xml version="1.0" encoding="UTF-8"?>\n'
        f'<svg xmlns="http://www.w3.org/2000/svg" width="{width}" height="{height}" '
        f'viewBox="0 0 {width} {height}" style="background:#ffffff;font-family:Inter,Arial,sans-serif;">\n'
        f"{body}\n</svg>\n"
    )


def fmt_ms(v):
    if v < 0.1:
        return f"{v:.2f}ms"
    if v < 10.0:
        return f"{v:.1f}ms"
    if v < 1000.0:
        return f"{v:.0f}ms"
    return f"{v/1000.0:.2f}s"


def draw_chart1(roc_rows):
    """5-panel horizontal facet over k* in {2,3,5,8,10}: Top-M Acceptable Hit vs M, labeled by median ms."""
    ks = [2, 3, 5, 8, 10]
    W, H = 1480, 410
    pw, ph = 248, 225
    gap = 36
    x_start, y_top = 64, 78

    sols = [
        "bwen_l0_card_pool_comp",
        "bwen_l0_card_pool",
        "bwen_l0_card_M1",
        "SeqNoGood_BnB",
        "abess_beam",
        "El0ps_card",
        "L0BnB",
        "OMP_NNLS",
    ]
    cert = [r for r in roc_rows if r["budget_label"] == "CERT-OPT"]
    fast5 = [r for r in roc_rows if r["budget_label"] == "5ms" and r["solver"] == "bwen_l0_card_pool_comp"]

    out = [
        '<text x="30" y="34" font-size="19" font-weight="700" fill="#0f172a">'
        'Top-M Rashomon ROC Across Sparsities (k* = 2..10, All 270 Multi-Noise EM Instances)</text>',
        '<text x="30" y="55" font-size="12.5" fill="#475569">'
        'Compound-Acceptable Hit Rate@M (F1_comp = 1.0 &amp; rel. spectrum error &lt;= max(0.15, 2.5*noise)) vs solutions returned M, labeled with median runtime.</text>',
    ]

    for idx, k in enumerate(ks):
        x0 = x_start + idx * (pw + gap)
        x1 = x0 + pw
        y0 = y_top
        y1 = y0 + ph
        out.append(f'<text x="{(x0+x1)/2:.1f}" y="{y0-10}" text-anchor="middle" font-size="13.5" font-weight="700" fill="#1e293b">Sparsity k* = {k}</text>')
        for v in [0.0, 0.25, 0.5, 0.75, 1.0]:
            yy = y1 - v * ph
            out.append(f'<line x1="{x0}" y1="{yy:.1f}" x2="{x1}" y2="{yy:.1f}" stroke="#e2e8f0" stroke-width="1"/>')
            if idx == 0:
                out.append(f'<text x="{x0-8}" y="{yy+4:.1f}" text-anchor="end" font-size="10.5" fill="#64748b">{int(100*v)}%</text>')
        for m in [1, 5, 10, 15, 20]:
            xx = x0 + (m - 1) / 19.0 * pw
            out.append(f'<line x1="{xx:.1f}" y1="{y0}" x2="{xx:.1f}" y2="{y1}" stroke="#f1f5f9" stroke-width="1"/>')
            out.append(f'<text x="{xx:.1f}" y="{y1+16}" text-anchor="middle" font-size="10.5" fill="#64748b">{m}</text>')
        out.append(f'<rect x="{x0}" y="{y0}" width="{pw}" height="{ph}" fill="none" stroke="#94a3b8" stroke-width="1.2"/>')
        out.append(f'<text x="{(x0+x1)/2:.1f}" y="{y1+34}" text-anchor="middle" font-size="11.5" fill="#334155">Solutions M</text>')
        if idx == 0:
            cy = (y0 + y1) / 2
            out.append(f'<text x="18" y="{cy:.1f}" transform="rotate(-90 18 {cy:.1f})" text-anchor="middle" font-size="12" font-weight="600" fill="#334155">Acceptable Hit Rate@M</text>')

        sub_k = [r for r in cert if int(r["sparsity_k"]) == k]
        for s in sols:
            rows = [r for r in sub_k if r["solver"] == s]
            if not rows:
                continue
            _, col, lw, dash = SOLVER_STYLE[s]
            pts = []
            for m in M_CUTS:
                px = x0 + (m - 1) / 19.0 * pw
                val = statistics.mean(float(r[f"acceptable_hit_at_{m}"]) for r in rows)
                py = y1 - val * ph
                pts.append(f"{px:.1f},{py:.1f}")
            da = f' stroke-dasharray="{dash}"' if dash else ""
            out.append(f'<polyline points="{" ".join(pts)}" fill="none" stroke="{col}" stroke-width="{lw}"{da}/>')
            last_v = statistics.mean(float(r["acceptable_hit_at_20"]) for r in rows)
            out.append(f'<circle cx="{x1:.1f}" cy="{y1 - last_v * ph:.1f}" r="3.2" fill="{col}"/>')

        # 5ms curve of Ours Comp-Dist
        rows5 = [r for r in fast5 if int(r["sparsity_k"]) == k]
        if rows5:
            pts = []
            for m in M_CUTS:
                px = x0 + (m - 1) / 19.0 * pw
                val = statistics.mean(float(r[f"acceptable_hit_at_{m}"]) for r in rows5)
                py = y1 - val * ph
                pts.append(f"{px:.1f},{py:.1f}")
            out.append(f'<polyline points="{" ".join(pts)}" fill="none" stroke="#06b6d4" stroke-width="2.0" stroke-dasharray="5,3"/>')

    # Legend with overall median running time labels
    lx, ly = 42, 355
    items = []
    for s in sols:
        rows = [r for r in cert if r["solver"] == s]
        if not rows:
            continue
        med_ms = statistics.median(float(r["time_ms"]) for r in rows)
        lbl, col, lw, dash = SOLVER_STYLE[s]
        items.append((f"{lbl} [{fmt_ms(med_ms)}]", col, lw, dash))
    if fast5:
        med5 = statistics.median(float(r["time_ms"]) for r in fast5)
        items.append((f"Ours Comp-Dist @5ms [{fmt_ms(med5)}]", "#06b6d4", 2.0, "5,3"))

    col_w = 290
    for i, (lbl, col, lw, dash) in enumerate(items):
        row_i = i // 5
        col_i = i % 5
        cx = lx + col_i * col_w
        cy = ly + row_i * 22
        da = f' stroke-dasharray="{dash}"' if dash else ""
        out.append(f'<line x1="{cx}" y1="{cy}" x2="{cx+22}" y2="{cy}" stroke="{col}" stroke-width="{lw}"{da}/>')
        out.append(f'<text x="{cx+28}" y="{cy+4}" font-size="11.5" fill="#1e293b">{esc(lbl)}</text>')

    with open(os.path.join(PLOTS_DIR, "chart1_topm_roc_by_runtime.svg"), "w") as f:
        f.write(svg_wrap(W, H, "\n".join(out)))


def draw_chart2(roc_rows):
    """2-panel Runtime-vs-Recall Pareto Frontier: Acc@20 and Certified OPT% vs log10(median ms)."""
    W, H = 1180, 470
    pw, ph = 470, 290
    panels = [
        (78, 80, "acceptable_hit_at_20", "A. Compound-Acceptable Hit@20 vs Runtime"),
        (652, 80, "certified_opt", "B. Certified Optimal Rate (%) vs Runtime"),
    ]
    sols = [
        "bwen_l0_card_pool_comp",
        "bwen_l0_card_pool",
        "bwen_l0_card_M1",
        "SeqNoGood_BnB",
        "abess_beam",
        "El0ps_card",
        "L0BnB",
        "OMP_NNLS",
    ]
    lmin, lmax = -1.6, 3.8  # 0.025ms .. 6300ms

    out = [
        '<text x="30" y="34" font-size="19" font-weight="700" fill="#0f172a">'
        'Runtime vs Recall &amp; Certification Pareto Frontier (270 Multi-Noise Spectral Mixtures)</text>',
        '<text x="30" y="55" font-size="12.5" fill="#475569">'
        'Trajectories trace operating time budgets (1ms, 5ms, 20ms, 100ms, 1000ms, CERT-OPT 5s). Upper-left dominates.</text>',
    ]

    for p_idx, (x0, y0, field, title) in enumerate(panels):
        x1, y1 = x0 + pw, y0 + ph
        out.append(f'<text x="{(x0+x1)/2:.1f}" y="{y0-12}" text-anchor="middle" font-size="14" font-weight="700" fill="#1e293b">{esc(title)}</text>')
        for v in [0.0, 0.25, 0.5, 0.75, 1.0]:
            yy = y1 - v * ph
            out.append(f'<line x1="{x0}" y1="{yy:.1f}" x2="{x1}" y2="{yy:.1f}" stroke="#e2e8f0" stroke-width="1"/>')
            out.append(f'<text x="{x0-8}" y="{yy+4:.1f}" text-anchor="end" font-size="10.5" fill="#64748b">{int(100*v)}%</text>')
        for lp in [-1, 0, 1, 2, 3]:
            xx = x0 + (lp - lmin) / (lmax - lmin) * pw
            t = "0.1ms" if lp == -1 else (f"{10**lp}ms" if lp < 3 else "1s")
            out.append(f'<line x1="{xx:.1f}" y1="{y0}" x2="{xx:.1f}" y2="{y1}" stroke="#e2e8f0" stroke-width="1"/>')
            out.append(f'<text x="{xx:.1f}" y="{y1+17}" text-anchor="middle" font-size="10.5" fill="#64748b">{t}</text>')
        out.append(f'<rect x="{x0}" y="{y0}" width="{pw}" height="{ph}" fill="none" stroke="#94a3b8" stroke-width="1.2"/>')
        out.append(f'<text x="{(x0+x1)/2:.1f}" y="{y1+36}" text-anchor="middle" font-size="11.5" fill="#334155">Median Runtime (log scale)</text>')
        ylab = "Compound-Acceptable Hit@20" if p_idx == 0 else "Certified OPT Rate"
        out.append(f'<text x="{x0-48}" y="{(y0+y1)/2:.1f}" transform="rotate(-90 {x0-48} {(y0+y1)/2:.1f})" text-anchor="middle" font-size="12" font-weight="600" fill="#334155">{ylab}</text>')

        for s in sols:
            lbl, col, lw, dash = SOLVER_STYLE[s]
            pts = []
            coords = []
            for b in BUDGETS:
                sub = [r for r in roc_rows if r["solver"] == s and r["budget_label"] == b]
                if not sub:
                    continue
                med = max(0.03, statistics.median(float(r["time_ms"]) for r in sub))
                val = statistics.mean(float(r[field]) for r in sub)
                lx = max(lmin, min(lmax, math.log10(med)))
                px = x0 + (lx - lmin) / (lmax - lmin) * pw
                py = y1 - val * ph
                pts.append(f"{px:.1f},{py:.1f}")
                coords.append((px, py, b, val))
            if not pts:
                continue
            da = f' stroke-dasharray="{dash}"' if dash else ""
            out.append(f'<polyline points="{" ".join(pts)}" fill="none" stroke="{col}" stroke-width="{lw}"{da}/>')
            for i, (px, py, b, _) in enumerate(coords):
                r_sz = 4.2 if b == "CERT-OPT" else 2.6
                out.append(f'<circle cx="{px:.1f}" cy="{py:.1f}" r="{r_sz}" fill="{col}" stroke="#ffffff" stroke-width="0.8"/>')

    # Legend at bottom
    lx, ly = 56, 426
    for i, s in enumerate(sols):
        lbl, col, lw, dash = SOLVER_STYLE[s]
        row_i = i // 4
        col_i = i % 4
        cx = lx + col_i * 280
        cy = ly + row_i * 22
        da = f' stroke-dasharray="{dash}"' if dash else ""
        out.append(f'<line x1="{cx}" y1="{cy}" x2="{cx+22}" y2="{cy}" stroke="{col}" stroke-width="{lw}"{da}/>')
        out.append(f'<text x="{cx+28}" y="{cy+4}" font-size="11.5" fill="#1e293b">{esc(lbl)}</text>')

    with open(os.path.join(PLOTS_DIR, "chart2_pareto_runtime_vs_recall.svg"), "w") as f:
        f.write(svg_wrap(W, H, "\n".join(out)))


def interp_heat(v):
    # Clean teal-amber-green scale for [0, 1]
    v = max(0.0, min(1.0, v))
    if v < 0.5:
        t = v / 0.5
        r = int(239 + (245 - 239) * t)
        g = int(68 + (158 - 68) * t)
        b = int(68 + (11 - 68) * t)
    else:
        t = (v - 0.5) / 0.5
        r = int(245 + (16 - 245) * t)
        g = int(158 + (185 - 158) * t)
        b = int(11 + (129 - 11) * t)
    return f"rgb({r},{g},{b})"


def draw_chart3(roc_rows):
    """SNR x Sparsity Heatmap (left) + Physical Noise Mechanism Grouped Comparison (right)."""
    W, H = 1220, 470
    cert = [r for r in roc_rows if r["budget_label"] == "CERT-OPT"]
    ours = [r for r in cert if r["solver"] == "bwen_l0_card_pool_comp"]
    snrs = [10, 15, 20, 25, 30, 40]
    ks = [2, 3, 5, 8, 10]

    out = [
        '<text x="30" y="34" font-size="19" font-weight="700" fill="#0f172a">'
        'Multi-Noise Regime Performance: SNR &#215; Sparsity Heatmap &amp; Physical Noise Breakdown</text>',
        '<text x="30" y="55" font-size="12.5" fill="#475569">'
        'Left: Top-20 Acceptable Hit Rate (with Top-1 -&gt; Top-20 pool lift in parens). Right: Performance stratified by physical detector noise mechanism.</text>',
    ]

    # Left panel: Heatmap
    hx0, hy0, cw, ch = 82, 106, 94, 48
    out.append(f'<text x="{hx0 + 2.5*cw:.1f}" y="86" text-anchor="middle" font-size="13.5" font-weight="700" fill="#1e293b">A. bwen_l0_card_pool_comp: Acc@20 (+Top-20 Lift vs M=1)</text>')
    for ci, k in enumerate(ks):
        out.append(f'<text x="{hx0 + (ci+0.5)*cw:.1f}" y="{hy0-8}" text-anchor="middle" font-size="11.5" font-weight="600" fill="#334155">k* = {k}</text>')
    for ri, snr in enumerate(snrs):
        cy = hy0 + ri * ch
        out.append(f'<text x="{hx0-10}" y="{cy + ch/2 + 4:.1f}" text-anchor="end" font-size="11.5" font-weight="600" fill="#334155">{snr} dB</text>')
        for ci, k in enumerate(ks):
            cx = hx0 + ci * cw
            sub = [r for r in ours if int(r["snr_db"]) == snr and int(r["sparsity_k"]) == k]
            ac1 = statistics.mean(float(r["acceptable_hit_at_1"]) for r in sub) if sub else 0.0
            ac20 = statistics.mean(float(r["acceptable_hit_at_20"]) for r in sub) if sub else 0.0
            lift = int(round(100 * (ac20 - ac1)))
            bg = interp_heat(ac20)
            fg = "#ffffff" if ac20 < 0.45 or ac20 > 0.78 else "#0f172a"
            out.append(f'<rect x="{cx+1}" y="{cy+1}" width="{cw-2}" height="{ch-2}" rx="5" fill="{bg}"/>')
            out.append(f'<text x="{cx+cw/2:.1f}" y="{cy+22:.1f}" text-anchor="middle" font-size="13" font-weight="700" fill="{fg}">{100*ac20:.0f}%</text>')
            out.append(f'<text x="{cx+cw/2:.1f}" y="{cy+38:.1f}" text-anchor="middle" font-size="10.5" fill="{fg}">(+{lift} pts)</text>')

    # Right panel: Physical noise mechanism grouped bars
    bx0, by0, bw, bh = 635, 106, 540, 288
    bx1, by1 = bx0 + bw, by0 + bh
    mechs = [("poisson_shot", "Poisson Shot"), ("thermal_drift", "Thermal+Drift"), ("calib_mismatch", "Calib Mismatch")]
    bar_sols = [
        ("bwen_l0_card_pool_comp", "Ours Comp-Dist M=20", "#0f766e"),
        ("bwen_l0_card_M1", "Ours M=1", "#16a34a"),
        ("SeqNoGood_BnB", "SeqNoGood_BnB", "#d97706"),
        ("El0ps_card", "El0ps_card (M=1)", "#dc2626"),
        ("abess_beam", "abess_beam", "#7c3aed"),
    ]
    out.append(f'<text x="{(bx0+bx1)/2:.1f}" y="86" text-anchor="middle" font-size="13.5" font-weight="700" fill="#1e293b">B. Acceptable Hit@20 &amp; Median Time by Noise Mechanism</text>')
    for v in [0.0, 0.25, 0.5, 0.75, 1.0]:
        yy = by1 - v * bh
        out.append(f'<line x1="{bx0}" y1="{yy:.1f}" x2="{bx1}" y2="{yy:.1f}" stroke="#e2e8f0" stroke-width="1"/>')
        out.append(f'<text x="{bx0-8}" y="{yy+4:.1f}" text-anchor="end" font-size="10.5" fill="#64748b">{int(100*v)}%</text>')
    out.append(f'<rect x="{bx0}" y="{by0}" width="{bw}" height="{bh}" fill="none" stroke="#94a3b8" stroke-width="1.2"/>')

    gw = bw / len(mechs)
    sub_bw = 26
    for mi, (mk, mlbl) in enumerate(mechs):
        gx = bx0 + mi * gw + 22
        out.append(f'<text x="{bx0 + (mi+0.5)*gw:.1f}" y="{by1+18}" text-anchor="middle" font-size="11.5" font-weight="600" fill="#334155">{esc(mlbl)}</text>')
        for si, (sid, _, scol) in enumerate(bar_sols):
            rows = [r for r in cert if r["noise_model"] == mk and r["solver"] == sid]
            val = statistics.mean(float(r["acceptable_hit_at_20"]) for r in rows) if rows else 0.0
            med = statistics.median(float(r["time_ms"]) for r in rows) if rows else 0.0
            rx = gx + si * (sub_bw + 4)
            rh = val * bh
            ry = by1 - rh
            out.append(f'<rect x="{rx:.1f}" y="{ry:.1f}" width="{sub_bw}" height="{rh:.1f}" rx="3" fill="{scol}"/>')
            out.append(f'<text x="{rx+sub_bw/2:.1f}" y="{ry-4:.1f}" text-anchor="middle" font-size="9.5" font-weight="700" fill="#1e293b">{100*val:.0f}%</text>')
            out.append(f'<text x="{rx+sub_bw/2:.1f}" y="{min(by1-5, ry+14):.1f}" text-anchor="middle" font-size="8.5" fill="#ffffff">{fmt_ms(med)}</text>')

    for si, (sid, slbl, scol) in enumerate(bar_sols):
        row_i = si // 3
        col_i = si % 3
        lx = bx0 + col_i * 185
        ly = 434 + row_i * 20
        out.append(f'<rect x="{lx}" y="{ly-9}" width="12" height="10" rx="2" fill="{scol}"/>')
        out.append(f'<text x="{lx+17}" y="{ly}" font-size="11" fill="#1e293b">{esc(slbl)}</text>')

    with open(os.path.join(PLOTS_DIR, "chart3_noise_snr_heatmap.svg"), "w") as f:
        f.write(svg_wrap(W, H, "\n".join(out)))


def draw_chart4(roc_rows, path_rows):
    """2-panel: Left = Cardinality Path Elbow q=1..10; Right = Wide Library Comp-Distinct Boost."""
    W, H = 1200, 460
    out = [
        '<text x="30" y="34" font-size="19" font-weight="700" fill="#0f172a">'
        'Exact Cardinality Path Elbow (q = 1..10) &amp; Wide Spectral Library Comp-Distinct Boost</text>',
        '<text x="30" y="55" font-size="12.5" fill="#475569">'
        'Left: Exact q=1..10 objective &amp; compound F1 elbow (bwen_l0_card_path_bytes). Right: Cluster-Max Comp-Distinct on FPbase (734), ECOSTRESS (1,855), OpenSpecy (6,095).</text>',
    ]

    # Panel A: Path Elbow (k*=3 and k*=5)
    ax0, ay0, aw, ah = 74, 96, 480, 275
    ax1, ay1 = ax0 + aw, ay0 + ah
    out.append(f'<text x="{(ax0+ax1)/2:.1f}" y="80" text-anchor="middle" font-size="13.5" font-weight="700" fill="#1e293b">A. Regularization Path Elbow &amp; Compound F1 (q = 1..10)</text>')
    for v in [0.0, 0.25, 0.5, 0.75, 1.0]:
        yy = ay1 - v * ah
        out.append(f'<line x1="{ax0}" y1="{yy:.1f}" x2="{ax1}" y2="{yy:.1f}" stroke="#e2e8f0" stroke-width="1"/>')
        out.append(f'<text x="{ax0-8}" y="{yy+4:.1f}" text-anchor="end" font-size="10.5" fill="#64748b">{v:.2f}</text>')
    for q in range(1, 11):
        xx = ax0 + (q - 1) / 9.0 * aw
        out.append(f'<line x1="{xx:.1f}" y1="{ay0}" x2="{xx:.1f}" y2="{ay1}" stroke="#f1f5f9" stroke-width="1"/>')
        out.append(f'<text x="{xx:.1f}" y="{ay1+17}" text-anchor="middle" font-size="10.5" fill="#64748b">{q}</text>')
    out.append(f'<rect x="{ax0}" y="{ay0}" width="{aw}" height="{ah}" fill="none" stroke="#94a3b8" stroke-width="1.2"/>')
    out.append(f'<text x="{(ax0+ax1)/2:.1f}" y="{ay1+35}" text-anchor="middle" font-size="11.5" fill="#334155">Cardinality Budget q</text>')
    out.append(f'<text x="20" y="{(ay0+ay1)/2:.1f}" transform="rotate(-90 20 {(ay0+ay1)/2:.1f})" text-anchor="middle" font-size="12" font-weight="600" fill="#334155">Normalized Obj / Compound F1</text>')

    specs = [
        (3, "#0f766e", "k*=3 Norm Obj", "obj", ""),
        (3, "#2563eb", "k*=3 Compound F1", "cf1", "6,3"),
        (5, "#d97706", "k*=5 Norm Obj", "obj", ""),
        (5, "#dc2626", "k*=5 Compound F1", "cf1", "6,3"),
    ]
    for k_t, col, lbl, mode, dash in specs:
        sub = [r for r in path_rows if int(r["sparsity_k"]) == k_t]
        if not sub:
            continue
        by_q = defaultdict(list)
        for r in sub:
            by_q[int(r["q"])].append(r)
        # Normalize each task series by q=1 objective
        q1_mean = statistics.mean(float(r["obj"]) for r in by_q[1]) if by_q[1] else 1.0
        pts = []
        for q in range(1, 11):
            if not by_q[q]:
                continue
            px = ax0 + (q - 1) / 9.0 * aw
            if mode == "obj":
                val = min(1.0, statistics.mean(float(r["obj"]) for r in by_q[q]) / max(q1_mean, 1e-12))
            else:
                val = statistics.mean(float(r["compound_f1"]) for r in by_q[q])
            py = ay1 - val * ah
            pts.append(f"{px:.1f},{py:.1f}")
        da = f' stroke-dasharray="{dash}"' if dash else ""
        out.append(f'<polyline points="{" ".join(pts)}" fill="none" stroke="{col}" stroke-width="2.4"{da}/>')

    for i, (_, col, lbl, _, dash) in enumerate(specs):
        lx = ax0 + (i % 2) * 235
        ly = 428 + (i // 2) * 20
        da = f' stroke-dasharray="{dash}"' if dash else ""
        out.append(f'<line x1="{lx}" y1="{ly}" x2="{lx+20}" y2="{ly}" stroke="{col}" stroke-width="2.4"{da}/>')
        out.append(f'<text x="{lx+26}" y="{ly+4}" font-size="11" fill="#1e293b">{esc(lbl)}</text>')

    # Panel B: Wide Libraries Comparison
    bx0, by0, bw, bh = 635, 96, 535, 275
    bx1, by1 = bx0 + bw, by0 + bh
    wide_ds = [
        ("scaled_uvvis_fpbase", "FPbase (p=734)"),
        ("scaled_tir_ecostress", "ECOSTRESS (p=1,855)"),
        ("scaled_mid_ir_openspecy_full", "OpenSpecy (p=6,095)"),
    ]
    wsols = [
        ("bwen_l0_card_pool_comp", "Ours Comp-Dist", "#0f766e"),
        ("bwen_l0_card_pool", "Ours Raw", "#2563eb"),
        ("SeqNoGood_BnB", "SeqNoGood_BnB", "#d97706"),
        ("El0ps_card", "El0ps_card (M=1)", "#dc2626"),
        ("abess_beam", "abess_beam", "#7c3aed"),
    ]
    wide = [r for r in roc_rows if r["tier"] == "wide" and r["budget_label"] == "CERT-OPT"]
    out.append(f'<text x="{(bx0+bx1)/2:.1f}" y="80" text-anchor="middle" font-size="13.5" font-weight="700" fill="#1e293b">B. Wide Libraries: Acc@20 &amp; Median Runtime (CERT-OPT)</text>')
    for v in [0.0, 0.25, 0.5, 0.75, 1.0]:
        yy = by1 - v * bh
        out.append(f'<line x1="{bx0}" y1="{yy:.1f}" x2="{bx1}" y2="{yy:.1f}" stroke="#e2e8f0" stroke-width="1"/>')
        out.append(f'<text x="{bx0-8}" y="{yy+4:.1f}" text-anchor="end" font-size="10.5" fill="#64748b">{int(100*v)}%</text>')
    out.append(f'<rect x="{bx0}" y="{by0}" width="{bw}" height="{bh}" fill="none" stroke="#94a3b8" stroke-width="1.2"/>')

    gw = bw / len(wide_ds)
    sbw = 26
    for di, (dk, dlbl) in enumerate(wide_ds):
        gx = bx0 + di * gw + 22
        out.append(f'<text x="{bx0 + (di+0.5)*gw:.1f}" y="{by1+18}" text-anchor="middle" font-size="11" font-weight="600" fill="#334155">{esc(dlbl)}</text>')
        for si, (sid, _, scol) in enumerate(wsols):
            rows = [r for r in wide if r["dataset_id"] == dk and r["solver"] == sid]
            val = statistics.mean(float(r["acceptable_hit_at_20"]) for r in rows) if rows else 0.0
            med = statistics.median(float(r["time_ms"]) for r in rows) if rows else 0.0
            rx = gx + si * (sbw + 4)
            rh = val * bh
            ry = by1 - rh
            out.append(f'<rect x="{rx:.1f}" y="{ry:.1f}" width="{sbw}" height="{rh:.1f}" rx="3" fill="{scol}"/>')
            out.append(f'<text x="{rx+sbw/2:.1f}" y="{ry-4:.1f}" text-anchor="middle" font-size="9.5" font-weight="700" fill="#1e293b">{100*val:.0f}%</text>')
            out.append(f'<text x="{rx+sbw/2:.1f}" y="{min(by1-5, ry+14):.1f}" text-anchor="middle" font-size="8.5" fill="#ffffff">{fmt_ms(med)}</text>')

    for si, (sid, slbl, scol) in enumerate(wsols):
        lx = bx0 + (si % 3) * 182
        ly = 428 + (si // 3) * 20
        out.append(f'<rect x="{lx}" y="{ly-9}" width="12" height="10" rx="2" fill="{scol}"/>')
        out.append(f'<text x="{lx+17}" y="{ly}" font-size="11" fill="#1e293b">{esc(slbl)}</text>')

    with open(os.path.join(PLOTS_DIR, "chart4_card_path_rashomon_elbow.svg"), "w") as f:
        f.write(svg_wrap(W, H, "\n".join(out)))


def main():
    global ROC_CSV, PATH_CSV, PLOTS_DIR
    ap = argparse.ArgumentParser(description="Generate NumOpt L0Card SVG charts.")
    ap.add_argument("--results-dir", default=os.path.join(BASE, "results"))
    ap.add_argument("--plots-dir", default=os.path.join(BASE, "plots"))
    args = ap.parse_args()
    ROC_CSV = os.path.join(args.results_dir, "topm_roc_pareto.csv")
    PATH_CSV = os.path.join(args.results_dir, "card_path_elbow.csv")
    PLOTS_DIR = args.plots_dir
    os.makedirs(PLOTS_DIR, exist_ok=True)
    roc_rows = read_csv(ROC_CSV) if os.path.isfile(ROC_CSV) else []
    path_rows = read_csv(PATH_CSV) if os.path.isfile(PATH_CSV) else []
    draw_chart1(roc_rows)
    draw_chart2(roc_rows)
    draw_chart3(roc_rows)
    draw_chart4(roc_rows, path_rows)
    print("Generated 4 SVG charts in", PLOTS_DIR)


if __name__ == "__main__":
    main()
