#!/usr/bin/env python3
"""Pure-Python `< 40 KB` dual-arch & 8-theory Sundance survival SVG plotter (`SUN-ROAD-8`).

Supports:
  1. `export`: Compress `sundance_bench_v1` JSONL (or CSV) into compact `< 1 MB`
     `survival.csv.xz` + `manifest.json` for the `artifacts` branch.
  2. `plot` (default): Render deterministic, dependency-free `< 40 KB` Okabe-Ito
     SVGs (`<= 400` vertices/curve, opaque `#ffffff` background, explicit `W-GM` /
     `W-AM` / `PAR-2` labels) in either:
       - `--mode overall`    : Dual-arch (`AMD EPYC Zen 5` + `Arm Neoverse-V2`) or
                               single-arch survival curves + 4-stage proof-overhead footer
       - `--mode per-theory` : 2x4 small-multiple survival grid across all 8 canonical
                               Sundance theories (`Prop`, `QF_UF`, `QF_LRA`, `QF_LIA`,
                               `QF_LIRA`, `QF_DT`, `QF_BV`, `Quant`).

Pure Python 3 stdlib only (no matplotlib/numpy required).
"""
from __future__ import annotations

import argparse
import csv
import io
import json
from pathlib import Path
import sys
from typing import Any, Sequence
from xml.sax.saxutils import escape as xml_escape

sys.dont_write_bytecode = True

THIS_DIR = Path(__file__).resolve().parent
SCRIPTS_PERF_DIR = THIS_DIR.parents[1] / "scripts" / "perf"
for _p in (str(THIS_DIR), str(SCRIPTS_PERF_DIR)):
    if _p not in sys.path:
        sys.path.insert(0, _p)

import analyze_sundance_bench as asb  # noqa: E402
import plot_survival_kit as psk  # noqa: E402
from plot_survival_kit import (  # noqa: E402
    DEFAULT_ARM64_CPU, DEFAULT_GIT_REF, DEFAULT_GM_FLOOR_MS, DEFAULT_MAX_VERTICES, DEFAULT_X64_CPU,
    MAX_DATASET_BYTES, MAX_SVG_BYTES, SVG_NS, decimate_step_points, fmt1, validate_style_text, validate_svg_document,
)

DEFAULT_TIMEOUT_S = 5.0
DEFAULT_TARGET_VERTICES = 280

# Okabe-Ito colorblind-safe palette + distinct SVG dash patterns.
OKABE_ITO_STYLES: dict[str, dict[str, str]] = {
    "sun_qbe": {"label": "Sundance (LeanQbe)", "color": "#D55E00", "dash": ""},
    "sun_qbe_cert": {"label": "Sundance Certified (QBE+Chk)", "color": "#009E73", "dash": "5,2.5"},
    "sun_c0": {"label": "Sundance (C0-direct -O3)", "color": "#0072B2", "dash": "6,3"},
    "z3": {"label": "Z3", "color": "#111827", "dash": ""},
    "cvc5": {"label": "cvc5", "color": "#CC79A7", "dash": "4,2,1.2,2"},
    "bitwuzla": {"label": "Bitwuzla", "color": "#E69F00", "dash": "2,2"},
}
FALLBACK_COLORS: tuple[str, ...] = ("#56B4E9", "#009E73", "#CC79A7", "#E69F00", "#111827")
FALLBACK_DASHES: tuple[str, ...] = ("", "6,3", "4,2,1.2,2", "2,2")


def sanitize_cpu_label(raw: str | None, arch: str) -> str:
    """Normalize CPU display labels for x86_64 and aarch64."""
    return psk.sanitize_cpu_label(raw, arch, always_broad_alias=True)


def normalize_lane_stem(lane: str) -> tuple[str, str]:
    """Split a lane ID like `sun_qbe_x64` into `(arch_key, solver_stem)`."""
    return psk.split_lane_arch_and_stem(lane, asb.normalize_arch, force_raw_arch=False)


def records_to_arch_dataset(
    records: Sequence[dict[str, Any]], include_certified_curve: bool = True,
) -> dict[str, Any]:
    """Organize deduplicated `sundance_bench_v1` records into dual-arch survival structures."""
    ing = psk.ingest_sundance_records(
        records, asb, default_timeout_s=DEFAULT_TIMEOUT_S, min_timeout_floor=True,
        collect_checkers=False, prefer_solve_only=False, strict_gt_zero=False,
        require_sat_model_ok=False, include_certified_curve=include_certified_curve,
    )
    return {
        "x64_rows": ing["x64_rows"], "arm64_rows": ing["arm64_rows"],
        "x64_solvers": ing["x64_solvers"], "arm64_solvers": ing["arm64_solvers"],
        "timeout_s": ing["timeout_s"], "commit": ing["commit"], "suite": ing["suite"] or "dev",
    }


def compute_arch_summary(
    rows: Sequence[dict[str, Any]], solvers: Sequence[str], timeout_s: float, gm_floor_ms: float = DEFAULT_GM_FLOOR_MS,
) -> dict[str, dict[str, Any]]:
    """Compute solved count, PAR-2, `W-GM`, `W-AM`, and sorted solve times (ms) per solver stem."""
    return psk.compute_survival_summary(
        rows, solvers, timeout_s * 1000.0, default_refs=("sun_c0",), gm_floor_ms=gm_floor_ms,
        include_sat_unsat=False, include_pct=False, include_n_mut=False,
        exclude_self_pairs=False, round_par2=4, round_ratios=3,
    )


def export_survival_dataset(
    out_dir: Path, dataset: dict[str, Any], *, run_tag: str = "sundance_dev", commit: str = "",
    x64_cpu: str = DEFAULT_X64_CPU, arm64_cpu: str = DEFAULT_ARM64_CPU,
    filename: str = "survival.csv.xz", gm_floor_ms: float = DEFAULT_GM_FLOOR_MS,
) -> tuple[Path, Path, dict[str, Any]]:
    """Export integer-microsecond `.csv.xz` (`< 1 MB`) + `manifest.json` for `artifacts`."""
    x64_cpu, arm64_cpu = sanitize_cpu_label(x64_cpu, "x64"), sanitize_cpu_label(arm64_cpu, "arm64")
    suite = str(dataset.get("suite") or "dev")
    eff_commit = commit or str(dataset.get("commit") or "")
    x64_rows, arm64_rows = dataset.get("x64_rows") or [], dataset.get("arm64_rows") or []
    x64_sols, arm64_sols = dataset.get("x64_solvers") or [], dataset.get("arm64_solvers") or []
    timeout_s = float(dataset.get("timeout_s") or DEFAULT_TIMEOUT_S)
    hdrs = [
        "# leanqbe-sundance-survival v1", f"# run_tag: {run_tag}", f"# commit: {eff_commit}",
        f"# suite: {suite}", f"# timeout_s: {timeout_s:g}", "# time_unit: us",
        f"# x64_cpu: {x64_cpu}", f"# arm64_cpu: {arm64_cpu}",
    ]
    manifest_base = {"schema": "sundance_survival_manifest_v1", "timeout_s": timeout_s, "gm_floor_ms": gm_floor_ms}
    return psk.export_single_csv_dataset(
        out_dir, x64_rows=x64_rows, arm64_rows=arm64_rows, x64_sols=x64_sols, arm64_sols=arm64_sols,
        meta_fields=(("theory", "Prop"), ("verdict", "unknown")), merge_verdict=False,
        empty_error="Cannot export empty Sundance survival dataset", header_lines=hdrs, unit_suffix="us",
        val_fmt=lambda v: "" if v is None else str(max(1, int(round(v * 1000.0)))),
        summary_fn=lambda r, s: compute_arch_summary(r, s, timeout_s, gm_floor_ms),
        filename=filename, manifest_base=manifest_base,
        hosts_meta=psk.build_hosts_meta(x64_rows, arm64_rows, x64_cpu, arm64_cpu),
        run_tag=run_tag, commit=eff_commit, suite=suite, max_dataset_bytes=MAX_DATASET_BYTES,
    )


def load_exported_dataset(csv_xz_bytes: bytes) -> dict[str, Any]:
    """Parse an exported `survival.csv.xz` payload back into an arch dataset."""
    txt = psk.decode_maybe_xz_bytes(csv_xz_bytes, "survival.csv.xz")
    meta, keys, raw_rows, cap_ms, _ = psk.parse_dual_csv_timing_rows(
        txt, header_unit_override=True, empty_error=None, default_cap_ms=DEFAULT_TIMEOUT_S * 1000.0,
        round_int=False, omit_none=True,
    )
    def _build_rows(ak: str) -> list[dict[str, Any]]:
        return [
            {
                "id": row.get("id") or row.get("sha12") or "",
                "theory": asb.canonicalize_theory(row.get("theory") or row.get("logic") or "Prop"),
                "verdict": row.get("verdict", "unknown"),
                "times_ms": tm,
            }
            for row, tm in raw_rows[ak]
        ]
    return {
        "x64_rows": _build_rows("x64"), "arm64_rows": _build_rows("arm64"),
        "x64_solvers": keys["x64"], "arm64_solvers": keys["arm64"],
        "timeout_s": cap_ms / 1000.0, "commit": meta.get("commit", ""), "suite": meta.get("suite", "dev"),
        "x64_cpu": meta.get("x64_cpu", DEFAULT_X64_CPU), "arm64_cpu": meta.get("arm64_cpu", DEFAULT_ARM64_CPU),
    }


def _style_for(stem: str, idx: int) -> dict[str, Any]:
    return psk.style_for_key(
        stem, idx, OKABE_ITO_STYLES, fallback_palette=FALLBACK_COLORS, fallback_styles=FALLBACK_DASHES, style_field="dash",
    )


def _panel_t_min_ms(summary: dict[str, dict[str, Any]], solvers: Sequence[str], t_max_ms: float) -> float:
    all_t = [t for s in solvers for t in summary.get(s, {}).get("times_ms", [])]
    t_min_ms = 0.05 if (all_t and min(all_t) < 1.0) else 1.0
    return t_max_ms / 100.0 if t_min_ms >= t_max_ms else t_min_ms


def render_overall_survival_svg(
    dataset: dict[str, Any], *, proof_summary_line: str = "", x64_cpu: str | None = None,
    arm64_cpu: str | None = None, gm_floor_ms: float = DEFAULT_GM_FLOOR_MS,
) -> str:
    """Render `< 40 KB` overall dual-arch (or single-arch) Sundance survival SVG."""
    x64_rows, arm64_rows = dataset.get("x64_rows") or [], dataset.get("arm64_rows") or []
    x64_sols, arm64_sols = dataset.get("x64_solvers") or [], dataset.get("arm64_solvers") or []
    timeout_s = float(dataset.get("timeout_s") or DEFAULT_TIMEOUT_S)
    suite, commit = str(dataset.get("suite") or "dev"), str(dataset.get("commit") or "")
    x_lbl = sanitize_cpu_label(x64_cpu or dataset.get("x64_cpu"), "x64")
    a_lbl = sanitize_cpu_label(arm64_cpu or dataset.get("arm64_cpu"), "arm64")

    panels = [p for p in (
        (f"x86_64 ({x_lbl}, N={len(x64_rows)})", "x64", x64_rows, x64_sols) if x64_rows and x64_sols else None,
        (f"AArch64 ({a_lbl}, N={len(arm64_rows)})", "arm64", arm64_rows, arm64_sols) if arm64_rows and arm64_sols else None,
    ) if p]
    if not panels:
        raise ValueError("No solver rows available to plot")

    dual = len(panels) == 2
    width, height = (960 if dual else 640), (440 if proof_summary_line else 415)
    hdr = f"Sundance SMT Survival ({suite}, timeout={timeout_s:g}s" + (f", {commit[:9]})" if commit else ")")
    if proof_summary_line:
        validate_style_text(proof_summary_line, "proof_summary_line")

    curve_css_map: dict[tuple[str, str, str], str] = {}
    curve_css_rules: list[str] = []
    summaries = {ak: compute_arch_summary(rows, sols, timeout_s, gm_floor_ms=gm_floor_ms) for _, ak, rows, sols in panels}
    for _, _, _, sols in panels:
        psk.register_curve_css_styles(sols, _style_for, curve_css_map, curve_css_rules)
    t_max_ms = max(10.0, timeout_s * 1000.0)
    css = psk.DUAL_ARCH_2X2_CSS + "".join(curve_css_rules)

    def _build_svg(max_verts: int) -> str:
        out = [
            f'<svg xmlns="{SVG_NS}" viewBox="0 0 {width} {height}" width="{width}" height="{height}" font-family="DejaVu Sans, Arial, sans-serif">',
            f'<style type="text/css">{css}</style><rect width="100%" height="100%" fill="#ffffff"/>',
            f'<text x="{fmt1(width / 2.0)}" y="24" class="tl">{xml_escape(hdr)}</text>',
        ]
        geom = ((58.0, 405.0), (528.0, 405.0)) if dual else ((64.0, 545.0),)
        for (px, pw), (ptitle, ak, rows, sols) in zip(geom, panels):
            sm = summaries[ak]
            psk.render_dual_arch_panel_svg(
                out, px, 56.0, pw, 305.0, panel_id=f"overall_{ak}", title=ptitle, keys=sols, summary=sm,
                style_fn=_style_for, n_total=max(1, len(rows)), t_min_ms=_panel_t_min_ms(sm, sols, t_max_ms),
                t_max_ms=t_max_ms, x_ticks_ms=None, y_steps=5, show_left_y=True, show_right_y=False,
                y_left_mode="count", show_timeout_line=False, show_legend=True, legend_mode="compact",
                legend_loc="top_left", draw_endpoints=False, target_vertices=max_verts, max_vertices=max_verts,
                curve_css_map=curve_css_map,
            )
        out.append(f'<text x="{fmt1(width / 2.0)}" y="394" class="al">Wall-clock solve time (log scale; W-GM floor={gm_floor_ms:g}ms) vs instances solved</text>')
        if proof_summary_line:
            out.append(f'<text x="{fmt1(width / 2.0)}" y="418" class="ft">{xml_escape(proof_summary_line)}</text>')
        out.append("</svg>\n")
        return "\n".join(out)

    curve_cnt = sum(len(s) for _, _, _, s in panels)
    init_verts = DEFAULT_TARGET_VERTICES if curve_cnt <= 6 else min(DEFAULT_TARGET_VERTICES, max(36, 2200 // max(1, curve_cnt)))
    svg_text = psk.tighten_svg_to_budget(_build_svg, init_verts, 12, factor=0.72, max_bytes=MAX_SVG_BYTES)
    validate_svg_document(svg_text)
    return svg_text


def render_per_theory_survival_svg(
    dataset: dict[str, Any], *, arch: str = "x64", gm_floor_ms: float = DEFAULT_GM_FLOOR_MS,
) -> str:
    """Render `< 40 KB` 2x4 small-multiple survival grid across all 8 canonical theories."""
    rows = dataset.get("arm64_rows") if arch == "arm64" else dataset.get("x64_rows")
    sols = dataset.get("arm64_solvers") if arch == "arm64" else dataset.get("x64_solvers")
    if not rows or not sols:
        rows = dataset.get("x64_rows") or dataset.get("arm64_rows") or []
        sols = dataset.get("x64_solvers") or dataset.get("arm64_solvers") or []
        arch = "x64" if dataset.get("x64_rows") else "arm64"
    if not rows or not sols:
        raise ValueError("No rows available for per-theory survival plot")

    timeout_s = float(dataset.get("timeout_s") or DEFAULT_TIMEOUT_S)
    cpu_lbl = sanitize_cpu_label(dataset.get(f"{arch}_cpu"), arch)
    suite, width = str(dataset.get("suite") or "dev"), 980
    ov_sum = compute_arch_summary(rows, sols, timeout_s, gm_floor_ms=gm_floor_ms)
    curve_css_map: dict[tuple[str, str, str], str] = {}
    curve_css_rules: list[str] = []
    psk.register_curve_css_styles(sols, _style_for, curve_css_map, curve_css_rules)

    leg_items: list[tuple[float, float, str, str]] = []
    leg_x, leg_y, max_x = 45.0, 36.5, width - 36.0
    for idx, s in enumerate(sols):
        sty, st = _style_for(s, idx), ov_sum.get(s, {})
        wgm = f"W-GM {st['w_gm']:.2f}x" if st.get("w_gm") is not None else "W-GM n/a"
        lbl = f"{sty['label']} ({st.get('solved', 0)}/{len(rows)}, {wgm})"
        item_w = 25.0 + len(lbl) * 5.6 + 16.0
        if leg_x > 45.0 and leg_x + item_w > max_x:
            leg_x, leg_y = 45.0, leg_y + 16.0
        ck = (str(sty["color"]), str(sty["dash"]), str(sty.get("width", "1.9")))
        leg_items.append((leg_x, leg_y, lbl, curve_css_map[ck]))
        leg_x += item_w

    present_set = {str(r.get("theory", "")) for r in rows}
    grid_theories = list(asb.CANONICAL_THEORIES) + [
        th for th in asb.ARCHIVE_THEORIES if th not in asb.CANONICAL_THEORIES and th in present_set
    ]
    extra_y, pw, ph, x0, dx, dy = max(0.0, leg_y - 36.5), 195.0, 165.0, 46.0, 236.0, 212.0
    y0 = 68.0 + extra_y
    height = int(round(500 + extra_y + (max(2, (len(grid_theories) + 3) // 4) - 2) * dy))
    t_max_ms = max(10.0, timeout_s * 1000.0)
    css = psk.DUAL_ARCH_2X2_CSS + "".join(curve_css_rules)

    def _build_svg(max_verts: int) -> str:
        out = [
            f'<svg xmlns="{SVG_NS}" viewBox="0 0 {width} {height}" width="{width}" height="{height}" font-family="DejaVu Sans, Arial, sans-serif">',
            f'<style type="text/css">{css}</style><rect width="100%" height="100%" fill="#ffffff"/>',
            f'<text x="{fmt1(width / 2.0)}" y="22" class="tl">{xml_escape(f"Sundance {len(grid_theories)}-Theory Survival Grid ({cpu_lbl}, {suite}, timeout={timeout_s:g}s)")}</text>',
        ]
        for lx, ly, lbl, cls in leg_items:
            out.append(f'<path d="M{fmt1(lx)} {fmt1(ly)}h20" class="{cls}"/>')
            out.append(f'<text x="{fmt1(lx + 25.0)}" y="{fmt1(ly + 3.5)}" style="font-size:9.5px;fill:#0f172a">{xml_escape(lbl)}</text>')
        for idx, th in enumerate(grid_theories):
            th_rows = [r for r in rows if r.get("theory") == th]
            n_disp = len(th_rows)
            if not th_rows:
                th_rows = [{"id": f"empty_{th}", "theory": th, "verdict": "unknown", "times_ms": {}}]
            th_sum = compute_arch_summary(th_rows, sols, timeout_s, gm_floor_ms=gm_floor_ms)
            psk.render_dual_arch_panel_svg(
                out, x0 + (idx % 4) * dx, y0 + (idx // 4) * dy, pw, ph, panel_id=f"th_{th}", title=f"{th} (N={n_disp})",
                keys=sols, summary=th_sum, style_fn=_style_for, n_total=max(1, len(th_rows)),
                t_min_ms=_panel_t_min_ms(th_sum, sols, t_max_ms), t_max_ms=t_max_ms, x_ticks_ms=None,
                y_steps=4, show_left_y=True, show_right_y=False, y_left_mode="count", show_timeout_line=False,
                show_legend=False, draw_endpoints=False, target_vertices=max_verts, max_vertices=max_verts,
                curve_css_map=curve_css_map,
            )
        out.append("</svg>\n")
        return "\n".join(out)

    init_verts = min(56, max(12, 1200 // max(1, len(grid_theories) * len(sols))))
    svg_text = psk.tighten_svg_to_budget(_build_svg, init_verts, 10, factor=0.72, max_bytes=MAX_SVG_BYTES)
    validate_svg_document(svg_text)
    return svg_text


def build_synthetic_invariant_dataset(
    n_instances: int = 2400,
    timeout_s: float = DEFAULT_TIMEOUT_S,
) -> dict[str, Any]:
    """Build deterministic 6-solver dual-arch dataset for `< 40 KB` SVG invariant verification."""
    solvers = ["sun_qbe", "sun_qbe_cert", "sun_c0", "z3", "cvc5", "bitwuzla"]
    theories = list(asb.CANONICAL_THEORIES) + ["QF_AX", "QF_ABV", "QF_AUFLIA"]
    speed_factors = {
        "sun_qbe": 0.90,
        "sun_qbe_cert": 1.04,
        "sun_c0": 1.00,
        "z3": 1.35,
        "cvc5": 1.55,
        "bitwuzla": 1.25,
    }
    x64_rows: list[dict[str, Any]] = []
    arm64_rows: list[dict[str, Any]] = []
    timeout_ms = timeout_s * 1000.0
    for i in range(n_instances):
        th = theories[i % len(theories)]
        verdict = "sat" if (i % 2 == 0) else "unsat"
        base_ms = 0.25 * ((i % 97) + 1) * (1.0 + ((i // 97) % 13) * 0.65)
        tx: dict[str, float] = {}
        ta: dict[str, float] = {}
        for s_idx, sol in enumerate(solvers):
            if (i + s_idx * 5) % 19 == 0:
                continue
            t_x = round(min(timeout_ms - 5.0, base_ms * speed_factors[sol] * (1.0 + 0.03 * s_idx)), 3)
            t_a = round(min(timeout_ms - 5.0, t_x * 1.12), 3)
            tx[sol] = t_x
            ta[sol] = t_a
        rid = f"inv_{i:04d}"
        x64_rows.append({"id": rid, "theory": th, "verdict": verdict, "times_ms": tx})
        arm64_rows.append({"id": rid, "theory": th, "verdict": verdict, "times_ms": ta})
    return {
        "x64_rows": x64_rows,
        "arm64_rows": arm64_rows,
        "x64_solvers": solvers,
        "arm64_solvers": solvers,
        "timeout_s": timeout_s,
        "commit": "invariant_chk",
        "suite": "held-out",
        "x64_cpu": DEFAULT_X64_CPU,
        "arm64_cpu": DEFAULT_ARM64_CPU,
    }


def verify_plot_invariants(
    dataset: dict[str, Any], *, mode: str = "overall", proof_summary_line: str = "",
    x64_cpu: str | None = None, arm64_cpu: str | None = None, gm_floor_ms: float = DEFAULT_GM_FLOOR_MS,
) -> tuple[str, dict[str, Any]]:
    """Verify `< 40 KB` SVG byte cap, determinism, labels, and `.csv.xz` `< 1 MB` round-trip."""
    def _render(ds: dict[str, Any]) -> str:
        if mode == "per-theory":
            return render_per_theory_survival_svg(ds, gm_floor_ms=gm_floor_ms)
        return render_overall_survival_svg(ds, proof_summary_line=proof_summary_line, x64_cpu=x64_cpu, arm64_cpu=arm64_cpu, gm_floor_ms=gm_floor_ms)

    def _exp_load(td: Path, ds: dict[str, Any]) -> tuple[dict[str, Any], dict[str, Any]]:
        xz_p, _, mf = export_survival_dataset(
            td, ds, x64_cpu=x64_cpu or str(ds.get("x64_cpu") or DEFAULT_X64_CPU),
            arm64_cpu=arm64_cpu or str(ds.get("arm64_cpu") or DEFAULT_ARM64_CPU), gm_floor_ms=gm_floor_ms,
        )
        return mf, load_exported_dataset(xz_p.read_bytes())

    svg1, mf, info = psk.verify_survival_roundtrip(_render, dataset, _exp_load, require_w_am=(mode == "overall"))
    return svg1, {"invariants_ok": True, "mode": mode, "deterministic": True, "csv_xz_bytes": mf["dataset_bytes"], **info}


def _load_git_show_bytes(git_ref: str, git_rel_path: str, cwd: Path) -> bytes:
    return psk.git_run(cwd, ["show", f"{git_ref}:{git_rel_path}"])


def build_parser() -> argparse.ArgumentParser:
    ap = argparse.ArgumentParser(
        description="Export compressed Sundance survival datasets and render <40KB survival SVGs."
    )
    ap.add_argument(
        "command",
        nargs="?",
        choices=("plot", "export"),
        default="plot",
        help="Subcommand (`plot` or `export`; defaults to `plot`).",
    )
    ap.add_argument("--jsonl", nargs="*", type=Path, default=None, help="sundance_bench_v1 JSONL(s).")
    ap.add_argument("--results-dir", type=Path, default=None, help="Directory with survival.csv.xz.")
    ap.add_argument("--git-ref", default=DEFAULT_GIT_REF, help="Git ref for artifacts lookup.")
    ap.add_argument("--git-path", default=None, help="Directory path inside --git-ref.")
    ap.add_argument("--mode", choices=("overall", "per-theory"), default="overall")
    ap.add_argument("-o", "--output", type=Path, default=None, help="Output SVG path (for `plot`).")
    ap.add_argument("--out-dir", type=Path, default=None, help="Output directory (for `export`).")
    ap.add_argument("--run-tag", default="sundance_dev")
    ap.add_argument("--commit", default="")
    ap.add_argument("--x64-cpu", default=DEFAULT_X64_CPU)
    ap.add_argument("--arm64-cpu", default=DEFAULT_ARM64_CPU)
    ap.add_argument("--gm-floor-ms", type=float, default=DEFAULT_GM_FLOOR_MS)
    ap.add_argument("--svg", type=Path, default=None, help="Existing SVG file to validate with --check-invariants.")
    ap.add_argument(
        "--check-invariants",
        action="store_true",
        help="Verify <40KB dual-arch SVG budget, vertex caps, labels, determinism, and <1MB export round-trip.",
    )
    return ap


def main(argv: Sequence[str] | None = None) -> int:
    raw_argv = list(argv) if argv is not None else sys.argv[1:]
    if raw_argv and raw_argv[0] not in ("plot", "export") and not raw_argv[0].startswith("-h") and raw_argv[0] != "--help":
        raw_argv = ["plot", *raw_argv]
    ap = build_parser()
    args = ap.parse_args(raw_argv)

    if args.svg is not None:
        return psk.handle_svg_invariant_arg(args.svg, args.check_invariants)

    proof_line = ""
    if args.jsonl:
        recs = asb.load_jsonl_records(args.jsonl)
        ds = records_to_arch_dataset(recs)
        rep = asb.analyze_records(recs, gm_floor_ms=args.gm_floor_ms)
        prf = rep["proof_overhead_4stage"]
        if prf["solver_lanes"]:
            ps = prf["by_solver_lane"][prf["solver_lanes"][0]]
            ov = ps["overall"]
            if ov.get("count", 0) > 0:
                proof_line = (
                    f"4-Stage Certified UNSAT (N={ov['count']}, {ps['paired_checker_lane']}): "
                    f"solve={ov['sum_solve_only_ms']:.2f}ms | "
                    f"emit={ov['sum_solve_emit_ms']:.2f}ms ({ov['emit_overhead_pct']:+.1f}%) | "
                    f"check={ov['sum_check_ms']:.2f}ms (+{ov['check_overhead_vs_solve_pct']:.1f}% vs solve, "
                    f"{ov['check_pct_of_total_certified']:.1f}% share) | "
                    f"cert/solve={ov['total_certified_over_solve_only_ratio']:.3f}x"
                )
    elif args.results_dir is not None:
        ds = load_exported_dataset((args.results_dir / "survival.csv.xz").read_bytes())
    elif args.git_path is not None:
        rel = args.git_path.rstrip("/") + "/survival.csv.xz"
        ds = load_exported_dataset(_load_git_show_bytes(args.git_ref, rel, THIS_DIR.parents[1]))
    elif args.check_invariants:
        ds = build_synthetic_invariant_dataset()
    else:
        raise ValueError("Provide --jsonl, --results-dir, --git-path, or --check-invariants")

    if args.command == "export":
        if args.out_dir is None:
            raise ValueError("`export` requires --out-dir")
        xz_p, mf_p, mf = export_survival_dataset(
            args.out_dir,
            ds,
            run_tag=args.run_tag,
            commit=args.commit,
            x64_cpu=args.x64_cpu,
            arm64_cpu=args.arm64_cpu,
            gm_floor_ms=args.gm_floor_ms,
        )
        print(json.dumps({"csv_xz": str(xz_p), "manifest": str(mf_p), "bytes": mf["dataset_bytes"]}))
        return 0

    if args.check_invariants:
        svg, report = verify_plot_invariants(
            ds,
            mode=args.mode,
            proof_summary_line=proof_line,
            x64_cpu=args.x64_cpu,
            arm64_cpu=args.arm64_cpu,
            gm_floor_ms=args.gm_floor_ms,
        )
        if args.output is not None:
            args.output.parent.mkdir(parents=True, exist_ok=True)
            args.output.write_text(svg, encoding="utf-8")
            report["svg"] = str(args.output)
        print(json.dumps(report))
        return 0

    if args.output is None:
        raise ValueError("`plot` requires -o / --output <path.svg>")
    if args.mode == "per-theory":
        svg = render_per_theory_survival_svg(ds, gm_floor_ms=args.gm_floor_ms)
    else:
        svg = render_overall_survival_svg(
            ds,
            proof_summary_line=proof_line,
            x64_cpu=args.x64_cpu,
            arm64_cpu=args.arm64_cpu,
            gm_floor_ms=args.gm_floor_ms,
        )
    args.output.parent.mkdir(parents=True, exist_ok=True)
    args.output.write_text(svg, encoding="utf-8")
    info = validate_svg_document(svg)
    print(json.dumps({"svg": str(args.output), **info}))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
