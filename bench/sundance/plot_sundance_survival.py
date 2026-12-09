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
import hashlib
import io
import json
import lzma
import math
from pathlib import Path
import re
import subprocess
import sys
import tempfile
import xml.etree.ElementTree as ET
from typing import Any, Sequence
from xml.sax.saxutils import escape as xml_escape

sys.dont_write_bytecode = True

THIS_DIR = Path(__file__).resolve().parent
if str(THIS_DIR) not in sys.path:
    sys.path.insert(0, str(THIS_DIR))

import analyze_sundance_bench as asb  # noqa: E402

SVG_NS = "http://www.w3.org/2000/svg"
DEFAULT_X64_CPU = "AMD EPYC Zen 5"
DEFAULT_ARM64_CPU = "Arm Neoverse-V2"
DEFAULT_GIT_REF = "artifacts"
DEFAULT_TIMEOUT_S = 5.0
DEFAULT_GM_FLOOR_MS = 20.0
DEFAULT_TARGET_VERTICES = 280
DEFAULT_MAX_VERTICES = 400
MAX_SVG_BYTES = 40 * 1024 - 1  # strictly < 40 KB (40,959 B)
MAX_DATASET_BYTES = 1000 * 1000 - 1  # strictly < 1 MB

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

_FORBIDDEN_TERM_PATTERNS: tuple[tuple[str, re.Pattern[str]], ...] = (
    ("forbidden-arm-brand", re.compile(r"a" r"xion", re.IGNORECASE)),
    ("forbidden-host-term", re.compile(r"bare[- ]?metal", re.IGNORECASE)),
)
_UNLABELED_RATIO_RE = re.compile(r"(?<![WI-])\b(?:GM|AM)\b")


def validate_style_text(text: str, context: str = "output") -> None:
    """Reject disallowed CPU/hosting terminology in SVG, CSV headers, and manifests."""
    for rule_name, pat in _FORBIDDEN_TERM_PATTERNS:
        m = pat.search(text)
        if m:
            raise ValueError(
                f"Style policy violation ({rule_name}) in {context}: disallowed term {m.group(0)!r}"
            )


def sanitize_cpu_label(raw: str | None, arch: str) -> str:
    """Normalize CPU display labels for x86_64 and aarch64."""
    is_arm = arch in ("arm64", "aarch64")
    default = DEFAULT_ARM64_CPU if is_arm else DEFAULT_X64_CPU
    if not raw or not raw.strip():
        return default
    cleaned = raw.strip()
    validate_style_text(cleaned, context=f"{arch}_cpu")
    low = cleaned.lower()
    if is_arm and ("neoverse" in low or "aarch64" in low or "arm" in low):
        return DEFAULT_ARM64_CPU
    if not is_arm and ("epyc" in low or "zen" in low or "x86" in low or "amd" in low):
        return DEFAULT_X64_CPU
    return cleaned


def normalize_lane_stem(lane: str) -> tuple[str, str]:
    """Split a lane ID like `sun_qbe_x64` into `(arch_key, solver_stem)`."""
    ln = lane.strip()
    if ln.endswith("_x64") or ln.endswith("_x86_64"):
        stem = re.sub(r"_(?:x64|x86_64)$", "", ln)
        return "x64", stem
    if ln.endswith("_arm64") or ln.endswith("_aarch64"):
        stem = re.sub(r"_(?:arm64|aarch64)$", "", ln)
        return "arm64", stem
    return "x64", ln


def validate_svg_document(svg_text: str, max_vertices: int = DEFAULT_MAX_VERTICES) -> dict[str, Any]:
    """Verify XML well-formedness, `< 40 KB` size, opaque background, labels, and vertex cap."""
    validate_style_text(svg_text, context="SVG document")
    root = ET.fromstring(svg_text)

    bg_ok = any(
        el.get("width") == "100%" and el.get("height") == "100%" and el.get("fill") == "#ffffff"
        for el in root.findall(f"{{{SVG_NS}}}rect")
    )
    if not bg_ok:
        raise ValueError("SVG missing opaque #ffffff background rect")

    for text_el in root.iter(f"{{{SVG_NS}}}text"):
        txt = "".join(text_el.itertext())
        if _UNLABELED_RATIO_RE.search(txt):
            raise ValueError(f"Unlabeled GM/AM ratio in SVG text element: {txt!r}")

    curve_vertices: list[int] = []
    for path_el in root.iter(f"{{{SVG_NS}}}path"):
        if path_el.get("data-survival-curve") == "1":
            d = path_el.get("d", "")
            v_cnt = len(re.findall(r"[MLHVmlhv]", d))
            curve_vertices.append(v_cnt)
            if v_cnt > max_vertices:
                raise ValueError(f"Survival curve exceeded vertex cap: {v_cnt} > {max_vertices}")

    svg_bytes = len(svg_text.encode("utf-8"))
    if svg_bytes > MAX_SVG_BYTES:
        raise ValueError(f"SVG exceeds 40 KB budget: {svg_bytes} B > {MAX_SVG_BYTES}")

    return {
        "bytes": svg_bytes,
        "curve_count": len(curve_vertices),
        "curve_vertices": curve_vertices,
        "max_curve_vertices": max(curve_vertices, default=0),
    }


def decimate_step_points(
    sorted_times_ms: Sequence[float],
    max_vertices: int = DEFAULT_TARGET_VERTICES,
) -> list[tuple[float, int]]:
    """Decimate sorted solve times `(t_ms, solved_count)` into `<= max_vertices` step vertices.

    Each step transition normally emits 2 vertices `(t_i, y_prev)` and `(t_i, y_i)`, so we select
    at most `(max_vertices - 2) // 2` representative quantile/log-spaced points while always
    preserving the first and last solved points exactly.
    """
    n = len(sorted_times_ms)
    if n == 0:
        return []
    max_pts = max(2, (max_vertices - 2) // 2)
    if n <= max_pts:
        idxs = list(range(n))
    else:
        # Uniform rank-quantile + log-time hybrid sampling, strictly monotonic and deduplicated.
        picked: set[int] = {0, n - 1}
        for k in range(1, max_pts - 1):
            idx = int(round(k * (n - 1) / (max_pts - 1)))
            picked.add(min(n - 1, max(0, idx)))
        idxs = sorted(picked)

    verts: list[tuple[float, int]] = [(sorted_times_ms[idxs[0]], 0)]
    prev_y = 0
    for idx in idxs:
        t = sorted_times_ms[idx]
        y = idx + 1
        if t > verts[-1][0]:
            verts.append((t, prev_y))
        verts.append((t, y))
        prev_y = y
    return verts


def records_to_arch_dataset(
    records: Sequence[dict[str, Any]],
    include_certified_curve: bool = True,
) -> dict[str, Any]:
    """Organize deduplicated `sundance_bench_v1` records into dual-arch survival structures."""
    deduped = asb._dedup_median_reps(records)
    chk_idx = asb._extract_checker_timings(deduped)

    by_arch: dict[str, dict[str, dict[str, Any]]] = {"x64": {}, "arm64": {}}
    solvers_by_arch: dict[str, list[str]] = {"x64": [], "arm64": []}
    timeout_s = max(
        [DEFAULT_TIMEOUT_S, *(float(r["timeout_s"]) for r in deduped if r.get("timeout_s"))]
    )
    commit = ""
    suite = "dev"

    for r in deduped:
        ln = str(r["lane"])
        if ln.startswith("sun_chk_"):
            continue
        arch_k, stem = normalize_lane_stem(ln)
        if r.get("arch"):
            norm_arch = asb.normalize_arch(r.get("arch"), ln)
            arch_k = "arm64" if norm_arch == "aarch64" else "x64"
        else:
            norm_arch = "aarch64" if arch_k == "arm64" else "x86_64"
        if not commit and r.get("git_sha"):
            commit = str(r["git_sha"])
        if r.get("suite_tier"):
            suite = str(r["suite_tier"])

        inst = asb.canonical_instance_id(r)
        th = asb.canonicalize_theory(str(r.get("theory") or r.get("raw_logic") or "Unknown"))
        v = str(r.get("verdict", "unknown")).lower()
        row = by_arch[arch_k].setdefault(
            inst,
            {"id": inst, "theory": th, "verdict": v, "times_ms": {}},
        )
        if row["verdict"] not in ("sat", "unsat") and v in ("sat", "unsat"):
            row["verdict"] = v

        if stem not in solvers_by_arch[arch_k]:
            solvers_by_arch[arch_k].append(stem)

        solve_val = r.get("solve_ms") if r.get("solve_ms") is not None else r.get("solve_emit_ms")
        if v in ("sat", "unsat") and solve_val is not None:
            t_ms = float(solve_val)
            if t_ms <= timeout_s * 1000.0 + 1e-3:
                row["times_ms"][stem] = t_ms

        # Also add `sun_qbe_cert` (`solve_emit_ms + check_native_ms` on UNSAT, `solve_ms` on SAT)
        # so the survival plot visually shows the tiny gap between raw solving and certified solving!
        if include_certified_curve and stem == "sun_qbe":
            cert_stem = "sun_qbe_cert"
            if cert_stem not in solvers_by_arch[arch_k]:
                solvers_by_arch[arch_k].append(cert_stem)
            if v == "sat":
                cert_sat = (
                    r.get("total_certified_ms")
                    if r.get("total_certified_ms") is not None
                    else (
                        r.get("solve_emit_ms")
                        if r.get("solve_emit_ms") is not None
                        else r.get("solve_ms")
                    )
                )
                if cert_sat is not None and float(cert_sat) <= timeout_s * 1000.0 + 1e-3:
                    row["times_ms"][cert_stem] = float(cert_sat)
            elif v == "unsat" and r.get("check_rc") == 1:
                s_emit = r.get("solve_emit_ms")
                c_ms = chk_idx.get((norm_arch, inst), {}).get("sun_chk_qbe")
                if c_ms is None and r.get("check_native_ms") is not None:
                    c_ms = float(r["check_native_ms"])
                tot_ms: float | None = None
                if s_emit is not None and c_ms is not None:
                    tot_ms = float(s_emit) + float(c_ms)
                elif r.get("total_certified_ms") is not None:
                    tot_ms = float(r["total_certified_ms"])
                if tot_ms is not None and tot_ms <= timeout_s * 1000.0 + 1e-3:
                    row["times_ms"][cert_stem] = tot_ms

    return {
        "x64_rows": list(by_arch["x64"].values()),
        "arm64_rows": list(by_arch["arm64"].values()),
        "x64_solvers": solvers_by_arch["x64"],
        "arm64_solvers": solvers_by_arch["arm64"],
        "timeout_s": timeout_s,
        "commit": commit,
        "suite": suite,
    }


def compute_arch_summary(
    rows: Sequence[dict[str, Any]],
    solvers: Sequence[str],
    timeout_s: float,
    gm_floor_ms: float = DEFAULT_GM_FLOOR_MS,
) -> dict[str, dict[str, Any]]:
    """Compute solved count, PAR-2, `W-GM`, `W-AM`, and sorted solve times (ms) per solver stem."""
    if not rows or not solvers:
        return {}
    ref = "sun_c0" if "sun_c0" in solvers else solvers[0]
    n = len(rows)
    timeout_ms = timeout_s * 1000.0
    out: dict[str, dict[str, Any]] = {}

    for s in solvers:
        times_ms: list[float] = []
        par2_s = 0.0
        pairs: list[tuple[float, float]] = []
        for r in rows:
            t = r["times_ms"].get(s)
            if t is not None and t <= timeout_ms + 1e-3:
                clamped_t = min(timeout_ms, max(0.001, float(t)))
                times_ms.append(clamped_t)
                par2_s += clamped_t / 1000.0
                rt = r["times_ms"].get(ref)
                if rt is not None and rt <= timeout_ms + 1e-3:
                    pairs.append((clamped_t, min(timeout_ms, max(0.001, float(rt)))))
            else:
                par2_s += 2.0 * timeout_s
        times_ms.sort()
        w_gm = 1.0 if s == ref else asb._geomean_ratios(pairs, gm_floor_ms)
        sum_a = sum(a for a, _ in pairs)
        sum_b = sum(b for _, b in pairs)
        w_am = 1.0 if s == ref else ((sum_a / sum_b) if sum_b > 0.0 else None)
        out[s] = {
            "n_total": n,
            "solved": len(times_ms),
            "par2_s": round(par2_s / n, 4),
            "ref": ref,
            "w_gm": round(w_gm, 3) if w_gm is not None else None,
            "w_am": round(w_am, 3) if w_am is not None else None,
            "times_ms": times_ms,
        }
    return out


def export_survival_dataset(
    out_dir: Path,
    dataset: dict[str, Any],
    *,
    run_tag: str = "sundance_dev",
    commit: str = "",
    x64_cpu: str = DEFAULT_X64_CPU,
    arm64_cpu: str = DEFAULT_ARM64_CPU,
    filename: str = "survival.csv.xz",
    gm_floor_ms: float = DEFAULT_GM_FLOOR_MS,
) -> tuple[Path, Path, dict[str, Any]]:
    """Export integer-microsecond `.csv.xz` (`< 1 MB`) + `manifest.json` for `artifacts`."""
    x64_cpu = sanitize_cpu_label(x64_cpu, "x64")
    arm64_cpu = sanitize_cpu_label(arm64_cpu, "arm64")
    validate_style_text(run_tag, "run_tag")
    suite = str(dataset.get("suite") or "dev")
    validate_style_text(suite, "suite")
    eff_commit = commit or str(dataset.get("commit") or "")
    if eff_commit:
        validate_style_text(eff_commit, "commit")
    if not filename.endswith(".csv.xz"):
        raise ValueError(f"Dataset filename must end with .csv.xz, got {filename!r}")

    x64_rows: list[dict[str, Any]] = dataset.get("x64_rows") or []
    arm64_rows: list[dict[str, Any]] = dataset.get("arm64_rows") or []
    x64_sols: list[str] = dataset.get("x64_solvers") or []
    arm64_sols: list[str] = dataset.get("arm64_solvers") or []
    timeout_s = float(dataset.get("timeout_s") or DEFAULT_TIMEOUT_S)

    by_id: dict[str, dict[str, Any]] = {}
    ordered_ids: list[str] = []
    for arch_k, rows in (("x64", x64_rows), ("arm64", arm64_rows)):
        for row in rows:
            rid = row["id"]
            if rid not in by_id:
                by_id[rid] = {
                    "id": rid,
                    "theory": row.get("theory", "Prop"),
                    "verdict": row.get("verdict", "unknown"),
                    "x64": {},
                    "arm64": {},
                }
                ordered_ids.append(rid)
            by_id[rid][arch_k] = dict(row["times_ms"])

    if not ordered_ids:
        raise ValueError("Cannot export empty Sundance survival dataset")

    csv_buf = io.StringIO()
    hdrs = [
        "# leanqbe-sundance-survival v1",
        f"# run_tag: {run_tag}",
        f"# commit: {eff_commit}",
        f"# suite: {suite}",
        f"# timeout_s: {timeout_s:g}",
        "# time_unit: us",
        f"# x64_cpu: {x64_cpu}",
        f"# arm64_cpu: {arm64_cpu}",
    ]
    for h in hdrs:
        validate_style_text(h, "CSV header")
        csv_buf.write(h + "\n")

    cols = ["id", "theory", "verdict"]
    cols.extend(f"x64_{s}_us" for s in x64_sols)
    cols.extend(f"arm64_{s}_us" for s in arm64_sols)
    writer = csv.writer(csv_buf, lineterminator="\n")
    writer.writerow(cols)
    for rid in ordered_ids:
        rec = by_id[rid]
        row_out = [rec["id"], rec["theory"], rec["verdict"]]
        for s in x64_sols:
            v = rec["x64"].get(s)
            row_out.append("" if v is None else str(max(1, int(round(v * 1000.0)))))
        for s in arm64_sols:
            v = rec["arm64"].get(s)
            row_out.append("" if v is None else str(max(1, int(round(v * 1000.0)))))
        writer.writerow(row_out)

    csv_bytes = csv_buf.getvalue().encode("utf-8")
    xz_bytes = lzma.compress(csv_bytes, preset=9, check=lzma.CHECK_CRC64)
    if len(xz_bytes) > MAX_DATASET_BYTES:
        raise ValueError(f"Compressed dataset exceeds 1 MB cap: {len(xz_bytes)} B")

    summary: dict[str, Any] = {}
    if x64_rows and x64_sols:
        st = compute_arch_summary(x64_rows, x64_sols, timeout_s, gm_floor_ms)
        summary["x64"] = {s: {k: v for k, v in d.items() if k != "times_ms"} for s, d in st.items()}
    if arm64_rows and arm64_sols:
        st = compute_arch_summary(arm64_rows, arm64_sols, timeout_s, gm_floor_ms)
        summary["arm64"] = {s: {k: v for k, v in d.items() if k != "times_ms"} for s, d in st.items()}

    manifest = {
        "schema": "sundance_survival_manifest_v1",
        "run_tag": run_tag,
        "commit": eff_commit,
        "suite": suite,
        "dataset_file": filename,
        "dataset_sha256": hashlib.sha256(xz_bytes).hexdigest(),
        "dataset_bytes": len(xz_bytes),
        "row_count": len(ordered_ids),
        "timeout_s": timeout_s,
        "gm_floor_ms": gm_floor_ms,
        "hosts": {
            **({"x64": {"arch": "x86_64", "cpu_label": x64_cpu}} if x64_rows else {}),
            **({"arm64": {"arch": "aarch64", "cpu_label": arm64_cpu}} if arm64_rows else {}),
        },
        "x64_solvers": x64_sols,
        "arm64_solvers": arm64_sols,
        "summary": summary,
    }
    manifest_str = json.dumps(manifest, indent=2) + "\n"
    validate_style_text(manifest_str, "manifest.json")

    out_dir.mkdir(parents=True, exist_ok=True)
    xz_path = out_dir / filename
    manifest_path = out_dir / "manifest.json"
    xz_path.write_bytes(xz_bytes)
    manifest_path.write_text(manifest_str, encoding="utf-8")
    return xz_path, manifest_path, manifest


def load_exported_dataset(csv_xz_bytes: bytes) -> dict[str, Any]:
    """Parse an exported `survival.csv.xz` payload back into an arch dataset."""
    txt = lzma.decompress(csv_xz_bytes).decode("utf-8")
    meta: dict[str, str] = {}
    body: list[str] = []
    for ln in txt.splitlines():
        if ln.startswith("#"):
            if ":" in ln:
                k, v = ln[1:].split(":", 1)
                meta[k.strip()] = v.strip()
        elif ln.strip():
            body.append(ln)
    reader = csv.DictReader(io.StringIO("\n".join(body)))
    fnames = reader.fieldnames or []
    unit_scale = 0.001 if meta.get("time_unit") == "us" else 1.0

    x64_sols = [c[4:-3] for c in fnames if c.startswith("x64_") and (c.endswith("_us") or c.endswith("_ms"))]
    arm64_sols = [c[6:-3] for c in fnames if c.startswith("arm64_") and (c.endswith("_us") or c.endswith("_ms"))]
    sfx = "_us" if meta.get("time_unit") == "us" else "_ms"

    x64_rows: list[dict[str, Any]] = []
    arm64_rows: list[dict[str, Any]] = []
    for row in reader:
        rid = row.get("id") or row.get("sha12") or ""
        raw_th = row.get("theory") or row.get("logic") or "Prop"
        base = {
            "id": rid,
            "theory": asb.canonicalize_theory(raw_th),
            "verdict": row.get("verdict", "unknown"),
        }
        if x64_sols:
            tm = {
                s: float(row[f"x64_{s}{sfx}"]) * unit_scale
                for s in x64_sols
                if row.get(f"x64_{s}{sfx}", "").strip()
            }
            x64_rows.append({**base, "times_ms": tm})
        if arm64_sols:
            tm = {
                s: float(row[f"arm64_{s}{sfx}"]) * unit_scale
                for s in arm64_sols
                if row.get(f"arm64_{s}{sfx}", "").strip()
            }
            arm64_rows.append({**base, "times_ms": tm})

    return {
        "x64_rows": x64_rows,
        "arm64_rows": arm64_rows,
        "x64_solvers": x64_sols,
        "arm64_solvers": arm64_sols,
        "timeout_s": float(meta.get("timeout_s") or DEFAULT_TIMEOUT_S),
        "commit": meta.get("commit", ""),
        "suite": meta.get("suite", "dev"),
        "x64_cpu": meta.get("x64_cpu", DEFAULT_X64_CPU),
        "arm64_cpu": meta.get("arm64_cpu", DEFAULT_ARM64_CPU),
    }


def _style_for(stem: str, idx: int) -> dict[str, str]:
    if stem in OKABE_ITO_STYLES:
        return OKABE_ITO_STYLES[stem]
    return {
        "label": stem,
        "color": FALLBACK_COLORS[idx % len(FALLBACK_COLORS)],
        "dash": FALLBACK_DASHES[idx % len(FALLBACK_DASHES)],
    }


def _render_panel_svg(
    out: list[str],
    px: float,
    py: float,
    pw: float,
    ph: float,
    title: str,
    rows: Sequence[dict[str, Any]],
    solvers: Sequence[str],
    timeout_s: float,
    *,
    max_vertices: int = DEFAULT_TARGET_VERTICES,
    show_legend: bool = True,
    compact: bool = False,
    gm_floor_ms: float = DEFAULT_GM_FLOOR_MS,
) -> None:
    """Render one log-x survival curve panel into `out` SVG element strings."""
    summary = compute_arch_summary(rows, solvers, timeout_s, gm_floor_ms=gm_floor_ms)
    n_total = max(1, len(rows))
    t_max_ms = max(10.0, timeout_s * 1000.0)
    all_t = [t for s in solvers for t in summary.get(s, {}).get("times_ms", [])]
    t_min_ms = 0.05 if (all_t and min(all_t) < 1.0) else 1.0
    if t_min_ms >= t_max_ms:
        t_min_ms = t_max_ms / 100.0
    log_min = math.log10(t_min_ms)
    log_max = math.log10(t_max_ms)

    def x_of(t_ms: float) -> float:
        clamped = min(t_max_ms, max(t_min_ms, t_ms))
        return px + pw * (math.log10(clamped) - log_min) / (log_max - log_min)

    def y_of(cnt: float) -> float:
        return py + ph - ph * (min(float(n_total), max(0.0, cnt)) / float(n_total))

    out.append(
        f'<rect x="{px:.1f}" y="{py:.1f}" width="{pw:.1f}" height="{ph:.1f}" '
        f'fill="#f9fafb" stroke="#cbd5e1" stroke-width="1"/>'
    )
    title_fs = 11 if compact else 13
    out.append(
        f'<text x="{px + pw / 2:.1f}" y="{py - 7:.1f}" text-anchor="middle" '
        f'font-size="{title_fs}" font-weight="600" fill="#0f172a">{xml_escape(title)}</text>'
    )

    # Horizontal y-grid & labels
    y_steps = 4 if compact else 5
    lbl_fs = 9 if compact else 10
    for k in range(y_steps + 1):
        val = int(round(n_total * k / y_steps))
        yy = y_of(val)
        out.append(
            f'<line x1="{px:.1f}" y1="{yy:.1f}" x2="{px + pw:.1f}" y2="{yy:.1f}" '
            f'stroke="#e2e8f0" stroke-width="0.8"/>'
        )
        out.append(
            f'<text x="{px - 5:.1f}" y="{yy + 3:.1f}" text-anchor="end" '
            f'font-size="{lbl_fs}" fill="#334155">{val}</text>'
        )

    # Vertical log10 x-grid & labels
    exp_lo = int(math.ceil(log_min))
    exp_hi = int(math.floor(log_max))
    for e in range(exp_lo, exp_hi + 1):
        t_tick = 10.0 ** e
        xx = x_of(t_tick)
        out.append(
            f'<line x1="{xx:.1f}" y1="{py:.1f}" x2="{xx:.1f}" y2="{py + ph:.1f}" '
            f'stroke="#e2e8f0" stroke-width="0.8"/>'
        )
        lbl = f"{t_tick:g}ms" if t_tick < 1000.0 else f"{t_tick / 1000.0:g}s"
        out.append(
            f'<text x="{xx:.1f}" y="{py + ph + (13 if compact else 15):.1f}" '
            f'text-anchor="middle" font-size="{lbl_fs}" fill="#334155">{lbl}</text>'
        )

    # Survival step paths
    lw = 1.6 if compact else 2.1
    for idx, s in enumerate(solvers):
        st = summary.get(s)
        if not st or not st["times_ms"]:
            continue
        sty = _style_for(s, idx)
        verts = decimate_step_points(st["times_ms"], max_vertices=max_vertices)
        # Extend horizontal tail to right edge at final solved count
        if verts[-1][0] < t_max_ms and len(verts) < DEFAULT_MAX_VERTICES:
            verts.append((t_max_ms, verts[-1][1]))
        cmds = [f"M{x_of(verts[0][0]):.1f},{y_of(verts[0][1]):.1f}"]
        for tm, cnt in verts[1:]:
            cmds.append(f"L{x_of(tm):.1f},{y_of(cnt):.1f}")
        dash_attr = f' stroke-dasharray="{sty["dash"]}"' if sty["dash"] else ""
        out.append(
            f'<path data-survival-curve="1" data-solver="{xml_escape(s)}" '
            f'd="{"".join(cmds)}" fill="none" stroke="{sty["color"]}" '
            f'stroke-width="{lw}"{dash_attr}/>'
        )

    if show_legend and solvers:
        lx = px + 10.0
        ly = py + 10.0
        row_h = 15.0
        box_h = 8.0 + row_h * len(solvers)
        box_w = min(pw - 20.0, 325.0)
        out.append(
            f'<rect x="{lx:.1f}" y="{ly:.1f}" width="{box_w:.1f}" height="{box_h:.1f}" '
            f'rx="3" fill="#ffffff" fill-opacity="0.93" stroke="#cbd5e1" stroke-width="0.8"/>'
        )
        for idx, s in enumerate(solvers):
            st = summary.get(s, {"solved": 0, "n_total": n_total, "w_gm": None, "w_am": None, "par2_s": 0.0})
            sty = _style_for(s, idx)
            ry = ly + 13.0 + idx * row_h
            dash_attr = f' stroke-dasharray="{sty["dash"]}"' if sty["dash"] else ""
            out.append(
                f'<line x1="{lx + 6:.1f}" y1="{ry - 3.5:.1f}" x2="{lx + 24:.1f}" '
                f'y2="{ry - 3.5:.1f}" stroke="{sty["color"]}" stroke-width="2.1"{dash_attr}/>'
            )
            wgm_txt = f"W-GM {st['w_gm']:.2f}x" if st.get("w_gm") is not None else "W-GM n/a"
            wam_txt = f"W-AM {st['w_am']:.2f}x" if st.get("w_am") is not None else "W-AM n/a"
            txt = f"{sty['label']}: {st['solved']}/{st['n_total']} ({wgm_txt}, {wam_txt})"
            out.append(
                f'<text x="{lx + 29:.1f}" y="{ry:.1f}" font-size="9.5" fill="#0f172a">'
                f"{xml_escape(txt)}</text>"
            )


def render_overall_survival_svg(
    dataset: dict[str, Any],
    *,
    proof_summary_line: str = "",
    x64_cpu: str | None = None,
    arm64_cpu: str | None = None,
    gm_floor_ms: float = DEFAULT_GM_FLOOR_MS,
) -> str:
    """Render `< 40 KB` overall dual-arch (or single-arch) Sundance survival SVG."""
    x64_rows = dataset.get("x64_rows") or []
    arm64_rows = dataset.get("arm64_rows") or []
    x64_sols = dataset.get("x64_solvers") or []
    arm64_sols = dataset.get("arm64_solvers") or []
    timeout_s = float(dataset.get("timeout_s") or DEFAULT_TIMEOUT_S)
    suite = str(dataset.get("suite") or "dev")
    commit = str(dataset.get("commit") or "")
    x_lbl = sanitize_cpu_label(x64_cpu or dataset.get("x64_cpu"), "x64")
    a_lbl = sanitize_cpu_label(arm64_cpu or dataset.get("arm64_cpu"), "arm64")

    panels: list[tuple[str, list[dict[str, Any]], list[str]]] = []
    if x64_rows and x64_sols:
        panels.append((f"x86_64 ({x_lbl}, N={len(x64_rows)})", x64_rows, x64_sols))
    if arm64_rows and arm64_sols:
        panels.append((f"AArch64 ({a_lbl}, N={len(arm64_rows)})", arm64_rows, arm64_sols))
    if not panels:
        raise ValueError("No solver rows available to plot")

    dual = len(panels) == 2
    width = 960 if dual else 640
    height = 440 if proof_summary_line else 415
    hdr = f"Sundance SMT Survival ({suite}, timeout={timeout_s:g}s" + (f", {commit[:9]})" if commit else ")")
    if proof_summary_line:
        validate_style_text(proof_summary_line, "proof_summary_line")

    def _build_svg(max_verts: int) -> str:
        out = [
            f'<svg xmlns="{SVG_NS}" viewBox="0 0 {width} {height}" width="{width}" height="{height}" '
            f'font-family="DejaVu Sans, Arial, sans-serif">',
            '<rect width="100%" height="100%" fill="#ffffff"/>',
            f'<text x="{width / 2:.1f}" y="24" text-anchor="middle" font-size="14.5" '
            f'font-weight="700" fill="#0f172a">{xml_escape(hdr)}</text>',
        ]
        if dual:
            _render_panel_svg(
                out, 58.0, 56.0, 405.0, 305.0, panels[0][0], panels[0][1], panels[0][2], timeout_s,
                max_vertices=max_verts, gm_floor_ms=gm_floor_ms,
            )
            _render_panel_svg(
                out, 528.0, 56.0, 405.0, 305.0, panels[1][0], panels[1][1], panels[1][2], timeout_s,
                max_vertices=max_verts, gm_floor_ms=gm_floor_ms,
            )
        else:
            _render_panel_svg(
                out, 64.0, 56.0, 545.0, 305.0, panels[0][0], panels[0][1], panels[0][2], timeout_s,
                max_vertices=max_verts, gm_floor_ms=gm_floor_ms,
            )

        out.append(
            f'<text x="{width / 2:.1f}" y="394" text-anchor="middle" font-size="10.5" fill="#334155">'
            f"Wall-clock solve time (log scale; W-GM floor={gm_floor_ms:g}ms) vs instances solved</text>"
        )
        if proof_summary_line:
            out.append(
                f'<text x="{width / 2:.1f}" y="418" text-anchor="middle" font-size="10" '
                f'font-weight="600" fill="#0f172a">{xml_escape(proof_summary_line)}</text>'
            )
        out.append("</svg>\n")
        return "\n".join(out)

    curve_cnt = sum(len(s) for _, _, s in panels)
    max_verts = (
        DEFAULT_TARGET_VERTICES
        if curve_cnt <= 6
        else min(DEFAULT_TARGET_VERTICES, max(36, 2200 // max(1, curve_cnt)))
    )
    while True:
        svg_text = _build_svg(max_verts)
        if len(svg_text.encode("utf-8")) <= MAX_SVG_BYTES or max_verts <= 12:
            break
        max_verts = max(12, int(max_verts * 0.72))
    validate_svg_document(svg_text)
    return svg_text


def render_per_theory_survival_svg(
    dataset: dict[str, Any],
    *,
    arch: str = "x64",
    gm_floor_ms: float = DEFAULT_GM_FLOOR_MS,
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
    suite = str(dataset.get("suite") or "dev")

    width = 980
    ov_sum = compute_arch_summary(rows, sols, timeout_s, gm_floor_ms=gm_floor_ms)
    leg_items: list[tuple[float, float, str, dict[str, str], str]] = []
    leg_x, leg_y, max_x = 45.0, 36.5, width - 36.0
    for idx, s in enumerate(sols):
        sty = _style_for(s, idx)
        st = ov_sum.get(s, {})
        wgm = f"W-GM {st['w_gm']:.2f}x" if st.get("w_gm") is not None else "W-GM n/a"
        lbl = f"{sty['label']} ({st.get('solved', 0)}/{len(rows)}, {wgm})"
        item_w = 25.0 + len(lbl) * 5.6 + 16.0
        if leg_x > 45.0 and leg_x + item_w > max_x:
            leg_x = 45.0
            leg_y += 16.0
        dash_attr = f' stroke-dasharray="{sty["dash"]}"' if sty["dash"] else ""
        leg_items.append((leg_x, leg_y, lbl, sty, dash_attr))
        leg_x += item_w

    present_set = {str(r.get("theory", "")) for r in rows}
    grid_theories = list(asb.CANONICAL_THEORIES)
    for th in asb.ARCHIVE_THEORIES:
        if th not in grid_theories and th in present_set:
            grid_theories.append(th)

    extra_y = max(0.0, leg_y - 36.5)
    pw, ph = 195.0, 165.0
    x0, y0 = 46.0, 68.0 + extra_y
    dx, dy = 236.0, 212.0
    n_rows = max(2, (len(grid_theories) + 3) // 4)
    height = int(round(500 + extra_y + (n_rows - 2) * dy))

    def _build_svg(max_verts: int) -> str:
        out = [
            f'<svg xmlns="{SVG_NS}" viewBox="0 0 {width} {height}" width="{width}" height="{height}" '
            f'font-family="DejaVu Sans, Arial, sans-serif">',
            '<rect width="100%" height="100%" fill="#ffffff"/>',
            f'<text x="{width / 2:.1f}" y="22" text-anchor="middle" font-size="14" '
            f'font-weight="700" fill="#0f172a">'
            f"{xml_escape(f'Sundance {len(grid_theories)}-Theory Survival Grid ({cpu_lbl}, {suite}, timeout={timeout_s:g}s)')}</text>",
        ]
        for lx, ly, lbl, sty, dash_attr in leg_items:
            out.append(
                f'<line x1="{lx:.1f}" y1="{ly:.1f}" x2="{lx + 20:.1f}" y2="{ly:.1f}" '
                f'stroke="{sty["color"]}" stroke-width="2.1"{dash_attr}/>'
            )
            out.append(
                f'<text x="{lx + 25:.1f}" y="{ly + 3.5:.1f}" font-size="9.5" fill="#0f172a">'
                f"{xml_escape(lbl)}</text>"
            )
        for idx, th in enumerate(grid_theories):
            col = idx % 4
            row_i = idx // 4
            px = x0 + col * dx
            py = y0 + row_i * dy
            th_rows = [r for r in rows if r.get("theory") == th]
            if not th_rows:
                th_rows = [{"id": f"empty_{th}", "theory": th, "verdict": "unknown", "times_ms": {}}]
                n_disp = 0
            else:
                n_disp = len(th_rows)
            _render_panel_svg(
                out,
                px,
                py,
                pw,
                ph,
                f"{th} (N={n_disp})",
                th_rows,
                sols,
                timeout_s,
                max_vertices=max_verts,
                show_legend=False,
                compact=True,
                gm_floor_ms=gm_floor_ms,
            )
        out.append("</svg>\n")
        return "\n".join(out)

    # Grid of canonical Sundance theories (adaptive vertex cap + decimation keeps < 40 KB)
    max_verts = min(56, max(12, 1200 // max(1, len(grid_theories) * len(sols))))
    while True:
        svg_text = _build_svg(max_verts)
        if len(svg_text.encode("utf-8")) <= MAX_SVG_BYTES or max_verts <= 10:
            break
        max_verts = max(10, int(max_verts * 0.72))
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
    dataset: dict[str, Any],
    *,
    mode: str = "overall",
    proof_summary_line: str = "",
    x64_cpu: str | None = None,
    arm64_cpu: str | None = None,
    gm_floor_ms: float = DEFAULT_GM_FLOOR_MS,
) -> tuple[str, dict[str, Any]]:
    """Verify `< 40 KB` SVG byte cap, determinism, labels, and `.csv.xz` `< 1 MB` round-trip."""
    if mode == "per-theory":
        svg1 = render_per_theory_survival_svg(dataset, gm_floor_ms=gm_floor_ms)
        svg2 = render_per_theory_survival_svg(dataset, gm_floor_ms=gm_floor_ms)
    else:
        svg1 = render_overall_survival_svg(
            dataset,
            proof_summary_line=proof_summary_line,
            x64_cpu=x64_cpu,
            arm64_cpu=arm64_cpu,
            gm_floor_ms=gm_floor_ms,
        )
        svg2 = render_overall_survival_svg(
            dataset,
            proof_summary_line=proof_summary_line,
            x64_cpu=x64_cpu,
            arm64_cpu=arm64_cpu,
            gm_floor_ms=gm_floor_ms,
        )
    if svg1 != svg2:
        raise AssertionError("Non-deterministic SVG output across identical renders")
    info = validate_svg_document(svg1)
    if "W-GM" not in svg1:
        raise AssertionError("SVG missing explicit W-GM ratio label")
    if mode == "overall" and "W-AM" not in svg1:
        raise AssertionError("Overall SVG missing explicit W-AM ratio label")

    with tempfile.TemporaryDirectory() as td:
        xz_p, _, mf = export_survival_dataset(
            Path(td),
            dataset,
            x64_cpu=x64_cpu or str(dataset.get("x64_cpu") or DEFAULT_X64_CPU),
            arm64_cpu=arm64_cpu or str(dataset.get("arm64_cpu") or DEFAULT_ARM64_CPU),
            gm_floor_ms=gm_floor_ms,
        )
        ds_rt = load_exported_dataset(xz_p.read_bytes())
        rt_svg = (
            render_per_theory_survival_svg(ds_rt, gm_floor_ms=gm_floor_ms)
            if mode == "per-theory"
            else render_overall_survival_svg(
                ds_rt,
                proof_summary_line=proof_summary_line,
                x64_cpu=x64_cpu,
                arm64_cpu=arm64_cpu,
                gm_floor_ms=gm_floor_ms,
            )
        )
        validate_svg_document(rt_svg)

    return svg1, {
        "invariants_ok": True,
        "mode": mode,
        "deterministic": True,
        "csv_xz_bytes": mf["dataset_bytes"],
        **info,
    }


def _load_git_show_bytes(git_ref: str, git_rel_path: str, cwd: Path) -> bytes:
    proc = subprocess.run(
        ["git", "show", f"{git_ref}:{git_rel_path}"],
        cwd=str(cwd),
        capture_output=True,
        check=False,
    )
    if proc.returncode != 0:
        raise RuntimeError(
            f"git show {git_ref}:{git_rel_path} failed: {proc.stderr.decode('utf-8', 'replace')}"
        )
    return proc.stdout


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
        if not args.check_invariants:
            raise ValueError("--svg is only supported together with --check-invariants")
        info = validate_svg_document(args.svg.read_text(encoding="utf-8"))
        print(json.dumps({"svg": str(args.svg), "invariants_ok": True, **info}))
        return 0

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
