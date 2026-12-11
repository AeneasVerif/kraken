#!/usr/bin/env python3
"""Reproducible dual-architecture Kissat survival curve exporter and SVG plotter.

Separates large per-instance timing datasets (`artifacts` branch) from lightweight
checked-in plotting code and compact `< 40 KB` SVGs (`leanqbe/main`):

  1. Export compact `.csv.xz` (integer milliseconds + `#` metadata header) and
     `manifest.json` from DevRez `results.json`, `results.csv`, or combined CSVs:
       python3 bench/kissat/plot_dual_arch_survival.py export \\
         --x64 path/to/x86_64/stage1/results.json \\
         --arm64 path/to/aarch64/stage1/results.json \\
         --run-tag gate_g4_stage1 --commit <sha> \\
         --out-dir /tmp/results/gate_g4_stage1

  2. Plot a decimated `< 40 KB` dual-arch SVG directly from `artifacts` via `git show`
     (without checking out the `artifacts` branch), from `--results-dir`, or from
     explicit `--csv` / `--x64` / `--arm64` inputs:
       python3 bench/kissat/plot_dual_arch_survival.py plot \\
         --git-ref artifacts --git-path bench/results/gate_g4_stage1 \\
         -o /tmp/kissat_dual_arch_survival.svg

       python3 bench/kissat/plot_dual_arch_survival.py \\
         --results-dir /tmp/results/gate_g4_stage1 \\
         -o /tmp/kissat_dual_arch_survival.svg
"""
from __future__ import annotations

import argparse
import csv
import gzip
import hashlib
import io
import json
import math
import re
import sys
from pathlib import Path
from typing import Any, Iterable, Sequence

import matplotlib

matplotlib.use("Agg")
import matplotlib.pyplot as plt
import matplotlib.ticker as mticker
import numpy as np

SCRIPTS_PERF_DIR = Path(__file__).resolve().parents[2] / "scripts" / "perf"
if str(SCRIPTS_PERF_DIR) not in sys.path:
    sys.path.insert(0, str(SCRIPTS_PERF_DIR))

import plot_survival_kit as psk  # noqa: E402
from plot_survival_kit import (  # noqa: E402
    DEFAULT_ARM64_CPU,
    DEFAULT_GIT_REF,
    DEFAULT_GM_FLOOR_MS,
    DEFAULT_MAX_VERTICES,
    DEFAULT_TARGET_VERTICES,
    DEFAULT_X64_CPU,
    MAX_DATASET_BYTES,
    MAX_SVG_BYTES,
    compact_path_d,
    compact_svg_text,
    encode_polyline,
    fmt1,
    parse_solver_labels,
    parse_solver_map,
    rdp,
    sanitize_cpu_label,
    validate_style_text,
)

# Deterministic, lightweight text SVG output across runs.
plt.rcParams["svg.fonttype"] = "none"
plt.rcParams["svg.hashsalt"] = "leanqbe-kissat-survival"
plt.rcParams["font.family"] = "DejaVu Sans"

DEFAULT_TIMEOUT_S = 30.0
X_MIN_S = 0.010

# Okabe-Ito colorblind-safe palette with distinct line styles.
CANONICAL_STYLES: dict[str, dict[str, Any]] = {
    "c1": dict(
        label="C1 (Upstream, clang -O3)",
        color="#111827",
        linestyle="-",
        linewidth=2.3,
        zorder=5,
    ),
    "c0direct": dict(
        label="C0-direct (clang -O3)",
        color="#0072B2",
        linestyle="--",
        linewidth=2.1,
        zorder=4,
    ),
    "c3b": dict(
        label="C3b (IR -> clang++ -O3)",
        color="#009E73",
        linestyle="-.",
        linewidth=2.1,
        zorder=3,
    ),
    "c4": dict(
        label="C4 (LeanQbe verified)",
        color="#D55E00",
        linestyle="-",
        linewidth=2.3,
        zorder=6,
    ),
    "c4_g4_full": dict(
        label="C4 G4 (LeanQbe verified)",
        color="#D55E00",
        linestyle="-",
        linewidth=2.3,
        zorder=6,
    ),
    "c4_g3": dict(
        label="C4 G3 (LeanQbe verified)",
        color="#CC79A7",
        linestyle=":",
        linewidth=2.0,
        zorder=4,
    ),
    "c4_g4_w62_pasm": dict(
        label="C4 G4+PASM (LeanQbe)",
        color="#E69F00",
        linestyle=(0, (3, 1.5)),
        linewidth=2.0,
        zorder=5,
    ),
    "fi": dict(
        label="Pack64VM (Pure Lean)",
        color="#CC79A7",
        linestyle="-.",
        linewidth=2.2,
        zorder=5,
    ),
}
CANONICAL_SOLVER_ORDER = ("c1", "c0direct", "c3b", "c4", "c4_g4_full", "c4_g3", "fi")
FALLBACK_PALETTE = ("#CC79A7", "#E69F00", "#56B4E9", "#6B7280", "#7C3AED", "#B91C1C")
FALLBACK_LINESTYLES = (":", "--", "-.", (0, (3, 1.5)), "-")
_DUAL_CSV_COL_PAT = re.compile(r"^(x64|arm64)_(.+)_(ms|s)$")


def validate_svg_document(svg_text: str, max_vertices: int = DEFAULT_MAX_VERTICES) -> dict[str, Any]:
    """Validate XML well-formedness, size, ratio labels, forbidden terms, and curve vertices."""
    if len(svg_text.encode("utf-8")) > MAX_SVG_BYTES:
        raise ValueError(f"SVG exceeds 40 KB budget: {len(svg_text.encode('utf-8'))} bytes > {MAX_SVG_BYTES}")
    return psk.validate_svg_document(
        svg_text, max_vertices=max_vertices, require_white_bg=False, style_context="SVG output"
    )


_norm_arch = psk.norm_arch_short
_open_text_maybe_xz = psk.open_text_maybe_xz
_parse_bool = psk.parse_bool
_split_csv_comments_and_body = psk.split_csv_comments_and_body
_dedup_rounded = psk.dedup_rounded
_git_run = psk.git_run
load_from_git_ref = lambda git_ref, git_path, git_repo: (
    lambda s, _c, mf: (mf, s[0])
)(*psk.load_from_git_ref(git_ref, git_path, git_repo, split=False))
load_from_results_dir = lambda results_dir: (
    lambda s, _c, mf: (mf, s[0])
)(*psk.load_from_results_dir(results_dir, split=False))
_filter_solvers = psk.filter_keys


def order_solvers(solvers: Iterable[str]) -> list[str]:
    return psk.order_keys(solvers, CANONICAL_SOLVER_ORDER)


def style_for_solver(key: str, idx: int, label_overrides: dict[str, str] | None = None) -> dict[str, Any]:
    return psk.style_for_key(
        key, idx, CANONICAL_STYLES, fallback_palette=FALLBACK_PALETTE, fallback_styles=FALLBACK_LINESTYLES,
        style_field="linestyle", default_width=2.0, base_zorder=3, zorder_mod=4,
        label_overrides=label_overrides, context_prefix="solver style label",
    )


def _remap_solver_key(raw: str, arch: str, global_map: dict[str, str], arch_map: dict[str, dict[str, str]]) -> str:
    return psk.remap_key(raw, arch, global_map, arch_map)


def _parse_time_ms(raw: str | None, unit: str, timeout_s: float) -> int | None:
    res = psk.parse_time_ms(raw, unit, timeout_s * 1000.0, round_int=True)
    return int(res) if res is not None else None


def _solved_ms_from_json_entry(
    entry: dict[str, Any], timeout_s: float, metric: str = "wall_ms"
) -> int | None:
    if not entry or entry.get("status") not in (10, 20):
        return None
    if (
        not entry.get("verdict_ok", False)
        or not entry.get("model_ok", True)
        or entry.get("timed_out", False)
    ):
        return None
    val_ms = entry.get(metric)
    if val_ms is None and metric != "wall_ms":
        val_ms = entry.get("wall_ms")
    if val_ms is None:
        return None
    res = psk.parse_time_ms(str(float(val_ms)), "ms", timeout_s * 1000.0, round_int=True)
    return int(res) if res is not None else None


def _infer_verdict_from_json_item(item: dict[str, Any], solvers: dict[str, Any]) -> str:
    exp = str(item.get("expected") or item.get("verdict") or "").strip().lower()
    if exp in ("sat", "unsat"):
        return exp
    statuses = {
        e.get("status")
        for e in solvers.values()
        if isinstance(e, dict) and e.get("verdict_ok", True) and e.get("status") in (10, 20)
    }
    if statuses == {10}:
        return "sat"
    if statuses == {20}:
        return "unsat"
    return "unknown"


def _extract_meta_from_json(data: dict[str, Any], arch: str) -> dict[str, Any]:
    meta = data.get("meta", {}) if isinstance(data.get("meta"), dict) else {}
    devrez = meta.get("devrez", {}) if isinstance(meta.get("devrez"), dict) else {}
    ent = devrez.get("entity", {}) if isinstance(devrez.get("entity"), dict) else {}
    lscpu = devrez.get("lscpu_guard", {}) if isinstance(devrez.get("lscpu_guard"), dict) else {}
    raw_cpu = (
        ent.get("CPU Type")
        or lscpu.get("model")
        or meta.get("cpu_model")
        or meta.get("cpu")
        or ""
    )
    timeout_s = meta.get("timeout_s") or devrez.get("timeout_s")
    suite = meta.get("suite") or devrez.get("suite") or meta.get("stage_arg") or ""
    commit = meta.get("git_rev") or meta.get("commit") or ""
    hostname = meta.get("hostname") or devrez.get("compute_fqdn") or ""
    return {
        "cpu_label": sanitize_cpu_label(str(raw_cpu), arch, allow_hw_alias=True),
        "timeout_s": float(timeout_s) if timeout_s is not None else None,
        "suite": str(suite).strip() if suite else "",
        "commit": str(commit).strip()[:8] if commit else "",
        "hostname": str(hostname).strip(),
        "solvers": list(meta.get("solvers") or []),
    }


def _load_single_arch_json_text(
    text: str,
    arch: str,
    timeout_override: float | None,
    metric: str,
    global_map: dict[str, str],
    arch_map: dict[str, dict[str, str]],
) -> tuple[list[dict[str, Any]], list[str], dict[str, Any]]:
    data = json.loads(text)
    meta_info = _extract_meta_from_json(data, arch)
    eff_timeout = float(
        timeout_override
        if timeout_override is not None
        else (meta_info["timeout_s"] or DEFAULT_TIMEOUT_S)
    )
    raw_solvers: list[str] = list(meta_info["solvers"])
    results = data.get("results", [])
    if not raw_solvers and results:
        raw_solvers = list(results[0].get("solvers", {}).keys())

    mapped_solvers = order_solvers(
        _remap_solver_key(s, arch, global_map, arch_map) for s in raw_solvers
    )
    rows: list[dict[str, Any]] = []
    for item in results:
        sol_dict = item.get("solvers", {})
        item_to = float(
            timeout_override
            if timeout_override is not None
            else (item.get("timeout_s") or eff_timeout)
        )
        times_ms: dict[str, int | None] = {s: None for s in mapped_solvers}
        for raw_s, entry in sol_dict.items():
            mskey = _remap_solver_key(raw_s, arch, global_map, arch_map)
            if mskey not in times_ms:
                times_ms[mskey] = None
                if mskey not in mapped_solvers:
                    mapped_solvers.append(mskey)
            val = _solved_ms_from_json_entry(entry, item_to, metric=metric)
            if times_ms[mskey] is None or val is not None:
                times_ms[mskey] = val
        rows.append(
            {
                "id": str(item["id"]),
                "suite": str(item.get("stage_origin") or item.get("corpus") or item.get("suite") or meta_info["suite"] or ""),
                "verdict": _infer_verdict_from_json_item(item, sol_dict),
                "times_ms": times_ms,
                "timeout_s": item_to,
            }
        )
    meta_info["timeout_s"] = eff_timeout
    return rows, order_solvers(mapped_solvers), meta_info


def parse_dual_csv_text(
    text: str,
    timeout_override: float | None = None,
    global_map: dict[str, str] | None = None,
    arch_map: dict[str, dict[str, str]] | None = None,
) -> tuple[
    list[dict[str, Any]],
    list[dict[str, Any]],
    list[str],
    list[str],
    dict[str, Any],
]:
    """Parse a combined dual-arch CSV (`.csv` or `.csv.xz` decompressed text)."""
    global_map = global_map or {}
    arch_map = arch_map or {"x64": {}, "arm64": {}}
    headers, keys, raw_rows, cap_ms, _ = psk.parse_dual_csv_timing_rows(
        text, col_pat=_DUAL_CSV_COL_PAT, header_unit_override=False,
        missing_cols_error="CSV does not contain x64_*_{ms,s} or arm64_*_{ms,s} columns",
        default_cap_ms=DEFAULT_TIMEOUT_S * 1000.0, round_int=True, omit_none=False,
        cap_override_ms=None if timeout_override is None else timeout_override * 1000.0,
        remap_fn=lambda r, a: _remap_solver_key(r, a, global_map, arch_map), order_fn=order_solvers,
    )
    eff_timeout = cap_ms / 1000.0

    def _build_row(row: dict[str, Any], tm: dict[str, Any]) -> dict[str, Any]:
        v = str(row.get("verdict") or row.get("expected") or "unknown").strip().lower()
        return {
            "id": str(row.get("id") or ""),
            "suite": str(row.get("suite") or row.get("stage_origin") or ""),
            "verdict": v if v in ("sat", "unsat") else "unknown",
            "times_ms": tm,
            "timeout_s": eff_timeout,
        }

    x64_rows = [
        _build_row({**r, "id": r.get("id") or f"row_{idx}"}, tm)
        for idx, (r, tm) in enumerate(raw_rows["x64"])
    ]
    arm64_rows = [
        _build_row({**r, "id": r.get("id") or f"row_{idx}"}, tm)
        for idx, (r, tm) in enumerate(raw_rows["arm64"])
    ]
    if not x64_rows and not arm64_rows:
        raise ValueError("No benchmark rows found in dual-arch CSV")

    return x64_rows, arm64_rows, keys["x64"], keys["arm64"], {
        "run_tag": headers.get("run_tag", ""),
        "commit": headers.get("commit", ""),
        "suite": headers.get("suite", ""),
        "timeout_s": eff_timeout,
        "x64_cpu": sanitize_cpu_label(headers.get("x64_cpu"), "x64"),
        "arm64_cpu": sanitize_cpu_label(headers.get("arm64_cpu"), "arm64"),
        "metric": headers.get("metric", "wall_ms"),
    }


def _load_single_arch_csv_text(
    text: str,
    arch: str,
    timeout_override: float | None,
    metric: str,
    global_map: dict[str, str],
    arch_map: dict[str, dict[str, str]],
) -> tuple[list[dict[str, Any]], list[str], dict[str, Any]]:
    headers, fields, _, reader = psk.iter_dual_csv_columns(text, header_unit_override=False)
    assert reader is not None
    eff_timeout = float(
        timeout_override
        if timeout_override is not None
        else (float(headers["timeout_s"]) if "timeout_s" in headers else DEFAULT_TIMEOUT_S)
    )

    metric_suffix = f"_{metric}"
    devrez_solvers = [
        f[: -len(metric_suffix)]
        for f in fields
        if f.endswith(metric_suffix) and not f.startswith(("x64_", "arm64_"))
    ]
    if not devrez_solvers and metric != "wall_ms":
        devrez_solvers = [
            f[: -len("_wall_ms")]
            for f in fields
            if f.endswith("_wall_ms") and not f.startswith(("x64_", "arm64_"))
        ]
        use_col_suffix = "_wall_ms"
    else:
        use_col_suffix = metric_suffix

    if devrez_solvers:
        mapped_solvers = order_solvers(
            _remap_solver_key(s, arch, global_map, arch_map) for s in devrez_solvers
        )
        rows: list[dict[str, Any]] = []
        for row in reader:
            times_ms: dict[str, int | None] = {s: None for s in mapped_solvers}
            for raw_s in devrez_solvers:
                mskey = _remap_solver_key(raw_s, arch, global_map, arch_map)
                status_raw = row.get(f"{raw_s}_status", "").strip()
                status_ok = int(status_raw) in (10, 20) if status_raw else True
                timed_out = _parse_bool(row.get(f"{raw_s}_timed_out"), default=False)
                verdict_ok = _parse_bool(row.get(f"{raw_s}_verdict_ok"), default=True)
                model_ok = _parse_bool(row.get(f"{raw_s}_model_ok"), default=True)
                val = (
                    _parse_time_ms(row.get(f"{raw_s}{use_col_suffix}", ""), unit="ms", timeout_s=eff_timeout)
                    if (status_ok and not timed_out and verdict_ok and model_ok)
                    else None
                )
                times_ms[mskey] = val
            verdict = str(row.get("expected") or row.get("verdict") or "unknown").strip().lower()
            rows.append(
                {
                    "id": str(row.get("id") or f"row_{len(rows)}"),
                    "suite": str(row.get("stage_origin") or row.get("suite") or ""),
                    "verdict": verdict if verdict in ("sat", "unsat") else "unknown",
                    "times_ms": times_ms,
                    "timeout_s": eff_timeout,
                }
            )
        return rows, mapped_solvers, {
            "cpu_label": sanitize_cpu_label(headers.get(f"{arch}_cpu"), arch),
            "timeout_s": eff_timeout,
            "suite": headers.get("suite", ""),
            "commit": headers.get("commit", ""),
            "hostname": "",
            "solvers": mapped_solvers,
        }

    x64_rows, arm64_rows, x64_sols, arm64_sols, dual_meta = parse_dual_csv_text(
        text, timeout_override=timeout_override, global_map=global_map, arch_map=arch_map
    )
    rows_arch = x64_rows if arch == "x64" else arm64_rows
    sols_arch = x64_sols if arch == "x64" else arm64_sols
    return rows_arch, sols_arch, {
        "cpu_label": dual_meta[f"{arch}_cpu"],
        "timeout_s": dual_meta["timeout_s"],
        "suite": dual_meta["suite"],
        "commit": dual_meta["commit"],
        "hostname": "",
        "solvers": sols_arch,
    }


def load_arch_inputs(
    paths: Sequence[Path],
    arch: str,
    timeout_override: float | None = None,
    metric: str = "wall_ms",
    global_map: dict[str, str] | None = None,
    arch_map: dict[str, dict[str, str]] | None = None,
    dedup: str = "id",
) -> tuple[list[dict[str, Any]], list[str], dict[str, Any]]:
    """Load and merge one or more `.json` / `.csv` / `.csv.xz` files for a single arch."""
    global_map = global_map or {}
    arch_map = arch_map or {"x64": {}, "arm64": {}}
    merged_rows: list[dict[str, Any]] = []
    seen_keys: set[str] = set()
    solvers_union: list[str] = []
    cpu_label = DEFAULT_X64_CPU if arch == "x64" else DEFAULT_ARM64_CPU
    suites_seen: list[str] = []
    commits_seen: list[str] = []
    hostnames_seen: list[str] = []
    timeouts_seen: list[float] = []

    for p in paths:
        if not p.is_file():
            raise FileNotFoundError(f"Missing input file: {p}")
        text = _open_text_maybe_xz(p)
        if p.suffix == ".json":
            rows, sols, minfo = _load_single_arch_json_text(
                text, arch, timeout_override, metric, global_map, arch_map
            )
        else:
            rows, sols, minfo = _load_single_arch_csv_text(
                text, arch, timeout_override, metric, global_map, arch_map
            )

        cpu_label = minfo.get("cpu_label") or cpu_label
        if minfo.get("suite") and minfo["suite"] not in suites_seen:
            suites_seen.append(minfo["suite"])
        if minfo.get("commit") and minfo["commit"] not in commits_seen:
            commits_seen.append(minfo["commit"])
        if minfo.get("hostname") and minfo["hostname"] not in hostnames_seen:
            hostnames_seen.append(minfo["hostname"])
        if minfo.get("timeout_s") is not None:
            timeouts_seen.append(float(minfo["timeout_s"]))

        for s in sols:
            if s not in solvers_union:
                solvers_union.append(s)

        for row in rows:
            if dedup == "none":
                key = f"__row_{len(merged_rows)}"
            elif dedup == "suite-id":
                key = f"{row.get('suite', '')}::{row['id']}"
            else:
                key = row["id"]
            if key in seen_keys:
                continue
            seen_keys.add(key)
            merged_rows.append(row)

    if not merged_rows:
        raise ValueError(f"No rows loaded from {paths}")

    eff_timeout = float(
        timeout_override
        if timeout_override is not None
        else (min(timeouts_seen) if timeouts_seen else DEFAULT_TIMEOUT_S)
    )
    if timeout_override is None and len({round(t, 6) for t in timeouts_seen}) > 1:
        # Clamp times to the minimum timeout across merged files for soundness.
        eff_ms = int(round(eff_timeout * 1000.0))
        for row in merged_rows:
            for k, v in row["times_ms"].items():
                if v is not None and v > eff_ms:
                    row["times_ms"][k] = None
            row["timeout_s"] = eff_timeout

    solvers_ordered = order_solvers(solvers_union)
    for row in merged_rows:
        for s in solvers_ordered:
            row["times_ms"].setdefault(s, None)

    return merged_rows, solvers_ordered, {
        "cpu_label": sanitize_cpu_label(cpu_label, arch),
        "timeout_s": eff_timeout,
        "suite": " + ".join(suites_seen) if suites_seen else "",
        "commit": commits_seen[0] if commits_seen else "",
        "hostname": ", ".join(hostnames_seen),
    }


def compute_solver_summary(
    rows: Sequence[dict[str, Any]], solvers: Sequence[str], timeout_s: float,
    ref_solver: str | None = None, gm_floor_ms: float = DEFAULT_GM_FLOOR_MS,
) -> dict[str, dict[str, Any]]:
    """Compute solved counts, PAR-2, W-GM, and W-AM vs ref_solver."""
    return psk.compute_survival_summary(
        rows, solvers, timeout_s * 1000.0, ref_key=ref_solver, default_refs=("c1", "c0direct"),
        gm_floor_ms=gm_floor_ms, output_unit="s", min_clamped_ms=None, empty_behavior="raise",
    )


def export_dataset(
    out_dir: Path, x64_rows: list[dict[str, Any]] | None, arm64_rows: list[dict[str, Any]] | None,
    x64_solvers: list[str], arm64_solvers: list[str], run_tag: str, commit: str | None,
    suite: str, timeout_s: float, x64_cpu: str, arm64_cpu: str, metric: str = "wall_ms",
    solver_map_used: dict[str, Any] | None = None, solver_labels: dict[str, str] | None = None,
    filename: str = "survival.csv.xz", x64_host: str = "", arm64_host: str = "",
    gm_floor_ms: float = DEFAULT_GM_FLOOR_MS,
) -> tuple[Path, Path, dict[str, Any]]:
    """Export integer-ms `.csv.xz` + `manifest.json` into `out_dir`."""
    x64_cpu, arm64_cpu = sanitize_cpu_label(x64_cpu, "x64"), sanitize_cpu_label(arm64_cpu, "arm64")
    if not filename.endswith(".csv.xz"):
        raise ValueError(f"--filename must end with .csv.xz, got {filename!r}")
    all_solvers = order_solvers([*x64_solvers, *arm64_solvers])
    header_lines = [
        "# leanqbe-dual-arch-survival v1", f"# run_tag: {run_tag}", f"# commit: {commit or ''}",
        f"# suite: {suite}", f"# timeout_s: {timeout_s:g}", f"# metric: {metric}", "# time_unit: ms",
        f"# x64_cpu: {x64_cpu}", f"# arm64_cpu: {arm64_cpu}", f"# solvers: {','.join(all_solvers)}",
    ]
    manifest_base = {
        "schema_version": 1, "uncompressed_bytes": None, "timeout_s": timeout_s,
        "gm_floor_ms": gm_floor_ms, "metric": metric, "time_unit": "ms",
        "solvers": all_solvers, "solver_map": solver_map_used or {}, "solver_labels": solver_labels or {},
    }
    return psk.export_single_csv_dataset(
        out_dir, x64_rows=x64_rows, arm64_rows=arm64_rows, x64_sols=x64_solvers, arm64_sols=arm64_solvers,
        meta_fields=(("suite", suite), ("verdict", "unknown")), merge_verdict=True,
        empty_error="Cannot export empty dataset", header_lines=header_lines, unit_suffix="ms",
        val_fmt=lambda v: "" if v is None else str(int(v)),
        summary_fn=lambda r, s: compute_solver_summary(r, s, timeout_s, gm_floor_ms=gm_floor_ms),
        filename=filename, manifest_base=manifest_base,
        hosts_meta=psk.build_hosts_meta(x64_rows, arm64_rows, x64_cpu, arm64_cpu, x64_host, arm64_host),
        run_tag=run_tag, commit=commit or "", suite=suite, max_dataset_bytes=MAX_DATASET_BYTES,
    )


# --- Survival Curve Rendering & Adaptive SVG Compaction ---


def compute_curve_points(
    times_s: Sequence[float], n_total: int, timeout_s: float
) -> tuple[np.ndarray, np.ndarray]:
    xs = [X_MIN_S]
    ys = [0.0]
    for idx, t in enumerate(times_s, start=1):
        xs.append(max(float(t), X_MIN_S))
        ys.append(100.0 * idx / n_total)
    xs.append(timeout_s)
    ys.append(100.0 * len(times_s) / n_total)
    return np.array(xs), np.array(ys)


def format_ratio_tail(stats: dict[str, Any], solver: str) -> str:
    if solver == stats["ref"]:
        return "ref"
    w_gm = stats["w_gm"]
    w_am = stats["w_am"]
    if w_gm is None or w_am is None:
        return "W-GM n/a / W-AM n/a"
    return f"{w_gm:.2f}x W-GM / {w_am:.2f}x W-AM"


def style_axes(ax: Any, n_total: int, timeout_s: float, right_axis: bool) -> None:
    ax.set_xscale("log")
    ax.set_xlim(X_MIN_S, timeout_s * 1.08)
    ax.set_ylim(-1.0, 103.0)
    ticks = [t for t in (0.01, 0.1, 1.0, 10.0) if t < timeout_s * 0.9] + [timeout_s]
    tick_labels = [
        f"{int(round(t * 1000))} ms" if t < 1.0 else f"{int(round(t))} s" for t in ticks
    ]
    ax.set_xticks(ticks)
    ax.set_xticklabels(tick_labels, fontsize=9.5)
    ax.xaxis.set_minor_locator(
        mticker.LogLocator(base=10.0, subs=np.arange(2, 10) * 0.1, numticks=12)
    )
    ax.xaxis.set_minor_formatter(mticker.NullFormatter())
    ax.set_yticks([0, 20, 40, 60, 80, 100])
    ax.yaxis.set_major_formatter(mticker.FormatStrFormatter("%d%%"))
    ax.tick_params(axis="both", labelsize=9.5, colors="#1F2937")
    ax.grid(True, which="major", color="#D1D5DB", linestyle="-", linewidth=0.7)
    ax.grid(True, which="minor", color="#F3F4F6", linestyle="-", linewidth=0.5)
    ax.axvline(timeout_s, color="#9CA3AF", linestyle=":", linewidth=1.2, zorder=1)
    ax.text(
        timeout_s * 0.90,
        42,
        f"timeout ({int(round(timeout_s))} s)",
        rotation=90,
        va="center",
        ha="right",
        fontsize=8.5,
        color="#6B7280",
    )
    for spine in ("top", "right"):
        ax.spines[spine].set_visible(False)
    for spine in ("left", "bottom"):
        ax.spines[spine].set_color("#9CA3AF")

    if right_axis:
        ax_r = ax.twinx()
        ax_r.set_ylim(-1.0, 103.0)
        ax_r.set_yticks([0, 20, 40, 60, 80, 100])
        ax_r.set_yticklabels(
            [f"{round(p * n_total / 100)}" for p in (0, 20, 40, 60, 80, 100)]
        )
        ax_r.set_ylabel("Instances solved (count)", fontsize=10, color="#374151")
        ax_r.tick_params(axis="y", labelsize=9, colors="#4B5563")
        ax_r.spines["top"].set_visible(False)
        ax_r.spines["left"].set_visible(False)
        ax_r.spines["right"].set_color("#9CA3AF")


def render_raw_svg(
    panel_specs: list[dict[str, Any]],
    commit: str | None,
    timeout_s: float,
    ref_solver: str | None = None,
    gm_floor_ms: float = DEFAULT_GM_FLOOR_MS,
    solver_labels: dict[str, str] | None = None,
    title_prefix: str | None = None,
) -> str:
    n_panels = len(panel_specs)
    figsize = (13.6, 5.2) if n_panels == 2 else (7.2, 5.0)
    fig, axes_raw = plt.subplots(
        1, n_panels, figsize=figsize, sharey=(n_panels > 1), facecolor="white"
    )
    axes = list(axes_raw) if n_panels > 1 else [axes_raw]

    for idx, (ax, spec) in enumerate(zip(axes, panel_specs)):
        rows = spec["rows"]
        solvers = spec["solvers"]
        title = spec["title"]
        validate_style_text(title, "panel title")
        summary = compute_solver_summary(
            rows, solvers, timeout_s, ref_solver=ref_solver, gm_floor_ms=gm_floor_ms
        )
        ax.set_facecolor("white")
        for s_idx, key in enumerate(solvers):
            st = style_for_solver(key, s_idx, solver_labels)
            stats = summary[key]
            xs, ys = compute_curve_points(stats["times_s"], stats["n_total"], timeout_s)
            tail = format_ratio_tail(stats, key)
            lbl = (
                f"{st['label']}: {stats['pct']:.1f}% ({stats['solved']}/{stats['n_total']}) | "
                f"PAR-2 {stats['par2_s']:.2f}s | {tail}"
            )
            lines = ax.step(
                xs,
                ys,
                where="post",
                color=st["color"],
                linestyle=st["linestyle"],
                linewidth=st["linewidth"],
                zorder=st["zorder"],
                label=lbl,
            )
            lines[0].set_gid(f"survival_curve_{idx}_{key}")
            ax.scatter(
                [timeout_s],
                [ys[-1]],
                color=st["color"],
                s=18,
                zorder=st["zorder"] + 1,
            )
        style_axes(ax, len(rows), timeout_s, right_axis=(idx == n_panels - 1))
        ax.set_title(title, fontsize=11, fontweight="bold", color="#111827", pad=10)
        ax.set_xlabel("Wall solve time (log scale)", fontsize=10, color="#1F2937")
        leg_fs = 7.0 if len(solvers) <= 4 else max(5.9, 7.0 - 0.35 * (len(solvers) - 4))
        leg = ax.legend(
            loc="lower right",
            frameon=True,
            framealpha=0.96,
            facecolor="white",
            edgecolor="#D1D5DB",
            fontsize=leg_fs,
            borderpad=0.45,
            handlelength=2.0,
        )
        leg.set_zorder(20)

    axes[0].set_ylabel("% of instances solved", fontsize=10, color="#1F2937")
    counts = [len(p["rows"]) for p in panel_specs]
    if len(set(counts)) == 1:
        n_lbl = f"N = {counts[0]:,} CNFs"
    else:
        n_lbl = "N = " + " / ".join(f"{c:,}" for c in counts) + " CNFs"
    if title_prefix is None:
        if all(len(p["solvers"]) == 4 for p in panel_specs):
            eff_title = "Kissat 4-Way Survival Curves"
        elif n_panels == 2:
            eff_title = "Kissat Dual-Arch Survival Curves"
        else:
            eff_title = "Kissat Survival Curves"
    else:
        eff_title = title_prefix
    validate_style_text(eff_title, "suptitle")
    suptitle = (
        f"{eff_title} — {n_lbl} (commit {commit})"
        if commit
        else f"{eff_title} — {n_lbl}"
    )
    fig.suptitle(suptitle, fontsize=12.6, fontweight="bold", color="#111827", y=0.985)
    fig.tight_layout(rect=[0.0, 0.0, 1.0, 0.935])
    buf = io.StringIO()
    fig.savefig(buf, format="svg", facecolor="white", metadata={"Date": None})
    plt.close(fig)
    return buf.getvalue()


def _decimate_points_adaptive(
    pts: list[tuple[float, float]], target_vertices: int, max_vertices: int, fixed_eps: float | None,
) -> tuple[str, int]:
    return psk.decimate_points_adaptive(
        pts, target_vertices, max_vertices, fixed_eps, keep_under_max=True,
        small_smooth_threshold=250, small_smooth_eps=0.05, lo=0.01, hi=4.0, iters=20, fallback_epsilons=(8.0,),
    )


def render_and_compact_svg(
    panel_specs: list[dict[str, Any]], commit: str | None, timeout_s: float,
    ref_solver: str | None = None, gm_floor_ms: float = DEFAULT_GM_FLOOR_MS,
    solver_labels: dict[str, str] | None = None, title_prefix: str | None = None,
    target_vertices: int = DEFAULT_TARGET_VERTICES, max_vertices: int = DEFAULT_MAX_VERTICES,
    rdp_eps: float | None = None,
) -> tuple[str, str, dict[str, Any]]:
    raw_svg = render_raw_svg(panel_specs, commit, timeout_s, ref_solver, gm_floor_ms, solver_labels, title_prefix)
    if rdp_eps is not None:
        compact = compact_svg_text(raw_svg, target_vertices=target_vertices, max_vertices=max_vertices, rdp_eps=rdp_eps)
    else:
        compact = psk.tighten_svg_to_budget(
            lambda bmax: compact_svg_text(raw_svg, target_vertices=target_vertices if bmax == max_vertices else min(target_vertices, int(bmax * 0.85)), max_vertices=bmax),
            start_val=max_vertices, min_val=60, factor=0.72, max_bytes=MAX_SVG_BYTES,
        )
    return raw_svg, compact, validate_svg_document(compact, max_vertices=max_vertices)


def _add_common_input_args(ap: argparse.ArgumentParser) -> None:
    ap.add_argument("--csv", type=Path, default=None, help="Combined dual-arch timing CSV or `.csv.xz`.")
    ap.add_argument("--x64", nargs="+", type=Path, default=None, help="One or more x86-64 `.json`, `.csv`, or `.csv.xz` files.")
    ap.add_argument("--arm64", nargs="+", type=Path, default=None, help="One or more AArch64 `.json`, `.csv`, or `.csv.xz` files.")
    psk.add_common_solver_map_and_meta_args(ap, timeout_help="Per-instance wall-clock timeout in seconds (default: inferred or 30.0).")
    ap.add_argument("--metric", choices=["wall_ms", "internal_ms"], default="wall_ms", help="Timing metric to extract from JSON/DevRez CSV (default: wall_ms).")
    ap.add_argument("--dedup", choices=["id", "suite-id", "none"], default="id", help="Deduplication strategy when merging multiple inputs per arch (default: id).")


def build_parser() -> argparse.ArgumentParser:
    ap = argparse.ArgumentParser(description="Export compressed dual-arch Kissat results and plot <40 KB survival SVGs.")
    sub = ap.add_subparsers(dest="command", required=True)
    ap_exp = sub.add_parser("export", help="Export compact integer-ms `.csv.xz` (<1 MB) + `manifest.json` into `--out-dir`.")
    _add_common_input_args(ap_exp)
    ap_exp.add_argument("--out-dir", type=Path, required=True, help="Destination directory.")
    ap_exp.add_argument("--run-tag", default=None, help="Run tag recorded in manifest/header.")
    ap_exp.add_argument("--filename", default="survival.csv.xz", help="Output `.csv.xz` filename.")

    ap_plt = sub.add_parser("plot", help="Render a decimated `<40 KB` dual-arch survival SVG (default subcommand).")
    _add_common_input_args(ap_plt)
    psk.add_common_plot_output_args(ap_plt, out_required=True, out_flags=("-o", "--out"))
    ap_plt.add_argument("--ref", default=None, help="Reference solver for W-GM and W-AM ratios.")
    return ap


def _load_dual_inputs_from_args(args: argparse.Namespace) -> dict[str, Any]:
    psk.validate_cli_style_args(args)

    global_map, arch_map = parse_solver_map(args.solver_map)
    solver_labels = parse_solver_labels(args.solver_label)

    has_git = getattr(args, "git_path", None) is not None
    has_dir = getattr(args, "results_dir", None) is not None
    has_csv = args.csv is not None
    has_arch = bool(args.x64 or args.arm64)

    modes = sum([has_git, has_dir, has_csv, has_arch])
    if modes == 0:
        raise ValueError(
            "Specify one input source: --results-dir, --git-path [--git-ref], --csv, or --x64/--arm64"
        )
    if modes > 1:
        raise ValueError(
            "Input sources --results-dir, --git-path, --csv, and --x64/--arm64 are mutually exclusive"
        )

    manifest: dict[str, Any] | None = None
    x64_rows: list[dict[str, Any]] | None = None
    arm64_rows: list[dict[str, Any]] | None = None
    x64_sols: list[str] = []
    arm64_sols: list[str] = []
    x64_host = ""
    arm64_host = ""

    if has_git or has_dir or has_csv:
        if has_git:
            manifest, csv_text = load_from_git_ref(args.git_ref, args.git_path, args.git_repo)
        elif has_dir:
            manifest, csv_text = load_from_results_dir(args.results_dir)
        else:
            if not args.csv.is_file():
                raise FileNotFoundError(f"Missing CSV file: {args.csv}")
            csv_text = _open_text_maybe_xz(args.csv)
        x64_r, arm64_r, x64_s, arm64_s, csv_meta = parse_dual_csv_text(
            csv_text, timeout_override=args.timeout, global_map=global_map, arch_map=arch_map
        )
        if x64_r:
            x64_rows, x64_sols = x64_r, x64_s
        if arm64_r:
            arm64_rows, arm64_sols = arm64_r, arm64_s
        m_hosts = manifest.get("hosts", {}) if manifest else {}
        inferred_timeout = (
            args.timeout if args.timeout is not None
            else float((manifest or {}).get("timeout_s") or csv_meta["timeout_s"])
        )
        inferred_commit = args.commit or (manifest or {}).get("commit") or csv_meta["commit"] or None
        inferred_suite = args.suite or (manifest or {}).get("suite") or csv_meta["suite"] or "Combined Corpus"
        x64_cpu = args.x64_cpu or m_hosts.get("x64", {}).get("cpu_label") or csv_meta["x64_cpu"]
        arm64_cpu = args.arm64_cpu or m_hosts.get("arm64", {}).get("cpu_label") or csv_meta["arm64_cpu"]
        if manifest and manifest.get("solver_labels"):
            solver_labels = {**manifest["solver_labels"], **solver_labels}
    else:
        timeouts, suites, commits = [], [], []
        cpus = {"x64": args.x64_cpu or DEFAULT_X64_CPU, "arm64": args.arm64_cpu or DEFAULT_ARM64_CPU}
        hosts = {"x64": "", "arm64": ""}
        rows_by_arch, sols_by_arch = {"x64": None, "arm64": None}, {"x64": [], "arm64": []}
        for ak, paths in (("x64", args.x64), ("arm64", args.arm64)):
            if not paths:
                continue
            r_ak, s_ak, minfo = load_arch_inputs(
                paths, ak, timeout_override=args.timeout, metric=args.metric,
                global_map=global_map, arch_map=arch_map, dedup=args.dedup,
            )
            rows_by_arch[ak], sols_by_arch[ak] = r_ak, s_ak
            timeouts.append(minfo["timeout_s"])
            if minfo["suite"] and minfo["suite"] not in suites:
                suites.append(minfo["suite"])
            if minfo["commit"] and minfo["commit"] not in commits:
                commits.append(minfo["commit"])
            cpus[ak] = getattr(args, f"{ak}_cpu") or minfo["cpu_label"]
            hosts[ak] = minfo["hostname"]
        x64_rows, arm64_rows = rows_by_arch["x64"], rows_by_arch["arm64"]
        x64_sols, arm64_sols = sols_by_arch["x64"], sols_by_arch["arm64"]
        x64_cpu, arm64_cpu, x64_host, arm64_host = cpus["x64"], cpus["arm64"], hosts["x64"], hosts["arm64"]
        inferred_timeout = float(args.timeout if args.timeout is not None else (min(timeouts) if timeouts else DEFAULT_TIMEOUT_S))
        inferred_commit = args.commit or (commits[0] if commits else None)
        inferred_suite = args.suite or (" + ".join(suites) if suites else "Combined Corpus")

    if x64_sols:
        x64_sols = _filter_solvers(x64_sols, args.solvers)
    if arm64_sols:
        arm64_sols = _filter_solvers(arm64_sols, args.solvers)
    return {
        "x64_rows": x64_rows, "arm64_rows": arm64_rows, "x64_solvers": x64_sols, "arm64_solvers": arm64_sols,
        "timeout_s": inferred_timeout, "commit": inferred_commit, "suite": inferred_suite,
        "x64_cpu": sanitize_cpu_label(x64_cpu, "x64"), "arm64_cpu": sanitize_cpu_label(arm64_cpu, "arm64"),
        "x64_host": x64_host, "arm64_host": arm64_host,
        "solver_map": {"global": global_map, **{k: v for k, v in arch_map.items() if v}},
        "solver_labels": solver_labels,
    }


def cmd_export(args: argparse.Namespace) -> int:
    loaded = _load_dual_inputs_from_args(args)
    xz_path, manifest_path, manifest = export_dataset(
        args.out_dir, loaded["x64_rows"], loaded["arm64_rows"], loaded["x64_solvers"], loaded["arm64_solvers"],
        args.run_tag or args.out_dir.name or "dual_arch", loaded["commit"], loaded["suite"],
        loaded["timeout_s"], loaded["x64_cpu"], loaded["arm64_cpu"], metric=args.metric,
        solver_map_used=loaded["solver_map"], solver_labels=loaded["solver_labels"],
        filename=args.filename, x64_host=loaded["x64_host"], arm64_host=loaded["arm64_host"],
        gm_floor_ms=args.gm_floor_ms,
    )
    print(f"Exported {xz_path} ({manifest['dataset_bytes']:,} B, {manifest['row_count']} rows, sha256={manifest['dataset_sha256'][:12]}) + {manifest_path}")
    return 0


def cmd_plot(args: argparse.Namespace) -> int:
    if args.max_vertices > 400:
        raise ValueError(f"--max-vertices must be <= 400, got {args.max_vertices}")
    loaded = _load_dual_inputs_from_args(args)
    suite = loaded["suite"] or "Combined Corpus"
    panels = [
        {"rows": loaded[f"{ak}_rows"], "solvers": loaded[f"{ak}_solvers"], "title": f"{pfx} — {loaded[f'{ak}_cpu']}\n{suite} (N = {len(loaded[f'{ak}_rows']):,})"}
        for ak, pfx in (("x64", "x86-64"), ("arm64", "AArch64")) if loaded[f"{ak}_rows"]
    ]
    if not panels:
        raise ValueError("No benchmark data loaded for either x86-64 or AArch64")
    raw_svg, compact, metrics = render_and_compact_svg(
        panels, loaded["commit"], loaded["timeout_s"], ref_solver=args.ref, gm_floor_ms=args.gm_floor_ms,
        solver_labels=loaded["solver_labels"], title_prefix=args.title,
        target_vertices=args.target_vertices, max_vertices=args.max_vertices, rdp_eps=args.rdp_tol,
    )
    args.out.parent.mkdir(parents=True, exist_ok=True)
    args.out.write_text(compact, encoding="utf-8")
    gz_b = len(gzip.compress(compact.encode("utf-8"), compresslevel=9))
    print(f"Wrote {args.out}: {len(raw_svg.encode('utf-8')):,} B -> {metrics['bytes']:,} B ({gz_b:,} B gzipped, vertices={metrics['curve_vertices']})")
    return 0


def main(argv: Sequence[str] | None = None) -> int:
    raw_argv = list(sys.argv[1:] if argv is None else argv)
    if raw_argv and raw_argv[0] not in ("export", "plot", "-h", "--help"):
        raw_argv = ["plot", *raw_argv]
    ap = build_parser()
    args = ap.parse_args(raw_argv)
    if args.command == "export":
        return cmd_export(args)
    return cmd_plot(args)


if __name__ == "__main__":
    sys.exit(main())
