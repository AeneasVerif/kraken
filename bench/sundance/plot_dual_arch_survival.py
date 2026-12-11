#!/usr/bin/env python3
"""Dual-architecture 2x2 Sundance solver & verified-checker survival exporter and `< 40 KB` SVG plotter.

Modeled on `bench/kissat/plot_dual_arch_survival.py` and `bench/sundance/plot_sundance_survival.py`
with pure Python 3 stdlib only:

  1. `export`: Split `sundance_bench_v1` JSONL (or CSV) into two compact `< 1 MB`
     `sha12`-keyed `.csv.xz` files + `manifest.json` for the `artifacts` branch:
       - `survival_solver.csv.xz`  (`sha12,logic,verdict` + integer `ms` for solver lanes)
       - `survival_checker.csv.xz` (`sha12,logic,cert_bytes` + integer `us` for verified UNSAT certs)
     Auto-shards into `*_partN.csv.xz` if noisy real timings ever push a single `.csv.xz` > 1 MB.

  2. `plot` (default): Render a deterministic `< 40 KB` (`960x620`) 2x2 Okabe-Ito SVG:
       - Top row:    Dual-arch SMT solver survival (`x86-64` vs `AArch64`, up to 7 curves)
       - Bottom row: Dual-arch verified `CheckCoreExt` survival (`sun_chk_qbe` vs `sun_chk_c0`)
       - Footer:     Single-line 4-stage certified overhead + integrity summary
"""
from __future__ import annotations

import argparse
import gzip
import hashlib
import json
import math
import re
import sys
import tempfile
from pathlib import Path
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
    DEFAULT_ARM64_CPU,
    DEFAULT_GIT_REF,
    DEFAULT_GM_FLOOR_MS,
    DEFAULT_MAX_VERTICES,
    DEFAULT_X64_CPU,
    MAX_DATASET_BYTES,
    MAX_SVG_BYTES,
    SVG_NS,
    build_step_pixel_points,
    fmt1,
    order_keys,
    parse_solver_labels,
    parse_solver_map,
    rdp,
    sanitize_cpu_label,
    sha12_for_id,
    validate_style_text,
    validate_svg_document,
)

DEFAULT_TIMEOUT_S = 10.0
DEFAULT_CHECKER_MAX_MS = 1000.0
CHECKER_GM_FLOOR_MS = 1.0
DEFAULT_TARGET_VERTICES = 180
SOLVER_X_MIN_MS = 1.0
CHECKER_X_MIN_MS = 0.05

CANONICAL_SOLVER_ORDER: tuple[str, ...] = (
    "sun_qbe", "sun_qbe_cert", "sun_c0", "sundance_upstream", "cvc5", "z3", "bitwuzla",
)
CANONICAL_CHECKER_ORDER: tuple[str, ...] = ("sun_chk_qbe", "sun_chk_c0", "sun_chk_fi")

CANONICAL_SOLVER_STYLES: dict[str, dict[str, Any]] = {
    "sun_qbe": {"label": "Sundance (LeanQbe)", "color": "#D55E00", "dash": "", "width": 2.2, "zorder": 7},
    "sun_qbe_cert": {"label": "Sundance Certified (QBE+Chk)", "color": "#009E73", "dash": "5,2.5", "width": 2.0, "zorder": 6},
    "sun_c0": {"label": "Sundance (C0-direct -O3)", "color": "#0072B2", "dash": "6,3", "width": 2.0, "zorder": 5},
    "sundance_upstream": {"label": "Sundance-SMT (upstream)", "color": "#56B4E9", "dash": "3,1.5", "width": 1.9, "zorder": 4},
    "cvc5": {"label": "cvc5 1.5.0", "color": "#CC79A7", "dash": "4,2,1.2,2", "width": 1.9, "zorder": 3},
    "z3": {"label": "Z3 5.5.0", "color": "#111827", "dash": "", "width": 1.9, "zorder": 2},
    "bitwuzla": {"label": "Bitwuzla 0.11.1 (BV)", "color": "#E69F00", "dash": "2,2", "width": 1.9, "zorder": 1},
}

CANONICAL_CHECKER_STYLES: dict[str, dict[str, Any]] = {
    "sun_chk_qbe": {"label": "CheckCoreExt (LeanQbe verified)", "color": "#D55E00", "dash": "", "width": 2.2, "zorder": 4},
    "sun_chk_c0": {"label": "CheckCoreExt (C0-direct -O3)", "color": "#0072B2", "dash": "6,3", "width": 2.0, "zorder": 3},
    "sun_chk_fi": {"label": "CheckCoreExt (FastInterp)", "color": "#009E73", "dash": "4,2,1.2,2", "width": 1.9, "zorder": 2},
}

DEFAULT_SOLVER_ALIASES: dict[str, str] = {
    "sundance_qbe": "sun_qbe",
    "sundance_c": "sun_c0",
    "sun_c": "sun_c0",
    "sundance-smt": "sundance_upstream",
    "sundance_chk_qbe": "sun_chk_qbe",
    "sundance_chk_c": "sun_chk_c0",
    "sundance_chk_c0": "sun_chk_c0",
}

FALLBACK_PALETTE: tuple[str, ...] = ("#56B4E9", "#CC79A7", "#E69F00", "#6B7280", "#7C3AED")
FALLBACK_DASHES: tuple[str, ...] = ("", "6,3", "4,2,1.2,2", "2,2", "3,1.5")

ALL_41_SMT_LOGICS: tuple[str, ...] = (
    "ABV", "ALIA", "AUFBVFPDTNIRA", "AUFLIA", "AUFLIRA", "BV", "LIA", "LRA",
    "QF_ABV", "QF_ALIA", "QF_AUFBV", "QF_AUFLIA", "QF_AX", "QF_BOOL", "QF_BV",
    "QF_DT", "QF_IDL", "QF_LIA", "QF_LIRA", "QF_LRA", "QF_NIA", "QF_RDL",
    "QF_SLIA", "QF_UF", "QF_UFBV", "QF_UFBVDT", "QF_UFDT", "QF_UFDTLIA",
    "QF_UFDTLIRA", "QF_UFIDL", "QF_UFLIA", "QF_UFLIRA", "QF_UFLRA", "UF",
    "UFBV", "UFDT", "UFDTLIA", "UFDTLIRA", "UFIDL", "UFLIA", "UFLRA",
)

_COL_PAT = re.compile(r"^(x64|arm64)_(.+)_(ms|us|s)$")

_norm_arch_short = psk.norm_arch_short
_decode_maybe_xz_bytes = psk.decode_maybe_xz_bytes
_open_text_maybe_xz = psk.open_text_maybe_xz
_split_csv_comments_and_body = psk.split_csv_comments_and_body
_pairwise_ratios = psk.pairwise_ratios
_dedup_rounded = psk.dedup_rounded
encode_polyline = psk.encode_polyline
_encode_csv_xz = psk.encode_csv_xz
_git_run = psk.git_run
_resolve_split_names = psk.resolve_split_names
_filter_keys = psk.filter_keys


def _remap_key(
    raw: str, arch: str, global_map: dict[str, str], arch_map: dict[str, dict[str, str]]
) -> str:
    return psk.remap_key(raw, arch, global_map, arch_map, default_aliases=DEFAULT_SOLVER_ALIASES)


def normalize_lane_stem(
    lane: str, raw_arch: str = "", global_map: dict[str, str] | None = None, arch_map: dict[str, dict[str, str]] | None = None,
) -> tuple[str, str]:
    """Split a lane name like `sun_qbe_x64` into `(arch_short, canonical_stem)`."""
    arch_k, stem = psk.split_lane_arch_and_stem(lane, asb.normalize_arch, raw_arch)
    return arch_k, _remap_key(stem, arch_k, global_map or {}, arch_map or {"x64": {}, "arm64": {}})


def style_for_key(
    key: str, idx: int, table: dict[str, dict[str, Any]], label_overrides: dict[str, str] | None = None,
) -> dict[str, Any]:
    """Look up Okabe-Ito curve styling for a solver or checker stem."""
    return psk.style_for_key(
        key, idx, table, fallback_palette=FALLBACK_PALETTE, fallback_styles=FALLBACK_DASHES,
        style_field="dash", default_width=1.9, base_zorder=2, zorder_mod=4, label_overrides=label_overrides,
    )


def assign_unique_sha12(ids: Sequence[str]) -> dict[str, str]:
    """Map every unique instance ID to a collision-free 12-hex-char `sha12` key."""
    return psk.assign_unique_sha12(ids, hash_fn=sha12_for_id)


def _parse_time_ms(raw: str | None, unit: str, max_ms: float) -> float | None:
    res = psk.parse_time_ms(raw, unit, max_ms, round_int=False)
    return float(res) if res is not None else None


def _format_proof_summary_line(
    prf: dict[str, Any],
    integ: dict[str, Any],
    fallback_stats: dict[str, Any] | None = None,
) -> str:
    contradictions = int(integ.get("contradiction_count", 0))
    invalid_models = int(integ.get("invalid_model_count", 0))
    invalid_certs = int(integ.get("invalid_cert_count", 0))
    suffix = (
        f"{contradictions} contradictions"
        if (invalid_models == 0 and invalid_certs == 0)
        else f"{contradictions} contradictions / {invalid_models} bad models / {invalid_certs} bad certs"
    )
    solver_lanes = prf.get("solver_lanes") or []
    if solver_lanes:
        primary = "sun_qbe_x64" if "sun_qbe_x64" in solver_lanes else solver_lanes[0]
        ps = prf["by_solver_lane"][primary]
        ov = ps["overall"]
        if ov.get("count", 0) > 0:
            return (
                f"4-Stage Certified UNSAT (N={ov['count']:,}, {ps['paired_checker_lane']}): "
                f"solve={ov['sum_solve_only_ms']:.1f}ms | emit {ov['emit_overhead_pct']:+.1f}% | "
                f"check +{ov['check_overhead_vs_solve_pct']:.1f}% ({ov['check_pct_of_total_certified']:.1f}% share) | "
                f"cert/solve={ov['total_certified_over_solve_only_ratio']:.3f}x | {suffix}"
            )
    if fallback_stats and fallback_stats.get("count", 0) > 0:
        fs = fallback_stats
        return (
            f"Certified UNSAT (N={fs['count']:,}): solve={fs['sum_solve_ms']:.1f}ms | "
            f"emit {fs['emit_pct']:+.1f}% | check +{fs['check_vs_solve_pct']:.1f}% "
            f"({fs['check_share_pct']:.1f}% share) | cert/solve={fs['cert_over_solve']:.3f}x | {suffix}"
        )
    return f"Integrity Gate: {suffix}"


def _fallback_4stage_from_rows(
    x64_rows: Sequence[dict[str, Any]],
    arm64_rows: Sequence[dict[str, Any]],
    x64_chk_rows: Sequence[dict[str, Any]],
    arm64_chk_rows: Sequence[dict[str, Any]],
) -> dict[str, Any]:
    s_rows = x64_rows if x64_rows else arm64_rows
    c_rows = x64_chk_rows if x64_rows else arm64_chk_rows
    chk_by_id = {r["id"]: r["times_ms"] for r in c_rows}
    sum_solve = sum_cert = sum_chk = 0.0
    cnt = 0
    for r in s_rows:
        if r.get("verdict") != "unsat":
            continue
        tm = r["times_ms"]
        sq, sc = tm.get("sun_qbe"), tm.get("sun_qbe_cert")
        if sq is None or sc is None:
            continue
        ctm = chk_by_id.get(r["id"], {})
        c_ms = ctm.get("sun_chk_qbe") if ctm.get("sun_chk_qbe") is not None else ctm.get("sun_chk_c0")
        if c_ms is None:
            continue
        cnt += 1
        sum_solve += float(sq)
        sum_cert += float(sc)
        sum_chk += float(c_ms)
    if cnt == 0 or sum_solve <= 0.0 or sum_cert <= 0.0:
        return {"count": 0}
    sum_emit = max(sum_solve, sum_cert - sum_chk)
    return {
        "count": cnt,
        "sum_solve_ms": sum_solve,
        "emit_pct": 100.0 * (sum_emit - sum_solve) / sum_solve,
        "check_vs_solve_pct": 100.0 * sum_chk / sum_solve,
        "check_share_pct": 100.0 * sum_chk / sum_cert,
        "cert_over_solve": sum_cert / sum_solve,
    }


def records_to_dual_dataset(
    records: Sequence[dict[str, Any]], *, timeout_override: float | None = None,
    checker_max_ms_override: float | None = None, global_map: dict[str, str] | None = None,
    arch_map: dict[str, dict[str, str]] | None = None,
) -> dict[str, Any]:
    """Convert `sundance_bench_v1` JSONL records into dual-arch solver + checker tables."""
    ing = psk.ingest_sundance_records(
        records, asb, default_timeout_s=DEFAULT_TIMEOUT_S, timeout_override=timeout_override,
        collect_checkers=True, prefer_solve_only=True, strict_gt_zero=True, require_sat_model_ok=True,
        remap_fn=lambda s, ak: _remap_key(s, ak, global_map or {}, arch_map or {"x64": {}, "arm64": {}}),
    )
    integ = asb.audit_integrity(ing["deduped"])
    prf = asb.compute_4stage_proof_overhead(ing["deduped"])
    x64_chk, arm64_chk = ing["x64_checker_rows"], ing["arm64_checker_rows"]
    all_chk_t = [t for rows in (x64_chk, arm64_chk) for r in rows for t in r["times_ms"].values()]
    checker_max_ms = (
        float(checker_max_ms_override) if checker_max_ms_override is not None
        else (float(10.0 ** math.ceil(math.log10(max(all_chk_t)))) if all_chk_t and max(all_chk_t) > DEFAULT_CHECKER_MAX_MS else DEFAULT_CHECKER_MAX_MS)
    )
    fb = _fallback_4stage_from_rows(ing["x64_rows"], ing["arm64_rows"], x64_chk, arm64_chk)
    return {
        "x64_rows": ing["x64_rows"], "arm64_rows": ing["arm64_rows"],
        "x64_solvers": order_keys(ing["x64_solvers"], CANONICAL_SOLVER_ORDER),
        "arm64_solvers": order_keys(ing["arm64_solvers"], CANONICAL_SOLVER_ORDER),
        "x64_checker_rows": x64_chk, "arm64_checker_rows": arm64_chk,
        "x64_checkers": order_keys(ing["x64_checkers"], CANONICAL_CHECKER_ORDER),
        "arm64_checkers": order_keys(ing["arm64_checkers"], CANONICAL_CHECKER_ORDER),
        "timeout_s": ing["timeout_s"], "checker_max_ms": checker_max_ms,
        "commit": ing["commit"][:9] if ing["commit"] else "", "suite": ing["suite"] or "Sundance 41-Logic Archive",
        "x64_cpu": sanitize_cpu_label(ing["cpu_raw"]["x64"], "x64", allow_hw_alias=True),
        "arm64_cpu": sanitize_cpu_label(ing["cpu_raw"]["arm64"], "arm64", allow_hw_alias=True),
        "integrity": integ, "proof_summary_line": _format_proof_summary_line(prf, integ, fb),
    }


def _merge_arch_datasets(ds_list: Sequence[dict[str, Any]]) -> dict[str, Any]:
    """Merge single-arch or sharded dual-arch datasets into one unified structure."""
    if len(ds_list) == 1:
        return ds_list[0]
    merged: dict[str, Any] = {
        "x64_rows": [], "arm64_rows": [], "x64_solvers": [], "arm64_solvers": [],
        "x64_checker_rows": [], "arm64_checker_rows": [], "x64_checkers": [], "arm64_checkers": [],
        "timeout_s": DEFAULT_TIMEOUT_S, "checker_max_ms": DEFAULT_CHECKER_MAX_MS,
        "commit": "", "suite": "", "x64_cpu": DEFAULT_X64_CPU, "arm64_cpu": DEFAULT_ARM64_CPU,
        "integrity": {"integrity_ok": True, "contradiction_count": 0, "invalid_model_count": 0, "invalid_cert_count": 0},
        "proof_summary_line": "",
    }
    row_maps: dict[str, dict[str, dict[str, Any]]] = {
        "x64_rows": {}, "arm64_rows": {}, "x64_checker_rows": {}, "arm64_checker_rows": {},
    }
    timeouts: list[float] = []
    chk_maxes: list[float] = []
    for ds in ds_list:
        for k in ("x64_rows", "arm64_rows", "x64_checker_rows", "arm64_checker_rows"):
            rmap = row_maps[k]
            is_chk = "checker" in k
            for r in ds.get(k) or []:
                rid = r["id"]
                if rid not in rmap:
                    rmap[rid] = {**r, "times_ms": dict(r["times_ms"])}
                else:
                    if is_chk:
                        rmap[rid]["cert_bytes"] = max(rmap[rid]["cert_bytes"], int(r.get("cert_bytes") or 0))
                    elif rmap[rid]["verdict"] not in ("sat", "unsat") and r.get("verdict") in ("sat", "unsat"):
                        rmap[rid]["verdict"] = r["verdict"]
                    rmap[rid]["times_ms"].update(r["times_ms"])
        for k, order in (
            ("x64_solvers", CANONICAL_SOLVER_ORDER), ("arm64_solvers", CANONICAL_SOLVER_ORDER),
            ("x64_checkers", CANONICAL_CHECKER_ORDER), ("arm64_checkers", CANONICAL_CHECKER_ORDER),
        ):
            merged[k] = order_keys([*merged[k], *(ds.get(k) or [])], order)
        if ds.get("timeout_s"):
            timeouts.append(float(ds["timeout_s"]))
        if ds.get("checker_max_ms"):
            chk_maxes.append(float(ds["checker_max_ms"]))
        for fld in ("commit", "suite", "proof_summary_line"):
            if not merged[fld] and ds.get(fld):
                merged[fld] = ds[fld]
        if ds.get("x64_rows") and ds.get("x64_cpu"):
            merged["x64_cpu"] = ds["x64_cpu"]
        if ds.get("arm64_rows") and ds.get("arm64_cpu"):
            merged["arm64_cpu"] = ds["arm64_cpu"]
        if ds.get("integrity"):
            for ik in ("contradiction_count", "invalid_model_count", "invalid_cert_count"):
                merged["integrity"][ik] += int(ds["integrity"].get(ik, 0))
            merged["integrity"]["integrity_ok"] &= bool(ds["integrity"].get("integrity_ok", True))
    for k, rmap in row_maps.items():
        merged[k] = list(rmap.values())
    if timeouts:
        merged["timeout_s"] = min(timeouts)
    if chk_maxes:
        merged["checker_max_ms"] = max(chk_maxes)
    return merged


def _parse_csv_common(
    text: str,
    *,
    is_checker: bool,
    max_override: float | None,
    global_map: dict[str, str] | None,
    arch_map: dict[str, dict[str, str]] | None,
) -> dict[str, Any]:
    global_map = global_map or {}
    arch_map = arch_map or {"x64": {}, "arm64": {}}
    order = CANONICAL_CHECKER_ORDER if is_checker else CANONICAL_SOLVER_ORDER
    default_cap = DEFAULT_CHECKER_MAX_MS if is_checker else DEFAULT_TIMEOUT_S * 1000.0
    cap_key, cap_scale = ("checker_max_ms", 1.0) if is_checker else ("timeout_s", 1000.0)
    headers, keys, raw_rows, cap_ms, max_seen = psk.parse_dual_csv_timing_rows(
        text,
        col_pat=_COL_PAT,
        header_unit_override=True,
        empty_error=None if is_checker else "Empty solver CSV body",
        missing_cols_error=None if is_checker else "Solver CSV missing x64_*/arm64_* timing columns",
        default_cap_ms=default_cap,
        cap_header_key=cap_key,
        cap_header_scale=cap_scale,
        cap_override_ms=None if max_override is None else (max_override if is_checker else max_override * 1000.0),
        parse_cap_override=max(default_cap, 1e9) if is_checker else None,
        round_int=False,
        omit_none=True,
        remap_fn=lambda r, a: _remap_key(r, a, global_map, arch_map),
        order_fn=lambda ks: order_keys(ks, order),
    )
    if not raw_rows["x64"] and not raw_rows["arm64"] and is_checker:
        return {"x64_checker_rows": [], "arm64_checker_rows": [], "x64_checkers": [], "arm64_checkers": []}

    out_rows: dict[str, list[dict[str, Any]]] = {"x64": [], "arm64": []}
    for ak in ("x64", "arm64"):
        for idx, (row, tm) in enumerate(raw_rows[ak]):
            if is_checker and not tm:
                continue
            rid = str(row.get("sha12") or row.get("id") or f"row_{idx}")
            raw_lg = str(row.get("logic") or row.get("theory") or "Unknown")
            extra = (
                {"cert_bytes": int(float(str(row.get("cert_bytes") or "0").strip() or "0"))}
                if is_checker
                else {"verdict": v if (v := str(row.get("verdict") or row.get("expected") or "unknown").strip().lower()) in ("sat", "unsat") else "unknown"}
            )
            out_rows[ak].append({"id": rid, "logic": raw_lg, "theory": asb.canonicalize_theory(raw_lg), **extra, "times_ms": tm})

    if is_checker:
        eff_max_ms = float(10.0 ** math.ceil(math.log10(max_seen))) if (max_override is None and max_seen > cap_ms) else cap_ms
        return {
            "x64_checker_rows": out_rows["x64"], "arm64_checker_rows": out_rows["arm64"],
            "x64_checkers": keys["x64"], "arm64_checkers": keys["arm64"], "checker_max_ms": eff_max_ms,
        }
    return {
        "x64_rows": out_rows["x64"], "arm64_rows": out_rows["arm64"],
        "x64_solvers": keys["x64"], "arm64_solvers": keys["arm64"],
        "x64_checker_rows": [], "arm64_checker_rows": [], "x64_checkers": [], "arm64_checkers": [],
        "timeout_s": cap_ms / 1000.0, "checker_max_ms": DEFAULT_CHECKER_MAX_MS,
        "commit": headers.get("commit", ""), "suite": headers.get("suite", ""),
        "x64_cpu": sanitize_cpu_label(headers.get("x64_cpu"), "x64"),
        "arm64_cpu": sanitize_cpu_label(headers.get("arm64_cpu"), "arm64"),
        "proof_summary_line": headers.get("footer", ""),
    }


def parse_solver_csv_text(
    text: str,
    *,
    timeout_override: float | None = None,
    global_map: dict[str, str] | None = None,
    arch_map: dict[str, dict[str, str]] | None = None,
) -> dict[str, Any]:
    """Parse `survival_solver.csv(.xz)` or combined `survival.csv(.xz)` text."""
    return _parse_csv_common(
        text, is_checker=False, max_override=timeout_override, global_map=global_map, arch_map=arch_map
    )


def parse_checker_csv_text(
    text: str,
    *,
    checker_max_ms_override: float | None = None,
    global_map: dict[str, str] | None = None,
    arch_map: dict[str, dict[str, str]] | None = None,
) -> dict[str, Any]:
    """Parse `survival_checker.csv(.xz)` payload (`sha12,logic,cert_bytes,x64_*_us,arm64_*_us`)."""
    return _parse_csv_common(
        text, is_checker=True, max_override=checker_max_ms_override, global_map=global_map, arch_map=arch_map
    )


def _merge_checker_into_dataset(ds: dict[str, Any], chk_ds: dict[str, Any]) -> dict[str, Any]:
    for k in ("x64_checker_rows", "arm64_checker_rows"):
        if chk_ds.get(k):
            ds[k].extend(chk_ds[k])
    ds["x64_checkers"] = order_keys([*ds["x64_checkers"], *(chk_ds.get("x64_checkers") or [])], CANONICAL_CHECKER_ORDER)
    ds["arm64_checkers"] = order_keys([*ds["arm64_checkers"], *(chk_ds.get("arm64_checkers") or [])], CANONICAL_CHECKER_ORDER)
    if chk_ds.get("checker_max_ms"):
        ds["checker_max_ms"] = max(float(ds.get("checker_max_ms") or DEFAULT_CHECKER_MAX_MS), float(chk_ds["checker_max_ms"]))
    return ds


def compute_solver_summary(
    rows: Sequence[dict[str, Any]],
    solvers: Sequence[str],
    timeout_s: float,
    *,
    ref_solver: str | None = None,
    gm_floor_ms: float = DEFAULT_GM_FLOOR_MS,
) -> dict[str, dict[str, Any]]:
    """Compute solved counts, PAR-2, `W-GM`, and `W-AM` vs `ref_solver`."""
    return psk.compute_survival_summary(
        rows,
        solvers,
        timeout_s * 1000.0,
        ref_key=ref_solver,
        default_refs=("sun_c0", "cvc5"),
        gm_floor_ms=gm_floor_ms,
        output_unit="ms",
        strict_gt_zero=True,
        min_clamped_ms=0.001,
        include_sat_unsat=True,
        include_pct=True,
        include_n_mut=True,
        empty_behavior="return_empty",
        round_pct=2,
        round_par2=4,
        round_ratios=3,
    )


def compute_checker_summary(
    rows: Sequence[dict[str, Any]],
    checkers: Sequence[str],
    max_ms: float,
    *,
    ref_checker: str | None = None,
    gm_floor_ms: float = CHECKER_GM_FLOOR_MS,
) -> dict[str, dict[str, Any]]:
    """Compute verified counts, median ms, throughput MB/s, `W-GM (1ms)`, and `W-AM`."""
    if not checkers:
        return {}
    return psk.compute_survival_summary(
        rows,
        checkers,
        max_ms,
        ref_key=ref_checker,
        default_refs=("sun_chk_c0",),
        gm_floor_ms=gm_floor_ms,
        output_unit="ms",
        strict_gt_zero=True,
        min_clamped_ms=0.001,
        include_sat_unsat=False,
        include_pct=True,
        include_n_mut=True,
        include_checker_metrics=True,
        empty_behavior="return_empty",
        round_pct=2,
        round_ratios=3,
    )


# --- Compact Step Encoding & RDP Decimation ---


def decimate_step_polyline(
    pts: Sequence[tuple[float, float]],
    target_vertices: int,
    max_vertices: int,
    fixed_eps: float | None = None,
) -> tuple[str, int]:
    """Simplify pixel staircase to `<= target_vertices` (hard cap `max_vertices`)."""
    return psk.decimate_points_adaptive(
        pts,
        target_vertices,
        max_vertices,
        fixed_eps,
        keep_under_max=False,
        lo=0.02,
        hi=8.0,
        iters=22,
        fallback_epsilons=(12.0, 20.0, 40.0),
    )


# --- Pure-Python 2x2 Dual-Arch SVG Renderer ---


def render_dual_arch_svg(
    dataset: dict[str, Any], *, ref_solver: str | None = None, ref_checker: str | None = None,
    gm_floor_ms: float = DEFAULT_GM_FLOOR_MS, checker_gm_floor_ms: float = CHECKER_GM_FLOOR_MS,
    solver_labels: dict[str, str] | None = None, title_prefix: str | None = None,
    target_vertices: int = DEFAULT_TARGET_VERTICES, max_vertices: int = DEFAULT_MAX_VERTICES,
    rdp_eps: float | None = None,
) -> tuple[str, dict[str, Any]]:
    """Render deterministic `< 40 KB` 2x2 dual-arch solver & verified-checker survival SVG."""
    if max_vertices > DEFAULT_MAX_VERTICES:
        raise ValueError(f"max_vertices must be <= {DEFAULT_MAX_VERTICES}, got {max_vertices}")
    x64_rows, arm64_rows = dataset.get("x64_rows") or [], dataset.get("arm64_rows") or []
    x64_sols, arm64_sols = dataset.get("x64_solvers") or [], dataset.get("arm64_solvers") or []
    x64_chk, arm64_chk = dataset.get("x64_checker_rows") or [], dataset.get("arm64_checker_rows") or []
    x64_chks, arm64_chks = dataset.get("x64_checkers") or [], dataset.get("arm64_checkers") or []
    timeout_s = float(dataset.get("timeout_s") or DEFAULT_TIMEOUT_S)
    checker_max_ms = float(dataset.get("checker_max_ms") or DEFAULT_CHECKER_MAX_MS)
    commit, suite = str(dataset.get("commit") or ""), str(dataset.get("suite") or "Sundance Archive")
    x64_cpu = sanitize_cpu_label(dataset.get("x64_cpu"), "x64")
    arm64_cpu = sanitize_cpu_label(dataset.get("arm64_cpu"), "arm64")
    arch_panels = [a for a, r, s in (("x64", x64_rows, x64_sols), ("arm64", arm64_rows, arm64_sols)) if r and s]
    if not arch_panels:
        raise ValueError("No solver benchmark rows available to render")

    dual = len(arch_panels) == 2
    width, height = (960 if dual else 560), 620
    sol_summaries, chk_summaries = {}, {}
    curve_css_map: dict[tuple[str, str, str], str] = {}
    curve_css_rules: list[str] = []
    for arch_k in arch_panels:
        rows, sols = (x64_rows, x64_sols) if arch_k == "x64" else (arm64_rows, arm64_sols)
        crows, chks = (x64_chk, x64_chks) if arch_k == "x64" else (arm64_chk, arm64_chks)
        sol_summaries[arch_k] = compute_solver_summary(rows, sols, timeout_s, ref_solver=ref_solver, gm_floor_ms=gm_floor_ms)
        psk.register_curve_css_styles(sols, lambda k, i: style_for_key(k, i, CANONICAL_SOLVER_STYLES, solver_labels), curve_css_map, curve_css_rules)
        if crows and chks:
            chk_summaries[arch_k] = compute_checker_summary(crows, chks, checker_max_ms, ref_checker=ref_checker, gm_floor_ms=checker_gm_floor_ms)
            psk.register_curve_css_styles(chks, lambda k, i: style_for_key(k, i, CANONICAL_CHECKER_STYLES, solver_labels), curve_css_map, curve_css_rules)
        else:
            chk_summaries[arch_k] = {}

    eff_title = title_prefix or "Sundance Dual-Arch SMT & Verified-Checker Survival"
    validate_style_text(eff_title, "title")
    validate_style_text(suite, "suite")
    n_counts = [len(x64_rows) if a == "x64" else len(arm64_rows) for a in arch_panels]
    n_lbl = f"N = {n_counts[0]:,}" if len(set(n_counts)) == 1 else "N = " + " / ".join(f"{c:,}" for c in n_counts)
    main_title = f"{eff_title} — {suite} ({n_lbl}" + (f", commit {commit})" if commit else ")")
    footer = str(dataset.get("proof_summary_line") or "").strip()
    if not footer:
        fb = _fallback_4stage_from_rows(x64_rows, arm64_rows, x64_chk, arm64_chk)
        footer = _format_proof_summary_line({}, {"contradiction_count": 0, "invalid_model_count": 0, "invalid_cert_count": 0}, fb)
    validate_style_text(footer, "footer")

    sol_max_ms = max(10.0, timeout_s * 1000.0)
    sol_ticks = [t for t in (1.0, 10.0, 100.0, 1000.0, 10000.0) if t <= sol_max_ms * 0.55]
    if all(abs(t - sol_max_ms) / sol_max_ms > 0.05 for t in sol_ticks):
        sol_ticks.append(sol_max_ms)
    chk_ticks, e = [0.05], -1
    while 10.0 ** e <= checker_max_ms * 1.001:
        chk_ticks.append(10.0 ** e)
        e += 1
    base_css = psk.DUAL_ARCH_2X2_CSS + "".join(curve_css_rules)

    def _build_svg(tgt_v: int, max_v: int) -> str:
        out = [
            f'<svg xmlns="{SVG_NS}" viewBox="0 0 {width} {height}" width="{width}" height="{height}" font-family="DejaVu Sans, Arial, sans-serif">',
            f'<style type="text/css">{base_css}</style><rect width="100%" height="100%" fill="#ffffff"/>',
            f'<text x="{fmt1(width / 2.0)}" y="22" class="tl">{xml_escape(main_title)}</text>',
        ]
        x_positions, pw = ([54.0, 508.0], 392.0) if dual else ([58.0], 442.0)
        for idx, arch_k in enumerate(arch_panels):
            px = x_positions[idx]
            rows, sols = (x64_rows, x64_sols) if arch_k == "x64" else (arm64_rows, arm64_sols)
            crows, chks = (x64_chk, x64_chks) if arch_k == "x64" else (arm64_chk, arm64_chks)
            cpu_lbl, arch_prefix = (x64_cpu, "x86-64") if arch_k == "x64" else (arm64_cpu, "AArch64")
            common_kw = dict(show_left_y=(idx == 0), show_right_y=(idx == len(arch_panels) - 1), max_vertices=max_v, rdp_eps=rdp_eps, curve_css_map=curve_css_map)
            psk.render_dual_arch_panel_svg(
                out, px, 52.0, pw, 250.0, panel_id=f"solver_{arch_k}", title=f"{arch_prefix} — {cpu_lbl} (N = {len(rows):,})",
                keys=sols, summary=sol_summaries[arch_k], style_fn=lambda k, i: style_for_key(k, i, CANONICAL_SOLVER_STYLES, solver_labels),
                n_total=len(rows), t_min_ms=SOLVER_X_MIN_MS, t_max_ms=sol_max_ms, x_ticks_ms=sol_ticks, x_label="Wall solve time (log scale)",
                y_steps=5, left_y_label="% of instances solved", right_y_label="Instances solved", show_timeout_line=True, legend_mode="solver", target_vertices=tgt_v, **common_kw,
            )
            psk.render_dual_arch_panel_svg(
                out, px, 348.0, pw, 200.0, panel_id=f"checker_{arch_k}", title=f"{arch_prefix} Verified Checker (N_cert = {len(crows):,} UNSAT proofs)",
                keys=chks, summary=chk_summaries[arch_k], style_fn=lambda k, i: style_for_key(k, i, CANONICAL_CHECKER_STYLES, solver_labels),
                n_total=max(1, len(crows)), t_min_ms=CHECKER_X_MIN_MS, t_max_ms=checker_max_ms, x_ticks_ms=chk_ticks, x_label="Verified CheckCoreExt time (log scale)",
                y_steps=4, left_y_label="% UNSAT certs verified", right_y_label="Certs verified", show_timeout_line=False, legend_mode="checker", target_vertices=min(tgt_v, 140), **common_kw,
            )
        out.extend([f'<text x="{fmt1(width / 2.0)}" y="598" class="ft">{xml_escape(footer)}</text>', "</svg>\n"])
        return "\n".join(out)

    svg_text = psk.tighten_svg_to_budget(
        lambda cur_t: _build_svg(cur_t, min(max_vertices, max(24, int(cur_t * 1.25))) if cur_t < min(target_vertices, max_vertices) else max_vertices),
        start_val=min(target_vertices, max_vertices), min_val=20, factor=0.75, max_bytes=MAX_SVG_BYTES,
    )
    return svg_text, validate_svg_document(svg_text, max_vertices=max_vertices)


# --- Compact Split `< 1 MB` `.csv.xz` Exporter & Loader ---


def _write_maybe_sharded_csv_xz(
    out_dir: Path, stem: str, header_lines: Sequence[str], cols: Sequence[str], rows: list[list[str]]
) -> list[dict[str, Any]]:
    return psk.write_maybe_sharded_csv_xz(
        out_dir,
        stem,
        header_lines,
        cols,
        rows,
        sort_key=lambda r: (asb.canonicalize_theory(r[1]), r[1], r[2], r[3] if len(r) > 3 else ""),
        max_dataset_bytes=MAX_DATASET_BYTES,
    )


def export_split_datasets(
    out_dir: Path,
    dataset: dict[str, Any],
    *,
    run_tag: str = "sundance_dual_arch",
    commit: str = "",
    suite: str = "",
    x64_cpu: str = DEFAULT_X64_CPU,
    arm64_cpu: str = DEFAULT_ARM64_CPU,
    gm_floor_ms: float = DEFAULT_GM_FLOOR_MS,
    checker_gm_floor_ms: float = CHECKER_GM_FLOOR_MS,
    ref_solver: str | None = None,
    ref_checker: str | None = None,
) -> tuple[list[Path], list[Path], Path, dict[str, Any]]:
    """Export split `< 1 MB` `sha12`-keyed solver & checker `.csv.xz` files + `manifest.json`."""
    x64_cpu = sanitize_cpu_label(x64_cpu, "x64")
    arm64_cpu = sanitize_cpu_label(arm64_cpu, "arm64")
    eff_suite = suite or str(dataset.get("suite") or "Sundance Archive")
    eff_commit = commit or str(dataset.get("commit") or "")
    validate_style_text(run_tag, "run_tag")
    validate_style_text(eff_suite, "suite")
    if eff_commit:
        validate_style_text(eff_commit, "commit")

    x64_rows, arm64_rows = dataset.get("x64_rows") or [], dataset.get("arm64_rows") or []
    x64_sols, arm64_sols = dataset.get("x64_solvers") or [], dataset.get("arm64_solvers") or []
    x64_chk, arm64_chk = dataset.get("x64_checker_rows") or [], dataset.get("arm64_checker_rows") or []
    x64_chks, arm64_chks = dataset.get("x64_checkers") or [], dataset.get("arm64_checkers") or []
    timeout_s = float(dataset.get("timeout_s") or DEFAULT_TIMEOUT_S)
    checker_max_ms = float(dataset.get("checker_max_ms") or DEFAULT_CHECKER_MAX_MS)
    footer = str(dataset.get("proof_summary_line") or "")

    sol_by_id: dict[str, dict[str, Any]] = {}
    ordered_sol_ids: list[str] = []
    for arch_k, rows in (("x64", x64_rows), ("arm64", arm64_rows)):
        for row in rows:
            rid = row["id"]
            if rid not in sol_by_id:
                sol_by_id[rid] = {"logic": row.get("logic") or row.get("theory") or "Unknown", "verdict": row.get("verdict") or "unknown", "x64": {}, "arm64": {}}
                ordered_sol_ids.append(rid)
            elif sol_by_id[rid]["verdict"] == "unknown" and row.get("verdict") in ("sat", "unsat"):
                sol_by_id[rid]["verdict"] = row["verdict"]
            sol_by_id[rid][arch_k] = dict(row["times_ms"])

    chk_by_id: dict[str, dict[str, Any]] = {}
    ordered_chk_ids: list[str] = []
    for arch_k, crows in (("x64", x64_chk), ("arm64", arm64_chk)):
        for crow in crows:
            rid = crow["id"]
            if rid not in chk_by_id:
                chk_by_id[rid] = {"logic": crow.get("logic") or crow.get("theory") or "Unknown", "cert_bytes": int(crow.get("cert_bytes") or 0), "x64": {}, "arm64": {}}
                ordered_chk_ids.append(rid)
            else:
                chk_by_id[rid]["cert_bytes"] = max(chk_by_id[rid]["cert_bytes"], int(crow.get("cert_bytes") or 0))
            chk_by_id[rid][arch_k] = dict(crow["times_ms"])

    if not ordered_sol_ids:
        raise ValueError("Cannot export empty Sundance dual-arch dataset")
    sha12_map = assign_unique_sha12([*ordered_sol_ids, *ordered_chk_ids])

    common_hdr = [
        f"# run_tag: {run_tag}", f"# commit: {eff_commit}", f"# suite: {eff_suite}",
        f"# x64_cpu: {x64_cpu}", f"# arm64_cpu: {arm64_cpu}",
    ]
    sol_headers = ["# leanqbe-sundance-dual-arch-solver v1", *common_hdr, f"# timeout_s: {timeout_s:g}", "# time_unit: ms"]
    if footer:
        sol_headers.append(f"# footer: {footer}")
    sol_cols = ["sha12", "logic", "verdict", *(f"x64_{s}_ms" for s in x64_sols), *(f"arm64_{s}_ms" for s in arm64_sols)]

    sol_table: list[list[str]] = []
    logics_seen: set[str] = set()
    theory_counts: dict[str, int] = {}
    for rid in ordered_sol_ids:
        rec = sol_by_id[rid]
        lg = str(rec["logic"])
        logics_seen.add(lg)
        th = asb.canonicalize_theory(lg)
        theory_counts[th] = theory_counts.get(th, 0) + 1
        row_out = [sha12_map[rid], lg, str(rec["verdict"])]
        row_out.extend("" if rec["x64"].get(s) is None else str(max(1, int(round(float(rec["x64"][s]))))) for s in x64_sols)
        row_out.extend("" if rec["arm64"].get(s) is None else str(max(1, int(round(float(rec["arm64"][s]))))) for s in arm64_sols)
        sol_table.append(row_out)

    out_dir.mkdir(parents=True, exist_ok=True)
    sol_shards = _write_maybe_sharded_csv_xz(out_dir, "survival_solver", sol_headers, sol_cols, sol_table)

    chk_shards: list[dict[str, Any]] = []
    if ordered_chk_ids and (x64_chks or arm64_chks):
        chk_headers = ["# leanqbe-sundance-dual-arch-checker v1", *common_hdr, f"# checker_max_ms: {checker_max_ms:g}", "# time_unit: us"]
        chk_cols = ["sha12", "logic", "cert_bytes", *(f"x64_{c}_us" for c in x64_chks), *(f"arm64_{c}_us" for c in arm64_chks)]
        chk_table: list[list[str]] = []
        for rid in ordered_chk_ids:
            crec = chk_by_id[rid]
            vals_x = ["" if crec["x64"].get(c) is None else str(max(1, int(round(float(crec["x64"][c]) * 1000.0)))) for c in x64_chks]
            vals_a = ["" if crec["arm64"].get(c) is None else str(max(1, int(round(float(crec["arm64"][c]) * 1000.0)))) for c in arm64_chks]
            if any(vals_x) or any(vals_a):
                chk_table.append([sha12_map[rid], str(crec["logic"]), str(int(crec["cert_bytes"])), *vals_x, *vals_a])
        if chk_table:
            chk_shards = _write_maybe_sharded_csv_xz(out_dir, "survival_checker", chk_headers, chk_cols, chk_table)

    summary: dict[str, Any] = {
        "solver": {
            ak: psk.strip_summary_times(compute_solver_summary(rows, sols, timeout_s, ref_solver=ref_solver, gm_floor_ms=gm_floor_ms))
            for ak, rows, sols in (("x64", x64_rows, x64_sols), ("arm64", arm64_rows, arm64_sols)) if rows and sols
        },
        "checker": {
            ak: psk.strip_summary_times(compute_checker_summary(crows, chks, checker_max_ms, ref_checker=ref_checker, gm_floor_ms=checker_gm_floor_ms))
            for ak, crows, chks in (("x64", x64_chk, x64_chks), ("arm64", arm64_chk, arm64_chks)) if crows and chks
        },
    }

    manifest: dict[str, Any] = {
        "schema": "sundance_dual_arch_manifest_v1",
        "run_tag": run_tag, "commit": eff_commit, "suite": eff_suite, "sha12_unique": True,
        "solver_files": [s["file"] for s in sol_shards], "checker_files": [c["file"] for c in chk_shards],
        "solver_file": sol_shards[0]["file"] if len(sol_shards) == 1 else "",
        "checker_file": chk_shards[0]["file"] if len(chk_shards) == 1 else "",
        "solver_shards": sol_shards, "checker_shards": chk_shards,
        "solver_bytes": sum(s["bytes"] for s in sol_shards), "checker_bytes": sum(c["bytes"] for c in chk_shards),
        "row_count": len(ordered_sol_ids), "checker_row_count": sum(c["rows"] for c in chk_shards),
        "logic_count": len(logics_seen), "theory_counts": theory_counts,
        "timeout_s": timeout_s, "checker_max_ms": checker_max_ms,
        "gm_floor_ms": gm_floor_ms, "checker_gm_floor_ms": checker_gm_floor_ms,
        "hosts": psk.build_hosts_meta(x64_rows, arm64_rows, x64_cpu, arm64_cpu),
        "x64_solvers": x64_sols, "arm64_solvers": arm64_sols,
        "x64_checkers": x64_chks, "arm64_checkers": arm64_chks,
        "proof_summary_line": footer, "summary": summary,
    }
    _, manifest_path = psk.write_single_csv_and_manifest(out_dir, "unused", None, manifest)
    return [out_dir / s["file"] for s in sol_shards], [out_dir / c["file"] for c in chk_shards], manifest_path, manifest


def _load_split_from_texts(
    solver_texts: Sequence[str],
    checker_texts: Sequence[str],
    manifest: dict[str, Any] | None,
    *,
    timeout_override: float | None,
    checker_max_ms_override: float | None,
    global_map: dict[str, str],
    arch_map: dict[str, dict[str, str]],
) -> dict[str, Any]:
    ds = _merge_arch_datasets([
        parse_solver_csv_text(txt, timeout_override=timeout_override, global_map=global_map, arch_map=arch_map)
        for txt in solver_texts
    ])
    for txt in checker_texts:
        ds = _merge_checker_into_dataset(
            ds,
            parse_checker_csv_text(txt, checker_max_ms_override=checker_max_ms_override, global_map=global_map, arch_map=arch_map),
        )
    if manifest:
        hosts = manifest.get("hosts") or {}
        if hosts.get("x64", {}).get("cpu_label"):
            ds["x64_cpu"] = sanitize_cpu_label(hosts["x64"]["cpu_label"], "x64")
        if hosts.get("arm64", {}).get("cpu_label"):
            ds["arm64_cpu"] = sanitize_cpu_label(hosts["arm64"]["cpu_label"], "arm64")
        for fld in ("commit", "suite", "proof_summary_line"):
            if not ds.get(fld) and manifest.get(fld):
                ds[fld] = str(manifest[fld])
        if timeout_override is None and manifest.get("timeout_s"):
            ds["timeout_s"] = float(manifest["timeout_s"])
        if checker_max_ms_override is None and manifest.get("checker_max_ms"):
            ds["checker_max_ms"] = float(manifest["checker_max_ms"])
    return ds


def load_from_results_dir(
    results_dir: Path,
    *,
    timeout_override: float | None = None,
    checker_max_ms_override: float | None = None,
    global_map: dict[str, str] | None = None,
    arch_map: dict[str, dict[str, str]] | None = None,
) -> dict[str, Any]:
    """Load split `survival_solver.csv.xz` + `survival_checker.csv.xz` (or shards) from a dir."""
    sol_texts, chk_texts, manifest = psk.load_from_results_dir(results_dir, split=True)
    return _load_split_from_texts(
        sol_texts,
        chk_texts,
        manifest,
        timeout_override=timeout_override,
        checker_max_ms_override=checker_max_ms_override,
        global_map=global_map or {},
        arch_map=arch_map or {"x64": {}, "arm64": {}},
    )


def load_from_git_ref(
    git_ref: str,
    git_path: str,
    git_repo: Path,
    *,
    timeout_override: float | None = None,
    checker_max_ms_override: float | None = None,
    global_map: dict[str, str] | None = None,
    arch_map: dict[str, dict[str, str]] | None = None,
) -> dict[str, Any]:
    """Load split dataset directly from `<git_ref>:<git_path>` via `git show`."""
    sol_texts, chk_texts, manifest = psk.load_from_git_ref(git_ref, git_path, git_repo, split=True)
    return _load_split_from_texts(
        sol_texts,
        chk_texts,
        manifest,
        timeout_override=timeout_override,
        checker_max_ms_override=checker_max_ms_override,
        global_map=global_map or {},
        arch_map=arch_map or {"x64": {}, "arm64": {}},
    )


# --- Synthetic 73,581-Instance Stress Dataset & Invariant Verification ---


def build_synthetic_73k_dataset(n_instances: int = 73581, timeout_s: float = 15.0) -> dict[str, Any]:
    """Build deterministic `N`-instance (default `73,581`) dual-arch solver + checker dataset."""
    solvers = list(CANONICAL_SOLVER_ORDER)
    checkers = ["sun_chk_qbe", "sun_chk_c0"]
    speed_factors = {
        "sun_qbe": 0.90,
        "sun_qbe_cert": 1.04,
        "sun_c0": 1.00,
        "sundance_upstream": 1.18,
        "cvc5": 1.40,
        "z3": 1.28,
        "bitwuzla": 1.15,
    }
    x64_rows: list[dict[str, Any]] = []
    arm64_rows: list[dict[str, Any]] = []
    x64_chk_rows: list[dict[str, Any]] = []
    arm64_chk_rows: list[dict[str, Any]] = []

    timeout_ms = timeout_s * 1000.0
    n_logics = len(ALL_41_SMT_LOGICS)
    for i in range(n_instances):
        lg = ALL_41_SMT_LOGICS[i % n_logics]
        th = asb.canonicalize_theory(lg)
        verdict = "unsat" if (i % 2 == 0) else "sat"
        base_ms = 0.35 * ((i % 97) + 1) * (1.0 + ((i // 97) % 13) * 0.65)
        rid = f"smtlib_{lg}_{i:06d}_synth_benchmark_instance_padding"

        tx: dict[str, float] = {}
        ta: dict[str, float] = {}
        for s_idx, sol in enumerate(solvers):
            if (i + s_idx * 5) % 19 == 0:
                continue
            if sol == "bitwuzla" and "BV" not in lg and "FP" not in lg:
                continue
            if sol == "sundance_upstream" and th in ("QF_BV", "QF_Array", "Quant", "Other"):
                continue
            if sol.startswith("sun_") and th in ("Quant", "Other") and (i % 3 != 0):
                continue
            t_x = round(min(timeout_ms - 5.0, base_ms * speed_factors[sol]), 3)
            tx[sol] = t_x
            ta[sol] = round(min(timeout_ms - 5.0, t_x * 1.12), 3)
        x64_rows.append({"id": rid, "logic": lg, "theory": th, "verdict": verdict, "times_ms": tx})
        arm64_rows.append({"id": rid, "logic": lg, "theory": th, "verdict": verdict, "times_ms": ta})

        if verdict == "unsat" and "sun_qbe" in tx:
            cb = 512 + (i % 256) * 64
            q64 = round(max(0.06, min(950.0, 0.08 + base_ms * 0.042)), 3)
            c64 = round(max(0.05, min(950.0, q64 * 0.92)), 3)
            x64_chk_rows.append({"id": rid, "logic": lg, "theory": th, "cert_bytes": cb, "times_ms": {"sun_chk_qbe": q64, "sun_chk_c0": c64}})
            arm64_chk_rows.append({"id": rid, "logic": lg, "theory": th, "cert_bytes": cb, "times_ms": {"sun_chk_qbe": round(max(0.06, min(950.0, q64 * 1.09)), 3), "sun_chk_c0": round(max(0.05, min(950.0, c64 * 1.07)), 3)}})

    fb = _fallback_4stage_from_rows(x64_rows, arm64_rows, x64_chk_rows, arm64_chk_rows)
    return {
        "x64_rows": x64_rows, "arm64_rows": arm64_rows, "x64_solvers": solvers, "arm64_solvers": solvers,
        "x64_checker_rows": x64_chk_rows, "arm64_checker_rows": arm64_chk_rows,
        "x64_checkers": checkers, "arm64_checkers": checkers,
        "timeout_s": timeout_s, "checker_max_ms": DEFAULT_CHECKER_MAX_MS,
        "commit": "synth73k", "suite": "Sundance 41-Logic Archive",
        "x64_cpu": DEFAULT_X64_CPU, "arm64_cpu": DEFAULT_ARM64_CPU,
        "proof_summary_line": _format_proof_summary_line({}, {"contradiction_count": 0, "invalid_model_count": 0, "invalid_cert_count": 0}, fb),
    }


def verify_plot_invariants(
    dataset: dict[str, Any], *, gm_floor_ms: float = DEFAULT_GM_FLOOR_MS,
    checker_gm_floor_ms: float = CHECKER_GM_FLOOR_MS,
    target_vertices: int = DEFAULT_TARGET_VERTICES, max_vertices: int = DEFAULT_MAX_VERTICES,
) -> tuple[str, dict[str, Any]]:
    """Verify `< 40 KB` SVG, determinism, explicit `W-GM`/`W-AM`, and `< 1 MB` split export."""
    kw = dict(gm_floor_ms=gm_floor_ms, checker_gm_floor_ms=checker_gm_floor_ms, target_vertices=target_vertices, max_vertices=max_vertices)
    m_holder: dict[str, Any] = {}

    def _render(ds: dict[str, Any]) -> str:
        svg, met = render_dual_arch_svg(ds, **kw)
        m_holder.setdefault("m1", met)
        return svg

    def _exp_load(td: Path, ds: dict[str, Any]) -> tuple[dict[str, Any], dict[str, Any]]:
        sol_ps, chk_ps, _, mf = export_split_datasets(td, ds, gm_floor_ms=gm_floor_ms, checker_gm_floor_ms=checker_gm_floor_ms)
        for p in [*sol_ps, *chk_ps]:
            if p.stat().st_size > MAX_DATASET_BYTES:
                raise AssertionError(f"Exported file {p.name} exceeds 1 MB cap: {p.stat().st_size} B")
        return mf, load_from_results_dir(td)

    svg1, mf, _ = psk.verify_survival_roundtrip(_render, dataset, _exp_load, require_w_am=True, max_vertices=max_vertices)
    return svg1, {
        "invariants_ok": True, "deterministic": True,
        "solver_bytes": mf["solver_bytes"], "checker_bytes": mf["checker_bytes"],
        "solver_files": mf["solver_files"], "checker_files": mf["checker_files"],
        "row_count": mf["row_count"], "checker_row_count": mf["checker_row_count"], "logic_count": mf["logic_count"],
        **m_holder["m1"],
    }


# --- CLI Entrypoints ---


def _add_input_args(ap: argparse.ArgumentParser) -> None:
    ap.add_argument("--jsonl", nargs="+", type=Path, default=None, help="Multi-arch sundance_bench_v1 JSONL(.xz) file(s).")
    ap.add_argument("--x64", nargs="+", type=Path, default=None, help="x86-64 `.jsonl(.xz)` or `.csv(.xz)` file(s).")
    ap.add_argument("--arm64", nargs="+", type=Path, default=None, help="AArch64 `.jsonl(.xz)` or `.csv(.xz)` file(s).")
    ap.add_argument("--csv", type=Path, default=None, help="Combined solver `.csv` or `.csv.xz`.")
    ap.add_argument("--solver-csv", type=Path, default=None, help="Split solver `.csv` or `.csv.xz`.")
    ap.add_argument("--checker-csv", type=Path, default=None, help="Split checker `.csv` or `.csv.xz`.")
    psk.add_common_solver_map_and_meta_args(ap, gm_floor_default=DEFAULT_GM_FLOOR_MS)
    ap.add_argument("--checker-max-ms", type=float, default=None, help="Checker upper x-bound in ms (default: 1000).")
    ap.add_argument("--checker-gm-floor-ms", type=float, default=CHECKER_GM_FLOOR_MS, help="Checker W-GM floor in ms.")
    ap.add_argument("--ref", default=None, help="Reference solver for W-GM/W-AM (default: sun_c0, else cvc5).")
    ap.add_argument("--ref-checker", default=None, help="Reference checker (default: sun_chk_c0).")


def _load_mixed_paths(
    tagged_paths: Sequence[tuple[Path, str | None]],
    *,
    timeout_override: float | None,
    checker_max_ms_override: float | None,
    global_map: dict[str, str],
    arch_map: dict[str, dict[str, str]],
) -> dict[str, Any]:
    jsonl_recs: list[dict[str, Any]] = []
    csv_parts: list[dict[str, Any]] = []
    for p, arch_hint in tagged_paths:
        if not p.is_file():
            raise FileNotFoundError(f"Missing input file: {p}")
        if p.name.lower().endswith((".jsonl", ".jsonl.xz")):
            recs = asb.load_jsonl_records([p])
            if arch_hint:
                for r in recs:
                    r.setdefault("arch", "aarch64" if arch_hint == "arm64" else "x86_64")
            jsonl_recs.extend(recs)
        else:
            csv_parts.append(parse_solver_csv_text(_open_text_maybe_xz(p), timeout_override=timeout_override, global_map=global_map, arch_map=arch_map))
    parts: list[dict[str, Any]] = []
    if jsonl_recs:
        parts.append(records_to_dual_dataset(jsonl_recs, timeout_override=timeout_override, checker_max_ms_override=checker_max_ms_override, global_map=global_map, arch_map=arch_map))
    parts.extend(csv_parts)
    return _merge_arch_datasets(parts)


def _load_dataset_from_args(args: argparse.Namespace) -> dict[str, Any]:
    psk.validate_cli_style_args(args)

    global_map, arch_map = parse_solver_map(args.solver_map)
    has_git, has_dir = getattr(args, "git_path", None) is not None, getattr(args, "results_dir", None) is not None
    has_jsonl, has_arch = bool(args.jsonl), bool(args.x64 or args.arm64)
    has_csv = (args.csv is not None) or (args.solver_csv is not None)

    modes = sum([has_git, has_dir, has_jsonl, has_arch, has_csv])
    if modes > 1:
        raise ValueError("Input sources --results-dir, --git-path, --jsonl, --x64/--arm64, and --csv are mutually exclusive")
    if modes == 0:
        if getattr(args, "check_invariants", False):
            return build_synthetic_73k_dataset()
        raise ValueError("Provide --results-dir, --git-path, --jsonl, --x64/--arm64, --csv, or --check-invariants")

    common_kw = dict(timeout_override=args.timeout, checker_max_ms_override=args.checker_max_ms, global_map=global_map, arch_map=arch_map)
    if has_git:
        ds = load_from_git_ref(args.git_ref, args.git_path, args.git_repo, **common_kw)
    elif has_dir:
        ds = load_from_results_dir(args.results_dir, **common_kw)
    elif has_jsonl:
        ds = _load_mixed_paths([(p, None) for p in args.jsonl], **common_kw)
    elif has_arch:
        tagged = [(p, "x64") for p in (args.x64 or ())] + [(p, "arm64") for p in (args.arm64 or ())]
        ds = _load_mixed_paths(tagged, **common_kw)
    else:
        sol_p = args.solver_csv or args.csv
        if not sol_p.is_file():
            raise FileNotFoundError(f"Missing CSV file: {sol_p}")
        ds = parse_solver_csv_text(_open_text_maybe_xz(sol_p), timeout_override=args.timeout, global_map=global_map, arch_map=arch_map)
        if args.checker_csv is not None:
            if not args.checker_csv.is_file():
                raise FileNotFoundError(f"Missing checker CSV file: {args.checker_csv}")
            ds = _merge_checker_into_dataset(
                ds,
                parse_checker_csv_text(_open_text_maybe_xz(args.checker_csv), checker_max_ms_override=args.checker_max_ms, global_map=global_map, arch_map=arch_map),
            )

    if args.x64_cpu:
        ds["x64_cpu"] = sanitize_cpu_label(args.x64_cpu, "x64")
    if args.arm64_cpu:
        ds["arm64_cpu"] = sanitize_cpu_label(args.arm64_cpu, "arm64")
    if args.suite:
        ds["suite"] = args.suite
    if args.commit:
        ds["commit"] = args.commit
    if args.solvers:
        if ds.get("x64_solvers"):
            ds["x64_solvers"] = _filter_keys(ds["x64_solvers"], args.solvers)
        if ds.get("arm64_solvers"):
            ds["arm64_solvers"] = _filter_keys(ds["arm64_solvers"], args.solvers)
    return ds


def build_parser() -> argparse.ArgumentParser:
    ap = argparse.ArgumentParser(description="Export split <1MB sha12 .csv.xz datasets and render <40KB 2x2 Sundance dual-arch SVGs.")
    sub = ap.add_subparsers(dest="command", required=True)

    ap_exp = sub.add_parser("export", help="Export split `survival_solver.csv.xz` + `survival_checker.csv.xz` (<1MB) + `manifest.json`.")
    _add_input_args(ap_exp)
    ap_exp.add_argument("--out-dir", type=Path, required=True, help="Output directory for split .csv.xz + manifest.json.")
    ap_exp.add_argument("--run-tag", default=None, help="Run tag recorded in manifest/header.")

    ap_plt = sub.add_parser("plot", help="Render a decimated `<40 KB` 2x2 dual-arch solver + checker survival SVG (default subcommand).")
    _add_input_args(ap_plt)
    psk.add_common_plot_output_args(
        ap_plt,
        default_git_ref=DEFAULT_GIT_REF,
        target_vertices_default=DEFAULT_TARGET_VERTICES,
        max_vertices_default=DEFAULT_MAX_VERTICES,
        out_required=False,
        out_flags=("-o", "--out", "--output"),
    )
    ap_plt.add_argument("--svg", type=Path, default=None, help="Existing SVG file to validate with --check-invariants.")
    ap_plt.add_argument("--check-invariants", action="store_true", help="Verify <40KB SVG and <1MB split .csv.xz invariants.")
    return ap


def main(argv: Sequence[str] | None = None) -> int:
    raw_argv = list(sys.argv[1:] if argv is None else argv)
    if raw_argv and raw_argv[0] not in ("export", "plot", "-h", "--help"):
        raw_argv = ["plot", *raw_argv]
    args = build_parser().parse_args(raw_argv)

    if args.command == "export":
        ds = _load_dataset_from_args(args)
        run_tag = args.run_tag or args.out_dir.name or "sundance_dual_arch"
        sol_ps, chk_ps, mf_p, mf = export_split_datasets(
            args.out_dir, ds, run_tag=run_tag, commit=str(ds.get("commit") or ""), suite=str(ds.get("suite") or ""),
            x64_cpu=str(ds.get("x64_cpu") or DEFAULT_X64_CPU), arm64_cpu=str(ds.get("arm64_cpu") or DEFAULT_ARM64_CPU),
            gm_floor_ms=args.gm_floor_ms, checker_gm_floor_ms=args.checker_gm_floor_ms,
            ref_solver=args.ref, ref_checker=args.ref_checker,
        )
        print(json.dumps({
            "solver_files": [str(p) for p in sol_ps], "checker_files": [str(p) for p in chk_ps],
            "manifest": str(mf_p), "solver_bytes": mf["solver_bytes"], "checker_bytes": mf["checker_bytes"],
            "row_count": mf["row_count"], "checker_row_count": mf["checker_row_count"],
        }))
        return 0

    if args.svg is not None:
        return psk.handle_svg_invariant_arg(args.svg, args.check_invariants, max_vertices=args.max_vertices)

    ds = _load_dataset_from_args(args)
    solver_labels = parse_solver_labels(args.solver_label)
    if args.check_invariants:
        svg_text, rep = verify_plot_invariants(
            ds, gm_floor_ms=args.gm_floor_ms, checker_gm_floor_ms=args.checker_gm_floor_ms,
            target_vertices=args.target_vertices, max_vertices=args.max_vertices,
        )
        if args.out is not None:
            args.out.parent.mkdir(parents=True, exist_ok=True)
            args.out.write_text(svg_text, encoding="utf-8")
            rep["svg"] = str(args.out)
        print(json.dumps(rep))
        return 0

    if args.out is None:
        raise ValueError("`plot` requires -o / --out <path.svg>")
    svg_text, metrics = render_dual_arch_svg(
        ds, ref_solver=args.ref, ref_checker=args.ref_checker, gm_floor_ms=args.gm_floor_ms,
        checker_gm_floor_ms=args.checker_gm_floor_ms, solver_labels=solver_labels,
        title_prefix=args.title, target_vertices=args.target_vertices,
        max_vertices=args.max_vertices, rdp_eps=args.rdp_tol,
    )
    args.out.parent.mkdir(parents=True, exist_ok=True)
    args.out.write_text(svg_text, encoding="utf-8")
    gz_b = len(gzip.compress(svg_text.encode("utf-8"), compresslevel=9))
    print(f"Wrote {args.out}: {metrics['bytes']:,} B ({gz_b:,} B gzipped, curves={metrics['curve_count']}, vertices={metrics['curve_vertices']})")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
