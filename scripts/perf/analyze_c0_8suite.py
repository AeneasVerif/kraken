#!/usr/bin/env python3
"""Analyze JSONL benchmark outputs from `c0_suite_runner` (x86_64 and/or aarch64).

Computes per-workload and per-suite median, min, and symmetric trimmed-mean
runtimes (`wall_ms`, plus `internal_ms` when reported), `LeanQbe / clang -O3`
ratios, 8-suite geomeans, and strict exit-code + checksum/verdict parity counts,
formatting publication-grade Markdown tables and machine-readable JSON.

Pure Python 3 stdlib only.
"""
from __future__ import annotations

import argparse
import datetime
import json
import math
import pathlib
import statistics
import sys
from typing import Any

sys.dont_write_bytecode = True

SUITE_ORDER: list[str] = [
    "Collatz",
    "LRAT",
    "UnionFind",
    "BigNum",
    "Arisca",
    "Bitblast",
    "Cec",
    "Kissat",
]


def geomean(xs: list[float]) -> float | None:
    valid = [x for x in xs if x is not None and x > 0.0 and not math.isnan(x) and not math.isinf(x)]
    if not valid:
        return None
    return math.exp(sum(math.log(x) for x in valid) / len(valid))


def trimmed_mean(xs: list[float], trim_frac: float = 0.2) -> float:
    """Compute symmetric trimmed mean dropping `int(n * trim_frac)` from each tail."""
    if not xs:
        raise ValueError("Cannot compute trimmed_mean of empty sequence")
    s = sorted(xs)
    n = len(s)
    if trim_frac <= 0.0 or n < 3:
        return sum(s) / n
    k = int(n * trim_frac)
    while k > 0 and 2 * k >= n:
        k -= 1
    core = s[k : n - k] if k > 0 else s
    return sum(core) / len(core)


def summarize_samples(xs: list[float], trim_frac: float = 0.2) -> dict[str, float]:
    return {
        "count": float(len(xs)),
        "median_ms": statistics.median(xs),
        "min_ms": min(xs),
        "trimmed_mean_ms": trimmed_mean(xs, trim_frac=trim_frac),
        "mean_ms": sum(xs) / len(xs),
        "max_ms": max(xs),
    }


def normalize_arch(raw: str) -> str:
    low = raw.strip().lower()
    if low in ("x86_64", "x64", "amd64"):
        return "x86_64"
    if low in ("aarch64", "arm64"):
        return "aarch64"
    return raw.strip() or "unknown"


def load_jsonl_rows(path: pathlib.Path) -> list[dict[str, Any]]:
    rows: list[dict[str, Any]] = []
    with path.open("r", encoding="utf-8") as fh:
        for line_no, raw in enumerate(fh, 1):
            ln = raw.strip()
            if not ln:
                continue
            try:
                obj = json.loads(ln)
            except json.JSONDecodeError as exc:
                raise ValueError(f"{path}:{line_no}: invalid JSONL row: {exc}") from exc
            if not isinstance(obj, dict):
                raise ValueError(f"{path}:{line_no}: expected JSON object row")
            rows.append(obj)
    if not rows:
        raise ValueError(f"{path}: JSONL file contains no rows")
    return rows


def _extract_metric_ms(row: dict[str, Any], metric: str) -> float:
    if metric == "internal" and row.get("has_internal_ms"):
        val = float(row["internal_ms"])
        if val >= 0.0:
            return val
    return float(row["wall_ms"])


def analyze_arch_rows(
    rows: list[dict[str, Any]],
    arch_hint: str | None = None,
    metric: str = "wall",
    trim_frac: float = 0.2,
    floor_ms: float = 0.05,
    manifest: dict[str, Any] | None = None,
) -> dict[str, Any]:
    """Aggregate one architecture's JSONL rows into workload/suite/overall summaries."""
    detected_arches = {normalize_arch(str(r.get("arch", ""))) for r in rows if r.get("arch")}
    arch = normalize_arch(arch_hint) if arch_hint else (
        next(iter(detected_arches)) if len(detected_arches) == 1 else "unknown"
    )

    ordered_keys: list[tuple[str, str]] = []
    grouped: dict[tuple[str, str], dict[str, list[dict[str, Any]]]] = {}
    for r in rows:
        suite = str(r["suite"])
        workload = str(r["workload"])
        lane = str(r["lane"]).lower()
        key = (suite, workload)
        if key not in grouped:
            ordered_keys.append(key)
            grouped[key] = {"clang": [], "leanqbe": []}
        if lane not in grouped[key]:
            grouped[key][lane] = []
        grouped[key][lane].append(r)

    per_workload: list[dict[str, Any]] = []
    parity_errors: list[str] = []
    runs_passed = 0
    runs_total = len(rows)

    for suite, workload in ordered_keys:
        lanes = grouped[(suite, workload)]
        c_rows = lanes.get("clang", [])
        q_rows = lanes.get("leanqbe", [])
        all_w_rows = c_rows + q_rows

        w_errors: list[str] = []
        if not c_rows:
            w_errors.append(f"{suite}/{workload}: missing clang rows")
        if not q_rows:
            w_errors.append(f"{suite}/{workload}: missing leanqbe rows")

        sigs: set[tuple[Any, str, str]] = set()
        w_runs_ok = 0
        for r in all_w_rows:
            ok = (
                bool(r.get("parity_ok", True))
                and int(r.get("exit_code", -1)) == 0
                and not bool(r.get("timed_out", False))
            )
            sig = (r.get("bench_rc"), str(r.get("verdict", "")), str(r.get("checksum", "")))
            sigs.add(sig)
            if ok:
                w_runs_ok += 1
            else:
                w_errors.append(
                    f"{suite}/{workload} [{r.get('lane')} r={r.get('round')}]: "
                    f"exit={r.get('exit_code')} timed_out={r.get('timed_out')} "
                    f"parity_ok={r.get('parity_ok')} verdict={r.get('verdict')} chk={r.get('checksum')}"
                )
        if len(sigs) > 1:
            w_errors.append(f"{suite}/{workload}: signature mismatch across runs: {sorted(sigs)}")

        runs_passed += w_runs_ok
        parity_ok = (len(w_errors) == 0) and (w_runs_ok == len(all_w_rows)) and len(all_w_rows) > 0
        parity_errors.extend(w_errors)

        c_vals = [_extract_metric_ms(r, metric) for r in c_rows]
        q_vals = [_extract_metric_ms(r, metric) for r in q_rows]
        c_stats = summarize_samples(c_vals, trim_frac=trim_frac) if c_vals else None
        q_stats = summarize_samples(q_vals, trim_frac=trim_frac) if q_vals else None

        c_int_vals = [float(r["internal_ms"]) for r in c_rows if r.get("has_internal_ms") and float(r["internal_ms"]) >= 0.0]
        q_int_vals = [float(r["internal_ms"]) for r in q_rows if r.get("has_internal_ms") and float(r["internal_ms"]) >= 0.0]

        r_med = (
            (q_stats["median_ms"] / c_stats["median_ms"])
            if (c_stats and q_stats and c_stats["median_ms"] > 0.0)
            else None
        )
        r_min = (
            (q_stats["min_ms"] / c_stats["min_ms"])
            if (c_stats and q_stats and c_stats["min_ms"] > 0.0)
            else None
        )
        r_tm = (
            (q_stats["trimmed_mean_ms"] / c_stats["trimmed_mean_ms"])
            if (c_stats and q_stats and c_stats["trimmed_mean_ms"] > 0.0)
            else None
        )

        ref_sig = next(iter(sigs)) if sigs else (None, "", "")
        per_workload.append({
            "suite": suite,
            "workload": workload,
            "kind": str(all_w_rows[0].get("kind", "")) if all_w_rows else "",
            "bench_rc": ref_sig[0],
            "verdict": ref_sig[1],
            "checksum": ref_sig[2],
            "parity_ok": parity_ok,
            "parity_runs_passed": w_runs_ok,
            "parity_runs_total": len(all_w_rows),
            "clang": c_stats,
            "leanqbe": q_stats,
            "clang_internal": summarize_samples(c_int_vals, trim_frac=trim_frac) if c_int_vals else None,
            "leanqbe_internal": summarize_samples(q_int_vals, trim_frac=trim_frac) if q_int_vals else None,
            "ratio_median": r_med,
            "ratio_min": r_min,
            "ratio_trimmed_mean": r_tm,
        })

    by_suite: dict[str, list[dict[str, Any]]] = {}
    for w in per_workload:
        by_suite.setdefault(w["suite"], []).append(w)

    suites_in_order = [s for s in SUITE_ORDER if s in by_suite] + [
        s for s in by_suite if s not in SUITE_ORDER
    ]

    per_suite: dict[str, dict[str, Any]] = {}
    suite_gm_med: list[float] = []
    suite_gm_min: list[float] = []
    suite_gm_tm: list[float] = []
    wl_ratios_med: list[float] = []
    wl_ratios_min: list[float] = []
    wl_ratios_tm: list[float] = []

    for s in suites_in_order:
        ws = by_suite[s]
        gm_ws = [
            w for w in ws
            if w["clang"] and w["leanqbe"]
            and w["clang"]["median_ms"] >= floor_ms
            and w["leanqbe"]["median_ms"] >= floor_ms
        ]
        if not gm_ws:
            gm_ws = [
                w for w in ws
                if w["clang"] and w["leanqbe"]
                and w["clang"]["median_ms"] > 0.0
                and w["leanqbe"]["median_ms"] > 0.0
            ]
        gm_set = {w["workload"] for w in gm_ws}
        for w in ws:
            w["included_in_geomean"] = w["workload"] in gm_set

        r_med_s = geomean([w["ratio_median"] for w in gm_ws if w["ratio_median"] is not None])
        r_min_s = geomean([w["ratio_min"] for w in gm_ws if w["ratio_min"] is not None])
        r_tm_s = geomean([w["ratio_trimmed_mean"] for w in gm_ws if w["ratio_trimmed_mean"] is not None])

        if r_med_s is not None:
            suite_gm_med.append(r_med_s)
        if r_min_s is not None:
            suite_gm_min.append(r_min_s)
        if r_tm_s is not None:
            suite_gm_tm.append(r_tm_s)

        for w in gm_ws:
            if w["ratio_median"] is not None:
                wl_ratios_med.append(w["ratio_median"])
            if w["ratio_min"] is not None:
                wl_ratios_min.append(w["ratio_min"])
            if w["ratio_trimmed_mean"] is not None:
                wl_ratios_tm.append(w["ratio_trimmed_mean"])

        p_wl_ok = sum(1 for w in ws if w["parity_ok"])
        p_runs_ok = sum(w["parity_runs_passed"] for w in ws)
        p_runs_tot = sum(w["parity_runs_total"] for w in ws)

        per_suite[s] = {
            "workloads_total": len(ws),
            "workloads_geomean": len(gm_ws),
            "parity_workloads_passed": p_wl_ok,
            "parity_workloads_total": len(ws),
            "parity_runs_passed": p_runs_ok,
            "parity_runs_total": p_runs_tot,
            "parity_ok": p_wl_ok == len(ws),
            "clang_median_ms": sum(w["clang"]["median_ms"] for w in ws if w["clang"]),
            "clang_min_ms": sum(w["clang"]["min_ms"] for w in ws if w["clang"]),
            "clang_trimmed_mean_ms": sum(w["clang"]["trimmed_mean_ms"] for w in ws if w["clang"]),
            "leanqbe_median_ms": sum(w["leanqbe"]["median_ms"] for w in ws if w["leanqbe"]),
            "leanqbe_min_ms": sum(w["leanqbe"]["min_ms"] for w in ws if w["leanqbe"]),
            "leanqbe_trimmed_mean_ms": sum(w["leanqbe"]["trimmed_mean_ms"] for w in ws if w["leanqbe"]),
            "ratio_median": r_med_s,
            "ratio_min": r_min_s,
            "ratio_trimmed_mean": r_tm_s,
        }

    wl_ok_cnt = sum(1 for w in per_workload if w["parity_ok"])
    suites_ok_cnt = sum(1 for s in per_suite.values() if s["parity_ok"])
    cpus = sorted({int(r["cpu"]) for r in rows if "cpu" in r})
    rounds_cnt = len({int(r["round"]) for r in rows if "round" in r})

    return {
        "arch": arch,
        "metric": metric,
        "trim_frac": trim_frac,
        "floor_ms": floor_ms,
        "cpus": cpus,
        "rounds": rounds_cnt,
        "manifest": {
            "git_rev": manifest.get("git_rev") if manifest else None,
            "cc_version": manifest.get("cc_version") if manifest else None,
        },
        "overall": {
            "suites_count": len(per_suite),
            "suites_passed": suites_ok_cnt,
            "workloads_count": len(per_workload),
            "workloads_passed": wl_ok_cnt,
            "runs_passed": runs_passed,
            "runs_total": runs_total,
            "parity_ok": (len(parity_errors) == 0 and wl_ok_cnt == len(per_workload)),
            "parity_errors": parity_errors,
            "geomean_8suite_median": geomean(suite_gm_med),
            "geomean_8suite_min": geomean(suite_gm_min),
            "geomean_8suite_trimmed_mean": geomean(suite_gm_tm),
            "geomean_workload_median": geomean(wl_ratios_med),
            "geomean_workload_min": geomean(wl_ratios_min),
            "geomean_workload_trimmed_mean": geomean(wl_ratios_tm),
            "total_clang_median_ms": sum(s["clang_median_ms"] for s in per_suite.values()),
            "total_leanqbe_median_ms": sum(s["leanqbe_median_ms"] for s in per_suite.values()),
            "total_clang_min_ms": sum(s["clang_min_ms"] for s in per_suite.values()),
            "total_leanqbe_min_ms": sum(s["leanqbe_min_ms"] for s in per_suite.values()),
            "total_clang_trimmed_mean_ms": sum(s["clang_trimmed_mean_ms"] for s in per_suite.values()),
            "total_leanqbe_trimmed_mean_ms": sum(s["leanqbe_trimmed_mean_ms"] for s in per_suite.values()),
        },
        "per_suite": per_suite,
        "per_workload": per_workload,
    }


def _fmt_ratio(val: float | None) -> str:
    return f"{val:.3f}x" if val is not None else "-"


def format_markdown(arch_reports: dict[str, dict[str, Any]]) -> str:
    lines: list[str] = [
        "# 8-Suite C0 Benchmark Report (`clang -O3` vs `LeanQbe`)",
        "",
    ]

    if len(arch_reports) >= 2 and "x86_64" in arch_reports and "aarch64" in arch_reports:
        xa = arch_reports["x86_64"]
        aa = arch_reports["aarch64"]
        xov, aov = xa["overall"], aa["overall"]
        lines.extend([
            "## Dual-Arch 8-Suite Summary",
            "",
            f"- **x86_64 Parity:** `{xov['workloads_passed']}/{xov['workloads_count']}` workloads (`{xov['runs_passed']}/{xov['runs_total']}` runs) | **8-Suite Geomean (Med/Min/TMean):** `{_fmt_ratio(xov['geomean_8suite_median'])}` / `{_fmt_ratio(xov['geomean_8suite_min'])}` / `{_fmt_ratio(xov['geomean_8suite_trimmed_mean'])}`",
            f"- **aarch64 Parity:** `{aov['workloads_passed']}/{aov['workloads_count']}` workloads (`{aov['runs_passed']}/{aov['runs_total']}` runs) | **8-Suite Geomean (Med/Min/TMean):** `{_fmt_ratio(aov['geomean_8suite_median'])}` / `{_fmt_ratio(aov['geomean_8suite_min'])}` / `{_fmt_ratio(aov['geomean_8suite_trimmed_mean'])}`",
            "",
            "| Suite | Workloads | x64 clang Med (ms) | x64 QBE Med (ms) | x64 Ratio (Med/Min/TMean) | ARM64 clang Med (ms) | ARM64 QBE Med (ms) | ARM64 Ratio (Med/Min/TMean) |",
            "|---|---:|---:|---:|---:|---:|---:|---:|",
        ])
        all_s = [s for s in SUITE_ORDER if s in xa["per_suite"] or s in aa["per_suite"]]
        for s in all_s:
            xs = xa["per_suite"].get(s)
            as_ = aa["per_suite"].get(s)
            xc = f"{xs['clang_median_ms']:.2f}" if xs else "-"
            xq = f"{xs['leanqbe_median_ms']:.2f}" if xs else "-"
            xr = (
                f"{_fmt_ratio(xs['ratio_median'])} / {_fmt_ratio(xs['ratio_min'])} / {_fmt_ratio(xs['ratio_trimmed_mean'])}"
                if xs else "-"
            )
            ac = f"{as_['clang_median_ms']:.2f}" if as_ else "-"
            aq = f"{as_['leanqbe_median_ms']:.2f}" if as_ else "-"
            ar = (
                f"{_fmt_ratio(as_['ratio_median'])} / {_fmt_ratio(as_['ratio_min'])} / {_fmt_ratio(as_['ratio_trimmed_mean'])}"
                if as_ else "-"
            )
            wcnt = xs["workloads_total"] if xs else (as_["workloads_total"] if as_ else 0)
            lines.append(f"| **{s}** | {wcnt} | {xc} | {xq} | {xr} | {ac} | {aq} | {ar} |")
        lines.append(
            f"| **8-Suite Geomean** | {xov['suites_count']} suites | "
            f"{xov['total_clang_median_ms']:.2f} | {xov['total_leanqbe_median_ms']:.2f} | "
            f"**{_fmt_ratio(xov['geomean_8suite_median'])}** / {_fmt_ratio(xov['geomean_8suite_min'])} / {_fmt_ratio(xov['geomean_8suite_trimmed_mean'])} | "
            f"{aov['total_clang_median_ms']:.2f} | {aov['total_leanqbe_median_ms']:.2f} | "
            f"**{_fmt_ratio(aov['geomean_8suite_median'])}** / {_fmt_ratio(aov['geomean_8suite_min'])} / {_fmt_ratio(aov['geomean_8suite_trimmed_mean'])} |"
        )
        lines.append("")

    for arch, rep in arch_reports.items():
        ov = rep["overall"]
        trim_pct = int(round(rep["trim_frac"] * 100))
        metric_lbl = "wall_ms" if rep["metric"] == "wall" else "internal_ms"
        lines.extend([
            f"## {arch} Summary (`metric={metric_lbl}`, `rounds={rep['rounds']}`, `trim={trim_pct}%`, `cpu={','.join(str(c) for c in rep['cpus']) or 'unpinned'}`)",
            "",
            f"- **Parity:** `{'PASS' if ov['parity_ok'] else 'FAIL'}` ({ov['suites_passed']}/{ov['suites_count']} suites, {ov['workloads_passed']}/{ov['workloads_count']} workloads, {ov['runs_passed']}/{ov['runs_total']} runs)",
            f"- **8-Suite Geomean (LeanQbe / clang):** Median **{_fmt_ratio(ov['geomean_8suite_median'])}** | Min **{_fmt_ratio(ov['geomean_8suite_min'])}** | Trimmed-Mean **{_fmt_ratio(ov['geomean_8suite_trimmed_mean'])}**",
            "",
            "| Suite | Workloads | Parity | clang Med (ms) | clang Min (ms) | clang TMean (ms) | LeanQbe Med (ms) | LeanQbe Min (ms) | LeanQbe TMean (ms) | Ratio (Med) | Ratio (Min) | Ratio (TMean) |",
            "|---|---:|:---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|",
        ])
        for s, st in rep["per_suite"].items():
            p_str = f"{st['parity_workloads_passed']}/{st['parity_workloads_total']}"
            lines.append(
                f"| **{s}** | {st['workloads_total']} | {p_str} | "
                f"{st['clang_median_ms']:.3f} | {st['clang_min_ms']:.3f} | {st['clang_trimmed_mean_ms']:.3f} | "
                f"{st['leanqbe_median_ms']:.3f} | {st['leanqbe_min_ms']:.3f} | {st['leanqbe_trimmed_mean_ms']:.3f} | "
                f"{_fmt_ratio(st['ratio_median'])} | {_fmt_ratio(st['ratio_min'])} | {_fmt_ratio(st['ratio_trimmed_mean'])} |"
            )
        lines.append(
            f"| **8-Suite Geomean** | {ov['workloads_count']} | {ov['workloads_passed']}/{ov['workloads_count']} | "
            f"{ov['total_clang_median_ms']:.3f} | {ov['total_clang_min_ms']:.3f} | {ov['total_clang_trimmed_mean_ms']:.3f} | "
            f"{ov['total_leanqbe_median_ms']:.3f} | {ov['total_leanqbe_min_ms']:.3f} | {ov['total_leanqbe_trimmed_mean_ms']:.3f} | "
            f"**{_fmt_ratio(ov['geomean_8suite_median'])}** | **{_fmt_ratio(ov['geomean_8suite_min'])}** | **{_fmt_ratio(ov['geomean_8suite_trimmed_mean'])}** |"
        )
        lines.extend([
            "",
            f"### {arch} Per-Workload Breakdown",
            "",
            "| Suite | Workload | Parity | Check | clang Med (ms) | clang Min (ms) | clang TMean (ms) | LeanQbe Med (ms) | LeanQbe Min (ms) | LeanQbe TMean (ms) | Ratio (Med) |",
            "|---|---|---|---:|---:|---:|---:|---:|---:|---:|---:|",
        ])
        for w in rep["per_workload"]:
            c = w["clang"]
            q = w["leanqbe"]
            chk = f"{w['verdict']} ({w['checksum']})" if w["checksum"] else str(w["verdict"])
            p_str = "PASS" if w["parity_ok"] else "FAIL"
            cm = f"{c['median_ms']:.3f}" if c else "-"
            cmin = f"{c['min_ms']:.3f}" if c else "-"
            ctm = f"{c['trimmed_mean_ms']:.3f}" if c else "-"
            qm = f"{q['median_ms']:.3f}" if q else "-"
            qmin = f"{q['min_ms']:.3f}" if q else "-"
            qtm = f"{q['trimmed_mean_ms']:.3f}" if q else "-"
            lines.append(
                f"| {w['suite']} | `{w['workload']}` | {p_str} | `{chk}` | "
                f"{cm} | {cmin} | {ctm} | {qm} | {qmin} | {qtm} | {_fmt_ratio(w['ratio_median'])} |"
            )
        lines.append("")
    return "\n".join(lines)


def main(argv: list[str] | None = None) -> int:
    ap = argparse.ArgumentParser(
        description="Analyze JSONL results from `c0_suite_runner` into Markdown and JSON."
    )
    ap.add_argument("inputs", nargs="*", type=pathlib.Path, help="Input JSONL file(s)")
    ap.add_argument("--x86-64", "--x64", dest="x64_jsonl", type=pathlib.Path, default=None, help="x86_64 JSONL path")
    ap.add_argument("--aarch64", "--arm64", dest="arm64_jsonl", type=pathlib.Path, default=None, help="aarch64 JSONL path")
    ap.add_argument("--manifest", type=pathlib.Path, default=None, help="Optional bundle manifest.json")
    ap.add_argument("--metric", choices=["wall", "internal"], default="wall", help="Timing metric (default: wall)")
    ap.add_argument("--trim-frac", type=float, default=0.2, help="Symmetric trim fraction (default: 0.2)")
    ap.add_argument("--floor-ms", type=float, default=0.05, help="Geomean floor ms (default: 0.05)")
    ap.add_argument("--format", choices=["md", "json", "both"], default="md", help="Stdout format")
    ap.add_argument("--out-json", type=pathlib.Path, default=None, help="Write JSON summary file")
    ap.add_argument("--out-md", type=pathlib.Path, default=None, help="Write Markdown summary file")
    ap.add_argument("--allow-parity-fail", action="store_true", help="Return 0 even on parity failures")
    args = ap.parse_args(argv)

    manifest: dict[str, Any] | None = None
    if args.manifest and args.manifest.is_file():
        manifest = json.loads(args.manifest.read_text(encoding="utf-8"))

    sources: list[tuple[str | None, pathlib.Path]] = []
    if args.x64_jsonl:
        sources.append(("x86_64", args.x64_jsonl))
    if args.arm64_jsonl:
        sources.append(("aarch64", args.arm64_jsonl))
    for p in args.inputs:
        sources.append((None, p))
    if not sources:
        ap.error("Provide one or more JSONL files via positional args or --x86-64 / --aarch64")

    arch_reports: dict[str, dict[str, Any]] = {}
    for arch_hint, path in sources:
        rows = load_jsonl_rows(path)
        rep = analyze_arch_rows(
            rows,
            arch_hint=arch_hint,
            metric=args.metric,
            trim_frac=args.trim_frac,
            floor_ms=args.floor_ms,
            manifest=manifest,
        )
        key = rep["arch"]
        if key in arch_reports:
            raise ValueError(f"Duplicate architecture '{key}' across inputs")
        arch_reports[key] = rep

    all_parity_ok = all(r["overall"]["parity_ok"] for r in arch_reports.values())
    doc = {
        "schema_version": 1,
        "created_utc": datetime.datetime.now(datetime.timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ"),
        "all_parity_ok": all_parity_ok,
        "arches": arch_reports,
    }
    md_text = format_markdown(arch_reports)
    json_text = json.dumps(doc, indent=2)

    if args.out_json:
        args.out_json.parent.mkdir(parents=True, exist_ok=True)
        args.out_json.write_text(json_text + "\n", encoding="utf-8")
    if args.out_md:
        args.out_md.parent.mkdir(parents=True, exist_ok=True)
        args.out_md.write_text(md_text + "\n", encoding="utf-8")

    if args.format == "json":
        print(json_text)
    elif args.format == "both":
        print(md_text)
        print("\n```json")
        print(json_text)
        print("```")
    else:
        print(md_text)

    if not all_parity_ok and not args.allow_parity_fail:
        for arch, rep in arch_reports.items():
            for err in rep["overall"]["parity_errors"]:
                print(f"PARITY_ERROR [{arch}]: {err}", file=sys.stderr)
        return 1
    return 0


if __name__ == "__main__":
    sys.exit(main())
